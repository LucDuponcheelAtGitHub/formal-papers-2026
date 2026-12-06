module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan DeWolfe, Paweł Prałat, François
   Théberge, "A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers",
   arXiv:2602.14855 (v2), https://arxiv.org/abs/2602.14855v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14855.Defs
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of the $F^*_{wo}$ and $F^*_w$ Clustering Similarity Measures

Formalization of the basic properties of $F^*_{wo}$ and the non-metricity of $1 - F^*_{wo}$ and
$1 - F^*_w$ from Section 4 of `arXiv:2602.14855v2` (*A Pragmatic Method for Comparing Clusterings
with Overlaps and Outliers*):

1. **Label invariance**: `clusteringOfLabeling` turns an indexed family of nonempty subsets into
   a `Clustering`, and both `symWeightedFStar` and `fStarWO` are invariant under arbitrary
   relabellings of cluster indices (`clusteringOfLabeling_relabel`,
   `fStarWO_clusteringOfLabeling_relabel`) as well as object bijections (`fStarWO_label_invariant`).
2. **Normalization and symmetry**: $F^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) \in [0, 1]$,
   $F^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) = 1 \iff \mathcal{C}^{(1)} = \mathcal{C}^{(2)}$
   on any nonempty finite object set (`fStarWO_mem_Icc`, `fStarWO_eq_one_iff_eq`), and
   $F^*_{wo}$ is symmetric (`fStarWO_symmetric`).
3. **Outliers vs. singleton clusters**: `singletonizeOutliers` turns every outlier into a
   singleton cluster, strictly lowering similarity to `1` whenever outliers are present
   (`fStarWO_singletonizeOutliers_lt_one`), sending the all-outlier clustering to similarity `0`
   (`fStarWO_empty_singletonizeOutliers`), and producing a concrete separation `1` vs. `1 / 3` on
   `Fin 3` (`exists_fStarWO_ne_singletonizeOutliers`).
4. **Failure of the triangle inequality**: neither `fStarWODist` ($1 - F^*_{wo}$) nor `fStarWDist`
   ($1 - F^*_w$) induces a `PseudoMetricSpace` or `MetricSpace` on `Clustering α` whenever
   $|α| \ge 3$ (`not_exists_pseudoMetricSpace_fStarWODist`, `not_exists_metricSpace_fStarWODist`,
   `not_exists_pseudoMetricSpace_fStarWDist`, `not_exists_metricSpace_fStarWDist`), via the
   explicit three-object counterexample `metricC1`, `metricC2`, `metricC3`.

## Main declarations

- `Papers.arxiv_2602_14855.clusteringOfLabeling`: clustering induced by an indexed family of
  nonempty clusters.
- `Papers.arxiv_2602_14855.fStarWO_clusteringOfLabeling_relabel`,
  `Papers.arxiv_2602_14855.fStarWO_label_invariant`: cluster-label and object-label invariance.
- `Papers.arxiv_2602_14855.fStarWO_mem_Icc`, `Papers.arxiv_2602_14855.fStarWO_eq_one_iff_eq`,
  `Papers.arxiv_2602_14855.fStarWO_symmetric`,
  `Papers.arxiv_2602_14855.fStarWO_eq_zero_of_isEmpty`: normalization, symmetry, and empty-domain
  behavior of $F^*_{wo}$.
- `Papers.arxiv_2602_14855.singletonizeOutliers`,
  `Papers.arxiv_2602_14855.fStarWO_singletonizeOutliers_lt_one`,
  `Papers.arxiv_2602_14855.exists_fStarWO_ne_singletonizeOutliers`: distinction between outliers
  and singleton clusters.
- `Papers.arxiv_2602_14855.fStarWODist`, `Papers.arxiv_2602_14855.fStarWDist`,
  `Papers.arxiv_2602_14855.fStarWODist_empty_empty`,
  `Papers.arxiv_2602_14855.fStarWDist_singleton_singleton`,
  `Papers.arxiv_2602_14855.fStarWODist_triangle_counterexample`,
  `Papers.arxiv_2602_14855.fStarWDist_triangle_counterexample`,
  `Papers.arxiv_2602_14855.not_exists_pseudoMetricSpace_fStarWODist`,
  `Papers.arxiv_2602_14855.not_exists_metricSpace_fStarWODist`,
  `Papers.arxiv_2602_14855.not_exists_pseudoMetricSpace_fStarWDist`,
  `Papers.arxiv_2602_14855.not_exists_metricSpace_fStarWDist`: comparison with
  `Finset.jaccardDist`, failure of the triangle inequality, and impossibility of a compatible
  metric or pseudometric for $|α| \ge 3$.

## Source correspondence

- Section 4 (*Properties*, `main.tex` lines 158–206): `clusteringOfLabeling`,
  `fStarWO_clusteringOfLabeling_relabel`, `fStarWO_label_invariant`, `fStarWO_mem_Icc`,
  `fStarWO_eq_one_iff_eq`, `fStarWO_symmetric`, `singletonizeOutliers`,
  `fStarWO_singletonizeOutliers_lt_one`, `fStarWO_empty_singletonizeOutliers`,
  `exists_fStarWO_ne_singletonizeOutliers`, `fStarWODist`, `fStarWDist`, `metricC1`, `metricC2`,
  `metricC3`, `fStarWODist_triangle_counterexample`, `fStarWDist_triangle_counterexample`,
  `not_exists_pseudoMetricSpace_fStarWODist`, `not_exists_metricSpace_fStarWODist`,
  `not_exists_pseudoMetricSpace_fStarWDist`, `not_exists_metricSpace_fStarWDist`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_14855

/-! ### Label Invariance -/

section LabelInvariance

variable {α β ι ι' ι₁ ι₁' ι₂ ι₂' : Type*}

/-- Construct a `Clustering α` from a finite index set `S : Finset ι` and a labelling
`L : ι → Finset α` assigning a nonempty subset to every label `i ∈ S`. -/
@[expose, nolint defsWithUnderscore]
def clusteringOfLabeling [DecidableEq α] (S : Finset ι) (L : ι → Finset α)
    (hL : ∀ i ∈ S, (L i).Nonempty) : Clustering α where
  clusters := S.image L
  nonempty_mem c hc := by
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    exact hL i hi

/-- Unfolding lemma for `clusteringOfLabeling`. -/
lemma clusteringOfLabeling_def [DecidableEq α] (S : Finset ι) (L : ι → Finset α)
    (hL : ∀ i ∈ S, (L i).Nonempty) :
    (clusteringOfLabeling S L hL).clusters = S.image L := rfl

/-- Membership characterization for `clusteringOfLabeling`. -/
@[simp, grind =]
lemma mem_clusteringOfLabeling_iff [DecidableEq α] {S : Finset ι} {L : ι → Finset α}
    {hL : ∀ i ∈ S, (L i).Nonempty} {c : Finset α} :
    c ∈ clusteringOfLabeling S L hL ↔ ∃ i ∈ S, L i = c := by
  simp [Clustering.mem_iff, clusteringOfLabeling_def]

/-- Two cluster-labellings with the same image of clusters define the same `Clustering`. -/
theorem clusteringOfLabeling_eq_of_image_eq [DecidableEq α]
    {S : Finset ι} {L : ι → Finset α} {hL : ∀ i ∈ S, (L i).Nonempty}
    {S' : Finset ι'} {L' : ι' → Finset α} {hL' : ∀ j ∈ S', (L' j).Nonempty}
    (hImg : S'.image L' = S.image L) :
    clusteringOfLabeling S' L' hL' = clusteringOfLabeling S L hL := by
  ext c
  simp [clusteringOfLabeling_def, hImg]

/-- Relabelling cluster indices along a bijection `e : ι' ≃ ι` leaves `clusteringOfLabeling`
unchanged. -/
theorem clusteringOfLabeling_relabel [DecidableEq α] (e : ι' ≃ ι)
    (S : Finset ι) (L : ι → Finset α) (hL : ∀ i ∈ S, (L i).Nonempty)
    (S' : Finset ι') (hS : ∀ j, j ∈ S' ↔ e j ∈ S)
    (hL' : ∀ j ∈ S', (L (e j)).Nonempty) :
    clusteringOfLabeling S' (fun j ↦ L (e j)) hL' = clusteringOfLabeling S L hL := by
  apply clusteringOfLabeling_eq_of_image_eq
  ext c
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, (hS j).mp hj, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨e.symm i, (hS (e.symm i)).mpr ?_, ?_⟩
    · simpa using hi
    · simp

/-- Relabelling cluster indices on `S.map e.symm.toEmbedding` along a bijection `e : ι' ≃ ι`
leaves `clusteringOfLabeling` unchanged. -/
theorem clusteringOfLabeling_map_equiv [DecidableEq α] (e : ι' ≃ ι)
    (S : Finset ι) (L : ι → Finset α) (hL : ∀ i ∈ S, (L i).Nonempty)
    (hL' : ∀ j ∈ S.map e.symm.toEmbedding, (L (e j)).Nonempty) :
    clusteringOfLabeling (S.map e.symm.toEmbedding) (fun j ↦ L (e j)) hL' =
      clusteringOfLabeling S L hL :=
  clusteringOfLabeling_relabel e S L hL (S.map e.symm.toEmbedding)
    (fun j ↦ by simp) hL'

/-- Relabelling all cluster indices on a finite index type along `e : ι' ≃ ι` leaves
`clusteringOfLabeling Finset.univ` unchanged. -/
theorem clusteringOfLabeling_univ_relabel [DecidableEq α] [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (L : ι → Finset α) (hL : ∀ i ∈ (Finset.univ : Finset ι), (L i).Nonempty)
    (hL' : ∀ j ∈ (Finset.univ : Finset ι'), (L (e j)).Nonempty) :
    clusteringOfLabeling Finset.univ (fun j ↦ L (e j)) hL' =
      clusteringOfLabeling Finset.univ L hL :=
  clusteringOfLabeling_relabel e Finset.univ L hL Finset.univ (fun _ ↦ by simp) hL'

/-- `symWeightedFStar` depends only on the sets of clusters, not on cluster labels. -/
theorem symWeightedFStar_clusteringOfLabeling_eq_of_image_eq [DecidableEq α]
    {S₁ : Finset ι₁} {L₁ : ι₁ → Finset α} {hL₁ : ∀ i ∈ S₁, (L₁ i).Nonempty}
    {S₁' : Finset ι₁'} {L₁' : ι₁' → Finset α} {hL₁' : ∀ j ∈ S₁', (L₁' j).Nonempty}
    {S₂ : Finset ι₂} {L₂ : ι₂ → Finset α} {hL₂ : ∀ i ∈ S₂, (L₂ i).Nonempty}
    {S₂' : Finset ι₂'} {L₂' : ι₂' → Finset α} {hL₂' : ∀ j ∈ S₂', (L₂' j).Nonempty}
    (hImg₁ : S₁'.image L₁' = S₁.image L₁) (hImg₂ : S₂'.image L₂' = S₂.image L₂) :
    symWeightedFStar (clusteringOfLabeling S₁' L₁' hL₁') (clusteringOfLabeling S₂' L₂' hL₂') =
      symWeightedFStar (clusteringOfLabeling S₁ L₁ hL₁) (clusteringOfLabeling S₂ L₂ hL₂) := by
  rw [clusteringOfLabeling_eq_of_image_eq hImg₁, clusteringOfLabeling_eq_of_image_eq hImg₂]

/-- `symWeightedFStar` is invariant under arbitrary cluster-label bijections. -/
theorem symWeightedFStar_clusteringOfLabeling_relabel [DecidableEq α]
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂)
    (S₁ : Finset ι₁) (L₁ : ι₁ → Finset α) (hL₁ : ∀ i ∈ S₁, (L₁ i).Nonempty)
    (S₁' : Finset ι₁') (hS₁ : ∀ j, j ∈ S₁' ↔ e₁ j ∈ S₁)
    (hL₁' : ∀ j ∈ S₁', (L₁ (e₁ j)).Nonempty)
    (S₂ : Finset ι₂) (L₂ : ι₂ → Finset α) (hL₂ : ∀ i ∈ S₂, (L₂ i).Nonempty)
    (S₂' : Finset ι₂') (hS₂ : ∀ j, j ∈ S₂' ↔ e₂ j ∈ S₂)
    (hL₂' : ∀ j ∈ S₂', (L₂ (e₂ j)).Nonempty) :
    symWeightedFStar (clusteringOfLabeling S₁' (fun j ↦ L₁ (e₁ j)) hL₁')
        (clusteringOfLabeling S₂' (fun j ↦ L₂ (e₂ j)) hL₂') =
      symWeightedFStar (clusteringOfLabeling S₁ L₁ hL₁) (clusteringOfLabeling S₂ L₂ hL₂) := by
  rw [clusteringOfLabeling_relabel e₁ S₁ L₁ hL₁ S₁' hS₁ hL₁',
    clusteringOfLabeling_relabel e₂ S₂ L₂ hL₂ S₂' hS₂ hL₂']

/-- `fStarWO` depends only on the sets of clusters, not on cluster labels. -/
theorem fStarWO_clusteringOfLabeling_eq_of_image_eq [DecidableEq α] [Fintype α]
    {S₁ : Finset ι₁} {L₁ : ι₁ → Finset α} {hL₁ : ∀ i ∈ S₁, (L₁ i).Nonempty}
    {S₁' : Finset ι₁'} {L₁' : ι₁' → Finset α} {hL₁' : ∀ j ∈ S₁', (L₁' j).Nonempty}
    {S₂ : Finset ι₂} {L₂ : ι₂ → Finset α} {hL₂ : ∀ i ∈ S₂, (L₂ i).Nonempty}
    {S₂' : Finset ι₂'} {L₂' : ι₂' → Finset α} {hL₂' : ∀ j ∈ S₂', (L₂' j).Nonempty}
    (hImg₁ : S₁'.image L₁' = S₁.image L₁) (hImg₂ : S₂'.image L₂' = S₂.image L₂) :
    fStarWO (clusteringOfLabeling S₁' L₁' hL₁') (clusteringOfLabeling S₂' L₂' hL₂') =
      fStarWO (clusteringOfLabeling S₁ L₁ hL₁) (clusteringOfLabeling S₂ L₂ hL₂) := by
  rw [clusteringOfLabeling_eq_of_image_eq hImg₁, clusteringOfLabeling_eq_of_image_eq hImg₂]

/-- `fStarWO` is invariant under arbitrary cluster-label bijections. -/
theorem fStarWO_clusteringOfLabeling_relabel [DecidableEq α] [Fintype α]
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂)
    (S₁ : Finset ι₁) (L₁ : ι₁ → Finset α) (hL₁ : ∀ i ∈ S₁, (L₁ i).Nonempty)
    (S₁' : Finset ι₁') (hS₁ : ∀ j, j ∈ S₁' ↔ e₁ j ∈ S₁)
    (hL₁' : ∀ j ∈ S₁', (L₁ (e₁ j)).Nonempty)
    (S₂ : Finset ι₂) (L₂ : ι₂ → Finset α) (hL₂ : ∀ i ∈ S₂, (L₂ i).Nonempty)
    (S₂' : Finset ι₂') (hS₂ : ∀ j, j ∈ S₂' ↔ e₂ j ∈ S₂)
    (hL₂' : ∀ j ∈ S₂', (L₂ (e₂ j)).Nonempty) :
    fStarWO (clusteringOfLabeling S₁' (fun j ↦ L₁ (e₁ j)) hL₁')
        (clusteringOfLabeling S₂' (fun j ↦ L₂ (e₂ j)) hL₂') =
      fStarWO (clusteringOfLabeling S₁ L₁ hL₁) (clusteringOfLabeling S₂ L₂ hL₂) := by
  rw [clusteringOfLabeling_relabel e₁ S₁ L₁ hL₁ S₁' hS₁ hL₁',
    clusteringOfLabeling_relabel e₂ S₂ L₂ hL₂ S₂' hS₂ hL₂']

/-- `symWeightedFStar` is invariant under object bijections. -/
theorem symWeightedFStar_label_invariant [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (C₁ C₂ : Clustering α) :
    symWeightedFStar (C₁.map e.toEmbedding) (C₂.map e.toEmbedding) =
      symWeightedFStar C₁ C₂ :=
  symWeightedFStar_map e.toEmbedding C₁ C₂

/-- `fStarWO` is invariant under object bijections (object relabelling). -/
theorem fStarWO_label_invariant [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (e : α ≃ β) (C₁ C₂ : Clustering α) :
    fStarWO (C₁.map e.toEmbedding) (C₂.map e.toEmbedding) = fStarWO C₁ C₂ :=
  fStarWO_map_equiv e C₁ C₂

end LabelInvariance

/-! ### Normalization and Symmetry -/

section NormalizationAndSymmetry

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `fStarWO` is normalized to the unit interval `[0, 1]`. -/
theorem fStarWO_mem_Icc (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fStarWO_nonneg C₁ C₂, fStarWO_le_one C₁ C₂⟩

/-- On a nonempty finite object set, `fStarWO C₁ C₂ = 1` if and only if `C₁ = C₂`. -/
theorem fStarWO_eq_one_iff_eq [Nonempty α] (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ = 1 ↔ C₁ = C₂ :=
  fStarWO_eq_one_iff C₁ C₂

/-- `fStarWO` is symmetric in its two clusterings. -/
theorem fStarWO_symmetric (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ = fStarWO C₂ C₁ :=
  fStarWO_comm C₁ C₂

/-- On an empty object universe (`Fintype.card α = 0`), `fStarWO` evaluates to `0` by
division-by-zero convention. -/
theorem fStarWO_eq_zero_of_isEmpty [IsEmpty α] (C₁ C₂ : Clustering α) :
    fStarWO C₁ C₂ = 0 := by
  rw [fStarWO_def, asymFStarWO_def, asymFStarWO_def]
  simp [Fintype.card_eq_zero]

end NormalizationAndSymmetry

/-! ### Single-Object Clusters Differ from Outliers -/

section OutliersVsSingletons

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Convert every outlier of a clustering `C` into a separate singleton cluster `{x}`. -/
@[expose, nolint defsWithUnderscore]
def singletonizeOutliers (C : Clustering α) : Clustering α where
  clusters := C.clusters ∪ C.outliers.image (fun x ↦ ({x} : Finset α))
  nonempty_mem c hc := by
    rcases Finset.mem_union.mp hc with hcC | hcO
    · exact C.nonempty_mem c hcC
    · rcases Finset.mem_image.mp hcO with ⟨x, _, rfl⟩
      exact Finset.singleton_nonempty x

/-- Unfolding lemma for `singletonizeOutliers`. -/
lemma singletonizeOutliers_def (C : Clustering α) :
    (singletonizeOutliers C).clusters =
      C.clusters ∪ C.outliers.image (fun x ↦ ({x} : Finset α)) := rfl

/-- Membership characterization for `singletonizeOutliers`. -/
@[simp, grind =]
lemma mem_singletonizeOutliers_iff {C : Clustering α} {c : Finset α} :
    c ∈ singletonizeOutliers C ↔ c ∈ C ∨ ∃ x ∈ C.outliers, c = {x} := by
  simp [Clustering.mem_iff, singletonizeOutliers_def, eq_comm]

/-- A clustering with all outliers turned into singleton clusters has no outliers. -/
@[simp]
theorem outliers_singletonizeOutliers_eq_empty (C : Clustering α) :
    (singletonizeOutliers C).outliers = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Clustering.mem_outliers_iff] at hx
  by_cases hcov : x ∈ C.covered
  · rcases Clustering.mem_covered_iff.mp hcov with ⟨c, hc, hxc⟩
    exact hx c (mem_singletonizeOutliers_iff.mpr (Or.inl hc)) hxc
  · have hxO : x ∈ C.outliers := by
      rw [Clustering.outliers_def, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, hcov⟩
    exact hx {x} (mem_singletonizeOutliers_iff.mpr (Or.inr ⟨x, hxO, rfl⟩))
      (Finset.mem_singleton_self x)

/-- Whenever `C` has at least one outlier on a nonempty object set, turning its outliers into
singleton clusters yields similarity strictly less than `1`. -/
theorem fStarWO_singletonizeOutliers_lt_one [Nonempty α] {C : Clustering α}
    (hO : C.outliers.Nonempty) :
    fStarWO C (singletonizeOutliers C) < 1 := by
  refine lt_of_le_of_ne (fStarWO_le_one C (singletonizeOutliers C)) ?_
  intro h1
  have heq : C = singletonizeOutliers C :=
    (fStarWO_eq_one_iff_eq C (singletonizeOutliers C)).mp h1
  have hOeq : C.outliers = (singletonizeOutliers C).outliers :=
    congrArg Clustering.outliers heq
  rw [outliers_singletonizeOutliers_eq_empty] at hOeq
  exact hO.ne_empty hOeq

/-- The all-outlier empty clustering has `fStarWO` similarity `0` to the all-singleton
clustering obtained from it via `singletonizeOutliers`. -/
theorem fStarWO_empty_singletonizeOutliers :
    fStarWO (∅ : Clustering α) (singletonizeOutliers (∅ : Clustering α)) = 0 := by
  rw [fStarWO_def, asymFStarWO_def, asymFStarWO_def]
  simp only [Clustering.outliers_empty, outliers_singletonizeOutliers_eq_empty,
    fStar_empty_right, fStar_empty_left, mul_zero, zero_mul, add_zero, Finset.sdiff_self,
    Finset.card_empty, Nat.cast_zero, zero_div, asymWeightedFStar_empty_right]

end OutliersVsSingletons

section ClusterMatchHelpers

variable {α : Type*} [DecidableEq α]

private lemma clusterMatchScore_of_clusters_eq_singleton {c a : Finset α} {C : Clustering α}
    (hC : C.clusters = {a}) :
    clusterMatchScore c C = fStar c a := by
  apply le_antisymm
  · rw [clusterMatchScore_le_iff (fStar_nonneg c a)]
    intro c' hc'
    rw [Clustering.mem_iff, hC, Finset.mem_singleton] at hc'
    rw [hc']
  · exact fStar_le_clusterMatchScore (by rw [Clustering.mem_iff, hC]; simp)

private lemma clusterMatchScore_of_clusters_eq_pair {c a b : Finset α} {C : Clustering α}
    (hC : C.clusters = {a, b}) :
    clusterMatchScore c C = max (fStar c a) (fStar c b) := by
  apply le_antisymm
  · rw [clusterMatchScore_le_iff (le_max_of_le_left (fStar_nonneg c a))]
    intro c' hc'
    rw [Clustering.mem_iff, hC, Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact fStar_le_clusterMatchScore (by rw [Clustering.mem_iff, hC]; simp)
    · exact fStar_le_clusterMatchScore (by rw [Clustering.mem_iff, hC]; simp)

end ClusterMatchHelpers

section OutliersVsSingletonsFin3

/-- On `Fin 3`, for `C₁ = C₂ = {{0}}`, we have `fStarWO C₁ C₂ = 1` whereas turning the outliers
`{1, 2}` of `C₁` into singleton clusters `{1}`, `{2}` drops the similarity to `1 / 3`. -/
theorem fStarWO_singleton_fin3_singletonizeOutliers :
    let C₁ : Clustering (Fin 3) := Clustering.singleton {0} (Finset.singleton_nonempty 0)
    let C₂ : Clustering (Fin 3) := Clustering.singleton {0} (Finset.singleton_nonempty 0)
    fStarWO C₁ C₂ = 1 ∧ fStarWO (singletonizeOutliers C₁) C₂ = 1 / 3 := by
  intro C₁ C₂
  refine ⟨fStarWO_self C₁, ?_⟩
  have hO₁ : C₁.outliers = ({1, 2} : Finset (Fin 3)) := by
    ext x
    fin_cases x <;> simp [C₁, Clustering.mem_outliers_iff, Clustering.mem_singleton]
  have hO₂ : C₂.outliers = ({1, 2} : Finset (Fin 3)) := hO₁
  have hcl : (singletonizeOutliers C₁).clusters =
      ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) := by
    rw [singletonizeOutliers_def, Clustering.clusters_singleton, hO₁]
    ext c
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨x, rfl | rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨1, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨2, Or.inr rfl, rfl⟩
  have htot1 : (singletonizeOutliers C₁).totalSize = 3 := by
    rw [Clustering.totalSize_def, hcl]
    have h0 : ({0} : Finset (Fin 3)) ∉ ({({1} : Finset (Fin 3)), {2}} : Finset _) := by decide
    have h12 : ({1} : Finset (Fin 3)) ∉ ({({2} : Finset (Fin 3))} : Finset _) := by decide
    rw [Finset.sum_insert h0, Finset.sum_insert h12, Finset.sum_singleton]
    decide
  have htot2 : C₂.totalSize = 1 := by
    rw [Clustering.totalSize_def, Clustering.clusters_singleton, Finset.sum_singleton]
    decide
  have hw12 : asymWeightedFStar (singletonizeOutliers C₁) C₂ = 1 / 3 := by
    rw [asymWeightedFStar_def, htot1, hcl]
    have h0 : ({0} : Finset (Fin 3)) ∉ ({({1} : Finset (Fin 3)), {2}} : Finset _) := by decide
    have h12 : ({1} : Finset (Fin 3)) ∉ ({({2} : Finset (Fin 3))} : Finset _) := by decide
    rw [Finset.sum_insert h0, Finset.sum_insert h12, Finset.sum_singleton]
    have hm0 : clusterMatchScore ({0} : Finset (Fin 3)) C₂ = 1 := by
      rw [clusterMatchScore_of_clusters_eq_singleton (Clustering.clusters_singleton _ _)]
      exact fStar_self (Finset.singleton_nonempty 0)
    have hm1 : clusterMatchScore ({1} : Finset (Fin 3)) C₂ = 0 := by
      rw [clusterMatchScore_of_clusters_eq_singleton (Clustering.clusters_singleton _ _)]
      rw [fStar_eq_zero_iff]
      decide
    have hm2 : clusterMatchScore ({2} : Finset (Fin 3)) C₂ = 0 := by
      rw [clusterMatchScore_of_clusters_eq_singleton (Clustering.clusters_singleton _ _)]
      rw [fStar_eq_zero_iff]
      decide
    rw [hm0, hm1, hm2]
    norm_num
  have hw21 : asymWeightedFStar C₂ (singletonizeOutliers C₁) = 1 := by
    rw [asymWeightedFStar_def, htot2, Clustering.clusters_singleton, Finset.sum_singleton]
    have hmem : ({0} : Finset (Fin 3)) ∈ singletonizeOutliers C₁ :=
      mem_singletonizeOutliers_iff.mpr (Or.inl (by simp [C₁]))
    have hm : clusterMatchScore ({0} : Finset (Fin 3)) (singletonizeOutliers C₁) = 1 :=
      clusterMatchScore_eq_one_iff.mpr ⟨Finset.singleton_nonempty 0, hmem⟩
    rw [hm]
    norm_num
  have ha12 : asymFStarWO (singletonizeOutliers C₁) C₂ = 1 / 3 := by
    rw [asymFStarWO_def, outliers_singletonizeOutliers_eq_empty, fStar_empty_left, hw12]
    norm_num [Finset.card_univ, Fintype.card_fin]
  have ha21 : asymFStarWO C₂ (singletonizeOutliers C₁) = 1 / 3 := by
    rw [asymFStarWO_def, outliers_singletonizeOutliers_eq_empty, fStar_empty_right, hw21, hO₂]
    have hcard : (Finset.univ \ ({1, 2} : Finset (Fin 3))).card = 1 := by decide
    rw [hcard]
    norm_num [Fintype.card_fin]
  rw [fStarWO_def, ha12, ha21]
  norm_num

/-- There exist clusterings on `Fin 3` for which turning outliers into singleton clusters
strictly changes the `fStarWO` similarity (from `1` to `1 / 3`), demonstrating that outliers are
not treated as single-object clusters. -/
theorem exists_fStarWO_ne_singletonizeOutliers :
    ∃ C₁ C₂ : Clustering (Fin 3),
      fStarWO C₁ C₂ = 1 ∧ fStarWO (singletonizeOutliers C₁) C₂ = 1 / 3 ∧
        fStarWO (singletonizeOutliers C₁) C₂ ≠ fStarWO C₁ C₂ := by
  refine ⟨Clustering.singleton {0} (Finset.singleton_nonempty 0),
    Clustering.singleton {0} (Finset.singleton_nonempty 0), ?_⟩
  rcases fStarWO_singleton_fin3_singletonizeOutliers with ⟨h1, h2⟩
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end OutliersVsSingletonsFin3

/-! ### Non-Metricity of $1 - F^*_{wo}$ and $1 - F^*_w$ -/

section NonMetricity

variable {α β : Type*}

/-- Complement dissimilarity $1 - F^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fStarWODist [Fintype α] [DecidableEq α] (C₁ C₂ : Clustering α) : ℝ :=
  1 - fStarWO C₁ C₂

/-- Unfolding lemma for `fStarWODist`. -/
lemma fStarWODist_def [Fintype α] [DecidableEq α] (C₁ C₂ : Clustering α) :
    fStarWODist C₁ C₂ = 1 - fStarWO C₁ C₂ := rfl

/-- `fStarWODist` is nonnegative. -/
lemma fStarWODist_nonneg [Fintype α] [DecidableEq α] (C₁ C₂ : Clustering α) :
    0 ≤ fStarWODist C₁ C₂ := by
  rw [fStarWODist_def]
  linarith [fStarWO_le_one C₁ C₂]

/-- `fStarWODist` is at most `1`. -/
lemma fStarWODist_le_one [Fintype α] [DecidableEq α] (C₁ C₂ : Clustering α) :
    fStarWODist C₁ C₂ ≤ 1 := by
  rw [fStarWODist_def]
  linarith [fStarWO_nonneg C₁ C₂]

/-- `fStarWODist` is symmetric. -/
lemma fStarWODist_comm [Fintype α] [DecidableEq α] (C₁ C₂ : Clustering α) :
    fStarWODist C₁ C₂ = fStarWODist C₂ C₁ := by
  rw [fStarWODist_def, fStarWODist_def, fStarWO_comm]

/-- `fStarWODist C C = 0` on any nonempty finite object set. -/
lemma fStarWODist_self [Fintype α] [DecidableEq α] [Nonempty α] (C : Clustering α) :
    fStarWODist C C = 0 := by
  rw [fStarWODist_def, fStarWO_self C, sub_self]

/-- On a nonempty finite object set, `fStarWODist C₁ C₂ = 0` if and only if `C₁ = C₂`. -/
lemma fStarWODist_eq_zero_iff [Fintype α] [DecidableEq α] [Nonempty α] (C₁ C₂ : Clustering α) :
    fStarWODist C₁ C₂ = 0 ↔ C₁ = C₂ := by
  rw [fStarWODist_def, sub_eq_zero, eq_comm]
  exact fStarWO_eq_one_iff C₁ C₂

/-- `fStarWODist` is invariant under object bijections. -/
@[simp]
lemma fStarWODist_map_equiv [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (C₁ C₂ : Clustering α) :
    fStarWODist (C₁.map e.toEmbedding) (C₂.map e.toEmbedding) = fStarWODist C₁ C₂ := by
  rw [fStarWODist_def, fStarWODist_def, fStarWO_map_equiv]

/-- Complement dissimilarity $1 - F^*_w(\mathcal{C}^{(1)}, \mathcal{C}^{(2)})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fStarWDist [DecidableEq α] (C₁ C₂ : Clustering α) : ℝ :=
  1 - symWeightedFStar C₁ C₂

/-- Unfolding lemma for `fStarWDist`. -/
lemma fStarWDist_def [DecidableEq α] (C₁ C₂ : Clustering α) :
    fStarWDist C₁ C₂ = 1 - symWeightedFStar C₁ C₂ := rfl

/-- `fStarWDist` is nonnegative. -/
lemma fStarWDist_nonneg [DecidableEq α] (C₁ C₂ : Clustering α) :
    0 ≤ fStarWDist C₁ C₂ := by
  rw [fStarWDist_def]
  linarith [symWeightedFStar_le_one C₁ C₂]

/-- `fStarWDist` is at most `1`. -/
lemma fStarWDist_le_one [DecidableEq α] (C₁ C₂ : Clustering α) :
    fStarWDist C₁ C₂ ≤ 1 := by
  rw [fStarWDist_def]
  linarith [symWeightedFStar_nonneg C₁ C₂]

/-- `fStarWDist` is symmetric. -/
lemma fStarWDist_comm [DecidableEq α] (C₁ C₂ : Clustering α) :
    fStarWDist C₁ C₂ = fStarWDist C₂ C₁ := by
  rw [fStarWDist_def, fStarWDist_def, symWeightedFStar_comm]

/-- `fStarWDist` vanishes on the diagonal whenever `C` is nonempty. -/
lemma fStarWDist_self [DecidableEq α] {C : Clustering α} (hC : C.clusters.Nonempty) :
    fStarWDist C C = 0 := by
  rw [fStarWDist_def, symWeightedFStar_self hC, sub_self]

/-- `fStarWDist` is invariant under injective object embeddings. -/
@[simp]
lemma fStarWDist_map [DecidableEq α] [DecidableEq β] (f : α ↪ β) (C₁ C₂ : Clustering α) :
    fStarWDist (C₁.map f) (C₂.map f) = fStarWDist C₁ C₂ := by
  rw [fStarWDist_def, fStarWDist_def, symWeightedFStar_map]

/-- When neither clustering has outliers on a nonempty finite object set, `1 - F^*_w` coincides
with `1 - F^*_{wo}`. -/
theorem fStarWDist_eq_fStarWODist_of_outliers_eq_empty [Fintype α] [DecidableEq α] [Nonempty α]
    {C₁ C₂ : Clustering α} (hO₁ : C₁.outliers = ∅) (hO₂ : C₂.outliers = ∅) :
    fStarWDist C₁ C₂ = fStarWODist C₁ C₂ := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hpos
  have ha12 : asymFStarWO C₁ C₂ = asymWeightedFStar C₁ C₂ := by
    rw [asymFStarWO_def, hO₁]
    simp [hne]
  have ha21 : asymFStarWO C₂ C₁ = asymWeightedFStar C₂ C₁ := by
    rw [asymFStarWO_def, hO₂]
    simp [hne]
  rw [fStarWDist_def, fStarWODist_def, fStarWO_def, symWeightedFStar_def, ha12, ha21]

/-- On the all-outlier empty clustering `∅` over a nonempty finite universe `α`, `fStarWODist ∅ ∅`
equals `Finset.jaccardDist Finset.univ Finset.univ` (both evaluating to `0`). Unlike
`Finset.jaccardMetricSpace`, which equips `Finset α` with a genuine `MetricSpace` via
`Finset.jaccardDist`, `not_exists_pseudoMetricSpace_fStarWODist` shows that `fStarWODist` fails the
triangle inequality on `Clustering α` as soon as $|α| \ge 3$. -/
theorem fStarWODist_empty_empty [Fintype α] [DecidableEq α] [Nonempty α] :
    fStarWODist (∅ : Clustering α) ∅ =
      Finset.jaccardDist (Finset.univ : Finset α) Finset.univ := by
  rw [fStarWODist_self, Finset.jaccardDist_self]

/-- On single-cluster clusterings `Clustering.singleton A hA` and `Clustering.singleton B hB`,
`fStarWDist` coincides with `Finset.jaccardDist A B` (the metric underlying
`Finset.jaccardMetricSpace`). By contrast, `not_exists_pseudoMetricSpace_fStarWDist` shows that
this metricity breaks down once multi-cluster configurations are allowed on $|α| \ge 3$. -/
theorem fStarWDist_singleton_singleton [DecidableEq α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    fStarWDist (Clustering.singleton A hA) (Clustering.singleton B hB) =
      Finset.jaccardDist A B := by
  have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hw12 : asymWeightedFStar (Clustering.singleton A hA) (Clustering.singleton B hB) =
      Finset.jaccardSimilarity A B := by
    rw [asymWeightedFStar_def, Clustering.totalSize_def, Clustering.clusters_singleton,
      Finset.sum_singleton, Finset.sum_singleton, div_self hApos, one_mul,
      clusterMatchScore_of_clusters_eq_singleton (Clustering.clusters_singleton B hB)]
    exact fStar_eq_jaccardSimilarity_of_nonempty (hA.mono Finset.subset_union_left)
  have hw21 : asymWeightedFStar (Clustering.singleton B hB) (Clustering.singleton A hA) =
      Finset.jaccardSimilarity A B := by
    rw [asymWeightedFStar_def, Clustering.totalSize_def, Clustering.clusters_singleton,
      Finset.sum_singleton, Finset.sum_singleton, div_self hBpos, one_mul,
      clusterMatchScore_of_clusters_eq_singleton (Clustering.clusters_singleton A hA),
      Finset.jaccardSimilarity_comm A B]
    exact fStar_eq_jaccardSimilarity_of_nonempty (hB.mono Finset.subset_union_left)
  rw [fStarWDist_def, symWeightedFStar_def, hw12, hw21, Finset.jaccardDist_def]
  ring

/-- Embedding outlier-free clusterings from `β` into a larger nonempty finite type `α` scales
`fStarWODist` by `|β| / |α|`, because all elements outside the image of `f` become shared
outliers. -/
theorem fStarWODist_map_of_outliers_eq_empty [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : β ↪ α) {C₁ C₂ : Clustering β} (hO₁ : C₁.outliers = ∅) (hO₂ : C₂.outliers = ∅)
    (hpos : 0 < Fintype.card α) :
    fStarWODist (C₁.map f) (C₂.map f) =
      ((Fintype.card β : ℝ) / (Fintype.card α : ℝ)) * fStarWODist C₁ C₂ := by
  have hcov₁ : C₁.covered = Finset.univ := by
    rw [← C₁.univ_sdiff_outliers, hO₁, Finset.sdiff_empty]
  have hcov₂ : C₂.covered = Finset.univ := by
    rw [← C₂.univ_sdiff_outliers, hO₂, Finset.sdiff_empty]
  have hOmap₁ : (C₁.map f).outliers = Finset.univ \ (Finset.univ.map f) := by
    rw [Clustering.outliers_def, Clustering.covered_map, hcov₁]
  have hOmap₂ : (C₂.map f).outliers = Finset.univ \ (Finset.univ.map f) := by
    rw [Clustering.outliers_def, Clustering.covered_map, hcov₂]
  set O := Finset.univ \ (Finset.univ.map f)
  have hsub : Finset.univ.map f ⊆ Finset.univ := Finset.subset_univ _
  have hle : Fintype.card β ≤ Fintype.card α := by
    simpa [Finset.card_map, Finset.card_univ] using Finset.card_le_card hsub
  have hOcard : (O.card : ℝ) = (Fintype.card α : ℝ) - (Fintype.card β : ℝ) := by
    have hnat : O.card = Fintype.card α - Fintype.card β := by
      simp [O, Finset.card_sdiff_of_subset hsub, Finset.card_map, Finset.card_univ]
    rw [hnat, Nat.cast_sub hle]
  have hcovcard : ((Finset.univ \ O).card : ℝ) = (Fintype.card β : ℝ) := by
    have hnat : (Finset.univ \ O).card = Fintype.card β := by
      have hset : Finset.univ \ O = Finset.univ.map f := by
        ext x
        simp [O]
      rw [hset, Finset.card_map, Finset.card_univ]
    rw [hnat]
  have hOterm :
      ((O.card : ℝ) / (Fintype.card α : ℝ)) * fStar O O =
        ((Fintype.card α : ℝ) - (Fintype.card β : ℝ)) / (Fintype.card α : ℝ) := by
    by_cases hOne : O.Nonempty
    · rw [fStar_self hOne, mul_one, hOcard]
    · rw [Finset.not_nonempty_iff_eq_empty] at hOne
      have hO0 : O.card = 0 := Finset.card_eq_zero.mpr hOne
      have hO0R : (O.card : ℝ) = 0 := by exact_mod_cast hO0
      rw [hO0R] at hOcard
      rw [hO0R, zero_div, zero_mul, ← hOcard, zero_div]
  have ha12 : asymFStarWO (C₁.map f) (C₂.map f) =
      ((Fintype.card α : ℝ) - (Fintype.card β : ℝ)) / (Fintype.card α : ℝ) +
        ((Fintype.card β : ℝ) / (Fintype.card α : ℝ)) * asymWeightedFStar C₁ C₂ := by
    rw [asymFStarWO_def, hOmap₁, hOmap₂, hOterm, hcovcard, asymWeightedFStar_map]
  have ha21 : asymFStarWO (C₂.map f) (C₁.map f) =
      ((Fintype.card α : ℝ) - (Fintype.card β : ℝ)) / (Fintype.card α : ℝ) +
        ((Fintype.card β : ℝ) / (Fintype.card α : ℝ)) * asymWeightedFStar C₂ C₁ := by
    rw [asymFStarWO_def, hOmap₁, hOmap₂, hOterm, hcovcard, asymWeightedFStar_map]
  have hneα : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hpos)
  by_cases hβ : Nonempty β
  · have hw : symWeightedFStar C₁ C₂ = fStarWO C₁ C₂ := by
      have h12 : asymFStarWO C₁ C₂ = asymWeightedFStar C₁ C₂ := by
        rw [asymFStarWO_def, hO₁]
        have hneβ : (Fintype.card β : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
        simp [hneβ]
      have h21 : asymFStarWO C₂ C₁ = asymWeightedFStar C₂ C₁ := by
        rw [asymFStarWO_def, hO₂]
        have hneβ : (Fintype.card β : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
        simp [hneβ]
      rw [fStarWO_def, symWeightedFStar_def, h12, h21]
    rw [fStarWODist_def, fStarWODist_def, fStarWO_def, ha12, ha21]
    have hsym : (1 / 2 : ℝ) * asymWeightedFStar C₁ C₂ + (1 / 2 : ℝ) * asymWeightedFStar C₂ C₁ =
        fStarWO C₁ C₂ := by
      rw [← symWeightedFStar_def, hw]
    rw [← hsym]
    field_simp
    ring
  · rw [not_nonempty_iff] at hβ
    have hβ0 : Fintype.card β = 0 := Fintype.card_eq_zero
    have hC₁e : C₁ = ∅ := by
      ext c
      simp only [Clustering.clusters_empty, Finset.notMem_empty, iff_false]
      intro hc
      obtain ⟨x, _⟩ := C₁.nonempty_mem c hc
      exact hβ.false x
    have hC₂e : C₂ = ∅ := by
      ext c
      simp only [Clustering.clusters_empty, Finset.notMem_empty, iff_false]
      intro hc
      obtain ⟨x, _⟩ := C₂.nonempty_mem c hc
      exact hβ.false x
    rw [fStarWODist_def, fStarWO_def, ha12, ha21, hC₁e, hC₂e, asymWeightedFStar_empty_left]
    simp only [hβ0, Nat.cast_zero, sub_zero, zero_div, zero_mul, add_zero]
    rw [div_self hneα]
    norm_num

/-- First clustering on `Fin 3` in the triangle-inequality counterexample: `{{0, 1, 2}}`. -/
@[expose, nolint defsWithUnderscore]
def metricC1 : Clustering (Fin 3) where
  clusters := {({0, 1, 2} : Finset (Fin 3))}
  nonempty_mem c hc := by
    rw [Finset.mem_singleton] at hc
    rw [hc]
    exact ⟨0, by simp⟩

/-- Unfolding lemma for `metricC1`. -/
lemma metricC1_def : metricC1.clusters = {({0, 1, 2} : Finset (Fin 3))} := rfl

/-- Second clustering on `Fin 3` in the triangle-inequality counterexample: `{{0}, {0, 1, 2}}`. -/
@[expose, nolint defsWithUnderscore]
def metricC2 : Clustering (Fin 3) where
  clusters := {({0} : Finset (Fin 3)), {0, 1, 2}}
  nonempty_mem c hc := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact Finset.singleton_nonempty 0
    · exact ⟨0, by simp⟩

/-- Unfolding lemma for `metricC2`. -/
lemma metricC2_def : metricC2.clusters = {({0} : Finset (Fin 3)), {0, 1, 2}} := rfl

/-- Third clustering on `Fin 3` in the triangle-inequality counterexample: `{{0}, {1, 2}}`. -/
@[expose, nolint defsWithUnderscore]
def metricC3 : Clustering (Fin 3) where
  clusters := {({0} : Finset (Fin 3)), {1, 2}}
  nonempty_mem c hc := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact Finset.singleton_nonempty 0
    · exact ⟨1, by simp⟩

/-- Unfolding lemma for `metricC3`. -/
lemma metricC3_def : metricC3.clusters = {({0} : Finset (Fin 3)), {1, 2}} := rfl

/-- `metricC1` has no outliers. -/
@[simp]
theorem outliers_metricC1 : metricC1.outliers = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Clustering.mem_outliers_iff] at hx
  have hmem : ({0, 1, 2} : Finset (Fin 3)) ∈ metricC1 := by
    rw [Clustering.mem_iff, metricC1_def]
    exact Finset.mem_singleton_self _
  have hx012 : x ∈ ({0, 1, 2} : Finset (Fin 3)) := by fin_cases x <;> decide
  exact hx {0, 1, 2} hmem hx012

/-- `metricC2` has no outliers. -/
@[simp]
theorem outliers_metricC2 : metricC2.outliers = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Clustering.mem_outliers_iff] at hx
  have hmem : ({0, 1, 2} : Finset (Fin 3)) ∈ metricC2 := by
    rw [Clustering.mem_iff, metricC2_def]
    simp
  have hx012 : x ∈ ({0, 1, 2} : Finset (Fin 3)) := by fin_cases x <;> decide
  exact hx {0, 1, 2} hmem hx012

/-- `metricC3` has no outliers. -/
@[simp]
theorem outliers_metricC3 : metricC3.outliers = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Clustering.mem_outliers_iff] at hx
  fin_cases x
  · have hmem : ({0} : Finset (Fin 3)) ∈ metricC3 := by
      rw [Clustering.mem_iff, metricC3_def]; simp
    exact hx {0} hmem (Finset.mem_singleton_self 0)
  · have hmem : ({1, 2} : Finset (Fin 3)) ∈ metricC3 := by
      rw [Clustering.mem_iff, metricC3_def]; simp
    exact hx {1, 2} hmem (by decide)
  · have hmem : ({1, 2} : Finset (Fin 3)) ∈ metricC3 := by
      rw [Clustering.mem_iff, metricC3_def]; simp
    exact hx {1, 2} hmem (by decide)

private lemma totalSize_metricC1 : metricC1.totalSize = 3 := by
  rw [Clustering.totalSize_def, metricC1_def, Finset.sum_singleton]
  decide

private lemma totalSize_metricC2 : metricC2.totalSize = 4 := by
  rw [Clustering.totalSize_def, metricC2_def]
  have hne : ({0} : Finset (Fin 3)) ∉ ({({0, 1, 2} : Finset (Fin 3))} : Finset _) := by decide
  rw [Finset.sum_insert hne, Finset.sum_singleton]
  decide

private lemma totalSize_metricC3 : metricC3.totalSize = 3 := by
  rw [Clustering.totalSize_def, metricC3_def]
  have hne : ({0} : Finset (Fin 3)) ∉ ({({1, 2} : Finset (Fin 3))} : Finset _) := by decide
  rw [Finset.sum_insert hne, Finset.sum_singleton]
  decide

private lemma fStar_0_012 : fStar ({0} : Finset (Fin 3)) {0, 1, 2} = 1 / 3 := by
  rw [fStar_def, show (({0} : Finset (Fin 3)) ∩ {0, 1, 2}).card = 1 by decide,
    show (({0} : Finset (Fin 3)) ∪ {0, 1, 2}).card = 3 by decide]
  norm_num

private lemma fStar_012_0 : fStar ({0, 1, 2} : Finset (Fin 3)) {0} = 1 / 3 := by
  rw [fStar_comm, fStar_0_012]

private lemma fStar_0_12 : fStar ({0} : Finset (Fin 3)) {1, 2} = 0 := by
  rw [fStar_eq_zero_iff]
  decide

private lemma fStar_12_0 : fStar ({1, 2} : Finset (Fin 3)) {0} = 0 := by
  rw [fStar_comm, fStar_0_12]

private lemma fStar_12_012 : fStar ({1, 2} : Finset (Fin 3)) {0, 1, 2} = 2 / 3 := by
  rw [fStar_def, show (({1, 2} : Finset (Fin 3)) ∩ {0, 1, 2}).card = 2 by decide,
    show (({1, 2} : Finset (Fin 3)) ∪ {0, 1, 2}).card = 3 by decide]
  norm_num

private lemma fStar_012_12 : fStar ({0, 1, 2} : Finset (Fin 3)) {1, 2} = 2 / 3 := by
  rw [fStar_comm, fStar_12_012]

private lemma symWeightedFStar_metricC1_metricC2 :
    symWeightedFStar metricC1 metricC2 = 11 / 12 := by
  have hw12 : asymWeightedFStar metricC1 metricC2 = 1 := by
    rw [asymWeightedFStar_def, totalSize_metricC1, metricC1_def, Finset.sum_singleton]
    have hm : clusterMatchScore ({0, 1, 2} : Finset (Fin 3)) metricC2 = 1 := by
      rw [clusterMatchScore_of_clusters_eq_pair metricC2_def, fStar_012_0,
        fStar_self ⟨0, by simp⟩]
      norm_num
    rw [hm]
    have hc : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    rw [hc]
    norm_num
  have hw21 : asymWeightedFStar metricC2 metricC1 = 5 / 6 := by
    rw [asymWeightedFStar_def, totalSize_metricC2, metricC2_def]
    have hne : ({0} : Finset (Fin 3)) ∉ ({({0, 1, 2} : Finset (Fin 3))} : Finset _) := by decide
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    have hm0 : clusterMatchScore ({0} : Finset (Fin 3)) metricC1 = 1 / 3 := by
      rw [clusterMatchScore_of_clusters_eq_singleton metricC1_def, fStar_0_012]
    have hm012 : clusterMatchScore ({0, 1, 2} : Finset (Fin 3)) metricC1 = 1 := by
      rw [clusterMatchScore_of_clusters_eq_singleton metricC1_def, fStar_self ⟨0, by simp⟩]
    rw [hm0, hm012, show ({0} : Finset (Fin 3)).card = 1 by decide,
      show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide]
    norm_num
  rw [symWeightedFStar_def, hw12, hw21]
  norm_num

private lemma symWeightedFStar_metricC2_metricC3 :
    symWeightedFStar metricC2 metricC3 = 55 / 72 := by
  have hw23 : asymWeightedFStar metricC2 metricC3 = 3 / 4 := by
    rw [asymWeightedFStar_def, totalSize_metricC2, metricC2_def]
    have hne : ({0} : Finset (Fin 3)) ∉ ({({0, 1, 2} : Finset (Fin 3))} : Finset _) := by decide
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    have hm0 : clusterMatchScore ({0} : Finset (Fin 3)) metricC3 = 1 := by
      rw [clusterMatchScore_of_clusters_eq_pair metricC3_def,
        fStar_self (Finset.singleton_nonempty 0), fStar_0_12]
      norm_num
    have hm012 : clusterMatchScore ({0, 1, 2} : Finset (Fin 3)) metricC3 = 2 / 3 := by
      rw [clusterMatchScore_of_clusters_eq_pair metricC3_def, fStar_012_0, fStar_012_12]
      norm_num
    rw [hm0, hm012, show ({0} : Finset (Fin 3)).card = 1 by decide,
      show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide]
    norm_num
  have hw32 : asymWeightedFStar metricC3 metricC2 = 7 / 9 := by
    rw [asymWeightedFStar_def, totalSize_metricC3, metricC3_def]
    have hne : ({0} : Finset (Fin 3)) ∉ ({({1, 2} : Finset (Fin 3))} : Finset _) := by decide
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    have hm0 : clusterMatchScore ({0} : Finset (Fin 3)) metricC2 = 1 := by
      rw [clusterMatchScore_of_clusters_eq_pair metricC2_def,
        fStar_self (Finset.singleton_nonempty 0), fStar_0_012]
      norm_num
    have hm12 : clusterMatchScore ({1, 2} : Finset (Fin 3)) metricC2 = 2 / 3 := by
      rw [clusterMatchScore_of_clusters_eq_pair metricC2_def, fStar_12_0, fStar_12_012]
      norm_num
    rw [hm0, hm12, show ({0} : Finset (Fin 3)).card = 1 by decide,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
    norm_num
  rw [symWeightedFStar_def, hw23, hw32]
  norm_num

private lemma symWeightedFStar_metricC1_metricC3 :
    symWeightedFStar metricC1 metricC3 = 11 / 18 := by
  have hw13 : asymWeightedFStar metricC1 metricC3 = 2 / 3 := by
    rw [asymWeightedFStar_def, totalSize_metricC1, metricC1_def, Finset.sum_singleton]
    have hm012 : clusterMatchScore ({0, 1, 2} : Finset (Fin 3)) metricC3 = 2 / 3 := by
      rw [clusterMatchScore_of_clusters_eq_pair metricC3_def, fStar_012_0, fStar_012_12]
      norm_num
    rw [hm012, show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide]
    norm_num
  have hw31 : asymWeightedFStar metricC3 metricC1 = 5 / 9 := by
    rw [asymWeightedFStar_def, totalSize_metricC3, metricC3_def]
    have hne : ({0} : Finset (Fin 3)) ∉ ({({1, 2} : Finset (Fin 3))} : Finset _) := by decide
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    have hm0 : clusterMatchScore ({0} : Finset (Fin 3)) metricC1 = 1 / 3 := by
      rw [clusterMatchScore_of_clusters_eq_singleton metricC1_def, fStar_0_012]
    have hm12 : clusterMatchScore ({1, 2} : Finset (Fin 3)) metricC1 = 2 / 3 := by
      rw [clusterMatchScore_of_clusters_eq_singleton metricC1_def, fStar_12_012]
    rw [hm0, hm12, show ({0} : Finset (Fin 3)).card = 1 by decide,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
    norm_num
  rw [symWeightedFStar_def, hw13, hw31]
  norm_num

/-- Exact value `fStarWDist metricC1 metricC2 = 1 / 12`. -/
theorem fStarWDist_metricC1_metricC2 : fStarWDist metricC1 metricC2 = 1 / 12 := by
  rw [fStarWDist_def, symWeightedFStar_metricC1_metricC2]
  norm_num

/-- Exact value `fStarWDist metricC2 metricC3 = 17 / 72`. -/
theorem fStarWDist_metricC2_metricC3 : fStarWDist metricC2 metricC3 = 17 / 72 := by
  rw [fStarWDist_def, symWeightedFStar_metricC2_metricC3]
  norm_num

/-- Exact value `fStarWDist metricC1 metricC3 = 7 / 18`. -/
theorem fStarWDist_metricC1_metricC3 : fStarWDist metricC1 metricC3 = 7 / 18 := by
  rw [fStarWDist_def, symWeightedFStar_metricC1_metricC3]
  norm_num

/-- Exact value `fStarWODist metricC1 metricC2 = 1 / 12`. -/
theorem fStarWODist_metricC1_metricC2 : fStarWODist metricC1 metricC2 = 1 / 12 := by
  rw [← fStarWDist_eq_fStarWODist_of_outliers_eq_empty outliers_metricC1 outliers_metricC2]
  exact fStarWDist_metricC1_metricC2

/-- Exact value `fStarWODist metricC2 metricC3 = 17 / 72`. -/
theorem fStarWODist_metricC2_metricC3 : fStarWODist metricC2 metricC3 = 17 / 72 := by
  rw [← fStarWDist_eq_fStarWODist_of_outliers_eq_empty outliers_metricC2 outliers_metricC3]
  exact fStarWDist_metricC2_metricC3

/-- Exact value `fStarWODist metricC1 metricC3 = 7 / 18`. -/
theorem fStarWODist_metricC1_metricC3 : fStarWODist metricC1 metricC3 = 7 / 18 := by
  rw [← fStarWDist_eq_fStarWODist_of_outliers_eq_empty outliers_metricC1 outliers_metricC3]
  exact fStarWDist_metricC1_metricC3

/-- `fStarWODist` violates the triangle inequality on `metricC1`, `metricC2`, `metricC3`
since `1 / 12 + 17 / 72 = 23 / 72 < 28 / 72 = 7 / 18`. -/
theorem fStarWODist_triangle_counterexample :
    fStarWODist metricC1 metricC2 + fStarWODist metricC2 metricC3 <
      fStarWODist metricC1 metricC3 := by
  rw [fStarWODist_metricC1_metricC2, fStarWODist_metricC2_metricC3, fStarWODist_metricC1_metricC3]
  norm_num

/-- `fStarWDist` violates the triangle inequality on `metricC1`, `metricC2`, `metricC3`
since `1 / 12 + 17 / 72 = 23 / 72 < 28 / 72 = 7 / 18`. -/
theorem fStarWDist_triangle_counterexample :
    fStarWDist metricC1 metricC2 + fStarWDist metricC2 metricC3 <
      fStarWDist metricC1 metricC3 := by
  rw [fStarWDist_metricC1_metricC2, fStarWDist_metricC2_metricC3, fStarWDist_metricC1_metricC3]
  norm_num

private noncomputable def fin3Embed {α : Type*} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    Fin 3 ↪ α :=
  (Fin.castLEEmb hcard).trans (Fintype.equivFin α).symm.toEmbedding

/-- For any finite object type `α` with `|α| ≥ 3`, `fStarWODist` ($1 - F^*_{wo}$) cannot be the
distance function of a `PseudoMetricSpace` on `Clustering α`. -/
theorem not_exists_pseudoMetricSpace_fStarWODist [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) :
    ¬ ∃ m : PseudoMetricSpace (Clustering α),
      ∀ C₁ C₂ : Clustering α, @dist (Clustering α) m.toDist C₁ C₂ = fStarWODist C₁ C₂ := by
  rintro ⟨m, hdist⟩
  let f : Fin 3 ↪ α := fin3Embed hcard
  have hpos : 0 < Fintype.card α := lt_of_lt_of_le (by norm_num) hcard
  have htri : @dist (Clustering α) m.toDist (metricC1.map f) (metricC3.map f) ≤
      @dist (Clustering α) m.toDist (metricC1.map f) (metricC2.map f) +
        @dist (Clustering α) m.toDist (metricC2.map f) (metricC3.map f) :=
    m.dist_triangle (metricC1.map f) (metricC2.map f) (metricC3.map f)
  rw [hdist, hdist, hdist] at htri
  rw [fStarWODist_map_of_outliers_eq_empty f outliers_metricC1 outliers_metricC3 hpos,
    fStarWODist_map_of_outliers_eq_empty f outliers_metricC1 outliers_metricC2 hpos,
    fStarWODist_map_of_outliers_eq_empty f outliers_metricC2 outliers_metricC3 hpos] at htri
  have hscale : (0 : ℝ) < (Fintype.card (Fin 3) : ℝ) / (Fintype.card α : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact div_pos (by norm_num) (Nat.cast_pos.mpr hpos)
  nlinarith [fStarWODist_triangle_counterexample]

/-- For any finite object type `α` with `|α| ≥ 3`, `fStarWODist` ($1 - F^*_{wo}$) cannot be the
distance function of a `MetricSpace` on `Clustering α`. -/
theorem not_exists_metricSpace_fStarWODist [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) :
    ¬ ∃ m : MetricSpace (Clustering α),
      ∀ C₁ C₂ : Clustering α, @dist (Clustering α) m.toDist C₁ C₂ = fStarWODist C₁ C₂ := by
  rintro ⟨m, hdist⟩
  exact not_exists_pseudoMetricSpace_fStarWODist hcard ⟨m.toPseudoMetricSpace, hdist⟩

/-- For any finite object type `α` with `|α| ≥ 3`, `fStarWDist` ($1 - F^*_w$) cannot be the
distance function of a `PseudoMetricSpace` on `Clustering α`. -/
theorem not_exists_pseudoMetricSpace_fStarWDist [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) :
    ¬ ∃ m : PseudoMetricSpace (Clustering α),
      ∀ C₁ C₂ : Clustering α, @dist (Clustering α) m.toDist C₁ C₂ = fStarWDist C₁ C₂ := by
  rintro ⟨m, hdist⟩
  let f : Fin 3 ↪ α := fin3Embed hcard
  have htri : @dist (Clustering α) m.toDist (metricC1.map f) (metricC3.map f) ≤
      @dist (Clustering α) m.toDist (metricC1.map f) (metricC2.map f) +
        @dist (Clustering α) m.toDist (metricC2.map f) (metricC3.map f) :=
    m.dist_triangle (metricC1.map f) (metricC2.map f) (metricC3.map f)
  rw [hdist, hdist, hdist, fStarWDist_map, fStarWDist_map, fStarWDist_map] at htri
  linarith [fStarWDist_triangle_counterexample]

/-- For any finite object type `α` with `|α| ≥ 3`, `fStarWDist` ($1 - F^*_w$) cannot be the
distance function of a `MetricSpace` on `Clustering α`. -/
theorem not_exists_metricSpace_fStarWDist [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) :
    ¬ ∃ m : MetricSpace (Clustering α),
      ∀ C₁ C₂ : Clustering α, @dist (Clustering α) m.toDist C₁ C₂ = fStarWDist C₁ C₂ := by
  rintro ⟨m, hdist⟩
  exact not_exists_pseudoMetricSpace_fStarWDist hcard ⟨m.toPseudoMetricSpace, hdist⟩

end NonMetricity

end Papers.arxiv_2602_14855
