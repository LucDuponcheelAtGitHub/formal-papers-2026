module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.TopEigenvector
public import Papers.arxiv_2605_09471.Setup
public import Papers.arxiv_2605_09471.TwoClusterOracle

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Real.Basic

/-!
# Simulation Baseline Estimators: Equal-Sample Oracle and Modified Clustering

Formalizes the equal-sample oracle baseline estimator (Eq. (5.1),
`synthetic-experiments.tex:38-41`, `155-167`) and the modified clustering-based estimator
(Algorithm 3, `supp-sec-5.tex:6-58`) from `arXiv:2605.09471v1` under
standard Lean axioms:

1. **Equal-sample oracle baseline estimator**:
   `equalSamplePooledEstimator`, `equalSampleOracleSubsetObj`, `equalSampleOracleSubset`,
   `equalSampleOracleEstimator`, continuity and Borel measurability, the true two-cluster subset
   simplification (`equalSampleOracleSubsetObj_twoCluster_all_aligned` and
   `equalSampleOracleSubsetObj_twoCluster_reduction`), the algebraic two-option criterion
   (`equalSampleOracleSubsetObj_twoCluster_twoOption_le_iff`), and the counterexample
   `twoClusterOracleReduction_partial_pool_counterexample` showing partial second-cluster pooling
   can strictly beat both `{0, ..., ⌊m/2⌋}` and `{0, ..., m}`.
2. **Modified clustering-based estimator**:
   `projDim`, `weightedSourceMean`, `weightedSourceCov`, `topKEigenvectors` (with exact
   eigenvector and column-orthonormality identities), `clusterMemberSubset`, `clusterCentroid`,
   `kMeansObj`, canonical Borel-measurable `kMeansPartition`, `clusterSampleSize`, `clusterMean`,
   `clusterDist`, `baseClusterIdx`, `clusteringClusterThreshold`, `integrableClusterDomains`,
   `modifiedClusteringEstimatorOfProj` (with joint Borel measurability),
   `modifiedClusteringEstimator` (and its `K = 1` reduction `modifiedClusteringEstimator_k_eq_one`),
   and the Borel-measurable two-cluster variant `modifiedClusteringTwoClusterEstimator`.

## Source correspondence

- `JMLR-sections/synthetic-experiments.tex`:
  - Eq. (5.1) (lines 38–41): `equalSamplePooledEstimator`,
    `equalSampleOracleSubsetObj`, `equalSampleOracleSubset`, `equalSampleOracleEstimator`.
  - Two-cluster oracle simplification (lines 155–167):
    `equalSampleOracleSubsetObj_twoCluster_all_aligned`,
    `equalSampleOracleSubsetObj_twoCluster_reduction`,
    `equalSampleOracleSubsetObj_twoCluster_twoOption_le_iff`,
    `twoClusterOracleReduction_partial_pool_counterexample`.
- `JMLR-supp/supp-sec-5.tex`:
  - Algorithm 3 (lines 6–58): `projDim`, `weightedSourceMean`,
    `weightedSourceCov`, `topKEigenvectors`, `clusterMemberSubset`, `clusterCentroid`,
    `kMeansObj`, `kMeansPartition`, `clusterSampleSize`, `clusterMean`, `clusterDist`,
    `baseClusterIdx`, `clusteringClusterThreshold`, `integrableClusterDomains`,
    `modifiedClusteringEstimatorOfProj`, `modifiedClusteringEstimator`,
    `modifiedClusteringTwoClusterEstimator`.

## Formalization notes

1. In `synthetic-experiments.tex:157-167`, the text asserts that in the equal-sample two-cluster
   configuration with `G₁ = {1, ..., ⌊m/2⌋}`, Eq. (5.1) reduces to just two
   candidate subsets `{0, ..., m}` and `{0, ..., ⌊m/2⌋}`. In fact, pooling all target-aligned
   sources improves the objective (`equalSampleOracleSubsetObj_twoCluster_all_aligned`), reducing
   the `2^m`-subset search to `m - |G₁| + 1` candidate sizes `0 ≤ b ≤ |G₁ᶜ|`, whereas an
   intermediate `b` can strictly beat both endpoints: at `m = 4, d = 1, n = 1, Δ = 1`, pooling
   one source from the second cluster gives MSE `5 / 16 < 1 / 3 < 9 / 25`
   (`twoClusterOracleReduction_partial_pool_counterexample`).
2. In `supp-sec-5.tex:29,39`, `N_j := \sum_{k \in S_j} n_j`
   and `I = \{0\} \cup S_j` are formalized with the intended indices `n_k` (`clusterSampleSize`)
   and `S_{j_0}` (`integrableClusterDomains` with `baseClusterIdx`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

section ArgminHelpers

private def finArgminIdx {α : Type*} [Fintype α] (A : Finset α) (hA : A.Nonempty)
    (f : α → ℝ) : Fin (Fintype.card α) :=
  let := Classical.propDecidable
  let e := (Fintype.equivFin α).symm
  let S : Finset (Fin (Fintype.card α)) :=
    Finset.univ.filter fun idx ↦ e idx ∈ A ∧ ∀ j, e j ∈ A → f (e idx) ≤ f (e j)
  have hS : S.Nonempty := by
    obtain ⟨a, haA, ha_min⟩ := Finset.exists_min_image A f hA
    refine ⟨Fintype.equivFin α a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [e] using haA
    · intro j hj
      simpa [e] using ha_min (e j) hj
  S.min' hS

private lemma finArgminIdx_spec {α : Type*} [Fintype α] (A : Finset α) (hA : A.Nonempty)
    (f : α → ℝ) :
    let e := (Fintype.equivFin α).symm
    (e (finArgminIdx A hA f) ∈ A ∧
        ∀ j, e j ∈ A → f (e (finArgminIdx A hA f)) ≤ f (e j)) ∧
      ∀ idx, (e idx ∈ A ∧ ∀ j, e j ∈ A → f (e idx) ≤ f (e j)) →
        finArgminIdx A hA f ≤ idx := by
  let := Classical.propDecidable
  let e := (Fintype.equivFin α).symm
  let S : Finset (Fin (Fintype.card α)) :=
    Finset.univ.filter fun idx ↦ e idx ∈ A ∧ ∀ j, e j ∈ A → f (e idx) ≤ f (e j)
  have hS : S.Nonempty := by
    obtain ⟨a, haA, ha_min⟩ := Finset.exists_min_image A f hA
    refine ⟨Fintype.equivFin α a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [e] using haA
    · intro j hj
      simpa [e] using ha_min (e j) hj
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun idx hidx ↦ ?_⟩
  exact Finset.min'_le S idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩)

private def finArgmin {α : Type*} [Fintype α] (A : Finset α) (hA : A.Nonempty)
    (f : α → ℝ) : α :=
  (Fintype.equivFin α).symm (finArgminIdx A hA f)

private lemma finArgmin_mem {α : Type*} [Fintype α] (A : Finset α) (hA : A.Nonempty)
    (f : α → ℝ) : finArgmin A hA f ∈ A :=
  (finArgminIdx_spec A hA f).1.1

private lemma finArgmin_le {α : Type*} [Fintype α] (A : Finset α) (hA : A.Nonempty)
    (f : α → ℝ) {a : α} (ha : a ∈ A) : f (finArgmin A hA f) ≤ f a := by
  have hle := (finArgminIdx_spec A hA f).1.2 (Fintype.equivFin α a)
  simpa [finArgmin] using hle (by simpa using ha)

private lemma measurableSet_finArgmin_eq {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (A : Finset α) (hA : A.Nonempty) {F : Ω → α → ℝ}
    (hF : ∀ a ∈ A, Measurable (fun ω ↦ F ω a)) (a : α) :
    MeasurableSet {ω : Ω | finArgmin A hA (F ω) = a} := by
  classical
  by_cases ha : a ∈ A
  · let e := (Fintype.equivFin α).symm
    let idx : Fin (Fintype.card α) := Fintype.equivFin α a
    have he_idx : e idx = a := e.apply_symm_apply a
    have heq : {ω : Ω | finArgmin A hA (F ω) = a} =
        {ω : Ω | finArgminIdx A hA (F ω) = idx} := by
      ext ω
      simp only [Set.mem_ofPred_eq, finArgmin]
      exact ⟨fun h ↦ e.injective (h.trans he_idx.symm), fun h ↦ h ▸ he_idx⟩
    have hidxA : e idx ∈ A := he_idx ▸ ha
    have hchar : {ω : Ω | finArgminIdx A hA (F ω) = idx} =
        (⋂ j : Fin (Fintype.card α),
          if e j ∈ A then {ω | F ω (e idx) ≤ F ω (e j)} else Set.univ) ∩
        (⋂ i : Fin (Fintype.card α),
          if i < idx ∧ e i ∈ A then
            ⋃ j : Fin (Fintype.card α),
              if e j ∈ A then {ω | F ω (e j) < F ω (e i)} else ∅
          else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      obtain ⟨⟨hmem, hmin⟩, hleast⟩ := finArgminIdx_spec A hA (F ω)
      constructor
      · intro hω
        refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
        · split_ifs with hj
          · exact hω ▸ hmin j hj
          · exact Set.mem_univ _
        · split_ifs with hi
          · obtain ⟨hi_lt, hiA⟩ := hi
            simp only [Set.mem_iUnion]
            by_contra hnot
            simp only [not_exists] at hnot
            have hle : ∀ j, e j ∈ A → F ω (e i) ≤ F ω (e j) := fun j hjA ↦ by
              have hnj := hnot j
              rw [ite_eq_left_iff.mpr fun hnot' ↦ absurd hjA hnot'] at hnj
              exact not_lt.mp hnj
            exact (not_le_of_gt hi_lt) (hω ▸ hleast i ⟨hiA, hle⟩)
          · exact Set.mem_univ _
      · rintro ⟨hidx_min, hstrict⟩
        have hidx_all : ∀ j, e j ∈ A → F ω (e idx) ≤ F ω (e j) := fun j hj ↦ by
          have hj' := hidx_min j
          rwa [ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot] at hj'
        refine le_antisymm (hleast idx ⟨hidxA, hidx_all⟩) ?_
        by_contra hlt
        push Not at hlt
        have hi := hstrict (finArgminIdx A hA (F ω))
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hlt, hmem⟩ hnot] at hi
        simp only [Set.mem_iUnion] at hi
        obtain ⟨j, hj⟩ := hi
        by_cases hjA : e j ∈ A
        · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hjA hnot] at hj
          exact (not_le_of_gt hj) (hmin j hjA)
        · rw [ite_eq_right_iff.mpr fun hin ↦ absurd hin hjA] at hj
          exact hj
    rw [heq, hchar]
    refine (MeasurableSet.iInter fun j ↦ ?_).inter (MeasurableSet.iInter fun i ↦ ?_)
    · split_ifs with hj
      · exact measurableSet_le (hF _ hidxA) (hF _ hj)
      · exact MeasurableSet.univ
    · split_ifs with hi
      · refine MeasurableSet.iUnion fun j ↦ ?_
        split_ifs with hj
        · exact measurableSet_lt (hF _ hj) (hF _ hi.2)
        · exact MeasurableSet.empty
      · exact MeasurableSet.univ
  · have hemp : {ω : Ω | finArgmin A hA (F ω) = a} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact ha (h ▸ finArgmin_mem A hA (F ω))
    rw [hemp]
    exact MeasurableSet.empty

private lemma measurable_of_finite_partition {Ω β ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable ι] {c : Ω → ι}
    (hc : ∀ i : ι, MeasurableSet {ω | c ω = i}) {F : ι → Ω → β}
    (hF : ∀ i : ι, Measurable (F i)) : Measurable (fun ω ↦ F (c ω) ω) := by
  intro U hU
  have heq : (fun ω ↦ F (c ω) ω) ⁻¹' U =
      ⋃ i : ι, {ω | c ω = i} ∩ (F i ⁻¹' U) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨c ω, rfl, hω⟩, fun ⟨i, hi, hω⟩ ↦ hi ▸ hω⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (hc i).inter ((hF i) hU)

end ArgminHelpers

/-! ### 1. Equal-Sample Oracle Baseline Estimator -/

section EqualSampleOracle

/-- Equal-sample pooled estimator `|S|⁻¹ • ∑ k ∈ S, θtilde k` over a domain subset
`S ⊆ Fin (m + 1)`. -/
def equalSamplePooledEstimator {d m : ℕ} (S : Finset (Fin (m + 1)))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (S.card : ℝ)⁻¹ • ∑ k ∈ S, θtilde k

/-- Definitional expansion of `equalSamplePooledEstimator`. -/
lemma equalSamplePooledEstimator_def {d m : ℕ} (S : Finset (Fin (m + 1)))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    equalSamplePooledEstimator S θtilde = (S.card : ℝ)⁻¹ • ∑ k ∈ S, θtilde k := by rfl

/-- Evaluation of `equalSamplePooledEstimator`. -/
@[simp]
theorem equalSamplePooledEstimator_apply {d m : ℕ} (S : Finset (Fin (m + 1)))
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    equalSamplePooledEstimator S θtilde = (S.card : ℝ)⁻¹ • ∑ k ∈ S, θtilde k := by rfl

/-- Continuity of `equalSamplePooledEstimator S`. -/
@[fun_prop]
theorem continuous_equalSamplePooledEstimator {d m : ℕ} (S : Finset (Fin (m + 1))) :
    Continuous (equalSamplePooledEstimator (d := d) (m := m) S) := by
  simp_rw [funext (equalSamplePooledEstimator_def S)]
  fun_prop

/-- Borel measurability of `equalSamplePooledEstimator S`. -/
@[fun_prop]
theorem measurable_equalSamplePooledEstimator {d m : ℕ} (S : Finset (Fin (m + 1))) :
    Measurable (equalSamplePooledEstimator (d := d) (m := m) S) :=
  (continuous_equalSamplePooledEstimator S).measurable

/-- Oracle subset MSE objective `|S|⁻² ‖∑ k ∈ S, (θStar k - θStar 0)‖² + d / (n_dom * |S|)`
associated with pooling subset `S` under equal domain sample size `n_dom`. -/
def equalSampleOracleSubsetObj {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin (m + 1))) : ℝ :=
  (S.card : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ S, (θStar k - θStar 0)‖ ^ 2 +
    (d : ℝ) / ((n_dom : ℝ) * (S.card : ℝ))

/-- Definitional expansion of `equalSampleOracleSubsetObj`. -/
lemma equalSampleOracleSubsetObj_def {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin (m + 1))) :
    equalSampleOracleSubsetObj n_dom θStar S =
      (S.card : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ S, (θStar k - θStar 0)‖ ^ 2 +
        (d : ℝ) / ((n_dom : ℝ) * (S.card : ℝ)) := by rfl

/-- Evaluation of `equalSampleOracleSubsetObj`. -/
theorem equalSampleOracleSubsetObj_apply {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin (m + 1))) :
    equalSampleOracleSubsetObj n_dom θStar S =
      (S.card : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ S, (θStar k - θStar 0)‖ ^ 2 +
        (d : ℝ) / ((n_dom : ℝ) * (S.card : ℝ)) := by rfl

/-- `equalSampleOracleSubsetObj` is always nonnegative. -/
theorem equalSampleOracleSubsetObj_nonneg {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin (m + 1))) :
    0 ≤ equalSampleOracleSubsetObj n_dom θStar S := by
  rw [equalSampleOracleSubsetObj_def]
  positivity

/-- At `{0}`, `equalSampleOracleSubsetObj` equals the target-only variance `d / n_dom`. -/
@[simp]
theorem equalSampleOracleSubsetObj_singleton_zero {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    equalSampleOracleSubsetObj n_dom θStar {0} = (d : ℝ) / (n_dom : ℝ) := by
  simp [equalSampleOracleSubsetObj_def]

/-- When `θStar 0 = 0`, `equalSampleOracleSubsetObj` simplifies to
`‖∑ k ∈ S, θStar k‖² / |S|² + d / (n_dom * |S|)`. -/
theorem equalSampleOracleSubsetObj_eq_of_zero {d m : ℕ} (n_dom : ℕ)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (h0 : θStar 0 = 0)
    (S : Finset (Fin (m + 1))) :
    equalSampleOracleSubsetObj n_dom θStar S =
      ‖∑ k ∈ S, θStar k‖ ^ 2 / (S.card : ℝ) ^ 2 +
        (d : ℝ) / ((n_dom : ℝ) * (S.card : ℝ)) := by
  rw [equalSampleOracleSubsetObj_def, h0]
  simp only [sub_zero, inv_pow]
  ring

/-- Continuity of `θStar ↦ equalSampleOracleSubsetObj n_dom θStar S`. -/
@[fun_prop]
theorem continuous_equalSampleOracleSubsetObj {d m : ℕ} (n_dom : ℕ)
    (S : Finset (Fin (m + 1))) :
    Continuous (fun θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      equalSampleOracleSubsetObj n_dom θStar S) := by
  simp_rw [equalSampleOracleSubsetObj_def]
  have hsum : Continuous (fun θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      ∑ k ∈ S, (θStar k - θStar 0)) :=
    continuous_finsetSum S fun k _ ↦ (continuous_apply k).sub (continuous_apply 0)
  exact (continuous_const.mul (hsum.norm.pow 2)).add continuous_const

/-- Canonical subset `S₀ ∈ sourceSubsets m` minimizing `equalSampleOracleSubsetObj n_dom θStar`
over all subsets containing target index `0`. -/
def equalSampleOracleSubset {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : Finset (Fin (m + 1)) :=
  finArgmin (sourceSubsets m) (sourceSubsets_nonempty m)
    (equalSampleOracleSubsetObj n_dom θStar)

/-- Target index `0` always belongs to `equalSampleOracleSubset n_dom θStar`. -/
@[simp]
theorem zero_mem_equalSampleOracleSubset {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    (0 : Fin (m + 1)) ∈ equalSampleOracleSubset n_dom θStar :=
  (mem_sourceSubsets_iff m _).mp
    (finArgmin_mem (sourceSubsets m) (sourceSubsets_nonempty m) _)

/-- `equalSampleOracleSubset n_dom θStar` always belongs to `sourceSubsets m`. -/
theorem equalSampleOracleSubset_mem_sourceSubsets {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    equalSampleOracleSubset n_dom θStar ∈ sourceSubsets m :=
  finArgmin_mem (sourceSubsets m) (sourceSubsets_nonempty m) _

/-- Global optimality of `equalSampleOracleSubset` over `sourceSubsets m`. -/
theorem equalSampleOracleSubset_isMin {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) {S : Finset (Fin (m + 1))}
    (hS : S ∈ sourceSubsets m) :
    equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) ≤
      equalSampleOracleSubsetObj n_dom θStar S :=
  finArgmin_le (sourceSubsets m) (sourceSubsets_nonempty m) _ hS

/-- Borel measurability of every subset-selection fiber
`{θStar | equalSampleOracleSubset n_dom θStar = S}`. -/
theorem measurableSet_equalSampleOracleSubset_eq {d m : ℕ} (n_dom : ℕ)
    (S : Finset (Fin (m + 1))) :
    MeasurableSet {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
      equalSampleOracleSubset n_dom θStar = S} :=
  measurableSet_finArgmin_eq (sourceSubsets m) (sourceSubsets_nonempty m)
    (fun T _ ↦ (continuous_equalSampleOracleSubsetObj n_dom T).measurable) S

/-- Equal-sample oracle baseline estimator pooling over `equalSampleOracleSubset n_dom θStar`. -/
def equalSampleOracleEstimator {d m : ℕ} (n_dom : ℕ)
    (θStar θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  equalSamplePooledEstimator (equalSampleOracleSubset n_dom θStar) θtilde

/-- Definitional expansion of `equalSampleOracleEstimator`. -/
lemma equalSampleOracleEstimator_def {d m : ℕ} (n_dom : ℕ)
    (θStar θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    equalSampleOracleEstimator n_dom θStar θtilde =
      equalSamplePooledEstimator (equalSampleOracleSubset n_dom θStar) θtilde := by rfl

/-- Evaluation of `equalSampleOracleEstimator`. -/
theorem equalSampleOracleEstimator_apply {d m : ℕ} (n_dom : ℕ)
    (θStar θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    equalSampleOracleEstimator n_dom θStar θtilde =
      equalSamplePooledEstimator (equalSampleOracleSubset n_dom θStar) θtilde := by rfl

/-- Continuity of `equalSampleOracleEstimator n_dom θStar` in `θtilde` for fixed `θStar`. -/
@[fun_prop]
theorem continuous_equalSampleOracleEstimator {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Continuous (equalSampleOracleEstimator (d := d) (m := m) n_dom θStar) := by
  rw [funext (equalSampleOracleEstimator_def n_dom θStar)]
  exact continuous_equalSamplePooledEstimator _

/-- Borel measurability of `equalSampleOracleEstimator n_dom θStar` in `θtilde` for fixed
`θStar`. -/
@[fun_prop]
theorem measurable_equalSampleOracleEstimator_right {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Measurable (equalSampleOracleEstimator (d := d) (m := m) n_dom θStar) :=
  (continuous_equalSampleOracleEstimator n_dom θStar).measurable

/-- Composition Borel measurability of `equalSampleOracleEstimator` in `(θStar, θtilde)`. -/
theorem measurable_equalSampleOracleEstimator_comp {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (n_dom : ℕ) {θStar θtilde : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hθStar : Measurable θStar) (hθtilde : Measurable θtilde) :
    Measurable (fun ω ↦ equalSampleOracleEstimator n_dom (θStar ω) (θtilde ω)) := by
  simp_rw [equalSampleOracleEstimator_def]
  refine measurable_of_finite_partition
    (c := fun ω ↦ equalSampleOracleSubset n_dom (θStar ω))
    (fun S ↦ hθStar (measurableSet_equalSampleOracleSubset_eq n_dom S))
    (fun S ↦ (measurable_equalSamplePooledEstimator S).comp hθtilde)

/-- Joint Borel measurability of `equalSampleOracleEstimator` on `(θStar, θtilde)`. -/
@[fun_prop]
theorem measurable_equalSampleOracleEstimator {d m : ℕ} (n_dom : ℕ) :
    Measurable (fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
      equalSampleOracleEstimator n_dom p.1 p.2) :=
  measurable_equalSampleOracleEstimator_comp n_dom measurable_fst measurable_snd

/-- In a two-cluster configuration where every source in `G₁` matches `θStar 0`, adjoining
`embedSourceSubset G₁` to any `S ∈ sourceSubsets m` never increases `equalSampleOracleSubsetObj`. -/
theorem equalSampleOracleSubsetObj_twoCluster_all_aligned {d m : ℕ} (n_dom : ℕ)
    (G₁ : Finset (Fin m)) {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hG₁ : ∀ k ∈ G₁, θStar k.succ = θStar 0) {S : Finset (Fin (m + 1))}
    (hS : S ∈ sourceSubsets m) :
    equalSampleOracleSubsetObj n_dom θStar (S ∪ embedSourceSubset G₁) ≤
      equalSampleOracleSubsetObj n_dom θStar S := by
  let S' := S ∪ embedSourceSubset G₁
  have h0S : (0 : Fin (m + 1)) ∈ S := (mem_sourceSubsets_iff m S).mp hS
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0S⟩)
  have hcard_le : (S.card : ℝ) ≤ (S'.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
  have hsum_eq : ∑ k ∈ S', (θStar k - θStar 0) = ∑ k ∈ S, (θStar k - θStar 0) := by
    refine (Finset.sum_subset Finset.subset_union_left fun k hkS' hkS ↦ ?_).symm
    have hkG : k ∈ embedSourceSubset G₁ := by
      rcases Finset.mem_union.mp hkS' with h | h
      · exact absurd h hkS
      · exact h
    cases k using Fin.cases with
    | zero => exact sub_self _
    | succ j =>
      rw [hG₁ j ((succ_mem_embedSourceSubset_iff G₁ j).mp hkG), sub_self]
  have hinv_le : (S'.card : ℝ)⁻¹ ^ 2 ≤ (S.card : ℝ)⁻¹ ^ 2 := by
    have h1 : (S'.card : ℝ)⁻¹ ≤ (S.card : ℝ)⁻¹ :=
      inv_anti₀ hS_pos hcard_le
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg _)) h1 2
  have hbias_le : (S'.card : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ S', (θStar k - θStar 0)‖ ^ 2 ≤
      (S.card : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ S, (θStar k - θStar 0)‖ ^ 2 := by
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  have hvar_le : (d : ℝ) / ((n_dom : ℝ) * (S'.card : ℝ)) ≤
      (d : ℝ) / ((n_dom : ℝ) * (S.card : ℝ)) := by
    rcases Nat.eq_zero_or_pos n_dom with rfl | hn_pos
    · simp
    · have hden_pos : 0 < (n_dom : ℝ) * (S.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hn_pos) hS_pos
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) hden_pos
        (mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg n_dom))
  rw [equalSampleOracleSubsetObj_def, equalSampleOracleSubsetObj_def]
  exact add_le_add hbias_le hvar_le

/-- Under a two-cluster configuration (`θStar k.succ = θStar 0` on `G₁` and
`θStar k.succ - θStar 0 = c • u` on `G₁ᶜ` with `‖u‖ = 1`), any `S ∈ sourceSubsets m` is
dominated by `embedSourceSubset (G₁ ∪ T)` for `T ⊆ G₁ᶜ`, whose objective depends solely on
`T.card`. -/
theorem equalSampleOracleSubsetObj_twoCluster_reduction {d m : ℕ} (n_dom : ℕ)
    (G₁ : Finset (Fin m)) {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hG₁ : ∀ k ∈ G₁, θStar k.succ = θStar 0)
    (hG₂ : ∀ k ∉ G₁, θStar k.succ - θStar 0 = c • u)
    {S : Finset (Fin (m + 1))} (hS : S ∈ sourceSubsets m) :
    ∃ T ⊆ G₁ᶜ,
      equalSampleOracleSubsetObj n_dom θStar (embedSourceSubset (G₁ ∪ T)) ≤
        equalSampleOracleSubsetObj n_dom θStar S ∧
      equalSampleOracleSubsetObj n_dom θStar (embedSourceSubset (G₁ ∪ T)) =
        ((T.card : ℝ) / ((G₁.card + 1 + T.card : ℕ) : ℝ)) ^ 2 * c ^ 2 +
          (d : ℝ) / ((n_dom : ℝ) * ((G₁.card + 1 + T.card : ℕ) : ℝ)) := by
  let T : Finset (Fin m) := Finset.univ.filter fun k ↦ k ∉ G₁ ∧ k.succ ∈ S
  have hT_sub : T ⊆ G₁ᶜ := fun k hk ↦ Finset.mem_compl.mpr (Finset.mem_filter.mp hk).2.1
  have hdisj : Disjoint G₁ T :=
    Finset.disjoint_left.mpr fun k hkG hkT ↦ Finset.mem_compl.mp (hT_sub hkT) hkG
  have hunion : S ∪ embedSourceSubset G₁ = embedSourceSubset (G₁ ∪ T) := by
    ext x
    cases x using Fin.cases with
    | zero =>
      simp [(mem_sourceSubsets_iff m S).mp hS]
    | succ k =>
      simp only [Finset.mem_union, succ_mem_embedSourceSubset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, T]
      constructor
      · rintro (hkS | hkG)
        · by_cases hkg : k ∈ G₁
          · exact Or.inl hkg
          · exact Or.inr ⟨hkg, hkS⟩
        · exact Or.inl hkG
      · rintro (hkG | ⟨_, hkS⟩)
        · exact Or.inr hkG
        · exact Or.inl hkS
  have hcard : (embedSourceSubset (G₁ ∪ T)).card = G₁.card + 1 + T.card := by
    rw [card_embedSourceSubset, Finset.card_union_of_disjoint hdisj]
    omega
  have hsum : ∑ k ∈ embedSourceSubset (G₁ ∪ T), (θStar k - θStar 0) = (T.card : ℝ) • (c • u) := by
    let Timg : Finset (Fin (m + 1)) := T.image Fin.succ
    have hTimg_sub : Timg ⊆ embedSourceSubset (G₁ ∪ T) := fun x hx ↦ by
      obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hx
      exact (succ_mem_embedSourceSubset_iff (G₁ ∪ T) j).mpr (Finset.mem_union_right G₁ hjT)
    have hzero_rest : ∑ k ∈ embedSourceSubset (G₁ ∪ T), (θStar k - θStar 0) =
        ∑ k ∈ Timg, (θStar k - θStar 0) := by
      refine (Finset.sum_subset hTimg_sub fun k hk hkT ↦ ?_).symm
      cases k using Fin.cases with
      | zero => exact sub_self _
      | succ j =>
        have hjU : j ∈ G₁ ∪ T := (succ_mem_embedSourceSubset_iff (G₁ ∪ T) j).mp hk
        have hjT : j ∉ T := fun h ↦ hkT (Finset.mem_image_of_mem Fin.succ h)
        have hjG : j ∈ G₁ := by
          rcases Finset.mem_union.mp hjU with h | h
          · exact h
          · exact absurd h hjT
        rw [hG₁ j hjG, sub_self]
    rw [hzero_rest, Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective m h)]
    have hcongr : ∑ j ∈ T, (θStar j.succ - θStar 0) = ∑ _j ∈ T, c • u :=
      Finset.sum_congr rfl fun j hj ↦ hG₂ j (Finset.mem_compl.mp (hT_sub hj))
    rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hnorm_sq : ‖∑ k ∈ embedSourceSubset (G₁ ∪ T), (θStar k - θStar 0)‖ ^ 2 =
      (T.card : ℝ) ^ 2 * c ^ 2 := by
    rw [hsum, norm_smul, norm_smul, hu, Real.norm_natCast, Real.norm_eq_abs, mul_one, mul_pow,
      sq_abs]
  refine ⟨T, hT_sub, ?_, ?_⟩
  · rw [← hunion]
    exact equalSampleOracleSubsetObj_twoCluster_all_aligned n_dom G₁ hG₁ hS
  · rw [equalSampleOracleSubsetObj_def, hcard, hnorm_sq, div_pow]
    ring

/-- Closed-form equivalence for the two-candidate oracle comparison when `G₁.card = m / 2`,
`θStar 0 = 0`, `θStar k.succ = 0` on `G₁`, and `θStar k.succ = (Δ * √(d / n_dom)) • u`
(`‖u‖ = 1`) on `G₁ᶜ`. -/
theorem equalSampleOracleSubsetObj_twoCluster_twoOption_le_iff {d m : ℕ} (n_dom : ℕ)
    (G₁ : Finset (Fin m)) (hG₁_card : G₁.card = m / 2)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (Δ : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (h0 : θStar 0 = 0)
    (hG₁ : ∀ k ∈ G₁, θStar k.succ = 0)
    (hG₂ : ∀ k ∉ G₁, θStar k.succ = (Δ * Real.sqrt ((d : ℝ) / (n_dom : ℝ))) • u) :
    equalSampleOracleSubsetObj n_dom θStar Finset.univ ≤
        equalSampleOracleSubsetObj n_dom θStar (embedSourceSubset G₁) ↔
      (d : ℝ) * Δ ^ 2 / (n_dom : ℝ) * (((m - m / 2 : ℕ) : ℝ) / ((m : ℝ) + 1)) ^ 2 +
          (d : ℝ) / ((n_dom : ℝ) * ((m : ℝ) + 1)) ≤
        (d : ℝ) / ((n_dom : ℝ) * (((m / 2 : ℕ) : ℝ) + 1)) := by
  have hobj_G₁ : equalSampleOracleSubsetObj n_dom θStar (embedSourceSubset G₁) =
      (d : ℝ) / ((n_dom : ℝ) * (((m / 2 : ℕ) : ℝ) + 1)) := by
    have hsum0 : ∑ k ∈ embedSourceSubset G₁, (θStar k - θStar 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      cases k using Fin.cases with
      | zero => exact sub_self _
      | succ j =>
        rw [hG₁ j ((succ_mem_embedSourceSubset_iff G₁ j).mp hk), h0, sub_zero]
    rw [equalSampleOracleSubsetObj_def, hsum0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      zero_add, card_embedSourceSubset, hG₁_card, Nat.cast_add, Nat.cast_one]
  have hobj_univ : equalSampleOracleSubsetObj n_dom θStar Finset.univ =
      (d : ℝ) * Δ ^ 2 / (n_dom : ℝ) * (((m - m / 2 : ℕ) : ℝ) / ((m : ℝ) + 1)) ^ 2 +
        (d : ℝ) / ((n_dom : ℝ) * ((m : ℝ) + 1)) := by
    have hG₁c_card : G₁ᶜ.card = m - m / 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hG₁_card]
    have hsum_univ : ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))), (θStar k - θStar 0) =
        ((m - m / 2 : ℕ) : ℝ) • ((Δ * Real.sqrt ((d : ℝ) / (n_dom : ℝ))) • u) := by
      let S₂ : Finset (Fin (m + 1)) := G₁ᶜ.image Fin.succ
      have hsum_sub : ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))), (θStar k - θStar 0) =
          ∑ k ∈ S₂, (θStar k - θStar 0) := by
        refine (Finset.sum_subset (Finset.subset_univ S₂) fun k _ hkS ↦ ?_).symm
        cases k using Fin.cases with
        | zero => exact sub_self _
        | succ j =>
          have hjG : j ∈ G₁ := by
            by_contra hjn
            exact hkS (Finset.mem_image_of_mem Fin.succ (Finset.mem_compl.mpr hjn))
          rw [hG₁ j hjG, h0, sub_zero]
      rw [hsum_sub, Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective m h)]
      have hcongr : ∑ j ∈ G₁ᶜ, (θStar j.succ - θStar 0) =
          ∑ _j ∈ G₁ᶜ, (Δ * Real.sqrt ((d : ℝ) / (n_dom : ℝ))) • u :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [hG₂ j (Finset.mem_compl.mp hj), h0, sub_zero]
      rw [hcongr, Finset.sum_const, hG₁c_card, ← Nat.cast_smul_eq_nsmul ℝ]
    have hsqrt_sq : (Real.sqrt ((d : ℝ) / (n_dom : ℝ))) ^ 2 = (d : ℝ) / (n_dom : ℝ) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg n_dom))
    rw [equalSampleOracleSubsetObj_def, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one, hsum_univ, norm_smul, norm_smul, hu, Real.norm_natCast, Real.norm_eq_abs,
      mul_one, mul_pow, sq_abs, mul_pow, hsqrt_sq, inv_pow, div_pow]
    ring
  rw [hobj_G₁, hobj_univ]

/-- Counterexample showing that in the two-cluster configuration at `m = 4, d = 1, n_dom = 1,
Δ = 1`, pooling one source from the second cluster (`S_part = embedSourceSubset {0, 1, 2}`)
strictly outperforms both `embedSourceSubset {0, 1}` (`1 / 3`) and `Finset.univ` (`9 / 25`),
attaining MSE `5 / 16`. -/
theorem twoClusterOracleReduction_partial_pool_counterexample :
    let G₁ : Finset (Fin 4) := {0, 1}
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let θStar : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
      Fin.cases 0 (fun k : Fin 4 ↦ if k ∈ G₁ then 0 else (1 : ℝ) • u)
    let S_part : Finset (Fin 5) := embedSourceSubset ({0, 1, 2} : Finset (Fin 4))
    G₁.card = 4 / 2 ∧
      ‖u‖ = 1 ∧
      θStar 0 = 0 ∧
      (∀ k ∈ G₁, θStar k.succ = 0) ∧
      (∀ k ∉ G₁, θStar k.succ = (1 : ℝ) • u) ∧
      S_part ∈ sourceSubsets 4 ∧
      equalSampleOracleSubsetObj 1 θStar S_part = 5 / 16 ∧
      equalSampleOracleSubsetObj 1 θStar (embedSourceSubset G₁) = 1 / 3 ∧
      equalSampleOracleSubsetObj 1 θStar Finset.univ = 9 / 25 ∧
      equalSampleOracleSubsetObj 1 θStar S_part <
        min (equalSampleOracleSubsetObj 1 θStar (embedSourceSubset G₁))
          (equalSampleOracleSubsetObj 1 θStar Finset.univ) ∧
      equalSampleOracleSubsetObj 1 θStar (equalSampleOracleSubset 1 θStar) <
        min (equalSampleOracleSubsetObj 1 θStar (embedSourceSubset G₁))
          (equalSampleOracleSubsetObj 1 θStar Finset.univ) := by
  let G₁ : Finset (Fin 4) := {0, 1}
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let θStar : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
    Fin.cases 0 (fun k : Fin 4 ↦ if k ∈ G₁ then 0 else (1 : ℝ) • u)
  let S_part : Finset (Fin 5) := embedSourceSubset ({0, 1, 2} : Finset (Fin 4))
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp ?_
    simp [EuclideanSpace.norm_sq_eq, u]
  have h0 : θStar 0 = 0 := rfl
  have hG₁ : ∀ k ∈ G₁, θStar k.succ = 0 := fun k hk ↦ by simp [θStar, hk]
  have hG₂ : ∀ k ∉ G₁, θStar k.succ = (1 : ℝ) • u := fun k hk ↦ by simp [θStar, hk]
  have hθ1 : θStar 1 = 0 := hG₁ 0 (by decide)
  have hθ2 : θStar 2 = 0 := hG₁ 1 (by decide)
  have hθ3 : θStar 3 = u := by simpa using hG₂ 2 (by decide)
  have hθ4 : θStar 4 = u := by simpa using hG₂ 3 (by decide)
  have hS_part : S_part ∈ sourceSubsets 4 := embedSourceSubset_mem_sourceSubsets _
  have hcard_part : S_part.card = 4 := by
    dsimp only [S_part]; rw [card_embedSourceSubset]; decide
  have hsum_part : ∑ k ∈ S_part, (θStar k - θStar 0) = u := by
    have hsplit : S_part = {0, 1, 2, 3} := by
      ext x; fin_cases x <;> simp [S_part, embedSourceSubset_def]
    rw [hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h0, hθ1, hθ2, hθ3]
    simp
  have hobj_part : equalSampleOracleSubsetObj 1 θStar S_part = 5 / 16 := by
    rw [equalSampleOracleSubsetObj_def, hcard_part, hsum_part, hu]
    norm_num
  have hcard_G₁ : G₁.card = 4 / 2 := by decide
  have hobj_G₁ : equalSampleOracleSubsetObj 1 θStar (embedSourceSubset G₁) = 1 / 3 := by
    have hsum0 : ∑ k ∈ embedSourceSubset G₁, (θStar k - θStar 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      cases k using Fin.cases with
      | zero => exact sub_self _
      | succ j => rw [hG₁ j ((succ_mem_embedSourceSubset_iff G₁ j).mp hk), h0, sub_zero]
    rw [equalSampleOracleSubsetObj_def, hsum0, norm_zero, card_embedSourceSubset, hcard_G₁]
    norm_num
  have hobj_univ : equalSampleOracleSubsetObj 1 θStar Finset.univ = 9 / 25 := by
    have hsum_u : ∑ k ∈ (Finset.univ : Finset (Fin 5)), (θStar k - θStar 0) = (2 : ℝ) • u := by
      rw [Fin.sum_univ_five, h0, hθ1, hθ2, hθ3, hθ4]
      simp [two_smul]
    rw [equalSampleOracleSubsetObj_def, Finset.card_univ, Fintype.card_fin, hsum_u, norm_smul,
      hu, Real.norm_ofNat, mul_one]
    norm_num
  have hlt : equalSampleOracleSubsetObj 1 θStar S_part <
      min (equalSampleOracleSubsetObj 1 θStar (embedSourceSubset G₁))
        (equalSampleOracleSubsetObj 1 θStar Finset.univ) := by
    rw [hobj_part, hobj_G₁, hobj_univ, lt_min_iff]
    constructor <;> norm_num
  have hmin_lt : equalSampleOracleSubsetObj 1 θStar (equalSampleOracleSubset 1 θStar) <
      min (equalSampleOracleSubsetObj 1 θStar (embedSourceSubset G₁))
        (equalSampleOracleSubsetObj 1 θStar Finset.univ) :=
    (equalSampleOracleSubset_isMin 1 θStar hS_part).trans_lt hlt
  exact ⟨hcard_G₁, hu, h0, hG₁, hG₂, hS_part, hobj_part, hobj_G₁, hobj_univ, hlt, hmin_lt⟩

end EqualSampleOracle

/-! ### 2. Modified Clustering-Based Estimator -/

section ModifiedClustering

/-- Low-dimensional projection dimension `a = min d (max (K - 1) 1)` in
Algorithm 3. -/
def projDim (d K : ℕ) : ℕ :=
  min d (max (K - 1) 1)

/-- Definitional expansion of `projDim`. -/
lemma projDim_def (d K : ℕ) : projDim d K = min d (max (K - 1) 1) := by rfl

/-- Evaluation of `projDim`. -/
@[simp]
theorem projDim_apply (d K : ℕ) : projDim d K = min d (max (K - 1) 1) := by rfl

/-- `projDim d K` never exceeds ambient dimension `d`. -/
theorem projDim_le_left (d K : ℕ) : projDim d K ≤ d := by
  rw [projDim_def]; exact Nat.min_le_left _ _

/-- `projDim d K` is positive whenever `1 ≤ d`. -/
theorem projDim_pos {d : ℕ} (hd : 1 ≤ d) (K : ℕ) : 1 ≤ projDim d K := by
  rw [projDim_def]; exact le_min hd (le_max_right _ _)

/-- For `K ≤ 2` and `1 ≤ d`, `projDim d K` equals `1`. -/
theorem projDim_eq_one_of_le_two {d K : ℕ} (hd : 1 ≤ d) (hK : K ≤ 2) : projDim d K = 1 := by
  rw [projDim_def]
  have hmax : max (K - 1) 1 = 1 := max_eq_right (by omega)
  rw [hmax, min_eq_right hd]

/-- Sample-size-weighted source mean `(∑ k, n_{k+1})⁻¹ • ∑ k, n_{k+1} • θ_src k`. -/
def weightedSourceMean {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∑ k : Fin m, (n k.succ : ℝ))⁻¹ • ∑ k : Fin m, (n k.succ : ℝ) • θ_src k

/-- Definitional expansion of `weightedSourceMean`. -/
lemma weightedSourceMean_def {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedSourceMean n θ_src =
      (∑ k : Fin m, (n k.succ : ℝ))⁻¹ • ∑ k : Fin m, (n k.succ : ℝ) • θ_src k := by rfl

/-- Continuity of `weightedSourceMean n`. -/
@[fun_prop]
theorem continuous_weightedSourceMean {d m : ℕ} (n : Fin (m + 1) → ℕ) :
    Continuous (weightedSourceMean (d := d) (m := m) n) := by
  simp_rw [funext (weightedSourceMean_def n)]
  fun_prop

/-- Borel measurability of `weightedSourceMean n`. -/
@[fun_prop]
theorem measurable_weightedSourceMean {d m : ℕ} (n : Fin (m + 1) → ℕ) :
    Measurable (weightedSourceMean (d := d) (m := m) n) :=
  (continuous_weightedSourceMean n).measurable

/-- Sample-size-weighted centered source covariance matrix `Σhat` in
Algorithm 3. -/
def weightedSourceCov {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (∑ k : Fin m, (n k.succ : ℝ))⁻¹ •
    ∑ k : Fin m, (n k.succ : ℝ) •
      Matrix.vecMulVec (θ_src k - weightedSourceMean n θ_src).ofLp
        (θ_src k - weightedSourceMean n θ_src).ofLp

/-- Definitional expansion of `weightedSourceCov`. -/
lemma weightedSourceCov_def {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedSourceCov n θ_src =
      (∑ k : Fin m, (n k.succ : ℝ))⁻¹ •
        ∑ k : Fin m, (n k.succ : ℝ) •
          Matrix.vecMulVec (θ_src k - weightedSourceMean n θ_src).ofLp
            (θ_src k - weightedSourceMean n θ_src).ofLp := by rfl

/-- Entrywise evaluation of `weightedSourceCov`. -/
theorem weightedSourceCov_apply {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    weightedSourceCov n θ_src i j =
      (∑ k : Fin m, (n k.succ : ℝ))⁻¹ * ∑ k : Fin m, (n k.succ : ℝ) *
        ((θ_src k - weightedSourceMean n θ_src).ofLp i *
          (θ_src k - weightedSourceMean n θ_src).ofLp j) := by
  simp [weightedSourceCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- `weightedSourceCov n θ_src` is always Hermitian. -/
theorem isHermitian_weightedSourceCov {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) :
    (weightedSourceCov n θ_src).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, weightedSourceCov_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `weightedSourceCov n θ_src` is always positive semidefinite. -/
theorem posSemidef_weightedSourceCov {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) :
    (weightedSourceCov n θ_src).PosSemidef := by
  rw [weightedSourceCov_def]
  refine (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_).smul
    (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
  simpa only [star_trivial] using
    (Matrix.posSemidef_vecMulVec_self_star
      (θ_src k - weightedSourceMean n θ_src).ofLp).smul (Nat.cast_nonneg _)

/-- Continuity of `weightedSourceCov n`. -/
@[fun_prop]
theorem continuous_weightedSourceCov {d m : ℕ} (n : Fin (m + 1) → ℕ) :
    Continuous (weightedSourceCov (d := d) (m := m) n) := by
  refine continuous_matrix fun i j ↦ ?_
  have hfun : (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ weightedSourceCov n x i j) =
      fun x ↦ (∑ k : Fin m, (n k.succ : ℝ))⁻¹ * ∑ k : Fin m, (n k.succ : ℝ) *
        ((x k - weightedSourceMean n x).ofLp i *
          (x k - weightedSourceMean n x).ofLp j) := by
    ext x; exact weightedSourceCov_apply n x i j
  rw [hfun]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
  have hdiff : Continuous (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
      (x k - weightedSourceMean n x).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp ((continuous_apply k).sub (continuous_weightedSourceMean n))
  exact continuous_const.mul
    (((continuous_apply i).comp hdiff).mul ((continuous_apply j).comp hdiff))

/-- Borel measurability of `weightedSourceCov n`. -/
@[fun_prop]
theorem measurable_weightedSourceCov {d m : ℕ} (n : Fin (m + 1) → ℕ) :
    Measurable (weightedSourceCov (d := d) (m := m) n) :=
  (continuous_weightedSourceCov n).measurable

/-- Matrix of the top `projDim d K` orthonormal eigenvectors of a real Hermitian matrix
`SigmaHat`, ordered by decreasing eigenvalues `hSigma.eigenvalues₀`. -/
def topKEigenvectors {d : ℕ} (K : ℕ) {SigmaHat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaHat.IsHermitian) : Matrix (Fin d) (Fin (projDim d K)) ℝ :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  Matrix.of fun i (j : Fin (projDim d K)) ↦
    (hSigma.eigenvectorBasis (e ⟨j.1, by
      simp only [Fintype.card_fin]
      exact lt_of_lt_of_le j.2 (projDim_le_left d K)⟩)).ofLp i

/-- Definitional expansion of `topKEigenvectors`. -/
lemma topKEigenvectors_def {d : ℕ} (K : ℕ) {SigmaHat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaHat.IsHermitian) :
    topKEigenvectors K hSigma =
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
      Matrix.of fun i (j : Fin (projDim d K)) ↦
        (hSigma.eigenvectorBasis (e ⟨j.1, by
          simp only [Fintype.card_fin]
          exact lt_of_lt_of_le j.2 (projDim_le_left d K)⟩)).ofLp i := by rfl

/-- Column `j` of `topKEigenvectors K hSigma` is an eigenvector of `SigmaHat` with eigenvalue
`hSigma.eigenvalues₀ ⟨j.1, _⟩`. -/
theorem topKEigenvectors_mulVec_col {d : ℕ} (K : ℕ) {SigmaHat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaHat.IsHermitian) (j : Fin (projDim d K)) :
    SigmaHat *ᵥ (topKEigenvectors K hSigma)ᵀ j =
      hSigma.eigenvalues₀ ⟨j.1, by
        simp only [Fintype.card_fin]
        exact lt_of_lt_of_le j.2 (projDim_le_left d K)⟩ •
          (topKEigenvectors K hSigma)ᵀ j := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let k : Fin (Fintype.card (Fin d)) :=
    ⟨j.1, by simp only [Fintype.card_fin]; exact lt_of_lt_of_le j.2 (projDim_le_left d K)⟩
  have hcol : (topKEigenvectors K hSigma)ᵀ j = (hSigma.eigenvectorBasis (e k)).ofLp := by
    ext i
    simp [topKEigenvectors_def, e, k]
  rw [hcol, hSigma.mulVec_eigenvectorBasis (e k), hSigma.eigenvalues_apply_equivOfCardEq k]

/-- The columns of `topKEigenvectors K hSigma` are orthonormal: `Aᵀ * A = 1`. -/
theorem topKEigenvectors_transpose_mul_self {d : ℕ} (K : ℕ) {SigmaHat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaHat.IsHermitian) :
    (topKEigenvectors K hSigma)ᵀ * topKEigenvectors K hSigma = 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  ext j₁ j₂
  let k₁ : Fin (Fintype.card (Fin d)) :=
    ⟨j₁.1, by simp only [Fintype.card_fin]; exact lt_of_lt_of_le j₁.2 (projDim_le_left d K)⟩
  let k₂ : Fin (Fintype.card (Fin d)) :=
    ⟨j₂.1, by simp only [Fintype.card_fin]; exact lt_of_lt_of_le j₂.2 (projDim_le_left d K)⟩
  have hmul : ((topKEigenvectors K hSigma)ᵀ * topKEigenvectors K hSigma) j₁ j₂ =
      ⟪hSigma.eigenvectorBasis (e k₁), hSigma.eigenvectorBasis (e k₂)⟫_ℝ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, topKEigenvectors_def, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e, k₁, k₂]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hmul, (orthonormal_iff_ite.mp hSigma.eigenvectorBasis.orthonormal) (e k₁) (e k₂)]
  have heq_iff : e k₁ = e k₂ ↔ j₁ = j₂ := by
    constructor
    · intro h
      have hval : (k₁ : ℕ) = (k₂ : ℕ) := congrArg Fin.val (e.injective h)
      exact Fin.ext hval
    · intro h
      subst h
      rfl
  by_cases hj : j₁ = j₂
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (heq_iff.mpr hj) hnot, hj, Matrix.one_apply_eq]
  · rw [ite_eq_right_iff.mpr fun hin ↦ absurd (heq_iff.mp hin) hj, Matrix.one_apply_ne hj]

/-- Source indices assigned to cluster `j : Fin K` under partition `c : Fin m → Fin K`. -/
def clusterMemberSubset {m K : ℕ} (c : Fin m → Fin K) (j : Fin K) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ c k = j

/-- Definitional expansion of `clusterMemberSubset`. -/
lemma clusterMemberSubset_def {m K : ℕ} (c : Fin m → Fin K) (j : Fin K) :
    clusterMemberSubset c j = Finset.univ.filter fun k ↦ c k = j := by rfl

/-- Membership characterization for `clusterMemberSubset`. -/
@[simp]
theorem mem_clusterMemberSubset_iff {m K : ℕ} (c : Fin m → Fin K) (j : Fin K) (k : Fin m) :
    k ∈ clusterMemberSubset c j ↔ c k = j := by
  simp [clusterMemberSubset_def]

/-- Distinct clusters in `clusterMemberSubset` are disjoint. -/
theorem disjoint_clusterMemberSubset {m K : ℕ} (c : Fin m → Fin K) {j₁ j₂ : Fin K}
    (hj : j₁ ≠ j₂) : Disjoint (clusterMemberSubset c j₁) (clusterMemberSubset c j₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hj ((mem_clusterMemberSubset_iff c j₁ _).mp h₁ ▸ (mem_clusterMemberSubset_iff c j₂ _).mp h₂)

/-- `clusterMemberSubset` partitions `Finset.univ : Finset (Fin m)`. -/
theorem biUnion_clusterMemberSubset {m K : ℕ} (c : Fin m → Fin K) :
    Finset.univ.biUnion (clusterMemberSubset c) = (Finset.univ : Finset (Fin m)) := by
  ext k
  simp

/-- Unweighted cluster centroid of projected points `z : Fin m → EuclideanSpace ℝ (Fin a)` on
cluster `j`, defaulting to `0` when the cluster is empty. -/
def clusterCentroid {a m K : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin a)) (c : Fin m → Fin K)
    (j : Fin K) : EuclideanSpace ℝ (Fin a) :=
  if (clusterMemberSubset c j).Nonempty then
    ((clusterMemberSubset c j).card : ℝ)⁻¹ • ∑ k ∈ clusterMemberSubset c j, z k
  else 0

/-- Definitional expansion of `clusterCentroid`. -/
lemma clusterCentroid_def {a m K : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin a))
    (c : Fin m → Fin K) (j : Fin K) :
    clusterCentroid z c j =
      if (clusterMemberSubset c j).Nonempty then
        ((clusterMemberSubset c j).card : ℝ)⁻¹ • ∑ k ∈ clusterMemberSubset c j, z k
      else 0 := by rfl

/-- Continuity of `z ↦ clusterCentroid z c j`. -/
@[fun_prop]
theorem continuous_clusterCentroid {a m K : ℕ} (c : Fin m → Fin K) (j : Fin K) :
    Continuous (fun z : Fin m → EuclideanSpace ℝ (Fin a) ↦ clusterCentroid z c j) := by
  simp_rw [clusterCentroid_def]
  split_ifs <;> fun_prop

/-- Borel measurability of `z ↦ clusterCentroid z c j`. -/
@[fun_prop]
theorem measurable_clusterCentroid {a m K : ℕ} (c : Fin m → Fin K) (j : Fin K) :
    Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin a) ↦ clusterCentroid z c j) :=
  (continuous_clusterCentroid c j).measurable

/-- K-means objective `∑ k, ‖z k - clusterCentroid z c (c k)‖²` on `z` and partition `c`. -/
def kMeansObj {a m K : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin a)) (c : Fin m → Fin K) : ℝ :=
  ∑ k : Fin m, ‖z k - clusterCentroid z c (c k)‖ ^ 2

/-- Definitional expansion of `kMeansObj`. -/
lemma kMeansObj_def {a m K : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin a)) (c : Fin m → Fin K) :
    kMeansObj z c = ∑ k : Fin m, ‖z k - clusterCentroid z c (c k)‖ ^ 2 := by rfl

/-- `kMeansObj` is always nonnegative. -/
theorem kMeansObj_nonneg {a m K : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin a)) (c : Fin m → Fin K) :
    0 ≤ kMeansObj z c := by
  rw [kMeansObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Continuity of `z ↦ kMeansObj z c`. -/
@[fun_prop]
theorem continuous_kMeansObj {a m K : ℕ} (c : Fin m → Fin K) :
    Continuous (fun z : Fin m → EuclideanSpace ℝ (Fin a) ↦ kMeansObj z c) := by
  simp_rw [kMeansObj_def]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_apply k).sub (continuous_clusterCentroid c (c k))).norm.pow 2

private lemma nonEmpty_funFin {m K : ℕ} (hK : 1 ≤ K) :
    (Finset.univ : Finset (Fin m → Fin K)).Nonempty :=
  ⟨fun _ ↦ ⟨0, hK⟩, Finset.mem_univ _⟩

/-- Canonical Borel-measurable global minimizer of `kMeansObj z` over `Fin m → Fin K`
(`1 ≤ K`). -/
def kMeansPartition {a m K : ℕ} (hK : 1 ≤ K) (z : Fin m → EuclideanSpace ℝ (Fin a)) :
    Fin m → Fin K :=
  finArgmin (Finset.univ : Finset (Fin m → Fin K)) (nonEmpty_funFin hK) (kMeansObj z)

/-- Global optimality of `kMeansPartition hK z` among all K-partitions `c : Fin m → Fin K`. -/
theorem kMeansPartition_isMin {a m K : ℕ} (hK : 1 ≤ K) (z : Fin m → EuclideanSpace ℝ (Fin a))
    (c : Fin m → Fin K) :
    kMeansObj z (kMeansPartition hK z) ≤ kMeansObj z c :=
  finArgmin_le Finset.univ (nonEmpty_funFin hK) (kMeansObj z) (Finset.mem_univ c)

/-- Borel measurability of every K-means partition fiber `{z | kMeansPartition hK z = c}`. -/
theorem measurableSet_kMeansPartition_eq {a m K : ℕ} (hK : 1 ≤ K) (c : Fin m → Fin K) :
    MeasurableSet {z : Fin m → EuclideanSpace ℝ (Fin a) | kMeansPartition hK z = c} :=
  measurableSet_finArgmin_eq Finset.univ (nonEmpty_funFin hK)
    (fun c' _ ↦ (continuous_kMeansObj c').measurable) c

/-- Composition Borel measurability helper for `kMeansPartition`. -/
theorem measurable_comp_kMeansPartition {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {a m K : ℕ} (hK : 1 ≤ K)
    {z : Ω → Fin m → EuclideanSpace ℝ (Fin a)} (hz : Measurable z)
    {x : Ω → α} {F : (Fin m → Fin K) → α → β}
    (hF : ∀ c, Measurable (fun ω ↦ F c (x ω))) :
    Measurable (fun ω ↦ F (kMeansPartition hK (z ω)) (x ω)) :=
  measurable_of_finite_partition (c := fun ω ↦ kMeansPartition hK (z ω))
    (fun c ↦ hz (measurableSet_kMeansPartition_eq hK c)) hF

/-- For `K = 1`, `kMeansPartition` is uniquely the constant-zero assignment. -/
theorem kMeansPartition_k_eq_one {a m : ℕ} (hK : 1 ≤ 1)
    (z : Fin m → EuclideanSpace ℝ (Fin a)) :
    kMeansPartition hK z = fun _ ↦ 0 := by
  funext k
  exact Subsingleton.elim _ _

/-- Total sample size `N_j := ∑ k ∈ clusterMemberSubset c j, n k.succ` of cluster `j`. -/
def clusterSampleSize {m K : ℕ} (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K) (j : Fin K) : ℕ :=
  ∑ k ∈ clusterMemberSubset c j, n k.succ

/-- Definitional expansion of `clusterSampleSize`. -/
lemma clusterSampleSize_def {m K : ℕ} (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K) (j : Fin K) :
    clusterSampleSize n c j = ∑ k ∈ clusterMemberSubset c j, n k.succ := by rfl

/-- Sample-size-weighted cluster mean `μ_j := N_j⁻¹ • ∑ k ∈ S_j, n_{k+1} • θ_src k`. -/
def clusterMean {d m K : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) (j : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  (clusterSampleSize n c j : ℝ)⁻¹ •
    ∑ k ∈ clusterMemberSubset c j, (n k.succ : ℝ) • θ_src k

/-- Definitional expansion of `clusterMean`. -/
lemma clusterMean_def {d m K : ℕ} (n : Fin (m + 1) → ℕ)
    (θ_src : Fin m → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) (j : Fin K) :
    clusterMean n θ_src c j =
      (clusterSampleSize n c j : ℝ)⁻¹ •
        ∑ k ∈ clusterMemberSubset c j, (n k.succ : ℝ) • θ_src k := by rfl

/-- Continuity of `θ_src ↦ clusterMean n θ_src c j`. -/
@[fun_prop]
theorem continuous_clusterMean {d m K : ℕ} (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K)
    (j : Fin K) :
    Continuous (fun θ_src : Fin m → EuclideanSpace ℝ (Fin d) ↦ clusterMean n θ_src c j) := by
  simp_rw [clusterMean_def]
  fun_prop

/-- Borel measurability of `θ_src ↦ clusterMean n θ_src c j`. -/
@[fun_prop]
theorem measurable_clusterMean {d m K : ℕ} (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K)
    (j : Fin K) :
    Measurable (fun θ_src : Fin m → EuclideanSpace ℝ (Fin d) ↦ clusterMean n θ_src c j) :=
  (continuous_clusterMean n c j).measurable

/-- Euclidean distance `Δ_j := ‖μ_j - θtilde 0‖` from cluster `j`'s weighted mean to the target
estimator. -/
def clusterDist {d m K : ℕ} (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) (j : Fin K) : ℝ :=
  ‖clusterMean n (fun k ↦ θtilde k.succ) c j - θtilde 0‖

/-- Definitional expansion of `clusterDist`. -/
lemma clusterDist_def {d m K : ℕ} (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) (j : Fin K) :
    clusterDist n θtilde c j = ‖clusterMean n (fun k ↦ θtilde k.succ) c j - θtilde 0‖ := by
  rfl

/-- `clusterDist` is always nonnegative. -/
theorem clusterDist_nonneg {d m K : ℕ} (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) (j : Fin K) :
    0 ≤ clusterDist n θtilde c j := by
  rw [clusterDist_def]; exact norm_nonneg _

/-- Continuity of `θtilde ↦ clusterDist n θtilde c j`. -/
@[fun_prop]
theorem continuous_clusterDist {d m K : ℕ} (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K)
    (j : Fin K) :
    Continuous (fun θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      clusterDist n θtilde c j) := by
  simp_rw [clusterDist_def]
  have hsrc : Continuous (fun θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      fun k : Fin m ↦ θtilde k.succ) :=
    continuous_pi fun k ↦ continuous_apply k.succ
  exact (((continuous_clusterMean n c j).comp hsrc).sub (continuous_apply 0)).norm

/-- Borel measurability of `θtilde ↦ clusterDist n θtilde c j`. -/
@[fun_prop]
theorem measurable_clusterDist {d m K : ℕ} (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K)
    (j : Fin K) :
    Measurable (fun θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      clusterDist n θtilde c j) :=
  (continuous_clusterDist n c j).measurable

private def nonemptyClusters {m K : ℕ} (c : Fin m → Fin K) : Finset (Fin K) :=
  Finset.univ.filter fun j ↦ (clusterMemberSubset c j).Nonempty

/-- Canonical base cluster index `j₀` minimizing `clusterDist` over nonempty clusters
(`1 ≤ K`), defaulting to `0` when all clusters are empty (`m = 0`). -/
def baseClusterIdx {d m K : ℕ} (hK : 1 ≤ K) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) : Fin K :=
  if hne : (nonemptyClusters c).Nonempty then
    finArgmin (nonemptyClusters c) hne (clusterDist n θtilde c)
  else ⟨0, hK⟩

/-- When `1 ≤ m`, the cluster `baseClusterIdx hK n θtilde c` is nonempty. -/
theorem baseClusterIdx_mem_nonempty {d m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (c : Fin m → Fin K) :
    (clusterMemberSubset c (baseClusterIdx hK n θtilde c)).Nonempty := by
  have hne : (nonemptyClusters c).Nonempty := by
    refine ⟨c ⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hm⟩, ?_⟩⟩⟩
    simp
  dsimp only [baseClusterIdx]
  split_ifs
  exact (Finset.mem_filter.mp (finArgmin_mem (nonemptyClusters c) hne _)).2

/-- `baseClusterIdx hK n θtilde c` minimizes `clusterDist` over all nonempty clusters. -/
theorem baseClusterIdx_isMin {d m K : ℕ} (hK : 1 ≤ K) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) {j : Fin K}
    (hj : (clusterMemberSubset c j).Nonempty) :
    clusterDist n θtilde c (baseClusterIdx hK n θtilde c) ≤ clusterDist n θtilde c j := by
  have hne : (nonemptyClusters c).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  dsimp only [baseClusterIdx]
  split_ifs
  exact finArgmin_le (nonemptyClusters c) hne _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- Borel measurability of `{θtilde | baseClusterIdx hK n θtilde c = j₀}` for fixed `c`. -/
theorem measurableSet_baseClusterIdx_eq {d m K : ℕ} (hK : 1 ≤ K) (n : Fin (m + 1) → ℕ)
    (c : Fin m → Fin K) (j₀ : Fin K) :
    MeasurableSet {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
      baseClusterIdx hK n θtilde c = j₀} := by
  by_cases hne : (nonemptyClusters c).Nonempty
  · have hsub : {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        baseClusterIdx hK n θtilde c = j₀} =
        {θtilde | finArgmin (nonemptyClusters c) hne (clusterDist n θtilde c) = j₀} := by
      ext θtilde
      simp only [Set.mem_ofPred_eq, baseClusterIdx]
      split_ifs
      rfl
    rw [hsub]
    exact measurableSet_finArgmin_eq (nonemptyClusters c) hne
      (fun j _ ↦ measurable_clusterDist n c j) j₀
  · have hsub : {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        baseClusterIdx hK n θtilde c = j₀} =
        {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | (⟨0, hK⟩ : Fin K) = j₀} := by
      ext θtilde
      simp only [Set.mem_ofPred_eq, baseClusterIdx]
      split_ifs
      rfl
    rw [hsub]
    by_cases hj : (⟨0, hK⟩ : Fin K) = j₀
    · subst hj
      simp
    · have hemp : {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
          (⟨0, hK⟩ : Fin K) = j₀} = ∅ := by
        ext θtilde
        simp [hj]
      rw [hemp]
      exact MeasurableSet.empty

/-- Inclusion threshold `λ_j := C * max (d / min N_j N_{j₀}) (1 / n₀)` in
Algorithm 3. -/
def clusteringClusterThreshold {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) (j : Fin K) : ℝ :=
  C * max ((d : ℝ) / (min (clusterSampleSize n c j)
      (clusterSampleSize n c (baseClusterIdx hK n θtilde c)) : ℝ))
    (1 / (n 0 : ℝ))

/-- Definitional expansion of `clusteringClusterThreshold`. -/
lemma clusteringClusterThreshold_def {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) (j : Fin K) :
    clusteringClusterThreshold hK C n θtilde c j =
      C * max ((d : ℝ) / (min (clusterSampleSize n c j)
          (clusterSampleSize n c (baseClusterIdx hK n θtilde c)) : ℝ))
        (1 / (n 0 : ℝ)) := by rfl

/-- Borel measurability of `θtilde ↦ clusteringClusterThreshold hK C n θtilde c j` for fixed
`c` and `j`. -/
theorem measurable_clusteringClusterThreshold {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K) (j : Fin K) :
    Measurable (fun θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      clusteringClusterThreshold hK C n θtilde c j) := by
  simp_rw [clusteringClusterThreshold_def]
  exact measurable_of_finite_partition (c := fun θtilde ↦ baseClusterIdx hK n θtilde c)
    (fun j₀ ↦ measurableSet_baseClusterIdx_eq hK n c j₀)
    (F := fun (j₀ : Fin K) _ ↦ C * max ((d : ℝ) / (min (clusterSampleSize n c j)
      (clusterSampleSize n c j₀) : ℝ)) (1 / (n 0 : ℝ)))
    fun _ ↦ measurable_const

/-- Integrable domain subset `I` selected by Algorithm 3,
containing `0`, the base cluster `S_{j₀}`, and every cluster `S_j` satisfying
`Δ_j² - Δ_{j₀}² ≤ λ_j`. -/
def integrableClusterDomains {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) :
    Finset (Fin (m + 1)) :=
  embedSourceSubset (Finset.univ.filter fun k ↦
    let j := c k
    let j₀ := baseClusterIdx hK n θtilde c
    j = j₀ ∨
      clusterDist n θtilde c j ^ 2 - clusterDist n θtilde c j₀ ^ 2 ≤
        clusteringClusterThreshold hK C n θtilde c j)

/-- Definitional expansion of `integrableClusterDomains`. -/
lemma integrableClusterDomains_def {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : Fin m → Fin K) :
    integrableClusterDomains hK C n θtilde c =
      embedSourceSubset (Finset.univ.filter fun k ↦
        let j := c k
        let j₀ := baseClusterIdx hK n θtilde c
        j = j₀ ∨
          clusterDist n θtilde c j ^ 2 - clusterDist n θtilde c j₀ ^ 2 ≤
            clusteringClusterThreshold hK C n θtilde c j) := by rfl

/-- Target index `0` always belongs to `integrableClusterDomains`. -/
@[simp]
theorem zero_mem_integrableClusterDomains {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (c : Fin m → Fin K) :
    (0 : Fin (m + 1)) ∈ integrableClusterDomains hK C n θtilde c := by
  rw [integrableClusterDomains_def]; exact zero_mem_embedSourceSubset _

/-- `integrableClusterDomains` always belongs to `sourceSubsets m`. -/
theorem integrableClusterDomains_mem_sourceSubsets {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (c : Fin m → Fin K) :
    integrableClusterDomains hK C n θtilde c ∈ sourceSubsets m := by
  rw [integrableClusterDomains_def]; exact embedSourceSubset_mem_sourceSubsets _

/-- Borel measurability of `{θtilde | integrableClusterDomains hK C n θtilde c = I}` for
fixed `c`. -/
theorem measurableSet_integrableClusterDomains_eq {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (c : Fin m → Fin K) (I : Finset (Fin (m + 1))) :
    MeasurableSet {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
      integrableClusterDomains hK C n θtilde c = I} := by
  let inDom : Fin m → (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → Prop := fun k θtilde ↦
    c k = baseClusterIdx hK n θtilde c ∨
      clusterDist n θtilde c (c k) ^ 2 -
          clusterDist n θtilde c (baseClusterIdx hK n θtilde c) ^ 2 ≤
        clusteringClusterThreshold hK C n θtilde c (c k)
  have hinDom_meas : ∀ k : Fin m,
      MeasurableSet {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | inDom k θtilde} := by
    intro k
    have heq : {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | inDom k θtilde} =
        ⋃ j₀ : Fin K, {θtilde | baseClusterIdx hK n θtilde c = j₀} ∩
          (if c k = j₀ then Set.univ else
            {θtilde | clusterDist n θtilde c (c k) ^ 2 - clusterDist n θtilde c j₀ ^ 2 ≤
              clusteringClusterThreshold hK C n θtilde c (c k)}) := by
      ext θtilde
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, inDom]
      constructor
      · intro h
        refine ⟨baseClusterIdx hK n θtilde c, rfl, ?_⟩
        split_ifs with hck
        · exact Set.mem_univ _
        · simpa only [Set.mem_ofPred_eq, hck, false_or] using h
      · rintro ⟨j₀, hj₀, h⟩
        rw [hj₀]
        split_ifs at h with hck
        · exact Or.inl hck
        · exact Or.inr h
    rw [heq]
    refine MeasurableSet.iUnion fun j₀ ↦
      (measurableSet_baseClusterIdx_eq hK n c j₀).inter ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_le
        (((measurable_clusterDist n c (c k)).pow_const 2).sub
          ((measurable_clusterDist n c j₀).pow_const 2))
        (measurable_clusteringClusterThreshold hK C n c (c k))
  by_cases h0 : (0 : Fin (m + 1)) ∈ I
  · let A : Finset (Fin m) := Finset.univ.filter fun k ↦ k.succ ∈ I
    have hIA : embedSourceSubset A = I := by
      ext x
      cases x using Fin.cases with
      | zero => simp [h0]
      | succ k => simp [A]
    have hfiber : {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        integrableClusterDomains hK C n θtilde c = I} =
        ⋂ k : Fin m, if k ∈ A then {θtilde | inDom k θtilde}
          else {θtilde | inDom k θtilde}ᶜ := by
      ext θtilde
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      have hinj : Function.Injective (embedSourceSubset (m := m)) := by
        intro S₁ S₂ h
        ext k
        simpa [succ_mem_embedSourceSubset_iff] using congrArg (fun S ↦ k.succ ∈ S) h
      constructor
      · intro h k
        have hsub : (Finset.univ.filter fun k' ↦ inDom k' θtilde) = A := by
          apply hinj
          rw [hIA]
          simpa [integrableClusterDomains_def, inDom] using h
        by_cases hk : k ∈ A
        · simp only [hk, ↓reduceIte, Set.mem_ofPred_eq]
          have hmem : k ∈ Finset.univ.filter fun k' ↦ inDom k' θtilde := hsub ▸ hk
          exact (Finset.mem_filter.mp hmem).2
        · simp only [hk, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq]
          intro hdom
          have hmem : k ∈ Finset.univ.filter fun k' ↦ inDom k' θtilde :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom⟩
          rw [hsub] at hmem
          exact hk hmem
      · intro h
        rw [← hIA, integrableClusterDomains_def]
        congr 1
        ext k
        have hk := h k
        by_cases hkA : k ∈ A
        · simp only [hkA, ↓reduceIte, Set.mem_ofPred_eq] at hk
          simpa [inDom, hkA] using hk
        · simp only [hkA, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hk
          simpa [inDom, hkA] using hk
    rw [hfiber]
    refine MeasurableSet.iInter fun k ↦ ?_
    split_ifs
    · exact hinDom_meas k
    · exact (hinDom_meas k).compl
  · have hemp : {θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        integrableClusterDomains hK C n θtilde c = I} = ∅ := by
      ext θtilde
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact h0 (h ▸ zero_mem_integrableClusterDomains hK C n θtilde c)
    rw [hemp]
    exact MeasurableSet.empty

/-- When `K = 1`, `integrableClusterDomains` always equals `Finset.univ`. -/
theorem integrableClusterDomains_k_eq_one {d m : ℕ} (hK : 1 ≤ 1) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (c : Fin m → Fin 1) :
    integrableClusterDomains hK C n θtilde c = Finset.univ := by
  rw [integrableClusterDomains_def]
  have hfilt : (Finset.univ.filter fun k : Fin m ↦
      let j := c k
      let j₀ := baseClusterIdx hK n θtilde c
      j = j₀ ∨
        clusterDist n θtilde c j ^ 2 - clusterDist n θtilde c j₀ ^ 2 ≤
          clusteringClusterThreshold hK C n θtilde c j) = Finset.univ := by
    ext k
    simp [Subsingleton.elim (c k) (baseClusterIdx hK n θtilde c)]
  rw [hfilt, embedSourceSubset_univ]

/-- Modified clustering-based estimator parameterized by a projection matrix
`A : Matrix (Fin d) (Fin a) ℝ`. -/
def modifiedClusteringEstimatorOfProj {d m a K : ℕ} (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (A : Matrix (Fin d) (Fin a) ℝ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let z : Fin m → EuclideanSpace ℝ (Fin a) := fun k ↦ WithLp.toLp 2 (Aᵀ *ᵥ (θtilde k.succ).ofLp)
  let c := kMeansPartition hK z
  let I := integrableClusterDomains hK C n θtilde c
  (∑ k ∈ I, (n k : ℝ))⁻¹ • ∑ k ∈ I, (n k : ℝ) • θtilde k

/-- Definitional expansion of `modifiedClusteringEstimatorOfProj`. -/
lemma modifiedClusteringEstimatorOfProj_def {d m a K : ℕ} (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (A : Matrix (Fin d) (Fin a) ℝ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modifiedClusteringEstimatorOfProj hK C n A θtilde =
      let z : Fin m → EuclideanSpace ℝ (Fin a) :=
        fun k ↦ WithLp.toLp 2 (Aᵀ *ᵥ (θtilde k.succ).ofLp)
      let c := kMeansPartition hK z
      let I := integrableClusterDomains hK C n θtilde c
      (∑ k ∈ I, (n k : ℝ))⁻¹ • ∑ k ∈ I, (n k : ℝ) • θtilde k := by rfl

/-- Composition Borel measurability of `modifiedClusteringEstimatorOfProj` in `(A, θtilde)`. -/
theorem measurable_modifiedClusteringEstimatorOfProj_comp {Ω : Type*} [MeasurableSpace Ω]
    {d m a K : ℕ} (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    {A : Ω → Matrix (Fin d) (Fin a) ℝ}
    {θtilde : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hθtilde : Measurable θtilde) :
    Measurable (fun ω ↦ modifiedClusteringEstimatorOfProj hK C n (A ω) (θtilde ω)) := by
  let z : Ω → Fin m → EuclideanSpace ℝ (Fin a) := fun ω k ↦
    WithLp.toLp 2 ((A ω)ᵀ *ᵥ (θtilde ω k.succ).ofLp)
  have hz_cont : Continuous (fun p : Matrix (Fin d) (Fin a) ℝ ×
      (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
      fun k : Fin m ↦ WithLp.toLp 2 (p.1ᵀ *ᵥ (p.2 k.succ).ofLp)) := by
    refine continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_fst.matrix_elem j i).mul
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
          ((continuous_apply k.succ).comp continuous_snd))))
  have hz_meas : Measurable z := hz_cont.measurable.comp (hA.prodMk hθtilde)
  simp_rw [modifiedClusteringEstimatorOfProj_def]
  refine measurable_comp_kMeansPartition hK hz_meas (x := θtilde)
    (F := fun c θ ↦
      let I := integrableClusterDomains hK C n θ c
      (∑ k ∈ I, (n k : ℝ))⁻¹ • ∑ k ∈ I, (n k : ℝ) • θ k) fun c ↦ ?_
  dsimp only
  refine measurable_of_finite_partition
    (c := fun ω ↦ integrableClusterDomains hK C n (θtilde ω) c)
    (fun I ↦ hθtilde (measurableSet_integrableClusterDomains_eq hK C n c I))
    (F := fun (I : Finset (Fin (m + 1))) ω ↦
      (∑ k ∈ I, (n k : ℝ))⁻¹ • ∑ k ∈ I, (n k : ℝ) • θtilde ω k)
    fun I ↦ ?_
  have hpool : Continuous (fun θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      (∑ k ∈ I, (n k : ℝ))⁻¹ • ∑ k ∈ I, (n k : ℝ) • θ k) := by fun_prop
  exact hpool.measurable.comp hθtilde

/-- Joint Borel measurability of `modifiedClusteringEstimatorOfProj` in `(A, θtilde)`. -/
@[fun_prop]
theorem measurable_modifiedClusteringEstimatorOfProj {d m a K : ℕ} (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) :
    Measurable (fun p : Matrix (Fin d) (Fin a) ℝ ×
        (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦
      modifiedClusteringEstimatorOfProj hK C n p.1 p.2) :=
  measurable_modifiedClusteringEstimatorOfProj_comp hK C n measurable_fst measurable_snd

/-- When `K = 1`, `modifiedClusteringEstimatorOfProj` equals the all-domains weighted estimator
`(∑ k, n k)⁻¹ • ∑ k, n k • θtilde k`. -/
theorem modifiedClusteringEstimatorOfProj_k_eq_one {d m a : ℕ} (hK : 1 ≤ 1) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (A : Matrix (Fin d) (Fin a) ℝ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modifiedClusteringEstimatorOfProj hK C n A θtilde =
      (∑ k : Fin (m + 1), (n k : ℝ))⁻¹ • ∑ k : Fin (m + 1), (n k : ℝ) • θtilde k := by
  rw [modifiedClusteringEstimatorOfProj_def]
  dsimp only
  rw [integrableClusterDomains_k_eq_one]

/-- Modified clustering-based estimator using the top
`projDim d K` eigenvectors of `weightedSourceCov`. -/
def modifiedClusteringEstimator {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  modifiedClusteringEstimatorOfProj hK C n
    (topKEigenvectors K (isHermitian_weightedSourceCov n fun k ↦ θtilde k.succ)) θtilde

/-- Definitional expansion of `modifiedClusteringEstimator`. -/
lemma modifiedClusteringEstimator_def {d m K : ℕ} (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modifiedClusteringEstimator hK C n θtilde =
      modifiedClusteringEstimatorOfProj hK C n
        (topKEigenvectors K (isHermitian_weightedSourceCov n fun k ↦ θtilde k.succ)) θtilde := by
  rfl

/-- When `K = 1`, `integrableClusterDomains` equals `Finset.univ` and
`modifiedClusteringEstimator` equals the all-domains weighted estimator. -/
theorem modifiedClusteringEstimator_k_eq_one {d m : ℕ} (hK : 1 ≤ 1) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (c : Fin m → Fin 1) :
    integrableClusterDomains hK C n θtilde c = Finset.univ ∧
      modifiedClusteringEstimator hK C n θtilde =
        (∑ k : Fin (m + 1), (n k : ℝ))⁻¹ • ∑ k : Fin (m + 1), (n k : ℝ) • θtilde k :=
  ⟨integrableClusterDomains_k_eq_one hK C n θtilde c,
    modifiedClusteringEstimatorOfProj_k_eq_one hK C n _ θtilde⟩

/-- Borel-measurable two-cluster specialization (`K ≤ 2`, `1 ≤ d`) of
Algorithm 3, projecting onto the single canonical measurable top unit
eigenvector `Matrix.topUnitEigenvector d hd (weightedSourceCov n fun k ↦ θtilde k.succ)`. -/
def modifiedClusteringTwoClusterEstimator {d m K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (C : ℝ)
    (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let u := Matrix.topUnitEigenvector d hd (weightedSourceCov n fun k ↦ θtilde k.succ)
  let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
  modifiedClusteringEstimatorOfProj hK C n A θtilde

/-- Definitional expansion of `modifiedClusteringTwoClusterEstimator`. -/
lemma modifiedClusteringTwoClusterEstimator_def {d m K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    (C : ℝ) (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modifiedClusteringTwoClusterEstimator hd hK C n θtilde =
      let u := Matrix.topUnitEigenvector d hd (weightedSourceCov n fun k ↦ θtilde k.succ)
      let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
      modifiedClusteringEstimatorOfProj hK C n A θtilde := by rfl

/-- Composition Borel measurability of `modifiedClusteringTwoClusterEstimator`. -/
theorem measurable_modifiedClusteringTwoClusterEstimator_comp {Ω : Type*} [MeasurableSpace Ω]
    {d m K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ)
    {θtilde : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hθtilde : Measurable θtilde) :
    Measurable (fun ω ↦ modifiedClusteringTwoClusterEstimator hd hK C n (θtilde ω)) := by
  simp_rw [modifiedClusteringTwoClusterEstimator_def]
  have hsrc : Continuous (fun θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      fun k : Fin m ↦ θ k.succ) :=
    continuous_pi fun k ↦ continuous_apply k.succ
  have hcov : Measurable (fun ω ↦ weightedSourceCov n fun k ↦ θtilde ω k.succ) :=
    ((measurable_weightedSourceCov n).comp hsrc.measurable).comp hθtilde
  have hu : Measurable (fun ω ↦
      Matrix.topUnitEigenvector d hd (weightedSourceCov n fun k ↦ θtilde ω k.succ)) :=
    (Matrix.measurable_topUnitEigenvector d hd).comp hcov
  have hmat : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
      Matrix.of fun (i : Fin d) (_ : Fin 1) ↦ u.ofLp i) :=
    continuous_matrix fun i _ ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  exact measurable_modifiedClusteringEstimatorOfProj_comp hK C n (hmat.measurable.comp hu)
    hθtilde

/-- Borel measurability of `modifiedClusteringTwoClusterEstimator`. -/
@[fun_prop]
theorem measurable_modifiedClusteringTwoClusterEstimator {d m K : ℕ} (hd : 1 ≤ d)
    (hK : 1 ≤ K) (C : ℝ) (n : Fin (m + 1) → ℕ) :
    Measurable (modifiedClusteringTwoClusterEstimator (m := m) hd hK C n) :=
  measurable_modifiedClusteringTwoClusterEstimator_comp hd hK C n measurable_id

/-- When `K = 1`, `modifiedClusteringTwoClusterEstimator` equals the all-domains weighted
estimator. -/
theorem modifiedClusteringTwoClusterEstimator_k_eq_one {d m : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ 1)
    (C : ℝ) (n : Fin (m + 1) → ℕ) (θtilde : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modifiedClusteringTwoClusterEstimator hd hK C n θtilde =
      (∑ k : Fin (m + 1), (n k : ℝ))⁻¹ • ∑ k : Fin (m + 1), (n k : ℝ) • θtilde k :=
  modifiedClusteringEstimatorOfProj_k_eq_one hK C n _ θtilde

end ModifiedClustering

end Papers.arxiv_2605_09471

end
