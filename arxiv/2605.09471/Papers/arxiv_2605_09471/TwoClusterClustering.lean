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

public import PaperLib.Statistics.HighDimensional.CenteredSampleCovariance
public import Papers.arxiv_2605_09471.TwoClusterOracle

import Mathlib.Basic.Real.Basic

/-!
# Algorithm 2: Borel-Measurable 1D 2-Means and Sample-Split Clustering

Formalizes Algorithm 2 (`adaptable-config.tex:456-489`)
from Section 4.2 of `arXiv:2605.09471v1` under standard Lean axioms:

1. **Borel-measurable 1D 2-means solver**:
   `oneDimTwoMeansObj`, `subsetMean`, `oneDimTwoMeansObj_subsetMean_le`, `oneDimTwoMeansCenters`
   (together with ordering `oneDimTwoMeansCenters_fst_le_snd`, global optimality
   `oneDimTwoMeansCenters_isMin`, Borel measurability `measurable_oneDimTwoMeansCenters`, and the
   deterministic perturbation bounds `oneDimTwoMeansCenters_sum_sq_dist_le` and
   `oneDimTwoMeansCenters_approx`).
2. **Sample-split spectral projection and Voronoi clustering**:
   `sourceSampleMean`, `sampleSplitAxis`, `sampleSplitProjFirst`, `sampleSplitCenters`,
   `sampleSplitClusterFirst`, `sampleSplitClusterSecond`, `sampleSplitClusterPair`, partition
   identities (`disjoint_sampleSplitCluster`, `union_sampleSplitCluster`,
   `sampleSplitClusterPair_eq_iff`), continuity/Borel measurability (`continuous_sourceSampleMean`,
   `measurable_sampleSplitAxis`, `measurable_sampleSplitProjFirst`,
   `measurable_sampleSplitCenters`, `measurableSet_sampleSplitClusterFirst_eq`,
   `measurable_comp_sampleSplitClusterFirst`), and public `_def` / `_apply` / `_iff` API lemmas.

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Algorithm 2 (lines 456–489): `oneDimTwoMeansObj`, `subsetMean`,
    `oneDimTwoMeansCenters`, `sourceSampleMean`, `sampleSplitAxis`, `sampleSplitProjFirst`,
    `sampleSplitCenters`, `sampleSplitClusterFirst`, `sampleSplitClusterSecond`,
    `sampleSplitClusterPair`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

section AlgorithmTwo

/-- 1D 2-means clustering objective `∑ k, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2)` on
`t : Fin m → ℝ`. -/
def oneDimTwoMeansObj {m : ℕ} (t : Fin m → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  ∑ k : Fin m, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2)

lemma oneDimTwoMeansObj_def {m : ℕ} (t : Fin m → ℝ) (c₁ c₂ : ℝ) :
    oneDimTwoMeansObj t c₁ c₂ = ∑ k : Fin m, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2) := by rfl

/-- Symmetry of `oneDimTwoMeansObj` in its two center arguments. -/
theorem oneDimTwoMeansObj_comm {m : ℕ} (t : Fin m → ℝ) (c₁ c₂ : ℝ) :
    oneDimTwoMeansObj t c₁ c₂ = oneDimTwoMeansObj t c₂ c₁ := by
  simp only [oneDimTwoMeansObj_def, min_comm]

/-- `oneDimTwoMeansObj` is always nonnegative. -/
theorem oneDimTwoMeansObj_nonneg {m : ℕ} (t : Fin m → ℝ) (c₁ c₂ : ℝ) :
    0 ≤ oneDimTwoMeansObj t c₁ c₂ := by
  rw [oneDimTwoMeansObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (sq_nonneg _)

/-- Empirical subset mean `(∑ k ∈ A, t k) / |A|` for nonempty `A`, defaulting to the global sample
mean (or `0` when `m = 0`) if `A` is empty. -/
def subsetMean {m : ℕ} (t : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  if A.Nonempty then (∑ k ∈ A, t k) / (A.card : ℝ)
  else if 0 < m then (∑ k : Fin m, t k) / (m : ℝ) else 0

lemma subsetMean_def {m : ℕ} (t : Fin m → ℝ) (A : Finset (Fin m)) :
    subsetMean t A =
      if A.Nonempty then (∑ k ∈ A, t k) / (A.card : ℝ)
      else if 0 < m then (∑ k : Fin m, t k) / (m : ℝ) else 0 := by rfl

private lemma continuous_subsetMean {m : ℕ} (A : Finset (Fin m)) :
    Continuous (fun t : Fin m → ℝ ↦ subsetMean t A) := by
  simp_rw [subsetMean_def]
  split_ifs
  · exact (continuous_finsetSum A fun k _ ↦ continuous_apply k).div_const _
  · exact (continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k).div_const _
  · exact continuous_const

private lemma sum_sq_sub_mean_le {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ) :
    ∑ k ∈ S, (f k - (∑ j ∈ S, f j) / (S.card : ℝ)) ^ 2 ≤ ∑ k ∈ S, (f k - c) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · set μ : ℝ := (∑ j ∈ S, f j) / (S.card : ℝ)
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hsum_zero : ∑ k ∈ S, (f k - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [μ]; field_simp [hcard_pos.ne']; ring
    have hexpand : ∑ k ∈ S, (f k - c) ^ 2 =
        ∑ k ∈ S, (f k - μ) ^ 2 + 2 * (μ - c) * (∑ k ∈ S, (f k - μ)) +
          (S.card : ℝ) * (μ - c) ^ 2 := by
      have hpt : ∀ k ∈ S, (f k - c) ^ 2 =
          (f k - μ) ^ 2 + 2 * (μ - c) * (f k - μ) + (μ - c) ^ 2 := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum_zero, mul_zero, add_zero]
    linarith [mul_nonneg hcard_pos.le (sq_nonneg (μ - c))]

/-- Replacing any pair of centers `(c₁, c₂)` by the subset means of the induced Voronoi partition
never increases `oneDimTwoMeansObj`. -/
theorem oneDimTwoMeansObj_subsetMean_le {m : ℕ} (t : Fin m → ℝ) (c₁ c₂ : ℝ) :
    let A := Finset.univ.filter fun k : Fin m ↦ (t k - c₁) ^ 2 ≤ (t k - c₂) ^ 2
    oneDimTwoMeansObj t (subsetMean t A) (subsetMean t Aᶜ) ≤ oneDimTwoMeansObj t c₁ c₂ := by
  intro A
  rw [oneDimTwoMeansObj_def, oneDimTwoMeansObj_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · by_cases hA : A.Nonempty <;> by_cases hAc : Aᶜ.Nonempty
    · rw [← Finset.sum_add_sum_compl A, ← Finset.sum_add_sum_compl A]
      have h1 : ∑ k ∈ A, min ((t k - subsetMean t A) ^ 2) ((t k - subsetMean t Aᶜ) ^ 2) ≤
          ∑ k ∈ A, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2) := by
        calc ∑ k ∈ A, min ((t k - subsetMean t A) ^ 2) ((t k - subsetMean t Aᶜ) ^ 2)
            ≤ ∑ k ∈ A, (t k - subsetMean t A) ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
          _ ≤ ∑ k ∈ A, (t k - c₁) ^ 2 := by
                simpa [subsetMean_def, hA] using sum_sq_sub_mean_le A t c₁
          _ = ∑ k ∈ A, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2) :=
                Finset.sum_congr rfl fun k hk ↦ by
                  have hle : (t k - c₁) ^ 2 ≤ (t k - c₂) ^ 2 := (Finset.mem_filter.mp hk).2
                  rw [min_eq_left hle]
      have h2 : ∑ k ∈ Aᶜ, min ((t k - subsetMean t A) ^ 2) ((t k - subsetMean t Aᶜ) ^ 2) ≤
          ∑ k ∈ Aᶜ, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2) := by
        calc ∑ k ∈ Aᶜ, min ((t k - subsetMean t A) ^ 2) ((t k - subsetMean t Aᶜ) ^ 2)
            ≤ ∑ k ∈ Aᶜ, (t k - subsetMean t Aᶜ) ^ 2 :=
              Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          _ ≤ ∑ k ∈ Aᶜ, (t k - c₂) ^ 2 := by
                simpa [subsetMean_def, hAc] using sum_sq_sub_mean_le Aᶜ t c₂
          _ = ∑ k ∈ Aᶜ, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2) :=
                Finset.sum_congr rfl fun k hk ↦ by
                  have hlt : (t k - c₂) ^ 2 < (t k - c₁) ^ 2 := by
                    have hnot : k ∉ A := Finset.mem_compl.mp hk
                    simpa [A] using hnot
                  rw [min_eq_right hlt.le]
      exact add_le_add h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hAc
      have hA_univ : A = Finset.univ := by rw [← compl_compl A, hAc, Finset.compl_empty]
      have hmean_eq : subsetMean t A = (∑ k : Fin m, t k) / (m : ℝ) := by
        rw [subsetMean_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hA hnot, hA_univ,
          Finset.card_univ, Fintype.card_fin]
      have hmean_c : subsetMean t Aᶜ = (∑ k : Fin m, t k) / (m : ℝ) := by
        simp [subsetMean_def, hAc, hm_pos]
      calc ∑ k : Fin m, min ((t k - subsetMean t A) ^ 2) ((t k - subsetMean t Aᶜ) ^ 2)
          = ∑ k : Fin m, (t k - (∑ j : Fin m, t j) / (m : ℝ)) ^ 2 := by
              simp [hmean_eq, hmean_c]
        _ ≤ ∑ k : Fin m, (t k - c₁) ^ 2 := by
              simpa [Finset.card_univ, Fintype.card_fin] using
                sum_sq_sub_mean_le (Finset.univ : Finset (Fin m)) t c₁
        _ = ∑ k : Fin m, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2) :=
              Finset.sum_congr rfl fun k _ ↦ by
                have hkA : k ∈ A := hA_univ.symm ▸ Finset.mem_univ k
                rw [min_eq_left (Finset.mem_filter.mp hkA).2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hAc_univ : Aᶜ = Finset.univ := by rw [hA, Finset.compl_empty]
      have hmean_eq : subsetMean t A = (∑ k : Fin m, t k) / (m : ℝ) := by
        simp [subsetMean_def, hA, hm_pos]
      have hmean_c : subsetMean t Aᶜ = (∑ k : Fin m, t k) / (m : ℝ) := by
        rw [subsetMean_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hAc hnot, hAc_univ,
          Finset.card_univ, Fintype.card_fin]
      calc ∑ k : Fin m, min ((t k - subsetMean t A) ^ 2) ((t k - subsetMean t Aᶜ) ^ 2)
          = ∑ k : Fin m, (t k - (∑ j : Fin m, t j) / (m : ℝ)) ^ 2 := by
              simp [hmean_eq, hmean_c]
        _ ≤ ∑ k : Fin m, (t k - c₂) ^ 2 := by
              simpa [Finset.card_univ, Fintype.card_fin] using
                sum_sq_sub_mean_le (Finset.univ : Finset (Fin m)) t c₂
        _ = ∑ k : Fin m, min ((t k - c₁) ^ 2) ((t k - c₂) ^ 2) :=
              Finset.sum_congr rfl fun k _ ↦ by
                have hnot : k ∉ A := by rw [hA]; exact Finset.notMem_empty k
                have hlt : (t k - c₂) ^ 2 < (t k - c₁) ^ 2 := by simpa [A] using hnot
                rw [min_eq_right hlt.le]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA hAc
      have hbot : (Finset.univ : Finset (Fin m)) = ∅ := by
        have huc := Finset.union_compl A
        rw [hAc, Finset.union_empty, hA] at huc
        exact huc.symm
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      exact (Finset.nonempty_iff_ne_empty.mp hne hbot).elim

private def subsetEnum (m : ℕ) : Fin (Fintype.card (Finset (Fin m))) ≃ Finset (Fin m) :=
  (Fintype.equivFin (Finset (Fin m))).symm

private def candidateObj {m : ℕ} (t : Fin m → ℝ)
    (idx : Fin (Fintype.card (Finset (Fin m)))) : ℝ :=
  oneDimTwoMeansObj t (subsetMean t (subsetEnum m idx)) (subsetMean t (subsetEnum m idx)ᶜ)

private lemma continuous_candidateObj {m : ℕ} (idx : Fin (Fintype.card (Finset (Fin m)))) :
    Continuous (fun t : Fin m → ℝ ↦ candidateObj t idx) := by
  simp_rw [candidateObj, oneDimTwoMeansObj_def]
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  exact (((continuous_apply k).sub (continuous_subsetMean _)).pow 2).min
    (((continuous_apply k).sub (continuous_subsetMean _)).pow 2)

private lemma card_finset_pos (m : ℕ) : 0 < Fintype.card (Finset (Fin m)) :=
  Fintype.card_pos_iff.mpr ⟨∅⟩

private def bestCandidateIdx {m : ℕ} (t : Fin m → ℝ) :
    Fin (Fintype.card (Finset (Fin m))) :=
  let N := Fintype.card (Finset (Fin m))
  let S : Finset (Fin N) :=
    Finset.univ.filter fun idx ↦ ∀ j : Fin N, candidateObj t idx ≤ candidateObj t j
  have hS : S.Nonempty := by
    obtain ⟨idx, -, hmin⟩ := Finset.exists_min_image Finset.univ (candidateObj t)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, card_finset_pos m⟩⟩)
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hmin j (Finset.mem_univ _)⟩⟩
  S.min' hS

private lemma bestCandidateIdx_spec {m : ℕ} (t : Fin m → ℝ) :
    (∀ j, candidateObj t (bestCandidateIdx t) ≤ candidateObj t j) ∧
      ∀ idx, (∀ j, candidateObj t idx ≤ candidateObj t j) → bestCandidateIdx t ≤ idx := by
  let N := Fintype.card (Finset (Fin m))
  let S : Finset (Fin N) :=
    Finset.univ.filter fun idx ↦ ∀ j : Fin N, candidateObj t idx ≤ candidateObj t j
  have hS : S.Nonempty := by
    obtain ⟨idx, -, hmin⟩ := Finset.exists_min_image Finset.univ (candidateObj t)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, card_finset_pos m⟩⟩)
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hmin j (Finset.mem_univ _)⟩⟩
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun idx hidx ↦ ?_⟩
  exact Finset.min'_le S idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩)

private lemma measurableSet_bestCandidateIdx_eq {m : ℕ}
    (idx : Fin (Fintype.card (Finset (Fin m)))) :
    MeasurableSet {t : Fin m → ℝ | bestCandidateIdx t = idx} := by
  let N := Fintype.card (Finset (Fin m))
  have hchar : {t : Fin m → ℝ | bestCandidateIdx t = idx} =
      (⋂ j : Fin N, {t | candidateObj t idx ≤ candidateObj t j}) ∩
      (⋂ i : Fin N, ⋂ (_ : i < idx),
        ⋃ j : Fin N, {t | candidateObj t j < candidateObj t i}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    obtain ⟨hmin, hleast⟩ := bestCandidateIdx_spec t
    constructor
    · intro heq
      subst heq
      refine ⟨hmin, fun i hi ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      exact (not_le_of_gt hi) (hleast i hnot)
    · rintro ⟨hidx_min, hstrict⟩
      refine le_antisymm (hleast idx hidx_min) ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := hstrict (bestCandidateIdx t) hlt
      exact (not_le_of_gt hj) (hmin j)
  rw [hchar]
  refine (MeasurableSet.iInter fun j ↦
    measurableSet_le (continuous_candidateObj idx).measurable
      (continuous_candidateObj j).measurable).inter ?_
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun j ↦
      measurableSet_lt (continuous_candidateObj j).measurable
        (continuous_candidateObj i).measurable

/-- Canonical Borel-measurable global minimizer `(ĉ₁, ĉ₂)` with `ĉ₁ ≤ ĉ₂` of the 1D 2-means
objective `oneDimTwoMeansObj t` (`adaptable-config.tex:469-474`). -/
def oneDimTwoMeansCenters {m : ℕ} (t : Fin m → ℝ) : ℝ × ℝ :=
  let A := subsetEnum m (bestCandidateIdx t)
  (min (subsetMean t A) (subsetMean t Aᶜ), max (subsetMean t A) (subsetMean t Aᶜ))

private lemma oneDimTwoMeansCenters_def {m : ℕ} (t : Fin m → ℝ) :
    oneDimTwoMeansCenters t =
      let A := subsetEnum m (bestCandidateIdx t)
      (min (subsetMean t A) (subsetMean t Aᶜ),
        max (subsetMean t A) (subsetMean t Aᶜ)) := by rfl

/-- Ordered centers property `(oneDimTwoMeansCenters t).1 ≤ (oneDimTwoMeansCenters t).2`. -/
theorem oneDimTwoMeansCenters_fst_le_snd {m : ℕ} (t : Fin m → ℝ) :
    (oneDimTwoMeansCenters t).1 ≤ (oneDimTwoMeansCenters t).2 := by
  rw [oneDimTwoMeansCenters_def]; exact min_le_max

/-- Global optimality of `oneDimTwoMeansCenters`: for every `(c₁, c₂) : ℝ × ℝ`,
`oneDimTwoMeansObj t ĉ.1 ĉ.2 ≤ oneDimTwoMeansObj t c₁ c₂`. -/
theorem oneDimTwoMeansCenters_isMin {m : ℕ} (t : Fin m → ℝ) (c₁ c₂ : ℝ) :
    oneDimTwoMeansObj t (oneDimTwoMeansCenters t).1 (oneDimTwoMeansCenters t).2 ≤
      oneDimTwoMeansObj t c₁ c₂ := by
  let A := Finset.univ.filter fun k : Fin m ↦ (t k - c₁) ^ 2 ≤ (t k - c₂) ^ 2
  let idxA : Fin (Fintype.card (Finset (Fin m))) := (subsetEnum m).symm A
  have hobj_eq : oneDimTwoMeansObj t (oneDimTwoMeansCenters t).1 (oneDimTwoMeansCenters t).2 =
      candidateObj t (bestCandidateIdx t) := by
    rw [oneDimTwoMeansCenters_def]
    dsimp only [candidateObj]
    set x := subsetMean t (subsetEnum m (bestCandidateIdx t))
    set y := subsetMean t (subsetEnum m (bestCandidateIdx t))ᶜ
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, oneDimTwoMeansObj_comm]
  rw [hobj_eq]
  refine ((bestCandidateIdx_spec t).1 idxA).trans ?_
  have henum : subsetEnum m idxA = A := (subsetEnum m).apply_symm_apply A
  simpa only [candidateObj, henum] using oneDimTwoMeansObj_subsetMean_le t c₁ c₂

/-- Borel measurability of `oneDimTwoMeansCenters : (Fin m → ℝ) → ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_oneDimTwoMeansCenters {m : ℕ} :
    Measurable (oneDimTwoMeansCenters (m := m)) := by
  let N := Fintype.card (Finset (Fin m))
  let f : Fin N → (Fin m → ℝ) → ℝ × ℝ := fun idx t ↦
    let A := subsetEnum m idx
    (min (subsetMean t A) (subsetMean t Aᶜ), max (subsetMean t A) (subsetMean t Aᶜ))
  have hf_meas : ∀ idx : Fin N, Measurable (f idx) := fun idx ↦
    ((continuous_subsetMean _).min (continuous_subsetMean _)).measurable.prodMk
      ((continuous_subsetMean _).max (continuous_subsetMean _)).measurable
  intro U hU
  have heq : oneDimTwoMeansCenters ⁻¹' U =
      ⋃ idx : Fin N, {t : Fin m → ℝ | bestCandidateIdx t = idx} ∩ (f idx ⁻¹' U) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro ht
      exact ⟨bestCandidateIdx t, rfl, by
        simpa only [f, ← oneDimTwoMeansCenters_def] using ht⟩
    · rintro ⟨idx, rfl, ht⟩
      simpa only [f, ← oneDimTwoMeansCenters_def] using ht
  rw [heq]
  exact MeasurableSet.iUnion fun idx ↦
    (measurableSet_bestCandidateIdx_eq idx).inter ((hf_meas idx) hU)

/-- Deterministic perturbation bound for 1D 2-means clustering: if `t k` approximates the
two-valued signal `if k ∈ G₁ then ν₁ else ν₂` with total squared error `S_err` and
`1 ≤ twoClusterMinSize m G₁`, then the sum of squared distances from `{ν₁, ν₂}` to
`oneDimTwoMeansCenters t` is at most `4 * S_err / twoClusterMinSize m G₁`. -/
theorem oneDimTwoMeansCenters_sum_sq_dist_le {m : ℕ} (G₁ : Finset (Fin m))
    (hm_min : 1 ≤ twoClusterMinSize m G₁) (ν₁ ν₂ : ℝ) (t : Fin m → ℝ) :
    let cHat := oneDimTwoMeansCenters t
    let S_err := ∑ k : Fin m, (t k - if k ∈ G₁ then ν₁ else ν₂) ^ 2
    min (|ν₁ - cHat.1|) (|ν₁ - cHat.2|) ^ 2 + min (|ν₂ - cHat.1|) (|ν₂ - cHat.2|) ^ 2 ≤
      4 * S_err / (twoClusterMinSize m G₁ : ℝ) := by
  intro cHat S_err
  have hobj_le : oneDimTwoMeansObj t cHat.1 cHat.2 ≤ S_err := by
    refine (oneDimTwoMeansCenters_isMin t ν₁ ν₂).trans ?_
    rw [oneDimTwoMeansObj_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k ∈ G₁
    · simp only [hk, ↓reduceIte]; exact min_le_left _ _
    · simp only [hk, ↓reduceIte]; exact min_le_right _ _
  have hsq_half : ∀ a b : ℝ, (1 / 2 : ℝ) * a ^ 2 - b ^ 2 ≤ (a + b) ^ 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a + 2 * b)]
  have hmin_sq : ∀ x y z : ℝ,
      min (|x - y|) (|x - z|) ^ 2 = min ((x - y) ^ 2) ((x - z) ^ 2) := fun x y z ↦ by
    rcases le_total |x - y| |x - z| with hle | hle
    · have hsq : (x - y) ^ 2 ≤ (x - z) ^ 2 := by
        rw [← sq_abs (x - y), ← sq_abs (x - z)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [min_eq_left hle, min_eq_left hsq, sq_abs]
    · have hsq : (x - z) ^ 2 ≤ (x - y) ^ 2 := by
        rw [← sq_abs (x - y), ← sq_abs (x - z)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [min_eq_right hle, min_eq_right hsq, sq_abs]
  have hpoint : ∀ (k : Fin m) (ν : ℝ),
      (1 / 2 : ℝ) * min (|ν - cHat.1|) (|ν - cHat.2|) ^ 2 - (t k - ν) ^ 2 ≤
        min ((t k - cHat.1) ^ 2) ((t k - cHat.2) ^ 2) := fun k ν ↦ by
    rw [hmin_sq]
    refine le_min ?_ ?_
    · have h1 := hsq_half (ν - cHat.1) (t k - ν)
      have hmin1 : min ((ν - cHat.1) ^ 2) ((ν - cHat.2) ^ 2) ≤ (ν - cHat.1) ^ 2 := min_le_left _ _
      have heq : ν - cHat.1 + (t k - ν) = t k - cHat.1 := by ring
      rw [heq] at h1; linarith
    · have h2 := hsq_half (ν - cHat.2) (t k - ν)
      have hmin2 : min ((ν - cHat.1) ^ 2) ((ν - cHat.2) ^ 2) ≤ (ν - cHat.2) ^ 2 := min_le_right _ _
      have heq : ν - cHat.2 + (t k - ν) = t k - cHat.2 := by ring
      rw [heq] at h2; linarith
  have hsum1 : (G₁.card : ℝ) * ((1 / 2 : ℝ) * min (|ν₁ - cHat.1|) (|ν₁ - cHat.2|) ^ 2) -
      ∑ k ∈ G₁, (t k - ν₁) ^ 2 ≤
      ∑ k ∈ G₁, min ((t k - cHat.1) ^ 2) ((t k - cHat.2) ^ 2) := by
    have hs := Finset.sum_le_sum fun k (_ : k ∈ G₁) ↦ hpoint k ν₁
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs
  have hsum2 : (G₁ᶜ.card : ℝ) * ((1 / 2 : ℝ) * min (|ν₂ - cHat.1|) (|ν₂ - cHat.2|) ^ 2) -
      ∑ k ∈ G₁ᶜ, (t k - ν₂) ^ 2 ≤
      ∑ k ∈ G₁ᶜ, min ((t k - cHat.1) ^ 2) ((t k - cHat.2) ^ 2) := by
    have hs := Finset.sum_le_sum fun k (_ : k ∈ G₁ᶜ) ↦ hpoint k ν₂
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs
  have hS_split : S_err = (∑ k ∈ G₁, (t k - ν₁) ^ 2) + ∑ k ∈ G₁ᶜ, (t k - ν₂) ^ 2 := by
    dsimp only [S_err]
    rw [← Finset.sum_add_sum_compl G₁]
    congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_compl.mp hk]
  have hobj_split : oneDimTwoMeansObj t cHat.1 cHat.2 =
      (∑ k ∈ G₁, min ((t k - cHat.1) ^ 2) ((t k - cHat.2) ^ 2)) +
        ∑ k ∈ G₁ᶜ, min ((t k - cHat.1) ^ 2) ((t k - cHat.2) ^ 2) := by
    rw [oneDimTwoMeansObj_def, ← Finset.sum_add_sum_compl G₁]
  have hm_min_pos : (0 : ℝ) < twoClusterMinSize m G₁ := Nat.cast_pos.mpr hm_min
  have hm1_ge : (twoClusterMinSize m G₁ : ℝ) ≤ G₁.card := by
    rw [twoClusterMinSize_eq_min_card_compl]
    exact_mod_cast Nat.min_le_left G₁.card G₁ᶜ.card
  have hm2_ge : (twoClusterMinSize m G₁ : ℝ) ≤ G₁ᶜ.card := by
    rw [twoClusterMinSize_eq_min_card_compl]
    exact_mod_cast Nat.min_le_right G₁.card G₁ᶜ.card
  have hmul_le : (twoClusterMinSize m G₁ : ℝ) *
      ((1 / 2 : ℝ) * (min (|ν₁ - cHat.1|) (|ν₁ - cHat.2|) ^ 2 +
        min (|ν₂ - cHat.1|) (|ν₂ - cHat.2|) ^ 2)) ≤ 2 * S_err := by
    have hle1 : (twoClusterMinSize m G₁ : ℝ) *
        ((1 / 2 : ℝ) * min (|ν₁ - cHat.1|) (|ν₁ - cHat.2|) ^ 2) ≤
        (G₁.card : ℝ) * ((1 / 2 : ℝ) * min (|ν₁ - cHat.1|) (|ν₁ - cHat.2|) ^ 2) :=
      mul_le_mul_of_nonneg_right hm1_ge (by positivity)
    have hle2 : (twoClusterMinSize m G₁ : ℝ) *
        ((1 / 2 : ℝ) * min (|ν₂ - cHat.1|) (|ν₂ - cHat.2|) ^ 2) ≤
        (G₁ᶜ.card : ℝ) * ((1 / 2 : ℝ) * min (|ν₂ - cHat.1|) (|ν₂ - cHat.2|) ^ 2) :=
      mul_le_mul_of_nonneg_right hm2_ge (by positivity)
    linarith
  rw [le_div_iff₀ hm_min_pos]; linarith

/-- Deterministic 1D 2-means center recovery lemma: if `4 * S_err / m_min ≤ δ_sep ^ 2` and
`2 * δ_sep < |ν₁ - ν₂|`, then the ordered centers `oneDimTwoMeansCenters t` match `(ν₁, ν₂)` up
to order within error `δ_sep`. -/
theorem oneDimTwoMeansCenters_approx {m : ℕ} (G₁ : Finset (Fin m))
    (hm_min : 1 ≤ twoClusterMinSize m G₁) (ν₁ ν₂ : ℝ) (t : Fin m → ℝ)
    {δ_sep : ℝ} (hδ_nn : 0 ≤ δ_sep)
    (hS : 4 * (∑ k : Fin m, (t k - if k ∈ G₁ then ν₁ else ν₂) ^ 2) /
      (twoClusterMinSize m G₁ : ℝ) ≤ δ_sep ^ 2)
    (hgap : 2 * δ_sep < |ν₁ - ν₂|) :
    let cHat := oneDimTwoMeansCenters t
    (ν₁ < ν₂ → |cHat.1 - ν₁| ≤ δ_sep ∧ |cHat.2 - ν₂| ≤ δ_sep) ∧
      (ν₂ < ν₁ → |cHat.1 - ν₂| ≤ δ_sep ∧ |cHat.2 - ν₁| ≤ δ_sep) := by
  intro cHat
  have hsum := (oneDimTwoMeansCenters_sum_sq_dist_le G₁ hm_min ν₁ ν₂ t).trans hS
  have hd1 : min (|ν₁ - cHat.1|) (|ν₁ - cHat.2|) ≤ δ_sep := by
    refine (sq_le_sq₀ (le_min (abs_nonneg _) (abs_nonneg _)) hδ_nn).mp ?_
    nlinarith [sq_nonneg (min (|ν₂ - cHat.1|) (|ν₂ - cHat.2|))]
  have hd2 : min (|ν₂ - cHat.1|) (|ν₂ - cHat.2|) ≤ δ_sep := by
    refine (sq_le_sq₀ (le_min (abs_nonneg _) (abs_nonneg _)) hδ_nn).mp ?_
    nlinarith [sq_nonneg (min (|ν₁ - cHat.1|) (|ν₁ - cHat.2|))]
  have hord : cHat.1 ≤ cHat.2 := oneDimTwoMeansCenters_fst_le_snd t
  have hmatch : ∀ {a b : ℝ}, a < b → 2 * δ_sep < b - a →
      min (|a - cHat.1|) (|a - cHat.2|) ≤ δ_sep →
      min (|b - cHat.1|) (|b - cHat.2|) ≤ δ_sep →
      |cHat.1 - a| ≤ δ_sep ∧ |cHat.2 - b| ≤ δ_sep := fun {a b} _ hab ha hb ↦ by
    rcases min_le_iff.mp ha with ha1 | ha2 <;> rcases min_le_iff.mp hb with hb1 | hb2
    · exfalso
      have h1 := abs_le.mp ha1; have h2 := abs_le.mp hb1; linarith
    · exact ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩
    · exfalso
      have h1 := abs_le.mp ha2; have h2 := abs_le.mp hb1; linarith
    · exfalso
      have h1 := abs_le.mp ha2; have h2 := abs_le.mp hb2; linarith
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hdiff : |ν₁ - ν₂| = ν₂ - ν₁ := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    exact hmatch hlt (hdiff ▸ hgap) hd1 hd2
  · have hdiff : |ν₁ - ν₂| = ν₁ - ν₂ := abs_of_pos (sub_pos.mpr hlt)
    exact hmatch hlt (hdiff ▸ hgap) hd2 hd1

/-- Empirical average `θ̄ := m⁻¹ • ∑ k, θ k` of `m` source vectors in
`EuclideanSpace ℝ (Fin d)`. -/
def sourceSampleMean {d m : ℕ} (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, θ k

lemma sourceSampleMean_def {d m : ℕ} (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sourceSampleMean θ = (m : ℝ)⁻¹ • ∑ k : Fin m, θ k := by rfl

/-- Leading unit eigenvector `û := topUnitEigenvector d hd (centeredSampleCov θ₁)` computed from
the first-split source estimators (Algorithm 2, Step 2). -/
def sampleSplitAxis {d m : ℕ} (hd : 1 ≤ d) (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Matrix.topUnitEigenvector d hd (Matrix.centeredSampleCov θ₁)

lemma sampleSplitAxis_def {d m : ℕ} (hd : 1 ≤ d) (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleSplitAxis hd θ₁ = Matrix.topUnitEigenvector d hd (Matrix.centeredSampleCov θ₁) := by
  rfl

@[simp]
theorem norm_sampleSplitAxis {d m : ℕ} (hd : 1 ≤ d) (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ‖sampleSplitAxis hd θ₁‖ = 1 := by
  rw [sampleSplitAxis_def]; exact Matrix.norm_topUnitEigenvector d hd _

/-- First-split scalar projections `t_k^{(1)} := ⟪û, θ₁ k - θ̄₁⟫_ℝ`
(Algorithm 2, Step 2). -/
def sampleSplitProjFirst {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  fun k ↦ ⟪sampleSplitAxis hd θ₁, θ₁ k - sourceSampleMean θ₁⟫_ℝ

lemma sampleSplitProjFirst_def {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleSplitProjFirst hd θ₁ =
      fun k ↦ ⟪sampleSplitAxis hd θ₁, θ₁ k - sourceSampleMean θ₁⟫_ℝ := by rfl

@[simp]
theorem sampleSplitProjFirst_apply {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    sampleSplitProjFirst hd θ₁ k = ⟪sampleSplitAxis hd θ₁, θ₁ k - sourceSampleMean θ₁⟫_ℝ := by
  rfl

/-- Ordered 1D 2-means cluster centers `(ĉ₁, ĉ₂)` fitted to `sampleSplitProjFirst hd θ₁`. -/
def sampleSplitCenters {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ × ℝ :=
  oneDimTwoMeansCenters (sampleSplitProjFirst hd θ₁)

lemma sampleSplitCenters_def {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleSplitCenters hd θ₁ = oneDimTwoMeansCenters (sampleSplitProjFirst hd θ₁) := by rfl

/-- First recovered cluster `Ĝ₁` returned by Algorithm 2:
indices `k ∈ Fin m` whose second-split projection `⟪û, θ₂ k - θ̄₁⟫_ℝ` is at least as close to
`ĉ₁` as to `ĉ₂`. -/
def sampleSplitClusterFirst {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) : Finset (Fin m) :=
  let uHat := sampleSplitAxis hd θ₁
  let θbar₁ := sourceSampleMean θ₁
  let cHat := sampleSplitCenters hd θ₁
  Finset.univ.filter fun k ↦
    |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.1| ≤ |⟪uHat, θ₂ k - θbar₁⟫_ℝ - cHat.2|

lemma sampleSplitClusterFirst_def {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleSplitClusterFirst hd θ₁ θ₂ =
      Finset.univ.filter fun k ↦
        |⟪sampleSplitAxis hd θ₁, θ₂ k - sourceSampleMean θ₁⟫_ℝ -
            (sampleSplitCenters hd θ₁).1| ≤
          |⟪sampleSplitAxis hd θ₁, θ₂ k - sourceSampleMean θ₁⟫_ℝ -
            (sampleSplitCenters hd θ₁).2| := by rfl

@[simp]
theorem mem_sampleSplitClusterFirst_iff {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    k ∈ sampleSplitClusterFirst hd θ₁ θ₂ ↔
      |⟪sampleSplitAxis hd θ₁, θ₂ k - sourceSampleMean θ₁⟫_ℝ -
          (sampleSplitCenters hd θ₁).1| ≤
        |⟪sampleSplitAxis hd θ₁, θ₂ k - sourceSampleMean θ₁⟫_ℝ -
          (sampleSplitCenters hd θ₁).2| := by
  simp [sampleSplitClusterFirst_def]

/-- Second recovered cluster `Ĝ₂ := Ĝ₁ᶜ` returned by Algorithm 2. -/
def sampleSplitClusterSecond {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) : Finset (Fin m) :=
  (sampleSplitClusterFirst hd θ₁ θ₂)ᶜ

lemma sampleSplitClusterSecond_def {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleSplitClusterSecond hd θ₁ θ₂ = (sampleSplitClusterFirst hd θ₁ θ₂)ᶜ := by rfl

@[simp]
theorem mem_sampleSplitClusterSecond_iff {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    k ∈ sampleSplitClusterSecond hd θ₁ θ₂ ↔ k ∉ sampleSplitClusterFirst hd θ₁ θ₂ := by
  simp [sampleSplitClusterSecond_def]

/-- Unordered partition pair `{Ĝ₁, Ĝ₂}` returned by Algorithm 2. -/
def sampleSplitClusterPair {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) : Set (Finset (Fin m)) :=
  {sampleSplitClusterFirst hd θ₁ θ₂, sampleSplitClusterSecond hd θ₁ θ₂}

lemma sampleSplitClusterPair_def {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleSplitClusterPair hd θ₁ θ₂ =
      {sampleSplitClusterFirst hd θ₁ θ₂, sampleSplitClusterSecond hd θ₁ θ₂} := by rfl

/-- `sampleSplitClusterFirst` and `sampleSplitClusterSecond` are always disjoint. -/
theorem disjoint_sampleSplitCluster {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Disjoint (sampleSplitClusterFirst hd θ₁ θ₂) (sampleSplitClusterSecond hd θ₁ θ₂) := by
  rw [sampleSplitClusterSecond_def]; exact disjoint_compl_right

/-- `sampleSplitClusterFirst` and `sampleSplitClusterSecond` partition `Finset.univ`. -/
theorem union_sampleSplitCluster {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    sampleSplitClusterFirst hd θ₁ θ₂ ∪ sampleSplitClusterSecond hd θ₁ θ₂ = Finset.univ := by
  rw [sampleSplitClusterSecond_def]; exact Finset.union_compl _

/-- Exact partition equality `{Ĝ₁, Ĝ₂} = {G₁, G₁ᶜ}` holds iff `Ĝ₁ = G₁ ∨ Ĝ₁ = G₁ᶜ`. -/
theorem sampleSplitClusterPair_eq_iff {d m : ℕ} (hd : 1 ≤ d)
    (θ₁ θ₂ : Fin m → EuclideanSpace ℝ (Fin d)) (G₁ : Finset (Fin m)) :
    sampleSplitClusterPair hd θ₁ θ₂ = {G₁, G₁ᶜ} ↔
      sampleSplitClusterFirst hd θ₁ θ₂ = G₁ ∨ sampleSplitClusterFirst hd θ₁ θ₂ = G₁ᶜ := by
  rw [sampleSplitClusterPair_def, sampleSplitClusterSecond_def]
  constructor
  · intro heq
    have hmem : sampleSplitClusterFirst hd θ₁ θ₂ ∈ ({G₁, G₁ᶜ} : Set (Finset (Fin m))) :=
      heq ▸ Set.mem_insert _ _
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  · rintro (h | h)
    · rw [h]
    · rw [h, compl_compl, Set.pair_comm]

/-- Continuity of `sourceSampleMean`. -/
theorem continuous_sourceSampleMean {d m : ℕ} :
    Continuous (sourceSampleMean (d := d) (m := m)) := by
  rw [funext sourceSampleMean_def]
  have hsum : Continuous (fun θ : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin m, θ k) :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k
  exact hsum.const_smul (m : ℝ)⁻¹

/-- Continuity of `Matrix.centeredSampleCov`. -/
private lemma continuous_centeredSampleCov {d m : ℕ} :
    Continuous (Matrix.centeredSampleCov (m := m) (d := d)) := by
  refine continuous_matrix fun i j ↦ ?_
  have hfun : (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ Matrix.centeredSampleCov x i j) =
      fun x ↦ (m : ℝ)⁻¹ * ∑ k : Fin m,
        (x k - sourceSampleMean x).ofLp i * (x k - sourceSampleMean x).ofLp j := by
    ext x; simp [Matrix.centeredSampleCov_apply, sourceSampleMean_def]
  rw [hfun]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
  have hdiff : Continuous (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
      (x k - sourceSampleMean x).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp ((continuous_apply k).sub continuous_sourceSampleMean)
  exact ((continuous_apply i).comp hdiff).mul ((continuous_apply j).comp hdiff)

/-- Borel measurability of `sampleSplitAxis hd`. -/
@[fun_prop]
theorem measurable_sampleSplitAxis {d m : ℕ} (hd : 1 ≤ d) :
    Measurable (sampleSplitAxis (m := m) hd) := by
  rw [funext (sampleSplitAxis_def hd)]
  exact (Matrix.measurable_topUnitEigenvector d hd).comp continuous_centeredSampleCov.measurable

/-- Borel measurability of `sampleSplitProjFirst hd`. -/
@[fun_prop]
theorem measurable_sampleSplitProjFirst {d m : ℕ} (hd : 1 ≤ d) :
    Measurable (sampleSplitProjFirst (m := m) hd) := by
  rw [funext (sampleSplitProjFirst_def hd)]
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hsub : Measurable (fun θ₁ : Fin m → EuclideanSpace ℝ (Fin d) ↦
      θ₁ k - sourceSampleMean θ₁) :=
    (measurable_pi_apply k).sub continuous_sourceSampleMean.measurable
  exact continuous_inner.measurable.comp ((measurable_sampleSplitAxis hd).prodMk hsub)

/-- Borel measurability of `sampleSplitCenters hd`. -/
@[fun_prop]
theorem measurable_sampleSplitCenters {d m : ℕ} (hd : 1 ≤ d) :
    Measurable (sampleSplitCenters (m := m) hd) := by
  rw [funext (sampleSplitCenters_def hd)]
  exact measurable_oneDimTwoMeansCenters.comp (measurable_sampleSplitProjFirst hd)

/-- Joint Borel measurability of every cluster-assignment fiber
`{(θ₁, θ₂) | sampleSplitClusterFirst hd θ₁ θ₂ = G}`. -/
theorem measurableSet_sampleSplitClusterFirst_eq {d m : ℕ} (hd : 1 ≤ d) (G : Finset (Fin m)) :
    MeasurableSet
      {p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) |
        sampleSplitClusterFirst hd p.1 p.2 = G} := by
  let proj : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun k p ↦ ⟪sampleSplitAxis hd p.1, p.2 k - sourceSampleMean p.1⟫_ℝ
  have hproj_meas : ∀ k : Fin m, Measurable (proj k) := fun k ↦
    continuous_inner.measurable.comp
      (((measurable_sampleSplitAxis hd).comp measurable_fst).prodMk
        (((measurable_pi_apply k).comp measurable_snd).sub
          (continuous_sourceSampleMean.measurable.comp measurable_fst)))
  have hc1_meas : Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) ↦ (sampleSplitCenters hd p.1).1) :=
    measurable_fst.comp ((measurable_sampleSplitCenters hd).comp measurable_fst)
  have hc2_meas : Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) ↦ (sampleSplitCenters hd p.1).2) :=
    measurable_snd.comp ((measurable_sampleSplitCenters hd).comp measurable_fst)
  have hmem_meas : ∀ k : Fin m, MeasurableSet
      {p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) |
        k ∈ sampleSplitClusterFirst hd p.1 p.2} := fun k ↦ by
    have heq : {p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) |
        k ∈ sampleSplitClusterFirst hd p.1 p.2} =
        {p | |proj k p - (sampleSplitCenters hd p.1).1| ≤
          |proj k p - (sampleSplitCenters hd p.1).2|} := by
      ext p; dsimp only [proj]; simp only [Set.mem_ofPred_eq]; rw [mem_sampleSplitClusterFirst_iff]
    rw [heq]
    exact measurableSet_le
      (continuous_abs.measurable.comp ((hproj_meas k).sub hc1_meas))
      (continuous_abs.measurable.comp ((hproj_meas k).sub hc2_meas))
  have hfiber : {p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) |
      sampleSplitClusterFirst hd p.1 p.2 = G} =
      ⋂ k : Fin m, if k ∈ G then {p | k ∈ sampleSplitClusterFirst hd p.1 p.2}
        else {p | k ∈ sampleSplitClusterFirst hd p.1 p.2}ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hp k
      by_cases hk : k ∈ G
      · simp only [hk, ↓reduceIte, Set.mem_ofPred_eq]
        rwa [hp]
      · simp only [hk, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq]
        rwa [hp]
    · intro hp
      ext k
      have hpk := hp k
      by_cases hk : k ∈ G
      · simp only [hk, ↓reduceIte, Set.mem_ofPred_eq] at hpk
        exact ⟨fun _ ↦ hk, fun _ ↦ hpk⟩
      · simp only [hk, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hpk
        exact ⟨fun hmem ↦ absurd hmem hpk, fun hmem ↦ absurd hmem hk⟩
  rw [hfiber]
  refine MeasurableSet.iInter fun k ↦ ?_
  split_ifs
  · exact hmem_meas k
  · exact (hmem_meas k).compl

/-- Measurability helper for downstream compositions: any function
`F (sampleSplitClusterFirst hd θ₁ θ₂) x` into a measurable space `β` is measurable whenever each
slice `F G` is measurable. -/
theorem measurable_comp_sampleSplitClusterFirst {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {d m : ℕ} (hd : 1 ≤ d)
    {θ₁ θ₂ : Ω → Fin m → EuclideanSpace ℝ (Fin d)} (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    {x : Ω → α} {F : Finset (Fin m) → α → β} (hF : ∀ G, Measurable (fun ω ↦ F G (x ω))) :
    Measurable (fun ω ↦ F (sampleSplitClusterFirst hd (θ₁ ω) (θ₂ ω)) (x ω)) := by
  intro U hU
  have heq : (fun ω ↦ F (sampleSplitClusterFirst hd (θ₁ ω) (θ₂ ω)) (x ω)) ⁻¹' U =
      ⋃ G : Finset (Fin m),
        ((fun ω ↦ (θ₁ ω, θ₂ ω)) ⁻¹' {p | sampleSplitClusterFirst hd p.1 p.2 = G}) ∩
          ((fun ω ↦ F G (x ω)) ⁻¹' U) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω; exact ⟨sampleSplitClusterFirst hd (θ₁ ω) (θ₂ ω), rfl, hω⟩
    · rintro ⟨G, rfl, hω⟩; exact hω
  rw [heq]
  exact MeasurableSet.iUnion fun G ↦
    ((hθ₁.prodMk hθ₂) (measurableSet_sampleSplitClusterFirst_eq hd G)).inter ((hF G) hU)

end AlgorithmTwo

end Papers.arxiv_2605_09471

end
