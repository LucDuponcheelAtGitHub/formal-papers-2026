module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Computability.Complexity.TwoMeansHardness
public import Papers.arxiv_2603_00210.UniversalHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_00210.PolyTimeLogApprox

/-!
# Case Studies in Clustering Paradigms: `k`-Means and Spherical Gaussian Mixture Models

This module formalizes Sections 4.1 and 4.2 of Angshul Majumdar, *"Universal NP-Hardness of
Clustering under General Utilities"* (`arXiv:2603.00210`), under standard Lean axioms:

- **Section 4.1 — `k`-Means Clustering** (`kmeansCenterCost`, `uKMeans`, `uKMeansSqDist`,
  `uKMeans_eq_uKMeansSqDist`, `polyTimeVerifiable_uKMeansSqDist`,
  `mem_euclideanKMeans_iff_le_optUCP`, `exists_centers_kmeansCenterCost_le_kmeansCost`,
  `exists_kPartition_kmeansCost_le_kmeansCenterCost`, `kmeans_ucp_specialization` for
  `prop:kmeans_ucp_final` at `main.tex:616`, and `kmeans_npHard` for `prop:kmeans_nphard_final` at
  `main.tex:627`).
- **Section 4.2 — Spherical Gaussian Mixture Models (GMMs) and EM** (`SphericalGMMParams`,
  `gmmLogLikelihood`, `gmmLogLikelihood_eq_const_add_kernelLogLikelihood`, `gmmMAPFinpartition`,
  `gmm_mapPartition_emptyCell_counterexample` + sharp repair `gmm_ucp_equivalence` for
  `prop:gmm_ucp_final` at `main.tex:684`, and `SphericalTwoGMMMLE_npHard` +
  `SphericalTwoGMMMLEFull_npHard` for `prop:gmm_nphard_final` at `main.tex:695`).
-/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib PaperLib.Statistics.Clustering PaperLib.Computability.Complexity
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Section 4.1: Euclidean `k`-Means Clustering (`main.tex:575–637`) -/

/-- Center-based Euclidean `k`-means objective `Φ_km(μ₁, ..., μ_k) = ∑_i min_a ‖x_i - μ_a‖₂²`
(`eq:kmeans_center`, `main.tex:589`). -/
@[expose]
def kmeansCenterCost (n d : ℕ) (points : List (List ℚ)) {k : ℕ} (hk : 1 ≤ k)
    (μ : Fin k → ℕ → ℚ) : ℚ :=
  ∑ i : Fin n, univ.inf' ⟨⟨0, hk⟩, mem_univ _⟩ fun a : Fin k ↦
    ∑ r ∈ Finset.range d, (pointCoord points i.1 r - μ a r) ^ 2

/-- Every `k`-partition `P ∈ kPartitions (Fin n) k` (`1 ≤ k`) induces empirical centroids
`μ : Fin k → ℕ → ℚ` satisfying `kmeansCenterCost n d points hk μ ≤ kmeansCost n d points P`. -/
theorem exists_centers_kmeansCenterCost_le_kmeansCost {n d k : ℕ} (points : List (List ℚ))
    (hk : 1 ≤ k) {P : Finpartition (univ : Finset (Fin n))} (hP : P ∈ kPartitions (Fin n) k) :
    ∃ μ : Fin k → ℕ → ℚ, kmeansCenterCost n d points hk μ ≤ kmeansCost n d points P := by
  let e : P.parts ≃ Fin k := P.parts.equivFin.trans (finCongr (mem_kPartitions_iff.mp hP))
  let μ : Fin k → ℕ → ℚ := fun a r ↦ centroidCoord points (e.symm a).1 r
  refine ⟨μ, ?_⟩
  unfold kmeansCenterCost
  rw [kmeansCost_eq_sum_parts, sum_parts P]
  refine sum_le_sum fun C hC ↦ ?_
  rw [kmeansClusterCost_eq_sum_sq_centroid]
  refine sum_le_sum fun i _ ↦ ?_
  have hmem : e ⟨C, hC⟩ ∈ (univ : Finset (Fin k)) := mem_univ _
  have hle := inf'_le (fun a : Fin k ↦
    ∑ r ∈ Finset.range d, (pointCoord points i.1 r - μ a r) ^ 2) hmem
  simpa [μ] using hle

private def bestFinpartition {n k : ℕ} (best : Fin n → Fin k) :
    Finpartition (univ : Finset (Fin n)) :=
  Finpartition.ofErase (univ.image fun a : Fin k ↦ univ.filter fun i : Fin n ↦ best i = a)
    (by
      apply Set.PairwiseDisjoint.supIndep
      intro A hA B hB hAB
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hA hB
      rcases hA with ⟨a₁, rfl⟩
      rcases hB with ⟨a₂, rfl⟩
      refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hAB ?_
      simp only [id_eq, mem_filter, mem_univ, true_and] at hi1 hi2
      rw [← hi1, hi2])
    (by
      ext i
      simp only [sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion, mem_univ,
        true_and, mem_filter, iff_true]
      exact ⟨best i, rfl⟩)

/-- Conversely, for any `1 ≤ k ≤ n` and any centers `μ : Fin k → ℕ → ℚ`, there exists a
`k`-partition `P ∈ kPartitions (Fin n) k` with
`kmeansCost n d points P ≤ kmeansCenterCost n d points hk μ` (`main.tex:603`). -/
theorem exists_kPartition_kmeansCost_le_kmeansCenterCost {n d k : ℕ} (points : List (List ℚ))
    (hk : 1 ≤ k) (hkle : k ≤ n) (μ : Fin k → ℕ → ℚ) :
    ∃ P ∈ kPartitions (Fin n) k,
      kmeansCost n d points P ≤ kmeansCenterCost n d points hk μ := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  let f (i : Fin n) (a : Fin k) : ℚ :=
    ∑ r ∈ Finset.range d, (pointCoord points i.1 r - μ a r) ^ 2
  have hbest : ∀ i : Fin n, ∃ a ∈ (univ : Finset (Fin k)), univ.inf' hne (f i) = f i a :=
    fun i ↦ exists_mem_eq_inf' hne (f i)
  let best (i : Fin n) : Fin k := Classical.choose (hbest i)
  have hbest_eq : ∀ i : Fin n, univ.inf' hne (f i) = f i (best i) :=
    fun i ↦ (Classical.choose_spec (hbest i)).2
  let Q := bestFinpartition best
  have hQcard : Q.parts.card ≤ k :=
    card_erase_le.trans (card_image_le.trans_eq (by simp))
  have hQprop : ∀ D ∈ Q.parts, ∃ a : Fin k, ∀ i ∈ D, best i = a := by
    intro D hD
    simp only [Q, bestFinpartition, Finpartition.ofErase_parts, mem_erase, mem_image, mem_univ,
      true_and] at hD
    rcases hD with ⟨_, a, rfl⟩
    exact ⟨a, fun i hi ↦ (mem_filter.mp hi).2⟩
  obtain ⟨P, hPk, hPprop⟩ :=
    exists_kPartition_of_le_of_hereditary (Q := Q)
      (PropPart := fun D ↦ ∃ a : Fin k, ∀ i ∈ D, best i = a)
      (fun hCD _ ⟨a, ha⟩ ↦ ⟨a, fun i hi ↦ ha i (hCD hi)⟩)
      hQprop hQcard (by simpa [Fintype.card_fin] using hkle)
  refine ⟨P, hPk, ?_⟩
  unfold kmeansCenterCost
  rw [kmeansCost_eq_sum_parts, sum_parts P]
  refine sum_le_sum fun C hC ↦ ?_
  obtain ⟨a, ha⟩ := hPprop C hC
  calc
    kmeansClusterCost d points C ≤ ∑ i ∈ C, f i a :=
      kmeansClusterCost_le_sum_sq_sub_center d points (P.nonempty_of_mem_parts hC) (μ a)
    _ = ∑ i ∈ C, univ.inf' hne (f i) :=
      sum_congr rfl fun i hi ↦ by rw [hbest_eq i, ha i hi]

/-- Partition utility `U_km(Π; d) = - Φ_km(Π)` for Euclidean `k`-means (`eq:U_kmeans_final`,
`main.tex:610`). -/
@[expose]
def uKMeans (n d : ℕ) (points : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) (_dist : Fin n → Fin n → ℚ) : ℚ :=
  - kmeansCost n d points P

/-- **Proposition 4.1 (`prop:kmeans_ucp_final`, `main.tex:616`) — UCP Specialization for
`k`-Means**: maximizing `uKMeans` over all `k`-partitions `P ∈ kPartitions (Fin n) k` is equivalent
to minimizing the Euclidean `k`-means objective `kmeansCost`. -/
theorem kmeans_ucp_specialization {n d k : ℕ} (points : List (List ℚ))
    (dist : Fin n → Fin n → ℚ) (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card (Fin n)) :
    (∀ {P : Finpartition (univ : Finset (Fin n))}, P ∈ kPartitions (Fin n) k →
      (uKMeans n d points P dist = optUCP dist k (uKMeans n d points) hk1 hkle ↔
        ∀ Q ∈ kPartitions (Fin n) k, kmeansCost n d points P ≤ kmeansCost n d points Q)) ∧
    ∀ B : ℚ, (-B ≤ optUCP dist k (uKMeans n d points) hk1 hkle ↔
      ∃ Q ∈ kPartitions (Fin n) k, kmeansCost n d points Q ≤ B) := by
  refine ⟨fun {P} hP ↦ ?_, fun B ↦ ?_⟩
  · constructor
    · intro hEq Q hQ
      have hle := le_optUCP dist (uKMeans n d points) hk1 hkle hQ
      rw [← hEq] at hle
      unfold uKMeans at hle
      linarith
    · intro hmin
      apply le_antisymm (le_optUCP dist (uKMeans n d points) hk1 hkle hP)
      rw [optUCP_eq_sup', sup'_le_iff]
      intro Q hQ
      unfold uKMeans
      exact neg_le_neg (hmin Q hQ)
  · rw [le_optUCP_iff]
    refine exists_congr fun Q ↦ and_congr_right fun _ ↦ ?_
    unfold uKMeans
    exact neg_le_neg_iff

/-- **Proposition 4.2 (`prop:kmeans_nphard_final`, `main.tex:627`) — NP-Hardness of Euclidean
`k`-Means**: both `EuclideanKMeans` and `TwoMeans` (`k = 2`) are `NP`-hard (and `NP`-complete). -/
theorem kmeans_npHard :
    NPHard encEuclideanKMeans EuclideanKMeans ∧
    NPHard encEuclideanKMeans TwoMeans ∧
    NPComplete encEuclideanKMeans EuclideanKMeans ∧
    NPComplete encEuclideanKMeans TwoMeans :=
  ⟨EuclideanKMeans_npHard, TwoMeans_npHard, EuclideanKMeans_npComplete, TwoMeans_npComplete⟩

/-- Exact `optUCP` threshold equivalence for `EuclideanKMeans` (`main.tex:610–623`). -/
theorem mem_euclideanKMeans_iff_le_optUCP (x : EuclideanKMeansInstance)
    (hk1 : 1 ≤ x.k) (hkle : x.k ≤ x.n) (dist : Fin x.n → Fin x.n → ℚ) :
    x ∈ EuclideanKMeans ↔
      - x.bound ≤ optUCP dist x.k (uKMeans x.n x.d x.points) hk1
        (by simpa [Fintype.card_fin] using hkle) := by
  rw [(kmeans_ucp_specialization x.points dist hk1
    (by simpa [Fintype.card_fin] using hkle)).2 x.bound, mem_euclideanKMeans_iff]
  constructor
  · rintro ⟨P, hPcard, hcost⟩
    exact ⟨P, mem_kPartitions_iff.mpr hPcard, hcost⟩
  · rintro ⟨P, hPk, hcost⟩
    exact ⟨P, mem_kPartitions_iff.mp hPk, hcost⟩

/-- Metric-only squared-distance `k`-means partition utility
`U_km^{(d)}(Π; d) = - ∑_{C ∈ Π} (1 / (2 |C|)) ∑_{i, j ∈ C} d(i, j)²` (`main.tex:582, 599, 610`). -/
@[expose]
def uKMeansSqDist : PartitionUtilityFamily :=
  fun P dist ↦ - ∑ C ∈ P.parts, (∑ i ∈ C, ∑ j ∈ C, (dist i j) ^ 2) / (2 * (C.card : ℚ))

/-- When `dist` agrees with the Euclidean distances induced by `points`
(`d(i, j)² = ‖x_i - x_j‖₂²`), `uKMeans` coincides identically with the metric-only utility
`uKMeansSqDist`. -/
theorem uKMeans_eq_uKMeansSqDist {n d : ℕ} (points : List (List ℚ))
    (P : Finpartition (univ : Finset (Fin n))) (dist : Fin n → Fin n → ℚ)
    (hdist : ∀ i j : Fin n, (dist i j) ^ 2 =
      ∑ r ∈ Finset.range d, (pointCoord points i.1 r - pointCoord points j.1 r) ^ 2) :
    uKMeans n d points P dist = uKMeansSqDist P dist := by
  unfold uKMeans uKMeansSqDist
  rw [kmeansCost_eq_sum_parts]
  congr 1
  refine sum_congr rfl fun C hCP ↦ ?_
  rw [kmeansClusterCost_eq_half_pairwise d points (P.nonempty_of_mem_parts hCP)]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ (hdist i j).symm

private def uKMeansSqDistClusterCode (q : (UCPInput × List ℕ) × ℕ) : ℚ :=
  let n := q.1.1.n
  let dist := q.1.1.dist
  let assign := q.1.2
  let a := q.2
  let cnt : ℚ :=
    ((List.range n).map fun i ↦ if decide (assign.getD i 0 = a) then (1 : ℚ) else 0).sum
  let pairSum : ℚ :=
    ((List.range n).map fun i ↦
      ((List.range n).map fun j ↦
        if decide (assign.getD i 0 = a) && decide (assign.getD j 0 = a) then
          distEntry dist i j * distEntry dist i j
        else 0).sum).sum
  if decide (cnt = 0) then 0 else pairSum / (2 * cnt)

private def uKMeansSqDistEvalCode (p : UCPInput × List ℕ) : ℚ :=
  - (((List.range p.1.n).filter fun a ↦ decide (a < p.1.k)).map fun a ↦
      uKMeansSqDistClusterCode (p, a)).sum

private lemma sum_map_range_rat_gmm (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- `uKMeansSqDist` satisfies Assumption 3.2 (`PolyTimeVerifiable`). -/
theorem polyTimeVerifiable_uKMeansSqDist : PolyTimeVerifiable uKMeansSqDist := by
  refine ⟨uKMeansSqDistEvalCode, ?_, fun x assign h ↦ ?_⟩
  · let E := encPair encUCPInput (encList encNat)
    let E₁ := encPair E encUnary
    have hq : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1) E encUCPInput := fst _ _
    have hn : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.n) E encUnary :=
      encUCPInput_n_polyTime hq
    have hk : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.1.k) E encNat :=
      encUCPInput_k_polyTime hq
    have hcl : ComputableInPolyTime uKMeansSqDistClusterCode E₁ encRat := by
      have hn₁ : ComputableInPolyTime (fun q : (UCPInput × List ℕ) × ℕ ↦ q.1.1.n) E₁ encUnary :=
        hn.comp (fst _ _)
      have hcnt : ComputableInPolyTime
          (fun q : (UCPInput × List ℕ) × ℕ ↦
            ((List.range q.1.1.n).map fun i ↦
              if decide (q.1.2.getD i 0 = q.2) then (1 : ℚ) else 0).sum)
          E₁ encRat := by
        refine computableInPolyTime_rat_listSum'
          (mapWithInput (ComputableInPolyTime.range.comp hn₁) ?_)
        let E₂ := encPair E₁ encUnary
        have hq₂ : ComputableInPolyTime (fun r : ((UCPInput × List ℕ) × ℕ) × ℕ ↦ r.1.1)
            E₂ E := (fst E encUnary).comp (fst E₁ encUnary)
        have hassign : ComputableInPolyTime (fun p : UCPInput × List ℕ ↦ p.2)
            E (encList encNat) := snd encUCPInput (encList encNat)
        have hasg := listGetDWithInput (hassign.comp hq₂) (snd E₁ encUnary) 0
        have ha := unary_to_binary.comp ((snd E encUnary).comp (fst E₁ encUnary))
        exact ite' (decide_eq' hasg ha) (const 1) (const 0)
      have hpair : ComputableInPolyTime
          (fun q : (UCPInput × List ℕ) × ℕ ↦
            ((List.range q.1.1.n).map fun i ↦
              ((List.range q.1.1.n).map fun j ↦
                if decide (q.1.2.getD i 0 = q.2) && decide (q.1.2.getD j 0 = q.2) then
                  distEntry q.1.1.dist i j * distEntry q.1.1.dist i j
                else 0).sum).sum)
          E₁ encRat := by
        refine computableInPolyTime_rat_listSum'
          (mapWithInput (ComputableInPolyTime.range.comp hn₁) ?_)
        refine computableInPolyTime_rat_listSum'
          (mapWithInput (ComputableInPolyTime.range.comp (hn₁.comp (fst _ _))) ?_)
        let E₃ := encPair (encPair E₁ encUnary) encUnary
        have hq₃ : ComputableInPolyTime (fun u : (((UCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ u.1.1)
            E₃ E₁ := (fst _ _).comp (fst _ _)
        have hqE : ComputableInPolyTime (fun u : (((UCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ u.1.1.1)
            E₃ E := (fst E encUnary).comp hq₃
        have hdist := encUCPInput_dist_polyTime ((fst encUCPInput (encList encNat)).comp hqE)
        have hi := (snd E₁ encUnary).comp (fst (encPair E₁ encUnary) encUnary)
        have hj := snd (encPair E₁ encUnary) encUnary
        have ha := unary_to_binary.comp ((snd E encUnary).comp hq₃)
        have hasg_i := listGetDWithInput
          ((snd encUCPInput (encList encNat)).comp hqE) hi 0
        have hasg_j := listGetDWithInput
          ((snd encUCPInput (encList encNat)).comp hqE) hj 0
        have hdij : ComputableInPolyTime
            (fun u : (((UCPInput × List ℕ) × ℕ) × ℕ) × ℕ ↦ distEntry u.1.1.1.1.dist u.1.2 u.2)
            E₃ encRat :=
          computableInPolyTime_distEntry_unary hdist hi hj
        exact ite' (bool_and' (decide_eq' hasg_i ha) (decide_eq' hasg_j ha))
          (rat_mul' hdij hdij) (const 0)
      unfold uKMeansSqDistClusterCode
      exact ite' (rat_isZero' hcnt) (const 0) (rat_div' hpair (rat_mul' (const 2) hcnt))
    have hfilt : ComputableInPolyTime
        (fun p : UCPInput × List ℕ ↦ (List.range p.1.n).filter fun a ↦ decide (a < p.1.k))
        E (encList encUnary) :=
      filterWithInput (ComputableInPolyTime.range.comp hn)
        (binary_lt' (unary_to_binary.comp (snd _ _)) (hk.comp (fst _ _)))
    unfold uKMeansSqDistEvalCode
    exact rat_neg' (computableInPolyTime_rat_listSum' (mapWithInput hfilt hcl))
  · let clOf (a : ℕ) : Finset (Fin x.n) := univ.filter fun i : Fin x.n ↦ assign.getD i.1 0 = a
    have hcl_eval : ∀ a : ℕ, uKMeansSqDistClusterCode ((x, assign), a) =
        (∑ i ∈ clOf a, ∑ j ∈ clOf a, (ucpDist x i j) ^ 2) / (2 * ((clOf a).card : ℚ)) := by
      intro a
      unfold uKMeansSqDistClusterCode
      dsimp only
      have hcnt_eq :
          ((List.range x.n).map fun i ↦ if decide (assign.getD i 0 = a) then (1 : ℚ) else 0).sum =
            ((clOf a).card : ℚ) := by
        rw [sum_map_range_rat_gmm, ← Fin.sum_univ_eq_sum_range, Finset.card_eq_sum_ones,
          Nat.cast_sum, sum_filter]
        exact sum_congr rfl fun i _ ↦ by simp
      have hpair_eq :
          ((List.range x.n).map fun i ↦
            ((List.range x.n).map fun j ↦
              if decide (assign.getD i 0 = a) && decide (assign.getD j 0 = a) then
                distEntry x.dist i j * distEntry x.dist i j
              else 0).sum).sum =
            ∑ i ∈ clOf a, ∑ j ∈ clOf a, (ucpDist x i j) ^ 2 := by
        rw [sum_map_range_rat_gmm, ← Fin.sum_univ_eq_sum_range]
        simp_rw [sum_map_range_rat_gmm, ← Fin.sum_univ_eq_sum_range, ucpDist_eq_distEntry,
          ← sq]
        rw [sum_filter]
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : assign.getD i.1 0 = a
        · simp only [hi, decide_true, Bool.true_and, ↓reduceIte]
          dsimp only [clOf]
          rw [sum_filter]
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases hj : assign.getD j.1 0 = a
          · simp only [hj, decide_true, ↓reduceIte]
          · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            sum_const_zero]
      rw [hcnt_eq, hpair_eq]
      by_cases h0 : ((clOf a).card : ℚ) = 0
      · simp [h0]
      · simp [h0]
    have hparts_bij :
        ((List.range x.n).filter fun a ↦ decide (a < x.k)) =
          (List.range x.k).map id := by
      have hkle : x.k ≤ x.n := h.2.1
      clear hcl_eval
      have hsub : x.n = x.k + (x.n - x.k) := (Nat.add_sub_of_le hkle).symm
      rw [hsub, List.range_add, List.filter_append]
      have h1 : (List.range x.k).filter (fun a ↦ decide (a < x.k)) = List.range x.k :=
        List.filter_eq_self.mpr fun a ha ↦ decide_eq_true (List.mem_range.mp ha)
      have h2 : ((List.range (x.n - x.k)).map (x.k + ·)).filter
          (fun a ↦ decide (a < x.k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [List.mem_map, List.mem_range] at ha
        rcases ha with ⟨b, _, rfl⟩
        simp
      rw [h1, h2, List.append_nil, List.map_id]
    unfold uKMeansSqDistEvalCode uKMeansSqDist
    rw [hparts_bij, List.map_id, sum_map_range_rat_gmm]
    congr 1
    have hinj : Set.InjOn clOf (Finset.range x.k : Finset ℕ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨i, hi, heqi⟩ := h.2.2.2.2 a₁ (mem_range.mp ha₁)
      have hmem : (⟨i, hi⟩ : Fin x.n) ∈ clOf a₁ := mem_filter.mpr ⟨mem_univ _, heqi⟩
      rw [heq] at hmem
      exact heqi.symm.trans (mem_filter.mp hmem).2
    rw [partitionOfAssign_parts, sum_image (fun a₁ ha₁ a₂ ha₂ heq ↦ hinj ha₁ ha₂ heq)]
    exact sum_congr rfl fun a _ ↦ hcl_eval a

/-! ### 2. Section 4.2: Spherical Gaussian Mixture Models and EM (`main.tex:639–705`) -/

/-- Squared Euclidean distance `‖x - y‖₂² = ∑_{r < p} (x_r - y_r)²` on `Fin p → ℝ`. -/
@[expose]
def euclidSqDist {p : ℕ} (x y : Fin p → ℝ) : ℝ :=
  ∑ r : Fin p, (x r - y r) ^ 2

theorem euclidSqDist_nonneg {p : ℕ} (x y : Fin p → ℝ) : 0 ≤ euclidSqDist x y :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Parameter tuple `θ = (π, μ, σ)` for a `k`-component spherical Gaussian mixture model in `ℝ^p`
with shared variance `σ²` (`eq:gmm_model`, `main.tex:647`). -/
@[ext]
structure SphericalGMMParams (k p : ℕ) where
  /-- Mixing weights `π ∈ Δ^{k - 1}`. -/
  weights : Fin k → ℝ
  /-- Component centers `μ_1, ..., μ_k ∈ ℝ^p`. -/
  centers : Fin k → Fin p → ℝ
  /-- Shared standard deviation `σ > 0`. -/
  sigma : ℝ

/-- Feasibility of spherical GMM parameters `θ = (π, μ, σ)`: `σ > 0`, `π_a ≥ 0`, and `∑_a π_a = 1`
(`eq:gmm_model`, `main.tex:647–651`). -/
@[expose]
def IsFeasibleGMM {k p : ℕ} (θ : SphericalGMMParams k p) : Prop :=
  0 < θ.sigma ∧ (∀ a : Fin k, 0 ≤ θ.weights a) ∧ ∑ a : Fin k, θ.weights a = 1

/-- Density `𝒩(x; μ, σ² I_p) = (√(2πσ²))^{-p} exp(-‖x - μ‖₂² / (2σ²))` of an isotropic Gaussian in
`ℝ^p` (`main.tex:649`). -/
@[expose]
noncomputable def sphericalGaussianDensity {p : ℕ} (μ : Fin p → ℝ) (σ : ℝ) (x : Fin p → ℝ) : ℝ :=
  ((Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p)⁻¹ * Real.exp (- euclidSqDist x μ / (2 * σ ^ 2))

/-- Mixture density `p(x; θ) = ∑_{a=1}^k π_a 𝒩(x; μ_a, σ² I_p)` (`eq:gmm_model`, `main.tex:647`).
-/
@[expose]
noncomputable def gmmMixtureDensity {k p : ℕ} (θ : SphericalGMMParams k p) (x : Fin p → ℝ) : ℝ :=
  ∑ a : Fin k, θ.weights a * sphericalGaussianDensity (θ.centers a) θ.sigma x

/-- Spherical GMM log-likelihood `ℒ(θ) = ∑_{i=1}^n log(∑_{a=1}^k π_a 𝒩(x_i; μ_a, σ² I_p))`
(`eq:gmm_ll`, `main.tex:656`). -/
@[expose]
noncomputable def gmmLogLikelihood {n k p : ℕ} (pts : Fin n → Fin p → ℝ)
    (θ : SphericalGMMParams k p) : ℝ :=
  ∑ i : Fin n, Real.log (gmmMixtureDensity θ (pts i))

/-- Unnormalized Gaussian-kernel log-likelihood
`∑_{i=1}^n log(∑_{a=1}^k π_a exp(-‖x_i - μ_a‖₂² / (2 σ²)))`. -/
@[expose]
noncomputable def gmmKernelLogLikelihood {n k p : ℕ} (pts : Fin n → Fin p → ℝ) (sigmaSq : ℝ)
    (π : Fin k → ℝ) (μ : Fin k → Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (∑ a : Fin k, π a * Real.exp (- euclidSqDist (pts i) (μ a) / (2 * sigmaSq)))

/-- Exact decomposition separating the `(n, p, σ)` normalization constant from
`gmmKernelLogLikelihood` on every feasible spherical GMM (`IsFeasibleGMM θ`). -/
theorem gmmLogLikelihood_eq_const_add_kernelLogLikelihood {n k p : ℕ} (pts : Fin n → Fin p → ℝ)
    {θ : SphericalGMMParams k p} (hθ : IsFeasibleGMM θ) :
    gmmLogLikelihood pts θ =
      - (n : ℝ) * Real.log ((Real.sqrt (2 * Real.pi * θ.sigma ^ 2)) ^ p) +
        gmmKernelLogLikelihood pts (θ.sigma ^ 2) θ.weights θ.centers := by
  have h2pi_pos : 0 < 2 * Real.pi * θ.sigma ^ 2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos hθ.1)
  have hpow_pos : 0 < (Real.sqrt (2 * Real.pi * θ.sigma ^ 2)) ^ p :=
    pow_pos (Real.sqrt_pos.mpr h2pi_pos) p
  set Z := (Real.sqrt (2 * Real.pi * θ.sigma ^ 2)) ^ p
  have hex_pos : ∃ a₀ : Fin k, 0 < θ.weights a₀ := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ a : Fin k, θ.weights a ≤ 0 := sum_nonpos fun a _ ↦ hall a
    linarith [hθ.2.2]
  obtain ⟨a₀, ha₀_pos⟩ := hex_pos
  have hterm : ∀ i : Fin n,
      Real.log (gmmMixtureDensity θ (pts i)) =
        - Real.log Z +
          Real.log (∑ a : Fin k,
            θ.weights a * Real.exp (- euclidSqDist (pts i) (θ.centers a) / (2 * θ.sigma ^ 2))) := by
    intro i
    let g (a : Fin k) : ℝ :=
      θ.weights a * Real.exp (- euclidSqDist (pts i) (θ.centers a) / (2 * θ.sigma ^ 2))
    have hfac : gmmMixtureDensity θ (pts i) = Z⁻¹ * ∑ a : Fin k, g a := by
      unfold gmmMixtureDensity sphericalGaussianDensity
      rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by dsimp [g]; ring
    have hsum_pos : 0 < ∑ a : Fin k, g a := by
      have h0 : 0 < g a₀ := mul_pos ha₀_pos (Real.exp_pos _)
      exact lt_of_lt_of_le h0 (single_le_sum
        (f := g) (fun a _ ↦ mul_nonneg (hθ.2.1 a) (Real.exp_pos _).le) (mem_univ a₀))
    rw [hfac, Real.log_mul (inv_pos.mpr hpow_pos).ne' hsum_pos.ne', Real.log_inv]
  unfold gmmLogLikelihood gmmKernelLogLikelihood
  rw [sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Deterministic tie-breaking MAP component assignment `i ↦ min argmax_a π_a 𝒩(x_i; μ_a, σ² I_p)`
(`eq:gmm_partition_final`, `main.tex:668–673`). -/
noncomputable def gmmMAPComp {n k p : ℕ} (pts : Fin n → Fin p → ℝ) (hk : 1 ≤ k)
    (θ : SphericalGMMParams k p) (i : Fin n) : Fin k :=
  let post (b : Fin k) : ℝ :=
    θ.weights b * sphericalGaussianDensity (θ.centers b) θ.sigma (pts i)
  let hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  let m := univ.sup' hne post
  let argmaxSet : Finset (Fin k) := univ.filter fun b : Fin k ↦ post b = m
  have hmax_ne : argmaxSet.Nonempty := by
    obtain ⟨b₀, hb₀, heq⟩ := exists_mem_eq_sup' hne post
    exact ⟨b₀, mem_filter.mpr ⟨hb₀, heq.symm⟩⟩
  argmaxSet.min' hmax_ne

/-- MAP assignment cell `C_a(θ) = {i ∈ Fin n : gmmMAPComp i = a}` (`eq:gmm_partition_final`,
`main.tex:668`). -/
noncomputable def gmmMAPCell {n k p : ℕ} (pts : Fin n → Fin p → ℝ) (hk : 1 ≤ k)
    (θ : SphericalGMMParams k p) (a : Fin k) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ gmmMAPComp pts hk θ i = a

/-- Induced `Finpartition` of `Fin n` formed by the nonempty MAP cells `{C_a(θ) : C_a(θ) ≠ ∅}`. -/
noncomputable def gmmMAPFinpartition {n k p : ℕ} (pts : Fin n → Fin p → ℝ) (hk : 1 ≤ k)
    (θ : SphericalGMMParams k p) : Finpartition (univ : Finset (Fin n)) :=
  Finpartition.ofErase (univ.image (gmmMAPCell pts hk θ))
    (by
      apply Set.PairwiseDisjoint.supIndep
      intro A hA B hB hAB
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hA hB
      rcases hA with ⟨a₁, rfl⟩
      rcases hB with ⟨a₂, rfl⟩
      refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hAB ?_
      simp only [id_eq, gmmMAPCell, mem_filter, mem_univ, true_and] at hi1 hi2
      rw [← hi1, hi2])
    (by
      ext i
      simp only [sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion, mem_univ,
        true_and, gmmMAPCell, mem_filter, iff_true]
      exact ⟨gmmMAPComp pts hk θ i, rfl⟩)

theorem gmmMAPFinpartition_card_le {n k p : ℕ} (pts : Fin n → Fin p → ℝ) (hk : 1 ≤ k)
    (θ : SphericalGMMParams k p) :
    (gmmMAPFinpartition pts hk θ).parts.card ≤ k := by
  calc
    (gmmMAPFinpartition pts hk θ).parts.card ≤ (univ.image (gmmMAPCell pts hk θ)).card :=
      card_erase_le
    _ ≤ (univ : Finset (Fin k)).card := card_image_le
    _ = k := by simp

theorem gmmMAPFinpartition_mem_kPartitions_iff {n k p : ℕ} (pts : Fin n → Fin p → ℝ) (hk : 1 ≤ k)
    (θ : SphericalGMMParams k p) :
    gmmMAPFinpartition pts hk θ ∈ kPartitions (Fin n) k ↔
      ∀ a : Fin k, (gmmMAPCell pts hk θ a).Nonempty := by
  rw [mem_kPartitions_iff]
  constructor
  · intro hcard a
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hem_mem : (∅ : Finset (Fin n)) ∈ univ.image (gmmMAPCell pts hk θ) :=
      mem_image.mpr ⟨a, mem_univ a, hemp⟩
    have hlt : (gmmMAPFinpartition pts hk θ).parts.card <
        (univ.image (gmmMAPCell pts hk θ)).card := by
      rw [gmmMAPFinpartition, Finpartition.ofErase_parts]
      exact card_erase_lt_of_mem hem_mem
    have hle : (univ.image (gmmMAPCell pts hk θ)).card ≤ k :=
      card_image_le.trans_eq (by simp)
    omega
  · intro hall
    have hno_emp : (⊥ : Finset (Fin n)) ∉ univ.image (gmmMAPCell pts hk θ) := by
      rw [bot_eq_empty, mem_image]
      rintro ⟨a, _, hEq⟩
      exact (hall a).ne_empty hEq
    have hinj : Function.Injective (gmmMAPCell pts hk θ) := by
      intro a₁ a₂ hEq
      obtain ⟨i, hi1⟩ := hall a₁
      have hi2 : i ∈ gmmMAPCell pts hk θ a₂ := hEq ▸ hi1
      exact (mem_filter.mp hi1).2.symm.trans (mem_filter.mp hi2).2
    rw [gmmMAPFinpartition, Finpartition.ofErase_parts, erase_eq_of_notMem hno_emp,
      card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **Counterexample to Literal `k`-Partition Surjectivity in Proposition 4.3 (`prop:gmm_ucp_final`,
`main.tex:684`)**: on `n = 2` distinct points `x_0 = 0, x_1 = 1 ∈ ℝ^1` and `k = 2`, the strictly
interior spherical GMM `π = (1/2, 1/2)`, `μ_0 = 0, μ_1 = 4`, `σ = 1` satisfies `IsFeasibleGMM θ`,
has strictly greater posterior under component `0` than component `1` at every sample point, leaves
`C_1(θ) = ∅`, and therefore induces only `1 < 2` nonempty MAP block (`gmmMAPFinpartition ∉
kPartitions (Fin 2) 2`). -/
theorem gmm_mapPartition_emptyCell_counterexample :
    let pts : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 1
    let θ : SphericalGMMParams 2 1 :=
      { weights := fun _ ↦ 1 / 2
        centers := fun a _ ↦ if a = 0 then 0 else 4
        sigma := 1 }
    pts 0 ≠ pts 1 ∧
    IsFeasibleGMM θ ∧
    (∀ a : Fin 2, 0 < θ.weights a) ∧
    θ.centers 0 ≠ θ.centers 1 ∧
    gmmMAPCell pts (by decide) θ 1 = ∅ ∧
    gmmMAPFinpartition pts (by decide) θ ∉ kPartitions (Fin 2) 2 := by
  intro pts θ
  have hpts_ne : pts 0 ≠ pts 1 := fun h ↦ by
    have := congrFun h 0
    norm_num [pts] at this
  have hfeas : IsFeasibleGMM θ := by
    refine ⟨by norm_num [θ], fun _ ↦ by norm_num [θ], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [θ]
  have hw_pos : ∀ a : Fin 2, 0 < θ.weights a := fun _ ↦ by norm_num [θ]
  have hcent_ne : θ.centers 0 ≠ θ.centers 1 := fun h ↦ by
    have := congrFun h 0
    norm_num [θ] at this
  have hpost_gt : ∀ i : Fin 2,
      θ.weights 1 * sphericalGaussianDensity (θ.centers 1) θ.sigma (pts i) <
        θ.weights 0 * sphericalGaussianDensity (θ.centers 0) θ.sigma (pts i) := by
    intro i
    have hZ_pos : 0 < ((Real.sqrt (2 * Real.pi * θ.sigma ^ 2)) ^ 1)⁻¹ :=
      inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (by norm_num [θ]))) 1)
    unfold sphericalGaussianDensity
    have hexp_lt : Real.exp (- euclidSqDist (pts i) (θ.centers 1) / (2 * θ.sigma ^ 2)) <
        Real.exp (- euclidSqDist (pts i) (θ.centers 0) / (2 * θ.sigma ^ 2)) := by
      rw [Real.exp_lt_exp]
      fin_cases i <;> norm_num [pts, θ, euclidSqDist]
    dsimp only [θ] at hZ_pos hexp_lt ⊢
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hexp_lt hZ_pos) (by norm_num)
  have hcomp0 : ∀ i : Fin 2, gmmMAPComp pts (by decide) θ i = 0 := by
    intro i
    by_contra hne0
    have h1 : gmmMAPComp pts (by decide) θ i = 1 := by
      generalize hEq : gmmMAPComp pts (by decide) θ i = hc
      fin_cases hc
      · exact (hne0 hEq).elim
      · rfl
    let post (b : Fin 2) : ℝ :=
      θ.weights b * sphericalGaussianDensity (θ.centers b) θ.sigma (pts i)
    have hmin_mem : (1 : Fin 2) ∈ univ.filter (fun b : Fin 2 ↦
        post b = univ.sup' ⟨⟨0, by decide⟩, mem_univ _⟩ post) := by
      rw [← h1]
      exact min'_mem _ _
    have heq_sup : post 1 = univ.sup' ⟨⟨0, by decide⟩, mem_univ _⟩ post :=
      (mem_filter.mp hmin_mem).2
    have hle_sup : post 0 ≤ post 1 := by
      rw [heq_sup]
      exact le_sup' post (mem_univ 0)
    exact not_lt_of_ge hle_sup (hpost_gt i)
  have hcell1 : gmmMAPCell pts (by decide) θ 1 = ∅ := by
    ext i
    simp [gmmMAPCell, hcomp0 i]
  refine ⟨hpts_ne, hfeas, hw_pos, hcent_ne, hcell1, ?_⟩
  rw [gmmMAPFinpartition_mem_kPartitions_iff]
  intro hall
  exact (hall 1).ne_empty hcell1

/-- **Proposition 4.3 (`prop:gmm_ucp_final`, `main.tex:684` — Repaired UCP Equivalence for
Spherical GMMs)**:
1. Maximizing `gmmLogLikelihood` over all feasible spherical GMM parameters `θ` is equivalent to
   maximizing over partitions `P` of `Fin n` into `≤ k` nonempty blocks paired with parameters
   inducing `gmmMAPFinpartition pts hk θ = P`.
2. Maximizing `gmmLogLikelihood` over non-empty-cell feasible parameters (`∀ a, C_a(θ) ≠ ∅`) is
   equivalent to maximizing over `k`-partitions `P ∈ kPartitions (Fin n) k`. -/
theorem gmm_ucp_equivalence {n k p : ℕ} (pts : Fin n → Fin p → ℝ) (hk : 1 ≤ k) (T : ℝ) :
    ((∃ θ : SphericalGMMParams k p, IsFeasibleGMM θ ∧ T ≤ gmmLogLikelihood pts θ) ↔
      ∃ P : Finpartition (univ : Finset (Fin n)), P.parts.card ≤ k ∧
        ∃ θ : SphericalGMMParams k p,
          IsFeasibleGMM θ ∧ gmmMAPFinpartition pts hk θ = P ∧ T ≤ gmmLogLikelihood pts θ) ∧
    ((∃ θ : SphericalGMMParams k p,
        IsFeasibleGMM θ ∧ (∀ a : Fin k, (gmmMAPCell pts hk θ a).Nonempty) ∧
          T ≤ gmmLogLikelihood pts θ) ↔
      ∃ P ∈ kPartitions (Fin n) k,
        ∃ θ : SphericalGMMParams k p,
          IsFeasibleGMM θ ∧ gmmMAPFinpartition pts hk θ = P ∧ T ≤ gmmLogLikelihood pts θ) := by
  constructor
  · exact ⟨fun ⟨θ, hfeas, hT⟩ ↦
      ⟨gmmMAPFinpartition pts hk θ, gmmMAPFinpartition_card_le pts hk θ, θ, hfeas, rfl, hT⟩,
      fun ⟨_, _, θ, hfeas, _, hT⟩ ↦ ⟨θ, hfeas, hT⟩⟩
  · constructor
    · rintro ⟨θ, hfeas, hne, hT⟩
      exact ⟨gmmMAPFinpartition pts hk θ,
        (gmmMAPFinpartition_mem_kPartitions_iff pts hk θ).mpr hne, θ, hfeas, rfl, hT⟩
    · rintro ⟨P, hPk, θ, hfeas, rfl, hT⟩
      exact ⟨θ, hfeas, (gmmMAPFinpartition_mem_kPartitions_iff pts hk θ).mp hPk, hT⟩

/-- Encoded instance `(n, p, points, sigmaSq, threshold)` of `k = 2` **Spherical GMM Maximum
Likelihood Estimation** with shared variance `sigmaSq = σ² > 0`. -/
@[ext]
structure SphericalGMMMLEInstance where
  /-- Number of data points `n`, encoded in unary. -/
  n : ℕ
  /-- Ambient dimension `p`, encoded in unary. -/
  p : ℕ
  /-- Explicit `n × p` rational coordinate matrix. -/
  points : List (List ℚ)
  /-- Shared spherical variance `σ² ∈ ℚ`. -/
  sigmaSq : ℚ
  /-- Target kernel log-likelihood threshold `τ ∈ ℚ`. -/
  threshold : ℚ
  deriving DecidableEq, Repr

/-- Multi-tape Turing-machine encoding of `SphericalGMMMLEInstance`. -/
enc_structure encSphericalGMMMLE : SphericalGMMMLEInstance where
  n : encUnary,
  p : encUnary,
  points : (encList (encList encRat)),
  sigmaSq : encRat,
  threshold : encRat

attribute [local fun_prop] encSphericalGMMMLE_n_polyTime encSphericalGMMMLE_p_polyTime
  encSphericalGMMMLE_points_polyTime encSphericalGMMMLE_sigmaSq_polyTime
  encSphericalGMMMLE_threshold_polyTime encSphericalGMMMLE_mk_polyTime

/-- **2-Component Spherical GMM MLE Decision Problem (`SphericalTwoGMMMLE`)**: given rational data
points `x_1, ..., x_n ∈ ℚ^p`, shared variance `σ² > 0`, and threshold `τ`, decide whether there
exist mixing weights `π ∈ Δ^1` and centers `μ_1, μ_2 ∈ ℝ^p` attaining kernel log-likelihood at least
`τ` (equivalently full Gaussian mixture log-likelihood at least
`τ - n log((√(2π σ²))^p)` by `gmmLogLikelihood_eq_const_add_kernelLogLikelihood`). -/
@[expose]
def SphericalTwoGMMMLE : Set SphericalGMMMLEInstance :=
  {x | 0 < x.sigmaSq ∧
    ∃ (π : Fin 2 → ℝ) (μ : Fin 2 → Fin x.p → ℝ),
      (∀ a : Fin 2, 0 ≤ π a) ∧ ∑ a : Fin 2, π a = 1 ∧
      (x.threshold : ℝ) ≤
        gmmKernelLogLikelihood
          (fun (i : Fin x.n) (r : Fin x.p) ↦ (pointCoord x.points i.1 r.1 : ℝ))
          (x.sigmaSq : ℝ) π μ}

/-- **Full-Log-Likelihood 2-Component Spherical GMM MLE Decision Problem**:
given rational points `x_1, ..., x_n ∈ ℚ^p`, shared variance `σ² > 0`, and rational threshold `T`,
decide whether there exist `π ∈ Δ^1` and centers `μ_1, μ_2 ∈ ℝ^p` attaining full Gaussian mixture
log-likelihood `gmmLogLikelihood pts ⟨π, μ, √σ²⟩ ≥ T` (`eq:gmm_ll`, `main.tex:656, 695`). -/
@[expose]
def SphericalTwoGMMMLEFull : Set SphericalGMMMLEInstance :=
  {x | 0 < x.sigmaSq ∧
    ∃ (π : Fin 2 → ℝ) (μ : Fin 2 → Fin x.p → ℝ),
      (∀ a : Fin 2, 0 ≤ π a) ∧ ∑ a : Fin 2, π a = 1 ∧
      (x.threshold : ℝ) ≤
        gmmLogLikelihood
          (fun (i : Fin x.n) (r : Fin x.p) ↦ (pointCoord x.points i.1 r.1 : ℝ))
          ⟨π, μ, Real.sqrt (x.sigmaSq : ℝ)⟩}

private def rowDenomProd (row : List ℚ) : ℕ :=
  (row.map Rat.den).prod

private def pointsDenomProd (pts : List (List ℚ)) : ℕ :=
  (pts.map rowDenomProd).prod

@[local fun_prop]
private theorem computableInPolyTime_rowDenomProd :
    ComputableInPolyTime rowDenomProd (encList encRat) encNat := by
  unfold rowDenomProd
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_pointsDenomProd :
    ComputableInPolyTime pointsDenomProd (encList (encList encRat)) encNat := by
  unfold pointsDenomProd
  fun_prop

private lemma rowDenomProd_pos (row : List ℚ) : 0 < rowDenomProd row :=
  List.prod_pos fun _ hd ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd
    exact q.pos

private lemma pointsDenomProd_pos (pts : List (List ℚ)) : 0 < pointsDenomProd pts :=
  List.prod_pos fun _ hd ↦ by
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hd
    exact rowDenomProd_pos row

private lemma pointCoord_den_dvd_pointsDenomProd (pts : List (List ℚ)) (i r : ℕ) :
    (pointCoord pts i r).den ∣ pointsDenomProd pts := by
  rw [pointCoord_eq_getD]
  by_cases hi : i < pts.length
  · rw [List.getD_eq_getElem pts [] hi]
    have hrow_mem : pts[i] ∈ pts := List.getElem_mem hi
    have hrow_dvd : rowDenomProd pts[i] ∣ pointsDenomProd pts :=
      List.dvd_prod (List.mem_map.mpr ⟨pts[i], hrow_mem, rfl⟩)
    by_cases hr : r < pts[i].length
    · rw [List.getD_eq_getElem pts[i] 0 hr]
      have hq_dvd : pts[i][r].den ∣ rowDenomProd pts[i] :=
        List.dvd_prod (List.mem_map.mpr ⟨pts[i][r], List.getElem_mem hr, rfl⟩)
      exact dvd_trans hq_dvd hrow_dvd
    · rw [List.getD_eq_default pts[i] 0 (Nat.le_of_not_lt hr)]
      exact one_dvd _
  · rw [List.getD_eq_default pts [] (Nat.le_of_not_lt hi)]
    exact one_dvd _

private lemma exists_int_mul_kmeansClusterCost (n d : ℕ) (pts : List (List ℚ))
    {C : Finset (Fin n)} (hC : C.Nonempty) :
    ∃ z : ℤ, (z : ℚ) =
      (C.card : ℚ) * (pointsDenomProd pts : ℚ) ^ 2 * kmeansClusterCost d pts C := by
  set D := pointsDenomProd pts
  have hm : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hint_coord : ∀ (i : Fin n) (r : ℕ), ∃ w : ℤ, (w : ℚ) = (D : ℚ) * pointCoord pts i.1 r := by
    intro i r
    have hdvd := pointCoord_den_dvd_pointsDenomProd pts i.1 r
    exact ⟨(pointCoord pts i.1 r).num * ((D / (pointCoord pts i.1 r).den : ℕ) : ℤ),
      (Rat.clearDenom_entry hdvd).symm⟩
  choose w hw using hint_coord
  refine ⟨(C.card : ℤ) * (∑ i ∈ C, ∑ r ∈ Finset.range d, (w i r) ^ 2) -
    ∑ r ∈ Finset.range d, (∑ i ∈ C, w i r) ^ 2, ?_⟩
  rw [kmeansClusterCost_eq_sum_sq_sub d pts hC]
  push_cast
  have h1 : ∑ x ∈ C, ∑ x_1 ∈ Finset.range d, ((w x x_1 : ℚ)) ^ 2 =
      (D : ℚ) ^ 2 * ∑ i ∈ C, ∑ r ∈ Finset.range d, (pointCoord pts i.1 r) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [hw i r]
    ring
  have h2 : ∑ x ∈ Finset.range d, (∑ x_1 ∈ C, (w x_1 x : ℚ)) ^ 2 =
      (D : ℚ) ^ 2 * ∑ r ∈ Finset.range d, (∑ i ∈ C, pointCoord pts i.1 r) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    have hs : ∑ i ∈ C, (w i r : ℚ) = (D : ℚ) * ∑ i ∈ C, pointCoord pts i.1 r := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ hw i r
    rw [hs]
    ring
  rw [h1, h2]
  field_simp [hm]

private lemma one_div_le_kmeansCost_sub_bound (x : EuclideanKMeansInstance)
    {P : Finpartition (univ : Finset (Fin x.n))} (hPcard : P.parts.card = 2)
    (hlt : x.bound < kmeansCost x.n x.d x.points P) :
    let D := pointsDenomProd x.points
    let M := x.bound.den * x.n * x.n * (D * D)
    (1 : ℚ) / (M : ℚ) ≤ kmeansCost x.n x.d x.points P - x.bound := by
  intro D M
  obtain ⟨C₁, C₂, hCne, hPparts⟩ := card_eq_two.mp hPcard
  have hC1_mem : C₁ ∈ P.parts := by rw [hPparts]; exact mem_insert_self C₁ {C₂}
  have hC2_mem : C₂ ∈ P.parts := by rw [hPparts]; exact mem_insert_of_mem (mem_singleton_self C₂)
  have h1_ne : C₁.Nonempty := P.nonempty_of_mem_parts hC1_mem
  have h2_ne : C₂.Nonempty := P.nonempty_of_mem_parts hC2_mem
  obtain ⟨z₁, hz₁⟩ := exists_int_mul_kmeansClusterCost x.n x.d x.points h1_ne
  obtain ⟨z₂, hz₂⟩ := exists_int_mul_kmeansClusterCost x.n x.d x.points h2_ne
  let K : ℕ := x.bound.den * C₁.card * C₂.card * (D * D)
  have hK_pos : 0 < K :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos x.bound.pos h1_ne.card_pos) h2_ne.card_pos)
      (Nat.mul_pos (pointsDenomProd_pos x.points) (pointsDenomProd_pos x.points))
  have hC1_le : C₁.card ≤ x.n := (card_le_univ C₁).trans_eq (Fintype.card_fin x.n)
  have hC2_le : C₂.card ≤ x.n := (card_le_univ C₂).trans_eq (Fintype.card_fin x.n)
  have hK_le_M : K ≤ M :=
    Nat.mul_le_mul_right (D * D)
      (Nat.mul_le_mul (Nat.mul_le_mul_left x.bound.den hC1_le) hC2_le)
  have hM_pos : 0 < M := lt_of_lt_of_le hK_pos hK_le_M
  have hb_eq : (x.bound.den : ℚ) * x.bound = (x.bound.num : ℚ) := by simp
  let Z : ℤ :=
    (x.bound.den : ℤ) * (C₂.card : ℤ) * z₁ +
      (x.bound.den : ℤ) * (C₁.card : ℤ) * z₂ -
      x.bound.num * (C₁.card : ℤ) * (C₂.card : ℤ) * ((D * D : ℕ) : ℤ)
  have hZ_eq : (Z : ℚ) = (K : ℚ) * (kmeansCost x.n x.d x.points P - x.bound) := by
    have hcost : kmeansCost x.n x.d x.points P =
        kmeansClusterCost x.d x.points C₁ + kmeansClusterCost x.d x.points C₂ := by
      rw [kmeansCost_eq_sum_parts, hPparts, sum_pair hCne]
    dsimp [Z, K]
    push_cast
    rw [hz₁, hz₂, hcost]
    calc
      (x.bound.den : ℚ) * (C₂.card : ℚ) *
          ((C₁.card : ℚ) * (D : ℚ) ^ 2 * kmeansClusterCost x.d x.points C₁) +
        (x.bound.den : ℚ) * (C₁.card : ℚ) *
          ((C₂.card : ℚ) * (D : ℚ) ^ 2 * kmeansClusterCost x.d x.points C₂) -
        (x.bound.num : ℚ) * (C₁.card : ℚ) * (C₂.card : ℚ) * ((D : ℚ) * (D : ℚ))
        = (x.bound.den : ℚ) * (C₁.card : ℚ) * (C₂.card : ℚ) * ((D : ℚ) * (D : ℚ)) *
            (kmeansClusterCost x.d x.points C₁ + kmeansClusterCost x.d x.points C₂) -
          ((x.bound.den : ℚ) * x.bound) * (C₁.card : ℚ) * (C₂.card : ℚ) *
            ((D : ℚ) * (D : ℚ)) := by
          rw [hb_eq]
          ring
      _ = (x.bound.den : ℚ) * (C₁.card : ℚ) * (C₂.card : ℚ) * ((D : ℚ) * (D : ℚ)) *
            (kmeansClusterCost x.d x.points C₁ + kmeansClusterCost x.d x.points C₂ - x.bound) := by
          ring
  have hZ_pos_q : (0 : ℚ) < (Z : ℚ) := by
    rw [hZ_eq]
    exact mul_pos (Nat.cast_pos.mpr hK_pos) (sub_pos.mpr hlt)
  have hZ_ge1 : (1 : ℚ) ≤ (Z : ℚ) := by
    have hz0 : (0 : ℤ) < Z := by exact_mod_cast hZ_pos_q
    have hz1 : (1 : ℤ) ≤ Z := hz0
    exact_mod_cast hz1
  have hle_M : (1 : ℚ) ≤ (M : ℚ) * (kmeansCost x.n x.d x.points P - x.bound) := by
    calc
      (1 : ℚ) ≤ (Z : ℚ) := hZ_ge1
      _ = (K : ℚ) * (kmeansCost x.n x.d x.points P - x.bound) := hZ_eq
      _ ≤ (M : ℚ) * (kmeansCost x.n x.d x.points P - x.bound) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le_M) (sub_pos.mpr hlt).le
  rwa [div_le_iff₀ (Nat.cast_pos.mpr hM_pos), mul_comm]

private lemma realKMeansClusterCost_le_sum_sq_sub_center {n : ℕ} (d : ℕ) (points : List (List ℚ))
    {C : Finset (Fin n)} (hC : C.Nonempty) (μ : Fin d → ℝ) :
    (kmeansClusterCost d points C : ℝ) ≤
      ∑ i ∈ C, euclidSqDist (fun r : Fin d ↦ (pointCoord points i.1 r.1 : ℝ)) μ := by
  have hm : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hcast : (kmeansClusterCost d points C : ℝ) =
      ∑ i ∈ C, ∑ r : Fin d,
        ((pointCoord points i.1 r.1 : ℝ) - (centroidCoord points C r.1 : ℝ)) ^ 2 := by
    rw [kmeansClusterCost_eq_sum_sq_centroid]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hcast]
  unfold euclidSqDist
  rw [sum_comm (s := C), sum_comm (s := C)]
  refine sum_le_sum fun r _ ↦ ?_
  set c : ℝ := (centroidCoord points C r.1 : ℝ)
  have hsum_sub : ∑ i ∈ C, ((pointCoord points i.1 r.1 : ℝ) - c) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    dsimp [c]
    rw [centroidCoord_eq_sum_div]
    push_cast
    rw [mul_div_cancel₀ _ hm, sub_self]
  have hdecomp : ∀ i ∈ C, ((pointCoord points i.1 r.1 : ℝ) - μ r) ^ 2 =
      ((pointCoord points i.1 r.1 : ℝ) - c) ^ 2 +
        2 * (c - μ r) * ((pointCoord points i.1 r.1 : ℝ) - c) + (c - μ r) ^ 2 :=
    fun _ _ ↦ by ring
  rw [sum_congr rfl hdecomp, sum_add_distrib, sum_add_distrib, ← mul_sum, hsum_sub, mul_zero,
    add_zero, sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (C.card : ℝ) * (c - μ r) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

private lemma exists_twoPartition_realKMeansCost_le_centers {n d : ℕ} (points : List (List ℚ))
    (hn2 : 2 ≤ n) (μ : Fin 2 → Fin d → ℝ) :
    ∃ P : Finpartition (univ : Finset (Fin n)), P.parts.card = 2 ∧
      (kmeansCost n d points P : ℝ) ≤
        ∑ i : Fin n, min
          (euclidSqDist (fun r : Fin d ↦ (pointCoord points i.1 r.1 : ℝ)) (μ 0))
          (euclidSqDist (fun r : Fin d ↦ (pointCoord points i.1 r.1 : ℝ)) (μ 1)) := by
  let pts (i : Fin n) (r : Fin d) : ℝ := (pointCoord points i.1 r.1 : ℝ)
  let best (i : Fin n) : Fin 2 :=
    if euclidSqDist (pts i) (μ 0) ≤ euclidSqDist (pts i) (μ 1) then 0 else 1
  have hbest_eq : ∀ i : Fin n,
      euclidSqDist (pts i) (μ (best i)) =
        min (euclidSqDist (pts i) (μ 0)) (euclidSqDist (pts i) (μ 1)) := by
    intro i
    dsimp [best]
    by_cases hle : euclidSqDist (pts i) (μ 0) ≤ euclidSqDist (pts i) (μ 1)
    · simp [hle]
    · simp [hle, le_of_not_ge hle]
  let Q := bestFinpartition best
  have hQcard : Q.parts.card ≤ 2 :=
    card_erase_le.trans (card_image_le.trans_eq (by simp))
  have hQprop : ∀ D ∈ Q.parts, ∃ a : Fin 2, ∀ i ∈ D, best i = a := by
    intro D hD
    simp only [Q, bestFinpartition, Finpartition.ofErase_parts, mem_erase, mem_image, mem_univ,
      true_and] at hD
    rcases hD with ⟨_, a, rfl⟩
    exact ⟨a, fun i hi ↦ (mem_filter.mp hi).2⟩
  obtain ⟨P, hPk, hPprop⟩ :=
    exists_kPartition_of_le_of_hereditary (Q := Q)
      (PropPart := fun D ↦ ∃ a : Fin 2, ∀ i ∈ D, best i = a)
      (fun hCD _ ⟨a, ha⟩ ↦ ⟨a, fun i hi ↦ ha i (hCD hi)⟩)
      hQprop hQcard (by simpa [Fintype.card_fin] using hn2)
  refine ⟨P, mem_kPartitions_iff.mp hPk, ?_⟩
  rw [kmeansCost_eq_sum_parts, Rat.cast_sum, sum_parts P]
  refine sum_le_sum fun C hC ↦ ?_
  obtain ⟨a, ha⟩ := hPprop C hC
  calc
    (kmeansClusterCost d points C : ℝ) ≤ ∑ i ∈ C, euclidSqDist (pts i) (μ a) :=
      realKMeansClusterCost_le_sum_sq_sub_center d points (P.nonempty_of_mem_parts hC) (μ a)
    _ = ∑ i ∈ C, min (euclidSqDist (pts i) (μ 0)) (euclidSqDist (pts i) (μ 1)) :=
      sum_congr rfl fun i hi ↦ by rw [← hbest_eq i, ha i hi]

private def noSphericalGMM : SphericalGMMMLEInstance :=
  ⟨2, 1, [[0], [0]], 1, 1⟩

private lemma noSphericalGMM_notMem : noSphericalGMM ∉ SphericalTwoGMMMLE := by
  unfold SphericalTwoGMMMLE noSphericalGMM
  dsimp only [Set.mem_ofPred_eq]
  rintro ⟨_, π, μ, hπ_nn, hπ_sum, hge⟩
  have hle0 : gmmKernelLogLikelihood
      (fun (i : Fin 2) (r : Fin 1) ↦ (pointCoord [[0], [0]] i.1 r.1 : ℝ)) 1 π μ ≤ 0 := by
    unfold gmmKernelLogLikelihood
    refine sum_nonpos fun i _ ↦ ?_
    have hex_pos : ∃ a₀ : Fin 2, 0 < π a₀ := by
      by_contra hall
      push Not at hall
      have := sum_nonpos fun a (_ : a ∈ (univ : Finset (Fin 2))) ↦ hall a
      linarith
    obtain ⟨a₀, ha₀⟩ := hex_pos
    let g (a : Fin 2) : ℝ :=
      π a * Real.exp (- euclidSqDist (fun r : Fin 1 ↦ (pointCoord [[0], [0]] i.1 r.1 : ℝ))
        (μ a) / (2 * 1))
    have hpos : 0 < ∑ a : Fin 2, g a :=
      lt_of_lt_of_le (mul_pos ha₀ (Real.exp_pos _))
        (single_le_sum (f := g) (fun a _ ↦ mul_nonneg (hπ_nn a) (Real.exp_pos _).le)
          (mem_univ a₀))
    have hle1 : ∑ a : Fin 2, g a ≤ 1 := by
      calc
        ∑ a : Fin 2, g a ≤ ∑ a : Fin 2, π a * 1 := by
          refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ_nn a)
          rw [Real.exp_le_one_iff]
          have hnn := euclidSqDist_nonneg
            (fun r : Fin 1 ↦ (pointCoord [[0], [0]] i.1 r.1 : ℝ)) (μ a)
          linarith
        _ = 1 := by simp [hπ_sum]
    simpa [g] using Real.log_le_log hpos hle1
  have hge' : (1 : ℝ) ≤ gmmKernelLogLikelihood
      (fun (i : Fin 2) (r : Fin 1) ↦ (pointCoord [[0], [0]] i.1 r.1 : ℝ)) 1 π μ := by
    simpa only [Rat.cast_one] using hge
  linarith

/-- Polynomial-time Tosh–Dasgupta small-variance reduction from `TwoMeans` to
`SphericalTwoGMMMLE` (`main.tex:695`). -/
def fromTwoMeansToGMM (x : EuclideanKMeansInstance) : SphericalGMMMLEInstance :=
  if decide (x.k = 2) && decide (2 ≤ x.n) then
    let D := pointsDenomProd x.points
    let M := x.bound.den * x.n * x.n * (D * D)
    let sigmaSq : ℚ := (1 : ℚ) / (4 * (x.n : ℚ) * (M : ℚ))
    ⟨x.n, x.d, x.points, sigmaSq, - x.bound / (2 * sigmaSq) - (x.n : ℚ)⟩
  else noSphericalGMM

theorem computableInPolyTime_fromTwoMeansToGMM :
    ComputableInPolyTime fromTwoMeansToGMM encEuclideanKMeans encSphericalGMMMLE := by
  have hn := encEuclideanKMeans_n_polyTime id'
  have hn_bin := unary_to_binary.comp hn
  have hd := encEuclideanKMeans_d_polyTime id'
  have hpts := encEuclideanKMeans_points_polyTime id'
  have hk := encEuclideanKMeans_k_polyTime id'
  have hB := encEuclideanKMeans_bound_polyTime id'
  have hbden : ComputableInPolyTime (fun x : EuclideanKMeansInstance ↦ x.bound.den)
      encEuclideanKMeans encNat := by fun_prop
  have hD : ComputableInPolyTime (fun x : EuclideanKMeansInstance ↦ pointsDenomProd x.points)
      encEuclideanKMeans encNat := computableInPolyTime_pointsDenomProd.comp hpts
  have hM : ComputableInPolyTime
      (fun x : EuclideanKMeansInstance ↦
        x.bound.den * x.n * x.n * (pointsDenomProd x.points * pointsDenomProd x.points))
      encEuclideanKMeans encNat :=
    binary_mul' (binary_mul' (binary_mul' hbden hn_bin) hn_bin) (binary_mul' hD hD)
  have hsig : ComputableInPolyTime
      (fun x : EuclideanKMeansInstance ↦
        (1 : ℚ) / (4 * (x.n : ℚ) *
          ((x.bound.den * x.n * x.n *
            (pointsDenomProd x.points * pointsDenomProd x.points) : ℕ) : ℚ)))
      encEuclideanKMeans encRat :=
    rat_div' (const 1)
      (rat_mul' (rat_mul' (const 4) (rat_natCast.comp hn_bin)) (rat_natCast.comp hM))
  have hthr := rat_sub'
    (rat_div' (rat_neg' hB) (rat_mul' (const 2) hsig))
    (rat_natCast.comp hn_bin)
  unfold fromTwoMeansToGMM
  dsimp only
  exact ite' (bool_and' (decide_eq' hk (const 2)) (binary_le' (const 2) hn_bin))
    (encSphericalGMMMLE_mk_polyTime hn hd hpts hsig hthr)
    (const noSphericalGMM)

private lemma twoMeans_yes_kernel_bound (x : EuclideanKMeansInstance) (hcond : x.k = 2 ∧ 2 ≤ x.n)
    (hx : x ∈ TwoMeans) :
    let D := pointsDenomProd x.points
    let M := x.bound.den * x.n * x.n * (D * D)
    let sigmaSq : ℚ := (1 : ℚ) / (4 * (x.n : ℚ) * (M : ℚ))
    let pts : Fin x.n → Fin x.d → ℝ := fun i r ↦ (pointCoord x.points i.1 r.1 : ℝ)
    ∃ (π : Fin 2 → ℝ) (μ : Fin 2 → Fin x.d → ℝ),
      (∀ a : Fin 2, 0 ≤ π a) ∧ ∑ a : Fin 2, π a = 1 ∧
      - (x.n : ℝ) * Real.log 2 - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) ≤
        gmmKernelLogLikelihood pts (sigmaSq : ℝ) π μ := by
  intro D M sigmaSq pts
  have hM_pos : 0 < M :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos x.bound.pos (by omega)) (by omega))
      (Nat.mul_pos (pointsDenomProd_pos x.points) (pointsDenomProd_pos x.points))
  have hsig_pos_r : (0 : ℝ) < (sigmaSq : ℝ) := by
    have hn_pos : (0 : ℚ) < x.n := Nat.cast_pos.mpr (by omega)
    have hM_pos_q : (0 : ℚ) < M := Nat.cast_pos.mpr hM_pos
    exact_mod_cast (by dsimp [sigmaSq]; positivity : 0 < sigmaSq)
  rcases hx with ⟨_, P, hPcard, hcost⟩
  rw [hcond.1] at hPcard
  let e : P.parts ≃ Fin 2 := P.parts.equivFin.trans (finCongr hPcard)
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ : Fin 2 → Fin x.d → ℝ := fun a r ↦ (centroidCoord x.points (e.symm a).1 r.1 : ℝ)
  refine ⟨π, μ, fun _ ↦ by norm_num [π], by rw [Fin.sum_univ_two]; norm_num [π], ?_⟩
  unfold gmmKernelLogLikelihood
  rw [sum_parts P]
  have hblock : ∀ C (hC : C ∈ P.parts),
      ∑ i ∈ C, (- Real.log 2 - euclidSqDist (pts i) (μ (e ⟨C, hC⟩)) / (2 * (sigmaSq : ℝ))) ≤
        ∑ i ∈ C, Real.log (∑ a : Fin 2,
          π a * Real.exp (- euclidSqDist (pts i) (μ a) / (2 * (sigmaSq : ℝ)))) := by
    intro C hC
    refine sum_le_sum fun i _ ↦ ?_
    set a₀ := e ⟨C, hC⟩
    let g (a : Fin 2) : ℝ :=
      π a * Real.exp (- euclidSqDist (pts i) (μ a) / (2 * (sigmaSq : ℝ)))
    have hterm_pos : 0 < g a₀ := mul_pos (by norm_num [π]) (Real.exp_pos _)
    have hle_sum : g a₀ ≤ ∑ a : Fin 2, g a :=
      single_le_sum (f := g) (fun a _ ↦ mul_nonneg (by norm_num [π]) (Real.exp_pos _).le)
        (mem_univ a₀)
    have hlog := Real.log_le_log hterm_pos hle_sum
    have hlog_eq : Real.log (g a₀) =
        - Real.log 2 - euclidSqDist (pts i) (μ a₀) / (2 * (sigmaSq : ℝ)) := by
      dsimp [g, π]
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      ring
    linarith
  have hsum_low :
      ∑ C ∈ P.parts.attach,
        ∑ i ∈ C.1, (- Real.log 2 - euclidSqDist (pts i) (μ (e C)) / (2 * (sigmaSq : ℝ))) ≤
      ∑ C ∈ P.parts,
        ∑ i ∈ C, Real.log (∑ a : Fin 2,
          π a * Real.exp (- euclidSqDist (pts i) (μ a) / (2 * (sigmaSq : ℝ)))) := by
    rw [← sum_attach P.parts]
    exact sum_le_sum fun C _ ↦ hblock C.1 C.2
  have hlhs_eq :
      ∑ C ∈ P.parts.attach,
        ∑ i ∈ C.1, (- Real.log 2 - euclidSqDist (pts i) (μ (e C)) / (2 * (sigmaSq : ℝ))) =
      - (x.n : ℝ) * Real.log 2 - (kmeansCost x.n x.d x.points P : ℝ) / (2 * (sigmaSq : ℝ)) := by
    have hC_eq : ∀ C : P.parts,
        ∑ i ∈ C.1, euclidSqDist (pts i) (μ (e C)) =
          (kmeansClusterCost x.d x.points C.1 : ℝ) := by
      intro C
      have hsymm : (e.symm (e C)).1 = C.1 := by simp
      rw [kmeansClusterCost_eq_sum_sq_centroid]
      unfold euclidSqDist
      push_cast
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun r _ ↦ by dsimp [pts, μ]; rw [hsymm]
    have h1 : ∀ C : P.parts,
        ∑ i ∈ C.1, (- Real.log 2 - euclidSqDist (pts i) (μ (e C)) / (2 * (sigmaSq : ℝ))) =
          - (C.1.card : ℝ) * Real.log 2 -
            (kmeansClusterCost x.d x.points C.1 : ℝ) / (2 * (sigmaSq : ℝ)) := by
      intro C
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, hC_eq C]
      ring
    rw [sum_congr rfl fun C _ ↦ h1 C, sum_sub_distrib, ← sum_div]
    have hcard_sum : ∑ x_1 ∈ P.parts.attach, (- (x_1.1.card : ℝ) * Real.log 2) =
        - (x.n : ℝ) * Real.log 2 := by
      simp_rw [neg_mul, sum_neg_distrib, ← sum_mul]
      rw [sum_attach P.parts (fun C : Finset (Fin x.n) ↦ (C.card : ℝ)), ← Nat.cast_sum,
        sum_card_parts P, Fintype.card_fin]
    have hkm_sum : ∑ x_1 ∈ P.parts.attach, (kmeansClusterCost x.d x.points x_1.1 : ℝ) =
        (kmeansCost x.n x.d x.points P : ℝ) := by
      rw [sum_attach P.parts (fun C : Finset (Fin x.n) ↦
        (kmeansClusterCost x.d x.points C : ℝ)), kmeansCost_eq_sum_parts]
      push_cast
      rfl
    rw [hcard_sum, hkm_sum]
  have hcost_r : (kmeansCost x.n x.d x.points P : ℝ) ≤ (x.bound : ℝ) := by exact_mod_cast hcost
  have hdiv_le :
      (kmeansCost x.n x.d x.points P : ℝ) / (2 * (sigmaSq : ℝ)) ≤
        (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) :=
    div_le_div_of_nonneg_right hcost_r (by linarith)
  linarith

private lemma twoMeans_no_kernel_bound (x : EuclideanKMeansInstance) (hcond : x.k = 2 ∧ 2 ≤ x.n)
    (hnot : x ∉ TwoMeans) {π : Fin 2 → ℝ} {μ : Fin 2 → Fin x.d → ℝ}
    (hπ_nn : ∀ a : Fin 2, 0 ≤ π a) (hπ_sum : ∑ a : Fin 2, π a = 1) :
    let D := pointsDenomProd x.points
    let M := x.bound.den * x.n * x.n * (D * D)
    let sigmaSq : ℚ := (1 : ℚ) / (4 * (x.n : ℚ) * (M : ℚ))
    let pts : Fin x.n → Fin x.d → ℝ := fun i r ↦ (pointCoord x.points i.1 r.1 : ℝ)
    gmmKernelLogLikelihood pts (sigmaSq : ℝ) π μ ≤
      - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) - 2 * (x.n : ℝ) := by
  intro D M sigmaSq pts
  have hM_pos : 0 < M :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos x.bound.pos (by omega)) (by omega))
      (Nat.mul_pos (pointsDenomProd_pos x.points) (pointsDenomProd_pos x.points))
  have hsig_pos_r : (0 : ℝ) < (sigmaSq : ℝ) := by
    have hn_pos : (0 : ℚ) < x.n := Nat.cast_pos.mpr (by omega)
    have hM_pos_q : (0 : ℚ) < M := Nat.cast_pos.mpr hM_pos
    exact_mod_cast (by dsimp [sigmaSq]; positivity : 0 < sigmaSq)
  obtain ⟨P, hPcard, hP_le_min⟩ :=
    exists_twoPartition_realKMeansCost_le_centers x.points hcond.2 μ
  have hgt_bound : x.bound < kmeansCost x.n x.d x.points P := by
    by_contra hle
    push Not at hle
    exact hnot ⟨hcond.1, P, hcond.1.symm ▸ hPcard, hle⟩
  have hgap := one_div_le_kmeansCost_sub_bound x hPcard hgt_bound
  have hgap_r : (x.bound : ℝ) + (1 : ℝ) / (M : ℝ) ≤ (kmeansCost x.n x.d x.points P : ℝ) := by
    have hq : x.bound + (1 : ℚ) / (M : ℚ) ≤ kmeansCost x.n x.d x.points P := by linarith
    have hq_r : ((x.bound + (1 : ℚ) / (M : ℚ) : ℚ) : ℝ) ≤ (kmeansCost x.n x.d x.points P : ℝ) :=
      Rat.cast_le.mpr hq
    push_cast at hq_r
    exact hq_r
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 2, 0 < π a₀ := by
    by_contra hall
    push Not at hall
    have := sum_nonpos fun a (_ : a ∈ (univ : Finset (Fin 2))) ↦ hall a
    linarith
  have hupper_each : ∀ i : Fin x.n,
      Real.log (∑ a : Fin 2,
        π a * Real.exp (- euclidSqDist (pts i) (μ a) / (2 * (sigmaSq : ℝ)))) ≤
      - min (euclidSqDist (pts i) (μ 0)) (euclidSqDist (pts i) (μ 1)) / (2 * (sigmaSq : ℝ)) := by
    intro i
    set m_i := min (euclidSqDist (pts i) (μ 0)) (euclidSqDist (pts i) (μ 1))
    let g (a : Fin 2) : ℝ := π a * Real.exp (- euclidSqDist (pts i) (μ a) / (2 * (sigmaSq : ℝ)))
    have hpos : 0 < ∑ a : Fin 2, g a :=
      lt_of_lt_of_le (mul_pos ha₀ (Real.exp_pos _))
        (single_le_sum (f := g) (fun a _ ↦ mul_nonneg (hπ_nn a) (Real.exp_pos _).le) (mem_univ a₀))
    have hle_exp : ∑ a : Fin 2, g a ≤ Real.exp (- m_i / (2 * (sigmaSq : ℝ))) := by
      calc
        ∑ a : Fin 2, g a ≤ ∑ a : Fin 2, π a * Real.exp (- m_i / (2 * (sigmaSq : ℝ))) := by
          refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ_nn a)
          rw [Real.exp_le_exp]
          have hm_le : m_i ≤ euclidSqDist (pts i) (μ a) := by
            fin_cases a
            · exact min_le_left _ _
            · exact min_le_right _ _
          exact div_le_div_of_nonneg_right (neg_le_neg hm_le) (by linarith)
        _ = Real.exp (- m_i / (2 * (sigmaSq : ℝ))) := by rw [← sum_mul, hπ_sum, one_mul]
    simpa [g, Real.log_exp] using Real.log_le_log hpos hle_exp
  have hupper_sum :
      gmmKernelLogLikelihood pts (sigmaSq : ℝ) π μ ≤
        - (kmeansCost x.n x.d x.points P : ℝ) / (2 * (sigmaSq : ℝ)) := by
    calc
      gmmKernelLogLikelihood pts (sigmaSq : ℝ) π μ ≤
          ∑ i : Fin x.n,
            (- min (euclidSqDist (pts i) (μ 0)) (euclidSqDist (pts i) (μ 1)) /
              (2 * (sigmaSq : ℝ))) :=
        sum_le_sum fun i _ ↦ hupper_each i
      _ = - (∑ i : Fin x.n, min (euclidSqDist (pts i) (μ 0)) (euclidSqDist (pts i) (μ 1))) /
          (2 * (sigmaSq : ℝ)) := by rw [← sum_div, sum_neg_distrib, neg_div]
      _ ≤ - (kmeansCost x.n x.d x.points P : ℝ) / (2 * (sigmaSq : ℝ)) :=
        div_le_div_of_nonneg_right (neg_le_neg hP_le_min) (by linarith)
  have hgap_term : (1 / (M : ℝ)) / (2 * (sigmaSq : ℝ)) = 2 * (x.n : ℝ) := by
    have hsig_r : (sigmaSq : ℝ) = 1 / (4 * (x.n : ℝ) * (M : ℝ)) := by
      dsimp [sigmaSq]; push_cast; rfl
    have hn_ne : (x.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    rw [hsig_r]
    field_simp [hn_ne, hM_ne]
    ring
  have hstrict :
      - (kmeansCost x.n x.d x.points P : ℝ) / (2 * (sigmaSq : ℝ)) ≤
        - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) - 2 * (x.n : ℝ) := by
    have h1 : - (kmeansCost x.n x.d x.points P : ℝ) / (2 * (sigmaSq : ℝ)) ≤
        - ((x.bound : ℝ) + 1 / (M : ℝ)) / (2 * (sigmaSq : ℝ)) :=
      div_le_div_of_nonneg_right (neg_le_neg hgap_r) (by linarith)
    have h2 : - ((x.bound : ℝ) + 1 / (M : ℝ)) / (2 * (sigmaSq : ℝ)) =
        - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) - (1 / (M : ℝ)) / (2 * (sigmaSq : ℝ)) := by ring
    linarith
  linarith

private lemma twoMeans_notMem_of_not_cond {x : EuclideanKMeansInstance}
    (hcond : ¬(x.k = 2 ∧ 2 ≤ x.n)) : x ∉ TwoMeans := by
  rintro ⟨hk2, P, hPcard, _⟩
  rw [hk2] at hPcard
  have hle := le_card_of_mem_kPartitions (mem_kPartitions_iff.mpr hPcard)
  rw [Fintype.card_fin] at hle
  exact hcond ⟨hk2, hle⟩

/-- `TwoMeans` reduces in polynomial time to `SphericalTwoGMMMLE`. -/
theorem polyTimeReducible_TwoMeans_SphericalTwoGMMMLE :
    PolyTimeReducible encEuclideanKMeans encSphericalGMMMLE TwoMeans SphericalTwoGMMMLE := by
  refine ⟨fromTwoMeansToGMM, computableInPolyTime_fromTwoMeansToGMM, fun x ↦ ?_⟩
  unfold fromTwoMeansToGMM
  by_cases hcond : x.k = 2 ∧ 2 ≤ x.n
  · simp only [decide_eq_true hcond.1, decide_eq_true hcond.2, Bool.and_self, ↓reduceIte]
    set D := pointsDenomProd x.points
    set M := x.bound.den * x.n * x.n * (D * D)
    set sigmaSq : ℚ := (1 : ℚ) / (4 * (x.n : ℚ) * (M : ℚ))
    have hM_pos : 0 < M :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos x.bound.pos (by omega)) (by omega))
        (Nat.mul_pos (pointsDenomProd_pos x.points) (pointsDenomProd_pos x.points))
    have hsig_pos : 0 < sigmaSq := by
      have hn_pos : (0 : ℚ) < x.n := Nat.cast_pos.mpr (by omega)
      have hM_pos_q : (0 : ℚ) < M := Nat.cast_pos.mpr hM_pos
      dsimp [sigmaSq]; positivity
    constructor
    · intro hx
      obtain ⟨π, μ, hπ_nn, hπ_sum, hbound⟩ := twoMeans_yes_kernel_bound x hcond hx
      refine ⟨hsig_pos, π, μ, hπ_nn, hπ_sum, ?_⟩
      have hbound' : - ((x.n : ℝ) * Real.log 2) - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) ≤
          gmmKernelLogLikelihood (fun (i : Fin x.n) (r : Fin x.d) ↦
            (pointCoord x.points i.1 r.1 : ℝ)) (sigmaSq : ℝ) π μ := by
        rw [← neg_mul]
        dsimp only [sigmaSq, M, D]
        exact hbound
      change ((- x.bound / (2 * sigmaSq) - (x.n : ℚ) : ℚ) : ℝ) ≤ _
      push_cast
      have hlt2 : Real.log 2 < 1 := Real.log_two_lt_one
      have hn_nn : (0 : ℝ) ≤ (x.n : ℝ) := Nat.cast_nonneg _
      have hlog_le : (x.n : ℝ) * Real.log 2 ≤ (x.n : ℝ) :=
        mul_le_of_le_one_right hn_nn hlt2.le
      rw [neg_div]
      linarith
    · intro hmem
      unfold SphericalTwoGMMMLE at hmem; dsimp only [Set.mem_ofPred_eq] at hmem
      rcases hmem with ⟨_, π, μ, hπ_nn, hπ_sum, hge⟩
      by_contra hnot
      have hup := twoMeans_no_kernel_bound x hcond hnot (μ := μ) hπ_nn hπ_sum
      have hup' : gmmKernelLogLikelihood
          (fun (i : Fin x.n) (r : Fin x.d) ↦ (pointCoord x.points i.1 r.1 : ℝ))
          (sigmaSq : ℝ) π μ ≤ - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) - 2 * (x.n : ℝ) := by
        dsimp only [sigmaSq, M, D]
        exact hup
      have hn_pos_r : (0 : ℝ) < (x.n : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast at hge; linarith
  · have hcond_f : (decide (x.k = 2) && decide (2 ≤ x.n)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hcond (by simpa [Bool.and_eq_true] using ht)
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h ↦ (twoMeans_notMem_of_not_cond hcond h).elim,
      fun h ↦ (noSphericalGMM_notMem h).elim⟩

/-- **Proposition 4.4 (`prop:gmm_nphard_final`, `main.tex:695`) — NP-Hardness of `k = 2` Spherical
GMM Maximum Likelihood Estimation**: `SphericalTwoGMMMLE` is `NP`-hard. -/
theorem SphericalTwoGMMMLE_npHard : NPHard encSphericalGMMMLE SphericalTwoGMMMLE :=
  TwoMeans_npHard.trans polyTimeReducible_TwoMeans_SphericalTwoGMMMLE

private def noSphericalGMMFull : SphericalGMMMLEInstance :=
  ⟨2, 0, [[0], [0]], 1, 1⟩

private lemma noSphericalGMMFull_notMem : noSphericalGMMFull ∉ SphericalTwoGMMMLEFull := by
  intro ⟨_, π, μ, hπ_nn, hπ_sum, hge⟩
  have hsig1 : (noSphericalGMMFull.sigmaSq : ℝ) = 1 := by simp [noSphericalGMMFull]
  have hthr1 : (noSphericalGMMFull.threshold : ℝ) = 1 := by simp [noSphericalGMMFull]
  have heq := gmmLogLikelihood_eq_const_add_kernelLogLikelihood
    (fun (i : Fin noSphericalGMMFull.n) (r : Fin noSphericalGMMFull.p) ↦
      (pointCoord noSphericalGMMFull.points i.1 r.1 : ℝ))
    (θ := ⟨π, μ, Real.sqrt (noSphericalGMMFull.sigmaSq : ℝ)⟩)
    ⟨Real.sqrt_pos.mpr (by rw [hsig1]; exact zero_lt_one), hπ_nn, hπ_sum⟩
  rw [heq] at hge
  dsimp only at hge; have hp0 : noSphericalGMMFull.p = 0 := rfl
  have hsum0 : ∀ a : Fin 2, ∀ i : Fin noSphericalGMMFull.n,
      ∑ r : Fin noSphericalGMMFull.p,
        ((pointCoord noSphericalGMMFull.points i.1 r.1 : ℝ) - μ a r) ^ 2 = 0 :=
    fun _ _ ↦ Finset.sum_eq_zero fun r _ ↦ Fin.elim0 (hp0 ▸ r)
  have hzero : gmmKernelLogLikelihood
      (fun (i : Fin noSphericalGMMFull.n) (r : Fin noSphericalGMMFull.p) ↦
        (pointCoord noSphericalGMMFull.points i.1 r.1 : ℝ))
      ((Real.sqrt (noSphericalGMMFull.sigmaSq : ℝ)) ^ 2) π μ = 0 := by
    unfold gmmKernelLogLikelihood euclidSqDist; simp [hsum0, hπ_sum]
  rw [hzero, hp0, hthr1] at hge
  simp only [pow_zero, Real.log_one, mul_zero, add_zero] at hge
  norm_num at hge

/-- Polynomial-time Tosh–Dasgupta reduction from `TwoMeans` to `SphericalTwoGMMMLEFull` (full
normalized Gaussian log-likelihood `gmmLogLikelihood` against a rational threshold). -/
def fromTwoMeansToGMMFull (x : EuclideanKMeansInstance) : SphericalGMMMLEInstance :=
  if decide (x.k = 2) && decide (2 ≤ x.n) then
    let D := pointsDenomProd x.points
    let M := x.bound.den * x.n * x.n * (D * D)
    let N := 4 * x.n * M
    let sigmaSq : ℚ := (1 : ℚ) / (N : ℚ)
    let cHat : ℚ := (((x.n * x.d : ℕ) : ℚ) / 2) * approxNegLogTwoPiSigmaSq N (x.d + 10)
    ⟨x.n, x.d, x.points, sigmaSq, cHat - x.bound / (2 * sigmaSq) - (x.n : ℚ)⟩
  else noSphericalGMMFull

theorem computableInPolyTime_fromTwoMeansToGMMFull :
    ComputableInPolyTime fromTwoMeansToGMMFull encEuclideanKMeans encSphericalGMMMLE := by
  have hn := encEuclideanKMeans_n_polyTime id'
  have hn_bin := unary_to_binary.comp hn
  have hd := encEuclideanKMeans_d_polyTime id'
  have hpts := encEuclideanKMeans_points_polyTime id'
  have hk := encEuclideanKMeans_k_polyTime id'
  have hB := encEuclideanKMeans_bound_polyTime id'
  have hbden : ComputableInPolyTime (fun x : EuclideanKMeansInstance ↦ x.bound.den)
      encEuclideanKMeans encNat := by fun_prop
  have hD : ComputableInPolyTime (fun x : EuclideanKMeansInstance ↦ pointsDenomProd x.points)
      encEuclideanKMeans encNat := computableInPolyTime_pointsDenomProd.comp hpts
  have hN : ComputableInPolyTime
      (fun x : EuclideanKMeansInstance ↦
        4 * x.n * (x.bound.den * x.n * x.n * (pointsDenomProd x.points * pointsDenomProd x.points)))
      encEuclideanKMeans encNat :=
    binary_mul' (binary_mul' (const 4) hn_bin)
      (binary_mul' (binary_mul' (binary_mul' hbden hn_bin) hn_bin) (binary_mul' hD hD))
  have hsig := rat_div' (const 1) (rat_natCast.comp hN)
  have hL := unary_add' hd (const 10)
  have happrox := computableInPolyTime_approxNegLogTwoPiSigmaSq.comp (hN.prod hL)
  have hnd : ComputableInPolyTime (fun x : EuclideanKMeansInstance ↦ x.n * x.d)
      encEuclideanKMeans encUnary := unary_mul' hn hd
  have hcHat := rat_mul'
    (rat_div' (rat_natCast.comp (unary_to_binary.comp hnd)) (const 2)) happrox
  have hthr := rat_sub'
    (rat_sub' hcHat (rat_div' hB (rat_mul' (const 2) hsig)))
    (rat_natCast.comp hn_bin)
  unfold fromTwoMeansToGMMFull
  dsimp only
  exact ite' (bool_and' (decide_eq' hk (const 2)) (binary_le' (const 2) hn_bin))
    (encSphericalGMMMLE_mk_polyTime hn hd hpts hsig hthr)
    (const noSphericalGMMFull)

private lemma nat_add_one_le_four_pow (d : ℕ) : (d + 1 : ℝ) ≤ (4 : ℝ) ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 4 (by norm_num)
    rw [pow_succ]; linarith

/-- `TwoMeans` reduces in polynomial time to `SphericalTwoGMMMLEFull` (full Gaussian mixture
log-likelihood `gmmLogLikelihood` with rational threshold). -/
theorem polyTimeReducible_TwoMeans_SphericalTwoGMMMLEFull :
    PolyTimeReducible encEuclideanKMeans encSphericalGMMMLE TwoMeans SphericalTwoGMMMLEFull := by
  refine ⟨fromTwoMeansToGMMFull, computableInPolyTime_fromTwoMeansToGMMFull, fun x ↦ ?_⟩
  unfold fromTwoMeansToGMMFull
  by_cases hcond : x.k = 2 ∧ 2 ≤ x.n
  · simp only [decide_eq_true hcond.1, decide_eq_true hcond.2, Bool.and_self, ↓reduceIte]
    set D := pointsDenomProd x.points
    set M := x.bound.den * x.n * x.n * (D * D)
    set N := 4 * x.n * M
    set sigmaSq : ℚ := (1 : ℚ) / (N : ℚ)
    set cHat : ℚ := (((x.n * x.d : ℕ) : ℚ) / 2) * approxNegLogTwoPiSigmaSq N (x.d + 10)
    have hM_pos : 0 < M :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos x.bound.pos (by omega)) (by omega))
        (Nat.mul_pos (pointsDenomProd_pos x.points) (pointsDenomProd_pos x.points))
    have hN_pos : 1 ≤ N := by dsimp [N]; nlinarith
    have hsig_pos : 0 < sigmaSq := by
      have hN_q : (0 : ℚ) < N := Nat.cast_pos.mpr hN_pos
      dsimp [sigmaSq]; positivity
    have hsig_pos_r : (0 : ℝ) < (sigmaSq : ℝ) := by exact_mod_cast hsig_pos
    have hsig_eq' : sigmaSq = (1 : ℚ) / (4 * (x.n : ℚ) *
        ((x.bound.den * x.n * x.n *
          (pointsDenomProd x.points * pointsDenomProd x.points) : ℕ) : ℚ)) := by
      dsimp only [sigmaSq, N, M, D]; push_cast; ring
    let pts : Fin x.n → Fin x.d → ℝ := fun i r ↦ (pointCoord x.points i.1 r.1 : ℝ)
    have hconst_eq :
        - (x.n : ℝ) * Real.log ((Real.sqrt (2 * Real.pi * (Real.sqrt (sigmaSq : ℝ)) ^ 2)) ^ x.d) =
          (((x.n * x.d : ℕ) : ℝ) / 2) * (Real.log (N : ℝ) - Real.log (2 * Real.pi)) := by
      rw [Real.sq_sqrt hsig_pos_r.le, Real.log_pow,
        Real.log_sqrt (mul_pos (by positivity) hsig_pos_r).le]
      have hsig_r : (sigmaSq : ℝ) = (N : ℝ)⁻¹ := by dsimp [sigmaSq]; push_cast; simp
      rw [hsig_r, ← div_eq_mul_inv, Real.log_div (by positivity) (by positivity)]
      push_cast; ring
    have herr := abs_approxNegLogTwoPiSigmaSq_sub_le (N := N) (L := x.d + 10) hN_pos (by omega)
    have herr_c :
        |((cHat : ℚ) : ℝ) -
          (((x.n * x.d : ℕ) : ℝ) / 2) * (Real.log (N : ℝ) - Real.log (2 * Real.pi))| ≤
          (x.n : ℝ) / 8 := by
      have hpow_bound : 8 * (1 / 2 : ℝ) ^ (2 * (x.d + 10)) ≤ 1 / (4 * ((x.d : ℝ) + 1)) := by
        have h1 : (1 / 2 : ℝ) ^ (2 * (x.d + 10)) =
            (1 / 1048576 : ℝ) * ((1 / 4 : ℝ) ^ x.d) := by
          have hexp : 2 * (x.d + 10) = 20 + 2 * x.d := by ring
          rw [hexp, pow_add, pow_mul]; norm_num
        have h2 : (1 / 4 : ℝ) ^ x.d ≤ 1 / ((x.d : ℝ) + 1) := by
          have h4 := nat_add_one_le_four_pow x.d
          rw [one_div, one_div, inv_pow]; exact inv_anti₀ (by positivity) h4
        rw [h1]
        calc
          8 * ((1 / 1048576 : ℝ) * ((1 / 4 : ℝ) ^ x.d)) ≤
              8 * ((1 / 1048576 : ℝ) * (1 / ((x.d : ℝ) + 1))) := by gcongr
          _ ≤ 1 / (4 * ((x.d : ℝ) + 1)) := by
            rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [(Nat.cast_nonneg x.d : (0 : ℝ) ≤ (x.d : ℝ))]
      have hmul : (((x.n * x.d : ℕ) : ℝ) / 2) *
          |((approxNegLogTwoPiSigmaSq N (x.d + 10) : ℚ) : ℝ) -
            (Real.log (N : ℝ) - Real.log (2 * Real.pi))| ≤ (x.n : ℝ) / 8 := by
        have hle1 : (((x.n * x.d : ℕ) : ℝ) / 2) *
            |((approxNegLogTwoPiSigmaSq N (x.d + 10) : ℚ) : ℝ) -
              (Real.log (N : ℝ) - Real.log (2 * Real.pi))| ≤
            (((x.n * x.d : ℕ) : ℝ) / 2) * (1 / (4 * ((x.d : ℝ) + 1))) := by
          gcongr; exact herr.trans hpow_bound
        have hle2 : (((x.n * x.d : ℕ) : ℝ) / 2) * (1 / (4 * ((x.d : ℝ) + 1))) ≤
            (x.n : ℝ) / 8 := by
          push_cast
          have hd_pos : (0 : ℝ) < (x.d : ℝ) + 1 := by positivity
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [(Nat.cast_nonneg x.n : (0 : ℝ) ≤ (x.n : ℝ)),
            (Nat.cast_nonneg x.d : (0 : ℝ) ≤ (x.d : ℝ))]
        exact hle1.trans hle2
      have hdiff : ((cHat : ℚ) : ℝ) -
          (((x.n * x.d : ℕ) : ℝ) / 2) * (Real.log (N : ℝ) - Real.log (2 * Real.pi)) =
          (((x.n * x.d : ℕ) : ℝ) / 2) *
            (((approxNegLogTwoPiSigmaSq N (x.d + 10) : ℚ) : ℝ) -
              (Real.log (N : ℝ) - Real.log (2 * Real.pi))) := by
        dsimp [cHat]; push_cast; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]; exact hmul
    have hconst_r :
        - (x.n : ℝ) * Real.log ((Real.sqrt (2 * Real.pi * (sigmaSq : ℝ))) ^ x.d) =
          (((x.n * x.d : ℕ) : ℝ) / 2) * (Real.log (N : ℝ) - Real.log (2 * Real.pi)) := by
      simpa [Real.sq_sqrt hsig_pos_r.le] using hconst_eq
    constructor
    · intro hx
      obtain ⟨π, μ, hπ_nn, hπ_sum, hbound⟩ := twoMeans_yes_kernel_bound x hcond hx
      refine ⟨hsig_pos, π, μ, hπ_nn, hπ_sum, ?_⟩
      have hfull := gmmLogLikelihood_eq_const_add_kernelLogLikelihood pts
        (θ := ⟨π, μ, Real.sqrt (sigmaSq : ℝ)⟩) ⟨Real.sqrt_pos.mpr hsig_pos_r, hπ_nn, hπ_sum⟩
      rw [hfull, Real.sq_sqrt hsig_pos_r.le, hconst_r]
      rw [abs_sub_le_iff] at herr_c
      have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have hlog_le : (x.n : ℝ) * Real.log 2 ≤ (x.n : ℝ) * 0.6931471808 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg x.n)
      have hbound' : - ((x.n : ℝ) * Real.log 2) - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) ≤
          gmmKernelLogLikelihood pts (sigmaSq : ℝ) π μ := by
        rw [← neg_mul, hsig_eq']; exact hbound
      have hn_nn : (0 : ℝ) ≤ (x.n : ℝ) := Nat.cast_nonneg x.n
      change ((cHat - x.bound / (2 * sigmaSq) - (x.n : ℚ) : ℚ) : ℝ) ≤ _
      push_cast; push_cast at herr_c; linarith
    · intro hmem
      unfold SphericalTwoGMMMLEFull at hmem; dsimp only [Set.mem_ofPred_eq] at hmem
      rcases hmem with ⟨_, π, μ, hπ_nn, hπ_sum, hge⟩
      by_contra hnot
      have hup := twoMeans_no_kernel_bound x hcond hnot (μ := μ) hπ_nn hπ_sum
      have hup' : gmmKernelLogLikelihood pts (sigmaSq : ℝ) π μ ≤
          - (x.bound : ℝ) / (2 * (sigmaSq : ℝ)) - 2 * (x.n : ℝ) := by
        rw [hsig_eq']; exact hup
      have hfull := gmmLogLikelihood_eq_const_add_kernelLogLikelihood pts
        (θ := ⟨π, μ, Real.sqrt (sigmaSq : ℝ)⟩) ⟨Real.sqrt_pos.mpr hsig_pos_r, hπ_nn, hπ_sum⟩
      rw [hfull, Real.sq_sqrt hsig_pos_r.le, hconst_r] at hge
      rw [abs_sub_le_iff] at herr_c
      have hn_pos_r : (0 : ℝ) < (x.n : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast at herr_c hge; rw [neg_div] at hup'; linarith
  · have hcond_f : (decide (x.k = 2) && decide (2 ≤ x.n)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hcond (by simpa [Bool.and_eq_true] using ht)
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h ↦ (twoMeans_notMem_of_not_cond hcond h).elim,
      fun h ↦ (noSphericalGMMFull_notMem h).elim⟩

/-- Full normalized-log-likelihood `SphericalTwoGMMMLEFull` is `NP`-hard (`prop:gmm_nphard_final`,
`main.tex:695`). -/
theorem SphericalTwoGMMMLEFull_npHard : NPHard encSphericalGMMMLE SphericalTwoGMMMLEFull :=
  TwoMeans_npHard.trans polyTimeReducible_TwoMeans_SphericalTwoGMMMLEFull

end Papers.arxiv_2603_00210
