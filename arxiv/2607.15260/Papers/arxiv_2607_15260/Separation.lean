module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prantar Ghosh, Sahil Kuchlous, Shravan
   Mehra, Sagnik Mukhopadhyay, "The Power of the Score Sequence of a Tournament",
   arXiv:2607.15260v1, https://arxiv.org/abs/2607.15260v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_15260.Defs
public import Papers.arxiv_2607_15260.Problems
public import Papers.arxiv_2607_15260.SublinearModels
import Batteries.Tactic.Lint
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.JohnsonLindenstrauss
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_15260.Characterization
import Papers.arxiv_2607_15260.ProblemInvariance

/-!
# Separation Between Semi-Streaming and Cut-Query Models via FAST (Proposition 5.2)

This module formalizes **Proposition 5.2** (`prop:qrystrsep`) of Prantar Ghosh, Sahil Kuchlous,
Shravan Mehra, and Sagnik Mukhopadhyay, *The Power of the Score Sequence of a Tournament*
(`arXiv:2607.15260v1`), showing that the minimum Feedback Arc Set on Tournaments (`FAST`) problem
strictly separates randomized single-pass semi-streaming from directed cut queries:

1. **Randomized single-pass semi-streaming `(1 + ε)`-approximation (`prop_qrystrsep_streaming`)**:
   via Achlioptas's random sign projection (`Cslib.Probability.signProjection`,
   `CslibFrontier.Probability.JohnsonLindenstrauss`), for every `n : ℕ` and `ε > 0`, there is a
   single-pass randomized streaming algorithm (`fastStreamAlg`) using
   `O((n * log² n) / ε²)` bits of space (`fastSketchSpaceBits n ε`) that outputs a `(1 + ε)`-
   approximation to `fastSize T` with error probability at most `1 / 3` on every edge stream of
   every `n`-vertex tournament `T`.
2. **Cut-query `o(n)`-approximation impossibility (`prop_qrystrsep_cutQuery_det`,
   `prop_qrystrsep_cutQuery_rand`)**: for every `n ≥ 3`, the two tournaments `baseTour n` and
   `flippedTour n` differ by reversing the single Hamiltonian cycle `0 → 1 → ... → n - 1 → 0`,
   hence have identical directed cut profiles (`inCut (flippedTour n) = inCut (baseTour n)`),
   while `fastSize (baseTour n) = 1` and `(n - 1) / 2 ≤ fastSize (flippedTour n)`. Consequently,
   no deterministic or randomized (error `< 1 / 2`) directed cut-query algorithm of *any* query
   complexity can compute an `α`-approximation to `fastSize` for any `α < (n - 1) / 2`.

## Main definitions

* `deleteArcs`, `IsFeedbackArcSet`, `fastSize`, `backwardEdges`: minimum feedback arc set and
  backward-edge count of a vertex ordering.
* `PairIdx`, `tourVec`, `ordVec`, `fastSketchDim`, `fastSketchSpaceBits`, `fastStreamAlg`:
  Johnson–Lindenstrauss random sign sketch for `(1 + ε)`-approximate FAST in one streaming pass.
* `baseTour`, `flippedTour`: cut-indistinguishable tournament pair with `fastSize` gap `1` vs.
  `≥ (n - 1) / 2`.

## Main results

* `fastSize_eq_inf_backwardEdges`: for any loopless digraph `G`, `fastSize G` equals the minimum
  of `backwardEdges G σ` over all vertex orderings `σ : Equiv.Perm (Fin n)`.
* `prop_qrystrsep_streaming`: **Proposition 5.2** (semi-streaming upper bound).
* `inCut_flippedTour_eq`, `fastSize_baseTour`, `fastSize_flippedTour_ge`,
  `prop_qrystrsep_cutQuery_det`, `prop_qrystrsep_cutQuery_rand`: **Proposition 5.2** (cut-query
  `o(n)`-approximation impossibility).
-/

public section

namespace Papers.arxiv_2607_15260

open Finset Real
open Cslib Cslib.Query Cslib.Streaming Cslib.Probability Cslib.BitString

section FASTDefs

variable {n : ℕ}

/-- Digraph obtained from `G` by deleting every arc in `F`. -/
def deleteArcs (G : Digraph (Fin n)) (F : Finset (Fin n × Fin n)) : Digraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F

theorem deleteArcs_adj_iff (G : Digraph (Fin n)) (F : Finset (Fin n × Fin n)) (u v : Fin n) :
    (deleteArcs G F).Adj u v ↔ G.Adj u v ∧ (u, v) ∉ F :=
  Iff.rfl

/-- `F` is a feedback arc set of `G` if `F ⊆ arcFinset G` and deleting `F` leaves `G` acyclic. -/
def IsFeedbackArcSet (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (F : Finset (Fin n × Fin n)) : Prop :=
  F ⊆ arcFinset G ∧ IsAcyclic (deleteArcs G F)

theorem isFeedbackArcSet_iff (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (F : Finset (Fin n × Fin n)) :
    IsFeedbackArcSet G F ↔ F ⊆ arcFinset G ∧ IsAcyclic (deleteArcs G F) :=
  Iff.rfl

private theorem arcFinset_isFeedbackArcSet (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    IsFeedbackArcSet G (arcFinset G) := by
  refine ⟨Subset.rfl, ?_⟩
  rw [isAcyclic_iff]
  intro v hcyc
  have hno : ∀ a b, ¬ (deleteArcs G (arcFinset G)).Adj a b := fun a b h =>
    h.2 (mem_arcFinset.mpr h.1)
  cases hcyc with
  | single h => exact hno _ _ h
  | tail _ h => exact hno _ _ h

/-- Minimum cardinality of a feedback arc set of `G`. -/
noncomputable def fastSize (G : Digraph (Fin n)) : ℕ := by
  classical
  let valid : Finset (Finset (Fin n × Fin n)) := univ.filter fun F => IsFeedbackArcSet G F
  have hne : valid.Nonempty := ⟨arcFinset G, by
    simp [valid, arcFinset_isFeedbackArcSet]⟩
  exact valid.inf' hne Finset.card

theorem fastSize_le {G : Digraph (Fin n)} [DecidableRel G.Adj] {F : Finset (Fin n × Fin n)}
    (hF : IsFeedbackArcSet G F) : fastSize G ≤ F.card := by
  classical
  simp only [fastSize]
  have hmem : F ∈ (univ : Finset (Finset (Fin n × Fin n))).filter
      fun F' => @IsFeedbackArcSet n G (Classical.decRel G.Adj) F' := by
    simp only [mem_filter, mem_univ, true_and]
    convert hF
  exact inf'_le Finset.card hmem

theorem exists_fastSize_eq (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    ∃ F : Finset (Fin n × Fin n), IsFeedbackArcSet G F ∧ F.card = fastSize G := by
  classical
  simp only [fastSize]
  let valid : Finset (Finset (Fin n × Fin n)) :=
    univ.filter fun F => @IsFeedbackArcSet n G (Classical.decRel G.Adj) F
  have hne : valid.Nonempty := ⟨@arcFinset (Fin n) _ G (Classical.decRel G.Adj), by
    simp [valid, @arcFinset_isFeedbackArcSet n G (Classical.decRel G.Adj)]⟩
  obtain ⟨F, hFmem, hFeq⟩ := exists_mem_eq_inf' hne Finset.card
  simp only [valid, mem_filter, mem_univ, true_and] at hFmem
  refine ⟨F, ?_, hFeq.symm⟩
  convert hFmem

/-- Number of arcs of `G` directed backwards under a vertex ordering `σ : Equiv.Perm (Fin n)`. -/
def backwardEdges (G : Digraph (Fin n)) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((arcFinset G).filter fun e => (σ.symm e.2).1 < (σ.symm e.1).1).card

theorem backwardEdges_eq_card (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) :
    backwardEdges G σ =
      ((arcFinset G).filter fun e => (σ.symm e.2).1 < (σ.symm e.1).1).card := by
  rfl

/-- For any loopless digraph `G`, `fastSize G` equals the minimum of `backwardEdges G σ` over all
vertex orderings `σ : Equiv.Perm (Fin n)`. -/
theorem fastSize_eq_inf_backwardEdges (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsLoopless G) :
    fastSize G = (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty (backwardEdges G) := by
  apply le_antisymm
  · obtain ⟨σ, _, hσ⟩ := exists_mem_eq_inf'
      (univ_nonempty : (univ : Finset (Equiv.Perm (Fin n))).Nonempty) (backwardEdges G)
    rw [hσ]
    let F := (arcFinset G).filter fun e => (σ.symm e.2).1 < (σ.symm e.1).1
    have hF : IsFeedbackArcSet G F := by
      refine ⟨filter_subset _ _, ?_⟩
      rw [isAcyclic_iff]
      have hinc : ∀ a b, (deleteArcs G F).Adj a b → (σ.symm a).1 < (σ.symm b).1 := by
        intro a b hab
        have hne : a ≠ b := fun h => by subst h; exact hG.irrefl a hab.1
        have hnot : ¬ (σ.symm b).1 < (σ.symm a).1 := by
          intro hlt
          exact hab.2 (mem_filter.mpr ⟨mem_arcFinset.mpr hab.1, hlt⟩)
        have hne_idx : (σ.symm a).1 ≠ (σ.symm b).1 := fun h => hne (σ.symm.injective (Fin.ext h))
        omega
      have htrans : ∀ a b, Relation.TransGen (deleteArcs G F).Adj a b →
          (σ.symm a).1 < (σ.symm b).1 := by
        intro a b hab
        induction hab with
        | single h => exact hinc _ _ h
        | tail _ hbc ih => exact ih.trans (hinc _ _ hbc)
      intro v hcyc
      exact lt_irrefl _ (htrans v v hcyc)
    exact fastSize_le hF
  · obtain ⟨F, hF, hFcard⟩ := exists_fastSize_eq G
    rw [← hFcard]
    classical
    have hsome := (@topologicalSortAlg_spec n (deleteArcs G F)
      (Classical.decRel (deleteArcs G F).Adj)).2.mpr hF.2
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hsome
    have htopo := isTopologicalOrdering_iff.mp (((@topologicalSortAlg_spec n (deleteArcs G F)
      (Classical.decRel (deleteArcs G F).Adj)).1 σ hσ).2)
    have hsub : (arcFinset G).filter (fun e => (σ.symm e.2).1 < (σ.symm e.1).1) ⊆ F := by
      intro e he
      simp only [mem_filter, mem_arcFinset] at he
      by_contra hnot
      have hlt : (σ.symm e.1).1 < (σ.symm e.2).1 := htopo e.1 e.2 ⟨he.1, hnot⟩
      omega
    exact (inf'_le (backwardEdges G) (mem_univ σ)).trans (card_le_card hsub)

end FASTDefs

section SemiStreamingUpperBound

/-- Unordered pairs `u < v` in `Fin n`, indexing coordinates of tournament and ordering vectors. -/
abbrev PairIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- `±1` orientation vector of a tournament `T` on unordered pairs `u < v`. -/
noncomputable def tourVec {n : ℕ} (T : Digraph (Fin n)) [DecidableRel T.Adj] :
    EuclideanSpace ℝ (PairIdx n) :=
  WithLp.toLp 2 fun p : PairIdx n => if T.Adj p.1.1 p.1.2 then (1 : ℝ) else -1

/-- `±1` orientation vector of a vertex ordering `σ` on unordered pairs `u < v`. -/
noncomputable def ordVec {n : ℕ} (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (PairIdx n) :=
  WithLp.toLp 2 fun p : PairIdx n =>
    if (σ.symm p.1.1).1 < (σ.symm p.1.2).1 then (1 : ℝ) else -1

private theorem norm_sq_tourVec_sub_ordVec {n : ℕ} (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (hT : IsTournament T) (σ : Equiv.Perm (Fin n)) :
    ‖tourVec T - ordVec σ‖ ^ 2 = 4 * (backwardEdges T σ : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  let B : Finset (PairIdx n) := univ.filter fun p =>
    (T.Adj p.1.1 p.1.2 ∧ (σ.symm p.1.2).1 < (σ.symm p.1.1).1) ∨
    (T.Adj p.1.2 p.1.1 ∧ (σ.symm p.1.1).1 < (σ.symm p.1.2).1)
  have hsum : ∑ p : PairIdx n, ((tourVec T - ordVec σ) p) ^ 2 = 4 * (B.card : ℝ) := by
    have hterm : ∀ p : PairIdx n,
        ((tourVec T - ordVec σ) p) ^ 2 = if p ∈ B then (4 : ℝ) else 0 := by
      intro p
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have hne_idx : (σ.symm p.1.1).1 ≠ (σ.symm p.1.2).1 :=
        fun h => hne (σ.symm.injective (Fin.ext h))
      have htour := hT.2 p.1.1 p.1.2 hne
      simp only [PiLp.sub_apply, tourVec, ordVec, B, mem_filter, mem_univ, true_and]
      by_cases hadj : T.Adj p.1.1 p.1.2
      · have hnotrev : ¬ T.Adj p.1.2 p.1.1 := htour.mp hadj
        by_cases hlt : (σ.symm p.1.1).1 < (σ.symm p.1.2).1
        · have hnotgt : ¬ (σ.symm p.1.2).1 < (σ.symm p.1.1).1 := by omega
          simp [hadj, hnotrev, hlt, hnotgt]
        · have hgt : (σ.symm p.1.2).1 < (σ.symm p.1.1).1 := by omega
          simp [hadj, hlt, hgt]
          norm_num
      · have hrev : T.Adj p.1.2 p.1.1 := by tauto
        by_cases hlt : (σ.symm p.1.1).1 < (σ.symm p.1.2).1
        · simp [hadj, hrev, hlt]
          norm_num
        · simp [hadj, hrev, hlt]
    simp_rw [hterm, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  rw [hsum, backwardEdges_eq_card]
  congr 1
  norm_cast
  refine card_bij
    (fun (p : PairIdx n) _ => if T.Adj p.1.1 p.1.2 then p.1 else (p.1.2, p.1.1)) ?_ ?_ ?_
  · intro p hp
    simp only [B, mem_filter, mem_univ, true_and] at hp
    simp only [mem_filter, mem_arcFinset]
    by_cases hadj : T.Adj p.1.1 p.1.2
    · simp only [hadj, ↓reduceIte, true_and]
      rcases hp with ⟨_, hgt⟩ | ⟨hrev, _⟩
      · exact hgt
      · exact absurd hrev ((hT.2 p.1.1 p.1.2 (ne_of_lt p.2)).mp hadj)
    · simp only [hadj, ↓reduceIte]
      rcases hp with ⟨h1, _⟩ | ⟨hrev, hlt⟩
      · exact absurd h1 hadj
      · exact ⟨hrev, hlt⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : (if T.Adj p₁.1.1 p₁.1.2 then p₁.1 else (p₁.1.2, p₁.1.1)) =
        (if T.Adj p₂.1.1 p₂.1.2 then p₂.1 else (p₂.1.2, p₂.1.1)) := heq
    split_ifs at h1 with h₁ h₂
    · exact Subtype.ext h1
    · have hp1 := p₁.2
      have hp2 := p₂.2
      have ha : p₁.1.1 = p₂.1.2 := (Prod.mk.inj h1).1
      have hb : p₁.1.2 = p₂.1.1 := (Prod.mk.inj h1).2
      exact absurd (ha ▸ hb ▸ hp1) (not_lt.mpr hp2.le)
    · have hp1 := p₁.2
      have hp2 := p₂.2
      have ha : p₁.1.2 = p₂.1.1 := (Prod.mk.inj h1).1
      have hb : p₁.1.1 = p₂.1.2 := (Prod.mk.inj h1).2
      exact absurd (ha ▸ hb ▸ hp2) (not_lt.mpr hp1.le)
    · exact Subtype.ext (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h1).1)
  · intro e he
    simp only [mem_filter, mem_arcFinset] at he
    have hne : e.1 ≠ e.2 := fun h => hT.loopless.irrefl e.1 (h ▸ he.1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⟨e, hlt⟩, ?_, by simp [he.1]⟩
      simp only [B, mem_filter, mem_univ, true_and]
      exact Or.inl he
    · have hnot : ¬ T.Adj e.2 e.1 := (hT.2 e.2 e.1 (ne_of_lt hgt)).not_left.mpr he.1
      refine ⟨⟨(e.2, e.1), hgt⟩, ?_, by simp [hnot]⟩
      simp only [B, mem_filter, mem_univ, true_and]
      exact Or.inr he

/-- Effective JL distortion parameter `δ = min (ε / 3) (1 / 3)`. -/
noncomputable def fastDistortion (ε : ℝ) : ℝ :=
  min (ε / 3) (1 / 3)

/-- Sketch dimension `d = O(n log n / ε²)` for `(1 + ε)`-approximate FAST via random sign
projections. -/
noncomputable def fastSketchDim (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (6 * ((n : ℝ) * Real.log (n + 2) + Real.log 6) / (fastDistortion ε) ^ 2) + 1

/-- Total streaming bit complexity `d * ⌈log₂(2n² + 1)⌉ = O((n log² n) / ε²)` bits. -/
noncomputable def fastSketchSpaceBits (n : ℕ) (ε : ℝ) : ℕ :=
  fastSketchDim n ε * (Nat.log 2 (2 * n * n + 1) + 1)

/-- Signed integer contribution `±1` of a single directed arc `e` to coordinate `j` of the random
sign sketch with seed `b`. -/
def fastEdgeContrib {n d : ℕ} (b : Fin d → PairIdx n → Bool) (j : Fin d)
    (e : Fin n × Fin n) : ℤ :=
  if h1 : e.1 < e.2 then
    if b j ⟨e, h1⟩ then -1 else 1
  else if h2 : e.2 < e.1 then
    if b j ⟨(e.2, e.1), h2⟩ then 1 else -1
  else 0

private theorem cast_fastEdgeContrib_eq {n d : ℕ} (b : Fin d → PairIdx n → Bool) (j : Fin d)
    (e : Fin n × Fin n) :
    (fastEdgeContrib b j e : ℝ) =
      if h1 : e.1 < e.2 then signVal (b j ⟨e, h1⟩)
      else if h2 : e.2 < e.1 then -signVal (b j ⟨(e.2, e.1), h2⟩)
      else 0 := by
  unfold fastEdgeContrib signVal
  split_ifs <;> norm_num

private theorem abs_fastEdgeContrib_le_one {n d : ℕ} (b : Fin d → PairIdx n → Bool) (j : Fin d)
    (e : Fin n × Fin n) : |fastEdgeContrib b j e| ≤ 1 := by
  unfold fastEdgeContrib
  split_ifs <;> norm_num

/-- Deterministic single-pass streaming algorithm for fixed random sign seed `b` and distortion
`δ = fastDistortion ε`. -/
noncomputable def fastDetStreamAlg (n : ℕ) (ε : ℝ)
    (b : Fin (fastSketchDim n ε) → PairIdx n → Bool) :
    Streaming.Algorithm (Fin (fastSketchDim n ε) → ℤ) (Fin n × Fin n) ℝ where
  init := fun _ => 0
  update acc e := fun j => acc j + fastEdgeContrib b j e
  output acc :=
    let d := fastSketchDim n ε
    let δ := fastDistortion ε
    (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty fun σ =>
      (∑ j : Fin d,
        ((acc j : ℝ) - ∑ p : PairIdx n, ordVec σ p * signVal (b j p)) ^ 2) /
        (4 * (d : ℝ) * (1 - δ))

/-- Randomized single-pass semi-streaming `(1 + ε)`-approximation algorithm for FAST on
`n`-vertex tournaments (**Proposition 5.2**). -/
noncomputable def fastStreamAlg (n : ℕ) (ε : ℝ) :
    Streaming.Randomized (Fin (fastSketchDim n ε) → ℤ) (Fin n × Fin n) ℝ :=
  (PMF.uniformOfFintype (Fin (fastSketchDim n ε) → PairIdx n → Bool)).map
    (fastDetStreamAlg n ε)

private theorem fastDetStreamAlg_state {n : ℕ} {ε : ℝ}
    (b : Fin (fastSketchDim n ε) → PairIdx n → Bool) (s : List (Fin n × Fin n))
    (j : Fin (fastSketchDim n ε)) :
    (fastDetStreamAlg n ε b).state s j = (s.map (fastEdgeContrib b j)).sum := by
  suffices h : ∀ (init : Fin (fastSketchDim n ε) → ℤ) (l : List (Fin n × Fin n)),
      (fastDetStreamAlg n ε b).stateFrom init l j = init j + (l.map (fastEdgeContrib b j)).sum by
    simpa [Streaming.Algorithm.state, fastDetStreamAlg] using h (fun _ => 0) s
  intro init l
  induction l generalizing init with
  | nil => simp [Streaming.Algorithm.stateFrom]
  | cons e rest ih =>
    change (fastDetStreamAlg n ε b).stateFrom ((fastDetStreamAlg n ε b).update init e) rest j = _
    rw [ih]
    simp only [fastDetStreamAlg, List.map_cons, List.sum_cons]
    ring

private theorem fastDetStreamAlg_state_of_tournament {n : ℕ} {ε : ℝ}
    (b : Fin (fastSketchDim n ε) → PairIdx n → Bool)
    {T : Digraph (Fin n)} [DecidableRel T.Adj] (hT : IsTournament T)
    {s : List (Fin n × Fin n)} (hs : IsEdgeStream T s) (j : Fin (fastSketchDim n ε)) :
    ((fastDetStreamAlg n ε b).state s j : ℝ) =
      ∑ p : PairIdx n, tourVec T p * signVal (b j p) := by
  rw [fastDetStreamAlg_state]
  have hlist : ((s.map (fastEdgeContrib b j)).sum : ℝ) =
      ∑ e ∈ arcFinset T, (fastEdgeContrib b j e : ℝ) := by
    rw [← hs.toFinset_eq, List.sum_toFinset _ (isEdgeStream_iff.mp hs).1,
      Int.cast_list_sum, List.map_map]
    rfl
  rw [hlist]
  symm
  refine sum_bij
    (fun (p : PairIdx n) _ => if T.Adj p.1.1 p.1.2 then p.1 else (p.1.2, p.1.1)) ?_ ?_ ?_ ?_
  · intro p _
    simp only [mem_arcFinset]
    by_cases hadj : T.Adj p.1.1 p.1.2
    · simp [hadj]
    · have hrev : T.Adj p.1.2 p.1.1 := by
        have := hT.2 p.1.1 p.1.2 (ne_of_lt p.2); tauto
      simpa [hadj] using hrev
  · intro p₁ _ p₂ _ heq
    have h1 : (if T.Adj p₁.1.1 p₁.1.2 then p₁.1 else (p₁.1.2, p₁.1.1)) =
        (if T.Adj p₂.1.1 p₂.1.2 then p₂.1 else (p₂.1.2, p₂.1.1)) := heq
    split_ifs at h1 with h₁ h₂
    · exact Subtype.ext h1
    · have ha : p₁.1.1 = p₂.1.2 := (Prod.mk.inj h1).1
      have hb : p₁.1.2 = p₂.1.1 := (Prod.mk.inj h1).2
      exact absurd (ha ▸ hb ▸ p₁.2) (not_lt.mpr p₂.2.le)
    · have ha : p₁.1.2 = p₂.1.1 := (Prod.mk.inj h1).1
      have hb : p₁.1.1 = p₂.1.2 := (Prod.mk.inj h1).2
      exact absurd (ha ▸ hb ▸ p₂.2) (not_lt.mpr p₁.2.le)
    · exact Subtype.ext (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h1).1)
  · intro e he
    have hadj : T.Adj e.1 e.2 := mem_arcFinset.mp he
    have hne : e.1 ≠ e.2 := fun h => hT.loopless.irrefl e.1 (h ▸ hadj)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨e, hlt⟩, mem_univ _, by simp [hadj]⟩
    · have hnot : ¬ T.Adj e.2 e.1 := (hT.2 e.2 e.1 (ne_of_lt hgt)).not_left.mpr hadj
      exact ⟨⟨(e.2, e.1), hgt⟩, mem_univ _, by simp [hnot]⟩
  · intro p _
    rw [cast_fastEdgeContrib_eq]
    simp only [tourVec, PiLp.toLp_apply]
    by_cases hadj : T.Adj p.1.1 p.1.2
    · simp [hadj, p.2]
    · have hnotlt : ¬ p.1.2 < p.1.1 := not_lt.mpr p.2.le
      simp [hadj, hnotlt, p.2]

private theorem fastDetStreamAlg_spaceLE (n : ℕ) (ε : ℝ)
    (b : Fin (fastSketchDim n ε) → PairIdx n → Bool) :
    (fastDetStreamAlg n ε b).SpaceLE (n * n) (fastSketchSpaceBits n ε) := by
  let d := fastSketchDim n ε
  let w := Nat.log 2 (2 * n * n + 1) + 1
  have hw_lt : 2 * n * n + 1 ≤ 2 ^ w :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (2 * n * n + 1))
  let enc : (Fin d → ℤ) → BitString (d * w) := fun acc idx =>
    let j : Fin d := ⟨idx.1 / w, Nat.div_lt_of_lt_mul (mul_comm d w ▸ idx.2)⟩
    let bit : Fin w := ⟨idx.1 % w, Nat.mod_lt _ (by omega)⟩
    natToBitString w (acc j + (n * n : ℤ)).toNat bit
  refine ⟨enc, fun acc₁ hacc₁ acc₂ hacc₂ heq => ?_⟩
  rcases hacc₁ with ⟨s₁, hs₁, rfl⟩
  rcases hacc₂ with ⟨s₂, hs₂, rfl⟩
  have hbound : ∀ (s : List (Fin n × Fin n)), s.length ≤ n * n → ∀ j : Fin d,
      |((fastDetStreamAlg n ε b).state s) j| ≤ (n * n : ℤ) := by
    intro s hs j
    rw [fastDetStreamAlg_state]
    have hsum : ∀ l : List (Fin n × Fin n),
        |(l.map (fastEdgeContrib b j)).sum| ≤ (l.length : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := abs_add_le (fastEdgeContrib b j e) (rest.map (fastEdgeContrib b j)).sum
        have h2 := abs_fastEdgeContrib_le_one b j e
        linarith
    exact (hsum s).trans (by exact_mod_cast hs)
  funext j
  have h1 := hbound s₁ hs₁ j
  have h2 := hbound s₂ hs₂ j
  have hnat_lt1 : (((fastDetStreamAlg n ε b).state s₁) j + (n * n : ℤ)).toNat < 2 ^ w := by
    have hle : ((fastDetStreamAlg n ε b).state s₁) j + (n * n : ℤ) ≤ ((2 * n * n : ℕ) : ℤ) := by
      push_cast; linarith [(abs_le.mp h1).2]
    have hto : (((fastDetStreamAlg n ε b).state s₁) j + (n * n : ℤ)).toNat ≤ 2 * n * n :=
      Int.toNat_le.mpr hle
    omega
  have hnat_lt2 : (((fastDetStreamAlg n ε b).state s₂) j + (n * n : ℤ)).toNat < 2 ^ w := by
    have hle : ((fastDetStreamAlg n ε b).state s₂) j + (n * n : ℤ) ≤ ((2 * n * n : ℕ) : ℤ) := by
      push_cast; linarith [(abs_le.mp h2).2]
    have hto : (((fastDetStreamAlg n ε b).state s₂) j + (n * n : ℤ)).toNat ≤ 2 * n * n :=
      Int.toNat_le.mpr hle
    omega
  have hbits : natToBitString w (((fastDetStreamAlg n ε b).state s₁) j + (n * n : ℤ)).toNat =
      natToBitString w (((fastDetStreamAlg n ε b).state s₂) j + (n * n : ℤ)).toNat := by
    funext bit
    have hidx : j.1 * w + bit.1 < d * w := by
      calc j.1 * w + bit.1 < j.1 * w + w := Nat.add_lt_add_left bit.2 _
        _ = (j.1 + 1) * w := by ring
        _ ≤ d * w := Nat.mul_le_mul_right w j.2
    have hval := congrFun heq ⟨j.1 * w + bit.1, hidx⟩
    have hdiv : (j.1 * w + bit.1) / w = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt bit.2, zero_add]
    have hmod : (j.1 * w + bit.1) % w = bit.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bit.2]
    simpa only [enc, Fin.mk_eq_mk, hdiv, hmod] using hval
  have htoNat : (((fastDetStreamAlg n ε b).state s₁) j + (n * n : ℤ)).toNat =
      (((fastDetStreamAlg n ε b).state s₂) j + (n * n : ℤ)).toNat := by
    rw [← bitStringToNat_natToBitString hnat_lt1, ← bitStringToNat_natToBitString hnat_lt2, hbits]
  have hnn1 : 0 ≤ ((fastDetStreamAlg n ε b).state s₁) j + (n * n : ℤ) := by
    linarith [(abs_le.mp h1).1]
  have hnn2 : 0 ≤ ((fastDetStreamAlg n ε b).state s₂) j + (n * n : ℤ) := by
    linarith [(abs_le.mp h2).1]
  have hcast : ((fastDetStreamAlg n ε b).state s₁) j + (n * n : ℤ) =
      ((fastDetStreamAlg n ε b).state s₂) j + (n * n : ℤ) := by
    rw [← Int.toNat_of_nonneg hnn1, ← Int.toNat_of_nonneg hnn2, htoNat]
  linarith

private theorem factorial_le_pow_add_two (n : ℕ) : (n.factorial : ℝ) ≤ ((n + 2 : ℝ)) ^ n := by
  have hnat : n.factorial ≤ (n + 2) ^ n := by
    have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    exact h1.trans (Nat.pow_le_pow_left (by omega) n)
  exact_mod_cast hnat

/-- **Proposition 5.2 (`prop:qrystrsep`, Semi-Streaming Upper Bound)**: for every `n : ℕ` and
`ε > 0`, `fastStreamAlg n ε` is a randomized single-pass streaming algorithm using
`fastSketchSpaceBits n ε` (`O((n log² n) / ε²)`) bits of space on streams of length `≤ n²` that
outputs a `(1 + ε)`-approximation in `[fastSize T, (1 + ε) * fastSize T]` with error probability
at most `1 / 3` on every edge stream of every `n`-vertex tournament `T`. -/
theorem prop_qrystrsep_streaming (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fastStreamAlg n ε).SpaceLE (n * n) (fastSketchSpaceBits n ε) ∧
    ∀ (T : Digraph (Fin n)) [DecidableRel T.Adj] (s : List (Fin n × Fin n)),
      IsTournament T → IsEdgeStream T s →
      ((fastStreamAlg n ε).toOuterMeasure
        {A | ¬ ((fastSize T : ℝ) ≤ A.run s ∧ A.run s ≤ (1 + ε) * (fastSize T : ℝ))}).toReal ≤
          1 / 3 := by
  constructor
  · intro A hA
    rw [fastStreamAlg, PMF.mem_support_map_iff] at hA
    rcases hA with ⟨b, _, rfl⟩
    exact fastDetStreamAlg_spaceLE n ε b
  · intro T _ s hT hs
    let d := fastSketchDim n ε
    let δ := fastDistortion ε
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le_third : δ ≤ 1 / 3 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / 3 := min_le_left _ _
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      dsimp [d, fastSketchDim]
      positivity
    have hratio : (1 + δ) / (1 - δ) ≤ 1 + ε := by
      rw [div_le_iff₀ h1mδ_pos]
      nlinarith
    -- For every seed `b`, rewrite `(fastDetStreamAlg n ε b).run s` via `signProjection b`.
    have hrun_eq : ∀ b : Fin d → PairIdx n → Bool,
        (fastDetStreamAlg n ε b).run s =
          (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty fun σ =>
            ‖signProjection b (tourVec T - ordVec σ)‖ ^ 2 / (4 * (1 - δ)) := by
      intro b
      change (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty (fun σ =>
        (∑ j : Fin d, (((fastDetStreamAlg n ε b).state s j : ℝ) -
          ∑ p : PairIdx n, ordVec σ p * signVal (b j p)) ^ 2) / (4 * (d : ℝ) * (1 - δ))) = _
      congr 1
      funext σ
      rw [norm_signProjection_sq]
      have hcoord : ∀ j : Fin d,
          ((fastDetStreamAlg n ε b).state s j : ℝ) -
              ∑ p : PairIdx n, ordVec σ p * signVal (b j p) =
            ∑ p : PairIdx n, (tourVec T - ordVec σ) p * signVal (b j p) := by
        intro j
        rw [fastDetStreamAlg_state_of_tournament b hT hs j, ← sum_sub_distrib]
        refine sum_congr rfl fun p _ => ?_
        change tourVec T p * signVal (b j p) - ordVec σ p * signVal (b j p) =
          (tourVec T p - ordVec σ p) * signVal (b j p)
        ring
      simp_rw [hcoord]
      field_simp
    -- Bad event over seeds `b` is covered by the union over all `σ : Equiv.Perm (Fin n)` of the
    -- JL distortion failure events.
    let Bad (σ : Equiv.Perm (Fin n)) : Finset (Fin d → PairIdx n → Bool) :=
      univ.filter fun b =>
        δ * ‖tourVec T - ordVec σ‖ ^ 2 <
          |‖signProjection b (tourVec T - ordVec σ)‖ ^ 2 - ‖tourVec T - ordVec σ‖ ^ 2|
    let AllBad : Finset (Fin d → PairIdx n → Bool) := univ.biUnion Bad
    have hgood : ∀ b : Fin d → PairIdx n → Bool, b ∉ AllBad →
        (fastSize T : ℝ) ≤ (fastDetStreamAlg n ε b).run s ∧
        (fastDetStreamAlg n ε b).run s ≤ (1 + ε) * (fastSize T : ℝ) := by
      intro b hb
      simp only [AllBad, Bad, mem_biUnion, mem_univ, true_and, mem_filter, not_exists, not_lt] at hb
      rw [hrun_eq b]
      have hfast := fastSize_eq_inf_backwardEdges T hT.loopless
      constructor
      · rw [Finset.le_inf'_iff]
        intro σ _
        have hσ := abs_le.mp (hb σ)
        rw [norm_sq_tourVec_sub_ordVec T hT σ] at hσ
        have hle_b : (fastSize T : ℝ) ≤ (backwardEdges T σ : ℝ) := by
          rw [hfast]
          exact_mod_cast inf'_le (backwardEdges T) (mem_univ σ)
        have hlow : (backwardEdges T σ : ℝ) ≤
            ‖signProjection b (tourVec T - ordVec σ)‖ ^ 2 / (4 * (1 - δ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact hle_b.trans hlow
      · obtain ⟨σ, _, hσ_eq⟩ := exists_mem_eq_inf'
          (univ_nonempty : (univ : Finset (Equiv.Perm (Fin n))).Nonempty) (backwardEdges T)
        have hσ_fast : (backwardEdges T σ : ℝ) = (fastSize T : ℝ) := by
          rw [hfast, hσ_eq]
        have hσ := abs_le.mp (hb σ)
        rw [norm_sq_tourVec_sub_ordVec T hT σ] at hσ
        have h1 : (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty
            (fun τ => ‖signProjection b (tourVec T - ordVec τ)‖ ^ 2 / (4 * (1 - δ))) ≤
            ‖signProjection b (tourVec T - ordVec σ)‖ ^ 2 / (4 * (1 - δ)) :=
          inf'_le (fun τ => ‖signProjection b (tourVec T - ordVec τ)‖ ^ 2 / (4 * (1 - δ)))
            (mem_univ σ)
        have h2 : ‖signProjection b (tourVec T - ordVec σ)‖ ^ 2 / (4 * (1 - δ)) ≤
            ((1 + δ) / (1 - δ)) * (backwardEdges T σ : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hmul : ((1 + δ) / (1 - δ)) * (backwardEdges T σ : ℝ) * (4 * (1 - δ)) =
              (1 + δ) * (4 * (backwardEdges T σ : ℝ)) := by
            field_simp
          linarith
        have h3 : ((1 + δ) / (1 - δ)) * (backwardEdges T σ : ℝ) ≤
            (1 + ε) * (fastSize T : ℝ) := by
          rw [hσ_fast]
          exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
        exact h1.trans (h2.trans h3)
    -- Bound probability by `dens AllBad ≤ n! * 2 * exp (-(d / 2) * (δ² / 2 - δ³ / 3)) ≤ 1 / 3`.
    rw [fastStreamAlg, PMF.toOuterMeasure_map_apply]
    have hsub : (fastDetStreamAlg n ε ⁻¹'
        {A | ¬ ((fastSize T : ℝ) ≤ A.run s ∧ A.run s ≤ (1 + ε) * (fastSize T : ℝ))}) ⊆
        {b | b ∈ AllBad} := by
      intro b hb
      by_contra hnot
      exact hb (hgood b hnot)
    have hprob_le_dens : ((PMF.uniformOfFintype (Fin d → PairIdx n → Bool)).toOuterMeasure
        (fastDetStreamAlg n ε ⁻¹'
          {A | ¬ ((fastSize T : ℝ) ≤ A.run s ∧ A.run s ≤ (1 + ε) * (fastSize T : ℝ))})).toReal ≤
        (dens AllBad : ℝ) := by
      have hmono := ENNReal.toReal_mono
        (Probability.PMF.toOuterMeasure_ne_top
          (PMF.uniformOfFintype (Fin d → PairIdx n → Bool)) _)
        (PMF.toOuterMeasure_mono
          (PMF.uniformOfFintype (Fin d → PairIdx n → Bool)) fun b hb => hsub hb.1)
      refine hmono.trans_eq ?_
      rw [Probability.PMF.toOuterMeasure_apply_toReal]
      trans (∑ b : Fin d → PairIdx n → Bool,
          if b ∈ AllBad then (1 : ℝ) / (Fintype.card (Fin d → PairIdx n → Bool) : ℝ) else 0)
      · refine sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ AllBad <;>
          simp [hb, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      · simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Finset.dens,
          NNRat.cast_div, NNRat.cast_natCast]
        ring
    refine hprob_le_dens.trans ?_
    have hdens_le : (dens AllBad : ℝ) ≤
        (n.factorial : ℝ) * (2 * exp (-(d / 2 : ℝ) * (δ ^ 2 / 2 - δ ^ 3 / 3))) := by
      have h1 : (dens AllBad : ℝ) ≤ ∑ σ : Equiv.Perm (Fin n), (dens (Bad σ) : ℝ) := by
        simpa only [NNRat.cast_sum] using (NNRat.cast_le (K := ℝ)).2
          (dens_biUnion_le (s := (univ : Finset (Equiv.Perm (Fin n)))) (t := Bad))
      refine h1.trans ?_
      have h2 := sum_le_sum fun σ (_ : σ ∈ univ) =>
        dens_lt_abs_norm_signProjection_sq_sub_le d (tourVec T - ordVec σ) hδ_pos.le
      refine h2.trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    refine hdens_le.trans ?_
    -- Show `exp (-(d / 2) * (δ² / 2 - δ³ / 3)) ≤ (6 * n!)⁻¹`.
    have hquad : δ ^ 2 / 3 ≤ δ ^ 2 / 2 - δ ^ 3 / 3 := by
      have hcube : δ ^ 3 ≤ (1 / 3) * δ ^ 2 := by
        calc δ ^ 3 = δ * δ ^ 2 := by ring
          _ ≤ (1 / 3) * δ ^ 2 := mul_le_mul_of_nonneg_right hδ_le_third (sq_nonneg δ)
      linarith [sq_nonneg δ]
    have hd_ge : 6 * ((n : ℝ) * Real.log (n + 2) + Real.log 6) / δ ^ 2 ≤ (d : ℝ) := by
      have hceil : 6 * ((n : ℝ) * Real.log (n + 2) + Real.log 6) / δ ^ 2 ≤
          (Nat.ceil (6 * ((n : ℝ) * Real.log (n + 2) + Real.log 6) / δ ^ 2) : ℝ) :=
        Nat.le_ceil _
      have hadd : (Nat.ceil (6 * ((n : ℝ) * Real.log (n + 2) + Real.log 6) / δ ^ 2) : ℝ) ≤
          (d : ℝ) := by
        dsimp [d, fastSketchDim, δ]
        push_cast
        linarith
      exact hceil.trans hadd
    have hexp_arg : (n : ℝ) * Real.log (n + 2) + Real.log 6 ≤
        (d / 2 : ℝ) * (δ ^ 2 / 2 - δ ^ 3 / 3) := by
      have hstep1 : (n : ℝ) * Real.log (n + 2) + Real.log 6 ≤ (d / 2 : ℝ) * (δ ^ 2 / 3) := by
        have hmul := (div_le_iff₀ (pow_pos hδ_pos 2)).mp hd_ge
        linarith
      exact hstep1.trans (mul_le_mul_of_nonneg_left hquad (by positivity))
    have hlog_fac : Real.log (6 * (n.factorial : ℝ)) ≤ (n : ℝ) * Real.log (n + 2) + Real.log 6 := by
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [Real.log_mul (by norm_num) hfac_pos.ne', add_comm]
      have hlog_n : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n + 2) := by
        calc Real.log (n.factorial : ℝ)
            ≤ Real.log (((n + 2 : ℝ)) ^ n) :=
              Real.log_le_log hfac_pos (factorial_le_pow_add_two n)
          _ = (n : ℝ) * Real.log (n + 2) := Real.log_pow _ n
      linarith
    have hexp_le : exp (-(d / 2 : ℝ) * (δ ^ 2 / 2 - δ ^ 3 / 3)) ≤
        (6 * (n.factorial : ℝ))⁻¹ := by
      have h6f_pos : (0 : ℝ) < 6 * (n.factorial : ℝ) := by
        have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)
        positivity
      rw [← Real.exp_log h6f_pos, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      linarith
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc (n.factorial : ℝ) * (2 * exp (-(d / 2 : ℝ) * (δ ^ 2 / 2 - δ ^ 3 / 3)))
        ≤ (n.factorial : ℝ) * (2 * (6 * (n.factorial : ℝ))⁻¹) := by gcongr
      _ = 1 / 3 := by field_simp; ring

end SemiStreamingUpperBound

section CutQueryImpossibility

/-- Base tournament on `Fin n` (`3 ≤ n`): the transitive tournament `i → j` for `i < j`, except
that `(0, n - 1)` is reversed to `(n - 1, 0)`, giving `fastSize (baseTour n) = 1`. -/
@[expose] def baseTour (n : ℕ) : Digraph (Fin n) where
  Adj u v := (u.1 = n - 1 ∧ v.1 = 0) ∨ (u.1 < v.1 ∧ ¬ (u.1 = 0 ∧ v.1 = n - 1))

theorem baseTour_adj_iff {n : ℕ} (u v : Fin n) :
    (baseTour n).Adj u v ↔ (u.1 = n - 1 ∧ v.1 = 0) ∨ (u.1 < v.1 ∧ ¬ (u.1 = 0 ∧ v.1 = n - 1)) :=
  Iff.rfl

instance instDecidableRelBaseTour (n : ℕ) : DecidableRel (baseTour n).Adj := fun u v => by
  dsimp only [baseTour]
  infer_instance

/-- Flipped tournament on `Fin n` (`3 ≤ n`): obtained from `baseTour n` by reversing the
Hamiltonian cycle `0 → 1 → ... → n - 1 → 0`, so `inCut (flippedTour n) = inCut (baseTour n)`
while `fastSize (flippedTour n) ≥ (n - 1) / 2`. -/
@[expose] def flippedTour (n : ℕ) : Digraph (Fin n) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = n - 1) ∨
    (v.1 + 1 = u.1) ∨
    (u.1 + 2 ≤ v.1 ∧ ¬ (u.1 = 0 ∧ v.1 = n - 1))

theorem flippedTour_adj_iff {n : ℕ} (u v : Fin n) :
    (flippedTour n).Adj u v ↔
      (u.1 = 0 ∧ v.1 = n - 1) ∨
      (v.1 + 1 = u.1) ∨
      (u.1 + 2 ≤ v.1 ∧ ¬ (u.1 = 0 ∧ v.1 = n - 1)) :=
  Iff.rfl

instance instDecidableRelFlippedTour (n : ℕ) : DecidableRel (flippedTour n).Adj := fun u v => by
  dsimp only [flippedTour]
  infer_instance

theorem baseTour_isTournament {n : ℕ} (hn : 3 ≤ n) : IsTournament (baseTour n) := by
  constructor
  · rw [isLoopless_iff]
    intro u h
    simp only [baseTour] at h
    omega
  · intro u v huv
    have hval : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    simp only [baseTour]
    constructor <;> intro h <;> omega

theorem flippedTour_isTournament {n : ℕ} (hn : 3 ≤ n) : IsTournament (flippedTour n) := by
  constructor
  · rw [isLoopless_iff]
    intro u h
    simp only [flippedTour] at h
    omega
  · intro u v huv
    have hval : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    simp only [flippedTour]
    constructor <;> intro h <;> omega

private theorem mem_cycleArcs_finRange {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (u, v) ∈ cycleArcs (List.finRange n) ↔
      (u.1 + 1 = v.1 ∨ (u.1 = n - 1 ∧ v.1 = 0)) := by
  cases h : List.finRange n with
  | nil =>
    have := congrArg List.length h
    simp at this
    omega
  | cons a l =>
    have hlen : (a :: l).length = n := by rw [← h, List.length_finRange]
    have hget : ∀ (i : ℕ) (hi : i < (a :: l).length), ((a :: l)[i]'hi).1 = i := by
      intro i hi
      have h1 : (a :: l)[i]'hi = (List.finRange n)[i]'(by rw [h]; exact hi) := by simp [h]
      simp [h1, List.getElem_finRange]
    rw [cycleArcs_cons, List.mem_iff_getElem]
    have hziplen : ((a :: l).zip (l ++ [a])).length = n := by
      have hl : l.length + 1 = n := by simpa using hlen
      simp only [List.length_zip, List.length_append, List.length_cons]
      omega
    constructor
    · rintro ⟨i, hi, hpair⟩
      have hi' : i < n := hziplen ▸ hi
      have h1 : (a :: l)[i]'(by omega) = u := by
        simpa [List.getElem_zip] using congrArg Prod.fst hpair
      have h2 : (l ++ [a])[i]'(by simp at hi' hlen ⊢; omega) = v := by
        simpa [List.getElem_zip] using congrArg Prod.snd hpair
      have hu : u.1 = i := by rw [← h1, hget]
      by_cases hil : i < l.length
      · left
        have hv' : (a :: l)[i + 1]'(by simp at hlen ⊢; omega) = v := by
          rw [← h2, List.getElem_append_left hil]; rfl
        have hv : v.1 = i + 1 := by rw [← hv', hget]
        omega
      · right
        have hi_eq : i = l.length := by simp at hlen; omega
        have hv' : (a :: l)[0]'(by simp) = v := by
          rw [← h2]
          simp [hi_eq]
        have hv : v.1 = 0 := by rw [← hv', hget]
        simp at hlen
        omega
    · intro hor
      refine ⟨u.1, by rw [hziplen]; exact u.2, ?_⟩
      simp only [List.getElem_zip, Prod.mk.injEq]
      refine ⟨Fin.ext (hget u.1 (by omega)), ?_⟩
      rcases hor with hstep | ⟨hu, hv⟩
      · have hil : u.1 < l.length := by simp at hlen; omega
        rw [List.getElem_append_left hil]
        have h2 : ((a :: l)[u.1 + 1]'(by simp at hlen ⊢; omega)).1 = u.1 + 1 := hget _ _
        exact Fin.ext (by change ((a :: l)[u.1 + 1]'(by simp at hlen ⊢; omega)).1 = v.1; omega)
      · have hu_eq : u.1 = l.length := by simp at hlen; omega
        have h0 : ((a :: l)[0]'(by simp)).1 = 0 := hget 0 (by simp)
        apply Fin.ext
        simp only [hu_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        change ((a :: l)[0]'(by simp)).1 = v.1
        omega

/-- `flippedTour n` is obtained from `baseTour n` by reversing the single Hamiltonian cycle
`List.finRange n`. -/
theorem reversesCycle_baseTour_flippedTour {n : ℕ} (hn : 3 ≤ n) :
    ReversesCycle (baseTour n) (flippedTour n) := by
  refine reversesCycle_iff.mpr ⟨inferInstance, inferInstance, List.finRange n, ?_, ?_⟩
  · refine ⟨by simp; omega, List.nodup_finRange n, fun e he => ?_⟩
    have hmem := (mem_cycleArcs_finRange hn e.1 e.2).mp he
    simp only [baseTour]
    rcases hmem with h1 | h2
    · right; omega
    · left; exact h2
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      rw [List.mem_toFinset] at he
      rw [mem_arcFinset]
      have hmem := (mem_cycleArcs_finRange hn e.1 e.2).mp he
      simp only [baseTour]
      rcases hmem with h1 | h2
      · right; omega
      · left; exact h2
    · rw [disjoint_left]
      intro e he1 he2
      simp only [mem_sdiff, mem_arcFinset, List.mem_toFinset, mem_reverseArcs] at he1 he2
      have hrev := (mem_cycleArcs_finRange hn e.2 e.1).mp he2
      simp only [baseTour] at he1
      omega
    · ext ⟨u, v⟩
      simp only [mem_union, mem_sdiff, List.mem_toFinset, mem_reverseArcs, mem_arcFinset,
        mem_cycleArcs_finRange hn]
      simp only [baseTour, flippedTour]
      constructor <;> intro h <;> omega

/-- `baseTour n` and `flippedTour n` have the exact same directed cut profile on every vertex
subset `U ⊆ Fin n`. -/
theorem inCut_flippedTour_eq {n : ℕ} (hn : 3 ≤ n) :
    inCut (flippedTour n) = inCut (baseTour n) := by
  have heq := reversesCycle_skelIndegEquiv (baseTour_isTournament hn).loopless
    (reversesCycle_baseTour_flippedTour hn)
  funext U
  have hprof := congrFun (cutProfile_eq_of_skelIndegEquiv heq) U
  simpa [cutProfile_apply] using hprof.symm

/-- `fastSize (baseTour n) = 1` for every `n ≥ 3`. -/
theorem fastSize_baseTour {n : ℕ} (hn : 3 ≤ n) : fastSize (baseTour n) = 1 := by
  apply le_antisymm
  · let e0 : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
    have hF : IsFeedbackArcSet (baseTour n) {e0} := by
      refine ⟨?_, ?_⟩
      · intro e he
        rw [mem_singleton.mp he]
        simp [mem_arcFinset, baseTour, e0]
      · rw [isAcyclic_iff]
        have hinc : ∀ a b, (deleteArcs (baseTour n) {e0}).Adj a b → a.1 < b.1 := by
          intro a b hab
          rcases hab.1 with ⟨ha, hb⟩ | ⟨hlt, _⟩
          · exfalso
            exact hab.2 (mem_singleton.mpr (Prod.ext (Fin.ext ha) (Fin.ext hb)))
          · exact hlt
        have htrans : ∀ a b,
            Relation.TransGen (deleteArcs (baseTour n) {e0}).Adj a b → a.1 < b.1 := by
          intro a b hab
          induction hab with
          | single h => exact hinc _ _ h
          | tail _ hbc ih => exact ih.trans (hinc _ _ hbc)
        intro v hcyc
        exact lt_irrefl _ (htrans v v hcyc)
    exact (fastSize_le hF).trans (by simp)
  · obtain ⟨F, hF, hFcard⟩ := exists_fastSize_eq (baseTour n)
    rw [← hFcard]
    by_contra hlt
    have hF0 : F = ∅ := card_eq_zero.mp (by omega)
    subst hF0
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let vn : Fin n := ⟨n - 1, by omega⟩
    have h01 : (deleteArcs (baseTour n) ∅).Adj v0 v1 := by
      refine ⟨Or.inr ⟨by dsimp [v0, v1]; omega, by dsimp [v0, v1]; omega⟩, by simp⟩
    have h1n : (deleteArcs (baseTour n) ∅).Adj v1 vn := by
      refine ⟨Or.inr ⟨by dsimp [v1, vn]; omega, by dsimp [v1, vn]; omega⟩, by simp⟩
    have hn0 : (deleteArcs (baseTour n) ∅).Adj vn v0 := by
      refine ⟨Or.inl ⟨by dsimp [vn], by dsimp [v0]⟩, by simp⟩
    exact (isAcyclic_iff.mp hF.2) v0 (((Relation.TransGen.single h01).tail h1n).tail hn0)

/-- `flippedTour n` contains `(n - 1) / 2` pairwise arc-disjoint directed triangles, so
`(n - 1) / 2 ≤ fastSize (flippedTour n)` for every `n ≥ 3`. -/
theorem fastSize_flippedTour_ge {n : ℕ} (hn : 3 ≤ n) :
    (n - 1) / 2 ≤ fastSize (flippedTour n) := by
  obtain ⟨F, hF, hFcard⟩ := exists_fastSize_eq (flippedTour n)
  rw [← hFcard]
  let m := (n - 1) / 2
  let tri (t : Fin m) : Finset (Fin n × Fin n) :=
    {(⟨2 * t.1, by omega⟩, ⟨2 * t.1 + 2, by omega⟩),
     (⟨2 * t.1 + 2, by omega⟩, ⟨2 * t.1 + 1, by omega⟩),
     (⟨2 * t.1 + 1, by omega⟩, ⟨2 * t.1, by omega⟩)}
  -- Each triangle must intersect `F`.
  have hhit : ∀ t : Fin m, ∃ e ∈ tri t, e ∈ F := by
    intro t
    by_contra hnone
    push Not at hnone
    let a : Fin n := ⟨2 * t.1, by omega⟩
    let b : Fin n := ⟨2 * t.1 + 1, by omega⟩
    let c : Fin n := ⟨2 * t.1 + 2, by omega⟩
    have hac : (deleteArcs (flippedTour n) F).Adj a c := by
      refine ⟨?_, hnone (a, c) (by simp [tri, a, c])⟩
      simp only [flippedTour, a, c]
      by_cases h0 : 2 * t.1 = 0 ∧ 2 * t.1 + 2 = n - 1
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨by omega, h0⟩)
    have hcb : (deleteArcs (flippedTour n) F).Adj c b := by
      refine ⟨Or.inr (Or.inl (by dsimp [b, c])), hnone (c, b) (by simp [tri, b, c])⟩
    have hba : (deleteArcs (flippedTour n) F).Adj b a := by
      refine ⟨Or.inr (Or.inl (by dsimp [a, b])), hnone (b, a) (by simp [tri, a, b])⟩
    exact (isAcyclic_iff.mp hF.2) a (((Relation.TransGen.single hac).tail hcb).tail hba)
  -- The triangles are pairwise arc-disjoint.
  have hdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (tri t₁) (tri t₂) := by
    intro t₁ t₂ hne
    rw [disjoint_left]
    intro e he1 he2
    have hvne : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
    simp only [tri, mem_insert, mem_singleton] at he1 he2
    rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h <;>
      have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) h <;>
      have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) h <;>
      dsimp at h1 h2 <;> omega
  -- Pick one witness arc from `F ∩ tri t` per `t : Fin m`, giving an injection `Fin m ↪ F`.
  choose f hf_tri hf_F using hhit
  have hinj : Function.Injective f := by
    intro t₁ t₂ heq
    by_contra hne
    exact disjoint_left.mp (hdisj t₁ t₂ hne) (hf_tri t₁) (heq ▸ hf_tri t₂)
  calc m = (univ : Finset (Fin m)).card := by simp
    _ = (univ.image f).card := (card_image_of_injective _ hinj).symm
    _ ≤ F.card := card_le_card fun e he => by
        rcases mem_image.mp he with ⟨t, _, rfl⟩
        exact hf_F t

/-- **Proposition 5.2 (`prop:qrystrsep`, Deterministic Cut-Query Impossibility)**:
for every `n ≥ 3` and every `α < (n - 1) / 2`, no deterministic directed cut-query algorithm
(regardless of query complexity) can output a value in `[fastSize T, α * fastSize T]` on every
`n`-vertex tournament `T`. -/
theorem prop_qrystrsep_cutQuery_det {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : α < ((n - 1) / 2 : ℕ))
    (alg : FreeM (ValueQuery (Fin n) ℕ) ℝ) :
    ¬ (∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
        (fastSize T : ℝ) ≤ alg.eval (ValueQuery.oracleOf (inCut T)) ∧
        alg.eval (ValueQuery.oracleOf (inCut T)) ≤ α * (fastSize T : ℝ)) := by
  intro hall
  have h1 := hall (baseTour n) (baseTour_isTournament hn)
  have h2 := hall (flippedTour n) (flippedTour_isTournament hn)
  rw [inCut_flippedTour_eq hn] at h2
  rw [fastSize_baseTour hn] at h1
  have hge : (((n - 1) / 2 : ℕ) : ℝ) ≤ (fastSize (flippedTour n) : ℝ) :=
    Nat.cast_le.mpr (fastSize_flippedTour_ge hn)
  push_cast at h1
  linarith

/-- **Proposition 5.2 (`prop:qrystrsep`, Randomized Cut-Query Impossibility)**:
for every `n ≥ 3` and every `α < (n - 1) / 2`, no randomized directed cut-query algorithm
(regardless of query complexity) can approximate `fastSize` within factor `α` on all `n`-vertex
tournaments with error probability strictly less than `1 / 2` (in particular, `≤ 1 / 3`). -/
theorem prop_qrystrsep_cutQuery_rand {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : α < ((n - 1) / 2 : ℕ))
    (A : RandCutQueryAlg n ℝ) :
    ¬ (∀ (T : Digraph (Fin n)) [DecidableRel T.Adj], IsTournament T →
        (A.dist.toOuterMeasure
          {ω | ¬ ((fastSize T : ℝ) ≤ (A.runAlg ω).eval (ValueQuery.oracleOf (inCut T)) ∧
                  (A.runAlg ω).eval (ValueQuery.oracleOf (inCut T)) ≤ α * (fastSize T : ℝ))}).toReal
          < 1 / 2) := by
  intro hall
  have h1 := hall (baseTour n) (baseTour_isTournament hn)
  have h2 := hall (flippedTour n) (flippedTour_isTournament hn)
  rw [inCut_flippedTour_eq hn] at h2
  rw [fastSize_baseTour hn] at h1
  let E₁ : Set A.Coin :=
    {ω | ¬ ((1 : ℝ) ≤ (A.runAlg ω).eval (ValueQuery.oracleOf (inCut (baseTour n))) ∧
            (A.runAlg ω).eval (ValueQuery.oracleOf (inCut (baseTour n))) ≤ α * 1)}
  let E₂ : Set A.Coin :=
    {ω | ¬ ((fastSize (flippedTour n) : ℝ) ≤
              (A.runAlg ω).eval (ValueQuery.oracleOf (inCut (baseTour n))) ∧
            (A.runAlg ω).eval (ValueQuery.oracleOf (inCut (baseTour n))) ≤
              α * (fastSize (flippedTour n) : ℝ))}
  have hge : (((n - 1) / 2 : ℕ) : ℝ) ≤ (fastSize (flippedTour n) : ℝ) :=
    Nat.cast_le.mpr (fastSize_flippedTour_ge hn)
  have hcompl_sub : E₁ᶜ ⊆ E₂ := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, E₁, E₂] at hω ⊢
    intro h2ω
    linarith
  have hmono : (A.dist.toOuterMeasure E₁ᶜ).toReal ≤ (A.dist.toOuterMeasure E₂).toReal :=
    ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun ω hω => hcompl_sub hω.1)
  have hsum := Probability.PMF.toOuterMeasure_toReal_add_compl A.dist E₁
  have h1' : (A.dist.toOuterMeasure E₁).toReal < 1 / 2 := by simpa [E₁] using h1
  have h2' : (A.dist.toOuterMeasure E₂).toReal < 1 / 2 := by simpa [E₂] using h2
  linarith

end CutQueryImpossibility

attribute [nolint defsWithUnderscore] IsFeedbackArcSet PairIdx backwardEdges baseTour deleteArcs
  fastDetStreamAlg fastDistortion fastEdgeContrib fastSize fastSketchDim fastSketchSpaceBits
  fastStreamAlg flippedTour instDecidableRelBaseTour instDecidableRelFlippedTour ordVec tourVec

end Papers.arxiv_2607_15260
