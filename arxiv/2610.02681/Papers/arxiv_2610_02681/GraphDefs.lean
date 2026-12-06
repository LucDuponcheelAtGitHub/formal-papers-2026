module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v2), https://arxiv.org/abs/2610.02681v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Partition.Equipartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Edit Distances, Clique Partitions, and Pair Densities

This module formalizes the graph-theoretic definitions and foundational lemmas from Sections 1–3
of Leyou Xu and Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*
(`arXiv:2610.02681v2`), under standard Lean axioms:

* Labeled and isomorphism-invariant graph edit distances (`labeledEditDist`, `isoEditDist`),
  degree-difference stability (`sum_abs_degree_sub_le_two_mul_labeledEditDist`), and the
  $\varepsilon$-far / $\varepsilon$-close predicates (`IsEpsFarFrom`, `IsEpsCloseTo`,
  `IsEpsFarFromEveryTuran`) together with edge-count and parameter consequences.
* Induced $P_3$ subgraphs (`IsInducedP3`, `inducedP3Count`), unions of cliques
  (`IsUnionOfCliques`), balanced unions of cliques (`IsBalancedUnionOfCliques`), cluster edit
  distances (`clusterEditDist`, `balancedClusterEditDist`), and the complement bridge to Turán
  graphs (`exists_iso_turanGraph_of_isBalancedUnionOfCliques_compl`,
  `exists_turanGraph_isoEditDist_le_balancedClusterEditDist_compl`).
* Bipartite pair edge counts and densities (`pairEdgeCount`, `pairEdgeDensity`) and the
  $\delta$-empty, $\delta$-full, and $\delta$-exceptional pair classification (`IsDeltaEmpty`,
  `IsDeltaFull`, `IsDeltaExceptional`).
-/

public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2610_02681

variable {V W : Type*}

/-! ### 1. Labeled and Isomorphism Edit Distance -/

/-- Number of edge additions and deletions needed to turn a labeled graph `G` into `H` on the
same finite vertex type `V`, defined as `#(G.edgeFinset ∆ H.edgeFinset)`. -/
def labeledEditDist [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : ℕ :=
  #(G.edgeFinset ∆ H.edgeFinset)

/-- Definitional expansion of `labeledEditDist`. -/
theorem labeledEditDist_def [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    labeledEditDist G H = #(G.edgeFinset ∆ H.edgeFinset) := by
  rfl

/-- `labeledEditDist` is independent of the choice of `Fintype`, `DecidableEq`, and
`DecidableRel` instances. -/
theorem labeledEditDist_congr_decidable {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    (G H : SimpleGraph V) {hG₁ hG₂ : DecidableRel G.Adj} {hH₁ hH₂ : DecidableRel H.Adj} :
    @labeledEditDist V f₁ d₁ G H hG₁ hH₁ = @labeledEditDist V f₂ d₂ G H hG₂ hH₂ := by
  unfold labeledEditDist
  apply congrArg Finset.card
  ext e
  simp only [mem_symmDiff, SimpleGraph.mem_edgeFinset]

/-- Congruence for `labeledEditDist` across equal graphs with arbitrary `DecidableRel`
instances. -/
theorem labeledEditDist_congr [Fintype V] [DecidableEq V] {G₁ G₂ H₁ H₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hG : G₁ = G₂) (hH : H₁ = H₂) :
    labeledEditDist G₁ H₁ = labeledEditDist G₂ H₂ := by
  subst hG; subst hH
  exact labeledEditDist_congr_decidable G₁ H₁

/-- The labeled edit distance from a graph to itself is `0`. -/
@[simp]
theorem labeledEditDist_self [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : labeledEditDist G G = 0 := by
  simp [labeledEditDist]

/-- `labeledEditDist G H = 0` if and only if `G = H`. -/
@[simp]
theorem labeledEditDist_eq_zero_iff [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    labeledEditDist G H = 0 ↔ G = H := by
  rw [labeledEditDist, card_eq_zero, ← SimpleGraph.edgeFinset_inj]
  constructor
  · intro h
    ext e
    have he := Finset.eq_empty_iff_forall_notMem.mp h e
    simp only [mem_symmDiff] at he
    tauto
  · intro h
    rw [h]
    simp

/-- Symmetry of `labeledEditDist`. -/
theorem labeledEditDist_comm [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    labeledEditDist G H = labeledEditDist H G := by
  rw [labeledEditDist, labeledEditDist, symmDiff_comm]

/-- Triangle inequality for `labeledEditDist`. -/
theorem labeledEditDist_triangle [Fintype V] [DecidableEq V] (G H K : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj] :
    labeledEditDist G K ≤ labeledEditDist G H + labeledEditDist H K := by
  have hsub :
      G.edgeFinset ∆ K.edgeFinset ⊆
        (G.edgeFinset ∆ H.edgeFinset) ∪ (H.edgeFinset ∆ K.edgeFinset) := by
    intro e
    simp only [mem_symmDiff, mem_union]
    tauto
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Taking complements preserves the labeled edit distance. -/
@[simp]
theorem labeledEditDist_compl [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    labeledEditDist Gᶜ Hᶜ = labeledEditDist G H := by
  rw [labeledEditDist, labeledEditDist]
  apply congrArg Finset.card
  ext ⟨u, v⟩
  by_cases huv : u = v
  · subst huv
    simp [mem_symmDiff]
  · simp only [mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.compl_adj, huv, ne_eq, not_false_eq_true, true_and]
    tauto

/-- Symmetric-difference graph whose edges are the pairs on which `G` and `H` differ. -/
private def symmDiffGraph (G H : SimpleGraph V) : SimpleGraph V where
  Adj u v := (G.Adj u v ∧ ¬ H.Adj u v) ∨ (H.Adj u v ∧ ¬ G.Adj u v)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1.1.symm, fun h' ↦ h1.2 h'.symm⟩)
    (fun h1 ↦ Or.inr ⟨h1.1.symm, fun h' ↦ h1.2 h'.symm⟩)⟩
  loopless := ⟨fun v h ↦ h.elim (fun h1 ↦ G.loopless.irrefl v h1.1)
    (fun h1 ↦ H.loopless.irrefl v h1.1)⟩

private instance instDecidableRelSymmDiffGraph (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (symmDiffGraph G H).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((G.Adj u v ∧ ¬ H.Adj u v) ∨ (H.Adj u v ∧ ¬ G.Adj u v)))

private theorem edgeFinset_symmDiffGraph [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (symmDiffGraph G H).edgeFinset = G.edgeFinset ∆ H.edgeFinset := by
  ext ⟨u, v⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_symmDiff]
  rfl

private theorem neighborFinset_symmDiffGraph [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (v : V) :
    (symmDiffGraph G H).neighborFinset v = G.neighborFinset v ∆ H.neighborFinset v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, mem_symmDiff]
  rfl

private theorem abs_card_sub_le_card_symmDiff [DecidableEq V] (A B : Finset V) :
    |(#A : ℝ) - (#B : ℝ)| ≤ (#(A ∆ B) : ℝ) := by
  have hA : #A = #(A \ B) + #(A ∩ B) := (card_sdiff_add_card_inter A B).symm
  have hB : #B = #(B \ A) + #(A ∩ B) := by
    rw [inter_comm]
    exact (card_sdiff_add_card_inter B A).symm
  have hsymm : #(A ∆ B) = #(A \ B) + #(B \ A) := by
    rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have hA' : (#A : ℝ) = (#(A \ B) : ℝ) + (#(A ∩ B) : ℝ) := by exact_mod_cast hA
  have hB' : (#B : ℝ) = (#(B \ A) : ℝ) + (#(A ∩ B) : ℝ) := by exact_mod_cast hB
  have hsymm' : (#(A ∆ B) : ℝ) = (#(A \ B) : ℝ) + (#(B \ A) : ℝ) := by exact_mod_cast hsymm
  have hpos1 : (0 : ℝ) ≤ (#(A \ B) : ℝ) := Nat.cast_nonneg _
  have hpos2 : (0 : ℝ) ≤ (#(B \ A) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- Sum of absolute degree differences is at most twice the labeled edit distance. -/
theorem sum_abs_degree_sub_le_two_mul_labeledEditDist [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ∑ v : V, |(G.degree v : ℝ) - (H.degree v : ℝ)| ≤ 2 * (labeledEditDist G H : ℝ) := by
  calc
    ∑ v : V, |(G.degree v : ℝ) - (H.degree v : ℝ)|
        ≤ ∑ v : V, ((symmDiffGraph G H).degree v : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree,
            neighborFinset_symmDiffGraph]
          exact abs_card_sub_le_card_symmDiff _ _
    _ = ((∑ v : V, (symmDiffGraph G H).degree v : ℕ) : ℝ) := by simp
    _ = ((2 * #(symmDiffGraph G H).edgeFinset : ℕ) : ℝ) := by
          rw [(symmDiffGraph G H).sum_degrees_eq_twice_card_edges]
    _ = 2 * (labeledEditDist G H : ℝ) := by
          rw [edgeFinset_symmDiffGraph, ← labeledEditDist_def]
          push_cast
          ring

/-- Isomorphism-invariant edit distance $\mathrm{ed}(G, H)$ between graphs `G` and `H` of equal
order, defined as the minimum labeled edit distance between `G` and `H.comap e` over all
bijections `e : V ≃ W`. -/
noncomputable def isoEditDist [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) : ℕ := by
  classical
  exact (Finset.univ : Finset (V ≃ W)).inf'
    ⟨Fintype.equivOfCardEq hcard, Finset.mem_univ _⟩
    (fun e ↦ labeledEditDist G (H.comap e))

/-- Definitional expansion of `isoEditDist`. -/
theorem isoEditDist_def [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) :
    isoEditDist G H hcard =
      (@Finset.univ (V ≃ W)
        (@Equiv.instFintype V W (Classical.decEq V) (Classical.decEq W) _ _)).inf'
        ⟨Fintype.equivOfCardEq hcard,
          @Finset.mem_univ (V ≃ W)
            (@Equiv.instFintype V W (Classical.decEq V) (Classical.decEq W) _ _) _⟩
        (fun e ↦ @labeledEditDist V _ (Classical.decEq V) G (H.comap e)
          (Classical.decRel _) (Classical.decRel _)) := by
  unfold isoEditDist
  rfl

/-- For any bijection `e : V ≃ W`, `isoEditDist G H hcard` is at most
`labeledEditDist G (H.comap e)`. -/
theorem isoEditDist_le_labeledEditDist_comap [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hcard : Fintype.card V = Fintype.card W)
    (e : V ≃ W) [DecidableRel G.Adj] [DecidableRel (H.comap e).Adj] :
    isoEditDist G H hcard ≤ labeledEditDist G (H.comap e) := by
  let fVW : Fintype (V ≃ W) := @Equiv.instFintype V W (Classical.decEq V) (Classical.decEq W) _ _
  rw [isoEditDist_def]
  refine (Finset.inf'_le (s := @Finset.univ (V ≃ W) fVW)
    (f := fun e' : V ≃ W ↦ @labeledEditDist V _ (Classical.decEq V) G (H.comap e')
      (Classical.decRel _) (Classical.decRel _))
    (@Finset.mem_univ (V ≃ W) fVW e)).trans_eq ?_
  exact labeledEditDist_congr_decidable G (H.comap e)

/-- On the same vertex type, `isoEditDist G H rfl` is at most `labeledEditDist G H`. -/
theorem isoEditDist_le_labeledEditDist [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    isoEditDist G H rfl ≤ labeledEditDist G H := by
  have hcomap : H.comap (Equiv.refl V) = H := by ext u v; rfl
  exact (isoEditDist_le_labeledEditDist_comap G H rfl (Equiv.refl V)).trans_eq
    (labeledEditDist_congr rfl hcomap)

/-- There exists a bijection `e : V ≃ W` attaining `isoEditDist G H hcard`. -/
theorem exists_equiv_labeledEditDist_eq_isoEditDist [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcard : Fintype.card V = Fintype.card W) :
    ∃ e : V ≃ W, labeledEditDist G (H.comap e) = isoEditDist G H hcard := by
  let fVW : Fintype (V ≃ W) := @Equiv.instFintype V W (Classical.decEq V) (Classical.decEq W) _ _
  rw [isoEditDist_def]
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf'
    (s := @Finset.univ (V ≃ W) fVW)
    ⟨Fintype.equivOfCardEq hcard, @Finset.mem_univ (V ≃ W) fVW _⟩
    (fun e' : V ≃ W ↦ @labeledEditDist V _ (Classical.decEq V) G (H.comap e')
      (Classical.decRel _) (Classical.decRel _))
  exact ⟨e, (labeledEditDist_congr_decidable G (H.comap e)).trans he.symm⟩

/-- `Finset.inf'` representation of `isoEditDist` under arbitrary decidability instances. -/
theorem isoEditDist_eq_inf' [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcard : Fintype.card V = Fintype.card W) :
    isoEditDist G H hcard =
      (Finset.univ : Finset (V ≃ W)).inf'
        ⟨Fintype.equivOfCardEq hcard, Finset.mem_univ _⟩
        (fun e ↦ labeledEditDist G (H.comap e)) := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun e _ ↦ isoEditDist_le_labeledEditDist_comap G H hcard e
  · obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_isoEditDist G H hcard
    exact (Finset.inf'_le _ (Finset.mem_univ e)).trans_eq he

/-- `isoEditDist G H hcard = 0` if and only if `G` and `H` are isomorphic. -/
@[simp]
theorem isoEditDist_eq_zero_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {hcard : Fintype.card V = Fintype.card W} :
    isoEditDist G H hcard = 0 ↔ Nonempty (G ≃g H) := by
  classical
  constructor
  · intro h0
    obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_isoEditDist G H hcard
    rw [h0, labeledEditDist_eq_zero_iff] at he
    refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    have hadj : G.Adj u v ↔ (H.comap e).Adj u v := by rw [he]
    exact hadj.symm
  · rintro ⟨φ⟩
    have hcomap : H.comap φ.toEquiv = G := by
      ext u v
      exact φ.map_rel_iff
    have hle := isoEditDist_le_labeledEditDist_comap G H hcard φ.toEquiv
    have hzero : labeledEditDist G (H.comap φ.toEquiv) = 0 := by
      rw [labeledEditDist_eq_zero_iff, hcomap]
    omega

/-- Taking complements preserves `isoEditDist`. -/
@[simp]
theorem isoEditDist_compl [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) :
    isoEditDist Gᶜ Hᶜ hcard = isoEditDist G H hcard := by
  classical
  apply le_antisymm
  · obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_isoEditDist G H hcard
    have hcomap : Hᶜ.comap e = (H.comap e)ᶜ := by
      ext u v
      simp [SimpleGraph.compl_adj, e.injective.ne_iff]
    calc
      isoEditDist Gᶜ Hᶜ hcard ≤ labeledEditDist Gᶜ (Hᶜ.comap e) :=
        isoEditDist_le_labeledEditDist_comap Gᶜ Hᶜ hcard e
      _ = labeledEditDist Gᶜ (H.comap e)ᶜ := labeledEditDist_congr rfl hcomap
      _ = labeledEditDist G (H.comap e) := labeledEditDist_compl G (H.comap e)
      _ = isoEditDist G H hcard := he
  · obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_isoEditDist Gᶜ Hᶜ hcard
    have hcomap : Hᶜ.comap e = (H.comap e)ᶜ := by
      ext u v
      simp [SimpleGraph.compl_adj, e.injective.ne_iff]
    calc
      isoEditDist G H hcard ≤ labeledEditDist G (H.comap e) :=
        isoEditDist_le_labeledEditDist_comap G H hcard e
      _ = labeledEditDist Gᶜ (H.comap e)ᶜ := (labeledEditDist_compl G (H.comap e)).symm
      _ = labeledEditDist Gᶜ (Hᶜ.comap e) := labeledEditDist_congr rfl hcomap.symm
      _ = isoEditDist Gᶜ Hᶜ hcard := he

/-- Isomorphism edit distance to the empty graph `⊥` equals `#G.edgeFinset`. -/
theorem isoEditDist_bot_right [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = Fintype.card W) :
    isoEditDist G (⊥ : SimpleGraph W) hcard = #G.edgeFinset := by
  classical
  have hbot : ∀ e : V ≃ W, labeledEditDist G ((⊥ : SimpleGraph W).comap e) = #G.edgeFinset := by
    intro e
    have hcomap : (⊥ : SimpleGraph W).comap e = (⊥ : SimpleGraph V) := by ext u v; simp
    rw [labeledEditDist_congr rfl hcomap, labeledEditDist_def]
    apply congrArg Finset.card
    ext x
    simp [mem_symmDiff]
  apply le_antisymm
  · calc
      isoEditDist G (⊥ : SimpleGraph W) hcard
          ≤ labeledEditDist G ((⊥ : SimpleGraph W).comap (Fintype.equivOfCardEq hcard)) :=
        isoEditDist_le_labeledEditDist_comap G ⊥ hcard _
      _ = #G.edgeFinset := hbot _
  · obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_isoEditDist G (⊥ : SimpleGraph W) hcard
    rw [← he, hbot e]

/-- Isomorphism edit distance to the complete graph `⊤` equals
`(Fintype.card V).choose 2 - #G.edgeFinset`. -/
theorem isoEditDist_top_right [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = Fintype.card W) :
    isoEditDist G (⊤ : SimpleGraph W) hcard = (Fintype.card V).choose 2 - #G.edgeFinset := by
  classical
  rw [← isoEditDist_compl, compl_top, isoEditDist_bot_right]
  have hsdiff : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
    ext ⟨u, v⟩
    by_cases huv : u = v <;> simp [huv]
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    rcases e with ⟨u, v⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
    exact he.ne
  rw [hsdiff, card_sdiff, inter_eq_left.mpr hsub,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- `G` is $\varepsilon$-far from `H` if $\mathrm{ed}(G, H) \ge \varepsilon |V|^2$. -/
def IsEpsFarFrom [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) (ε : ℝ) : Prop :=
  ε * (Fintype.card V : ℝ) ^ 2 ≤ (isoEditDist G H hcard : ℝ)

/-- Definitional expansion of `IsEpsFarFrom`. -/
theorem isEpsFarFrom_def [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) (ε : ℝ) :
    IsEpsFarFrom G H hcard ε ↔ ε * (Fintype.card V : ℝ) ^ 2 ≤ (isoEditDist G H hcard : ℝ) :=
  Iff.rfl

/-- Equivalence form of `IsEpsFarFrom`. -/
theorem isEpsFarFrom_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {hcard : Fintype.card V = Fintype.card W} {ε : ℝ} :
    IsEpsFarFrom G H hcard ε ↔ ε * (Fintype.card V : ℝ) ^ 2 ≤ (isoEditDist G H hcard : ℝ) :=
  Iff.rfl

/-- `G` is $\varepsilon$-close to `H` if $\mathrm{ed}(G, H) < \varepsilon |V|^2$. -/
def IsEpsCloseTo [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) (ε : ℝ) : Prop :=
  (isoEditDist G H hcard : ℝ) < ε * (Fintype.card V : ℝ) ^ 2

/-- Definitional expansion of `IsEpsCloseTo`. -/
theorem isEpsCloseTo_def [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) (ε : ℝ) :
    IsEpsCloseTo G H hcard ε ↔ (isoEditDist G H hcard : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 :=
  Iff.rfl

/-- Equivalence form of `IsEpsCloseTo`. -/
theorem isEpsCloseTo_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {hcard : Fintype.card V = Fintype.card W} {ε : ℝ} :
    IsEpsCloseTo G H hcard ε ↔ (isoEditDist G H hcard : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 :=
  Iff.rfl

/-- `G` is $\varepsilon$-close to `H` if and only if `G` is not $\varepsilon$-far from `H`. -/
theorem isEpsCloseTo_iff_not_isEpsFarFrom [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {hcard : Fintype.card V = Fintype.card W} {ε : ℝ} :
    IsEpsCloseTo G H hcard ε ↔ ¬ IsEpsFarFrom G H hcard ε := by
  rw [isEpsCloseTo_iff, isEpsFarFrom_iff, not_le]

/-- `G` is $\varepsilon$-far from every Turán graph if it is $\varepsilon$-far from
`SimpleGraph.turanGraph (Fintype.card V) r` for every `1 ≤ r ≤ Fintype.card V`. -/
def IsEpsFarFromEveryTuran [Fintype V] (G : SimpleGraph V) (ε : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card V →
    IsEpsFarFrom G (SimpleGraph.turanGraph (Fintype.card V) r)
      (Fintype.card_fin (Fintype.card V)).symm ε

/-- Definitional expansion of `IsEpsFarFromEveryTuran`. -/
theorem isEpsFarFromEveryTuran_def [Fintype V] (G : SimpleGraph V) (ε : ℝ) :
    IsEpsFarFromEveryTuran G ε ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card V →
        IsEpsFarFrom G (SimpleGraph.turanGraph (Fintype.card V) r)
          (Fintype.card_fin (Fintype.card V)).symm ε :=
  Iff.rfl

/-- Equivalence form of `IsEpsFarFromEveryTuran`. -/
theorem isEpsFarFromEveryTuran_iff [Fintype V] {G : SimpleGraph V} {ε : ℝ} :
    IsEpsFarFromEveryTuran G ε ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card V →
        IsEpsFarFrom G (SimpleGraph.turanGraph (Fintype.card V) r)
          (Fintype.card_fin (Fintype.card V)).symm ε :=
  Iff.rfl

/-- Comparing with $T_1(n) = \bot$ shows `#G.edgeFinset ≥ ε * n^2`. -/
theorem eps_mul_sq_le_card_edgeFinset_of_isEpsFarFromEveryTuran [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} (hfar : IsEpsFarFromEveryTuran G ε) :
    ε * (Fintype.card V : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) := by
  have h1 := hfar 1 le_rfl Fintype.card_pos
  rw [isEpsFarFrom_iff] at h1
  have hbot : SimpleGraph.turanGraph (Fintype.card V) 1 = ⊥ := SimpleGraph.turanGraph_one
  rw [hbot, isoEditDist_bot_right] at h1
  exact h1

/-- Comparing with $T_n(n) = \top$ shows `n.choose 2 - #G.edgeFinset ≥ ε * n^2`. -/
theorem eps_mul_sq_le_choose_two_sub_card_edgeFinset_of_isEpsFarFromEveryTuran
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    (hfar : IsEpsFarFromEveryTuran G ε) :
    ε * (Fintype.card V : ℝ) ^ 2 ≤ ((Fintype.card V).choose 2 : ℝ) - (#G.edgeFinset : ℝ) := by
  have hn := hfar (Fintype.card V) Fintype.card_pos le_rfl
  rw [isEpsFarFrom_iff] at hn
  have htop : SimpleGraph.turanGraph (Fintype.card V) (Fintype.card V) = ⊤ :=
    SimpleGraph.turanGraph_eq_top.mpr (Or.inr le_rfl)
  rw [htop, isoEditDist_top_right] at hn
  have hle : #G.edgeFinset ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
  rwa [Nat.cast_sub hle] at hn

/-- Any nonempty graph that is $\varepsilon$-far from every Turán graph with $\varepsilon > 0$ has
at least one edge. -/
theorem card_edgeFinset_pos_of_isEpsFarFromEveryTuran [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    (hfar : IsEpsFarFromEveryTuran G ε) :
    0 < #G.edgeFinset := by
  have hle := eps_mul_sq_le_card_edgeFinset_of_isEpsFarFromEveryTuran hfar
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < (#G.edgeFinset : ℝ) := lt_of_lt_of_le (by positivity) hle
  exact Nat.cast_pos.mp hpos

/-- Any nonempty graph that is $\varepsilon$-far from every Turán graph with $\varepsilon > 0$ is
not complete (`#G.edgeFinset < (Fintype.card V).choose 2`). -/
theorem card_edgeFinset_lt_choose_two_of_isEpsFarFromEveryTuran [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    (hfar : IsEpsFarFromEveryTuran G ε) :
    #G.edgeFinset < (Fintype.card V).choose 2 := by
  have hle := eps_mul_sq_le_choose_two_sub_card_edgeFinset_of_isEpsFarFromEveryTuran hfar
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) - (#G.edgeFinset : ℝ) :=
    lt_of_lt_of_le (by positivity) hle
  have hlt : (#G.edgeFinset : ℝ) < ((Fintype.card V).choose 2 : ℝ) := sub_pos.mp hpos
  exact Nat.cast_lt.mp hlt

/-- If a nonempty graph is $\varepsilon$-far from every Turán graph, then
$\varepsilon < 1 / 4$. -/
theorem eps_lt_one_fourth_of_isEpsFarFromEveryTuran [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {ε : ℝ} (hfar : IsEpsFarFromEveryTuran G ε) :
    ε < 1 / 4 := by
  classical
  have h1 := eps_mul_sq_le_card_edgeFinset_of_isEpsFarFromEveryTuran hfar
  have h2 := eps_mul_sq_le_choose_two_sub_card_edgeFinset_of_isEpsFarFromEveryTuran hfar
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have hchoose_nat : 2 * (Fintype.card V).choose 2 < Fintype.card V ^ 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) ≤
        Fintype.card V * (Fintype.card V - 1) := Nat.mul_div_le _ 2
    have hlt : Fintype.card V * (Fintype.card V - 1) < Fintype.card V ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hn_pos Nat.one_pos) hn_pos
    exact lt_of_le_of_lt hdiv hlt
  have hchoose : 2 * ((Fintype.card V).choose 2 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hchoose_nat
  have hsq : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    positivity
  nlinarith

/-- If a nonempty graph is $\varepsilon$-far from every Turán graph and $\varepsilon > 0$, then
`3 ≤ Fintype.card V`. -/
theorem three_le_card_of_isEpsFarFromEveryTuran [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {ε : ℝ} (hε : 0 < ε) (hfar : IsEpsFarFromEveryTuran G ε) :
    3 ≤ Fintype.card V := by
  classical
  have hpos := card_edgeFinset_pos_of_isEpsFarFromEveryTuran hε hfar
  have hlt := card_edgeFinset_lt_choose_two_of_isEpsFarFromEveryTuran hε hfar
  have h2 : 2 ≤ (Fintype.card V).choose 2 := by omega
  by_contra! hlt3
  interval_cases hcard : Fintype.card V <;> simp_all

/-! ### 2. Induced $P_3$, Unions of Cliques, and Balanced Unions of Cliques -/

/-- A 3-element vertex subset `U` induces a path $P_3$ in `G`. -/
def IsInducedP3 (G : SimpleGraph V) (U : Finset V) : Prop :=
  #U = 3 ∧ Nonempty (G.induce (U : Set V) ≃g SimpleGraph.pathGraph 3)

/-- Definitional expansion of `IsInducedP3`. -/
theorem isInducedP3_def (G : SimpleGraph V) (U : Finset V) :
    IsInducedP3 G U ↔ #U = 3 ∧ Nonempty (G.induce (U : Set V) ≃g SimpleGraph.pathGraph 3) :=
  Iff.rfl

/-- Explicit vertex-triple characterization of an induced $P_3$. -/
theorem isInducedP3_iff [DecidableEq V] {G : SimpleGraph V} {U : Finset V} :
    IsInducedP3 G U ↔
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ U = {u, v, w} ∧
        G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  constructor
  · rintro ⟨_, ⟨φ⟩⟩
    let e := φ.symm
    refine ⟨(e 0).1, (e 1).1, (e 2).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      exact (show (0 : Fin 3) ≠ 1 by decide) (e.injective (Subtype.ext h))
    · intro h
      exact (show (1 : Fin 3) ≠ 2 by decide) (e.injective (Subtype.ext h))
    · intro h
      exact (show (0 : Fin 3) ≠ 2 by decide) (e.injective (Subtype.ext h))
    · ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := e.toEquiv.surjective ⟨x, hx⟩
        have hxi : (e i).1 = x := congrArg Subtype.val hi
        fin_cases i
        · exact Or.inl hxi.symm
        · exact Or.inr (Or.inl hxi.symm)
        · exact Or.inr (Or.inr hxi.symm)
      · rintro (rfl | rfl | rfl)
        · exact (e 0).2
        · exact (e 1).2
        · exact (e 2).2
    · exact e.map_rel_iff.mpr (by decide)
    · exact e.map_rel_iff.mpr (by decide)
    · intro hadj
      have h02 : (SimpleGraph.pathGraph 3).Adj 0 2 := e.map_rel_iff.mp hadj
      revert h02
      decide
  · rintro ⟨u, v, w, huv, hvw, huw, rfl, hadj_uv, hadj_vw, hnadj_uw⟩
    have hu : u ∈ ({u, v, w} : Finset V) := by simp
    have hv : v ∈ ({u, v, w} : Finset V) := by simp
    have hw : w ∈ ({u, v, w} : Finset V) := by simp
    have hcard : #({u, v, w} : Finset V) = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hvw]
      · simp [huv, huw]
    refine ⟨hcard, ?_⟩
    let f : Fin 3 → (({u, v, w} : Finset V) : Set V)
      | 0 => ⟨u, hu⟩
      | 1 => ⟨v, hv⟩
      | 2 => ⟨w, hw⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm huv, Ne.symm hvw, Ne.symm huw]
      · simp only [mem_coe, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    let eqv := Equiv.ofBijective f hbij
    have iso : SimpleGraph.pathGraph 3 ≃g G.induce (({u, v, w} : Finset V) : Set V) :=
      { eqv with
        map_rel_iff' := by
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [eqv, f, SimpleGraph.pathGraph_adj, hadj_uv, hadj_uv.symm, hadj_vw, hadj_vw.symm,
              hnadj_uw, show ¬ G.Adj w u from fun h ↦ hnadj_uw h.symm] }
    exact ⟨iso.symm⟩

/-- Number $p_3(G)$ of 3-vertex subsets inducing a $P_3$ in `G`. -/
noncomputable def inducedP3Count [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact #(Finset.univ.filter (IsInducedP3 G))

/-- Definitional expansion of `inducedP3Count`. -/
theorem inducedP3Count_def [Fintype V] (G : SimpleGraph V) :
    inducedP3Count G =
      let _ := Classical.decPred (IsInducedP3 G)
      #(Finset.univ.filter (IsInducedP3 G)) := by
  unfold inducedP3Count
  rfl

/-- Graph isomorphisms preserve `IsInducedP3` under vertex-set transport. -/
theorem Iso.isInducedP3_map {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (U : Finset V) :
    IsInducedP3 H (U.map φ.toEquiv.toEmbedding) ↔ IsInducedP3 G U := by
  rw [isInducedP3_def, isInducedP3_def, card_map, and_congr_right_iff]
  intro _
  let ψEquiv : (U : Set V) ≃ ((U.map φ.toEquiv.toEmbedding : Finset W) : Set W) :=
    { toFun := fun x ↦ ⟨φ x.1, mem_coe.mpr (mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        ⟨φ.symm y.1, by
          rcases mem_map.mp (mem_coe.mp y.2) with ⟨x, hx, hxy⟩
          have hx' : φ.symm y.1 = x := by
            rw [← hxy]
            exact φ.symm_apply_apply x
          rwa [hx']⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  let ψ : G.induce (U : Set V) ≃g H.induce ((U.map φ.toEquiv.toEmbedding : Finset W) : Set W) :=
    { ψEquiv with
      map_rel_iff' := fun {a b} ↦ φ.map_rel_iff }
  exact ⟨fun ⟨η⟩ ↦ ⟨ψ.trans η⟩, fun ⟨η⟩ ↦ ⟨ψ.symm.trans η⟩⟩

/-- Isomorphic finite graphs have the same induced $P_3$ count. -/
theorem Iso.inducedP3Count_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : inducedP3Count G = inducedP3Count H := by
  classical
  rw [inducedP3Count_def, inducedP3Count_def]
  refine Finset.card_bij (fun U _ ↦ U.map φ.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro U hU
    simp only [mem_filter, mem_univ, true_and] at hU ⊢
    exact (Iso.isInducedP3_map φ U).mpr hU
  · intro U₁ _ U₂ _ hmap
    exact map_injective φ.toEquiv.toEmbedding hmap
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    refine ⟨T.map φ.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact (Iso.isInducedP3_map φ.symm T).mpr hT
    · ext w
      simp only [mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, ⟨w', hw', rfl⟩, rfl⟩
        simpa using hw'
      · intro hw
        exact ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩

/-- Monotonicity of `inducedP3Count` under passing to an induced subgraph `G.induce S`. -/
theorem inducedP3Count_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype S] :
    inducedP3Count (G.induce S) ≤ inducedP3Count G := by
  classical
  rw [inducedP3Count_def, inducedP3Count_def]
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.card_le_card_of_injOn (fun U ↦ U.map emb) ?_ ?_
  · intro U hU
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hU ⊢
    rcases hU with ⟨hcard, ⟨φ⟩⟩
    refine ⟨by rw [card_map, hcard], ?_⟩
    let g : ↥(U : Set S) → ↥((U.map emb : Finset V) : Set V) :=
      fun y ↦ ⟨y.1.1, mem_coe.mpr (mem_map.mpr ⟨y.1, y.2, rfl⟩)⟩
    have hg : Function.Bijective g :=
      ⟨fun a b h ↦ by
          have hval : (g a).1 = (g b).1 := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext hval),
        fun x ↦ by
          rcases mem_map.mp (mem_coe.mp x.2) with ⟨y, hy, hyx⟩
          exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩⟩
    let ψ : (G.induce S).induce (U : Set S) ≃g G.induce ((U.map emb : Finset V) : Set V) :=
      { Equiv.ofBijective g hg with map_rel_iff' := Iff.rfl }
    exact ⟨ψ.symm.trans φ⟩
  · intro U₁ _ U₂ _ hmap
    exact map_injective emb hmap

/-- `G` is a union of cliques if adjacency is transitive on distinct vertices. -/
def IsUnionOfCliques (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

/-- Definitional expansion of `IsUnionOfCliques`. -/
theorem isUnionOfCliques_def (G : SimpleGraph V) :
    IsUnionOfCliques G ↔ ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w :=
  Iff.rfl

/-- Equivalence form of `IsUnionOfCliques`. -/
theorem isUnionOfCliques_iff {G : SimpleGraph V} :
    IsUnionOfCliques G ↔ ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w :=
  Iff.rfl

/-- The empty graph `⊥` is a union of cliques. -/
@[simp]
theorem isUnionOfCliques_bot : IsUnionOfCliques (⊥ : SimpleGraph V) := by
  intro u v w huv
  exact False.elim huv

/-- The complete graph `⊤` is a union of cliques. -/
@[simp]
theorem isUnionOfCliques_top : IsUnionOfCliques (⊤ : SimpleGraph V) := by
  intro u v w _ _ huw
  exact huw

/-- Isomorphism invariance of `IsUnionOfCliques`. -/
theorem Iso.isUnionOfCliques_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsUnionOfCliques G ↔ IsUnionOfCliques H := by
  constructor
  · intro hG u v w huv hvw huw
    have huv' : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    have hvw' : G.Adj (e.symm v) (e.symm w) := e.symm.map_rel_iff.mpr hvw
    have huw' : e.symm u ≠ e.symm w := fun h ↦ huw (e.symm.injective h)
    have hadj := e.map_rel_iff.mpr (hG huv' hvw' huw')
    simpa using hadj
  · intro hH u v w huv hvw huw
    have huv' : H.Adj (e u) (e v) := e.map_rel_iff.mpr huv
    have hvw' : H.Adj (e v) (e w) := e.map_rel_iff.mpr hvw
    have huw' : e u ≠ e w := fun h ↦ huw (e.injective h)
    exact e.map_rel_iff.mp (hH huv' hvw' huw')

/-- `G` is a union of cliques if and only if every pair of distinct vertices in the same connected
component is adjacent. -/
theorem isUnionOfCliques_iff_connectedComponent {G : SimpleGraph V} :
    IsUnionOfCliques G ↔ ∀ ⦃u v : V⦄, G.Reachable u v → u ≠ v → G.Adj u v := by
  constructor
  · intro hG u v hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil =>
      intro hne
      exact False.elim (hne rfl)
    | @cons a b c hadj p ih =>
      intro hne
      by_cases hbc : b = c
      · subst hbc
        exact hadj
      · exact hG hadj (ih hbc) hne
  · intro hreach u v w huv hvw huw
    exact hreach (huv.reachable.trans hvw.reachable) huw

/-- In a union of cliques, `G.degree v + 1` equals the cardinality of the connected component of
`v`. -/
theorem IsUnionOfCliques.degree_add_one_eq_card_supp [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUnionOfCliques G) (v : V) :
    G.degree v + 1 = Nat.card (G.connectedComponentMk v).supp := by
  classical
  have hreach := isUnionOfCliques_iff_connectedComponent.mp hG
  have hsupp : (G.connectedComponentMk v).supp.toFinset = insert v (G.neighborFinset v) := by
    ext w
    simp only [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, mem_insert, SimpleGraph.mem_neighborFinset]
    by_cases hwv : w = v
    · subst hwv
      simp
    · refine ⟨fun hr ↦ Or.inr (hreach hr.symm (Ne.symm hwv)), fun h ↦ ?_⟩
      rcases h with rfl | hadj
      · exact False.elim (hwv rfl)
      · exact hadj.symm.reachable
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', hsupp,
    card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- In a union of cliques, the degree of `v` is one less than the cardinality of its connected
component. -/
theorem IsUnionOfCliques.degree_eq_card_supp_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUnionOfCliques G) (v : V) :
    G.degree v = Nat.card (G.connectedComponentMk v).supp - 1 := by
  have h := hG.degree_add_one_eq_card_supp v
  omega

/-- A finite graph is a union of cliques if and only if $p_3(G) = 0$. -/
theorem isUnionOfCliques_iff_inducedP3Count_eq_zero [Fintype V] (G : SimpleGraph V) :
    IsUnionOfCliques G ↔ inducedP3Count G = 0 := by
  classical
  rw [inducedP3Count_def, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro hG U _ hP3
    rw [isInducedP3_iff] at hP3
    rcases hP3 with ⟨u, v, w, _, _, huw, _, hadj_uv, hadj_vw, hnadj_uw⟩
    exact hnadj_uw (hG hadj_uv hadj_vw huw)
  · intro hno u v w hadj_uv hadj_vw huw
    by_contra hnadj_uw
    have hp3 : IsInducedP3 G {u, v, w} := by
      rw [isInducedP3_iff]
      exact ⟨u, v, w, hadj_uv.ne, hadj_vw.ne, huw, rfl, hadj_uv, hadj_vw, hnadj_uw⟩
    exact hno (mem_univ _) hp3

/-- A graph `G` is a balanced union of cliques if it is a union of cliques whose connected
components have cardinalities differing by at most `1`. -/
def IsBalancedUnionOfCliques (G : SimpleGraph V) : Prop :=
  IsUnionOfCliques G ∧
    ∀ C₁ C₂ : G.ConnectedComponent, |(Nat.card C₁.supp : ℤ) - (Nat.card C₂.supp : ℤ)| ≤ 1

/-- Definitional expansion of `IsBalancedUnionOfCliques`. -/
theorem isBalancedUnionOfCliques_def (G : SimpleGraph V) :
    IsBalancedUnionOfCliques G ↔
      IsUnionOfCliques G ∧
        ∀ C₁ C₂ : G.ConnectedComponent,
          |(Nat.card C₁.supp : ℤ) - (Nat.card C₂.supp : ℤ)| ≤ 1 :=
  Iff.rfl

/-- Equivalence form of `IsBalancedUnionOfCliques`. -/
theorem isBalancedUnionOfCliques_iff {G : SimpleGraph V} :
    IsBalancedUnionOfCliques G ↔
      IsUnionOfCliques G ∧
        ∀ C₁ C₂ : G.ConnectedComponent,
          |(Nat.card C₁.supp : ℤ) - (Nat.card C₂.supp : ℤ)| ≤ 1 :=
  Iff.rfl

/-- The empty graph `⊥` is a balanced union of cliques (all components have size `1`). -/
@[simp]
theorem isBalancedUnionOfCliques_bot : IsBalancedUnionOfCliques (⊥ : SimpleGraph V) := by
  refine ⟨isUnionOfCliques_bot, fun C₁ C₂ ↦ ?_⟩
  induction C₁ using SimpleGraph.ConnectedComponent.ind with | h u =>
  induction C₂ using SimpleGraph.ConnectedComponent.ind with | h v =>
  have hsupp : ∀ x : V, ((⊥ : SimpleGraph V).connectedComponentMk x).supp = {x} := by
    intro x
    ext y
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  rw [hsupp u, hsupp v]
  simp

/-- The complete graph `⊤` is a balanced union of cliques (at most one connected component). -/
@[simp]
theorem isBalancedUnionOfCliques_top : IsBalancedUnionOfCliques (⊤ : SimpleGraph V) := by
  refine ⟨isUnionOfCliques_top, fun C₁ C₂ ↦ ?_⟩
  induction C₁ using SimpleGraph.ConnectedComponent.ind with | h u =>
  induction C₂ using SimpleGraph.ConnectedComponent.ind with | h v =>
  have hcc : (⊤ : SimpleGraph V).connectedComponentMk u =
      (⊤ : SimpleGraph V).connectedComponentMk v := by
    rw [SimpleGraph.ConnectedComponent.eq]
    by_cases huv : u = v
    · subst huv; rfl
    · exact SimpleGraph.Adj.reachable huv
  rw [hcc]
  simp

/-- The complement of a balanced union of cliques on a nonempty finite vertex set `V` is
isomorphic to `SimpleGraph.turanGraph (Fintype.card V) r` for some `1 ≤ r ≤ Fintype.card V`. -/
theorem exists_iso_turanGraph_of_isBalancedUnionOfCliques_compl [Fintype V] [Nonempty V]
    {H : SimpleGraph V} (hH : IsBalancedUnionOfCliques H) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card V ∧
      Nonempty (Hᶜ ≃g SimpleGraph.turanGraph (Fintype.card V) r) := by
  classical
  let s : Setoid V :=
    ⟨H.Reachable, ⟨SimpleGraph.Reachable.refl, SimpleGraph.Reachable.symm,
      SimpleGraph.Reachable.trans⟩⟩
  let P : Finpartition (Finset.univ : Finset V) := Finpartition.ofSetoid s
  have hnotadj : ∀ u v : V, ¬ Hᶜ.Adj u v ↔ P.part u = P.part v := by
    intro u v
    have hpart : P.part u = P.part v ↔ H.Reachable u v := by
      change P.part u = P.part v ↔ s.r u v
      rw [← Finpartition.mem_part_ofSetoid_iff_rel]
      rw [P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u), eq_comm]
    rw [hpart]
    by_cases huv : u = v
    · subst huv
      simp
    · simp only [SimpleGraph.compl_adj, huv, ne_eq, not_false_eq_true, true_and, not_not]
      exact ⟨fun hadj ↦ hadj.reachable,
        fun hr ↦ isUnionOfCliques_iff_connectedComponent.mp hH.1 hr huv⟩
  have hcard_part : ∀ u : V, #(P.part u) = Nat.card (H.connectedComponentMk u).supp := by
    intro u
    have hset : (P.part u : Set V) = (H.connectedComponentMk u).supp := by
      ext x
      simp only [mem_coe, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq]
      change x ∈ (Finpartition.ofSetoid s).part u ↔ H.Reachable x u
      rw [Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
    rw [Nat.card_coe_set_eq, ← hset, Set.ncard_coe_finset]
  have hEqui : P.IsEquipartition := by
    intro A B hA hB
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hA
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hB
    have hAu : P.part u = A := P.part_eq_of_mem hA hu
    have hBv : P.part v = B := P.part_eq_of_mem hB hv
    rw [← hAu, ← hBv, hcard_part u, hcard_part v]
    have hbal := hH.2 (H.connectedComponentMk v) (H.connectedComponentMk u)
    rw [abs_le] at hbal
    omega
  have hr_pos : 1 ≤ #P.parts := by
    by_contra! h0
    have hz : #P.parts = 0 := by omega
    have hemp : P.parts = ∅ := card_eq_zero.mp hz
    have hsup := P.sup_parts
    rw [hemp, sup_empty, Finset.bot_eq_empty] at hsup
    exact Finset.univ_nonempty.ne_empty hsup.symm
  have hr_le : #P.parts ≤ Fintype.card V := by
    simpa using P.card_parts_le_card
  obtain ⟨zm, zp⟩ := hEqui.exists_partPreservingEquiv
  let eqv : V ≃ Fin (Fintype.card V) :=
    ((Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans zm).trans (finCongr Finset.card_univ)
  refine ⟨#P.parts, hr_pos, hr_le, ⟨{ eqv with map_rel_iff' := ?_ }⟩⟩
  intro u v
  rw [SimpleGraph.turanGraph_adj, ← not_iff_not, not_ne_iff, hnotadj u v]
  exact (zp ⟨u, mem_univ u⟩ ⟨v, mem_univ v⟩).symm

/-- Minimum number $\mathrm{ed}_c(G)$ of edge additions and deletions needed to turn `G` into a
union of cliques. -/
noncomputable def clusterEditDist [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ H : SimpleGraph V, IsUnionOfCliques H ∧ labeledEditDist G H = k}

/-- Definitional expansion of `clusterEditDist`. -/
theorem clusterEditDist_def [Fintype V] (G : SimpleGraph V) :
    clusterEditDist G =
      let _ := Classical.decEq V
      sInf {k : ℕ | ∃ H : SimpleGraph V, IsUnionOfCliques H ∧
        @labeledEditDist V _ _ G H (Classical.decRel _) (Classical.decRel _) = k} := by
  unfold clusterEditDist
  rfl

/-- For any union of cliques `H`, `clusterEditDist G ≤ labeledEditDist G H`. -/
theorem clusterEditDist_le_of_isUnionOfCliques [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsUnionOfCliques H) :
    clusterEditDist G ≤ labeledEditDist G H := by
  rw [clusterEditDist_def]
  refine Nat.sInf_le ⟨H, hH, ?_⟩
  exact (labeledEditDist_congr_decidable G H).symm

/-- Attainment of `clusterEditDist G` by a union of cliques on `V`. -/
theorem exists_isUnionOfCliques_labeledEditDist_eq_clusterEditDist [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      IsUnionOfCliques H ∧ labeledEditDist G H = clusterEditDist G := by
  have hne : ({k : ℕ | ∃ H : SimpleGraph V, IsUnionOfCliques H ∧
      @labeledEditDist V _ (Classical.decEq V) G H
        (Classical.decRel _) (Classical.decRel _) = k}).Nonempty :=
    ⟨_, ⊥, isUnionOfCliques_bot, rfl⟩
  obtain ⟨H, hH, hed⟩ := Nat.sInf_mem hne
  refine ⟨H, Classical.decRel H.Adj, hH, ?_⟩
  rw [clusterEditDist_def, ← hed]
  exact labeledEditDist_congr_decidable G H

/-- `clusterEditDist G = 0` if and only if `G` is a union of cliques. -/
@[simp]
theorem clusterEditDist_eq_zero_iff_isUnionOfCliques [Fintype V] {G : SimpleGraph V} :
    clusterEditDist G = 0 ↔ IsUnionOfCliques G := by
  classical
  constructor
  · intro h0
    obtain ⟨H, _, hH, hed⟩ := exists_isUnionOfCliques_labeledEditDist_eq_clusterEditDist G
    rw [h0, labeledEditDist_eq_zero_iff] at hed
    rwa [hed]
  · intro hG
    have hle := clusterEditDist_le_of_isUnionOfCliques G hG
    rw [labeledEditDist_self] at hle
    exact Nat.le_zero.mp hle

/-- Minimum number $\mathrm{ed}_{bc}(G)$ of edge additions and deletions needed to turn `G` into a
balanced union of cliques. -/
noncomputable def balancedClusterEditDist [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ H : SimpleGraph V, IsBalancedUnionOfCliques H ∧ labeledEditDist G H = k}

/-- Definitional expansion of `balancedClusterEditDist`. -/
theorem balancedClusterEditDist_def [Fintype V] (G : SimpleGraph V) :
    balancedClusterEditDist G =
      let _ := Classical.decEq V
      sInf {k : ℕ | ∃ H : SimpleGraph V, IsBalancedUnionOfCliques H ∧
        @labeledEditDist V _ _ G H (Classical.decRel _) (Classical.decRel _) = k} := by
  unfold balancedClusterEditDist
  rfl

/-- For any balanced union of cliques `H`, `balancedClusterEditDist G ≤ labeledEditDist G H`. -/
theorem balancedClusterEditDist_le_of_isBalancedUnionOfCliques [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : IsBalancedUnionOfCliques H) :
    balancedClusterEditDist G ≤ labeledEditDist G H := by
  rw [balancedClusterEditDist_def]
  refine Nat.sInf_le ⟨H, hH, ?_⟩
  exact (labeledEditDist_congr_decidable G H).symm

/-- Attainment of `balancedClusterEditDist G` by a balanced union of cliques on `V`. -/
theorem exists_isBalancedUnionOfCliques_labeledEditDist_eq_balancedClusterEditDist
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      IsBalancedUnionOfCliques H ∧ labeledEditDist G H = balancedClusterEditDist G := by
  have hne : ({k : ℕ | ∃ H : SimpleGraph V, IsBalancedUnionOfCliques H ∧
      @labeledEditDist V _ (Classical.decEq V) G H
        (Classical.decRel _) (Classical.decRel _) = k}).Nonempty :=
    ⟨_, ⊥, isBalancedUnionOfCliques_bot, rfl⟩
  obtain ⟨H, hH, hed⟩ := Nat.sInf_mem hne
  refine ⟨H, Classical.decRel H.Adj, hH, ?_⟩
  rw [balancedClusterEditDist_def, ← hed]
  exact labeledEditDist_congr_decidable G H

/-- `balancedClusterEditDist G = 0` if and only if `G` is a balanced union of cliques. -/
@[simp]
theorem balancedClusterEditDist_eq_zero_iff_isBalancedUnionOfCliques [Fintype V]
    {G : SimpleGraph V} :
    balancedClusterEditDist G = 0 ↔ IsBalancedUnionOfCliques G := by
  classical
  constructor
  · intro h0
    obtain ⟨H, _, hH, hed⟩ :=
      exists_isBalancedUnionOfCliques_labeledEditDist_eq_balancedClusterEditDist G
    rw [h0, labeledEditDist_eq_zero_iff] at hed
    rwa [hed]
  · intro hG
    have hle := balancedClusterEditDist_le_of_isBalancedUnionOfCliques G hG
    rw [labeledEditDist_self] at hle
    exact Nat.le_zero.mp hle

/-- Unbalanced cluster edit distance is at most balanced cluster edit distance. -/
theorem clusterEditDist_le_balancedClusterEditDist [Fintype V] (G : SimpleGraph V) :
    clusterEditDist G ≤ balancedClusterEditDist G := by
  classical
  obtain ⟨H, _, hH, hed⟩ :=
    exists_isBalancedUnionOfCliques_labeledEditDist_eq_balancedClusterEditDist G
  exact (clusterEditDist_le_of_isUnionOfCliques G hH.1).trans_eq hed

/-- Every nonempty finite graph `G` has edit distance at most `balancedClusterEditDist Gᶜ` to
some Turán graph `SimpleGraph.turanGraph (Fintype.card V) r` with `1 ≤ r ≤ Fintype.card V`. -/
theorem exists_turanGraph_isoEditDist_le_balancedClusterEditDist_compl [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card V ∧
      isoEditDist G (SimpleGraph.turanGraph (Fintype.card V) r)
        (Fintype.card_fin (Fintype.card V)).symm ≤ balancedClusterEditDist Gᶜ := by
  classical
  obtain ⟨H, _, hH, hed⟩ :=
    exists_isBalancedUnionOfCliques_labeledEditDist_eq_balancedClusterEditDist Gᶜ
  obtain ⟨r, hr1, hrn, ⟨φ⟩⟩ := exists_iso_turanGraph_of_isBalancedUnionOfCliques_compl hH
  refine ⟨r, hr1, hrn, ?_⟩
  have hcomap :
      (SimpleGraph.turanGraph (Fintype.card V) r).comap φ.toEquiv = Hᶜ := by
    ext u v
    exact φ.map_rel_iff
  calc
    isoEditDist G (SimpleGraph.turanGraph (Fintype.card V) r)
        (Fintype.card_fin (Fintype.card V)).symm
        ≤ labeledEditDist G ((SimpleGraph.turanGraph (Fintype.card V) r).comap φ.toEquiv) :=
      isoEditDist_le_labeledEditDist_comap G _ _ φ.toEquiv
    _ = labeledEditDist G Hᶜ := labeledEditDist_congr rfl hcomap
    _ = labeledEditDist (Gᶜ)ᶜ Hᶜ := labeledEditDist_congr (compl_compl G).symm rfl
    _ = labeledEditDist Gᶜ H := labeledEditDist_compl Gᶜ H
    _ = balancedClusterEditDist Gᶜ := hed

/-! ### 3. Pair Edge Density and $\delta$-Empty / $\delta$-Full / $\delta$-Exceptional Pairs -/

/-- Number $e_G(S, T)$ of ordered pairs `(u, v) ∈ S × T` adjacent in `G` (which equals the number
of edges between `S` and `T` when `S` and `T` are disjoint). -/
noncomputable def pairEdgeCount (G : SimpleGraph V) (S T : Finset V) : ℕ := by
  classical
  exact #(G.interedges S T)

/-- Definitional expansion of `pairEdgeCount`. -/
theorem pairEdgeCount_def (G : SimpleGraph V) (S T : Finset V) :
    pairEdgeCount G S T =
      let _ := Classical.decRel G.Adj
      #(G.interedges S T) := by
  unfold pairEdgeCount
  rfl

/-- Compatibility of `pairEdgeCount` with any `DecidableRel G.Adj` instance. -/
theorem pairEdgeCount_eq_card_interedges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : pairEdgeCount G S T = #(G.interedges S T) := by
  rw [pairEdgeCount_def]
  apply congrArg Finset.card
  ext ⟨u, v⟩
  simp [SimpleGraph.mk_mem_interedges_iff]

/-- Filter representation of `pairEdgeCount`. -/
theorem pairEdgeCount_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    pairEdgeCount G S T = #((S ×ˢ T).filter fun e ↦ G.Adj e.1 e.2) := by
  rw [pairEdgeCount_eq_card_interedges, SimpleGraph.interedges_def]

/-- Symmetry of `pairEdgeCount`. -/
theorem pairEdgeCount_comm (G : SimpleGraph V) (S T : Finset V) :
    pairEdgeCount G S T = pairEdgeCount G T S := by
  classical
  rw [pairEdgeCount_eq_card_interedges, pairEdgeCount_eq_card_interedges]
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    exact G.swap_mem_interedges_iff.mpr hp
  · intro _ _ _ _ h
    exact Prod.swap_injective h
  · intro ⟨v, u⟩ hp
    exact ⟨(u, v), G.swap_mem_interedges_iff.mp hp, rfl⟩

/-- `pairEdgeCount G S T` is at most `#S * #T`. -/
theorem pairEdgeCount_le_mul_card (G : SimpleGraph V) (S T : Finset V) :
    pairEdgeCount G S T ≤ #S * #T := by
  classical
  rw [pairEdgeCount_eq_card_interedges]
  exact G.card_interedges_le_mul S T

/-- Empty left set gives `pairEdgeCount = 0`. -/
@[simp]
theorem pairEdgeCount_empty_left (G : SimpleGraph V) (T : Finset V) :
    pairEdgeCount G ∅ T = 0 := by
  classical
  rw [pairEdgeCount_eq_card_interedges]
  simp

/-- Empty right set gives `pairEdgeCount = 0`. -/
@[simp]
theorem pairEdgeCount_empty_right (G : SimpleGraph V) (S : Finset V) :
    pairEdgeCount G S ∅ = 0 := by
  rw [pairEdgeCount_comm, pairEdgeCount_empty_left]

/-- For disjoint sets `S` and `T`, `pairEdgeCount G S T + pairEdgeCount Gᶜ S T = #S * #T`. -/
theorem pairEdgeCount_add_pairEdgeCount_compl {G : SimpleGraph V} {S T : Finset V}
    (h : Disjoint S T) :
    pairEdgeCount G S T + pairEdgeCount Gᶜ S T = #S * #T := by
  classical
  rw [pairEdgeCount_eq_card_interedges, pairEdgeCount_eq_card_interedges]
  exact G.card_interedges_add_card_interedges_compl h

/-- Real-valued bipartite edge density $d_G(S, T) = e_G(S, T) / (|S| |T|)$. -/
noncomputable def pairEdgeDensity (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  (pairEdgeCount G S T : ℝ) / ((#S : ℝ) * (#T : ℝ))

/-- Definitional expansion of `pairEdgeDensity`. -/
theorem pairEdgeDensity_def (G : SimpleGraph V) (S T : Finset V) :
    pairEdgeDensity G S T = (pairEdgeCount G S T : ℝ) / ((#S : ℝ) * (#T : ℝ)) := by
  rfl

/-- Symmetry of `pairEdgeDensity`. -/
theorem pairEdgeDensity_comm (G : SimpleGraph V) (S T : Finset V) :
    pairEdgeDensity G S T = pairEdgeDensity G T S := by
  rw [pairEdgeDensity_def, pairEdgeDensity_def, pairEdgeCount_comm, mul_comm (#S : ℝ)]

/-- Nonnegativity of `pairEdgeDensity`. -/
theorem pairEdgeDensity_nonneg (G : SimpleGraph V) (S T : Finset V) :
    0 ≤ pairEdgeDensity G S T := by
  rw [pairEdgeDensity_def]
  positivity

/-- Upper bound `pairEdgeDensity G S T ≤ 1`. -/
theorem pairEdgeDensity_le_one (G : SimpleGraph V) (S T : Finset V) :
    pairEdgeDensity G S T ≤ 1 := by
  rw [pairEdgeDensity_def]
  by_cases hST : (#S : ℝ) * (#T : ℝ) = 0
  · rw [hST, div_zero]
    norm_num
  · have hpos : 0 < (#S : ℝ) * (#T : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hST)
    rw [div_le_one hpos]
    exact_mod_cast pairEdgeCount_le_mul_card G S T

/-- Compatibility of `pairEdgeDensity` with Mathlib's rational `SimpleGraph.edgeDensity`. -/
theorem pairEdgeDensity_eq_coe_edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : pairEdgeDensity G S T = (G.edgeDensity S T : ℝ) := by
  rw [pairEdgeDensity_def, pairEdgeCount_eq_card_interedges, SimpleGraph.edgeDensity_def]
  push_cast
  rfl

/-- Clearing the denominator of `pairEdgeDensity` on nonempty vertex subsets. -/
theorem pairEdgeDensity_mul_card (G : SimpleGraph V) {S T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    pairEdgeDensity G S T * ((#S : ℝ) * (#T : ℝ)) = (pairEdgeCount G S T : ℝ) := by
  rw [pairEdgeDensity_def]
  have hS0 : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hT0 : (#T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  exact div_mul_cancel₀ _ (mul_ne_zero hS0 hT0)

/-- Complement identity `pairEdgeDensity Gᶜ S T = 1 - pairEdgeDensity G S T` for disjoint nonempty
sets `S` and `T`. -/
theorem pairEdgeDensity_compl {G : SimpleGraph V} {S T : Finset V} (hdisj : Disjoint S T)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    pairEdgeDensity Gᶜ S T = 1 - pairEdgeDensity G S T := by
  have hS0 : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hT0 : (#T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have hadd : (pairEdgeCount G S T : ℝ) + (pairEdgeCount Gᶜ S T : ℝ) = (#S : ℝ) * (#T : ℝ) := by
    exact_mod_cast pairEdgeCount_add_pairEdgeCount_compl hdisj
  rw [pairEdgeDensity_def, pairEdgeDensity_def, eq_sub_iff_add_eq, ← add_div, add_comm, hadd,
    div_self (mul_ne_zero hS0 hT0)]

/-- Disjoint nonempty subsets `S` and `T` form a $\delta$-empty pair if $d_G(S, T) \le \delta$. -/
def IsDeltaEmpty (G : SimpleGraph V) (δ : ℝ) (S T : Finset V) : Prop :=
  Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ pairEdgeDensity G S T ≤ δ

/-- Definitional expansion of `IsDeltaEmpty`. -/
theorem isDeltaEmpty_def (G : SimpleGraph V) (δ : ℝ) (S T : Finset V) :
    IsDeltaEmpty G δ S T ↔ Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ pairEdgeDensity G S T ≤ δ :=
  Iff.rfl

/-- Equivalence form of `IsDeltaEmpty`. -/
theorem isDeltaEmpty_iff {G : SimpleGraph V} {δ : ℝ} {S T : Finset V} :
    IsDeltaEmpty G δ S T ↔ Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ pairEdgeDensity G S T ≤ δ :=
  Iff.rfl

/-- Disjoint nonempty subsets `S` and `T` form a $\delta$-full pair if
$1 - \delta \le d_G(S, T)$. -/
def IsDeltaFull (G : SimpleGraph V) (δ : ℝ) (S T : Finset V) : Prop :=
  Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ 1 - δ ≤ pairEdgeDensity G S T

/-- Definitional expansion of `IsDeltaFull`. -/
theorem isDeltaFull_def (G : SimpleGraph V) (δ : ℝ) (S T : Finset V) :
    IsDeltaFull G δ S T ↔
      Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ 1 - δ ≤ pairEdgeDensity G S T :=
  Iff.rfl

/-- Equivalence form of `IsDeltaFull`. -/
theorem isDeltaFull_iff {G : SimpleGraph V} {δ : ℝ} {S T : Finset V} :
    IsDeltaFull G δ S T ↔
      Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ 1 - δ ≤ pairEdgeDensity G S T :=
  Iff.rfl

/-- Disjoint nonempty subsets `S` and `T` form a $\delta$-exceptional pair if
$\delta < d_G(S, T) < 1 - \delta$. -/
def IsDeltaExceptional (G : SimpleGraph V) (δ : ℝ) (S T : Finset V) : Prop :=
  Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧
    δ < pairEdgeDensity G S T ∧ pairEdgeDensity G S T < 1 - δ

/-- Definitional expansion of `IsDeltaExceptional`. -/
theorem isDeltaExceptional_def (G : SimpleGraph V) (δ : ℝ) (S T : Finset V) :
    IsDeltaExceptional G δ S T ↔
      Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧
        δ < pairEdgeDensity G S T ∧ pairEdgeDensity G S T < 1 - δ :=
  Iff.rfl

/-- Equivalence form of `IsDeltaExceptional`. -/
theorem isDeltaExceptional_iff {G : SimpleGraph V} {δ : ℝ} {S T : Finset V} :
    IsDeltaExceptional G δ S T ↔
      Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧
        δ < pairEdgeDensity G S T ∧ pairEdgeDensity G S T < 1 - δ :=
  Iff.rfl

/-- Symmetry of `IsDeltaEmpty`. -/
theorem IsDeltaEmpty.symm {G : SimpleGraph V} {δ : ℝ} {S T : Finset V}
    (h : IsDeltaEmpty G δ S T) : IsDeltaEmpty G δ T S := by
  rcases h with ⟨hdisj, hS, hT, hle⟩
  exact ⟨hdisj.symm, hT, hS, by rwa [pairEdgeDensity_comm]⟩

/-- Symmetry of `IsDeltaFull`. -/
theorem IsDeltaFull.symm {G : SimpleGraph V} {δ : ℝ} {S T : Finset V}
    (h : IsDeltaFull G δ S T) : IsDeltaFull G δ T S := by
  rcases h with ⟨hdisj, hS, hT, hle⟩
  exact ⟨hdisj.symm, hT, hS, by rwa [pairEdgeDensity_comm]⟩

/-- Symmetry of `IsDeltaExceptional`. -/
theorem IsDeltaExceptional.symm {G : SimpleGraph V} {δ : ℝ} {S T : Finset V}
    (h : IsDeltaExceptional G δ S T) : IsDeltaExceptional G δ T S := by
  rcases h with ⟨hdisj, hS, hT, hlt1, hlt2⟩
  exact ⟨hdisj.symm, hT, hS, by rwa [pairEdgeDensity_comm], by rwa [pairEdgeDensity_comm]⟩

/-- Edge-count upper bound for a $\delta$-empty pair. -/
theorem IsDeltaEmpty.pairEdgeCount_le {G : SimpleGraph V} {δ : ℝ} {S T : Finset V}
    (h : IsDeltaEmpty G δ S T) :
    (pairEdgeCount G S T : ℝ) ≤ δ * ((#S : ℝ) * (#T : ℝ)) := by
  rcases h with ⟨_, hS, hT, hle⟩
  rw [← pairEdgeDensity_mul_card G hS hT]
  have hpos : 0 ≤ (#S : ℝ) * (#T : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right hle hpos

/-- Edge-count lower bound for a $\delta$-full pair. -/
theorem IsDeltaFull.le_pairEdgeCount {G : SimpleGraph V} {δ : ℝ} {S T : Finset V}
    (h : IsDeltaFull G δ S T) :
    (1 - δ) * ((#S : ℝ) * (#T : ℝ)) ≤ (pairEdgeCount G S T : ℝ) := by
  rcases h with ⟨_, hS, hT, hle⟩
  rw [← pairEdgeDensity_mul_card G hS hT]
  have hpos : 0 ≤ (#S : ℝ) * (#T : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right hle hpos

/-- Missing-edge upper bound for a $\delta$-full pair. -/
theorem IsDeltaFull.pairEdgeCount_compl_le {G : SimpleGraph V} {δ : ℝ} {S T : Finset V}
    (h : IsDeltaFull G δ S T) :
    (pairEdgeCount Gᶜ S T : ℝ) ≤ δ * ((#S : ℝ) * (#T : ℝ)) := by
  have hle := h.le_pairEdgeCount
  have hadd : (pairEdgeCount G S T : ℝ) + (pairEdgeCount Gᶜ S T : ℝ) = (#S : ℝ) * (#T : ℝ) := by
    exact_mod_cast pairEdgeCount_add_pairEdgeCount_compl h.1
  linarith

/-- For disjoint nonempty subsets `S` and `T`, `(S, T)` is $\delta$-exceptional if and only if it
is neither $\delta$-empty nor $\delta$-full. -/
theorem isDeltaExceptional_iff_not_isDeltaEmpty_and_not_isDeltaFull {G : SimpleGraph V} {δ : ℝ}
    {S T : Finset V} (hdisj : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) :
    IsDeltaExceptional G δ S T ↔ ¬ IsDeltaEmpty G δ S T ∧ ¬ IsDeltaFull G δ S T := by
  rw [isDeltaExceptional_iff, isDeltaEmpty_iff, isDeltaFull_iff]
  simp only [hdisj, hS, hT, true_and, not_le]

/-- Trichotomy for disjoint nonempty vertex subsets: every such pair `(S, T)` is $\delta$-empty,
$\delta$-full, or $\delta$-exceptional. -/
theorem isDeltaEmpty_or_isDeltaFull_or_isDeltaExceptional (G : SimpleGraph V) (δ : ℝ)
    {S T : Finset V} (hdisj : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) :
    IsDeltaEmpty G δ S T ∨ IsDeltaFull G δ S T ∨ IsDeltaExceptional G δ S T := by
  rcases le_or_gt (pairEdgeDensity G S T) δ with hle | hgt
  · exact Or.inl ⟨hdisj, hS, hT, hle⟩
  · rcases le_or_gt (1 - δ) (pairEdgeDensity G S T) with hfull | hexc
    · exact Or.inr (Or.inl ⟨hdisj, hS, hT, hfull⟩)
    · exact Or.inr (Or.inr ⟨hdisj, hS, hT, hgt, hexc⟩)

end Papers.arxiv_2610_02681
