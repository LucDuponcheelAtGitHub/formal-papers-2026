module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03856.ExtremalGraph
public import Papers.arxiv_2607_03856.CodegreeDecomposition
public import PaperLib.Combinatorics.ExtremalGraphTheory.OctagonFourCycle

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminal Partition and Six-Cycle Count on $A \cup M$

This module formalizes the vertex partition $V(G) = A \dot\cup M \dot\cup Q$ around a triple
$A = \{a,b,c\}$, Lemma 3.1 (`lem:terminal`) of Zian Chen and Jinghua Deng, "The exact
generalized Turán number for $C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`), and the exact
six-cycle count $\mathrm{N}(C_6, H_n) = R(n)$ for the extremal host graph
$H_n = K_3 \vee (K_2 \cup I_{n-5})$.

## Main declarations

* `Papers.arxiv_2607_03856.tripleCommonNeighbors`,
  `Papers.arxiv_2607_03856.defectVertices`: partition of $V(G)$ around a triple $A = \{a,b,c\}$
  into $A$, $M = N(a) \cap N(b) \cap N(c)$, and $Q = V(G) \setminus (A \cup M)$.
* `Papers.arxiv_2607_03856.card_edgeFinset_induce_tripleCommonNeighbors_le_one`,
  `Papers.arxiv_2607_03856.card_neighborFinset_inter_tripleCommonNeighbors_le_one`,
  `Papers.arxiv_2607_03856.copyCount_cycleGraph_six_induce_union_tripleCommonNeighbors`:
  Lemma 3.1 (`lem:terminal`).
* `Papers.arxiv_2607_03856.copyCount_cycleGraph_six_extremalC6Graph`,
  `Papers.arxiv_2607_03856.copyCount_cycleGraph_six_extremalC6FinGraph`: exact six-cycle count
  $\mathrm{N}(C_6, H_n) = R(n)$ for $n \ge 5$.

## Source correspondence

Corresponds to Section 3 and Equation (1) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`). Verified under
the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset

/-! ### 1. Partition Around a Triple $A$ -/

section TriplePartition

/-- The common neighborhood $M = \bigcap_{u \in A} N_G(u)$ of a vertex subset $A$. -/
@[expose] def tripleCommonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.inf fun u ↦ G.neighborFinset u

/-- Definitional unfolding of `tripleCommonNeighbors`. -/
theorem tripleCommonNeighbors_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    tripleCommonNeighbors G A = A.inf fun u ↦ G.neighborFinset u := rfl

/-- Membership characterization for `tripleCommonNeighbors G A`. -/
@[simp]
theorem mem_tripleCommonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {v : V} :
    v ∈ tripleCommonNeighbors G A ↔ ∀ u ∈ A, G.Adj u v := by
  simp only [tripleCommonNeighbors_def, Finset.mem_inf, G.mem_neighborFinset]

/-- The set of defect vertices $Q = V \setminus (A \cup M)$ outside $A$ and its common
neighborhood $M$. -/
@[expose] def defectVertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  Finset.univ \ (A ∪ tripleCommonNeighbors G A)

/-- Definitional unfolding of `defectVertices`. -/
theorem defectVertices_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    defectVertices G A = Finset.univ \ (A ∪ tripleCommonNeighbors G A) := rfl

/-- Membership characterization for `defectVertices G A`. -/
@[simp]
theorem mem_defectVertices {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {v : V} :
    v ∈ defectVertices G A ↔ v ∉ A ∧ v ∉ tripleCommonNeighbors G A := by
  simp [defectVertices_def, not_or]

/-- `A` and `tripleCommonNeighbors G A` are disjoint because graphs are loopless. -/
theorem disjoint_tripleCommonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    Disjoint A (tripleCommonNeighbors G A) :=
  Finset.disjoint_left.mpr fun u huA huM ↦
    G.ne_of_adj (mem_tripleCommonNeighbors.mp huM u huA) rfl

/-- Vertex-count decomposition $|V| = 3 + |M| + |Q|$ when $|A| = 3$. -/
theorem card_eq_three_add_card_tripleCommonNeighbors_add_card_defectVertices
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} (hA : #A = 3) :
    Fintype.card V = 3 + #(tripleCommonNeighbors G A) + #(defectVertices G A) := by
  have hunion : #(A ∪ tripleCommonNeighbors G A) = 3 + #(tripleCommonNeighbors G A) := by
    rw [Finset.card_union_of_disjoint (disjoint_tripleCommonNeighbors G A), hA]
  have hcomp :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ tripleCommonNeighbors G A))
  rw [Finset.card_univ, ← defectVertices_def, hunion] at hcomp; omega

end TriplePartition

/-! ### 2. Lemma 3.1 (`lem:terminal`): Terminal Structure and $C_6$ Count on $A \cup M$ -/

section LemmaTerminal

private lemma not_free_cycleGraph_eight_of_tuple {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V)
    (hdist : ({v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇} : Finset V).card = 8)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇) (h70 : G.Adj v₇ v₀) :
    ¬ (cycleGraph 8).Free G := by
  let v : Fin 8 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  have himg_eq : (Finset.univ : Finset (Fin 8)).image v =
      {v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [v], ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  have hinj : Function.Injective v := fun i j hij ↦
    Finset.card_image_iff.mp (himg_eq ▸ hdist) (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hadj : ∀ i : Fin 8, G.Adj (v i) (v (i + 1)) := fun i ↦ by fin_cases i <;> assumption
  intro hfree; apply hfree
  refine ⟨⟨⟨v, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  rcases cycleGraph_adj.mp hab with h | h
  · have ha : a = b + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
    subst ha; exact (hadj b).symm
  · have hb : b = a + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
    subst hb; exact hadj a

private lemma card_eight_of_pairwise_ne {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆) (h27 : v₂ ≠ v₇)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇)
    (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇)
    (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h67 : v₆ ≠ v₇) :
    ({v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇} : Finset V).card = 8 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto

private lemma exists_path_two_of_two_edges_in_set {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M : Finset V}
    {u₁ u₂ u₃ u₄ : V} (hu₁ : u₁ ∈ M) (hu₂ : u₂ ∈ M) (hu₃ : u₃ ∈ M) (hu₄ : u₄ ∈ M)
    (hadj12 : G.Adj u₁ u₂) (hadj34 : G.Adj u₃ u₄) (hne_edge : s(u₁, u₂) ≠ s(u₃, u₄))
    (hshare : ¬ Disjoint ({u₁, u₂} : Finset V) {u₃, u₄}) :
    ∃ w₀ ∈ M, ∃ w₁ ∈ M, ∃ w₂ ∈ M,
      w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ ∧ G.Adj w₀ w₁ ∧ G.Adj w₁ w₂ := by
  have h12 := G.ne_of_adj hadj12; have h34 := G.ne_of_adj hadj34
  rcases Finset.not_disjoint_iff.mp hshare with ⟨w, hw12, hw34⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw12 hw34
  rcases hw12 with rfl | rfl <;> rcases hw34 with h | h
  · rw [← h] at hu₃ hadj34 h34 hne_edge
    exact ⟨u₂, hu₂, w, hu₁, u₄, hu₄, h12.symm,
      fun h24 ↦ hne_edge (by rw [h24, Sym2.eq_swap]), h34, hadj12.symm, hadj34⟩
  · rw [← h] at hu₄ hadj34 h34 hne_edge
    exact ⟨u₂, hu₂, w, hu₁, u₃, hu₃, h12.symm,
      fun h23 ↦ hne_edge (by rw [h23, Sym2.eq_swap]), h34.symm, hadj12.symm, hadj34.symm⟩
  · rw [← h] at hu₃ hadj34 h34 hne_edge
    exact ⟨u₁, hu₁, w, hu₂, u₄, hu₄, h12,
      fun h14 ↦ hne_edge (by rw [h14, Sym2.eq_swap]), h34, hadj12, hadj34⟩
  · rw [← h] at hu₄ hadj34 h34 hne_edge
    exact ⟨u₁, hu₁, w, hu₂, u₃, hu₃, h12,
      fun h13 ↦ hne_edge (by rw [h13, Sym2.eq_swap]), h34.symm, hadj12, hadj34.symm⟩

private lemma triple_common_neighbor_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : V} :
    (∀ u ∈ tripleCommonNeighbors G {a, b, c}, u ≠ a ∧ u ≠ b ∧ u ≠ c) ∧
    (∀ u ∈ tripleCommonNeighbors G {a, b, c}, G.Adj a u ∧ G.Adj b u ∧ G.Adj c u) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have huA := Finset.disjoint_right.mp (disjoint_tripleCommonNeighbors G {a, b, c}) hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huA
    exact ⟨huA.1, huA.2.1, huA.2.2⟩
  · have h := mem_tripleCommonNeighbors.mp hu
    exact ⟨h a (by simp), h b (by simp), h c (by simp)⟩

/-- First structural assertion of Lemma 3.1 (`lem:terminal`): if $G$ is $C_8$-free, $|A| = 3$,
and $|M| \ge 5$, then $G[M]$ contains at most one edge. -/
theorem card_edgeFinset_induce_tripleCommonNeighbors_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {A : Finset V} (hA : #A = 3) (hM : 5 ≤ #(tripleCommonNeighbors G A)) :
    #(G.induce (tripleCommonNeighbors G A : Set V)).edgeFinset ≤ 1 := by
  classical
  obtain ⟨M, hM_eq⟩ : ∃ M, M = tripleCommonNeighbors G A := ⟨_, rfl⟩
  rw [← hM_eq] at hM ⊢; by_contra! hgt
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
  induction e₁ using Sym2.ind with
  | _ x₁ x₂ =>
    induction e₂ using Sym2.ind with
    | _ y₁ y₂ =>
      have hadj12 : G.Adj x₁.1 x₂.1 := mem_edgeFinset.mp he₁
      have hadj34 : G.Adj y₁.1 y₂.1 := mem_edgeFinset.mp he₂
      have hne_s : s(x₁.1, x₂.1) ≠ s(y₁.1, y₂.1) := fun h ↦ hne (by
        simp only [Sym2.eq_iff, Subtype.ext_iff] at h ⊢; exact h)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hA
      obtain ⟨hnotM', hadjA'⟩ := @triple_common_neighbor_props _ _ _ G _ a b c
      have hnotM : ∀ u ∈ M, u ≠ a ∧ u ≠ b ∧ u ≠ c := fun u hu ↦ hnotM' u (hM_eq ▸ hu)
      have hadjA : ∀ u ∈ M, G.Adj a u ∧ G.Adj b u ∧ G.Adj c u := fun u hu ↦ hadjA' u (hM_eq ▸ hu)
      by_cases hdisj : Disjoint ({x₁.1, x₂.1} : Finset V) {y₁.1, y₂.1}
      · have hx13 : x₁.1 ≠ y₁.1 := fun h ↦ Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
        have hx14 : x₁.1 ≠ y₂.1 := fun h ↦ Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hx23 : x₂.1 ≠ y₁.1 := fun h ↦ Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (h ▸ Finset.mem_insert_self _ _)
        have hx24 : x₂.1 ≠ y₂.1 := fun h ↦ Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        let S : Finset V := {x₁.1, x₂.1, y₁.1, y₂.1}
        have hS_sub : S ⊆ M := fun z hz ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl; exacts [x₁.2, x₂.2, y₁.2, y₂.2]
        have hS_card : #S ≤ 4 := by
          rw [show S = {x₁.1, x₂.1} ∪ {y₁.1, y₂.1} by ext z; simp [S]; tauto]
          exact (Finset.card_union_le _ _).trans
            (Nat.add_le_add Finset.card_le_two Finset.card_le_two)
        obtain ⟨u₅, hu₅⟩ := Finset.card_pos.mp
          (by rw [Finset.card_sdiff_of_subset hS_sub]; omega : 0 < #(M \ S))
        rcases Finset.mem_sdiff.mp hu₅ with ⟨hu₅M, hu₅S⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₅S
        have h1a := hnotM x₁.1 x₁.2; have h2a := hnotM x₂.1 x₂.2
        have h3a := hnotM y₁.1 y₁.2; have h4a := hnotM y₂.1 y₂.2; have h5a := hnotM u₅ hu₅M
        refine not_free_cycleGraph_eight_of_tuple x₁.1 x₂.1 a y₁.1 y₂.1 b u₅ c ?_
          hadj12 (hadjA x₂.1 x₂.2).1.symm (hadjA y₁.1 y₁.2).1 hadj34
          (hadjA y₂.1 y₂.2).2.1.symm (hadjA u₅ hu₅M).2.1 (hadjA u₅ hu₅M).2.2.symm
          (hadjA x₁.1 x₁.2).2.2 hfree
        exact card_eight_of_pairwise_ne (G.ne_of_adj hadj12) h1a.1 hx13 hx14 h1a.2.1
          (Ne.symm hu₅S.1) h1a.2.2 h2a.1 hx23 hx24 h2a.2.1 (Ne.symm hu₅S.2.1) h2a.2.2
          h3a.1.symm h4a.1.symm hab h5a.1.symm hac (G.ne_of_adj hadj34) h3a.2.1
          (Ne.symm hu₅S.2.2.1) h3a.2.2 h4a.2.1 (Ne.symm hu₅S.2.2.2) h4a.2.2
          h5a.2.1.symm hbc h5a.2.2
      · obtain ⟨w₀, hw₀, w₁, hw₁, w₂, hw₂, hw01, hw02, hw12, hadj01, hadj12'⟩ :=
          exists_path_two_of_two_edges_in_set x₁.2 x₂.2 y₁.2 y₂.2 hadj12 hadj34 hne_s hdisj
        let S : Finset V := {w₀, w₁, w₂}
        have hS_sub : S ⊆ M := fun z hz ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exacts [hw₀, hw₁, hw₂]
        have hS_card : #S ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))
        obtain ⟨u₄, hu₄, u₅, hu₅, hu45⟩ := Finset.one_lt_card.mp
          (by rw [Finset.card_sdiff_of_subset hS_sub]; omega : 1 < #(M \ S))
        rcases Finset.mem_sdiff.mp hu₄ with ⟨hu₄M, hu₄S⟩
        rcases Finset.mem_sdiff.mp hu₅ with ⟨hu₅M, hu₅S⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₄S hu₅S
        have h0a := hnotM w₀ hw₀; have h1a := hnotM w₁ hw₁; have h2a := hnotM w₂ hw₂
        have h4a := hnotM u₄ hu₄M; have h5a := hnotM u₅ hu₅M
        refine not_free_cycleGraph_eight_of_tuple w₀ w₁ w₂ a u₄ b u₅ c ?_
          hadj01 hadj12' (hadjA w₂ hw₂).1.symm (hadjA u₄ hu₄M).1
          (hadjA u₄ hu₄M).2.1.symm (hadjA u₅ hu₅M).2.1 (hadjA u₅ hu₅M).2.2.symm
          (hadjA w₀ hw₀).2.2 hfree
        exact card_eight_of_pairwise_ne hw01 hw02 h0a.1 (Ne.symm hu₄S.1) h0a.2.1
          (Ne.symm hu₅S.1) h0a.2.2 hw12 h1a.1 (Ne.symm hu₄S.2.1) h1a.2.1
          (Ne.symm hu₅S.2.1) h1a.2.2 h2a.1 (Ne.symm hu₄S.2.2) h2a.2.1
          (Ne.symm hu₅S.2.2) h2a.2.2 h4a.1.symm hab h5a.1.symm hac h4a.2.1 hu45
          h4a.2.2 h5a.2.1.symm hbc h5a.2.2

/-- Second structural assertion of Lemma 3.1 (`lem:terminal`): if $G$ is $C_8$-free, $|A| = 3$,
$|M| \ge 5$, and $v \in Q$, then $|N(v) \cap M| \le 1$. -/
theorem card_neighborFinset_inter_tripleCommonNeighbors_le_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {A : Finset V} (hA : #A = 3) (hM : 5 ≤ #(tripleCommonNeighbors G A))
    {v : V} (hv : v ∈ defectVertices G A) :
    #(G.neighborFinset v ∩ tripleCommonNeighbors G A) ≤ 1 := by
  classical
  obtain ⟨M, hM_eq⟩ : ∃ M, M = tripleCommonNeighbors G A := ⟨_, rfl⟩
  rw [← hM_eq] at hM ⊢; by_contra! hgt
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_inter, G.mem_neighborFinset] at hu₁ hu₂
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hA
  have hv_not := mem_defectVertices.mp hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
  obtain ⟨hnotM', hadjA'⟩ := @triple_common_neighbor_props _ _ _ G _ a b c
  have hnotM : ∀ u ∈ M, u ≠ a ∧ u ≠ b ∧ u ≠ c := fun u hu ↦ hnotM' u (hM_eq ▸ hu)
  have hadjA : ∀ u ∈ M, G.Adj a u ∧ G.Adj b u ∧ G.Adj c u := fun u hu ↦ hadjA' u (hM_eq ▸ hu)
  let S : Finset V := {u₁, u₂}
  have hS_sub : S ⊆ M := fun z hz ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exacts [hu₁.2, hu₂.2]
  have hS_card : #S = 2 := Finset.card_pair hu12
  obtain ⟨u₃, hu₃, u₄, hu₄, hu34⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_sdiff_of_subset hS_sub]; omega : 1 < #(M \ S))
  rcases Finset.mem_sdiff.mp hu₃ with ⟨hu₃M, hu₃S⟩
  rcases Finset.mem_sdiff.mp hu₄ with ⟨hu₄M, hu₄S⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₃S hu₄S
  have h1a := hnotM u₁ hu₁.2; have h2a := hnotM u₂ hu₂.2
  have h3a := hnotM u₃ hu₃M; have h4a := hnotM u₄ hu₄M
  refine not_free_cycleGraph_eight_of_tuple v u₁ a u₃ b u₄ c u₂ ?_
    hu₁.1 (hadjA u₁ hu₁.2).1.symm (hadjA u₃ hu₃M).1 (hadjA u₃ hu₃M).2.1.symm
    (hadjA u₄ hu₄M).2.1 (hadjA u₄ hu₄M).2.2.symm (hadjA u₂ hu₂.2).2.2 hu₂.1.symm hfree
  exact card_eight_of_pairwise_ne (G.ne_of_adj hu₁.1) hv_not.1.1
    (fun h ↦ hv_not.2 (hM_eq ▸ h ▸ hu₃M)) hv_not.1.2.1 (fun h ↦ hv_not.2 (hM_eq ▸ h ▸ hu₄M))
    hv_not.1.2.2 (G.ne_of_adj hu₂.1) h1a.1 (Ne.symm hu₃S.1) h1a.2.1 (Ne.symm hu₄S.1)
    h1a.2.2 hu12 h3a.1.symm hab h4a.1.symm hac h2a.1.symm h3a.2.1 hu34 h3a.2.2
    hu₃S.2 h4a.2.1.symm hbc h2a.2.1.symm h4a.2.2 hu₄S.2 h2a.2.2.symm

private lemma six_mul_choose_three_eq (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  rw [show (6 : ℕ) = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]; ring

private lemma card_ordered_edges {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #((S.offDiag).filter fun p : V × V ↦ G.Adj p.1 p.2) =
      2 * #(G.induce (S : Set V)).edgeFinset := by
  classical
  let E := (G.induce (S : Set V)).edgeFinset
  let P := (S.offDiag).filter fun p : V × V ↦ G.Adj p.1 p.2
  let pairFn : Sym2 ↑(S : Set V) → Finset (V × V) :=
    Sym2.lift ⟨fun u v ↦ {(u.1, v.1), (v.1, u.1)}, fun u v ↦ Finset.pair_comm _ _⟩
  have hP_eq : P = E.biUnion pairFn := by
    ext ⟨a, b⟩
    simp only [P, E, pairFn, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
      mem_edgeFinset]
    refine ⟨fun ⟨⟨ha, hb, _⟩, hadj⟩ ↦ ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj, by simp⟩, ?_⟩
    rintro ⟨e, he, hp⟩; induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨u.2, v.2, G.ne_of_adj he⟩, he⟩
      · exact ⟨⟨v.2, u.2, (G.ne_of_adj he).symm⟩, he.symm⟩
  change #P = 2 * #E; rw [hP_eq, Finset.card_biUnion]
  · calc ∑ e ∈ E, #(pairFn e) = ∑ _ ∈ E, 2 := Finset.sum_congr rfl fun e he ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            have huv : (u.1, v.1) ≠ (v.1, u.1) := fun h ↦
              G.ne_of_adj (mem_edgeFinset.mp he) (Prod.mk.inj h).1
            simpa [pairFn] using Finset.card_pair huv
      _ = 2 * #E := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [pairFn, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
        apply hne
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;> simp only [Prod.mk.injEq] at h
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h.2, Subtype.ext h.1⟩)
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h.2, Subtype.ext h.1⟩)

private lemma card_ordered_triples_with {V : Type*} [DecidableEq V]
    (P : V → V → Prop) [DecidableRel P] (S : Finset V) :
    #((S ×ˢ S ×ˢ S).filter fun t : V × V × V ↦
      P t.1 t.2.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) =
      #((S.offDiag).filter fun p : V × V ↦ P p.1 p.2) * (#S - 2) := by
  let E := (S.offDiag).filter fun p : V × V ↦ P p.1 p.2
  let T := (S ×ˢ S ×ˢ S).filter fun t : V × V × V ↦
    P t.1 t.2.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have heq : T = E.biUnion fun p ↦ ((S.erase p.1).erase p.2).image fun u₃ ↦ (p.1, p.2, u₃) := by
    ext ⟨u₁, u₂, u₃⟩
    simp only [T, E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_offDiag, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hu₁, hu₂, hu₃⟩, hadj, h12, h13, h23⟩
      exact ⟨(u₁, u₂), ⟨⟨hu₁, hu₂, h12⟩, hadj⟩, u₃, ⟨h23.symm, h13.symm, hu₃⟩, rfl, rfl, rfl⟩
    · rintro ⟨⟨u₁', u₂'⟩, ⟨⟨hu₁, hu₂, h12⟩, hadj⟩, u₃', ⟨h23, h13, hu₃⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hu₁, hu₂, hu₃⟩, hadj, h12, h13.symm, h23.symm⟩
  change #T = _; rw [heq, Finset.card_biUnion]
  · calc ∑ p ∈ E, #(((S.erase p.1).erase p.2).image fun u₃ ↦ (p.1, p.2, u₃))
        = ∑ p ∈ E, #((S.erase p.1).erase p.2) :=
          Finset.sum_congr rfl fun p _ ↦
            Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2
      _ = ∑ _ ∈ E, (#S - 2) := Finset.sum_congr rfl fun p hp ↦ by
          have hpS := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpS.2.2.symm, hpS.2.1⟩),
            Finset.card_erase_of_mem hpS.1]; omega
      _ = #E * (#S - 2) := by rw [Finset.sum_const, smul_eq_mul]
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht₁ ht₂
    rcases Finset.mem_image.mp ht₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨c₂, _, h⟩
    have h12 := Prod.mk.inj h; exact hne (Prod.ext h12.1.symm (Prod.mk.inj h12.2).1.symm)

private lemma card_ordered_triples {V : Type*} [DecidableEq V] (S : Finset V) :
    #((S ×ˢ S ×ˢ S).filter fun t : V × V × V ↦
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) = #S * (#S - 1) * (#S - 2) := by
  have h := card_ordered_triples_with (fun _ _ : V ↦ True) S
  simp only [true_and, Finset.filter_true, Finset.offDiag_card] at h
  rw [h]
  congr 1
  exact (Nat.mul_sub_one #S #S).symm

private lemma card_ordered_adj_triples {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #((S ×ˢ S ×ˢ S).filter fun t : V × V × V ↦
      G.Adj t.1 t.2.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) =
      2 * #(G.induce (S : Set V)).edgeFinset * (#S - 2) := by
  rw [card_ordered_triples_with G.Adj S, card_ordered_edges G S]

private lemma fin6_neg_two : -(2 : Fin 6) = 4 := by decide
private lemma fin6_neg_four : -(4 : Fin 6) = 2 := by decide
private lemma fin6_add_two_ne (k : Fin 6) : k + 1 + 1 ≠ k := by revert k; decide

private lemma sym2_cycle_eq_imp {V : Type*} {x : Fin 6 → V} (hx : Function.Injective x)
    {i j : Fin 6} (h : s(x i, x (i + 1)) = s(x j, x (j + 1))) : i = j := by
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hx h1
  · have hi1 : i = j + 1 := hx h1; have hi2 : i + 1 = j := hx h2
    rw [hi1] at hi2; exact absurd hi2 (fin6_add_two_ne j)

private lemma inj_of_three_three {V : Type*} [DecidableEq V] {A M : Finset V}
    (hdisj : Disjoint A M) {a₀ a₁ a₂ m₀ m₁ m₂ : V}
    (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hm₀ : m₀ ∈ M) (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M)
    (hm01 : m₀ ≠ m₁) (hm02 : m₀ ≠ m₂) (hm12 : m₁ ≠ m₂)
    {x : Fin 6 → V} (himg : (Finset.univ : Finset (Fin 6)).image x = {a₀, a₁, a₂, m₀, m₁, m₂}) :
    Function.Injective x := by
  have ham : ∀ a ∈ A, ∀ m ∈ M, a ≠ m := fun a ha m hm h ↦
    Finset.disjoint_left.mp hdisj ha (h ▸ hm)
  have hcard6 : ({a₀, a₁, a₂, m₀, m₁, m₂} : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto
  exact fun i j hij ↦
    Finset.card_image_iff.mp (himg ▸ hcard6) (Finset.mem_univ i) (Finset.mem_univ j) hij

private lemma card_fin6_vertex_edge_balance (P : Fin 6 → Prop) [DecidablePred P] :
    2 * #(Finset.univ.filter P) + #(Finset.univ.filter fun i : Fin 6 ↦ ¬P i ∧ ¬P (i + 1)) =
      6 + #(Finset.univ.filter fun i : Fin 6 ↦ P i ∧ P (i + 1)) := by
  have hshift : ∑ i : Fin 6, (if P (i + 1) then 1 else 0) =
      ∑ i : Fin 6, (if P i then 1 else 0) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) fun i ↦ if P i then 1 else 0
  have hs1 : ∑ i : Fin 6, ((if P i then 1 else 0) + (if P (i + 1) then 1 else 0)) =
      2 * #(Finset.univ.filter P) := by
    rw [Finset.sum_add_distrib, hshift, ← Finset.card_filter, two_mul]
  have hs2 : ∑ i : Fin 6, (((if P i then 1 else 0) + (if P (i + 1) then 1 else 0)) +
      (if ¬P i ∧ ¬P (i + 1) then 1 else 0)) =
      ∑ i : Fin 6, (1 + (if P i ∧ P (i + 1) then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases h1 : P i <;> by_cases h2 : P (i + 1) <;> simp [h1, h2]
  rw [Finset.sum_add_distrib, hs1, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    ← Finset.card_filter, ← Finset.card_filter] at hs2
  exact hs2

private def cycleSixAltPat0 : Fin 6 → Bool := ![false, true, false, true, false, true]
private def cycleSixAltPat1 : Fin 6 → Bool := ![true, false, true, false, true, false]

private def cycleSixEdgePat (k : Fin 6) (dir : Bool) (i : Fin 6) : Bool :=
  let d := i - k
  d == 0 || d == 1 || (if dir then d == 4 else d == 3)

private lemma cycleSix_pat_classification (b : Fin 6 → Bool)
    (h3 : 3 ≤ #(Finset.univ.filter fun i : Fin 6 ↦ b i = true))
    (hk : #(Finset.univ.filter fun i : Fin 6 ↦ b i = true ∧ b (i + 1) = true) ≤ 1)
    (hbal : 2 * #(Finset.univ.filter fun i : Fin 6 ↦ b i = true) +
        #(Finset.univ.filter fun i : Fin 6 ↦ b i = false ∧ b (i + 1) = false) =
      6 + #(Finset.univ.filter fun i : Fin 6 ↦ b i = true ∧ b (i + 1) = true)) :
    b = cycleSixAltPat0 ∨ b = cycleSixAltPat1 ∨
      ∃ (k : Fin 6) (dir : Bool), b = cycleSixEdgePat k dir := by
  revert b h3 hk hbal; decide

private lemma cycleSix_pat_disjoint :
    cycleSixAltPat0 ≠ cycleSixAltPat1 ∧
    (∀ k dir, cycleSixAltPat0 ≠ cycleSixEdgePat k dir) ∧
    (∀ k dir, cycleSixAltPat1 ≠ cycleSixEdgePat k dir) ∧
    (∀ k₁ dir₁ k₂ dir₂,
      cycleSixEdgePat k₁ dir₁ = cycleSixEdgePat k₂ dir₂ → k₁ = k₂ ∧ dir₁ = dir₂) := by
  decide

private lemma card_cycleSix_fiber_reparam {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (M : Finset V)
    (σ : Equiv.Perm (Fin 6))
    (hσ : ∀ i : Fin 6, σ (i + 1) = σ i + 1 ∨ σ (i + 1) + 1 = σ i)
    (hσ_symm : ∀ j : Fin 6, σ.symm (j + 1) = σ.symm j + 1 ∨ σ.symm (j + 1) + 1 = σ.symm j)
    (b₁ b₂ : Fin 6 → Bool) (hb : ∀ i : Fin 6, b₁ (σ i) = b₂ i) :
    #(Finset.univ.filter fun x : Fin 6 → V ↦
      (∀ i, x i ∈ S) ∧ Function.Injective x ∧
      (∀ i : Fin 6, G.Adj (x i) (x (i + 1))) ∧
      (fun i : Fin 6 ↦ decide (x i ∈ M)) = b₁) =
    #(Finset.univ.filter fun x : Fin 6 → V ↦
      (∀ i, x i ∈ S) ∧ Function.Injective x ∧
      (∀ i : Fin 6, G.Adj (x i) (x (i + 1))) ∧
      (fun i : Fin 6 ↦ decide (x i ∈ M)) = b₂) := by
  refine Finset.card_bij (fun x _ i ↦ x (σ i)) ?_ ?_ ?_
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxS, hxinj, hadj, hpat⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ hxS (σ i),
      hxinj.comp σ.injective, fun i ↦ ?_, funext fun i ↦ (congrFun hpat (σ i)).trans (hb i)⟩
    dsimp only; rcases hσ i with h | h
    · rw [h]; exact hadj (σ i)
    · rw [← h]; exact (hadj (σ (i + 1))).symm
  · intro x₁ _ x₂ _ h; funext j; simpa using congrFun h (σ.symm j)
  · intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hyS, hyinj, hadj, hpat⟩
    refine ⟨fun j ↦ y (σ.symm j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun j ↦ hyS (σ.symm j), hyinj.comp σ.symm.injective, fun j ↦ ?_, funext fun j ↦ ?_⟩,
      funext fun i ↦ by simp⟩
    · dsimp only; rcases hσ_symm j with h | h
      · rw [h]; exact hadj (σ.symm j)
      · rw [← h]; exact (hadj (σ.symm (j + 1))).symm
    · have h := congrFun hpat (σ.symm j)
      rwa [← hb (σ.symm j), Equiv.apply_symm_apply] at h

private lemma card_cycleSix_alt_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A M : Finset V}
    (hdisj : Disjoint A M) (hA : #A = 3)
    (hMA : ∀ u ∈ M, ∀ a ∈ A, G.Adj u a)
    (b : Fin 6 → Bool) (hb : b = cycleSixAltPat0 ∨ b = cycleSixAltPat1) :
    #(Finset.univ.filter fun x : Fin 6 → V ↦
      (∀ i, x i ∈ A ∪ M) ∧ Function.Injective x ∧
      (∀ i : Fin 6, G.Adj (x i) (x (i + 1))) ∧
      (fun i : Fin 6 ↦ decide (x i ∈ M)) = b) =
      6 * (6 * (#M).choose 3) := by
  have h0 : #(Finset.univ.filter fun x : Fin 6 → V ↦
      (∀ i, x i ∈ A ∪ M) ∧ Function.Injective x ∧
      (∀ i : Fin 6, G.Adj (x i) (x (i + 1))) ∧
      (fun i : Fin 6 ↦ decide (x i ∈ M)) = cycleSixAltPat0) =
      6 * (6 * (#M).choose 3) := by
    let TA := (A ×ˢ A ×ˢ A).filter fun t : V × V × V ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    let TM := (M ×ˢ M ×ˢ M).filter fun t : V × V × V ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    have hcard_prod : #(TA ×ˢ TM) = 6 * (6 * (#M).choose 3) := by
      rw [Finset.card_product, card_ordered_triples A, card_ordered_triples M, hA,
        six_mul_choose_three_eq]
    rw [← hcard_prod]
    refine Finset.card_bij (fun x _ ↦ ((x 0, x 2, x 4), (x 1, x 3, x 5))) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxAM, hxinj, _, hpat⟩
      have hb_i : ∀ i : Fin 6, decide (x i ∈ M) = cycleSixAltPat0 i := congrFun hpat
      have memA : ∀ i : Fin 6, cycleSixAltPat0 i = false → x i ∈ A := fun i hi ↦
        Or.resolve_right (Finset.mem_union.mp (hxAM i)) (of_decide_eq_false ((hb_i i).trans hi))
      have memM : ∀ i : Fin 6, cycleSixAltPat0 i = true → x i ∈ M := fun i hi ↦
        of_decide_eq_true ((hb_i i).trans hi)
      simp only [TA, TM, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨⟨memA 0 rfl, memA 2 rfl, memA 4 rfl⟩,
          hxinj.ne (by decide), hxinj.ne (by decide), hxinj.ne (by decide)⟩,
        ⟨⟨memM 1 rfl, memM 3 rfl, memM 5 rfl⟩,
          hxinj.ne (by decide), hxinj.ne (by decide), hxinj.ne (by decide)⟩⟩
    · intro x₁ _ x₂ _ h
      rcases Prod.mk.inj h with ⟨hA', hM'⟩
      rcases Prod.mk.inj hA' with ⟨h0, h24⟩; rcases Prod.mk.inj h24 with ⟨h2, h4⟩
      rcases Prod.mk.inj hM' with ⟨h1, h35⟩; rcases Prod.mk.inj h35 with ⟨h3, h5⟩
      funext i; fin_cases i <;> assumption
    · rintro ⟨⟨a0, a2, a4⟩, ⟨m1, m3, m5⟩⟩ hmem
      simp only [TA, TM, Finset.mem_product, Finset.mem_filter] at hmem
      rcases hmem with ⟨⟨⟨ha0, ha2, ha4⟩, ha02, ha04, ha24⟩,
        ⟨⟨hm1, hm3, hm5⟩, hm13, hm15, hm35⟩⟩
      let x : Fin 6 → V := ![a0, m1, a2, m3, a4, m5]
      have himg : (Finset.univ : Finset (Fin 6)).image x = {a0, a2, a4, m1, m3, m5} := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [x], ?_⟩
        rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ by fin_cases i <;> simp [x, ha0, hm1, ha2, hm3, ha4, hm5],
        inj_of_three_three hdisj ha0 ha2 ha4 ha02 ha04 ha24 hm1 hm3 hm5 hm13 hm15 hm35 himg,
        fun i ↦ ?_, funext fun i ↦ ?_⟩, rfl⟩
      · fin_cases i <;> dsimp [x]
        exacts [(hMA m1 hm1 a0 ha0).symm, hMA m1 hm1 a2 ha2, (hMA m3 hm3 a2 ha2).symm,
          hMA m3 hm3 a4 ha4, (hMA m5 hm5 a4 ha4).symm, hMA m5 hm5 a0 ha0]
      · fin_cases i <;> simp [x, cycleSixAltPat0, hm1, hm3, hm5,
          Finset.disjoint_left.mp hdisj ha0, Finset.disjoint_left.mp hdisj ha2,
          Finset.disjoint_left.mp hdisj ha4]
  rcases hb with rfl | rfl
  · exact h0
  · rw [card_cycleSix_fiber_reparam G (A ∪ M) M (Equiv.addRight (1 : Fin 6))
      (fun i ↦ Or.inl (by simp [add_comm])) (fun j ↦ Or.inl (by simp [add_comm]))
      cycleSixAltPat1 cycleSixAltPat0 (by decide)]
    exact h0

private lemma card_cycleSix_edge_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A M : Finset V}
    (hdisj : Disjoint A M) (hA : #A = 3)
    (hMA : ∀ u ∈ M, ∀ a ∈ A, G.Adj u a)
    (k : Fin 6) (dir : Bool) :
    #(Finset.univ.filter fun x : Fin 6 → V ↦
      (∀ i, x i ∈ A ∪ M) ∧ Function.Injective x ∧
      (∀ i : Fin 6, G.Adj (x i) (x (i + 1))) ∧
      (fun i : Fin 6 ↦ decide (x i ∈ M)) = cycleSixEdgePat k dir) =
      4 * #(G.induce (A : Set V)).edgeFinset *
        #(G.induce (M : Set V)).edgeFinset * (#M - 2) := by
  have hstep_r : ∀ a b : Fin 6,
      (Equiv.addRight a).symm (b + 1) = (Equiv.addRight a).symm b + 1 := by decide
  rw [card_cycleSix_fiber_reparam G (A ∪ M) M (Equiv.addRight k)
    (fun i ↦ Or.inl (by simp [add_assoc, add_comm])) (fun j ↦ Or.inl (hstep_r k j))
    (cycleSixEdgePat k dir) (cycleSixEdgePat 0 dir) (fun i ↦ by simp [cycleSixEdgePat])]
  have hfalse : #(Finset.univ.filter fun x : Fin 6 → V ↦
      (∀ i, x i ∈ A ∪ M) ∧ Function.Injective x ∧
      (∀ i : Fin 6, G.Adj (x i) (x (i + 1))) ∧
      (fun i : Fin 6 ↦ decide (x i ∈ M)) = cycleSixEdgePat 0 false) =
      4 * #(G.induce (A : Set V)).edgeFinset *
        #(G.induce (M : Set V)).edgeFinset * (#M - 2) := by
    let TM := (M ×ˢ M ×ˢ M).filter fun t : V × V × V ↦
      G.Adj t.1 t.2.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    let TA := (A ×ˢ A ×ˢ A).filter fun t : V × V × V ↦
      G.Adj t.1 t.2.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    have hprod_eq : #(TM ×ˢ TA) =
        4 * #(G.induce (A : Set V)).edgeFinset *
          #(G.induce (M : Set V)).edgeFinset * (#M - 2) := by
      rw [Finset.card_product, card_ordered_adj_triples G M, card_ordered_adj_triples G A, hA,
        show 3 - 2 = 1 by decide]; ring
    rw [← hprod_eq]
    refine Finset.card_bij (fun x _ ↦ ((x 0, x 1, x 3), (x 4, x 5, x 2))) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxAM, hxinj, hadj, hpat⟩
      have hb_i : ∀ i : Fin 6, decide (x i ∈ M) = cycleSixEdgePat 0 false i := congrFun hpat
      have memA : ∀ i : Fin 6, cycleSixEdgePat 0 false i = false → x i ∈ A := fun i hi ↦
        Or.resolve_right (Finset.mem_union.mp (hxAM i)) (of_decide_eq_false ((hb_i i).trans hi))
      have memM : ∀ i : Fin 6, cycleSixEdgePat 0 false i = true → x i ∈ M := fun i hi ↦
        of_decide_eq_true ((hb_i i).trans hi)
      simp only [TM, TA, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨⟨memM 0 rfl, memM 1 rfl, memM 3 rfl⟩, hadj 0,
          hxinj.ne (by decide), hxinj.ne (by decide), hxinj.ne (by decide)⟩,
        ⟨⟨memA 4 rfl, memA 5 rfl, memA 2 rfl⟩, hadj 4,
          hxinj.ne (by decide), hxinj.ne (by decide), hxinj.ne (by decide)⟩⟩
    · intro x₁ _ x₂ _ h
      rcases Prod.mk.inj h with ⟨hM', hA'⟩
      rcases Prod.mk.inj hM' with ⟨h0, h13⟩; rcases Prod.mk.inj h13 with ⟨h1, h3⟩
      rcases Prod.mk.inj hA' with ⟨h4, h52⟩; rcases Prod.mk.inj h52 with ⟨h5, h2⟩
      funext i; fin_cases i <;> assumption
    · rintro ⟨⟨m0, m1, m3⟩, ⟨a4, a5, a2⟩⟩ hmem
      simp only [TM, TA, Finset.mem_product, Finset.mem_filter] at hmem
      rcases hmem with ⟨⟨⟨hm0, hm1, hm3⟩, hadjM, hm01, hm03, hm13⟩,
        ⟨⟨ha4, ha5, ha2⟩, hadjA, ha45, ha42, ha52⟩⟩
      let x : Fin 6 → V := ![m0, m1, a2, m3, a4, a5]
      have himg : (Finset.univ : Finset (Fin 6)).image x = {a4, a5, a2, m0, m1, m3} := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [x], ?_⟩
        rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨4, rfl⟩, ⟨5, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ by fin_cases i <;> simp [x, hm0, hm1, ha2, hm3, ha4, ha5],
        inj_of_three_three hdisj ha4 ha5 ha2 ha45 ha42 ha52 hm0 hm1 hm3 hm01 hm03 hm13 himg,
        fun i ↦ ?_, funext fun i ↦ ?_⟩, rfl⟩
      · fin_cases i <;> dsimp [x]
        exacts [hadjM, hMA m1 hm1 a2 ha2, (hMA m3 hm3 a2 ha2).symm,
          hMA m3 hm3 a4 ha4, hadjA, (hMA m0 hm0 a5 ha5).symm]
      · fin_cases i <;> simp [x, cycleSixEdgePat, hm0, hm1, hm3,
          Finset.disjoint_left.mp hdisj ha2, Finset.disjoint_left.mp hdisj ha4,
          Finset.disjoint_left.mp hdisj ha5]
  cases dir
  · exact hfalse
  · have hstep1 : ∀ j : Fin 6, (1 : Fin 6) - (j + 1) + 1 = 1 - j := by decide
    have hstep2 : ∀ i : Fin 6,
        (Equiv.subLeft (1 : Fin 6)).symm (i + 1) + 1 =
          (Equiv.subLeft (1 : Fin 6)).symm i := by decide
    rw [card_cycleSix_fiber_reparam G (A ∪ M) M (Equiv.subLeft (1 : Fin 6))
      (fun i ↦ Or.inr (hstep1 i)) (fun j ↦ Or.inr (hstep2 j))
      (cycleSixEdgePat 0 true) (cycleSixEdgePat 0 false) (by decide)]
    exact hfalse

private lemma labelledCopyCount_cycleGraph_six_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).labelledCopyCount (cycleGraph 6) =
      #(Finset.univ.filter fun x : Fin 6 → V ↦
        (∀ i, x i ∈ S) ∧ Function.Injective x ∧ (∀ i : Fin 6, G.Adj (x i) (x (i + 1)))) := by
  classical
  rw [labelledCopyCount, ← @Nat.card_eq_fintype_card]
  have heq : Copy (cycleGraph 6) (G.induce (S : Set V)) ≃
      {x : Fin 6 → V //
        (∀ i, x i ∈ S) ∧ Function.Injective x ∧ (∀ i : Fin 6, G.Adj (x i) (x (i + 1)))} :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2,
        Subtype.val_injective.comp f.injective, fun i ↦
        f.toHom.map_adj (cycleGraph_adj.mpr (Or.inr (by simp)))⟩
      invFun := fun x ↦
        ⟨⟨fun i ↦ ⟨x.1 i, x.2.1 i⟩, fun {a b} hab ↦ by
            rcases cycleGraph_adj.mp hab with h | h
            · have ha : a = b + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
              subst ha; exact (x.2.2.2 b).symm
            · have hb : b = a + 1 := by rw [add_comm]; exact eq_add_of_sub_eq h
              subst hb; exact x.2.2.2 a⟩,
          fun i j hij ↦ x.2.2.1 (congrArg Subtype.val hij)⟩
      left_inv := fun _ ↦ by ext _; rfl
      right_inv := fun _ ↦ by ext _; rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Exact six-cycle count formula in Lemma 3.1 (`lem:terminal`): whenever $|A| = 3$ and
$e(G[M]) \le 1$,
$\mathrm{N}(C_6, G[A \cup M]) = 6\binom{|M|}{3} + 4 e(G[A]) e(G[M]) (|M| - 2)$. -/
theorem copyCount_cycleGraph_six_induce_union_tripleCommonNeighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} (hA : #A = 3)
    (hM_edge : #(G.induce (tripleCommonNeighbors G A : Set V)).edgeFinset ≤ 1) :
    (G.induce ((A ∪ tripleCommonNeighbors G A : Finset V) : Set V)).copyCount (cycleGraph 6) =
      6 * (#(tripleCommonNeighbors G A)).choose 3 +
        4 * #(G.induce (A : Set V)).edgeFinset *
          #(G.induce (tripleCommonNeighbors G A : Set V)).edgeFinset *
          (#(tripleCommonNeighbors G A) - 2) := by
  classical
  obtain ⟨M, hM_eq⟩ : ∃ M, M = tripleCommonNeighbors G A := ⟨_, rfl⟩
  rw [← hM_eq] at hM_edge ⊢
  have hdisj : Disjoint A M := hM_eq ▸ disjoint_tripleCommonNeighbors G A
  have hMA : ∀ u ∈ M, ∀ a ∈ A, G.Adj u a := fun u hu a ha ↦
    (mem_tripleCommonNeighbors.mp (hM_eq ▸ hu) a ha).symm
  let Φ : Finset (Fin 6 → V) := Finset.univ.filter fun x : Fin 6 → V ↦
    (∀ i, x i ∈ A ∪ M) ∧ Function.Injective x ∧ (∀ i : Fin 6, G.Adj (x i) (x (i + 1)))
  let pats : Finset (Fin 6 → Bool) :=
    {cycleSixAltPat0, cycleSixAltPat1} ∪
      ((Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ : Finset Bool)).image
        fun p ↦ cycleSixEdgePat p.1 p.2
  have hΦ_maps : ∀ x ∈ Φ, (fun i : Fin 6 ↦ decide (x i ∈ M)) ∈ pats := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxAM, hxinj, hadj⟩
    let b : Fin 6 → Bool := fun i ↦ decide (x i ∈ M)
    have hA_le : #(Finset.univ.filter fun i : Fin 6 ↦ b i = false) ≤ 3 := by
      calc #(Finset.univ.filter fun i : Fin 6 ↦ b i = false)
          = #((Finset.univ.filter fun i : Fin 6 ↦ b i = false).image x) :=
            (Finset.card_image_of_injective _ hxinj).symm
        _ ≤ #A := Finset.card_le_card fun v hv ↦ by
            rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
            exact Or.resolve_right (Finset.mem_union.mp (hxAM i))
              (by simpa [b] using (Finset.mem_filter.mp hi).2)
        _ = 3 := hA
    have hsum_tf : #(Finset.univ.filter fun i : Fin 6 ↦ b i = true) +
        #(Finset.univ.filter fun i : Fin 6 ↦ b i = false) = 6 := by
      have hall : ∀ c : Fin 6 → Bool,
          #(Finset.univ.filter fun i : Fin 6 ↦ c i = true) +
            #(Finset.univ.filter fun i : Fin 6 ↦ c i = false) = 6 := by decide
      exact hall b
    have hk_le : #(Finset.univ.filter fun i : Fin 6 ↦ b i = true ∧ b (i + 1) = true) ≤ 1 := by
      let S_edge := Finset.univ.filter fun i : Fin 6 ↦ b i = true ∧ b (i + 1) = true
      have hinS : ∀ i ∈ S_edge, x i ∈ M ∧ x (i + 1) ∈ M := fun i hi ↦ by
        have hbi := (Finset.mem_filter.mp hi).2
        exact ⟨by simpa [b] using hbi.1, by simpa [b] using hbi.2⟩
      calc #S_edge = #S_edge.attach := (Finset.card_attach).symm
        _ ≤ #(G.induce (M : Set V)).edgeFinset := by
            refine Finset.card_le_card_of_injOn
              (fun i ↦ s(⟨x i.1, (hinS i.1 i.2).1⟩, ⟨x (i.1 + 1), (hinS i.1 i.2).2⟩))
              (fun i _ ↦ by dsimp only; rw [Finset.mem_coe, mem_edgeFinset]; exact hadj i.1)
              fun i _ j _ heq ↦ Subtype.ext (sym2_cycle_eq_imp hxinj (by
                simp only [Sym2.eq_iff, Subtype.ext_iff] at heq ⊢; exact heq))
        _ ≤ 1 := hM_edge
    have hbal := card_fin6_vertex_edge_balance (fun i : Fin 6 ↦ b i = true)
    simp only [Bool.not_eq_true] at hbal
    have hpat_eq : (fun i : Fin 6 ↦ decide (x i ∈ M)) = b := rfl
    rcases cycleSix_pat_classification b (by omega) hk_le hbal with h0 | h1 | ⟨k, dir, hkd⟩
    · exact Finset.mem_union_left _ (by simp [hpat_eq, h0])
    · exact Finset.mem_union_left _ (by simp [hpat_eq, h1])
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k, dir), Finset.mem_univ _, (hpat_eq.trans hkd).symm⟩)
  have hfib_eq : ∀ b : Fin 6 → Bool,
      #(Φ.filter fun x ↦ (fun i : Fin 6 ↦ decide (x i ∈ M)) = b) =
        #(Finset.univ.filter fun x : Fin 6 → V ↦
          (∀ i, x i ∈ A ∪ M) ∧ Function.Injective x ∧
          (∀ i : Fin 6, G.Adj (x i) (x (i + 1))) ∧
          (fun i : Fin 6 ↦ decide (x i ∈ M)) = b) := fun b ↦ by
    congr 1; ext x; simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rcases cycleSix_pat_disjoint with ⟨hne01, hne0e, hne1e, hinje⟩
  have hdisj_pats : Disjoint ({cycleSixAltPat0, cycleSixAltPat1} : Finset (Fin 6 → Bool))
      (((Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ : Finset Bool)).image
        fun p ↦ cycleSixEdgePat p.1 p.2) := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    rcases Finset.mem_image.mp hb2 with ⟨⟨k, dir⟩, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
    rcases hb1 with h | h; exacts [hne0e k dir h.symm, hne1e k dir h.symm]
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) ?_
  rw [twelve_mul_copyCount_cycleGraph_six_eq_labelledCopyCount,
    labelledCopyCount_cycleGraph_six_induce, Finset.card_eq_sum_card_fiberwise hΦ_maps]
  dsimp only [pats]
  rw [Finset.sum_union hdisj_pats, Finset.sum_pair hne01, Finset.sum_image]
  · simp_rw [hfib_eq]
    rw [card_cycleSix_alt_fiber G hdisj hA hMA _ (Or.inl rfl),
      card_cycleSix_alt_fiber G hdisj hA hMA _ (Or.inr rfl)]
    simp_rw [card_cycleSix_edge_fiber G hdisj hA hMA]
    rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; omega
  · intro ⟨k₁, dir₁⟩ _ ⟨k₂, dir₂⟩ _ heq
    obtain ⟨hk, hd⟩ := hinje k₁ dir₁ k₂ dir₂ heq; exact Prod.ext hk hd

/-- Exact six-cycle count of `extremalC6Graph n` for all `5 ≤ n`:
$\mathrm{N}(C_6, H_n) = R(n)$. -/
theorem copyCount_cycleGraph_six_extremalC6Graph {n : ℕ} (hn : 5 ≤ n) :
    (extremalC6Graph n).copyCount (cycleGraph 6) = benchmarkC6Count n := by
  classical
  let A : Finset (Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5))) := Finset.univ.image Sum.inl
  have hA : #A = 3 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hM_eq : tripleCommonNeighbors (extremalC6Graph n) A = Finset.univ.image Sum.inr := by
    ext x
    simp only [mem_tripleCommonNeighbors, A, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    rcases x with u | y
    · exact ⟨fun h ↦ False.elim ((extremalC6Graph n).ne_of_adj (h u) rfl), fun ⟨_, h⟩ ↦ by cases h⟩
    · exact ⟨fun _ ↦ ⟨y, rfl⟩, fun _ u ↦ extremalC6Graph_adj_inl_inr u y⟩
  have hM_card : #(tripleCommonNeighbors (extremalC6Graph n) A) = n - 3 := by
    rw [hM_eq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hAM_univ : A ∪ tripleCommonNeighbors (extremalC6Graph n) A = Finset.univ := by
    ext x; rw [hM_eq]; rcases x with u | y <;> simp [A]
  let isoAM : (extremalC6Graph n).induce
      ((A ∪ tripleCommonNeighbors (extremalC6Graph n) A : Finset _) : Set _) ≃g
      extremalC6Graph n :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, by rw [hAM_univ]; exact Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hnot_inr_A : ∀ y, Sum.inr y ∉ A := by
    intro y hy; simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨_, h⟩; cases h
  have hnot_inl_M : ∀ u, Sum.inl u ∉ tripleCommonNeighbors (extremalC6Graph n) A := by
    intro u hu; rw [hM_eq] at hu; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨_, h⟩; cases h
  let isoA : (⊤ : SimpleGraph (Fin 3)) ≃g (extremalC6Graph n).induce (A : Set _) :=
    { toFun := fun u ↦ ⟨.inl u, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩
      invFun := fun x ↦ match hx : x.1 with
        | .inl u => u
        | .inr y => False.elim (hnot_inr_A y (hx ▸ Finset.mem_coe.mp x.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with u | y
        · rfl
        · exact False.elim (hnot_inr_A y (Finset.mem_coe.mp hx))
      map_rel_iff' := by intro u v; simp [extremalC6Graph_def] }
  let isoM : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))) ≃g
      (extremalC6Graph n).induce (tripleCommonNeighbors (extremalC6Graph n) A : Set _) :=
    { toFun := fun y ↦ ⟨.inr y, by
        rw [hM_eq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ y))⟩
      invFun := fun x ↦ match hx : x.1 with
        | .inl u => False.elim (hnot_inl_M u (hx ▸ Finset.mem_coe.mp x.2))
        | .inr y => y
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with u | y
        · exact False.elim (hnot_inl_M u (Finset.mem_coe.mp hx))
        · rfl
      map_rel_iff' := by
        intro x y
        rcases x with u | u <;> rcases y with v | v <;> simp }
  have hEA : #((extremalC6Graph n).induce (A : Set _)).edgeFinset = 3 := by
    rw [← isoA.card_edgeFinset_eq, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hEM : #((extremalC6Graph n).induce
      (tripleCommonNeighbors (extremalC6Graph n) A : Set _)).edgeFinset = 1 := by
    rw [← isoM.card_edgeFinset_eq, card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    have hbot : ∀ inst : Fintype (⊥ : SimpleGraph (Fin (n - 5))).edgeSet,
        (@SimpleGraph.edgeFinset _ (⊥ : SimpleGraph (Fin (n - 5))) inst).card = 0 := fun inst ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e; induction e using Sym2.ind; simp
    rw [hbot _]; decide
  rw [← copyCount_iso_congr isoAM (RelIso.refl (cycleGraph 6).Adj),
    copyCount_cycleGraph_six_induce_union_tripleCommonNeighbors (extremalC6Graph n) hA (by omega),
    hM_card, hEA, hEM, benchmarkC6Count_def]
  have hn5 : n - 3 - 2 = n - 5 := by omega
  rw [hn5]

/-- Exact six-cycle count of `extremalC6FinGraph n` for all `5 ≤ n`:
$\mathrm{N}(C_6, H_n) = R(n)$. -/
theorem copyCount_cycleGraph_six_extremalC6FinGraph {n : ℕ} (hn : 5 ≤ n) :
    (extremalC6FinGraph n).copyCount (cycleGraph 6) = benchmarkC6Count n := by
  rw [← copyCount_iso_congr (extremalC6GraphIsoFin n hn) (RelIso.refl (cycleGraph 6).Adj),
    copyCount_cycleGraph_six_extremalC6Graph hn]

end LemmaTerminal

end Papers.arxiv_2607_03856
