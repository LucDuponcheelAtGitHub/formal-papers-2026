module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Godsil's Path Tree `\mathcal{T}_v`

Formalization of Godsil's path tree $\mathcal{T}_v$, its tree property (`isTree_pathTree`), its
children finset `pathTreeChildren`, and its vertex-degree bounds from Tingzeng Wu, Shuxin Lu, and
Xiangshuai Dong, *A sharp upper bound on the number of spanning forests of regular graphs*
(`arXiv:2610.05722`), Section 2.

## Main declarations

- `Papers.«arxiv-2610.05722».PathTreeVertex`, `Papers.«arxiv-2610.05722».PathTreeVertex.root`,
  `Papers.«arxiv-2610.05722».PathTreeVertex.head`,
  `Papers.«arxiv-2610.05722».PathTreeVertex.toSeq`,
  `Papers.«arxiv-2610.05722».PathTreeVertex.length`,
  `Papers.«arxiv-2610.05722».PathTreeVertex.parent`,
  `Papers.«arxiv-2610.05722».PathTreeVertex.child`,
  `Papers.«arxiv-2610.05722».PathTreeVertex.rootChild`.
- `Papers.«arxiv-2610.05722».pathTree`, `Papers.«arxiv-2610.05722».pathTree_adj_iff`,
  `Papers.«arxiv-2610.05722».pathTreeChildren`, `Papers.«arxiv-2610.05722».isTree_pathTree`,
  `Papers.«arxiv-2610.05722».degree_pathTree_root`,
  `Papers.«arxiv-2610.05722».degree_pathTree_nonroot_eq`,
  `Papers.«arxiv-2610.05722».degree_pathTree_nonroot`,
  `Papers.«arxiv-2610.05722».maxDegree_pathTree_le`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`), Section 2:
- lines 890–896: `PathTreeVertex`, `pathTree`, `isTree_pathTree`;
- lines 900–901: `degree_pathTree_root`, `degree_pathTree_nonroot`, `maxDegree_pathTree_le`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

/-! ### 1. Godsil's Path Tree `\mathcal{T}_v` -/

section PathTree

variable {V : Type*}

/-- A vertex of Godsil's path tree `\mathcal{T}_v` rooted at `v` in `G`: a nonempty
duplicate-free walk sequence stored in reverse order `[v_k, ..., v_1, v_0]` with `v_0 = v`. -/
@[ext]
structure PathTreeVertex (G : SimpleGraph V) (v : V) where
  /-- Reversed vertex sequence `[v_k, ..., v_0]` ending at the root `v_0 = v`. -/
  revSeq : List V
  /-- The sequence is nonempty. -/
  ne_nil : revSeq ≠ []
  /-- The last element of `revSeq` is the root `v`. -/
  getLast_eq : revSeq.getLast? = some v
  /-- All vertices along the path are pairwise distinct. -/
  nodup : revSeq.Nodup
  /-- Consecutive vertices in `revSeq` are adjacent in `G`. -/
  isChain : revSeq.IsChain G.Adj

instance instDecidableEqPathTreeVertex [DecidableEq V] (G : SimpleGraph V) (v : V) :
    DecidableEq (PathTreeVertex G v) :=
  fun a b ↦ decidable_of_iff (a.revSeq = b.revSeq) PathTreeVertex.ext_iff.symm

namespace PathTreeVertex

/-- The root singleton sequence `(v)` of the path tree `\mathcal{T}_v`. -/
def root (G : SimpleGraph V) (v : V) : PathTreeVertex G v :=
  ⟨[v], List.cons_ne_nil v [], rfl, List.nodup_singleton v, List.isChain_singleton v⟩

/-- The forward sequence `(v_0, v_1, ..., v_k)` starting at `v_0 = v`. -/
def toSeq {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) : List V := ω.revSeq.reverse

lemma toSeq_def {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) :
    ω.toSeq = ω.revSeq.reverse := by rfl

/-- The number of vertices in the path `ω` (so `ω.length ≥ 1`). -/
def length {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) : ℕ := ω.revSeq.length

lemma length_def {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) :
    ω.length = ω.revSeq.length := by rfl

/-- The endpoint `v_k` of the path `ω = (v_0, ..., v_k)`. -/
def head {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) : V := ω.revSeq.head ω.ne_nil

lemma head_def {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) :
    ω.head = ω.revSeq.head ω.ne_nil := by rfl

@[simp] lemma head_root (G : SimpleGraph V) (v : V) : (root G v).head = v := by rfl
@[simp] lemma length_root (G : SimpleGraph V) (v : V) : (root G v).length = 1 := by rfl
@[simp] lemma revSeq_root (G : SimpleGraph V) (v : V) : (root G v).revSeq = [v] := by rfl

lemma head_mem {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) : ω.head ∈ ω.revSeq :=
  List.head_mem ω.ne_nil

lemma one_le_length {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) : 1 ≤ ω.length :=
  Nat.succ_le_of_lt (List.length_pos_of_ne_nil ω.ne_nil)

lemma eq_root_iff_length_eq_one {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) :
    ω = root G v ↔ ω.length = 1 := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ PathTreeVertex.ext ?_⟩
  rcases List.length_eq_one_iff.mp h with ⟨a, ha⟩
  have hlast := ω.getLast_eq; rw [ha, List.getLast?_singleton, Option.some.injEq] at hlast
  rw [ha, hlast, revSeq_root]

lemma ne_root_iff_two_le_length {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) :
    ω ≠ root G v ↔ 2 ≤ ω.length := by
  have := ω.one_le_length; rw [ne_eq, eq_root_iff_length_eq_one]; omega

lemma tail_ne_nil_of_ne_root {G : SimpleGraph V} {v : V} {ω : PathTreeVertex G v}
    (h : ω ≠ root G v) : ω.revSeq.tail ≠ [] := by
  have h2 : 2 ≤ ω.revSeq.length := (ne_root_iff_two_le_length ω).mp h
  intro ht; cases hr : ω.revSeq with
  | nil => exact absurd hr ω.ne_nil
  | cons _ t =>
    simp only [hr, List.tail_cons] at ht; have : ω.revSeq.length = 1 := by simp [hr, ht]
    omega

/-- The parent of a nonroot vertex `ω`, obtained by deleting the endpoint `v_k`. -/
def parent {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) (h : ω ≠ root G v) :
    PathTreeVertex G v :=
  ⟨ω.revSeq.tail, tail_ne_nil_of_ne_root h, by
    have hne := tail_ne_nil_of_ne_root h; have hlast := ω.getLast_eq
    cases hr : ω.revSeq with
    | nil => exact absurd hr ω.ne_nil
    | cons _ t =>
      simp only [hr, List.tail_cons] at hne ⊢
      rwa [hr, List.getLast?_cons_of_ne_nil hne] at hlast,
    ω.nodup.tail, ω.isChain.tail⟩

@[simp] lemma revSeq_parent {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v)
    (h : ω ≠ root G v) : (ω.parent h).revSeq = ω.revSeq.tail := by rfl

@[simp] lemma length_parent {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v)
    (h : ω ≠ root G v) : (ω.parent h).length + 1 = ω.length := by
  rw [length_def, revSeq_parent, List.length_tail, length_def]
  exact Nat.sub_add_cancel ω.one_le_length

lemma adj_head_parent_head {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v)
    (h : ω ≠ root G v) : G.Adj ω.head (ω.parent h).head := by
  have hcons : ω.revSeq = ω.head :: (ω.parent h).revSeq := (List.cons_head_tail ω.ne_nil).symm
  have hch := ω.isChain; rw [hcons] at hch
  exact hch.rel_head? (List.head?_eq_some_head (ω.parent h).ne_nil)

/-- Extend a path vertex `ω` by a new neighbor `u ∉ ω.revSeq` adjacent to `ω.head`. -/
def child {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) {u : V}
    (hu_notMem : u ∉ ω.revSeq) (hu_adj : G.Adj u ω.head) : PathTreeVertex G v :=
  ⟨u :: ω.revSeq, List.cons_ne_nil u ω.revSeq,
    by rw [List.getLast?_cons_of_ne_nil ω.ne_nil]; exact ω.getLast_eq,
    List.nodup_cons.mpr ⟨hu_notMem, ω.nodup⟩, ω.isChain.cons_of_ne_nil ω.ne_nil hu_adj⟩

@[simp] lemma revSeq_child {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) {u : V}
    (hu_notMem : u ∉ ω.revSeq) (hu_adj : G.Adj u ω.head) :
    (ω.child hu_notMem hu_adj).revSeq = u :: ω.revSeq := by rfl

@[simp] lemma head_child {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) {u : V}
    (hu_notMem : u ∉ ω.revSeq) (hu_adj : G.Adj u ω.head) :
    (ω.child hu_notMem hu_adj).head = u := by rfl

@[simp] lemma length_child {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) {u : V}
    (hu_notMem : u ∉ ω.revSeq) (hu_adj : G.Adj u ω.head) :
    (ω.child hu_notMem hu_adj).length = ω.length + 1 := by simp [length_def]

lemma child_ne_root {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v) {u : V}
    (hu_notMem : u ∉ ω.revSeq) (hu_adj : G.Adj u ω.head) :
    ω.child hu_notMem hu_adj ≠ root G v := by
  rw [ne_root_iff_two_le_length, length_child]; have := ω.one_le_length; omega

/-- The depth-1 child `(v, u)` of the root for a neighbor `u` of `v`. -/
def rootChild (G : SimpleGraph V) (v : V) {u : V} (hvu : G.Adj v u) : PathTreeVertex G v :=
  (root G v).child (by simp [hvu.ne.symm]) hvu.symm

@[simp] lemma revSeq_rootChild (G : SimpleGraph V) (v : V) {u : V} (hvu : G.Adj v u) :
    (rootChild G v hvu).revSeq = [u, v] := by rfl

@[simp] lemma head_rootChild (G : SimpleGraph V) (v : V) {u : V} (hvu : G.Adj v u) :
    (rootChild G v hvu).head = u := by rfl

lemma rootChild_ne_root (G : SimpleGraph V) (v : V) {u : V} (hvu : G.Adj v u) :
    rootChild G v hvu ≠ root G v := (root G v).child_ne_root _ _

end PathTreeVertex

noncomputable instance instFintypePathTreeVertex [Fintype V] (G : SimpleGraph V) (v : V) :
    Fintype (PathTreeVertex G v) :=
  Fintype.ofInjective (fun (ω : PathTreeVertex G v) (i : Fin (Fintype.card V + 1)) ↦
      ω.revSeq[i.1]?) (fun ω₁ ω₂ heq ↦ PathTreeVertex.ext (by
    have hle : ∀ {a b : List V}, a.length < Fintype.card V + 1 →
        (∀ i : Fin (Fintype.card V + 1), a[i.1]? = b[i.1]?) → a.length ≤ b.length := by
      intro a b ha hab; by_contra hlt; have hba := lt_of_not_ge hlt
      have h := hab ⟨b.length, lt_trans hba ha⟩
      rw [List.getElem?_eq_getElem hba, List.getElem?_eq_none (le_refl _)] at h; simp at h
    have h₁ := Nat.lt_succ_of_le ω₁.nodup.length_le_card
    have h₂ := Nat.lt_succ_of_le ω₂.nodup.length_le_card
    exact List.ext_getElem (le_antisymm (hle h₁ (congrFun heq))
        (hle h₂ fun i ↦ (congrFun heq i).symm)) fun i hi₁ hi₂ ↦ by
      have h := congrFun heq ⟨i, lt_trans hi₁ h₁⟩; dsimp only at h
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at h
      exact Option.some.inj h))

/-- Godsil's path tree `\mathcal{T}_v` on `PathTreeVertex G v`: two path vertices are adjacent
iff one extends the other by a single vertex. -/
def pathTree (G : SimpleGraph V) (v : V) : SimpleGraph (PathTreeVertex G v) where
  Adj ω₁ ω₂ := (∃ u, ω₁.revSeq = u :: ω₂.revSeq) ∨ (∃ u, ω₂.revSeq = u :: ω₁.revSeq)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun ω h ↦ by
    rcases h with ⟨u, hu⟩ | ⟨u, hu⟩ <;> exact absurd (congrArg List.length hu) (by simp)⟩

/-- Adjacency characterization for `pathTree G v`. -/
theorem pathTree_adj_iff (G : SimpleGraph V) (v : V) (ω₁ ω₂ : PathTreeVertex G v) :
    (pathTree G v).Adj ω₁ ω₂ ↔
      (∃ u, ω₁.revSeq = u :: ω₂.revSeq) ∨ (∃ u, ω₂.revSeq = u :: ω₁.revSeq) := by rfl

private lemma exists_cons_iff_tail_eq {G : SimpleGraph V} {v : V} (ω₁ ω₂ : PathTreeVertex G v) :
    (∃ u, ω₁.revSeq = u :: ω₂.revSeq) ↔ ω₁.revSeq.tail = ω₂.revSeq :=
  ⟨fun ⟨_, hu⟩ ↦ by rw [hu, List.tail_cons],
    fun h ↦ ⟨ω₁.head, by rw [PathTreeVertex.head_def, ← h, List.cons_head_tail]⟩⟩

/-- Decidable adjacency relation for `pathTree G v`. -/
scoped instance instDecidableRelPathTreeAdj [DecidableEq V] (G : SimpleGraph V) (v : V) :
    DecidableRel (pathTree G v).Adj :=
  fun ω₁ ω₂ ↦ decidable_of_iff (ω₁.revSeq.tail = ω₂.revSeq ∨ ω₂.revSeq.tail = ω₁.revSeq)
    (by simp_rw [← exists_cons_iff_tail_eq]; exact (pathTree_adj_iff G v ω₁ ω₂).symm)

lemma pathTree_adj_parent {G : SimpleGraph V} {v : V} (ω : PathTreeVertex G v)
    (h : ω ≠ PathTreeVertex.root G v) : (pathTree G v).Adj ω (ω.parent h) :=
  Or.inl ⟨ω.head, (List.cons_head_tail ω.ne_nil).symm⟩

/-- Godsil's path tree `\mathcal{T}_v` is a tree (connected and acyclic). -/
theorem isTree_pathTree (G : SimpleGraph V) (v : V) : (pathTree G v).IsTree := by
  have hacyc : (pathTree G v).IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun ω : PathTreeVertex G v ↦ ω.length) ?_
    intro ω ω₁ ω₂ h₁ h₂ hle₁ hle₂
    rcases h₁ with ⟨_, hu₁⟩ | ⟨_, hu₁⟩
    · rcases h₂ with ⟨_, hu₂⟩ | ⟨_, hu₂⟩
      · exact PathTreeVertex.ext (by
          have t1 := congrArg List.tail hu₁; have t2 := congrArg List.tail hu₂
          simp only [List.tail_cons] at t1 t2; exact t1.symm.trans t2)
      · have hlen : ω₂.length = ω.length + 1 := by simp [PathTreeVertex.length_def, hu₂]
        omega
    · have hlen : ω₁.length = ω.length + 1 := by simp [PathTreeVertex.length_def, hu₁]
      omega
  have hreach : ∀ n (ω : PathTreeVertex G v), ω.length = n →
      (pathTree G v).Reachable (PathTreeVertex.root G v) ω := by
    intro n; induction n with
    | zero => intro ω _; have := ω.one_le_length; omega
    | succ m ih =>
      intro ω hm; by_cases hroot : ω = PathTreeVertex.root G v
      · subst hroot; exact Reachable.refl _
      · have hpm : (ω.parent hroot).length = m := by have := ω.length_parent hroot; omega
        exact (ih (ω.parent hroot) hpm).trans (Adj.reachable (pathTree_adj_parent ω hroot).symm)
  have : Nonempty (PathTreeVertex G v) := ⟨PathTreeVertex.root G v⟩
  exact ⟨{ preconnected := fun ω₁ ω₂ ↦
      (hreach ω₁.length ω₁ rfl).symm.trans (hreach ω₂.length ω₂ rfl) }, hacyc⟩

/-- The finite set of children of a vertex `ω` in Godsil's path tree `\mathcal{T}_v`. -/
noncomputable def pathTreeChildren [Fintype V] (G : SimpleGraph V) (v : V)
    (ω : PathTreeVertex G v) : Finset (PathTreeVertex G v) :=
  @Finset.filter _ (fun ω' : PathTreeVertex G v ↦ ω'.revSeq.tail = ω.revSeq)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `pathTreeChildren`. -/
theorem pathTreeChildren_def [Fintype V] (G : SimpleGraph V) (v : V) (ω : PathTreeVertex G v) :
    pathTreeChildren G v ω =
      @Finset.filter _ (fun ω' : PathTreeVertex G v ↦ ω'.revSeq.tail = ω.revSeq)
        (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_pathTreeChildren_iff [Fintype V] {G : SimpleGraph V} {v : V}
    {ω ω' : PathTreeVertex G v} :
    ω' ∈ pathTreeChildren G v ω ↔ ∃ u, ω'.revSeq = u :: ω.revSeq := by
  classical rw [pathTreeChildren_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (exists_cons_iff_tail_eq ω' ω).symm

lemma length_eq_succ_of_mem_pathTreeChildren [Fintype V] {G : SimpleGraph V} {v : V}
    {ω ω' : PathTreeVertex G v} (h : ω' ∈ pathTreeChildren G v ω) : ω'.length = ω.length + 1 := by
  obtain ⟨u, hu⟩ := mem_pathTreeChildren_iff.mp h; simp [PathTreeVertex.length_def, hu]

lemma ne_root_of_mem_pathTreeChildren [Fintype V] {G : SimpleGraph V} {v : V}
    {ω ω' : PathTreeVertex G v} (h : ω' ∈ pathTreeChildren G v ω) :
    ω' ≠ PathTreeVertex.root G v := by
  rw [PathTreeVertex.ne_root_iff_two_le_length, length_eq_succ_of_mem_pathTreeChildren h]
  have := ω.one_le_length; omega

lemma child_mem_pathTreeChildren [Fintype V] {G : SimpleGraph V} {v : V}
    (ω : PathTreeVertex G v) {u : V} (hu_notMem : u ∉ ω.revSeq) (hu_adj : G.Adj u ω.head) :
    ω.child hu_notMem hu_adj ∈ pathTreeChildren G v ω := mem_pathTreeChildren_iff.mpr ⟨u, rfl⟩

lemma neighborFinset_pathTree_root [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    (pathTree G v).neighborFinset (PathTreeVertex.root G v) =
      pathTreeChildren G v (PathTreeVertex.root G v) := by
  ext ω'; rw [mem_neighborFinset, pathTree_adj_iff, mem_pathTreeChildren_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hu⟩ ↦ ?_) id, Or.inr⟩
  have hlen := congrArg List.length hu
  have : 1 ≤ ω'.revSeq.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil ω'.ne_nil)
  simp only [PathTreeVertex.revSeq_root, List.length_cons, List.length_nil] at hlen; omega

lemma neighborFinset_pathTree_nonroot [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    {ω : PathTreeVertex G v} (h : ω ≠ PathTreeVertex.root G v) :
    (pathTree G v).neighborFinset ω = insert (ω.parent h) (pathTreeChildren G v ω) := by
  ext ω'; rw [mem_neighborFinset, pathTree_adj_iff, Finset.mem_insert, mem_pathTreeChildren_iff]
  refine ⟨fun h_adj ↦ h_adj.elim (fun ⟨_, hu⟩ ↦ Or.inl (PathTreeVertex.ext (by
    have t := congrArg List.tail hu; simpa using t.symm))) (fun ⟨u, hu⟩ ↦ Or.inr ⟨u, hu⟩),
    fun h_mem ↦ h_mem.elim
      (fun heq ↦ Or.inl ⟨ω.head, heq ▸ (List.cons_head_tail ω.ne_nil).symm⟩) Or.inr⟩

lemma parent_notMem_pathTreeChildren [Fintype V] {G : SimpleGraph V} {v : V}
    {ω : PathTreeVertex G v} (h : ω ≠ PathTreeVertex.root G v) :
    ω.parent h ∉ pathTreeChildren G v ω := fun hp ↦ by
  have := length_eq_succ_of_mem_pathTreeChildren hp; have := ω.length_parent h; omega

/-- The children of `ω` in `\mathcal{T}_v` biject with `{u ∈ N_G(ω.head) | u ∉ ω.revSeq}`. -/
lemma card_pathTreeChildren_eq_card_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (ω : PathTreeVertex G v) :
    (pathTreeChildren G v ω).card = ((G.neighborFinset ω.head).filter (· ∉ ω.revSeq)).card := by
  refine Finset.card_bij (fun ω' _ ↦ ω'.head) (fun ω' hω' ↦ ?_) (fun ω₁ h₁ ω₂ h₂ heq ↦ ?_)
    (fun u hu ↦ ?_)
  · obtain ⟨u, hu⟩ := mem_pathTreeChildren_iff.mp hω'
    have hh : ω'.head = u := by simp [PathTreeVertex.head_def, hu]
    have hnd := ω'.nodup; have hch := ω'.isChain; rw [hu, List.nodup_cons] at hnd; rw [hu] at hch
    exact hh ▸ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset ω.head u).mpr
      (hch.rel_head? (List.head?_eq_some_head ω.ne_nil)).symm, hnd.1⟩
  · obtain ⟨u₁, hu₁⟩ := mem_pathTreeChildren_iff.mp h₁
    obtain ⟨u₂, hu₂⟩ := mem_pathTreeChildren_iff.mp h₂
    have h1 : ω₁.head = u₁ := by simp [PathTreeVertex.head_def, hu₁]
    have h2 : ω₂.head = u₂ := by simp [PathTreeVertex.head_def, hu₂]
    exact PathTreeVertex.ext (by rw [hu₁, hu₂, ← h1, ← h2, heq])
  · obtain ⟨hadj, hnot⟩ := Finset.mem_filter.mp hu
    exact ⟨ω.child hnot ((G.mem_neighborFinset ω.head u).mp hadj).symm,
      child_mem_pathTreeChildren ω hnot _, rfl⟩

lemma card_pathTreeChildren_root [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (pathTreeChildren G v (PathTreeVertex.root G v)).card = G.degree v := by
  classical
  rw [card_pathTreeChildren_eq_card_filter, PathTreeVertex.head_root,
    ← G.card_neighborFinset_eq_degree]
  congr 1; ext u; simp only [Finset.mem_filter, PathTreeVertex.revSeq_root, List.mem_singleton,
    and_iff_left_iff_imp]; exact fun hu heq ↦ ((G.mem_neighborFinset v u).mp hu).ne heq.symm

lemma card_pathTreeChildren_nonroot_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} {ω : PathTreeVertex G v} (h : ω ≠ PathTreeVertex.root G v) :
    (pathTreeChildren G v ω).card ≤ G.degree ω.head - 1 := by
  classical
  rw [card_pathTreeChildren_eq_card_filter]
  have hp_mem := (G.mem_neighborFinset ω.head (ω.parent h).head).mpr (ω.adj_head_parent_head h)
  have hsub : (G.neighborFinset ω.head).filter (· ∉ ω.revSeq) ⊆
      (G.neighborFinset ω.head).erase (ω.parent h).head := fun u hu ↦ by
    obtain ⟨hadj, hnot⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hnot ?_, hadj⟩
    rw [heq, ← List.cons_head_tail ω.ne_nil]; exact List.mem_cons_of_mem _ (ω.parent h).head_mem
  exact (Finset.card_le_card hsub).trans (by
    rw [Finset.card_erase_of_mem hp_mem, G.card_neighborFinset_eq_degree])

/-- The root of `\mathcal{T}_v` has degree `G.degree v`. -/
theorem degree_pathTree_root [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (pathTree G v).degree (PathTreeVertex.root G v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_pathTree_root, card_pathTreeChildren_root]

/-- Every nonroot vertex `ω` of `\mathcal{T}_v` has degree `1 + #(children ω)`. -/
theorem degree_pathTree_nonroot_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {v : V} {ω : PathTreeVertex G v} (h : ω ≠ PathTreeVertex.root G v) :
    (pathTree G v).degree ω = 1 + (pathTreeChildren G v ω).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_pathTree_nonroot h,
    Finset.card_insert_of_notMem (parent_notMem_pathTreeChildren h), add_comm]

/-- Every nonroot vertex `ω` of `\mathcal{T}_v` has degree at most `G.degree ω.head`. -/
theorem degree_pathTree_nonroot [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} {ω : PathTreeVertex G v} (h : ω ≠ PathTreeVertex.root G v) :
    (pathTree G v).degree ω ≤ G.degree ω.head := by
  rw [degree_pathTree_nonroot_eq G h]
  have hp_pos : 1 ≤ G.degree ω.head := by
    rw [← G.card_neighborFinset_eq_degree, Finset.one_le_card]
    exact ⟨_, (G.mem_neighborFinset ω.head (ω.parent h).head).mpr (ω.adj_head_parent_head h)⟩
  have := card_pathTreeChildren_nonroot_le G h; omega

/-- The maximum degree of `\mathcal{T}_v` is at most the maximum degree of `G`. -/
theorem maxDegree_pathTree_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (pathTree G v).maxDegree ≤ G.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ _ fun ω ↦ ?_
  by_cases h : ω = PathTreeVertex.root G v
  · subst h; rw [degree_pathTree_root]; exact G.degree_le_maxDegree v
  · exact (degree_pathTree_nonroot G h).trans (G.degree_le_maxDegree ω.head)

end PathTree

end Papers.arxiv_2610_05722
