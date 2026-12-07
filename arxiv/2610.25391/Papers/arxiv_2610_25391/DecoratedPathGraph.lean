module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith

/-!
# Canonical Decorated Paths and Overlap Geometry

Defines canonical isolated decorated paths `DecoratedPathCand n k q` (`H_k`: a `k`-vertex path
with `q - 2` private leaves per spine vertex) on `Fin n`, proves exact graph/forbidden-edge
counts, and establishes mutual exclusion for overlapping candidates plus disjoint-union edge
counts (`arXiv:2610.25391v2`, `section/coupling-independence.tex`, lines 1479–1525).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.DecoratedPathCand`,
  `Papers.arxiv_2610_25391.DecoratedPathCand.spineSet`,
  `Papers.arxiv_2610_25391.DecoratedPathCand.verts`,
  `Papers.arxiv_2610_25391.DecoratedPathCand.graph`,
  `Papers.arxiv_2610_25391.DecoratedPathCand.forbiddenGraph`,
  `Papers.arxiv_2610_25391.IsIsolatedDecoratedPath`.
* `Papers.arxiv_2610_25391.DecoratedPathCand.graph_edgeSet_ncard`,
  `Papers.arxiv_2610_25391.DecoratedPathCand.forbiddenGraph_edgeSet_ncard`,
  `Papers.arxiv_2610_25391.not_isIsolatedDecoratedPath_and_of_not_disjoint`,
  `Papers.arxiv_2610_25391.sup_graph_edgeSet_ncard_of_disjoint`,
  `Papers.arxiv_2610_25391.disjoint_sup_graph_sup_forbiddenGraph_edgeSet`,
  `Papers.arxiv_2610_25391.sup_forbiddenGraph_edgeSet_ncard_of_disjoint`.

## Source correspondence

`section/coupling-independence.tex`, lines 1479–1525
(`prop:independence-lower-bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open SimpleGraph

/-! ### Canonical Decorated Paths and Edge Counts -/

/-- Canonical candidate isolated copy of `H_k` on `Fin n` (`k` spine vertices with `q - 2`
private leaves each, oriented so `spine 0 < spine ⟨k - 1, _⟩` when `0 < k`). -/
structure DecoratedPathCand (n k q : ℕ) where
  /-- Ordered spine vertices `v_0, ..., v_{k-1}`. -/
  spine : Fin k → Fin n
  /-- Private leaf sets `L_0, ..., L_{k-1}` of size `q - 2` attached to each spine vertex. -/
  leaves : Fin k → Finset (Fin n)
  /-- Spine vertices are pairwise distinct. -/
  spine_inj : Function.Injective spine
  /-- Canonical orientation breaking reversal symmetry. -/
  spine_orient : (hk : 0 < k) → spine ⟨0, hk⟩ < spine ⟨k - 1, Nat.sub_lt hk one_pos⟩
  /-- Each spine vertex has `q - 2` private leaves. -/
  leaves_card : ∀ i : Fin k, (leaves i).card = q - 2
  /-- Leaf sets at distinct spine indices are pairwise disjoint. -/
  leaves_disjoint : Pairwise fun i j ↦ Disjoint (leaves i) (leaves j)
  /-- Leaf sets are disjoint from all spine vertices. -/
  disjoint_leaves_spine : ∀ i : Fin k, Disjoint (leaves i) (Finset.univ.image spine)

@[ext]
theorem DecoratedPathCand.ext {n k q : ℕ} {c₁ c₂ : DecoratedPathCand n k q}
    (hs : c₁.spine = c₂.spine) (hl : c₁.leaves = c₂.leaves) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [DecoratedPathCand.mk.injEq]; exact ⟨hs, hl⟩

instance instDecidableEqDecoratedPathCand (n k q : ℕ) :
    DecidableEq (DecoratedPathCand n k q) := fun a b ↦
  decidable_of_iff (a.spine = b.spine ∧ a.leaves = b.leaves)
    ⟨fun h ↦ DecoratedPathCand.ext h.1 h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instFintypeDecoratedPathCand (n k q : ℕ) :
    Fintype (DecoratedPathCand n k q) :=
  Fintype.ofEquiv
    { p : (Fin k → Fin n) × (Fin k → Finset (Fin n)) //
      (∀ a b : Fin k, p.1 a = p.1 b → a = b) ∧
      (∀ hk : 0 < k, p.1 ⟨0, hk⟩ < p.1 ⟨k - 1, Nat.sub_lt hk one_pos⟩) ∧
      (∀ i : Fin k, (p.2 i).card = q - 2) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (p.2 i) (p.2 j)) ∧
      (∀ i : Fin k, Disjoint (p.2 i) (Finset.univ.image p.1)) }
    { toFun := fun p ↦
        { spine := p.1.1
          leaves := p.1.2
          spine_inj := fun _ _ h ↦ p.2.1 _ _ h
          spine_orient := p.2.2.1
          leaves_card := p.2.2.2.1
          leaves_disjoint := fun _ _ h ↦ p.2.2.2.2.1 _ _ h
          disjoint_leaves_spine := p.2.2.2.2.2 }
      invFun := fun c ↦
        ⟨(c.spine, c.leaves),
          fun _ _ h ↦ c.spine_inj h,
          c.spine_orient,
          c.leaves_card,
          fun _ _ h ↦ c.leaves_disjoint h,
          c.disjoint_leaves_spine⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

namespace DecoratedPathCand

/-- The finset of spine vertices of `c`. -/
def spineSet {n k q : ℕ} (c : DecoratedPathCand n k q) : Finset (Fin n) :=
  Finset.univ.image c.spine

lemma spineSet_def {n k q : ℕ} (c : DecoratedPathCand n k q) :
    c.spineSet = Finset.univ.image c.spine := by rfl

@[simp]
theorem mem_spineSet {n k q : ℕ} {c : DecoratedPathCand n k q} {v : Fin n} :
    v ∈ c.spineSet ↔ ∃ i : Fin k, c.spine i = v := by
  simp [spineSet]

theorem card_spineSet {n k q : ℕ} (c : DecoratedPathCand n k q) : c.spineSet.card = k := by
  rw [spineSet, Finset.card_image_of_injective _ c.spine_inj, Finset.card_univ, Fintype.card_fin]

/-- The full vertex set of `c` (spine vertices together with all private leaves). -/
def verts {n k q : ℕ} (c : DecoratedPathCand n k q) : Finset (Fin n) :=
  c.spineSet ∪ Finset.univ.biUnion c.leaves

lemma verts_def {n k q : ℕ} (c : DecoratedPathCand n k q) :
    c.verts = c.spineSet ∪ Finset.univ.biUnion c.leaves := by rfl

@[simp]
theorem mem_verts {n k q : ℕ} {c : DecoratedPathCand n k q} {v : Fin n} :
    v ∈ c.verts ↔ (∃ i : Fin k, c.spine i = v) ∨ (∃ i : Fin k, v ∈ c.leaves i) := by
  simp [verts, spineSet]

theorem spine_mem_verts {n k q : ℕ} (c : DecoratedPathCand n k q) (i : Fin k) :
    c.spine i ∈ c.verts :=
  mem_verts.mpr (Or.inl ⟨i, rfl⟩)

theorem leaf_mem_verts {n k q : ℕ} (c : DecoratedPathCand n k q) {i : Fin k} {l : Fin n}
    (hl : l ∈ c.leaves i) : l ∈ c.verts :=
  mem_verts.mpr (Or.inr ⟨i, hl⟩)

theorem card_verts {n k q : ℕ} (c : DecoratedPathCand n k q) (hq : 2 ≤ q) :
    c.verts.card = (q - 1) * k := by
  have hdisj : Disjoint c.spineSet (Finset.univ.biUnion c.leaves) :=
    Finset.disjoint_right.mpr fun v hv ↦ by
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hvi
  have hbi : (Finset.univ.biUnion c.leaves).card = k * (q - 2) := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ c.leaves_disjoint hij)]
    simp only [c.leaves_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [verts, Finset.card_union_of_disjoint hdisj, c.card_spineSet, hbi,
    show q - 1 = 1 + (q - 2) by omega, add_mul, one_mul, mul_comm k (q - 2)]

/-- The tree graph `H_k` on `Fin n` associated to `c`. -/
def graph {n k q : ℕ} (c : DecoratedPathCand n k q) : SimpleGraph (Fin n) where
  Adj u v :=
    (∃ (i : Fin k) (hi : i.1 + 1 < k),
      (u = c.spine i ∧ v = c.spine ⟨i.1 + 1, hi⟩) ∨
      (v = c.spine i ∧ u = c.spine ⟨i.1 + 1, hi⟩)) ∨
    (∃ i : Fin k, (u = c.spine i ∧ v ∈ c.leaves i) ∨ (v = c.spine i ∧ u ∈ c.leaves i))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨i, hi, h1 | h2⟩ | ⟨i, h1 | h2⟩
    · exact Or.inl ⟨i, hi, Or.inr h1⟩
    · exact Or.inl ⟨i, hi, Or.inl h2⟩
    · exact Or.inr ⟨i, Or.inr h1⟩
    · exact Or.inr ⟨i, Or.inl h2⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨i, hi, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨i, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩
    · have := congrArg Fin.val (c.spine_inj heq); dsimp at this; omega
    · have := congrArg Fin.val (c.spine_inj heq); dsimp at this; omega
    · exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩

theorem graph_adj_iff {n k q : ℕ} (c : DecoratedPathCand n k q) (u v : Fin n) :
    c.graph.Adj u v ↔
      (∃ (i : Fin k) (hi : i.1 + 1 < k),
        (u = c.spine i ∧ v = c.spine ⟨i.1 + 1, hi⟩) ∨
        (v = c.spine i ∧ u = c.spine ⟨i.1 + 1, hi⟩)) ∨
      (∃ i : Fin k, (u = c.spine i ∧ v ∈ c.leaves i) ∨ (v = c.spine i ∧ u ∈ c.leaves i)) := by
  rfl

theorem graph_adj_spine_succ {n k q : ℕ} (c : DecoratedPathCand n k q) (i : ℕ)
    (hi : i + 1 < k) : c.graph.Adj (c.spine ⟨i, by omega⟩) (c.spine ⟨i + 1, hi⟩) := by
  rw [c.graph_adj_iff]; exact Or.inl ⟨⟨i, by omega⟩, hi, Or.inl ⟨rfl, rfl⟩⟩

theorem graph_adj_spine_leaf {n k q : ℕ} (c : DecoratedPathCand n k q) (i : Fin k) {l : Fin n}
    (hl : l ∈ c.leaves i) : c.graph.Adj (c.spine i) l := by
  rw [c.graph_adj_iff]; exact Or.inr ⟨i, Or.inl ⟨rfl, hl⟩⟩

theorem mem_verts_of_graph_adj {n k q : ℕ} (c : DecoratedPathCand n k q) {u v : Fin n}
    (h : c.graph.Adj u v) : u ∈ c.verts ∧ v ∈ c.verts := by
  rcases (c.graph_adj_iff u v).mp h with
    ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩
  · exact ⟨c.spine_mem_verts i, c.spine_mem_verts ⟨i.1 + 1, hi⟩⟩
  · exact ⟨c.spine_mem_verts ⟨i.1 + 1, hi⟩, c.spine_mem_verts i⟩
  · exact ⟨c.spine_mem_verts i, c.leaf_mem_verts hl⟩
  · exact ⟨c.leaf_mem_verts hl, c.spine_mem_verts i⟩

/-- All non-`c.graph` edges on `Fin n` having at least one endpoint in `c.verts`. -/
def forbiddenGraph {n k q : ℕ} (c : DecoratedPathCand n k q) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u ∈ c.verts ∨ v ∈ c.verts) ∧ ¬ c.graph.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, fun hc ↦ h.2.2 hc.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem forbiddenGraph_adj_iff {n k q : ℕ} (c : DecoratedPathCand n k q) (u v : Fin n) :
    c.forbiddenGraph.Adj u v ↔ u ≠ v ∧ (u ∈ c.verts ∨ v ∈ c.verts) ∧ ¬ c.graph.Adj u v := by
  rfl

theorem disjoint_graph_forbiddenGraph_edgeSet {n k q : ℕ} (c : DecoratedPathCand n k q) :
    Disjoint c.graph.edgeSet c.forbiddenGraph.edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with | _ u v =>
    exact ((c.forbiddenGraph_adj_iff u v).mp he2).2.2 he1

private noncomputable def spineEdgeFinset {n k q : ℕ} (c : DecoratedPathCand n k q) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.image fun i : Fin (k - 1) ↦
    s(c.spine ⟨i.1, by omega⟩, c.spine ⟨i.1 + 1, by omega⟩)

private noncomputable def leafEdgeFinset {n k q : ℕ} (c : DecoratedPathCand n k q) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion fun i : Fin k ↦ (c.leaves i).image fun l ↦ s(c.spine i, l)

private lemma graph_edgeFinset_eq {n k q : ℕ} (c : DecoratedPathCand n k q) :
    (Set.toFinite c.graph.edgeSet).toFinset = spineEdgeFinset c ∪ leafEdgeFinset c := by
  classical
  ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.Finite.mem_toFinset, mem_edgeSet, Finset.mem_union, spineEdgeFinset,
      leafEdgeFinset, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
      c.graph_adj_iff, Sym2.eq_iff]
    constructor
    · rintro (⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩)
      · exact Or.inl ⟨⟨i.1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨⟨i.1, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, v, hl, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, u, hl, Or.inr ⟨rfl, rfl⟩⟩
    · rintro (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, l, hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · have hi : i.1 + 1 < k := by have := i.isLt; omega
        exact Or.inl ⟨⟨i.1, by omega⟩, hi, Or.inl ⟨rfl, rfl⟩⟩
      · have hi : i.1 + 1 < k := by have := i.isLt; omega
        exact Or.inl ⟨⟨i.1, by omega⟩, hi, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, Or.inl ⟨rfl, hl⟩⟩
      · exact Or.inr ⟨i, Or.inr ⟨rfl, hl⟩⟩

theorem graph_edgeSet_ncard {n k q : ℕ} (c : DecoratedPathCand n k q)
    (hk : 1 ≤ k) (hq : 2 ≤ q) : c.graph.edgeSet.ncard = (q - 1) * k - 1 := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), c.graph_edgeFinset_eq]
  have hdisj : Disjoint (spineEdgeFinset c) (leafEdgeFinset c) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1
    simp only [leafEdgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at he2
    obtain ⟨j, l, hl, heq⟩ := he2
    rcases Sym2.eq_iff.mp heq with ⟨_, hl'⟩ | ⟨_, hl'⟩ <;>
      exact Finset.disjoint_left.mp (c.disjoint_leaves_spine j) hl
        (hl' ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  have hsp : (spineEdgeFinset c).card = k - 1 := by
    rw [spineEdgeFinset, Finset.card_image_of_injective _ (fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by have := congrArg Fin.val (c.spine_inj h1); dsimp at this; omega)
      · have a1 := congrArg Fin.val (c.spine_inj h1)
        have a2 := congrArg Fin.val (c.spine_inj h2); dsimp at a1 a2; omega),
      Finset.card_univ, Fintype.card_fin]
  have hlf : (leafEdgeFinset c).card = k * (q - 2) := by
    rw [leafEdgeFinset, Finset.card_biUnion]
    · have hterm : ∀ i : Fin k, ((c.leaves i).image (fun l ↦ s(c.spine i, l))).card = q - 2 :=
        fun i ↦ by
          rw [Finset.card_image_of_injOn, c.leaves_card]
          intro l₁ hl₁ l₂ hl₂ h
          rcases Sym2.eq_iff.mp h with ⟨_, hl⟩ | ⟨_, h2⟩
          · exact hl
          · exact absurd (h2 ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
              (Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl₁)
      simp only [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
      obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨l₂, hl₂, heq⟩ := Finset.mem_image.mp he2
      rcases Sym2.eq_iff.mp heq with ⟨hsp', _⟩ | ⟨h1, _⟩
      · exact hij (c.spine_inj hsp'.symm)
      · exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl₁
          (h1 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [Finset.card_union_of_disjoint hdisj, hsp, hlf]
  have : (q - 1) * k = k + k * (q - 2) := by
    rw [show q - 1 = 1 + (q - 2) by omega, add_mul, one_mul, mul_comm k]
  omega

private lemma sym2_mem_image_prod_compl_iff {n : ℕ} (S : Finset (Fin n)) {u v : Fin n} :
    s(u, v) ∈ (S ×ˢ Sᶜ).image (fun p ↦ s(p.1, p.2)) ↔
      (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_compl, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨(u, v), ⟨hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), ⟨hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem forbiddenGraph_edgeSet_ncard {n k q : ℕ} (c : DecoratedPathCand n k q)
    (hk : 1 ≤ k) (hq : 2 ≤ q) :
    c.forbiddenGraph.edgeSet.ncard =
      (q - 1) * k * (n - (q - 1) * k) + ((q - 1) * k).choose 2 - ((q - 1) * k - 1) := by
  classical
  let E_in : Finset (Sym2 (Fin n)) :=
    Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ c.verts
  let E_cross : Finset (Sym2 (Fin n)) := (c.verts ×ˢ c.vertsᶜ).image fun p ↦ s(p.1, p.2)
  have hdisj : Disjoint E_in E_cross := by
    rw [Finset.disjoint_left]; intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
      have hin := (Finset.mem_filter.mp he1).2.2
      rcases (sym2_mem_image_prod_compl_iff c.verts).mp he2 with ⟨_, hv⟩ | ⟨_, hu⟩
      · exact hv (hin v (by simp))
      · exact hu (hin u (by simp))
  have hunion : (Set.toFinite (c.graph.edgeSet ∪ c.forbiddenGraph.edgeSet)).toFinset =
      E_in ∪ E_cross := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Set.Finite.mem_toFinset, Set.mem_union, mem_edgeSet, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
        c.forbiddenGraph_adj_iff, E_in, E_cross, sym2_mem_image_prod_compl_iff]
      constructor
      · rintro (hg | ⟨hne, hu | hv, _⟩)
        · have hm := c.mem_verts_of_graph_adj hg
          exact Or.inl ⟨hg.ne, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hm.1; exact hm.2]⟩
        · by_cases hv : v ∈ c.verts
          · exact Or.inl ⟨hne, fun w hw ↦ by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          · exact Or.inr (Or.inl ⟨hu, hv⟩)
        · by_cases hu : u ∈ c.verts
          · exact Or.inl ⟨hne, fun w hw ↦ by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          · exact Or.inr (Or.inr ⟨hv, hu⟩)
      · rintro (⟨hne, hall⟩ | (⟨hu, hv⟩ | ⟨hv, hu⟩))
        · by_cases hg : c.graph.Adj u v
          · exact Or.inl hg
          · exact Or.inr ⟨hne, Or.inl (hall u (by simp)), hg⟩
        · by_cases hg : c.graph.Adj u v
          · exact Or.inl hg
          · exact Or.inr ⟨fun heq ↦ hv (heq ▸ hu), Or.inl hu, hg⟩
        · by_cases hg : c.graph.Adj u v
          · exact Or.inl hg
          · exact Or.inr ⟨fun heq ↦ hu (heq ▸ hv), Or.inr hv, hg⟩
  have hEin : E_in.card = c.verts.card.choose 2 := by
    let S : Finset (Sym2 c.verts) := Finset.univ.filter fun e : Sym2 c.verts ↦ ¬ e.IsDiag
    have hbij : E_in.card = S.card := by
      refine (Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun b hb ↦ ?_)).symm
      · induction e using Sym2.ind with | _ a b =>
          have hnd : ¬ s(a, b).IsDiag := (Finset.mem_filter.mp he).2
          rw [Sym2.mk_isDiag_iff] at hnd
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun w hw ↦ ?_⟩
          · change ¬ s(a.1, b.1).IsDiag
            rw [Sym2.mk_isDiag_iff]
            exact fun h ↦ hnd (Subtype.ext h)
          · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact a.2; exact b.2]
      · induction b using Sym2.ind with | _ u v =>
          obtain ⟨hnd, hall⟩ := (Finset.mem_filter.mp hb).2
          rw [Sym2.mk_isDiag_iff] at hnd
          refine ⟨s(⟨u, hall u (by simp)⟩, ⟨v, hall v (by simp)⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [Sym2.mk_isDiag_iff]
          exact fun h ↦ hnd (congrArg Subtype.val h)
    rw [hbij, ← Fintype.card_of_subtype S (fun e ↦ Finset.mem_filter.trans
      (and_iff_right (Finset.mem_univ e))), Sym2.card_subtype_not_diag, Fintype.card_coe]
  have hEcross : E_cross.card = c.verts.card * (n - c.verts.card) := by
    dsimp only [E_cross]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_compl, Fintype.card_fin]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_compl] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1) hp₂.2
  have hsum : c.graph.edgeSet.ncard + c.forbiddenGraph.edgeSet.ncard =
      (q - 1) * k * (n - (q - 1) * k) + ((q - 1) * k).choose 2 := by
    rw [← Set.ncard_union_eq c.disjoint_graph_forbiddenGraph_edgeSet
        (Set.toFinite _) (Set.toFinite _),
      Set.ncard_eq_toFinset_card _ (Set.toFinite _), hunion, Finset.card_union_of_disjoint hdisj,
      hEin, hEcross, c.card_verts hq]
    omega
  rw [c.graph_edgeSet_ncard hk hq] at hsum; omega

end DecoratedPathCand

/-! ### Isolated Decorated Paths and Overlap Geometry -/

/-- Predicate stating that `c` appears as an isolated induced copy of `H_k` in `G`. -/
def IsIsolatedDecoratedPath {n k q : ℕ} (G : SimpleGraph (Fin n))
    (c : DecoratedPathCand n k q) : Prop :=
  c.graph ≤ G ∧ Disjoint c.forbiddenGraph G

lemma isIsolatedDecoratedPath_def {n k q : ℕ} (G : SimpleGraph (Fin n))
    (c : DecoratedPathCand n k q) :
    IsIsolatedDecoratedPath G c = (c.graph ≤ G ∧ Disjoint c.forbiddenGraph G) := by rfl

theorem isIsolatedDecoratedPath_iff {n k q : ℕ} (G : SimpleGraph (Fin n))
    (c : DecoratedPathCand n k q) :
    IsIsolatedDecoratedPath G c ↔ c.graph ≤ G ∧ Disjoint c.forbiddenGraph G := Iff.rfl

theorem isIsolatedDecoratedPath_iff_edgeSet {n k q : ℕ} (G : SimpleGraph (Fin n))
    (c : DecoratedPathCand n k q) :
    IsIsolatedDecoratedPath G c ↔ c.graph ≤ G ∧ Disjoint c.forbiddenGraph.edgeSet G.edgeSet := by
  rw [isIsolatedDecoratedPath_iff, SimpleGraph.disjoint_edgeSet]

theorem mem_verts_of_adj_of_isIsolated {n k q : ℕ} {G : SimpleGraph (Fin n)}
    {c : DecoratedPathCand n k q} (hc : IsIsolatedDecoratedPath G c) {u v : Fin n}
    (hadj : G.Adj u v) (hu : u ∈ c.verts) : c.graph.Adj u v ∧ v ∈ c.verts := by
  by_cases hg : c.graph.Adj u v
  · exact ⟨hg, (c.mem_verts_of_graph_adj hg).2⟩
  · exact absurd ((c.forbiddenGraph_adj_iff u v).mpr ⟨hadj.ne, Or.inl hu, hg⟩)
      (fun hf ↦ hc.2.le_bot ⟨hf, hadj⟩)

theorem adj_iff_of_mem_verts {n k q : ℕ} {G : SimpleGraph (Fin n)}
    {c : DecoratedPathCand n k q} (hc : IsIsolatedDecoratedPath G c) {u v : Fin n}
    (huv : u ∈ c.verts ∨ v ∈ c.verts) : G.Adj u v ↔ c.graph.Adj u v := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ hc.1 h⟩
  rcases huv with hu | hv
  · exact (mem_verts_of_adj_of_isIsolated hc hadj hu).1
  · exact (mem_verts_of_adj_of_isIsolated hc hadj.symm hv).1.symm

private lemma graph_walk_spine_zero {n k q : ℕ} (c : DecoratedPathCand n k q) (hk : 0 < k) :
    ∀ {v : Fin n}, v ∈ c.verts → Nonempty (c.graph.Walk (c.spine ⟨0, hk⟩) v) := by
  have hsp : ∀ m : ℕ, (hm : m < k) → Nonempty (c.graph.Walk (c.spine ⟨0, hk⟩) (c.spine ⟨m, hm⟩)) :=
    fun m hm ↦ by
      induction m with
      | zero => exact ⟨Walk.nil⟩
      | succ m ih =>
          obtain ⟨p⟩ := ih (by omega)
          exact ⟨p.concat (c.graph_adj_spine_succ m hm)⟩
  intro v hv
  rcases c.mem_verts.mp hv with ⟨i, rfl⟩ | ⟨i, hl⟩
  · exact hsp i.1 i.isLt
  · obtain ⟨p⟩ := hsp i.1 i.isLt
    exact ⟨p.concat (c.graph_adj_spine_leaf i hl)⟩

private lemma verts_subset_of_walk_isIsolated {n k q : ℕ} {G : SimpleGraph (Fin n)}
    {c₁ c₂ : DecoratedPathCand n k q} (h1 : c₁.graph ≤ G) (h2 : IsIsolatedDecoratedPath G c₂)
    {u v : Fin n} (p : c₁.graph.Walk u v) (hu : u ∈ c₂.verts) : v ∈ c₂.verts := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (mem_verts_of_adj_of_isIsolated h2 (h1 hadj) hu).2

private lemma leaf_neighborSet {n k q : ℕ} (c : DecoratedPathCand n k q) {i : Fin k} {l : Fin n}
    (hl : l ∈ c.leaves i) : c.graph.neighborSet l = {c.spine i} := by
  ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, c.graph_adj_iff]
  refine ⟨?_, fun h ↦ h ▸ Or.inr ⟨i, Or.inr ⟨rfl, hl⟩⟩⟩
  rintro (⟨j, _, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨j, ⟨h1, _⟩ | ⟨rfl, hj⟩⟩)
  · exact absurd (h1 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      (Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl)
  · exact absurd (h1 ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl)
  · exact absurd (h1 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      (Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl)
  · by_cases hij : i = j
    · subst hij; rfl
    · exact absurd hj (Finset.disjoint_left.mp (c.leaves_disjoint hij) hl)

private lemma spine_neighborSet_ncard {n k q : ℕ} (c : DecoratedPathCand n k q) (i : Fin k) :
    (c.graph.neighborSet (c.spine i)).ncard =
      (q - 2) + (if 0 < i.1 then 1 else 0) + (if i.1 + 1 < k then 1 else 0) := by
  classical
  let prev : Finset (Fin n) := if h0 : 0 < i.1 then {c.spine ⟨i.1 - 1, by omega⟩} else ∅
  let next : Finset (Fin n) := if h1 : i.1 + 1 < k then {c.spine ⟨i.1 + 1, h1⟩} else ∅
  have heq : (Set.toFinite (c.graph.neighborSet (c.spine i))).toFinset =
      c.leaves i ∪ prev ∪ next := by
    ext w
    simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, c.graph_adj_iff,
      Finset.mem_union]
    constructor
    · rintro (⟨j, hj, ⟨h1, rfl⟩ | ⟨rfl, h1⟩⟩ | ⟨j, ⟨h1, hl⟩ | ⟨_, hl⟩⟩)
      · have hij : i = j := c.spine_inj h1; subst hij
        exact Or.inr (by simp [next, hj])
      · have hij : i.1 = j.1 + 1 := congrArg Fin.val (c.spine_inj h1)
        have h0 : 0 < i.1 := by omega
        exact Or.inl (Or.inr (by simp [prev, h0, show j = ⟨i.1 - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]))
      · rw [← c.spine_inj h1] at hl; exact Or.inl (Or.inl hl)
      · exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (Finset.disjoint_left.mp (c.disjoint_leaves_spine j) hl)
    · rintro ((hl | hp) | hn)
      · exact Or.inr ⟨i, Or.inl ⟨rfl, hl⟩⟩
      · by_cases h0 : 0 < i.1
        · simp only [prev, h0, ↓reduceDIte, Finset.mem_singleton] at hp; subst hp
          exact Or.inl ⟨⟨i.1 - 1, by omega⟩, by dsimp; omega,
            Or.inr ⟨rfl, congrArg c.spine (Fin.ext (by dsimp; omega))⟩⟩
        · simp [prev, h0] at hp
      · by_cases h1 : i.1 + 1 < k
        · simp only [next, h1, ↓reduceDIte, Finset.mem_singleton] at hn; subst hn
          exact Or.inl ⟨i, h1, Or.inl ⟨rfl, rfl⟩⟩
        · simp [next, h1] at hn
  have hd1 : Disjoint (c.leaves i) prev := Finset.disjoint_left.mpr fun w hw hp ↦ by
    by_cases h0 : 0 < i.1
    · simp only [prev, h0, ↓reduceDIte, Finset.mem_singleton] at hp; subst hp
      exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hw
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · simp [prev, h0] at hp
  have hd2 : Disjoint (c.leaves i ∪ prev) next := Finset.disjoint_left.mpr fun w hw hn ↦ by
    by_cases h1 : i.1 + 1 < k
    · simp only [next, h1, ↓reduceDIte, Finset.mem_singleton] at hn; subst hn
      rcases Finset.mem_union.mp hw with hl | hp
      · exact Finset.disjoint_left.mp (c.disjoint_leaves_spine i) hl
          (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases h0 : 0 < i.1
        · simp only [prev, h0, ↓reduceDIte, Finset.mem_singleton] at hp
          have := congrArg Fin.val (c.spine_inj hp); dsimp at this; omega
        · simp [prev, h0] at hp
    · simp [next, h1] at hn
  have hpc : prev.card = if 0 < i.1 then 1 else 0 := by
    by_cases h0 : 0 < i.1 <;> simp [prev, h0]
  have hnc : next.card = if i.1 + 1 < k then 1 else 0 := by
    by_cases h1 : i.1 + 1 < k <;> simp [next, h1]
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), heq,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, c.leaves_card, hpc, hnc]

private lemma eq_of_graph_eq {n k q : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q)
    {c₁ c₂ : DecoratedPathCand n k q} (hg : c₁.graph = c₂.graph) : c₁ = c₂ := by
  have hk0 : 0 < k := by omega
  have hdeg_eq : ∀ v : Fin n, (c₁.graph.neighborSet v).ncard = (c₂.graph.neighborSet v).ncard :=
    fun v ↦ congrArg (fun G : SimpleGraph (Fin n) ↦ (G.neighborSet v).ncard) hg
  have hspine_ge : ∀ (c : DecoratedPathCand n k q) (i : Fin k),
      2 ≤ (c.graph.neighborSet (c.spine i)).ncard := fun c i ↦ by
    rw [spine_neighborSet_ncard c i]; have hi := i.isLt
    by_cases h0 : 0 < i.1 <;> by_cases h1 : i.1 + 1 < k <;> simp [h0, h1] <;> omega
  have hleaf_one : ∀ (c : DecoratedPathCand n k q) {i : Fin k} {l : Fin n},
      l ∈ c.leaves i → (c.graph.neighborSet l).ncard = 1 := fun c {i l} hl ↦ by
    rw [leaf_neighborSet c hl, Set.ncard_singleton]
  have hmem_v : ∀ (c : DecoratedPathCand n k q) {v : Fin n},
      1 ≤ (c.graph.neighborSet v).ncard → v ∈ c.verts := fun c {v} hv ↦ by
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero
      (show (c.graph.neighborSet v).ncard ≠ 0 by omega)
    exact (c.mem_verts_of_graph_adj hw).1
  have hEnd : ∀ i : Fin k, i.1 = 0 ∨ i.1 = k - 1 →
      ∃ j : Fin k, c₁.spine i = c₂.spine j ∧ (j.1 = 0 ∨ j.1 = k - 1) := by
    intro i hi
    have hc1 : (c₁.graph.neighborSet (c₁.spine i)).ncard = q - 1 := by
      rw [spine_neighborSet_ncard c₁ i]
      rcases hi with h | h
      · simp [h, show 1 < k by omega]; omega
      · simp [h, show 0 < k - 1 by omega, show ¬ (k - 1 + 1 < k) by omega]; omega
    have hmem2 : c₁.spine i ∈ c₂.verts := hmem_v c₂ (by rw [← hdeg_eq, hc1]; omega)
    rcases c₂.mem_verts.mp hmem2 with ⟨j, hj⟩ | ⟨j, hl⟩
    · refine ⟨j, hj.symm, ?_⟩
      have hc2 := (hdeg_eq (c₁.spine i)).symm.trans hc1
      rw [← hj, spine_neighborSet_ncard c₂ j] at hc2
      by_contra hnot
      have h0 : 0 < j.1 := by omega
      have h1 : j.1 + 1 < k := by omega
      simp [h0, h1] at hc2; omega
    · exact absurd ((hdeg_eq (c₁.spine i)).symm.trans hc1)
        (by rw [hleaf_one c₂ hl]; omega)
  obtain ⟨j0, hj0, hj0_end⟩ := hEnd ⟨0, hk0⟩ (Or.inl rfl)
  obtain ⟨jk, hjk, hjk_end⟩ := hEnd ⟨k - 1, by omega⟩ (Or.inr rfl)
  have hj_ne : j0 ≠ jk := fun h ↦ by
    have := c₁.spine_inj (hj0.trans (congrArg c₂.spine h) |>.trans hjk.symm)
    have := congrArg Fin.val this; dsimp at this; omega
  have hsp0 : c₁.spine ⟨0, hk0⟩ = c₂.spine ⟨0, hk0⟩ := by
    rcases hj0_end with h0 | hk1
    · rw [hj0, show j0 = ⟨0, hk0⟩ from Fin.ext h0]
    · rcases hjk_end with h0' | hk1'
      · exfalso
        have ho1 := c₁.spine_orient hk0
        have ho2 := c₂.spine_orient hk0
        rw [hj0, show j0 = ⟨k - 1, by omega⟩ from Fin.ext hk1,
          hjk, show jk = ⟨0, hk0⟩ from Fin.ext h0'] at ho1
        exact ho1.not_gt ho2
      · exact absurd (Fin.ext (hk1.trans hk1'.symm)) hj_ne
  have hsp_all : ∀ m : ℕ, (hm : m < k) → c₁.spine ⟨m, hm⟩ = c₂.spine ⟨m, hm⟩ := fun m hm ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact hsp0
      · have hm1 : m - 1 < k := by omega
        have hprev := ih (m - 1) (by omega) hm1
        have hadj1 : c₁.spine ⟨m, hm⟩ ∈ c₁.graph.neighborSet (c₁.spine ⟨m - 1, hm1⟩) := by
          simpa [SimpleGraph.mem_neighborSet, show m - 1 + 1 = m by omega] using
            c₁.graph_adj_spine_succ (m - 1) (by omega)
        have hadj2 : c₁.spine ⟨m, hm⟩ ∈ c₂.graph.neighborSet (c₂.spine ⟨m - 1, hm1⟩) := by
          rw [← hprev, ← hg]; exact hadj1
        have hdeg2 : 2 ≤ (c₂.graph.neighborSet (c₁.spine ⟨m, hm⟩)).ncard := by
          rw [← hdeg_eq]; exact hspine_ge c₁ ⟨m, hm⟩
        rcases (c₂.graph_adj_iff (c₂.spine ⟨m - 1, hm1⟩) (c₁.spine ⟨m, hm⟩)).mp hadj2 with
          ⟨j, hj, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ | ⟨j, ⟨_, hl⟩ | ⟨_, hl⟩⟩
        · have hij : (⟨m - 1, hm1⟩ : Fin k) = j := c₂.spine_inj h1
          have hjval : j.1 + 1 = m := by have := congrArg Fin.val hij; dsimp at this; omega
          exact h2.trans (congrArg c₂.spine (Fin.ext hjval))
        · have hij : m - 1 = j.1 + 1 := congrArg Fin.val (c₂.spine_inj h1)
          exfalso
          have hjlt : j.1 < k := j.isLt
          have hjeq := ih j.1 (by omega) hjlt
          have hsp_inj := c₁.spine_inj (hjeq.trans h2.symm)
          have := congrArg Fin.val hsp_inj; dsimp at this; omega
        · exact absurd (hleaf_one c₂ hl) (by omega)
        · exact absurd (Finset.mem_image.mpr ⟨⟨m - 1, hm1⟩, Finset.mem_univ _, rfl⟩)
            (Finset.disjoint_left.mp (c₂.disjoint_leaves_spine j) hl)
  have hsp_fun : c₁.spine = c₂.spine := funext fun i ↦ hsp_all i.1 i.isLt
  refine DecoratedPathCand.ext hsp_fun (funext fun i ↦ ?_)
  ext l; constructor
  · intro hl
    have hadj : c₂.graph.Adj (c₂.spine i) l := by
      rw [← hg, ← hsp_fun]; exact c₁.graph_adj_spine_leaf i hl
    rcases (c₂.graph_adj_iff (c₂.spine i) l).mp hadj with
      ⟨j, hj, ⟨_, h2⟩ | ⟨h2, _⟩⟩ | ⟨j, ⟨h1, hl2⟩ | ⟨_, hl2⟩⟩
    · exfalso; have h2v := hleaf_one c₁ hl; rw [hdeg_eq, h2] at h2v
      have := hspine_ge c₂ ⟨j.1 + 1, hj⟩; omega
    · exfalso; have h2v := hleaf_one c₁ hl; rw [hdeg_eq, h2] at h2v
      have := hspine_ge c₂ j; omega
    · rwa [← c₂.spine_inj h1] at hl2
    · exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        (Finset.disjoint_left.mp (c₂.disjoint_leaves_spine j) hl2)
  · intro hl
    have hadj : c₁.graph.Adj (c₁.spine i) l := by
      rw [hg, hsp_fun]; exact c₂.graph_adj_spine_leaf i hl
    rcases (c₁.graph_adj_iff (c₁.spine i) l).mp hadj with
      ⟨j, hj, ⟨_, h2⟩ | ⟨h2, _⟩⟩ | ⟨j, ⟨h1, hl1⟩ | ⟨_, hl1⟩⟩
    · exfalso; have h2v := hleaf_one c₂ hl; rw [← hdeg_eq, h2] at h2v
      have := hspine_ge c₁ ⟨j.1 + 1, hj⟩; omega
    · exfalso; have h2v := hleaf_one c₂ hl; rw [← hdeg_eq, h2] at h2v
      have := hspine_ge c₁ j; omega
    · rwa [← c₁.spine_inj h1] at hl1
    · exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        (Finset.disjoint_left.mp (c₁.disjoint_leaves_spine j) hl1)

theorem not_isIsolatedDecoratedPath_and_of_not_disjoint {n k q : ℕ} (hk : 3 ≤ k) (hq : 3 ≤ q)
    {c₁ c₂ : DecoratedPathCand n k q} (hc : c₁ ≠ c₂) (hnd : ¬ Disjoint c₁.verts c₂.verts)
    (G : SimpleGraph (Fin n)) :
    ¬ (IsIsolatedDecoratedPath G c₁ ∧ IsIsolatedDecoratedPath G c₂) := by
  rintro ⟨h1, h2⟩
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨v₀, hv₀1, hv₀2⟩ := hnd
  have hk0 : 0 < k := by omega
  have hsub12 : c₁.verts ⊆ c₂.verts := fun x hx ↦ by
    obtain ⟨p1⟩ := graph_walk_spine_zero c₁ hk0 hv₀1
    obtain ⟨p2⟩ := graph_walk_spine_zero c₁ hk0 hx
    exact verts_subset_of_walk_isIsolated h1.1 h2 (p1.reverse.append p2) hv₀2
  have hsub21 : c₂.verts ⊆ c₁.verts := fun x hx ↦ by
    obtain ⟨p1⟩ := graph_walk_spine_zero c₂ hk0 hv₀2
    obtain ⟨p2⟩ := graph_walk_spine_zero c₂ hk0 hx
    exact verts_subset_of_walk_isIsolated h2.1 h1 (p1.reverse.append p2) hv₀1
  have hg : c₁.graph = c₂.graph := by
    ext u v
    constructor
    · intro hadj
      exact (adj_iff_of_mem_verts h2 (Or.inl (hsub12 (c₁.mem_verts_of_graph_adj hadj).1))).mp
        (h1.1 hadj)
    · intro hadj
      exact (adj_iff_of_mem_verts h1 (Or.inl (hsub21 (c₂.mem_verts_of_graph_adj hadj).1))).mp
        (h2.1 hadj)
  exact hc (eq_of_graph_eq hk hq hg)

theorem sup_graph_edgeSet_ncard_of_disjoint {n k q : ℕ} {c₁ c₂ : DecoratedPathCand n k q}
    (hk : 1 ≤ k) (hq : 2 ≤ q) (hdisj : Disjoint c₁.verts c₂.verts) :
    (c₁.graph ⊔ c₂.graph).edgeSet.ncard = 2 * ((q - 1) * k - 1) := by
  have hd : Disjoint c₁.graph.edgeSet c₂.graph.edgeSet := Set.disjoint_left.mpr fun e he1 he2 ↦ by
    induction e using Sym2.ind with | _ u v =>
      exact Finset.disjoint_left.mp hdisj (c₁.mem_verts_of_graph_adj he1).1
        (c₂.mem_verts_of_graph_adj he2).1
  rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    c₁.graph_edgeSet_ncard hk hq, c₂.graph_edgeSet_ncard hk hq]; omega

theorem disjoint_sup_graph_sup_forbiddenGraph_edgeSet {n k q : ℕ}
    {c₁ c₂ : DecoratedPathCand n k q} (hdisj : Disjoint c₁.verts c₂.verts) :
    Disjoint (c₁.graph ⊔ c₂.graph).edgeSet (c₁.forbiddenGraph ⊔ c₂.forbiddenGraph).edgeSet := by
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sup, Set.disjoint_left]
  intro e hg hf
  induction e using Sym2.ind with | _ u v =>
    rcases hg with hg1 | hg2 <;> rcases hf with hf1 | hf2
    · exact (c₁.forbiddenGraph_adj_iff u v).mp hf1 |>.2.2 hg1
    · have hm := (c₁.mem_verts_of_graph_adj hg1)
      rcases ((c₂.forbiddenGraph_adj_iff u v).mp hf2).2.1 with h | h <;>
        [exact Finset.disjoint_left.mp hdisj hm.1 h;
         exact Finset.disjoint_left.mp hdisj hm.2 h]
    · have hm := (c₂.mem_verts_of_graph_adj hg2)
      rcases ((c₁.forbiddenGraph_adj_iff u v).mp hf1).2.1 with h | h <;>
        [exact Finset.disjoint_right.mp hdisj hm.1 h;
         exact Finset.disjoint_right.mp hdisj hm.2 h]
    · exact (c₂.forbiddenGraph_adj_iff u v).mp hf2 |>.2.2 hg2

theorem sup_forbiddenGraph_edgeSet_ncard_of_disjoint {n k q : ℕ}
    {c₁ c₂ : DecoratedPathCand n k q} (hq : 2 ≤ q) (hdisj : Disjoint c₁.verts c₂.verts) :
    (c₁.forbiddenGraph ⊔ c₂.forbiddenGraph).edgeSet.ncard + ((q - 1) * k) ^ 2 =
      c₁.forbiddenGraph.edgeSet.ncard + c₂.forbiddenGraph.edgeSet.ncard := by
  classical
  let E_inter : Finset (Sym2 (Fin n)) := (c₁.verts ×ˢ c₂.verts).image fun p ↦ s(p.1, p.2)
  have hinter : (c₁.forbiddenGraph.edgeSet ∩ c₂.forbiddenGraph.edgeSet) = (E_inter : Set _) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Set.mem_inter_iff, mem_edgeSet, c₁.forbiddenGraph_adj_iff,
        c₂.forbiddenGraph_adj_iff, Finset.mem_coe, E_inter, Finset.mem_image, Finset.mem_product,
        Sym2.eq_iff]
      constructor
      · rintro ⟨⟨_, hu1 | hv1, _⟩, ⟨_, hu2 | hv2, _⟩⟩
        · exact absurd hu2 (Finset.disjoint_left.mp hdisj hu1)
        · exact ⟨(u, v), ⟨hu1, hv2⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(v, u), ⟨hv1, hu2⟩, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd hv2 (Finset.disjoint_left.mp hdisj hv1)
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
          exact ⟨⟨hne, Or.inl ha, fun hg ↦ Finset.disjoint_left.mp hdisj
            (c₁.mem_verts_of_graph_adj hg).2 hb⟩,
            ⟨hne, Or.inr hb, fun hg ↦ Finset.disjoint_left.mp hdisj
              ha (c₂.mem_verts_of_graph_adj hg).1⟩⟩
        · have hne : b ≠ a := fun h ↦ Finset.disjoint_right.mp hdisj hb (h ▸ ha)
          exact ⟨⟨hne, Or.inr ha, fun hg ↦ Finset.disjoint_left.mp hdisj
            (c₁.mem_verts_of_graph_adj hg).1 hb⟩,
            ⟨hne, Or.inl hb, fun hg ↦ Finset.disjoint_left.mp hdisj
              ha (c₂.mem_verts_of_graph_adj hg).2⟩⟩
  have hEinter : E_inter.card = ((q - 1) * k) ^ 2 := by
    dsimp only [E_inter]
    rw [Finset.card_image_of_injOn, Finset.card_product, c₁.card_verts hq, c₂.card_verts hq, sq]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1) (Finset.disjoint_right.mp hdisj hp₂.2)
  rw [SimpleGraph.edgeSet_sup, ← Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _)
      (Set.toFinite _), hinter, Set.ncard_coe_finset, hEinter]

end Papers.arxiv_2610_25391
