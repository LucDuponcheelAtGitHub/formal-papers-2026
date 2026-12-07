module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.CaterpillarSpine

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Eternal Vertex Cover Reconfiguration on Caterpillar Halin Graphs (Section 5, Part 2 & Appendix)

This module formalizes the repaired Algorithm 2 together with the structural and reconfiguration
lemmas of Section 5 and the Appendix of Babu, Ghosal, and Simoes,
*Eternal Vertex Cover Problem on Halin Graphs* (`arXiv:2607.23155`):

* **Repaired Algorithm 2** (`algo:main`, `main.tex:875-894`): `algo2F`, `algo2P1`, `algo2Q1`,
  `algo2C1`, `algo2P2`, `algo2Q2`, `algo2C2`, `algo2Class` (repaired to include `r` in `F`
  when `r ∉ S` and `c(r)` has a cycle neighbor in `S`).
* **Observation `obs:f_in_c1`** (`main.tex:901-903`): `algo2_far_mem_C1_and_root_mem_C2`.
* **Claim `clm:classes_of_same_size`** (`main.tex:926-944`): `algo2_isVertexCover_and_same_size`.
* **Lemma `lem:neighbour_of_child_of_hole_in_C1`** (`main.tex:905-922`):
  `algo2_unocc_cycle_neighbor_C1` and `algo2_unocc_cycle_neighbor_C2`.
* **Definition `def:spinemovements`** (`main.tex:952-961`) and **Lemmas `lem:fullspinemove`,
  `lem:splitspinemove`, `lem:spiltcyclemove`** (`main.tex:964-1709`, Appendix): both `C₁ → C₂`
  and `C₂ → C₁` directions proved explicitly.

The main theorems (`clm:caterpillarproof`, `lem:size_of_c1`, and `thm:main_caterpillar_bound`)
follow in `CaterpillarBounds.lean`.
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-! ### 1. Repaired Algorithm 2, Observation `obs:f_in_c1`, Claim `clm:classes_of_same_size`,
and Lemma `lem:neighbour_of_child_of_hole_in_C1` -/

section Algo2Definitions

variable {V : Type*}

/-- Repaired set `F'` of Algorithm 2 (`main.tex:884`): adds `v ∈ P(T) \ (S ∪ {f})` whenever
either (`v ≠ r` and `v` has at least two cycle neighbors) or (`c(v)` has a cycle neighbor in `S`).
Including `r` under the second clause resolves the uncovered-edge counterexample
`algo2Literal_not_isVertexCover_counterexample` while preserving `|C₁| ≤ (4/3)|S|`. -/
def algo2F {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | ∃ (i : Fin sp.len) (hi : i.val + 1 < sp.len),
      v = sp.vert i ∧ v ∉ S ∧ v ≠ sp.far ∧
      ((v ≠ sp.root ∧ ∃ t₁ t₂ : ZMod H.cycleLen, t₁ ≠ t₂ ∧
          H.tree.Adj v (H.cycle t₁) ∧ H.tree.Adj v (H.cycle t₂)) ∨
       (∃ t : ZMod H.cycleLen,
          H.tree.Adj (sp.vert ⟨i.val + 1, hi⟩) (H.cycle t) ∧ H.cycle t ∈ S)) }

/-- Spine guards `P₁ = (P(T) ∩ S) ∪ F' ∪ {f}` of configuration `C₁` (`main.tex:885`). -/
def algo2P1 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | (IsTreeInternal H.tree v ∧ v ∈ S) ∨ v ∈ algo2F sp S ∨ v = sp.far }

/-- Cycle guards `Q₁ = V(C) ∩ S` of configuration `C₁` (`main.tex:885`). -/
def algo2Q1 (H : HalinGraph V) (S : Set V) : Set V :=
  { v | IsTreeLeaf H.tree v ∧ v ∈ S }

/-- First configuration `C₁ = P₁ ∪ Q₁` of Algorithm 2 (`main.tex:886`). -/
def algo2C1 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  algo2P1 sp S ∪ algo2Q1 H S

/-- Spine guards `P₂ = { v ∈ P(T) | parent(v) ∈ P₁ } ∪ {r}` of `C₂` (`main.tex:887`). -/
def algo2P2 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | v = sp.root ∨ ∃ (i : Fin sp.len) (hi : 0 < i.val),
      v = sp.vert i ∧ sp.vert ⟨i.val - 1, by omega⟩ ∈ algo2P1 sp S }

/-- Cycle guards `Q₂ = { c_{i+1} | c_i ∈ C₁ ∩ V(C) }` of `C₂` (`main.tex:888`). -/
def algo2Q2 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | ∃ i : ZMod H.cycleLen, v = H.cycle (i + 1) ∧ H.cycle i ∈ algo2C1 sp S }

/-- Second configuration `C₂ = P₂ ∪ Q₂` of Algorithm 2 (`main.tex:889`). -/
def algo2C2 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  algo2P2 sp S ∪ algo2Q2 sp S

/-- Two-configuration eternal vertex cover class `𝒞 = {C₁, C₂}` (`main.tex:890`). -/
def algo2Class {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set (Set V) :=
  {algo2C1 sp S, algo2C2 sp S}

/-- Membership characterization for `algo2F`. -/
theorem mem_algo2F_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) {v : V} :
    v ∈ algo2F sp S ↔
      ∃ (i : Fin sp.len) (hi : i.val + 1 < sp.len), v = sp.vert i ∧ v ∉ S ∧ v ≠ sp.far ∧
        ((v ≠ sp.root ∧ ∃ t₁ t₂ : ZMod H.cycleLen, t₁ ≠ t₂ ∧
            H.tree.Adj v (H.cycle t₁) ∧ H.tree.Adj v (H.cycle t₂)) ∨
         (∃ t : ZMod H.cycleLen, H.tree.Adj (sp.vert ⟨i.val + 1, hi⟩) (H.cycle t) ∧
            H.cycle t ∈ S)) := by exact Iff.rfl

/-- Membership characterization for `algo2P1`. -/
theorem mem_algo2P1_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) {v : V} :
    v ∈ algo2P1 sp S ↔ (IsTreeInternal H.tree v ∧ v ∈ S) ∨ v ∈ algo2F sp S ∨ v = sp.far := by
  exact Iff.rfl

/-- Membership characterization for `algo2C1`. -/
theorem mem_algo2C1_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) {v : V} :
    v ∈ algo2C1 sp S ↔ v ∈ algo2P1 sp S ∨ (IsTreeLeaf H.tree v ∧ v ∈ S) := by exact Iff.rfl

/-- Membership characterization for `algo2Class`. -/
theorem mem_algo2Class_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) {C : Set V} :
    C ∈ algo2Class sp S ↔ C = algo2C1 sp S ∨ C = algo2C2 sp S := by exact Iff.rfl

/-- Equality of `algo2Class` with the pair `{algo2C1, algo2C2}`. -/
theorem algo2Class_eq {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) :
    algo2Class sp S = {algo2C1 sp S, algo2C2 sp S} := by rfl

/-- Every vertex of `S` belongs to `algo2C1 sp S`. -/
theorem subset_algo2C1 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) :
    S ⊆ algo2C1 sp S := by
  intro v hv
  rcases H.isTreeLeaf_or_isTreeInternal v with hl | hi
  · exact Or.inr ⟨hl, hv⟩
  · exact Or.inl (Or.inl ⟨hi, hv⟩)

/-- Membership of a spine vertex in `algo2C1` coincides with membership in `algo2P1`. -/
theorem vert_mem_algo2C1_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V)
    (i : Fin sp.len) : sp.vert i ∈ algo2C1 sp S ↔ sp.vert i ∈ algo2P1 sp S := by
  constructor
  · rintro (hp | ⟨hl, _⟩)
    · exact hp
    · exact absurd hl (sp.not_isTreeLeaf_vert i)
  · exact Or.inl

/-- Membership of a cycle vertex in `algo2C1` coincides with membership in `S`. -/
theorem cycle_mem_algo2C1_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V)
    (t : ZMod H.cycleLen) : H.cycle t ∈ algo2C1 sp S ↔ H.cycle t ∈ S := by
  constructor
  · rintro (hp | ⟨_, hS⟩)
    · exfalso
      have hl : IsTreeLeaf H.tree (H.cycle t) := H.isTreeLeaf_cycle t
      rcases hp with ⟨hi, _⟩ | ⟨j, _, hj, _⟩ | hf
      · exact not_isTreeInternal_of_isTreeLeaf hl hi
      · exact sp.vert_ne_cycle j t hj.symm
      · exact sp.vert_ne_cycle sp.farIdx t hf.symm
    · exact hS
  · exact fun h ↦ Or.inr ⟨H.isTreeLeaf_cycle t, h⟩

/-- Membership of a spine vertex `vert i` in `algo2C2`: true for `i = 0` (`r`), and for `i > 0`
iff its spine parent `vert (i - 1)` lies in `algo2C1`. -/
theorem vert_mem_algo2C2_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V)
    (i : Fin sp.len) :
    sp.vert i ∈ algo2C2 sp S ↔
      i.val = 0 ∨ ∃ hi : 0 < i.val, sp.vert ⟨i.val - 1, by omega⟩ ∈ algo2C1 sp S := by
  constructor
  · rintro (hp | ⟨t, ht, _⟩)
    · rcases hp with hr | ⟨j, hj, heq, hpar⟩
      · left
        have := congrArg Fin.val (sp.vert_injective hr)
        simpa only [sp.val_rootIdx] using this
      · right
        have hji : j = i := sp.vert_injective heq.symm
        subst hji
        exact ⟨hj, Or.inl hpar⟩
    · exact absurd ht (sp.vert_ne_cycle i (t + 1))
  · rintro (hz | ⟨hi, hpar⟩)
    · left; left
      exact congrArg sp.vert (Fin.ext (by rw [sp.val_rootIdx]; exact hz))
    · left; right
      exact ⟨i, hi, rfl, (vert_mem_algo2C1_iff sp S _).mp hpar⟩

/-- Membership of a cycle vertex `c_{t+1}` in `algo2C2` coincides with `c_t ∈ algo2C1`. -/
theorem cycle_mem_algo2C2_iff {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V)
    (t : ZMod H.cycleLen) :
    H.cycle (t + 1) ∈ algo2C2 sp S ↔ H.cycle t ∈ algo2C1 sp S := by
  constructor
  · rintro (hp | ⟨j, hj, hc1⟩)
    · exfalso
      rcases hp with hr | ⟨i, _, hi, _⟩
      · exact sp.vert_ne_cycle sp.rootIdx (t + 1) hr.symm
      · exact sp.vert_ne_cycle i (t + 1) hi.symm
    · have hjt : j = t := by
        have h1 := H.cycle_injective hj
        have h2 := congrArg (· - 1) h1
        simpa using h2.symm
      rwa [← hjt]
  · intro h
    exact Or.inr ⟨t, rfl, h⟩

/-- **Observation `obs:f_in_c1`** (`main.tex:901-903`): `f ∈ C₁` and `r ∈ C₂`. -/
theorem algo2_far_mem_C1_and_root_mem_C2 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) :
    sp.far ∈ algo2C1 sp S ∧ sp.root ∈ algo2C2 sp S :=
  ⟨Or.inl (Or.inr (Or.inr rfl)), Or.inl (Or.inl rfl)⟩

/-- If `vert i ∉ algo2C1 sp S`, then `i + 1 < sp.len` and no cycle neighbor of `c(vert i)` lies
in `S` (hence none lies in `algo2C1 sp S`). -/
private lemma child_no_cycle_neighbor_in_S {H : HalinGraph V} (sp : CaterpillarSpine H)
    {S : Set V} {i : Fin sp.len} (hnot : sp.vert i ∉ algo2C1 sp S) :
    ∃ hi : i.val + 1 < sp.len,
      ∀ t : ZMod H.cycleLen, H.tree.Adj (sp.vert ⟨i.val + 1, hi⟩) (H.cycle t) →
        H.cycle t ∉ S := by
  have hne_far : sp.vert i ≠ sp.far := fun h ↦ hnot (h ▸ (algo2_far_mem_C1_and_root_mem_C2 sp S).1)
  have hi : i.val + 1 < sp.len := by
    by_contra hge
    have heq : i = sp.farIdx := Fin.ext (by rw [sp.val_farIdx]; omega)
    exact hne_far (congrArg sp.vert heq)
  refine ⟨hi, fun t hadj htS ↦ hnot ?_⟩
  have hnotS : sp.vert i ∉ S := fun hS ↦ hnot (subset_algo2C1 sp S hS)
  exact Or.inl (Or.inr (Or.inl ⟨i, hi, rfl, hnotS, hne_far, Or.inr ⟨t, hadj, htS⟩⟩))

/-- **Claim `clm:classes_of_same_size`** (`main.tex:926-944`, for repaired Algorithm 2):
`C₁` and `C₂` are vertex covers of `H.graph` with `|C₁| = |C₂|`. -/
theorem algo2_isVertexCover_and_same_size {H : HalinGraph V} (sp : CaterpillarSpine H)
    {S : Set V} (hS : H.graph.IsVertexCover S) :
    H.graph.IsVertexCover (algo2C1 sp S) ∧
    H.graph.IsVertexCover (algo2C2 sp S) ∧
    (algo2C1 sp S).encard = (algo2C2 sp S).encard := by
  have hvc1 : H.graph.IsVertexCover (algo2C1 sp S) := by
    intro u v hadj
    rcases hS hadj with hu | hv
    · exact Or.inl (subset_algo2C1 sp S hu)
    · exact Or.inr (subset_algo2C1 sp S hv)
  have hvc2 : H.graph.IsVertexCover (algo2C2 sp S) := by
    intro u v hadj
    rcases H.graph_adj.mp hadj with ht | hc
    · rcases H.isTreeLeaf_or_isTreeInternal u with hlu | hiu <;>
      rcases H.isTreeLeaf_or_isTreeInternal v with hlv | hiv
      · exfalso
        have hu' := H.isTreeInternal_of_tree_adj_cycle
          ((H.isTreeLeaf_iff_mem_range v).mp hlv |>.choose_spec ▸ ht)
        exact not_isTreeInternal_of_isTreeLeaf hlu hu'
      · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range u).mp hlu
        obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hiv
        by_cases hi2 : sp.vert i ∈ algo2C2 sp S
        · exact Or.inr hi2
        · left
          have hi0 : 0 < i.val := by
            by_contra h0
            exact hi2 ((vert_mem_algo2C2_iff sp S i).mpr (Or.inl (by omega)))
          have hpar_not : sp.vert ⟨i.val - 1, by omega⟩ ∉ algo2C1 sp S := fun hp ↦
            hi2 ((vert_mem_algo2C2_iff sp S i).mpr (Or.inr ⟨hi0, hp⟩))
          obtain ⟨hpar_lt, hnoS⟩ := child_no_cycle_neighbor_in_S sp hpar_not
          have hieq : (⟨(⟨i.val - 1, by omega⟩ : Fin sp.len).val + 1, hpar_lt⟩ : Fin sp.len) = i :=
            Fin.ext (by dsimp only; omega)
          have ht_notS : H.cycle t ∉ S := hnoS t (by rw [hieq]; exact ht.symm)
          have ht_notC1 : H.cycle t ∉ algo2C1 sp S :=
            fun h ↦ ht_notS ((cycle_mem_algo2C1_iff sp S t).mp h)
          have hpred_C1 : H.cycle (t - 1) ∈ algo2C1 sp S := by
            have h := hvc1 (H.graph_adj_cycle_succ (t - 1))
            rw [sub_add_cancel] at h
            exact h.resolve_right ht_notC1
          have ht_eq : t = (t - 1) + 1 := by ring
          rw [ht_eq, cycle_mem_algo2C2_iff]
          exact hpred_C1
      · obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range u).mp hiu
        obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hlv
        by_cases hi2 : sp.vert i ∈ algo2C2 sp S
        · exact Or.inl hi2
        · right
          have hi0 : 0 < i.val := by
            by_contra h0
            exact hi2 ((vert_mem_algo2C2_iff sp S i).mpr (Or.inl (by omega)))
          have hpar_not : sp.vert ⟨i.val - 1, by omega⟩ ∉ algo2C1 sp S := fun hp ↦
            hi2 ((vert_mem_algo2C2_iff sp S i).mpr (Or.inr ⟨hi0, hp⟩))
          obtain ⟨hpar_lt, hnoS⟩ := child_no_cycle_neighbor_in_S sp hpar_not
          have hieq : (⟨(⟨i.val - 1, by omega⟩ : Fin sp.len).val + 1, hpar_lt⟩ : Fin sp.len) = i :=
            Fin.ext (by dsimp only; omega)
          have ht_notS : H.cycle t ∉ S := hnoS t (by rw [hieq]; exact ht)
          have ht_notC1 : H.cycle t ∉ algo2C1 sp S :=
            fun h ↦ ht_notS ((cycle_mem_algo2C1_iff sp S t).mp h)
          have hpred_C1 : H.cycle (t - 1) ∈ algo2C1 sp S := by
            have h := hvc1 (H.graph_adj_cycle_succ (t - 1))
            rw [sub_add_cancel] at h
            exact h.resolve_right ht_notC1
          have ht_eq : t = (t - 1) + 1 := by ring
          rw [ht_eq, cycle_mem_algo2C2_iff]
          exact hpred_C1
      · obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range u).mp hiu
        obtain ⟨j, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hiv
        by_contra hneither
        push Not at hneither
        have hi0 : 0 < i.val := by
          by_contra h0; exact hneither.1 ((vert_mem_algo2C2_iff sp S i).mpr (Or.inl (by omega)))
        have hj0 : 0 < j.val := by
          by_contra h0; exact hneither.2 ((vert_mem_algo2C2_iff sp S j).mpr (Or.inl (by omega)))
        have hpi : sp.vert ⟨i.val - 1, by omega⟩ ∉ algo2C1 sp S := fun hp ↦
          hneither.1 ((vert_mem_algo2C2_iff sp S i).mpr (Or.inr ⟨hi0, hp⟩))
        have hpj : sp.vert ⟨j.val - 1, by omega⟩ ∉ algo2C1 sp S := fun hp ↦
          hneither.2 ((vert_mem_algo2C2_iff sp S j).mpr (Or.inr ⟨hj0, hp⟩))
        have hadj_par : H.graph.Adj (sp.vert ⟨i.val - 1, by omega⟩)
            (sp.vert ⟨j.val - 1, by omega⟩) := by
          apply H.graph_adj_of_tree
          rw [sp.tree_adj_vert_iff]
          have hij := (sp.tree_adj_vert_iff i j).mp ht
          dsimp only; omega
        rcases hvc1 hadj_par with h1 | h2
        · exact hpi h1
        · exact hpj h2
    · rcases cycleAdj_iff.mp hc with ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have h := hvc1 (H.graph_adj_cycle_succ (t - 1))
        rw [sub_add_cancel] at h
        rcases h with h1 | h2
        · left; rw [show t = (t - 1) + 1 by ring, cycle_mem_algo2C2_iff]; exact h1
        · right; rw [cycle_mem_algo2C2_iff]; exact h2
      · have h := hvc1 (H.graph_adj_cycle_succ (t - 1))
        rw [sub_add_cancel] at h
        rcases h with h1 | h2
        · right; rw [show t = (t - 1) + 1 by ring, cycle_mem_algo2C2_iff]; exact h1
        · left; rw [cycle_mem_algo2C2_iff]; exact h2
  -- Bijection `g : V → V` showing `|C₁| = |C₂|` (`main.tex:936-943`).
  classical
  let g : V → V := fun v ↦
    if hv : IsTreeInternal H.tree v then
      let i := ((sp.isTreeInternal_iff_mem_range v).mp hv).choose
      if hi : i.val + 1 < sp.len then sp.vert ⟨i.val + 1, hi⟩ else sp.root
    else
      let t := ((H.isTreeLeaf_iff_mem_range v).mp
        ((H.isTreeLeaf_or_isTreeInternal v).resolve_right hv)).choose
      H.cycle (t + 1)
  have hg_vert : ∀ i : Fin sp.len,
      g (sp.vert i) = if hi : i.val + 1 < sp.len then sp.vert ⟨i.val + 1, hi⟩ else sp.root := by
    intro i
    have hv : IsTreeInternal H.tree (sp.vert i) := sp.isTreeInternal_vert i
    dsimp only [g]
    simp only [hv, ↓reduceDIte]
    have hch : ((sp.isTreeInternal_iff_mem_range (sp.vert i)).mp hv).choose = i :=
      sp.vert_injective ((sp.isTreeInternal_iff_mem_range (sp.vert i)).mp hv).choose_spec
    simp only [hch]
  have hg_cycle : ∀ t : ZMod H.cycleLen, g (H.cycle t) = H.cycle (t + 1) := by
    intro t
    have hv : ¬ IsTreeInternal H.tree (H.cycle t) :=
      fun hi ↦ not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle t) hi
    dsimp only [g]
    simp only [hv, ↓reduceDIte]
    have hch : ((H.isTreeLeaf_iff_mem_range (H.cycle t)).mp
        ((H.isTreeLeaf_or_isTreeInternal (H.cycle t)).resolve_right hv)).choose = t :=
      H.cycle_injective ((H.isTreeLeaf_iff_mem_range (H.cycle t)).mp
        ((H.isTreeLeaf_or_isTreeInternal (H.cycle t)).resolve_right hv)).choose_spec
    rw [hch]
  have hg_inj : Function.Injective g := by
    intro a b hab
    rcases H.isTreeLeaf_or_isTreeInternal a with hla | hia <;>
    rcases H.isTreeLeaf_or_isTreeInternal b with hlb | hib
    · obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
      obtain ⟨tb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
      rw [hg_cycle, hg_cycle] at hab
      have h1 := H.cycle_injective hab
      have h2 := congrArg (· - 1) h1
      simpa using congrArg H.cycle h2
    · exfalso
      obtain ⟨ta, rfl⟩ := (H.isTreeLeaf_iff_mem_range a).mp hla
      obtain ⟨ib, rfl⟩ := (sp.isTreeInternal_iff_mem_range b).mp hib
      rw [hg_cycle, hg_vert] at hab
      split_ifs at hab with hlt
      · exact sp.vert_ne_cycle _ _ hab.symm
      · exact sp.vert_ne_cycle sp.rootIdx _ hab.symm
    · exfalso
      obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
      obtain ⟨tb, rfl⟩ := (H.isTreeLeaf_iff_mem_range b).mp hlb
      rw [hg_vert, hg_cycle] at hab
      split_ifs at hab with hlt
      · exact sp.vert_ne_cycle _ _ hab
      · exact sp.vert_ne_cycle sp.rootIdx _ hab
    · obtain ⟨ia, rfl⟩ := (sp.isTreeInternal_iff_mem_range a).mp hia
      obtain ⟨ib, rfl⟩ := (sp.isTreeInternal_iff_mem_range b).mp hib
      rw [hg_vert, hg_vert] at hab
      split_ifs at hab with ha hb
      · have h := congrArg Fin.val (sp.vert_injective hab); dsimp only at h
        exact congrArg sp.vert (Fin.ext (by omega))
      · have h := congrArg Fin.val (sp.vert_injective hab)
        dsimp only at h; rw [sp.val_rootIdx] at h; omega
      · have h := congrArg Fin.val (sp.vert_injective hab)
        dsimp only at h; rw [sp.val_rootIdx] at h; omega
      · exact congrArg sp.vert (Fin.ext (by omega))
  have hg_img : g '' algo2C1 sp S = algo2C2 sp S := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases H.isTreeLeaf_or_isTreeInternal v with hlv | hiv
      · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hlv
        rw [hg_cycle, cycle_mem_algo2C2_iff]; exact hv
      · obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hiv
        rw [hg_vert]
        split_ifs with hlt
        · rw [vert_mem_algo2C2_iff]
          right; refine ⟨by dsimp only; omega, ?_⟩
          have heq : (⟨(⟨i.val + 1, hlt⟩ : Fin sp.len).val - 1, by omega⟩ : Fin sp.len) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [heq]
        · exact (algo2_far_mem_C1_and_root_mem_C2 sp S).2
    · intro hw
      rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
      · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
        refine ⟨H.cycle (t - 1), ?_, by rw [hg_cycle, sub_add_cancel]⟩
        rw [← cycle_mem_algo2C2_iff, sub_add_cancel]; exact hw
      · obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range w).mp hiw
        rcases (vert_mem_algo2C2_iff sp S i).mp hw with hz | ⟨hi0, hpar⟩
        · refine ⟨sp.far, (algo2_far_mem_C1_and_root_mem_C2 sp S).1, ?_⟩
          change g (sp.vert sp.farIdx) = sp.vert i
          rw [hg_vert]
          have hnot : ¬ sp.farIdx.val + 1 < sp.len := by
            rw [sp.val_farIdx]; have := sp.two_le_len; omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg sp.vert (Fin.ext (by rw [sp.val_rootIdx]; omega))
        · refine ⟨sp.vert ⟨i.val - 1, by omega⟩, hpar, ?_⟩
          rw [hg_vert]
          have hlt : (⟨i.val - 1, by omega⟩ : Fin sp.len).val + 1 < sp.len := by dsimp only; omega
          simp only [hlt, ↓reduceDIte]
          exact congrArg sp.vert (Fin.ext (by dsimp only; omega))
  exact ⟨hvc1, hvc2, by rw [← hg_img, hg_inj.injOn.encard_image]⟩

/-- **Lemma `lem:neighbour_of_child_of_hole_in_C1`, Part (i)** (`main.tex:908`):
For any `x ∈ P(T) \ C₁`, the spine child `c(x)` has an unoccupied neighbor on `C` in `C₁`. -/
theorem algo2_unocc_cycle_neighbor_C1 {H : HalinGraph V} (sp : CaterpillarSpine H)
    {S : Set V} {i : Fin sp.len} (hnot : sp.vert i ∉ algo2C1 sp S) :
    ∃ (hi : i.val + 1 < sp.len) (t : ZMod H.cycleLen),
      H.tree.Adj (sp.vert ⟨i.val + 1, hi⟩) (H.cycle t) ∧ H.cycle t ∉ algo2C1 sp S := by
  obtain ⟨hi, hnoS⟩ := child_no_cycle_neighbor_in_S sp hnot
  obtain ⟨t, ht⟩ := sp.exists_leaf_of_vert ⟨i.val + 1, hi⟩
  exact ⟨hi, t, ht, fun h ↦ hnoS t ht ((cycle_mem_algo2C1_iff sp S t).mp h)⟩

/-- **Lemma `lem:neighbour_of_child_of_hole_in_C1`, Part (ii)** (`main.tex:909`):
For any `x ∈ P(T) \ C₂`, there exists a strict ancestor `x'` of `x` in `P(T)` having an
unoccupied neighbor on `C` in `C₂` (and `x' ∈ C₂`). -/
theorem algo2_unocc_cycle_neighbor_C2 {H : HalinGraph V} (sp : CaterpillarSpine H)
    {S : Set V} (hS : H.graph.IsVertexCover S)
    (hno3 : ∀ i : ZMod H.cycleLen, ¬ (H.cycle i ∈ S ∧ H.cycle (i + 1) ∈ S ∧ H.cycle (i + 2) ∈ S))
    {i : Fin sp.len} (hnot : sp.vert i ∉ algo2C2 sp S) :
    ∃ (j : Fin sp.len) (t : ZMod H.cycleLen),
      j.val < i.val ∧ sp.vert j ∈ algo2C2 sp S ∧
      H.tree.Adj (sp.vert j) (H.cycle t) ∧ H.cycle t ∉ algo2C2 sp S := by
  have hvc2 : H.graph.IsVertexCover (algo2C2 sp S) :=
    (algo2_isVertexCover_and_same_size sp hS).2.1
  have hno3_C2 : ∀ k : ZMod H.cycleLen,
      ¬ (H.cycle k ∈ algo2C2 sp S ∧ H.cycle (k + 1) ∈ algo2C2 sp S ∧
         H.cycle (k + 2) ∈ algo2C2 sp S) := by
    intro k ⟨h0, h1, h2⟩
    have e0 : H.cycle (k - 1) ∈ S := by
      rw [← cycle_mem_algo2C1_iff sp S, ← cycle_mem_algo2C2_iff, sub_add_cancel]; exact h0
    have e1 : H.cycle ((k - 1) + 1) ∈ S := by
      rw [sub_add_cancel, ← cycle_mem_algo2C1_iff sp S, ← cycle_mem_algo2C2_iff]; exact h1
    have e2 : H.cycle ((k - 1) + 2) ∈ S := by
      have hsub : ((k - 1) + 2) + 1 = k + 2 := by ring
      rw [← cycle_mem_algo2C1_iff sp S, ← cycle_mem_algo2C2_iff, hsub]; exact h2
    exact hno3 (k - 1) ⟨e0, e1, e2⟩
  have hi0 : 0 < i.val := by
    by_contra h0
    exact hnot ((vert_mem_algo2C2_iff sp S i).mpr (Or.inl (by omega)))
  by_cases hroot_unocc : ∃ t : ZMod H.cycleLen, H.tree.Adj sp.root (H.cycle t) ∧
      H.cycle t ∉ algo2C2 sp S
  · obtain ⟨t, ht, ht_not⟩ := hroot_unocc
    exact ⟨sp.rootIdx, t, by rw [sp.val_rootIdx]; exact hi0,
      (algo2_far_mem_C1_and_root_mem_C2 sp S).2, ht, ht_not⟩
  · push Not at hroot_unocc
    obtain ⟨t, hct, hconsec⟩ := sp.exists_childRoot_leaf_consec_root_leaves
    have ht_not : H.cycle t ∉ algo2C2 sp S := by
      intro ht_in
      rcases hconsec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hno3_C2 t ⟨ht_in, hroot_unocc (t + 1) h1, hroot_unocc (t + 2) h2⟩
      · have e1 : (t - 2) + 1 = t - 1 := by ring
        have e2 : (t - 2) + 2 = t := by ring
        exact hno3_C2 (t - 2)
          ⟨hroot_unocc (t - 2) h2, e1.symm ▸ hroot_unocc (t - 1) h1, e2.symm ▸ ht_in⟩
    have hchild_in : sp.childRoot ∈ algo2C2 sp S :=
      (hvc2 (H.graph_adj_of_tree hct)).resolve_right ht_not
    have hi_ne1 : i.val ≠ 1 := by
      intro h1
      have heq : i = sp.childRootIdx := Fin.ext (by rw [sp.val_childRootIdx]; exact h1)
      exact hnot (heq ▸ hchild_in)
    exact ⟨sp.childRootIdx, t, by rw [sp.val_childRootIdx]; omega,
      hchild_in, hct, ht_not⟩

end Algo2Definitions

/-! ### 2. Spine & Cycle Movement Lemmas (`def:spinemovements`, `lem:fullspinemove`,
`lem:splitspinemove`, `lem:spiltcyclemove`) -/

section MovementLemmas

variable {V : Type*}

/-- Hole-child exchange on spine indices (`def:spinemovements`): an occupied guard at `vert i`
moves to `vert (i - 1)` iff `i > 0` and `vert (i - 1) ∉ D`. -/
noncomputable def holeChildExchange {H : HalinGraph V} (sp : CaterpillarSpine H) (D : Set V)
    (i : Fin sp.len) : Fin sp.len := by
  classical
  exact if hi : 0 < i.val ∧ sp.vert ⟨i.val - 1, by omega⟩ ∉ D then ⟨i.val - 1, by omega⟩ else i

/-- Hole-child exchange moves `i` to `i - 1` when `0 < i` and `vert (i - 1) ∉ D`. -/
theorem holeChildExchange_of_pos_notMem {H : HalinGraph V} (sp : CaterpillarSpine H) (D : Set V)
    {i : Fin sp.len} (hpos : 0 < i.val) (hnot : sp.vert ⟨i.val - 1, by omega⟩ ∉ D) :
    holeChildExchange sp D i = ⟨i.val - 1, by omega⟩ := by
  classical
  dsimp only [holeChildExchange]
  split_ifs with h
  · rfl
  · exact absurd ⟨hpos, hnot⟩ h

/-- Hole-child exchange fixes `i` when `i = 0` or `vert (i - 1) ∈ D`. -/
theorem holeChildExchange_of_not {H : HalinGraph V} (sp : CaterpillarSpine H) (D : Set V)
    {i : Fin sp.len} (h : ¬ (0 < i.val ∧ sp.vert ⟨i.val - 1, by omega⟩ ∉ D)) :
    holeChildExchange sp D i = i := by
  classical
  dsimp only [holeChildExchange]
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Hole-parent exchange on spine indices (`def:spinemovements`): an occupied guard at `vert i`
moves to `vert (i + 1)` iff `i + 1 < sp.len` and `vert (i + 1) ∉ D`. -/
noncomputable def holeParentExchange {H : HalinGraph V} (sp : CaterpillarSpine H) (D : Set V)
    (i : Fin sp.len) : Fin sp.len := by
  classical
  exact if hi : ∃ hlt : i.val + 1 < sp.len, sp.vert ⟨i.val + 1, hlt⟩ ∉ D then
    ⟨i.val + 1, hi.1⟩
  else i

/-- Hole-parent exchange moves `i` to `i + 1` when `i + 1 < sp.len` and `vert (i + 1) ∉ D`. -/
theorem holeParentExchange_of_lt_notMem {H : HalinGraph V} (sp : CaterpillarSpine H) (D : Set V)
    {i : Fin sp.len} (hlt : i.val + 1 < sp.len) (hnot : sp.vert ⟨i.val + 1, hlt⟩ ∉ D) :
    holeParentExchange sp D i = ⟨i.val + 1, hlt⟩ := by
  classical
  dsimp only [holeParentExchange]
  split_ifs with h
  · rfl
  · exact absurd ⟨hlt, hnot⟩ h

/-- Hole-parent exchange fixes `i` when `i + 1 ≥ sp.len` or `vert (i + 1) ∈ D`. -/
theorem holeParentExchange_of_not {H : HalinGraph V} (sp : CaterpillarSpine H) (D : Set V)
    {i : Fin sp.len} (h : ¬ ∃ hlt : i.val + 1 < sp.len, sp.vert ⟨i.val + 1, hlt⟩ ∉ D) :
    holeParentExchange sp D i = i := by
  classical
  dsimp only [holeParentExchange]
  simp only [h, ↓reduceDIte]

/-- **Lemma `lem:fullspinemove`, Part 1** (`main.tex:967, 971-993`): Starting from `C₁`,
hole-child exchange on the entire spine maps `{i | vert i ∈ C₁}` bijectively onto
`{i | vert i ∈ C₂}` along edges (or staying put). -/
theorem fullspinemove_C1_to_C2 {H : HalinGraph V} (sp : CaterpillarSpine H) {S : Set V}
    (hS : H.graph.IsVertexCover S) :
    let m := holeChildExchange sp (algo2C1 sp S)
    Set.InjOn m { i | sp.vert i ∈ algo2C1 sp S } ∧
    m '' { i | sp.vert i ∈ algo2C1 sp S } = { i | sp.vert i ∈ algo2C2 sp S } ∧
    ∀ i, sp.vert i ∈ algo2C1 sp S →
      sp.vert (m i) = sp.vert i ∨ H.graph.Adj (sp.vert i) (sp.vert (m i)) := by
  classical
  have hvc1 : H.graph.IsVertexCover (algo2C1 sp S) := (algo2_isVertexCover_and_same_size sp hS).1
  have hfar : sp.far ∈ algo2C1 sp S := (algo2_far_mem_C1_and_root_mem_C2 sp S).1
  intro m
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb heq
    simp only [Set.mem_ofPred_eq] at ha hb
    dsimp only [m, holeChildExchange] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    · exfalso; exact h1.2 (by rw [heq]; exact hb)
    · exfalso; exact h2.2 (by rw [← heq]; exact ha)
    · exact heq
  · ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [vert_mem_algo2C2_iff]
      dsimp only [m, holeChildExchange]
      split_ifs with h1
      · by_cases hk0 : a.val - 1 = 0
        · exact Or.inl hk0
        · right; refine ⟨by dsimp only; omega, ?_⟩
          have hadj : H.graph.Adj (sp.vert ⟨a.val - 1 - 1, by omega⟩)
              (sp.vert ⟨a.val - 1, by omega⟩) := by
            apply H.graph_adj_of_tree; rw [sp.tree_adj_vert_iff]; dsimp only; omega
          exact (hvc1 hadj).resolve_right h1.2
      · by_cases ha0 : a.val = 0
        · exact Or.inl ha0
        · right; refine ⟨by omega, ?_⟩
          by_contra hnot
          exact h1 ⟨by omega, hnot⟩
    · intro hk
      rcases (vert_mem_algo2C2_iff sp S k).mp hk with hk0 | ⟨hkpos, hpar⟩
      · by_cases hkin : sp.vert k ∈ algo2C1 sp S
        · refine ⟨k, hkin, ?_⟩
          dsimp only [m, holeChildExchange]
          have hnot : ¬ (0 < k.val ∧ sp.vert ⟨k.val - 1, by omega⟩ ∉ algo2C1 sp S) := by omega
          simp only [hnot, ↓reduceDIte]
        · have hklt : k.val + 1 < sp.len := by have := sp.two_le_len; omega
          have hsucc : sp.vert ⟨k.val + 1, hklt⟩ ∈ algo2C1 sp S :=
            (hvc1 (sp.graph_adj_succ k hklt)).resolve_left hkin
          refine ⟨⟨k.val + 1, hklt⟩, hsucc, ?_⟩
          have heq : (⟨(⟨k.val + 1, hklt⟩ : Fin sp.len).val - 1, by omega⟩ : Fin sp.len) = k :=
            Fin.ext (by dsimp only; omega)
          dsimp only [m]
          rw [holeChildExchange_of_pos_notMem sp (algo2C1 sp S) (i := ⟨k.val + 1, hklt⟩)
            (by dsimp only; omega) (by rwa [heq]), heq]
      · by_cases hkin : sp.vert k ∈ algo2C1 sp S
        · refine ⟨k, hkin, ?_⟩
          exact holeChildExchange_of_not sp (algo2C1 sp S) (fun h ↦ h.2 hpar)
        · have hklt : k.val + 1 < sp.len := by
            by_contra hge
            have keq : k = sp.farIdx := Fin.ext (by rw [sp.val_farIdx]; omega)
            exact hkin (keq ▸ hfar)
          have hsucc : sp.vert ⟨k.val + 1, hklt⟩ ∈ algo2C1 sp S :=
            (hvc1 (sp.graph_adj_succ k hklt)).resolve_left hkin
          refine ⟨⟨k.val + 1, hklt⟩, hsucc, ?_⟩
          have heq : (⟨(⟨k.val + 1, hklt⟩ : Fin sp.len).val - 1, by omega⟩ : Fin sp.len) = k :=
            Fin.ext (by dsimp only; omega)
          dsimp only [m]
          rw [holeChildExchange_of_pos_notMem sp (algo2C1 sp S) (i := ⟨k.val + 1, hklt⟩)
            (by dsimp only; omega) (by rwa [heq]), heq]
  · intro i _
    dsimp only [m, holeChildExchange]
    split_ifs with h1
    · exact Or.inr (sp.graph_adj_pred i h1.1)
    · exact Or.inl rfl

/-- **Lemma `lem:fullspinemove`, Part 2** (`main.tex:968`, Appendix): Starting from `C₂`,
hole-parent exchange on the entire spine maps `{i | vert i ∈ C₂}` bijectively onto
`{i | vert i ∈ C₁}` along edges (or staying put). -/
theorem fullspinemove_C2_to_C1 {H : HalinGraph V} (sp : CaterpillarSpine H) {S : Set V}
    (hS : H.graph.IsVertexCover S) :
    let m := holeParentExchange sp (algo2C2 sp S)
    Set.InjOn m { i | sp.vert i ∈ algo2C2 sp S } ∧
    m '' { i | sp.vert i ∈ algo2C2 sp S } = { i | sp.vert i ∈ algo2C1 sp S } ∧
    ∀ i, sp.vert i ∈ algo2C2 sp S →
      sp.vert (m i) = sp.vert i ∨ H.graph.Adj (sp.vert i) (sp.vert (m i)) := by
  classical
  have hvc2 : H.graph.IsVertexCover (algo2C2 sp S) := (algo2_isVertexCover_and_same_size sp hS).2.1
  have hfar : sp.far ∈ algo2C1 sp S := (algo2_far_mem_C1_and_root_mem_C2 sp S).1
  have hroot : sp.root ∈ algo2C2 sp S := (algo2_far_mem_C1_and_root_mem_C2 sp S).2
  intro m
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb heq
    simp only [Set.mem_ofPred_eq] at ha hb
    dsimp only [m, holeParentExchange] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    · exfalso; exact h1.2 (by rw [heq]; exact hb)
    · exfalso; exact h2.2 (by rw [← heq]; exact ha)
    · exact heq
  · ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      dsimp only [m, holeParentExchange]
      split_ifs with h1
      · by_cases hlt : a.val + 1 + 1 < sp.len
        · have hadj : H.graph.Adj (sp.vert ⟨a.val + 1, h1.1⟩)
              (sp.vert ⟨a.val + 1 + 1, hlt⟩) := sp.graph_adj_succ _ hlt
          have hnext_in : sp.vert ⟨a.val + 1 + 1, hlt⟩ ∈ algo2C2 sp S :=
            (hvc2 hadj).resolve_left h1.2
          rcases (vert_mem_algo2C2_iff sp S _).mp hnext_in with hz | ⟨_, hpar⟩
          · dsimp only at hz; omega
          · have heq : (⟨a.val + 1 + 1 - 1, by omega⟩ : Fin sp.len) = ⟨a.val + 1, h1.1⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [heq] at hpar
        · have keq : (⟨a.val + 1, h1.1⟩ : Fin sp.len) = sp.farIdx :=
            Fin.ext (by dsimp only; rw [sp.val_farIdx]; have := h1.1; omega)
          rw [keq]; exact hfar
      · by_cases hlt : a.val + 1 < sp.len
        · have hnext_in : sp.vert ⟨a.val + 1, hlt⟩ ∈ algo2C2 sp S := by
            by_contra hnot; exact h1 ⟨hlt, hnot⟩
          rcases (vert_mem_algo2C2_iff sp S _).mp hnext_in with hz | ⟨_, hpar⟩
          · dsimp only at hz; omega
          · have heq : (⟨a.val + 1 - 1, by omega⟩ : Fin sp.len) = a :=
              Fin.ext (by dsimp only; omega)
            rwa [heq] at hpar
        · have aeq : a = sp.farIdx := Fin.ext (by rw [sp.val_farIdx]; omega)
          rw [aeq]; exact hfar
    · intro hk
      by_cases hk2 : sp.vert k ∈ algo2C2 sp S
      · refine ⟨k, hk2, ?_⟩
        refine holeParentExchange_of_not sp (algo2C2 sp S) ?_
        rintro ⟨hlt, hnext_not⟩
        have hnext_in : sp.vert ⟨k.val + 1, hlt⟩ ∈ algo2C2 sp S := by
          rw [vert_mem_algo2C2_iff]; right; refine ⟨by dsimp only; omega, ?_⟩
          have heq : (⟨k.val + 1 - 1, by omega⟩ : Fin sp.len) = k := Fin.ext (by dsimp only; omega)
          rwa [heq]
        exact hnext_not hnext_in
      · have hk0 : 0 < k.val := by
          by_contra h0
          have keq : k = sp.rootIdx := Fin.ext (by rw [sp.val_rootIdx]; omega)
          exact hk2 (keq ▸ hroot)
        have hpred : sp.vert ⟨k.val - 1, by omega⟩ ∈ algo2C2 sp S :=
          (hvc2 (sp.graph_adj_pred k hk0)).resolve_left hk2
        refine ⟨⟨k.val - 1, by omega⟩, hpred, ?_⟩
        have heq : (⟨(⟨k.val - 1, by omega⟩ : Fin sp.len).val + 1, by dsimp only; omega⟩ :
            Fin sp.len) = k := Fin.ext (by dsimp only; omega)
        dsimp only [m]
        rw [holeParentExchange_of_lt_notMem sp (algo2C2 sp S) (i := ⟨k.val - 1, by omega⟩)
          (by dsimp only; omega) (by rwa [heq]), heq]
  · intro i _
    dsimp only [m, holeParentExchange]
    split_ifs with h1
    · exact Or.inr (sp.graph_adj_succ i h1.1)
    · exact Or.inl rfl

/-- Split spine movement from `C₁` to `C₂` (`lem:splitspinemove`, Part 1, `main.tex:1028`,
extended uniformly to `j = i = 0` so `a = r` in Case 2a is covered without a separate map):
`x_i` exits to the cycle (`i` is excluded from the domain), `Φ₂ ∪ {x_j}` shifts to child, and
`Φ₁, Φ₃` apply hole-child exchange, leaving `x_j` ready to receive a guard from the cycle. -/
noncomputable def splitSpineMove12 {H : HalinGraph V} (sp : CaterpillarSpine H) (C₁ : Set V)
    (j i : Fin sp.len) (t : Fin sp.len) : Fin sp.len := by
  classical
  exact if hmid : j.val ≤ t.val ∧ t.val < i.val then
    ⟨t.val + 1, by omega⟩
  else
    holeChildExchange sp C₁ t

/-- On the interior segment `j ≤ t < i`, `splitSpineMove12` shifts `t` to `t + 1`. -/
theorem splitSpineMove12_of_mem {H : HalinGraph V} (sp : CaterpillarSpine H) (C₁ : Set V)
    {j i t : Fin sp.len} (hmid : j.val ≤ t.val ∧ t.val < i.val) :
    splitSpineMove12 sp C₁ j i t = ⟨t.val + 1, by omega⟩ := by
  classical
  dsimp only [splitSpineMove12]
  simp only [hmid, and_self, ↓reduceDIte]

/-- **Lemma `lem:splitspinemove`, Part 1** (`main.tex:1028`, including `j = i = 0`):
For `j ≤ i` with `(vert j ∉ C₁ ∧ j < i) ∨ j = 0` and `vert i ∈ C₁`, `splitSpineMove12` maps
`{t | vert t ∈ C₁ ∧ t ≠ i}` bijectively onto `{t | vert t ∈ C₂ ∧ t ≠ j}`. -/
theorem splitspinemove_C1_to_C2 {H : HalinGraph V} (sp : CaterpillarSpine H) {S : Set V}
    (hS : H.graph.IsVertexCover S) {j i : Fin sp.len}
    (hji : j.val ≤ i.val)
    (hj_cond : (sp.vert j ∉ algo2C1 sp S ∧ j.val < i.val) ∨ j.val = 0)
    (hi_in : sp.vert i ∈ algo2C1 sp S) :
    let m := splitSpineMove12 sp (algo2C1 sp S) j i
    Set.InjOn m { t | sp.vert t ∈ algo2C1 sp S ∧ t ≠ i } ∧
    m '' { t | sp.vert t ∈ algo2C1 sp S ∧ t ≠ i } =
      { t | sp.vert t ∈ algo2C2 sp S ∧ t ≠ j } ∧
    (∀ t, sp.vert t ∈ algo2C1 sp S → t ≠ i →
      sp.vert (m t) = sp.vert t ∨ H.graph.Adj (sp.vert t) (sp.vert (m t))) ∧
    (sp.vert j ∈ algo2C2 sp S) := by
  classical
  have hvc1 : H.graph.IsVertexCover (algo2C1 sp S) := (algo2_isVertexCover_and_same_size sp hS).1
  have hfar : sp.far ∈ algo2C1 sp S := (algo2_far_mem_C1_and_root_mem_C2 sp S).1
  have hj_in_C2 : sp.vert j ∈ algo2C2 sp S := by
    rw [vert_mem_algo2C2_iff]
    rcases hj_cond with ⟨hj_not, _⟩ | hj0
    · by_cases hz : j.val = 0
      · exact Or.inl hz
      · right; exact ⟨by omega, (hvc1 (sp.graph_adj_pred j (by omega))).resolve_left hj_not⟩
    · exact Or.inl hj0
  intro m
  have hm_mid : ∀ t : Fin sp.len, j.val ≤ t.val → t.val < i.val →
      (m t).val = t.val + 1 := fun t h1 h2 ↦ by
    dsimp only [m, splitSpineMove12]; simp [h1, h2]
  have hm_out : ∀ t : Fin sp.len, ¬ (j.val ≤ t.val ∧ t.val < i.val) →
      m t = holeChildExchange sp (algo2C1 sp S) t := fun t h ↦ by
    dsimp only [m, splitSpineMove12]; simp only [h, ↓reduceDIte]
  have hm_phi1_ge : ∀ t : Fin sp.len, i.val < t.val → i.val < (m t).val := by
    intro t ht
    rw [hm_out t (by omega)]
    dsimp only [holeChildExchange]
    split_ifs with h1
    · by_cases hti1 : t.val = i.val + 1
      · exfalso
        have heq : (⟨t.val - 1, by omega⟩ : Fin sp.len) = i := Fin.ext (by dsimp only; omega)
        exact h1.2 (heq ▸ hi_in)
      · dsimp only; omega
    · omega
  have hm_phi3_lt : ∀ t : Fin sp.len, t.val < j.val → (m t).val < j.val := by
    intro t ht
    rw [hm_out t (by omega)]
    dsimp only [holeChildExchange]
    split_ifs
    · dsimp only; omega
    · omega
  refine ⟨?_, ?_, ?_, hj_in_C2⟩
  · intro a ha b hb heq
    simp only [Set.mem_ofPred_eq] at ha hb
    by_cases ha_mid : j.val ≤ a.val ∧ a.val < i.val <;>
    by_cases hb_mid : j.val ≤ b.val ∧ b.val < i.val
    · have h1 := hm_mid a ha_mid.1 ha_mid.2
      have h2 := hm_mid b hb_mid.1 hb_mid.2
      have hv := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · exfalso
      have h1 := hm_mid a ha_mid.1 ha_mid.2
      have hv := congrArg Fin.val heq
      have hbl : b.val < j.val ∨ i.val < b.val := by
        have hbi : b.val ≠ i.val := fun h ↦ hb.2 (Fin.ext h)
        omega
      rcases hbl with hlt | hgt
      · have h2 := hm_phi3_lt b hlt; omega
      · have h2 := hm_phi1_ge b hgt; omega
    · exfalso
      have h2 := hm_mid b hb_mid.1 hb_mid.2
      have hv := congrArg Fin.val heq
      have hal : a.val < j.val ∨ i.val < a.val := by
        have hai : a.val ≠ i.val := fun h ↦ ha.2 (Fin.ext h)
        omega
      rcases hal with hlt | hgt
      · have h1 := hm_phi3_lt a hlt; omega
      · have h1 := hm_phi1_ge a hgt; omega
    · rw [hm_out a ha_mid, hm_out b hb_mid] at heq
      exact (fullspinemove_C1_to_C2 sp hS).1 ha.1 hb.1 heq
  · ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ⟨ha_in, ha_nei⟩, rfl⟩
      by_cases ha_mid : j.val ≤ a.val ∧ a.val < i.val
      · have hval := hm_mid a ha_mid.1 ha_mid.2
        refine ⟨?_, fun heq ↦ by have := congrArg Fin.val heq; omega⟩
        rw [vert_mem_algo2C2_iff]; right; refine ⟨by omega, ?_⟩
        have heq : (⟨(m a).val - 1, by omega⟩ : Fin sp.len) = a := Fin.ext (by dsimp only; omega)
        rwa [heq]
      · rw [hm_out a ha_mid]
        have hal : a.val < j.val ∨ i.val < a.val := by
          have hai : a.val ≠ i.val := fun h ↦ ha_nei (Fin.ext h)
          omega
        have hin2 : sp.vert (holeChildExchange sp (algo2C1 sp S) a) ∈ algo2C2 sp S := by
          have hmem : holeChildExchange sp (algo2C1 sp S) a ∈
              holeChildExchange sp (algo2C1 sp S) '' { t | sp.vert t ∈ algo2C1 sp S } :=
            ⟨a, ha_in, rfl⟩
          rw [(fullspinemove_C1_to_C2 sp hS).2.1] at hmem
          exact hmem
        refine ⟨hin2, fun heq ↦ ?_⟩
        have hmv : (m a).val = j.val := by rw [hm_out a ha_mid, heq]
        rcases hal with hlt | hgt
        · have := hm_phi3_lt a hlt; omega
        · have := hm_phi1_ge a hgt; omega
    · rintro ⟨hk2, hkne⟩
      have hkne_v : k.val ≠ j.val := fun h ↦ hkne (Fin.ext h)
      by_cases hk_mid : j.val < k.val ∧ k.val ≤ i.val
      · rcases (vert_mem_algo2C2_iff sp S k).mp hk2 with hk0 | ⟨hkpos, hpar⟩
        · omega
        · let a : Fin sp.len := ⟨k.val - 1, by omega⟩
          refine ⟨a, ⟨hpar, fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega⟩, ?_⟩
          apply Fin.ext
          rw [hm_mid a (by dsimp [a]; omega) (by dsimp [a]; omega)]
          dsimp [a]; omega
      · have hkl : k.val < j.val ∨ i.val < k.val := by omega
        have hk_pre : k ∈ holeChildExchange sp (algo2C1 sp S) ''
            { t | sp.vert t ∈ algo2C1 sp S } := by
          rw [(fullspinemove_C1_to_C2 sp hS).2.1]; exact hk2
        obtain ⟨a, ha_in, ha_eq⟩ := hk_pre
        have ha_ge : k.val ≤ a.val ∧ a.val ≤ k.val + 1 := by
          dsimp only [holeChildExchange] at ha_eq
          split_ifs at ha_eq
          · have := congrArg Fin.val ha_eq; dsimp only at this; omega
          · have := congrArg Fin.val ha_eq; omega
        have ha_out : ¬ (j.val ≤ a.val ∧ a.val < i.val) ∧ a ≠ i := by
          rcases hkl with hlt | hgt
          · have ha_nej : a.val ≠ j.val := by
              intro heq
              have aj : a = j := Fin.ext heq
              rcases hj_cond with ⟨hj_not, _⟩ | hj0
              · exact hj_not (aj ▸ ha_in)
              · omega
            exact ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega⟩
          · exact ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega⟩
        exact ⟨a, ⟨ha_in, ha_out.2⟩, by rw [hm_out a ha_out.1, ha_eq]⟩
  · intro t ht _
    by_cases hmid : j.val ≤ t.val ∧ t.val < i.val
    · dsimp only [m]
      rw [splitSpineMove12_of_mem sp (algo2C1 sp S) hmid]
      exact Or.inr (sp.graph_adj_succ t (by omega))
    · rw [hm_out t hmid]
      exact (fullspinemove_C1_to_C2 sp hS).2.2 t ht

/-- Split spine movement from `C₂` to `C₁` (`lem:splitspinemove`, Part 2, `main.tex:1029`,
Appendix, extended uniformly to `j = i = farIdx` for Case 2a with `a = f`):
`x_j` exits to the cycle (`j` excluded from domain), `Φ₂ ∪ {x_i}` shifts to parent, and
`Φ₁, Φ₃` apply hole-parent exchange, leaving `x_i` ready to receive a guard from the cycle. -/
noncomputable def splitSpineMove21 {H : HalinGraph V} (sp : CaterpillarSpine H) (C₂ : Set V)
    (j i : Fin sp.len) (t : Fin sp.len) : Fin sp.len := by
  classical
  exact if hmid : j.val < t.val ∧ t.val ≤ i.val then
    ⟨t.val - 1, by omega⟩
  else
    holeParentExchange sp C₂ t

/-- On the interior segment `j < t ≤ i`, `splitSpineMove21` shifts `t` to `t - 1`. -/
theorem splitSpineMove21_of_mem {H : HalinGraph V} (sp : CaterpillarSpine H) (C₂ : Set V)
    {j i t : Fin sp.len} (hmid : j.val < t.val ∧ t.val ≤ i.val) :
    splitSpineMove21 sp C₂ j i t = ⟨t.val - 1, by omega⟩ := by
  classical
  dsimp only [splitSpineMove21]
  simp only [hmid, and_self, ↓reduceDIte]

/-- **Lemma `lem:splitspinemove`, Part 2** (`main.tex:1029`, Appendix, including `j = i = f`):
For `j ≤ i` with `(vert i ∉ C₂ ∧ j < i) ∨ i = farIdx` and `vert j ∈ C₂`, `splitSpineMove21` maps
`{t | vert t ∈ C₂ ∧ t ≠ j}` bijectively onto `{t | vert t ∈ C₁ ∧ t ≠ i}`. -/
theorem splitspinemove_C2_to_C1 {H : HalinGraph V} (sp : CaterpillarSpine H) {S : Set V}
    (hS : H.graph.IsVertexCover S) {j i : Fin sp.len}
    (hji : j.val ≤ i.val)
    (hi_cond : (sp.vert i ∉ algo2C2 sp S ∧ j.val < i.val) ∨ i = sp.farIdx)
    (hj_in : sp.vert j ∈ algo2C2 sp S) :
    let m := splitSpineMove21 sp (algo2C2 sp S) j i
    Set.InjOn m { t | sp.vert t ∈ algo2C2 sp S ∧ t ≠ j } ∧
    m '' { t | sp.vert t ∈ algo2C2 sp S ∧ t ≠ j } =
      { t | sp.vert t ∈ algo2C1 sp S ∧ t ≠ i } ∧
    (∀ t, sp.vert t ∈ algo2C2 sp S → t ≠ j →
      sp.vert (m t) = sp.vert t ∨ H.graph.Adj (sp.vert t) (sp.vert (m t))) ∧
    (sp.vert i ∈ algo2C1 sp S) := by
  classical
  have hvc2 : H.graph.IsVertexCover (algo2C2 sp S) := (algo2_isVertexCover_and_same_size sp hS).2.1
  have hfar : sp.far ∈ algo2C1 sp S := (algo2_far_mem_C1_and_root_mem_C2 sp S).1
  have hi_in_C1 : sp.vert i ∈ algo2C1 sp S := by
    rcases hi_cond with ⟨hi_not, _⟩ | rfl
    · by_cases hlt : i.val + 1 < sp.len
      · have hsucc : sp.vert ⟨i.val + 1, hlt⟩ ∈ algo2C2 sp S :=
          (hvc2 (sp.graph_adj_succ i hlt)).resolve_left hi_not
        rcases (vert_mem_algo2C2_iff sp S _).mp hsucc with hz | ⟨_, hpar⟩
        · dsimp only at hz; omega
        · have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin sp.len) = i := Fin.ext (by dsimp only; omega)
          rwa [heq] at hpar
      · have ieq : i = sp.farIdx := Fin.ext (by rw [sp.val_farIdx]; omega)
        rw [ieq]; exact hfar
    · exact hfar
  intro m
  have hm_mid : ∀ t : Fin sp.len, j.val < t.val → t.val ≤ i.val →
      (m t).val = t.val - 1 := fun t h1 h2 ↦ by
    dsimp only [m, splitSpineMove21]; simp [h1, h2]
  have hm_out : ∀ t : Fin sp.len, ¬ (j.val < t.val ∧ t.val ≤ i.val) →
      m t = holeParentExchange sp (algo2C2 sp S) t := fun t h ↦ by
    dsimp only [m, splitSpineMove21]; simp only [h, ↓reduceDIte]
  have hm_phi3_lt : ∀ t : Fin sp.len, t.val < j.val → (m t).val < j.val := by
    intro t ht
    rw [hm_out t (by omega)]
    dsimp only [holeParentExchange]
    split_ifs with h1
    · by_cases htj : t.val + 1 = j.val
      · exfalso
        have heq : (⟨t.val + 1, h1.1⟩ : Fin sp.len) = j := Fin.ext htj
        exact h1.2 (heq ▸ hj_in)
      · dsimp only; omega
    · omega
  have hm_phi1_gt : ∀ t : Fin sp.len, i.val < t.val → i.val < (m t).val := by
    intro t ht
    rw [hm_out t (by omega)]
    dsimp only [holeParentExchange]
    split_ifs
    · dsimp only; omega
    · omega
  refine ⟨?_, ?_, ?_, hi_in_C1⟩
  · intro a ha b hb heq
    simp only [Set.mem_ofPred_eq] at ha hb
    by_cases ha_mid : j.val < a.val ∧ a.val ≤ i.val <;>
    by_cases hb_mid : j.val < b.val ∧ b.val ≤ i.val
    · have h1 := hm_mid a ha_mid.1 ha_mid.2
      have h2 := hm_mid b hb_mid.1 hb_mid.2
      have hv := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · exfalso
      have h1 := hm_mid a ha_mid.1 ha_mid.2
      have hv := congrArg Fin.val heq
      have hbl : b.val < j.val ∨ i.val < b.val := by
        have hbj : b.val ≠ j.val := fun h ↦ hb.2 (Fin.ext h)
        omega
      rcases hbl with hlt | hgt
      · have h2 := hm_phi3_lt b hlt; omega
      · have h2 := hm_phi1_gt b hgt; omega
    · exfalso
      have h2 := hm_mid b hb_mid.1 hb_mid.2
      have hv := congrArg Fin.val heq
      have hal : a.val < j.val ∨ i.val < a.val := by
        have haj : a.val ≠ j.val := fun h ↦ ha.2 (Fin.ext h)
        omega
      rcases hal with hlt | hgt
      · have h1 := hm_phi3_lt a hlt; omega
      · have h1 := hm_phi1_gt a hgt; omega
    · rw [hm_out a ha_mid, hm_out b hb_mid] at heq
      exact (fullspinemove_C2_to_C1 sp hS).1 ha.1 hb.1 heq
  · ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ⟨ha_in, ha_nej⟩, rfl⟩
      by_cases ha_mid : j.val < a.val ∧ a.val ≤ i.val
      · have hval := hm_mid a ha_mid.1 ha_mid.2
        refine ⟨?_, fun heq ↦ by have := congrArg Fin.val heq; omega⟩
        rcases (vert_mem_algo2C2_iff sp S a).mp ha_in with ha0 | ⟨_, hpar⟩
        · omega
        · have heq : (⟨a.val - 1, by omega⟩ : Fin sp.len) = m a := Fin.ext (by dsimp only; omega)
          rwa [← heq]
      · rw [hm_out a ha_mid]
        have hal : a.val < j.val ∨ i.val < a.val := by
          have haj : a.val ≠ j.val := fun h ↦ ha_nej (Fin.ext h)
          omega
        have hin1 : sp.vert (holeParentExchange sp (algo2C2 sp S) a) ∈ algo2C1 sp S := by
          have hmem : holeParentExchange sp (algo2C2 sp S) a ∈
              holeParentExchange sp (algo2C2 sp S) '' { t | sp.vert t ∈ algo2C2 sp S } :=
            ⟨a, ha_in, rfl⟩
          rw [(fullspinemove_C2_to_C1 sp hS).2.1] at hmem
          exact hmem
        refine ⟨hin1, fun heq ↦ ?_⟩
        have hmv : (m a).val = i.val := by rw [hm_out a ha_mid, heq]
        rcases hal with hlt | hgt
        · have := hm_phi3_lt a hlt; omega
        · have := hm_phi1_gt a hgt; omega
    · rintro ⟨hk1, hkne⟩
      have hkne_v : k.val ≠ i.val := fun h ↦ hkne (Fin.ext h)
      by_cases hk_mid : j.val ≤ k.val ∧ k.val < i.val
      · let a : Fin sp.len := ⟨k.val + 1, by omega⟩
        have ha_in : sp.vert a ∈ algo2C2 sp S := by
          rw [vert_mem_algo2C2_iff]; right; refine ⟨by dsimp [a]; omega, ?_⟩
          have heq : (⟨a.val - 1, by omega⟩ : Fin sp.len) = k := Fin.ext (by dsimp [a])
          rwa [heq]
        refine ⟨a, ⟨ha_in, fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega⟩, ?_⟩
        apply Fin.ext
        rw [hm_mid a (by dsimp [a]; omega) (by dsimp [a]; omega)]
        dsimp [a]
      · have hkl : k.val < j.val ∨ i.val < k.val := by omega
        have hk_pre : k ∈ holeParentExchange sp (algo2C2 sp S) ''
            { t | sp.vert t ∈ algo2C2 sp S } := by
          rw [(fullspinemove_C2_to_C1 sp hS).2.1]; exact hk1
        obtain ⟨a, ha_in, ha_eq⟩ := hk_pre
        have ha_le : a.val ≤ k.val ∧ k.val ≤ a.val + 1 := by
          dsimp only [holeParentExchange] at ha_eq
          split_ifs at ha_eq
          · have := congrArg Fin.val ha_eq; dsimp only at this; omega
          · have := congrArg Fin.val ha_eq; omega
        have ha_out : ¬ (j.val < a.val ∧ a.val ≤ i.val) ∧ a ≠ j := by
          rcases hkl with hlt | hgt
          · exact ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega⟩
          · have ha_nei : a.val ≠ i.val := by
              intro heq
              have ai : a = i := Fin.ext heq
              rcases hi_cond with ⟨hi_not, _⟩ | rfl
              · exact hi_not (ai ▸ ha_in)
              · have := sp.two_le_len
                rw [sp.val_farIdx] at hgt; omega
            exact ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega⟩
        exact ⟨a, ⟨ha_in, ha_out.2⟩, by rw [hm_out a ha_out.1, ha_eq]⟩
  · intro t ht _
    by_cases hmid : j.val < t.val ∧ t.val ≤ i.val
    · dsimp only [m]
      rw [splitSpineMove21_of_mem sp (algo2C2 sp S) hmid]
      exact Or.inr (sp.graph_adj_pred t (by omega))
    · rw [hm_out t hmid]
      exact (fullspinemove_C2_to_C1 sp hS).2.2 t ht

/-- Open anticlockwise arc `Ψ₁(ci, cj) = (ci, cj)` on `ZMod l`. -/
def cycleArc1 {l : ℕ} (ci cj : ZMod l) : Set (ZMod l) :=
  { t | 0 < (t - ci).val ∧ (t - ci).val < (cj - ci).val }

/-- Open anticlockwise arc `Ψ₂(ci, cj) = (cj, ci)` on `ZMod l`. -/
def cycleArc2 {l : ℕ} (ci cj : ZMod l) : Set (ZMod l) :=
  { t | (cj - ci).val < (t - ci).val }

/-- Split cycle movement from `C₁` to `C₂` (`lem:spiltcyclemove`, Part 1, `main.tex:1540`):
anticlockwise shift on `Ψ₁(ci, cj)`, restricted clockwise shift on `Ψ₂(ci, cj)`, with `cj`
exiting to the spine and `ci` ready to receive a guard from the spine. -/
noncomputable def splitCycleMove12 (H : HalinGraph V) (C₁ : Set V)
    (ci cj : ZMod H.cycleLen) (t : ZMod H.cycleLen) : ZMod H.cycleLen := by
  classical
  exact if t ∈ cycleArc1 ci cj then t + 1
    else if t ∈ cycleArc2 ci cj then restrictedClockwiseShift H C₁ Set.univ t
    else t

/-- Split cycle movement from `C₂` to `C₁` (`lem:spiltcyclemove`, Part 2, `main.tex:1542`,
Appendix): clockwise shift on `Ψ₂(ci, cj)`, restricted anticlockwise shift on `Ψ₁(ci, cj)`,
with `cj` exiting to the spine and `ci` ready to receive a guard from the spine. -/
noncomputable def splitCycleMove21 (H : HalinGraph V) (C₂ : Set V)
    (ci cj : ZMod H.cycleLen) (t : ZMod H.cycleLen) : ZMod H.cycleLen := by
  classical
  exact if t ∈ cycleArc2 ci cj then t - 1
    else if t ∈ cycleArc1 ci cj then restrictedAnticlockwiseShift H C₂ Set.univ t
    else t

private lemma zmod_sub_val_zero_iff {l : ℕ} [NeZero l] (a b : ZMod l) :
    (a - b).val = 0 ↔ a = b := by
  constructor
  · intro h
    have h0 : a - b = 0 := ZMod.val_injective l (by simpa using h)
    exact sub_eq_zero.mp h0
  · rintro rfl; simp

private lemma zmod_add_one_sub_val {l : ℕ} (hl : 3 ≤ l) (x ci : ZMod l)
    (h1 : (x - ci).val + 1 < l) :
    ((x + 1) - ci).val = (x - ci).val + 1 := by
  have _ : NeZero l := ⟨by omega⟩
  have h1' : (x + 1) - ci = (x - ci) + 1 := by ring
  rw [h1', ZMod.val_add]
  have _ : Fact (1 < l) := ⟨by omega⟩
  rw [ZMod.val_one, Nat.mod_eq_of_lt h1]

private lemma zmod_sub_one_sub_val {l : ℕ} (hl : 3 ≤ l) (x ci : ZMod l)
    (h1 : 0 < (x - ci).val) :
    ((x - 1) - ci).val = (x - ci).val - 1 := by
  have _ : NeZero l := ⟨by omega⟩
  have hlt := ZMod.val_lt (x - ci)
  have hadd : (x - 1 - ci) + 1 = x - ci := by ring
  have hval : ((x - 1 - ci).val + 1) % l = (x - ci).val := by
    have _ : Fact (1 < l) := ⟨by omega⟩
    rw [← ZMod.val_one (n := l), ← ZMod.val_add, hadd]
  have hlt2 := ZMod.val_lt (x - 1 - ci)
  by_cases htop : (x - 1 - ci).val + 1 = l
  · rw [htop, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- **Lemma `lem:spiltcyclemove`, Part 1** (`main.tex:1540, 1630-1695`):
For `ci ≠ cj` with `c_{ci} ∉ C₁` and `c_{cj} ∈ C₁`, `splitCycleMove12` maps
`{t | c_t ∈ C₁ ∧ t ≠ cj}` bijectively onto `{t | c_t ∈ C₂ ∧ t ≠ ci}`. -/
theorem splitcyclemove_C1_to_C2 (H : HalinGraph V) {C₁ C₂ : Set V}
    (hvc₁ : H.graph.IsVertexCover C₁)
    (hshift : ∀ t : ZMod H.cycleLen, H.cycle (t + 1) ∈ C₂ ↔ H.cycle t ∈ C₁)
    {ci cj : ZMod H.cycleLen} (hne : ci ≠ cj)
    (hci_not : H.cycle ci ∉ C₁) (hcj_in : H.cycle cj ∈ C₁) :
    let m := splitCycleMove12 H C₁ ci cj
    Set.InjOn m { t | H.cycle t ∈ C₁ ∧ t ≠ cj } ∧
    m '' { t | H.cycle t ∈ C₁ ∧ t ≠ cj } = { t | H.cycle t ∈ C₂ ∧ t ≠ ci } ∧
    (∀ t, H.cycle t ∈ C₁ → t ≠ cj →
      H.cycle (m t) = H.cycle t ∨ H.graph.Adj (H.cycle t) (H.cycle (m t))) ∧
    H.cycle ci ∈ C₂ := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  have hl3 : 3 ≤ H.cycleLen := H.three_le_cycleLen
  have hcj_pos : 0 < (cj - ci).val := by
    by_contra h0
    have hz : (cj - ci).val = 0 := by omega
    exact hne ((zmod_sub_val_zero_iff cj ci).mp hz).symm
  have hcov_pred : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₁ → H.cycle (t - 1) ∈ C₁ := by
    intro t ht
    have h := hvc₁ (H.graph_adj_cycle_succ (t - 1))
    rw [sub_add_cancel] at h
    exact h.resolve_right ht
  have hcov_succ : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₁ → H.cycle (t + 1) ∈ C₁ := by
    intro t ht
    exact (hvc₁ (H.graph_adj_cycle_succ t)).resolve_left ht
  have hci_in_C2 : H.cycle ci ∈ C₂ := by
    rw [show ci = (ci - 1) + 1 by ring, hshift]; exact hcov_pred ci hci_not
  intro m
  have hpart : ∀ t : ZMod H.cycleLen, t ≠ ci → t ≠ cj → t ∈ cycleArc1 ci cj ∨ t ∈ cycleArc2 ci cj :=
    fun t h1 h2 ↦ by
      have hne0 : (t - ci).val ≠ 0 := fun hz ↦ h1 ((zmod_sub_val_zero_iff t ci).mp hz)
      have hnej : (t - ci).val ≠ (cj - ci).val := fun heq ↦
        h2 (sub_left_inj.mp (ZMod.val_injective _ heq))
      dsimp [cycleArc1, cycleArc2]; omega
  have harc1_img : ∀ t ∈ cycleArc1 ci cj,
      m t = t + 1 ∧ 0 < (m t - ci).val ∧ (m t - ci).val ≤ (cj - ci).val := by
    intro t ht
    have hm : m t = t + 1 := by dsimp only [m, splitCycleMove12]; simp [ht]
    have hlt_j : (cj - ci).val < H.cycleLen := ZMod.val_lt _
    have hv := zmod_add_one_sub_val hl3 t ci (by dsimp [cycleArc1] at ht; omega)
    exact ⟨hm, by rw [hm, hv]; omega, by rw [hm, hv]; dsimp [cycleArc1] at ht; omega⟩
  have harc2_img : ∀ t ∈ cycleArc2 ci cj,
      m t = restrictedClockwiseShift H C₁ Set.univ t ∧ (cj - ci).val < (m t - ci).val := by
    intro t ht
    have hnot1 : t ∉ cycleArc1 ci cj := by dsimp [cycleArc1, cycleArc2] at ht ⊢; omega
    have hm : m t = restrictedClockwiseShift H C₁ Set.univ t := by
      dsimp only [m, splitCycleMove12]; simp [hnot1, ht]
    refine ⟨hm, ?_⟩
    rw [hm, restrictedClockwiseShift_univ]
    by_cases hp : H.cycle (t - 1) ∈ C₁
    · simp only [hp, ↓reduceIte]; exact ht
    · simp only [hp, ↓reduceIte]
      have hpos : 0 < (t - ci).val := by dsimp [cycleArc2] at ht; omega
      have hv := zmod_sub_one_sub_val hl3 t ci hpos
      rw [hv]
      have hne_pred : t - 1 ≠ cj := fun heq ↦ hp (heq ▸ hcj_in)
      have hval_ne : (t - 1 - ci).val ≠ (cj - ci).val := fun heq ↦
        hne_pred (sub_left_inj.mp (ZMod.val_injective _ heq))
      dsimp [cycleArc2] at ht; omega
  refine ⟨?_, ?_, ?_, hci_in_C2⟩
  · intro a ha b hb heq
    simp only [Set.mem_ofPred_eq] at ha hb
    have hane : a ≠ ci := fun h ↦ hci_not (h ▸ ha.1)
    have hbne : b ≠ ci := fun h ↦ hci_not (h ▸ hb.1)
    rcases hpart a hane ha.2 with ha1 | ha2 <;> rcases hpart b hbne hb.2 with hb1 | hb2
    · rw [(harc1_img a ha1).1, (harc1_img b hb1).1] at heq; exact add_right_cancel heq
    · exfalso
      have h1 := (harc1_img a ha1).2.2
      have h2 := (harc2_img b hb2).2
      rw [heq] at h1; omega
    · exfalso
      have h1 := (harc2_img a ha2).2
      have h2 := (harc1_img b hb1).2.2
      rw [heq] at h1; omega
    · rw [(harc2_img a ha2).1, (harc2_img b hb2).1] at heq
      exact (fullcyclemove_restrictedClockwise H hvc₁ hshift).1 ha.1 hb.1 heq
  · ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ⟨ha_in, ha_nej⟩, rfl⟩
      have hane : a ≠ ci := fun h ↦ hci_not (h ▸ ha_in)
      rcases hpart a hane ha_nej with ha1 | ha2
      · obtain ⟨hm, hpos, _⟩ := harc1_img a ha1
        refine ⟨?_, fun heq ↦ by rw [heq, sub_self, ZMod.val_zero] at hpos; omega⟩
        rw [hm, hshift]; exact ha_in
      · obtain ⟨hm, hgt⟩ := harc2_img a ha2
        refine ⟨?_, fun heq ↦ by rw [heq, sub_self, ZMod.val_zero] at hgt; omega⟩
        rw [hm]
        have hmem : restrictedClockwiseShift H C₁ Set.univ a ∈
            restrictedClockwiseShift H C₁ Set.univ '' { t | H.cycle t ∈ C₁ } := ⟨a, ha_in, rfl⟩
        rw [(fullcyclemove_restrictedClockwise H hvc₁ hshift).2] at hmem
        exact hmem
    · rintro ⟨hk2, hkne⟩
      have hk_pred : H.cycle (k - 1) ∈ C₁ := by
        rw [← hshift, sub_add_cancel]; exact hk2
      have hk_pos : 0 < (k - ci).val := by
        by_contra h0; exact hkne ((zmod_sub_val_zero_iff k ci).mp (by omega))
      by_cases hkj : (k - ci).val ≤ (cj - ci).val
      · have hpred_val := zmod_sub_one_sub_val hl3 k ci hk_pos
        have hpred_arc1 : k - 1 ∈ cycleArc1 ci cj := by
          dsimp [cycleArc1]
          have hne_ci : k - 1 ≠ ci := fun h ↦ hci_not (h ▸ hk_pred)
          have hpos' : 0 < (k - 1 - ci).val := by
            by_contra h0; exact hne_ci ((zmod_sub_val_zero_iff (k - 1) ci).mp (by omega))
          omega
        refine ⟨k - 1, ⟨hk_pred, fun heq ↦ ?_⟩, ?_⟩
        · have := congrArg (fun x ↦ (x - ci).val) heq; dsimp [cycleArc1] at hpred_arc1; omega
        · rw [(harc1_img (k - 1) hpred_arc1).1, sub_add_cancel]
      · have hk_arc2 : k ∈ cycleArc2 ci cj := by dsimp [cycleArc2]; omega
        by_cases hk1 : H.cycle k ∈ C₁
        · refine ⟨k, ⟨hk1, fun heq ↦ by subst heq; omega⟩, ?_⟩
          rw [(harc2_img k hk_arc2).1, restrictedClockwiseShift_univ]
          simp [hk_pred]
        · have hsucc_in : H.cycle (k + 1) ∈ C₁ := hcov_succ k hk1
          have hsucc_ne_ci : k + 1 ≠ ci := fun h ↦ hci_not (h ▸ hsucc_in)
          have hsucc_lt : (k - ci).val + 1 < H.cycleLen := by
            have hlt := ZMod.val_lt (k - ci)
            by_contra htop
            have heq : (k - ci).val + 1 = H.cycleLen := by omega
            have h0 : (k + 1 - ci).val = 0 := by
              have _ : Fact (1 < H.cycleLen) := ⟨by omega⟩
              have h1 : k + 1 - ci = (k - ci) + 1 := by ring
              rw [h1, ZMod.val_add, ZMod.val_one, heq, Nat.mod_self]
            exact hsucc_ne_ci ((zmod_sub_val_zero_iff (k + 1) ci).mp h0)
          have hsucc_val := zmod_add_one_sub_val hl3 k ci hsucc_lt
          have hsucc_arc2 : k + 1 ∈ cycleArc2 ci cj := by dsimp [cycleArc2]; omega
          refine ⟨k + 1, ⟨hsucc_in, fun heq ↦ by
            have := congrArg (fun x ↦ (x - ci).val) heq; omega⟩, ?_⟩
          rw [(harc2_img (k + 1) hsucc_arc2).1, restrictedClockwiseShift_univ]
          have hsub : k + 1 - 1 = k := by ring
          simp [hsub, hk1]
  · intro t ht hnej
    have hne_ci : t ≠ ci := fun h ↦ hci_not (h ▸ ht)
    rcases hpart t hne_ci hnej with h1 | h2
    · rw [(harc1_img t h1).1]; exact Or.inr (H.graph_adj_cycle_succ t)
    · rw [(harc2_img t h2).1, restrictedClockwiseShift_univ]
      by_cases hp : H.cycle (t - 1) ∈ C₁
      · simp [hp]
      · simp only [hp, ↓reduceIte]; right
        have h := (H.graph_adj_cycle_succ (t - 1)).symm; simpa using h

/-- **Lemma `lem:spiltcyclemove`, Part 2** (`main.tex:1542`, Appendix):
For `ci ≠ cj` with `c_{ci} ∉ C₂` and `c_{cj} ∈ C₂`, `splitCycleMove21` maps
`{t | c_t ∈ C₂ ∧ t ≠ cj}` bijectively onto `{t | c_t ∈ C₁ ∧ t ≠ ci}`. -/
theorem splitcyclemove_C2_to_C1 (H : HalinGraph V) {C₁ C₂ : Set V}
    (hvc₂ : H.graph.IsVertexCover C₂)
    (hshift : ∀ t : ZMod H.cycleLen, H.cycle (t + 1) ∈ C₂ ↔ H.cycle t ∈ C₁)
    {ci cj : ZMod H.cycleLen} (hne : ci ≠ cj)
    (hci_not : H.cycle ci ∉ C₂) (hcj_in : H.cycle cj ∈ C₂) :
    let m := splitCycleMove21 H C₂ ci cj
    Set.InjOn m { t | H.cycle t ∈ C₂ ∧ t ≠ cj } ∧
    m '' { t | H.cycle t ∈ C₂ ∧ t ≠ cj } = { t | H.cycle t ∈ C₁ ∧ t ≠ ci } ∧
    (∀ t, H.cycle t ∈ C₂ → t ≠ cj →
      H.cycle (m t) = H.cycle t ∨ H.graph.Adj (H.cycle t) (H.cycle (m t))) ∧
    H.cycle ci ∈ C₁ := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  have hl3 : 3 ≤ H.cycleLen := H.three_le_cycleLen
  have hcj_pos : 0 < (cj - ci).val := by
    by_contra h0
    exact hne ((zmod_sub_val_zero_iff cj ci).mp (by omega)).symm
  have hcov_pred : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₂ → H.cycle (t - 1) ∈ C₂ := by
    intro t ht
    have h := hvc₂ (H.graph_adj_cycle_succ (t - 1))
    rw [sub_add_cancel] at h
    exact h.resolve_right ht
  have hcov_succ : ∀ t : ZMod H.cycleLen, H.cycle t ∉ C₂ → H.cycle (t + 1) ∈ C₂ := by
    intro t ht
    exact (hvc₂ (H.graph_adj_cycle_succ t)).resolve_left ht
  have hci_in_C1 : H.cycle ci ∈ C₁ := (hshift ci).mp (hcov_succ ci hci_not)
  intro m
  have hpart : ∀ t : ZMod H.cycleLen, t ≠ ci → t ≠ cj → t ∈ cycleArc1 ci cj ∨ t ∈ cycleArc2 ci cj :=
    fun t h1 h2 ↦ by
      have hne0 : (t - ci).val ≠ 0 := fun hz ↦ h1 ((zmod_sub_val_zero_iff t ci).mp hz)
      have hnej : (t - ci).val ≠ (cj - ci).val := fun heq ↦
        h2 (sub_left_inj.mp (ZMod.val_injective _ heq))
      dsimp [cycleArc1, cycleArc2]; omega
  have harc2_img : ∀ t ∈ cycleArc2 ci cj,
      m t = t - 1 ∧ (cj - ci).val ≤ (m t - ci).val := by
    intro t ht
    have hm : m t = t - 1 := by dsimp only [m, splitCycleMove21]; simp [ht]
    have hv := zmod_sub_one_sub_val hl3 t ci (by dsimp [cycleArc2] at ht; omega)
    exact ⟨hm, by rw [hm, hv]; dsimp [cycleArc2] at ht; omega⟩
  have harc1_img : ∀ t ∈ cycleArc1 ci cj,
      m t = restrictedAnticlockwiseShift H C₂ Set.univ t ∧
      0 < (m t - ci).val ∧ (m t - ci).val < (cj - ci).val := by
    intro t ht
    have hnot2 : t ∉ cycleArc2 ci cj := by dsimp [cycleArc1, cycleArc2] at ht ⊢; omega
    have hm : m t = restrictedAnticlockwiseShift H C₂ Set.univ t := by
      dsimp only [m, splitCycleMove21]; simp [hnot2, ht]
    refine ⟨hm, ?_, ?_⟩
    · rw [hm, restrictedAnticlockwiseShift_univ]
      by_cases hs : H.cycle (t + 1) ∈ C₂
      · simp only [hs, ↓reduceIte]; exact ht.1
      · simp only [hs, ↓reduceIte]
        have hlt_j : (cj - ci).val < H.cycleLen := ZMod.val_lt _
        have hv := zmod_add_one_sub_val hl3 t ci (by dsimp [cycleArc1] at ht; omega)
        omega
    · rw [hm, restrictedAnticlockwiseShift_univ]
      by_cases hs : H.cycle (t + 1) ∈ C₂
      · simp only [hs, ↓reduceIte]; exact ht.2
      · simp only [hs, ↓reduceIte]
        have hlt_j : (cj - ci).val < H.cycleLen := ZMod.val_lt _
        have hv := zmod_add_one_sub_val hl3 t ci (by dsimp [cycleArc1] at ht; omega)
        have hne_succ : t + 1 ≠ cj := fun heq ↦ hs (heq ▸ hcj_in)
        have hval_ne : (t + 1 - ci).val ≠ (cj - ci).val := fun heq ↦
          hne_succ (sub_left_inj.mp (ZMod.val_injective _ heq))
        dsimp [cycleArc1] at ht; omega
  refine ⟨?_, ?_, ?_, hci_in_C1⟩
  · intro a ha b hb heq
    simp only [Set.mem_ofPred_eq] at ha hb
    have hane : a ≠ ci := fun h ↦ hci_not (h ▸ ha.1)
    have hbne : b ≠ ci := fun h ↦ hci_not (h ▸ hb.1)
    rcases hpart a hane ha.2 with ha1 | ha2 <;> rcases hpart b hbne hb.2 with hb1 | hb2
    · rw [(harc1_img a ha1).1, (harc1_img b hb1).1] at heq
      exact (fullcyclemove_restrictedAnticlockwise H hvc₂ hshift).1 ha.1 hb.1 heq
    · exfalso
      have h1 := (harc1_img a ha1).2.2
      have h2 := (harc2_img b hb2).2
      rw [heq] at h1; omega
    · exfalso
      have h1 := (harc2_img a ha2).2
      have h2 := (harc1_img b hb1).2.2
      rw [heq] at h1; omega
    · rw [(harc2_img a ha2).1, (harc2_img b hb2).1] at heq; exact sub_left_inj.mp heq
  · ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ⟨ha_in, ha_nej⟩, rfl⟩
      have hane : a ≠ ci := fun h ↦ hci_not (h ▸ ha_in)
      rcases hpart a hane ha_nej with ha1 | ha2
      · obtain ⟨hm, hpos, _⟩ := harc1_img a ha1
        refine ⟨?_, fun heq ↦ by rw [heq, sub_self, ZMod.val_zero] at hpos; omega⟩
        rw [hm]
        have hmem : restrictedAnticlockwiseShift H C₂ Set.univ a ∈
            restrictedAnticlockwiseShift H C₂ Set.univ '' { t | H.cycle t ∈ C₂ } := ⟨a, ha_in, rfl⟩
        rw [(fullcyclemove_restrictedAnticlockwise H hvc₂ hshift).2] at hmem
        exact hmem
      · obtain ⟨hm, hge⟩ := harc2_img a ha2
        refine ⟨?_, fun heq ↦ by rw [heq, sub_self, ZMod.val_zero] at hge; omega⟩
        rw [hm, ← hshift, sub_add_cancel]; exact ha_in
    · rintro ⟨hk1, hkne⟩
      have hk_succ : H.cycle (k + 1) ∈ C₂ := (hshift k).mpr hk1
      have hk_pos : 0 < (k - ci).val := by
        by_contra h0; exact hkne ((zmod_sub_val_zero_iff k ci).mp (by omega))
      by_cases hkj : (cj - ci).val ≤ (k - ci).val
      · have hsucc_ne_ci : k + 1 ≠ ci := fun h ↦ hci_not (h ▸ hk_succ)
        have hsucc_lt : (k - ci).val + 1 < H.cycleLen := by
          have hlt := ZMod.val_lt (k - ci)
          by_contra htop
          have heq : (k - ci).val + 1 = H.cycleLen := by omega
          have h0 : (k + 1 - ci).val = 0 := by
            have _ : Fact (1 < H.cycleLen) := ⟨by omega⟩
            have h1 : k + 1 - ci = (k - ci) + 1 := by ring
            rw [h1, ZMod.val_add, ZMod.val_one, heq, Nat.mod_self]
          exact hsucc_ne_ci ((zmod_sub_val_zero_iff (k + 1) ci).mp h0)
        have hsucc_val := zmod_add_one_sub_val hl3 k ci hsucc_lt
        have hsucc_arc2 : k + 1 ∈ cycleArc2 ci cj := by dsimp [cycleArc2]; omega
        refine ⟨k + 1, ⟨hk_succ, fun heq ↦ ?_⟩, ?_⟩
        · have := congrArg (fun x ↦ (x - ci).val) heq; dsimp [cycleArc2] at hsucc_arc2; omega
        · rw [(harc2_img (k + 1) hsucc_arc2).1]; ring
      · have hk_arc1 : k ∈ cycleArc1 ci cj := by dsimp [cycleArc1]; omega
        by_cases hk2 : H.cycle k ∈ C₂
        · refine ⟨k, ⟨hk2, fun heq ↦ by subst heq; omega⟩, ?_⟩
          rw [(harc1_img k hk_arc1).1, restrictedAnticlockwiseShift_univ]
          simp [hk_succ]
        · have hpred_in : H.cycle (k - 1) ∈ C₂ := hcov_pred k hk2
          have hpred_ne_ci : k - 1 ≠ ci := fun h ↦ hci_not (h ▸ hpred_in)
          have hpred_val := zmod_sub_one_sub_val hl3 k ci hk_pos
          have hpred_pos : 0 < (k - 1 - ci).val := by
            by_contra h0; exact hpred_ne_ci ((zmod_sub_val_zero_iff (k - 1) ci).mp (by omega))
          have hpred_arc1 : k - 1 ∈ cycleArc1 ci cj := by dsimp [cycleArc1]; omega
          refine ⟨k - 1, ⟨hpred_in, fun heq ↦ by
            have := congrArg (fun x ↦ (x - ci).val) heq; omega⟩, ?_⟩
          rw [(harc1_img (k - 1) hpred_arc1).1, restrictedAnticlockwiseShift_univ]
          simp [hk2]
  · intro t ht hnej
    have hne_ci : t ≠ ci := fun h ↦ hci_not (h ▸ ht)
    rcases hpart t hne_ci hnej with h1 | h2
    · rw [(harc1_img t h1).1, restrictedAnticlockwiseShift_univ]
      by_cases hs : H.cycle (t + 1) ∈ C₂
      · simp [hs]
      · simp only [hs, ↓reduceIte]; exact Or.inr (H.graph_adj_cycle_succ t)
    · rw [(harc2_img t h2).1]; right
      have h := (H.graph_adj_cycle_succ (t - 1)).symm; simpa using h

end MovementLemmas


end Papers.arxiv_2607_23155
