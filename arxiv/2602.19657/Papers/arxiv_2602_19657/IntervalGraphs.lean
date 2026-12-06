module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Paul G Spirakis,
   "Exploration of Always $S$-Connected Temporal Graphs", arXiv:2602.19657v1,
   https://arxiv.org/abs/2602.19657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19657.Divisions
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Graphs, Maximal Cliques, Clique Paths, and Division Counterexample

This module formalizes interval graphs (reusing
`PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph` and
`PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr`), their maximal cliques and
clique-path representation, the maximal-clique count bound (`main.tex:465-474`), and a
counterexample on the squared paths $P_{m^3}^2$ refuting the literal `(4 n^(2/3), χ_k)`-division
claim (`main.tex:476-482`) for every strictness constant `c > 0`. The sharp repaired division
theorem and exploration bound are in `Papers.arxiv_2602_19657.IntervalExploration`.

## Main definitions

* `Papers.arxiv_2602_19657.IsIntervalRepr`: closed real interval representation `[l v, r v]` of
  a simple graph `G` (backed by `PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr`).
* `Papers.arxiv_2602_19657.IsIntervalGraph`: closed real interval-graph predicate.
* `Papers.arxiv_2602_19657.IsMaximalClique`: inclusion-maximal clique of `G` (backed by
  `Maximal G.IsClique`).
* `Papers.arxiv_2602_19657.maximalCliques`: finset of all inclusion-maximal cliques
  (`Maximal G.IsClique`) of a finite simple graph `G` (kept free of
  `PaperLib.Combinatorics.GraphMinor.Treewidth` so downstream modules importing
  `CslibFrontier`'s treewidth API do not inherit a symbol clash on `SimpleGraph.Iso.treewidth_eq`).
* `Papers.arxiv_2602_19657.squaredPathGraph`: the squared path graph $P_n^2$ on `Fin n`.

## Main results

* `Papers.arxiv_2602_19657.card_maximalCliques_le_card`: Lemma (`main.tex:465-474`) — every
  nonempty finite interval graph on `n` vertices has at most `n` maximal cliques.
* `Papers.arxiv_2602_19657.exists_cliquePath`: clique-path representation of a finite interval
  graph satisfying the running-intersection property.
* `Papers.arxiv_2602_19657.counterexample_interval_division`: disproof of the literal
  `(4 n^(2/3), χ_k)`-division statement (`main.tex:476-482`) on the squared paths $P_{m^3}^2$,
  showing no strict `(4 m^2, 3)`-division exists for any strictness constant `c > 0`.
-/

public section

namespace Papers.arxiv_2602_19657

open PaperLib.Combinatorics.IntervalGraph
  (IsClosedIntervalRepr isClosedIntervalRepr_iff_max_le_min
   isIntervalGraph_iff_exists_isClosedIntervalRepr)

universe u

section IntervalDefs

variable {V : Type u}

/-- A closed real interval representation `(l, r)` of `G`: every vertex `v` is assigned a nonempty
closed interval `[l v, r v]`, and two distinct vertices are adjacent iff their intervals overlap. -/
@[nolint defsWithUnderscore]
def IsIntervalRepr (G : SimpleGraph V) (l r : V → ℝ) : Prop :=
  IsClosedIntervalRepr G l r

/-- Characterization of `IsIntervalRepr`. -/
theorem isIntervalRepr_iff (G : SimpleGraph V) (l r : V → ℝ) :
    IsIntervalRepr G l r ↔
      (∀ v : V, l v ≤ r v) ∧
      ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ max (l u) (l v) ≤ min (r u) (r v) := by
  rw [IsIntervalRepr, isClosedIntervalRepr_iff_max_le_min]
  refine and_congr_right fun _ ↦ ⟨fun h u v ↦ ?_, fun h u v hne ↦ ?_⟩
  · exact ⟨fun hadj ↦ ⟨hadj.ne, (h hadj.ne).mp hadj⟩, fun ⟨hne, hmax⟩ ↦ (h hne).mpr hmax⟩
  · exact ⟨fun hadj ↦ ((h u v).mp hadj).2, fun hmax ↦ (h u v).mpr ⟨hne, hmax⟩⟩

/-- A simple graph `G` admits a closed real interval representation. -/
@[nolint defsWithUnderscore]
def IsIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, IsIntervalRepr G l r

/-- Characterization of `IsIntervalGraph`. -/
theorem isIntervalGraph_iff (G : SimpleGraph V) :
    IsIntervalGraph G ↔ ∃ l r : V → ℝ, IsIntervalRepr G l r :=
  Iff.rfl

/-- On finite vertex types, closed real interval representability coincides with
`PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph`. -/
theorem isIntervalGraph_iff_paperLib [Finite V] (G : SimpleGraph V) :
    IsIntervalGraph G ↔ PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G :=
  isIntervalGraph_iff_exists_isClosedIntervalRepr.symm

/-- `C` is an inclusion-maximal clique of `G`. -/
@[nolint defsWithUnderscore]
def IsMaximalClique (G : SimpleGraph V) (C : Finset V) : Prop :=
  Maximal G.IsClique (C : Set V)

/-- Characterization of `IsMaximalClique`. -/
theorem isMaximalClique_iff (G : SimpleGraph V) (C : Finset V) :
    IsMaximalClique G C ↔
      G.IsClique (C : Set V) ∧ ∀ v : V, G.IsClique (insert v (C : Set V)) → v ∈ C := by
  constructor
  · intro hC
    refine ⟨hC.prop, fun v hv ↦ ?_⟩
    exact hC.le_of_ge hv (Set.subset_insert v (C : Set V)) (Set.mem_insert v (C : Set V))
  · rintro ⟨hcl, hmax⟩
    refine ⟨hcl, fun S hS hsub v hvS ↦ hmax v ?_⟩
    exact hS.subset (Set.insert_subset_iff.mpr ⟨hvS, hsub⟩)

/-- The finset of all inclusion-maximal cliques of a finite simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def maximalCliques [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun C : Finset V ↦ Maximal G.IsClique (C : Set V)

/-- Membership characterization of `maximalCliques`. -/
@[simp]
theorem mem_maximalCliques [Fintype V] {G : SimpleGraph V} {C : Finset V} :
    C ∈ maximalCliques G ↔ Maximal G.IsClique (C : Set V) := by
  classical
  simp [maximalCliques]

/-- Every clique of a finite graph extends to an inclusion-maximal clique. -/
theorem exists_maximalClique_superset [Fintype V] {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsClique (K : Set V)) :
    ∃ C ∈ maximalCliques G, K ⊆ C := by
  classical
  have hind : ∀ d : ℕ, ∀ K : Finset V, Fintype.card V - K.card = d →
      G.IsClique (K : Set V) → ∃ C ∈ maximalCliques G, K ⊆ C := by
    intro d
    induction d with
    | zero =>
      intro K hcard hcl
      refine ⟨K, mem_maximalCliques.mpr ⟨hcl, fun S hS hsub v hvS ↦ ?_⟩, Finset.Subset.rfl⟩
      by_contra hv
      have hsub' : insert v K ⊆ Finset.univ := Finset.subset_univ _
      have hcard_lt : K.card < Fintype.card V := by
        have h1 : (insert v K).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem hv] at h1
        omega
      omega
    | succ d ih =>
      intro K hcard hcl
      by_cases hmax : Maximal G.IsClique (K : Set V)
      · exact ⟨K, mem_maximalCliques.mpr hmax, Finset.Subset.rfl⟩
      · have hnot : ∃ S : Set V, G.IsClique S ∧ (K : Set V) ⊆ S ∧ ¬ S ⊆ (K : Set V) := by
          by_contra h
          push Not at h
          exact hmax ⟨hcl, fun S hS hsub ↦ h S hS hsub⟩
        obtain ⟨S, hS, hK_sub_S, hnot_sub⟩ := hnot
        rw [Set.not_subset] at hnot_sub
        obtain ⟨v, hvS, hvnot⟩ := hnot_sub
        have hvcl' : G.IsClique ((insert v K : Finset V) : Set V) := by
          rw [Finset.coe_insert]
          exact hS.subset (Set.insert_subset_iff.mpr ⟨hvS, hK_sub_S⟩)
        have hvnot' : v ∉ K := hvnot
        have hcard' : Fintype.card V - (insert v K).card = d := by
          rw [Finset.card_insert_of_notMem hvnot']
          have hle : K.card ≤ Fintype.card V := Finset.card_le_univ K
          omega
        obtain ⟨C, hC, hsub⟩ := ih (insert v K) hcard' hvcl'
        exact ⟨C, hC, (Finset.subset_insert v K).trans hsub⟩
  exact hind (Fintype.card V - K.card) K rfl hK

/-- Every inclusion-maximal clique of a nonempty graph is nonempty. -/
theorem IsMaximalClique.nonempty [Nonempty V] {G : SimpleGraph V} {C : Finset V}
    (hC : IsMaximalClique G C) : C.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsub : ({v} : Set V) ⊆ ((∅ : Finset V) : Set V) :=
    hC.le_of_ge (by simp [SimpleGraph.IsClique]) (by simp)
  exact Set.notMem_empty v (Finset.coe_empty (α := V) ▸ hsub (Set.mem_singleton v))

/-- Every inclusion-maximal clique of a nonempty finite graph is nonempty. -/
theorem mem_maximalCliques_nonempty [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {C : Finset V} (hC : C ∈ maximalCliques G) : C.Nonempty :=
  IsMaximalClique.nonempty (mem_maximalCliques.mp hC)

/-- Every finite graph admits an antitone enumeration of its maximal cliques by cardinality. -/
theorem exists_antitone_maximalCliques_equiv [Fintype V] (G : SimpleGraph V) :
    ∃ e : Fin (maximalCliques G).card ≃ {C // C ∈ maximalCliques G},
      Antitone fun i ↦ (e i).val.card := by
  classical
  let L : List {C // C ∈ maximalCliques G} := (maximalCliques G).attach.toList
  let r : {C // C ∈ maximalCliques G} → {C // C ∈ maximalCliques G} → Bool :=
    fun a b ↦ decide (b.val.card ≤ a.val.card)
  let S : List {C // C ∈ maximalCliques G} := L.mergeSort r
  have hperm : S.Perm L := List.mergeSort_perm L r
  have hlen : S.length = (maximalCliques G).card := by
    rw [hperm.length_eq]
    simp [L]
  have hnodup : S.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hpw : S.Pairwise (fun a b ↦ b.val.card ≤ a.val.card) := by
    have h1 := List.pairwise_mergeSort (le := r)
      (by intro a b c hab hbc; simp only [r, decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [r, Bool.or_eq_true, decide_eq_true_eq]; omega) L
    exact h1.imp fun h ↦ of_decide_eq_true h
  let f : Fin (maximalCliques G).card → {C // C ∈ maximalCliques G} :=
    fun i ↦ S.get ⟨i.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hidx := (List.nodup_iff_injective_get.mp hnodup) hij
    have hval := congrArg Fin.val hidx
    exact Fin.ext hval
  have hf_card : Fintype.card (Fin (maximalCliques G).card) =
      Fintype.card {C // C ∈ maximalCliques G} := by
    rw [Fintype.card_fin, Fintype.card_coe]
  let e : Fin (maximalCliques G).card ≃ {C // C ∈ maximalCliques G} :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩)
  refine ⟨e, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.mp hpw ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt

end IntervalDefs

section CliquePath

variable {V : Type u}

/-- The set of vertices whose intervals `[l v, r v]` contain a point `x : ℝ`. -/
private noncomputable def cliqueAt [Fintype V] (l r : V → ℝ) (x : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ l v ≤ x ∧ x ≤ r v

private lemma cliqueAt_isClique [Fintype V] {G : SimpleGraph V} {l r : V → ℝ}
    (hrep : IsClosedIntervalRepr G l r) (x : ℝ) :
    G.IsClique ((cliqueAt l r x : Finset V) : Set V) := by
  classical
  intro u hu v hv huv
  simp only [Finset.mem_coe, cliqueAt, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact (hrep.adj_iff_max_le_min huv).mpr (le_trans (max_le hu.1 hv.1) (le_min hu.2 hv.2))

private lemma exists_leftMax_eq_cliqueAt [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {l r : V → ℝ} (hrep : IsClosedIntervalRepr G l r) {C : Finset V}
    (hC : C ∈ maximalCliques G) :
    ∃ v ∈ C, C = cliqueAt l r (l v) ∧ ∀ u ∈ C, l u ≤ l v := by
  classical
  have hmax := mem_maximalCliques.mp hC
  have hne : C.Nonempty := mem_maximalCliques_nonempty hC
  obtain ⟨v, hvC, hvmax⟩ := Finset.exists_max_image C l hne
  refine ⟨v, hvC, ?_, hvmax⟩
  ext u
  simp only [cliqueAt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro huC
    refine ⟨hvmax u huC, ?_⟩
    by_cases huv : u = v
    · rw [huv]; exact hrep.le v
    · have hadj : G.Adj u v := hmax.prop huC hvC huv
      have hov := (hrep.adj_iff_max_le_min huv).mp hadj
      exact le_trans (le_max_right (l u) (l v)) (le_trans hov (min_le_left (r u) (r v)))
  · intro hu_at
    have hsub : insert u (C : Set V) ⊆ (cliqueAt l r (l v) : Set V) := by
      intro w hw
      simp only [Finset.mem_coe, cliqueAt, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Set.mem_insert_iff.mp hw with rfl | hwC
      · exact hu_at
      · refine ⟨hvmax w hwC, ?_⟩
        by_cases hwv : w = v
        · rw [hwv]; exact hrep.le v
        · have hadj : G.Adj w v := hmax.prop hwC hvC hwv
          have hov := (hrep.adj_iff_max_le_min hwv).mp hadj
          exact le_trans (le_max_right (l w) (l v)) (le_trans hov (min_le_left (r w) (r v)))
    have hcl : G.IsClique (insert u (C : Set V)) := (cliqueAt_isClique hrep (l v)).subset hsub
    exact hmax.le_of_ge hcl (Set.subset_insert u _) (Set.mem_insert u _)

/-- Lemma (`main.tex:465-474`): every nonempty finite interval graph on `n` vertices contains at
most `n` inclusion-maximal cliques. -/
theorem card_maximalCliques_le_card [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G) :
    (maximalCliques G).card ≤ Fintype.card V := by
  classical
  obtain ⟨l, r, hrep⟩ := isIntervalGraph_iff_exists_isClosedIntervalRepr.mp hG
  have hex : ∀ C ∈ maximalCliques G, ∃ v : V, C = cliqueAt l r (l v) := by
    intro C hC
    obtain ⟨v, _, hEq, _⟩ := exists_leftMax_eq_cliqueAt hrep hC
    exact ⟨v, hEq⟩
  let pick : Finset V → V := fun C ↦
    if hC : C ∈ maximalCliques G then (hex C hC).choose else Classical.arbitrary V
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn pick (fun _ _ ↦ Finset.mem_univ _) ?_
  intro C₁ hC₁ C₂ hC₂ hpeq
  have h1 : C₁ = cliqueAt l r (l (pick C₁)) := by
    simp only [pick, Finset.mem_coe.mp hC₁, dite_true]
    exact (hex C₁ (Finset.mem_coe.mp hC₁)).choose_spec
  have h2 : C₂ = cliqueAt l r (l (pick C₂)) := by
    simp only [pick, Finset.mem_coe.mp hC₂, dite_true]
    exact (hex C₂ (Finset.mem_coe.mp hC₂)).choose_spec
  rw [h1, h2, hpeq]

/-- Every nonempty finite interval graph admits a clique path: a bijection from
`Fin (maximalCliques G).card` onto `maximalCliques G` satisfying the running-intersection property
(`i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j`). -/
theorem exists_cliquePath [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G) :
    ∃ bag : Fin (maximalCliques G).card → Finset V,
      Function.Injective bag ∧
      (∀ i, bag i ∈ maximalCliques G) ∧
      (∀ C ∈ maximalCliques G, ∃ i, bag i = C) ∧
      (∀ {v : V} {i j k : Fin (maximalCliques G).card},
        i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j) := by
  classical
  obtain ⟨l, r, hrep⟩ := isIntervalGraph_iff_exists_isClosedIntervalRepr.mp hG
  have hpt : ∀ C ∈ maximalCliques G, ∃ x : ℝ, C = cliqueAt l r x := by
    intro C hC
    obtain ⟨v, _, hEq, _⟩ := exists_leftMax_eq_cliqueAt hrep hC
    exact ⟨l v, hEq⟩
  let xOf : Finset V → ℝ := fun C ↦ if hC : C ∈ maximalCliques G then (hpt C hC).choose else 0
  have hxOf_eq : ∀ C ∈ maximalCliques G, C = cliqueAt l r (xOf C) := by
    intro C hC
    simp only [xOf, hC, dite_true]
    exact (hpt C hC).choose_spec
  have hxOf_inj : Set.InjOn xOf (maximalCliques G : Set (Finset V)) := by
    intro C₁ h1 C₂ h2 heq
    rw [hxOf_eq C₁ h1, hxOf_eq C₂ h2, heq]
  let X : Finset ℝ := (maximalCliques G).image xOf
  have hX_card : X.card = (maximalCliques G).card := Finset.card_image_of_injOn hxOf_inj
  let pts : List ℝ := X.sort (· ≤ ·)
  have hpts_len : pts.length = (maximalCliques G).card := by
    rw [Finset.length_sort, hX_card]
  have hpts_pw : pts.Pairwise (· ≤ ·) := Finset.pairwise_sort X (· ≤ ·)
  have hpts_mono : ∀ i j : Fin (maximalCliques G).card, i ≤ j →
      pts.get ⟨i.val, by omega⟩ ≤ pts.get ⟨j.val, by omega⟩ := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hpts_pw ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
  have hpts_nodup : pts.Nodup := Finset.sort_nodup X (· ≤ ·)
  let bag : Fin (maximalCliques G).card → Finset V :=
    fun i ↦ cliqueAt l r (pts.get ⟨i.val, by omega⟩)
  have hbag_mem : ∀ i, bag i ∈ maximalCliques G := by
    intro i
    have hx_mem : pts.get ⟨i.val, by omega⟩ ∈ X :=
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem pts ⟨i.val, by omega⟩)
    obtain ⟨C, hC, hxC⟩ := Finset.mem_image.mp hx_mem
    have hEq : bag i = C := by
      dsimp only [bag]
      rw [← hxC, ← hxOf_eq C hC]
    rw [hEq]; exact hC
  have hbag_inj : Function.Injective bag := by
    intro i j hij
    have hi_mem : pts.get ⟨i.val, by omega⟩ ∈ X :=
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem pts ⟨i.val, by omega⟩)
    have hj_mem : pts.get ⟨j.val, by omega⟩ ∈ X :=
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem pts ⟨j.val, by omega⟩)
    obtain ⟨C₁, hC₁, h1⟩ := Finset.mem_image.mp hi_mem
    obtain ⟨C₂, hC₂, h2⟩ := Finset.mem_image.mp hj_mem
    have hC12 : C₁ = C₂ := by
      calc C₁ = cliqueAt l r (xOf C₁) := hxOf_eq C₁ hC₁
        _ = bag i := by dsimp only [bag]; rw [h1]
        _ = bag j := hij
        _ = cliqueAt l r (xOf C₂) := by dsimp only [bag]; rw [h2]
        _ = C₂ := (hxOf_eq C₂ hC₂).symm
    have hpt_eq : pts.get ⟨i.val, by omega⟩ = pts.get ⟨j.val, by omega⟩ := by
      rw [← h1, ← h2, hC12]
    have hval := congrArg Fin.val ((List.nodup_iff_injective_get.mp hpts_nodup) hpt_eq)
    exact Fin.ext hval
  have hbag_surj : ∀ C ∈ maximalCliques G, ∃ i, bag i = C := by
    intro C hC
    have hx_mem : xOf C ∈ pts :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hx_mem
    refine ⟨⟨idx.val, by omega⟩, ?_⟩
    dsimp only [bag]
    rw [hidx, ← hxOf_eq C hC]
  refine ⟨bag, hbag_inj, hbag_mem, hbag_surj, ?_⟩
  intro v i j k hij hjk hvi hvk
  simp only [bag, cliqueAt, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvk ⊢
  exact ⟨le_trans hvi.1 (hpts_mono i j hij), le_trans (hpts_mono j k hjk) hvk.2⟩

/-- Clique-path separation: in a clique path, any edge between a vertex in `⋃_{i < m} bag i` and
a vertex in `⋃_{j > m} bag j` must have an endpoint in `bag m`. -/
theorem cliquePath_sep [Fintype V] {G : SimpleGraph V} {p : ℕ}
    {bag : Fin p → Finset V}
    (hsurj : ∀ C ∈ maximalCliques G, ∃ i, bag i = C)
    (hri : ∀ {v : V} {i j k : Fin p}, i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j)
    {m : Fin p} {u v : V}
    (hu : ∃ i < m, u ∈ bag i) (hv : ∃ j > m, v ∈ bag j)
    (hu_not : u ∉ bag m) (hv_not : v ∉ bag m) :
    ¬ G.Adj u v := by
  classical
  intro hadj
  have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hab
  obtain ⟨C, hC, hsub⟩ := exists_maximalClique_superset hcl
  obtain ⟨t, ht⟩ := hsurj C hC
  have hut : u ∈ bag t := ht.symm ▸ hsub (by simp)
  have hvt : v ∈ bag t := ht.symm ▸ hsub (by simp)
  obtain ⟨i, him, hui⟩ := hu
  obtain ⟨j, hmj, hvj⟩ := hv
  rcases le_total t m with htm | hmt
  · exact hv_not (hri htm (le_of_lt hmj) hvt hvj)
  · exact hu_not (hri (le_of_lt him) hmt hui hut)

end CliquePath

section IntervalCounterexample

/-- The squared path graph $P_n^2$ on `Fin n`: distinct vertices at distance at most `2` are
adjacent. This is an interval graph with intervals `[i, i + 2]`, and for `n = m^3` it refutes
the literal `(4 n^(2/3), χ_k)`-division claim (`main.tex:476-482`) for every strictness constant
`c > 0`. -/
@[nolint defsWithUnderscore]
def squaredPathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val ≤ v.val + 2 ∧ v.val ≤ u.val + 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `squaredPathGraph n`. -/
theorem squaredPathGraph_adj {n : ℕ} {u v : Fin n} :
    (squaredPathGraph n).Adj u v ↔ u ≠ v ∧ u.val ≤ v.val + 2 ∧ v.val ≤ u.val + 2 :=
  Iff.rfl

/-- `squaredPathGraph n` is an interval graph with intervals `I_i = [i, i + 2]`. -/
theorem isIntervalGraph_squaredPathGraph (n : ℕ) :
    PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph (squaredPathGraph n) := by
  refine PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr.isIntervalGraph
    (l := fun i ↦ (i.val : ℝ)) (r := fun i ↦ (i.val : ℝ) + 2)
    (isClosedIntervalRepr_iff_max_le_min.mpr ⟨fun _ ↦ by linarith, fun u v hne ↦ ?_⟩)
  simp only [squaredPathGraph, hne, ne_eq, not_false_eq_true, true_and, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1r : (u.val : ℝ) ≤ (v.val : ℝ) + 2 := by exact_mod_cast h1
    have h2r : (v.val : ℝ) ≤ (u.val : ℝ) + 2 := by exact_mod_cast h2
    exact ⟨⟨by linarith, h2r⟩, ⟨h1r, by linarith⟩⟩
  · rintro ⟨⟨_, h2r⟩, ⟨h1r, _⟩⟩
    exact ⟨by exact_mod_cast h1r, by exact_mod_cast h2r⟩

/-- Every maximal clique of `squaredPathGraph n` (for `n ≥ 3`) has cardinality exactly `3`. -/
theorem card_eq_three_of_mem_maximalCliques_squaredPathGraph {n : ℕ} (hn : 3 ≤ n)
    {C : Finset (Fin n)} (hC : C ∈ maximalCliques (squaredPathGraph n)) :
    C.card = 3 := by
  classical
  have hmax := mem_maximalCliques.mp hC
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : C.Nonempty := mem_maximalCliques_nonempty hC
  obtain ⟨a, haC, hamin⟩ := Finset.exists_min_image C Fin.val hne
  obtain ⟨b, hbC, hbmax⟩ := Finset.exists_max_image C Fin.val hne
  have hba : b.val ≤ a.val + 2 := by
    by_cases hab : a = b
    · rw [hab]; omega
    · exact (hmax.prop hbC haC (Ne.symm hab)).2.1
  let s : ℕ := min a.val (n - 3)
  have hs_le : s ≤ a.val := Nat.min_le_left _ _
  have hs_n : s + 2 < n := by dsimp only [s]; omega
  have hb_le : b.val ≤ s + 2 := by
    by_cases ha : a.val ≤ n - 3
    · have : s = a.val := Nat.min_eq_left ha
      omega
    · have : s = n - 3 := Nat.min_eq_right (by omega)
      have := b.isLt; omega
  let K : Finset (Fin n) := {⟨s, by omega⟩, ⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩}
  have hK_cl : (squaredPathGraph n).IsClique (K : Set (Fin n)) := by
    intro u hu v hv huv
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    refine ⟨huv, ?_, ?_⟩ <;> rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp <;> omega
  have hC_sub_K : C ⊆ K := by
    intro u huC
    have h1 : a.val ≤ u.val := hamin u huC
    have h2 : u.val ≤ b.val := hbmax u huC
    simp only [K, Finset.mem_insert, Finset.mem_singleton]
    have hcases : u.val = s ∨ u.val = s + 1 ∨ u.val = s + 2 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hK_sub_C : K ⊆ C := by
    intro u huK
    have hcl : (squaredPathGraph n).IsClique (insert u (C : Set (Fin n))) := by
      refine hK_cl.subset ?_
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hwC
      · exact huK
      · exact hC_sub_K hwC
    exact hmax.le_of_ge hcl (Set.subset_insert u _) (Set.mem_insert u _)
  have hEq : C = K := Finset.Subset.antisymm hC_sub_K hK_sub_C
  rw [hEq]
  have hne01 : (⟨s, by omega⟩ : Fin n) ≠ ⟨s + 1, by omega⟩ := fun h ↦ by
    have h' := congrArg Fin.val h; simp at h'
  have hne02 : (⟨s, by omega⟩ : Fin n) ≠ ⟨s + 2, by omega⟩ := fun h ↦ by
    have h' := congrArg Fin.val h; simp at h'
  have hne12 : (⟨s + 1, by omega⟩ : Fin n) ≠ ⟨s + 2, by omega⟩ := fun h ↦ by
    have h' := congrArg Fin.val h; simp at h'
  simp [K, hne01, hne02, hne12]

/-- In any `(r, 3)`-division of `squaredPathGraph n` (`n ≥ 4`), every nonempty region must meet
the four extreme vertices `{0, 1, n - 2, n - 1}`, so at most two nonempty regions exist and at
least `n - 2 * r` vertices must lie in the separator. -/
theorem sep_card_ge_of_division_squaredPathGraph {n r : ℕ} (hn : 4 ≤ n)
    (D : RBDivision (squaredPathGraph n) r 3) :
    n ≤ D.sep.card + 2 * r := by
  classical
  -- Step 1: Every nonempty region `R ∈ D.regions` meets `{0, 1}` or `{n - 2, n - 1}`.
  have hmeet : ∀ R ∈ D.regions, R.Nonempty →
      (∃ u ∈ R, u.val ≤ 1) ∨ (∃ u ∈ R, n - 2 ≤ u.val) := by
    intro R hR hRne
    by_contra h
    push Not at h
    obtain ⟨a, haR, hamin⟩ := Finset.exists_min_image R Fin.val hRne
    obtain ⟨b, hbR, hbmax⟩ := Finset.exists_max_image R Fin.val hRne
    have ha2 : 2 ≤ a.val := by have := h.1 a haR; omega
    have hb2 : b.val + 2 < n := by have := h.2 b hbR; omega
    have hab : a.val ≤ b.val := hamin b hbR
    let x₁ : Fin n := ⟨a.val - 2, by omega⟩
    let x₂ : Fin n := ⟨a.val - 1, by omega⟩
    let y₁ : Fin n := ⟨b.val + 1, by omega⟩
    let y₂ : Fin n := ⟨b.val + 2, by omega⟩
    have hnotR : ∀ z ∈ ({x₁, x₂, y₁, y₂} : Finset (Fin n)), z ∉ R := by
      intro z hz hzR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have h1 := hamin z hzR
      have h2 := hbmax z hzR
      rcases hz with rfl | rfl | rfl | rfl <;> dsimp [x₁, x₂, y₁, y₂] at h1 h2 <;> omega
    have hbdry : ({x₁, x₂, y₁, y₂} : Finset (Fin n)) ⊆
        regionBoundary (squaredPathGraph n) D.sep R := by
      intro z hz
      have hz_notR : z ∉ R := hnotR z hz
      have hadj_R : ∃ u ∈ R, (squaredPathGraph n).Adj u z := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨a, haR, fun h ↦ by have := congrArg Fin.val h; dsimp [x₁] at this; omega,
            by dsimp [x₁]; omega, by dsimp [x₁]; omega⟩
        · exact ⟨a, haR, fun h ↦ by have := congrArg Fin.val h; dsimp [x₂] at this; omega,
            by dsimp [x₂]; omega, by dsimp [x₂]; omega⟩
        · exact ⟨b, hbR, fun h ↦ by have := congrArg Fin.val h; dsimp [y₁] at this; omega,
            by dsimp [y₁]; omega, by dsimp [y₁]; omega⟩
        · exact ⟨b, hbR, fun h ↦ by have := congrArg Fin.val h; dsimp [y₂] at this; omega,
            by dsimp [y₂]; omega, by dsimp [y₂]; omega⟩
      obtain ⟨u, huR, hadj⟩ := hadj_R
      have hmem := D.adj_mem_union_boundary hR huR hadj
      exact (Finset.mem_union.mp hmem).resolve_left hz_notR
    have hcard4 : ({x₁, x₂, y₁, y₂} : Finset (Fin n)).card = 4 := by
      have h12 : x₁ ≠ x₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₁, x₂] at this; omega
      have h13 : x₁ ≠ y₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₁, y₁] at this; omega
      have h14 : x₁ ≠ y₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₁, y₂] at this; omega
      have h23 : x₂ ≠ y₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₂, y₁] at this; omega
      have h24 : x₂ ≠ y₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₂, y₂] at this; omega
      have h34 : y₁ ≠ y₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [y₁, y₂] at this; omega
      simp [h12, h13, h14, h23, h24, h34]
    have hle := Finset.card_le_card hbdry
    have hbdry_le := D.card_boundary_le R hR
    omega
  -- Step 2: At most one region meets `{0, 1}`, and at most one region meets `{n - 2, n - 1}`.
  let leftRegs := D.regions.filter fun R ↦ ∃ u ∈ R, u.val ≤ 1
  let rightRegs := D.regions.filter fun R ↦ ∃ u ∈ R, n - 2 ≤ u.val
  have hleft_le : leftRegs.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun R₁ h₁ R₂ h₂ ↦ ?_
    by_contra hne
    simp only [leftRegs, Finset.mem_filter] at h₁ h₂
    obtain ⟨u₁, hu₁, hle₁⟩ := h₁.2
    obtain ⟨u₂, hu₂, hle₂⟩ := h₂.2
    have hu12 : u₁ ≠ u₂ := fun h ↦
      Finset.disjoint_left.mp (D.pairwise_disjoint h₁.1 h₂.1 hne) hu₁ (h ▸ hu₂)
    exact D.no_cross_edges R₁ h₁.1 R₂ h₂.1 hne u₁ hu₁ u₂ hu₂ ⟨hu12, by omega, by omega⟩
  have hright_le : rightRegs.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun R₁ h₁ R₂ h₂ ↦ ?_
    by_contra hne
    simp only [rightRegs, Finset.mem_filter] at h₁ h₂
    obtain ⟨u₁, hu₁, hge₁⟩ := h₁.2
    obtain ⟨u₂, hu₂, hge₂⟩ := h₂.2
    have hu12 : u₁ ≠ u₂ := fun h ↦
      Finset.disjoint_left.mp (D.pairwise_disjoint h₁.1 h₂.1 hne) hu₁ (h ▸ hu₂)
    have h1lt := u₁.isLt; have h2lt := u₂.isLt
    exact D.no_cross_edges R₁ h₁.1 R₂ h₂.1 hne u₁ hu₁ u₂ hu₂ ⟨hu12, by omega, by omega⟩
  -- Step 3: Every vertex outside `D.sep` lies in `leftRegs ∪ rightRegs`, which has size `≤ 2 * r`.
  have hcov : Finset.univ ⊆ D.sep ∪ (leftRegs ∪ rightRegs).biUnion id := by
    intro v _
    by_cases hvS : v ∈ D.sep
    · exact Finset.mem_union_left _ hvS
    · obtain ⟨R, hR, hvR⟩ := D.cover v hvS
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨R, ?_, hvR⟩)
      rcases hmeet R hR ⟨v, hvR⟩ with hL | hRr
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, hL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, hRr⟩)
  have hbi_le : ((leftRegs ∪ rightRegs).biUnion id).card ≤ 2 * r := by
    calc ((leftRegs ∪ rightRegs).biUnion id).card
        ≤ ∑ R ∈ leftRegs ∪ rightRegs, R.card := Finset.card_biUnion_le
      _ ≤ ∑ _R ∈ leftRegs ∪ rightRegs, r := by
          refine Finset.sum_le_sum fun R hR ↦ ?_
          have hRD : R ∈ D.regions := by
            rcases Finset.mem_union.mp hR with h | h
            · exact (Finset.mem_filter.mp h).1
            · exact (Finset.mem_filter.mp h).1
          exact D.card_region_le R hRD
      _ = (leftRegs ∪ rightRegs).card * r := by simp
      _ ≤ 2 * r := Nat.mul_le_mul_right r ((Finset.card_union_le leftRegs rightRegs).trans
          (by omega))
  have htot := Finset.card_le_card hcov
  have hunion := Finset.card_union_le D.sep ((leftRegs ∪ rightRegs).biUnion id)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- Disproof of the literal interval-graph `(4 n^(2/3), χ_k)`-division claim (`main.tex:476-482`):
for EVERY strictness constant `c > 0`, there exists a finite interval graph `G` (`P_{m^3}^2` on
`n = m^3` vertices) whose maximal cliques all have size `χ = 3 < n^(2/3)` (with threshold `k`
satisfying `∑_{i < k} χ_i ≤ n^(2/3) < ∑_{i ≤ k} χ_i`), yet `G` admits NO strict
`(4 ⌈n^(2/3)⌉, χ_k)`-division with strictness constant `c`. In particular, on `P_{1000}^2`
(`n = 1000`, `4 n^(2/3) = 400`, `χ_k = 3`), every `(400, 3)`-division has `|S| ≥ 200`. -/
theorem counterexample_interval_division :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        2 ≤ n →
        PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G →
        ∀ (e : Fin (maximalCliques G).card ≃ {C // C ∈ maximalCliques G}),
          Antitone (fun i ↦ (e i).val.card) →
          ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < (maximalCliques G).card),
            ((e ⟨0, by omega⟩).val.card : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) →
            (∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < k),
              ((e i).val.card : ℝ)) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) →
            (n : ℝ) ^ ((2 : ℝ) / 3) <
              (∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val ≤ k),
                ((e i).val.card : ℝ)) →
            ∃ D : RBDivision G (4 * Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)))
              (e ⟨k - 1, by omega⟩).val.card, D.IsStrict c := by
  classical
  rintro ⟨c, hc_pos, hclaim⟩
  let m : ℕ := max 10 (Nat.ceil (c + 10))
  have hm10 : 10 ≤ m := le_max_left _ _
  have hm_gt_c : c + 10 ≤ (m : ℝ) :=
    (Nat.le_ceil (c + 10)).trans (by exact_mod_cast le_max_right 10 (Nat.ceil (c + 10)))
  let n : ℕ := m ^ 3
  have hn4 : 4 ≤ n := by
    have : 10 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm10 3
    dsimp only [n]; omega
  let G := squaredPathGraph n
  have hG_int : PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G :=
    isIntervalGraph_squaredPathGraph n
  obtain ⟨e, hanti⟩ := exists_antitone_maximalCliques_equiv G
  have hcard3 : ∀ i : Fin (maximalCliques G).card, (e i).val.card = 3 :=
    fun i ↦ card_eq_three_of_mem_maximalCliques_squaredPathGraph (by omega) (e i).property
  have hnrpow : (n : ℝ) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ 2 := by
    have hcast : (n : ℝ) = (m : ℝ) ^ (3 : ℕ) := by dsimp only [n]; push_cast; rfl
    rw [hcast, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg m),
      show ((3 : ℕ) : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hceil_eq : Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)) = m ^ 2 := by
    rw [hnrpow]
    have : (m : ℝ) ^ 2 = ((m ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Nat.ceil_natCast]
  -- Count maximal cliques of `P_n^2`: at least `n - 2` distinct 3-cliques `{t, t+1, t+2}`.
  have hcl_ge : n - 2 ≤ (maximalCliques G).card := by
    let mkC : Fin (n - 2) → Finset (Fin n) := fun t ↦
      {⟨t.val, by omega⟩, ⟨t.val + 1, by omega⟩, ⟨t.val + 2, by omega⟩}
    have hmem : ∀ t : Fin (n - 2), mkC t ∈ maximalCliques G := by
      intro t
      rw [mem_maximalCliques]
      refine ⟨?_, fun S hS hsub v hvS ↦ ?_⟩
      · intro u hu v hv huv
        simp only [mkC, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        refine ⟨huv, ?_, ?_⟩ <;> rcases hu with rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl <;> simp <;> omega
      · have h0 : v = ⟨t.val, by omega⟩ ∨ (v ≠ ⟨t.val, by omega⟩ ∧ v.val ≤ t.val + 2) := by
          by_cases hv0 : v = ⟨t.val, by omega⟩
          · exact Or.inl hv0
          · right
            have hadj := hS hvS (hsub (by simp [mkC])) hv0
            exact ⟨hv0, hadj.2.1⟩
        have h2 : v = ⟨t.val + 2, by omega⟩ ∨ (v ≠ ⟨t.val + 2, by omega⟩ ∧ t.val ≤ v.val) := by
          by_cases hv2 : v = ⟨t.val + 2, by omega⟩
          · exact Or.inl hv2
          · right
            have hadj := hS hvS (hsub (by simp [mkC])) hv2
            exact ⟨hv2, by have h' := hadj.2.2; simp at h'; omega⟩
        simp only [mkC, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases h0 with rfl | ⟨_, hle⟩
        · exact Or.inl rfl
        · rcases h2 with rfl | ⟨_, hge⟩
          · exact Or.inr (Or.inr rfl)
          · have hcases : v.val = t.val ∨ v.val = t.val + 1 ∨ v.val = t.val + 2 := by omega
            rcases hcases with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
    have hinj : Function.Injective mkC := by
      intro t₁ t₂ heq
      have hmem1 : (⟨t₁.val, by omega⟩ : Fin n) ∈ mkC t₂ := by
        rw [← heq]; simp [mkC]
      have hmem2 : (⟨t₂.val, by omega⟩ : Fin n) ∈ mkC t₁ := by
        rw [heq]; simp [mkC]
      simp only [mkC, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem1 hmem2
      exact Fin.ext (by omega)
    calc n - 2 = (Finset.univ : Finset (Fin (n - 2))).card := (Fintype.card_fin (n - 2)).symm
      _ ≤ (maximalCliques G).card :=
          Finset.card_le_card_of_injOn mkC (fun t _ ↦ hmem t) (fun _ _ _ _ h ↦ hinj h)
  let k : ℕ := m ^ 2 / 3
  have hk1 : 1 ≤ k := by
    have : 100 ≤ m ^ 2 := by nlinarith
    dsimp only [k]; omega
  have hkp : k < (maximalCliques G).card := by
    have h10 : 10 * m ^ 2 ≤ m ^ 3 := by nlinarith
    have h100 : 100 ≤ m ^ 2 := by nlinarith
    have h2 : m ^ 2 < n - 2 := by dsimp only [n]; omega
    dsimp only [k]; omega
  have hmax_lt : ((e ⟨0, by omega⟩).val.card : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hcard3, hnrpow]
    have : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
    push_cast; nlinarith
  have hsum_le : (∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < k),
      ((e i).val.card : ℝ)) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hfilt : (Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < k)).card =
      k := by
      calc (Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < k)).card
          = (Finset.univ : Finset (Fin k)).card := by
            refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
                rfl⟩)
        _ = k := Fintype.card_fin k
    simp only [hcard3, Finset.sum_const, nsmul_eq_mul, hfilt, hnrpow]
    have hnat : k * 3 ≤ m ^ 2 := Nat.div_mul_le_self (m ^ 2) 3
    have hreal : (k : ℝ) * 3 ≤ (m : ℝ) ^ 2 := by exact_mod_cast hnat
    push_cast; linarith
  have hsum_gt : (n : ℝ) ^ ((2 : ℝ) / 3) <
      (∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val ≤ k),
        ((e i).val.card : ℝ)) := by
    have hfilt : (Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val ≤ k)).card =
        k + 1 := by
      calc (Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val ≤ k)).card
          = (Finset.univ : Finset (Fin (k + 1))).card := by
            refine Finset.card_bij (fun i hi ↦ ⟨i.val,
              Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Nat.le_of_lt_succ j.isLt⟩, rfl⟩)
        _ = k + 1 := Fintype.card_fin (k + 1)
    simp only [hcard3, Finset.sum_const, nsmul_eq_mul, hfilt, hnrpow]
    have hnat : m ^ 2 < (k + 1) * 3 := by
      dsimp only [k]
      have := Nat.div_add_mod (m ^ 2) 3
      have := Nat.mod_lt (m ^ 2) (by omega : 0 < 3)
      omega
    have hreal : (m : ℝ) ^ 2 < ((k + 1 : ℕ) : ℝ) * 3 := by exact_mod_cast hnat
    push_cast at hreal ⊢; linarith
  obtain ⟨D, hstrict⟩ := hclaim n G (by omega) hG_int e hanti k hk1 hkp hmax_lt hsum_le hsum_gt
  have hbd : (e ⟨k - 1, by omega⟩).val.card = 3 := hcard3 _
  -- Transport `D` along `hceil_eq` and `hbd` to apply `sep_card_ge_of_division_squaredPathGraph`.
  let D' : RBDivision G (4 * m ^ 2) 3 :=
    { sep := D.sep
      regions := D.regions
      disjoint_sep := D.disjoint_sep
      pairwise_disjoint := D.pairwise_disjoint
      cover := D.cover
      card_region_le := fun R hR ↦ by rw [← hceil_eq]; exact D.card_region_le R hR
      card_boundary_le := fun R hR ↦ by rw [← hbd]; exact D.card_boundary_le R hR
      no_cross_edges := D.no_cross_edges }
  have hsep_ge : n ≤ D.sep.card + 2 * (4 * m ^ 2) :=
    sep_card_ge_of_division_squaredPathGraph hn4 D'
  have hsep_le := ((RBDivision.isStrict_iff D c).mp hstrict).2
  simp only [Fintype.card_fin, hceil_eq, hbd] at hsep_le
  have hmr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsimp_rhs : c * (n : ℝ) / ((4 * m ^ 2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) =
    (3 / 4 : ℝ) * c * (m : ℝ) := by
    have hn_cast : (n : ℝ) = (m : ℝ) ^ 3 := by dsimp only [n]; push_cast; rfl
    rw [hn_cast]; push_cast; field_simp
  rw [hsimp_rhs] at hsep_le
  have hsep_ge_r : (m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 ≤ (D.sep.card : ℝ) := by
    have hnat : (n : ℝ) ≤ (D.sep.card : ℝ) + 8 * (m : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ ((D.sep.card + 2 * (4 * m ^ 2) : ℕ) : ℝ) := by exact_mod_cast hsep_ge
      push_cast at this; linarith
    have hn_cast : (n : ℝ) = (m : ℝ) ^ 3 := by dsimp only [n]; push_cast; rfl
    linarith
  have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hcontra : (3 / 4 : ℝ) * c * (m : ℝ) < (m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 := by
    have h1 : (m : ℝ) ^ 3 - 8 * (m : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) * ((m : ℝ) - 8)) := by ring
    rw [h1]
    have h2 : (m : ℝ) - 8 ≥ 2 := by linarith
    have h3 : (3 / 4 : ℝ) * c < (m : ℝ) * ((m : ℝ) - 8) := by nlinarith
    nlinarith
  linarith

end IntervalCounterexample

end Papers.arxiv_2602_19657
end
