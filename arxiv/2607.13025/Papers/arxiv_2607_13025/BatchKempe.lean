module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken-ichi Kawarabayashi, Hirotaka Yoneda,
   Masataka Yoneda, "The Balanced Four-Color Theorem", arXiv:2607.13025 (v1),
   https://arxiv.org/abs/2607.13025. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13025.ComponentAnalysis

/-!
# Batch Kempe Changes and Component Subset-Sum Selection

This module formalizes batch Kempe changes on finite sets of connected components of
$H_i = G[V_1 \cup V_i]$ and the component-level penalty and subset-sum selection lemmas
(Section 4.2, Lemmas 9, 10, 12, and 13) of Ken-ichi Kawarabayashi, Hirotaka Yoneda, and
Masataka Yoneda, *The Balanced Four-Color Theorem* (`arXiv:2607.13025v1`).

## Main declarations

* `Papers.arxiv_2607_13025.kempeBatchSet`, `Papers.arxiv_2607_13025.kempeBatchChange`:
  batch Kempe changes swapping colors $c_0$ and $i$ on a finite set $S$ of connected components of
  $H_i$, together with exact color-class cardinality update formulas
  (`ncard_colorClass_kempeBatchChange_c0`, `ncard_colorClass_kempeBatchChange_i`,
  `colorClass_kempeBatchChange_other`).
* `Papers.arxiv_2607_13025.exists_color_sum_penalty_le_neg_half_excessDelta`:
  Lemma 9 (`\label{lem:penalty2}`).
* `Papers.arxiv_2607_13025.colorClass_lt_and_comp_diff_le_of_sum_max_le`:
  Lemma 10 (`\label{lem:max-cond}`).
* `Papers.arxiv_2607_13025.exists_comp_finset_sum_diff_mem_Icc_of_sum_max_le`:
  Lemma 12 (`\label{lem:subsetsum2}`).
* `Papers.arxiv_2607_13025.exists_color_and_comp_finset_sum_diff_mem_Icc`:
  Lemma 13 (`\label{lem:subsetsum3}`).
-/

@[expose] public section

namespace Papers.arxiv_2607_13025

open SimpleGraph

/-! ### Batch Kempe Changes on Sets of Connected Components -/

/-- The union of vertex sets $\bigcup_{K \in S} C_{i,K} \subseteq V$ of a finite collection `S` of
connected components of $H_i = G[V_{c_0} \cup V_i]$. -/
def kempeBatchSet {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) : Set V :=
  {v : V | ∃ hv : v ∈ bicolorSet φ c₀ i,
    (bicolorSubgraph φ c₀ i).connectedComponentMk ⟨v, hv⟩ ∈ S}

/-- Definitional expansion of `kempeBatchSet`. -/
theorem kempeBatchSet_def {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    kempeBatchSet φ c₀ i S =
      {v : V | ∃ hv : v ∈ bicolorSet φ c₀ i,
        (bicolorSubgraph φ c₀ i).connectedComponentMk ⟨v, hv⟩ ∈ S} := rfl

@[simp, grind =]
theorem mem_kempeBatchSet_iff {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    {S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent} {v : V} :
    v ∈ kempeBatchSet φ c₀ i S ↔
      ∃ hv : v ∈ bicolorSet φ c₀ i,
        (bicolorSubgraph φ c₀ i).connectedComponentMk ⟨v, hv⟩ ∈ S := Iff.rfl

/-- `kempeBatchSet φ c₀ i S` equals the biUnion $\bigcup_{K \in S} \mathrm{compVertexSet}\, K$. -/
theorem kempeBatchSet_eq_biUnion {V C : Type*} {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    kempeBatchSet φ c₀ i S = ⋃ K ∈ S, compVertexSet K := by
  ext v
  simp only [mem_kempeBatchSet_iff, Set.mem_iUnion, mem_compVertexSet_iff,
    ConnectedComponent.mem_supp_iff]
  exact ⟨fun ⟨hv, hS⟩ ↦ ⟨_, hS, hv, rfl⟩, fun ⟨_, hS, hv, hEq⟩ ↦ ⟨hv, hEq ▸ hS⟩⟩

/-- For any vertex `v ∈ compVertexSet K`, `v` belongs to `kempeBatchSet φ c₀ i S` if and only if
`K ∈ S`. -/
theorem mem_kempeBatchSet_iff_of_mem_compVertexSet {V C : Type*} {G : SimpleGraph V}
    {φ : G.Coloring C} {c₀ i : C}
    {S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent}
    {K : (bicolorSubgraph φ c₀ i).ConnectedComponent} {v : V}
    (hv : v ∈ compVertexSet K) :
    v ∈ kempeBatchSet φ c₀ i S ↔ K ∈ S := by
  rcases mem_compVertexSet_iff.mp hv with ⟨hv_bi, rfl⟩
  exact ⟨fun ⟨_, hS⟩ ↦ hS, fun hS ↦ ⟨hv_bi, hS⟩⟩

/-- No edge of $G$ connects a vertex inside `kempeBatchSet φ c₀ i S` to a vertex in
$(V_{c_0} \cup V_i) \setminus \mathrm{kempeBatchSet}\, \varphi\, c_0\, i\, S$. -/
theorem mem_kempeBatchSet_of_adj {V C : Type*} {G : SimpleGraph V} {φ : G.Coloring C} {c₀ i : C}
    {S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent} {u v : V}
    (hu : u ∈ kempeBatchSet φ c₀ i S) (hadj : G.Adj u v) (hv : v ∈ bicolorSet φ c₀ i) :
    v ∈ kempeBatchSet φ c₀ i S := by
  rcases hu with ⟨hu_bi, huS⟩
  have hadj_bi : (bicolorSubgraph φ c₀ i).Adj ⟨u, hu_bi⟩ ⟨v, hv⟩ := hadj
  have hcomp :
      (bicolorSubgraph φ c₀ i).connectedComponentMk ⟨v, hv⟩ =
        (bicolorSubgraph φ c₀ i).connectedComponentMk ⟨u, hu_bi⟩ :=
    ConnectedComponent.eq.mpr hadj_bi.symm.reachable
  exact ⟨hv, hcomp ▸ huS⟩

/-- **Batch Kempe change**: given a proper coloring $\varphi : G.\mathrm{Coloring}\, C$, two colors
$c_0, i \in C$, and a finite set $S$ of connected components of $H_i = G[V_{c_0} \cup V_i]$,
interchanging colors $c_0$ and $i$ on all vertices in $\bigcup_{K \in S} K$ produces a proper
coloring of $G$. -/
noncomputable def kempeBatchChange {V C : Type*} [DecidableEq C] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) : G.Coloring C := by
  classical
  refine Coloring.mk
    (fun v ↦ if v ∈ kempeBatchSet φ c₀ i S then Equiv.swap c₀ i (φ v) else φ v) ?_
  intro u v hadj
  by_cases hu : u ∈ kempeBatchSet φ c₀ i S <;> by_cases hv : v ∈ kempeBatchSet φ c₀ i S
  · simp only [hu, hv, ↓reduceIte]
    exact (Equiv.swap c₀ i).injective.ne (φ.valid hadj)
  · simp only [hu, hv, ↓reduceIte]
    rcases hu with ⟨hu_bi, huS⟩
    have hv_not_bi : v ∉ bicolorSet φ c₀ i := fun hv_bi ↦
      hv (mem_kempeBatchSet_of_adj ⟨hu_bi, huS⟩ hadj hv_bi)
    rw [mem_bicolorSet_iff, not_or] at hv_not_bi
    rcases hu_bi with hu0 | hui
    · rw [mem_colorClass_iff.mp hu0, Equiv.swap_apply_left]; exact Ne.symm hv_not_bi.2
    · rw [mem_colorClass_iff.mp hui, Equiv.swap_apply_right]; exact Ne.symm hv_not_bi.1
  · simp only [hu, hv, ↓reduceIte]
    rcases hv with ⟨hv_bi, hvS⟩
    have hu_not_bi : u ∉ bicolorSet φ c₀ i := fun hu_bi ↦
      hu (mem_kempeBatchSet_of_adj ⟨hv_bi, hvS⟩ hadj.symm hu_bi)
    rw [mem_bicolorSet_iff, not_or] at hu_not_bi
    rcases hv_bi with hv0 | hvi
    · rw [mem_colorClass_iff.mp hv0, Equiv.swap_apply_left]; exact hu_not_bi.2
    · rw [mem_colorClass_iff.mp hvi, Equiv.swap_apply_right]; exact hu_not_bi.1
  · simp only [hu, hv, ↓reduceIte]
    exact φ.valid hadj

/-- Pointwise evaluation of `kempeBatchChange`. -/
theorem kempeBatchChange_apply {V C : Type*} [DecidableEq C] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) (v : V) :
    kempeBatchChange φ c₀ i S v =
      (by classical exact if v ∈ kempeBatchSet φ c₀ i S then Equiv.swap c₀ i (φ v) else φ v) :=
  rfl

/-- For any color `j` distinct from `c₀` and `i`, `kempeBatchChange φ c₀ i S` leaves
`colorClass φ j` unchanged. -/
theorem colorClass_kempeBatchChange_other {V C : Type*} [DecidableEq C] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) {j : C}
    (hjc0 : j ≠ c₀) (hji : j ≠ i) :
    colorClass (kempeBatchChange φ c₀ i S) j = colorClass φ j := by
  classical
  ext v
  simp only [mem_colorClass_iff, kempeBatchChange_apply]
  split_ifs with hv
  · rcases hv with ⟨hv0 | hvi, _⟩
    · rw [mem_colorClass_iff.mp hv0, Equiv.swap_apply_left]
      exact ⟨fun h ↦ (hji h.symm).elim, fun h ↦ (hjc0 h.symm).elim⟩
    · rw [mem_colorClass_iff.mp hvi, Equiv.swap_apply_right]
      exact ⟨fun h ↦ (hjc0 h.symm).elim, fun h ↦ (hji h.symm).elim⟩
  · rfl

/-- For any subset `U ⊆ bicolorSet φ c₀ i`, the cardinality `U.ncard` equals the sum over all
connected components `K` of `bicolorSubgraph φ c₀ i` of `(compVertexSet K ∩ U).ncard`. -/
theorem sum_ncard_compVertexSet_inter {V C : Type*} [Finite V] {G : SimpleGraph V}
    (φ : G.Coloring C) (c₀ i : C)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    {U : Set V} (hU : U ⊆ bicolorSet φ c₀ i) :
    ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compVertexSet K ∩ U).ncard =
      U.ncard := by
  classical
  cases nonempty_fintype V
  let Uf := U.toFinset
  have hUf : U.ncard = Uf.card := Set.ncard_eq_toFinset_card' _
  let compOf : Uf → (bicolorSubgraph φ c₀ i).ConnectedComponent := fun v ↦
    (bicolorSubgraph φ c₀ i).connectedComponentMk ⟨v.1, hU (Set.mem_toFinset.mp v.2)⟩
  have hcard_K : ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
      (compVertexSet K ∩ U).ncard =
        (Finset.univ.filter (fun v : Uf ↦ compOf v = K)).card := by
    intro K
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij
      (fun v hv ↦ ⟨v, Set.mem_toFinset.mpr (Set.mem_toFinset.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      rcases Set.mem_toFinset.mp hv with ⟨hv_comp, _⟩
      rcases mem_compVertexSet_iff.mp hv_comp with ⟨_, hvK⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hvK⟩
    · intro u _ v _ h; exact congrArg Subtype.val h
    · intro ⟨v, hv⟩ hmem
      have hK : compOf ⟨v, hv⟩ = K := (Finset.mem_filter.mp hmem).2
      have hv_U : v ∈ U := Set.mem_toFinset.mp hv
      have hv_bi : v ∈ bicolorSet φ c₀ i := hU hv_U
      refine ⟨v, Set.mem_toFinset.mpr ⟨mem_compVertexSet_iff.mpr ⟨hv_bi, hK⟩, hv_U⟩, rfl⟩
  simp_rw [hcard_K, hUf]
  have hsum := (Finset.card_eq_sum_card_fiberwise
    (f := compOf) (s := (Finset.univ : Finset Uf))
    (t := (Finset.univ : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent))
    (fun _ _ ↦ Finset.mem_univ _)).symm
  rwa [Finset.card_univ, Fintype.card_coe] at hsum

/-- On each connected component `K` of $H_i$, the number of vertices having color
$c_0$ after `kempeBatchChange φ c₀ i S` is `compColorOtherCard K` if `K ∈ S` and
`compColorOneCard K` otherwise. -/
theorem ncard_compVertexSet_inter_colorClass_kempeBatchChange_c0 {V C : Type*} [DecidableEq C]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent)
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    (compVertexSet K ∩ colorClass (kempeBatchChange φ c₀ i S) c₀).ncard =
      (by classical exact if K ∈ S then compColorOtherCard K else compColorOneCard K) := by
  classical
  by_cases hK : K ∈ S
  · simp only [hK, ↓reduceIte, compColorOtherCard_def]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, mem_colorClass_iff, kempeBatchChange_apply]
    refine ⟨fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩, fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩⟩
    · have hvS : v ∈ kempeBatchSet φ c₀ i S :=
        (mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mpr hK
      simp only [hvS, ↓reduceIte] at hv
      have := congrArg (Equiv.swap c₀ i) hv
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    · have hvS : v ∈ kempeBatchSet φ c₀ i S :=
        (mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mpr hK
      simp [hvS, hv]
  · simp only [hK, ↓reduceIte, compColorOneCard_def]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, mem_colorClass_iff, kempeBatchChange_apply]
    refine ⟨fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩, fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩⟩
    · have hvS : v ∉ kempeBatchSet φ c₀ i S :=
        fun h ↦ hK ((mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mp h)
      simpa [hvS] using hv
    · have hvS : v ∉ kempeBatchSet φ c₀ i S :=
        fun h ↦ hK ((mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mp h)
      simp [hvS, hv]

/-- On each connected component `K` of $H_i$, the number of vertices having color
$i$ after `kempeBatchChange φ c₀ i S` is `compColorOneCard K` if `K ∈ S` and
`compColorOtherCard K` otherwise. -/
theorem ncard_compVertexSet_inter_colorClass_kempeBatchChange_i {V C : Type*} [DecidableEq C]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent)
    (K : (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    (compVertexSet K ∩ colorClass (kempeBatchChange φ c₀ i S) i).ncard =
      (by classical exact if K ∈ S then compColorOneCard K else compColorOtherCard K) := by
  classical
  by_cases hK : K ∈ S
  · simp only [hK, ↓reduceIte, compColorOneCard_def]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, mem_colorClass_iff, kempeBatchChange_apply]
    refine ⟨fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩, fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩⟩
    · have hvS : v ∈ kempeBatchSet φ c₀ i S :=
        (mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mpr hK
      simp only [hvS, ↓reduceIte] at hv
      have := congrArg (Equiv.swap c₀ i) hv
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    · have hvS : v ∈ kempeBatchSet φ c₀ i S :=
        (mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mpr hK
      simp [hvS, hv]
  · simp only [hK, ↓reduceIte, compColorOtherCard_def]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, mem_colorClass_iff, kempeBatchChange_apply]
    refine ⟨fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩, fun ⟨hvK, hv⟩ ↦ ⟨hvK, ?_⟩⟩
    · have hvS : v ∉ kempeBatchSet φ c₀ i S :=
        fun h ↦ hK ((mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mp h)
      simpa [hvS] using hv
    · have hvS : v ∉ kempeBatchSet φ c₀ i S :=
        fun h ↦ hK ((mem_kempeBatchSet_iff_of_mem_compVertexSet hvK).mp h)
      simp [hvS, hv]

/-- Exact color-class cardinality shift for color $c_0$ after a batch Kempe change on $S$
(Section 4.2, line 315):
$|V'_{c_0}| = |V_{c_0}| - \sum_{K \in S} (a_{i,K} - b_{i,K})$. -/
theorem ncard_colorClass_kempeBatchChange_c0 {V C : Type*} [Finite V] [DecidableEq C]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    ((colorClass (kempeBatchChange φ c₀ i S) c₀).ncard : ℝ) =
      ((colorClass φ c₀).ncard : ℝ) -
        ∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ)) := by
  classical
  let _ : Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent := Fintype.ofFinite _
  have hsub : colorClass (kempeBatchChange φ c₀ i S) c₀ ⊆ bicolorSet φ c₀ i := by
    intro v hv
    rw [mem_colorClass_iff, kempeBatchChange_apply] at hv
    split_ifs at hv with hmem
    · exact hmem.1
    · exact Or.inl hv
  have hnew : (colorClass (kempeBatchChange φ c₀ i S) c₀).ncard =
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (if K ∈ S then compColorOtherCard K else compColorOneCard K) := by
    rw [← sum_ncard_compVertexSet_inter φ c₀ i hsub]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simpa using ncard_compVertexSet_inter_colorClass_kempeBatchChange_c0 φ c₀ i S K
  have hold := (sum_compColorOneCard φ c₀ i).symm
  have hnew_real : ((colorClass (kempeBatchChange φ c₀ i S) c₀).ncard : ℝ) =
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (if K ∈ S then (compColorOtherCard K : ℝ) else (compColorOneCard K : ℝ)) := by
    rw [hnew, Nat.cast_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    split_ifs <;> rfl
  have hold_real : ((colorClass φ c₀).ncard : ℝ) =
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOneCard K : ℝ) := by
    exact_mod_cast hold
  have hdiff :
      (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOneCard K : ℝ)) -
        (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          (if K ∈ S then (compColorOtherCard K : ℝ) else (compColorOneCard K : ℝ))) =
        ∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have hite : ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (compColorOneCard K : ℝ) -
          (if K ∈ S then (compColorOtherCard K : ℝ) else (compColorOneCard K : ℝ)) =
          if K ∈ S then (compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ) else 0 := by
      intro K
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  linarith

/-- Exact color-class cardinality shift for color $i$ after a batch Kempe change on $S$
(Section 4.2, line 315):
$|V'_i| = |V_i| + \sum_{K \in S} (a_{i,K} - b_{i,K})$. -/
theorem ncard_colorClass_kempeBatchChange_i {V C : Type*} [Finite V] [DecidableEq C]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    (S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent) :
    ((colorClass (kempeBatchChange φ c₀ i S) i).ncard : ℝ) =
      ((colorClass φ i).ncard : ℝ) +
        ∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ)) := by
  classical
  let _ : Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent := Fintype.ofFinite _
  have hsub : colorClass (kempeBatchChange φ c₀ i S) i ⊆ bicolorSet φ c₀ i := by
    intro v hv
    rw [mem_colorClass_iff, kempeBatchChange_apply] at hv
    split_ifs at hv with hmem
    · exact hmem.1
    · exact Or.inr hv
  have hnew : (colorClass (kempeBatchChange φ c₀ i S) i).ncard =
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (if K ∈ S then compColorOneCard K else compColorOtherCard K) := by
    rw [← sum_ncard_compVertexSet_inter φ c₀ i hsub]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simpa using ncard_compVertexSet_inter_colorClass_kempeBatchChange_i φ c₀ i S K
  have hold := (sum_compColorOtherCard φ c₀ i).symm
  have hnew_real : ((colorClass (kempeBatchChange φ c₀ i S) i).ncard : ℝ) =
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (if K ∈ S then (compColorOneCard K : ℝ) else (compColorOtherCard K : ℝ)) := by
    rw [hnew, Nat.cast_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    split_ifs <;> rfl
  have hold_real : ((colorClass φ i).ncard : ℝ) =
      ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOtherCard K : ℝ) := by
    exact_mod_cast hold
  have hdiff :
      (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (if K ∈ S then (compColorOneCard K : ℝ) else (compColorOtherCard K : ℝ))) -
        (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOtherCard K : ℝ)) =
        ∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have hite : ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (if K ∈ S then (compColorOneCard K : ℝ) else (compColorOtherCard K : ℝ)) -
          (compColorOtherCard K : ℝ) =
          if K ∈ S then (compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ) else 0 := by
      intro K
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  linarith

/-! ### Section 4.2: Component Penalty Selection Lemmas (Lemmas 9, 10, 12, 13) -/

/-- **Lemma 9** (`\label{lem:penalty2}`): when
$|V_{c_0}| > \left\lceil \frac{n + \alpha + 2}{k - 2} \right\rceil$ (under $n \ge 3$, $k \ge 3$,
$\alpha \ge -4$), there exists a color $i \ne c_0$ such that
$\sum_{j=1}^{q_i} \max(b_{i,j} - a_{i,j}, -1) \le -\left(\frac{1}{2}\delta + 1\right)$. -/
theorem exists_color_sum_penalty_le_neg_half_excessDelta {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k) {α : ℤ}
    [∀ i : Fin k, Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent]
    (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hgt : balancedThreshold (Nat.card V) k α < (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    ∃ i ∈ Finset.univ.erase c₀,
      (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        max ((compColorOtherCard K : ℝ) - (compColorOneCard K : ℝ)) (-1)) ≤
        -(1 / 2 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard + 1) := by
  have hv1 : 2 ≤ (colorClass φ c₀).ncard := two_le_of_balancedThreshold_lt hV hk hα hgt
  have h8 := sum_max_compColorOtherCard_sub_compColorOneCard_le_real hk φ c₀ hα hv1 hbip
  obtain ⟨havg_eq, havg_le⟩ := penalty_avg_eq_and_le hV hk hα hgt
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hsum_le :
      (∑ i ∈ Finset.univ.erase c₀,
        ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
          max ((compColorOtherCard K : ℝ) - (compColorOneCard K : ℝ)) (-1)) ≤
        ((k : ℝ) - 1) *
          (-(1 / 2 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard + 1)) := by
    have h1 :
        -((k : ℝ) - 2) * ((colorClass φ c₀).ncard : ℝ) + ((Nat.card V : ℝ) + (α : ℝ)) =
          ((k : ℝ) - 1) *
            ((-((k : ℝ) - 2) * ((colorClass φ c₀).ncard : ℝ) + ((Nat.card V : ℝ) + (α : ℝ))) /
              ((k : ℝ) - 1)) := by
      rw [mul_div_cancel₀ _ (ne_of_gt hk1_pos)]
    have h2 :
        ((-((k : ℝ) - 2) * ((colorClass φ c₀).ncard : ℝ) + ((Nat.card V : ℝ) + (α : ℝ))) /
          ((k : ℝ) - 1)) ≤
          -(1 / 2 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard + 1) :=
      havg_eq ▸ havg_le
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hk1_pos)
    linarith
  by_contra! hall
  have hcard_erase : ((Finset.univ.erase c₀ : Finset (Fin k)).card : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
    have h1 : 1 ≤ k := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hne : (Finset.univ.erase c₀ : Finset (Fin k)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
    omega
  have hsum_gt :
      (∑ _i ∈ (Finset.univ.erase c₀ : Finset (Fin k)),
        (-(1 / 2 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard + 1))) <
        ∑ i ∈ Finset.univ.erase c₀,
          ∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
            max ((compColorOtherCard K : ℝ) - (compColorOneCard K : ℝ)) (-1) :=
    Finset.sum_lt_sum_of_nonempty hne hall
  rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hsum_gt
  linarith

/-- **Lemma 10** (`\label{lem:max-cond}`): for any color $i$ and $x > 0$, if
$\sum_{j=1}^{q_i} \max(b_{i,j} - a_{i,j}, -1) \le -x$, then
(a) $|V_{c_0}| > |V_i|$, and
(b) $a_{i,j} - b_{i,j} \le (|V_{c_0}| - |V_i|) - (x - 1)$ for all components `K` of $H_i$. -/
theorem colorClass_lt_and_comp_diff_le_of_sum_max_le {V C : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent] {x : ℝ} (hx : 0 < x)
    (hsum : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
      max ((compColorOtherCard K : ℝ) - (compColorOneCard K : ℝ)) (-1)) ≤ -x) :
    (colorClass φ i).ncard < (colorClass φ c₀).ncard ∧
      ∀ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
        (compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ) ≤
          (((colorClass φ c₀).ncard : ℝ) - ((colorClass φ i).ncard : ℝ)) - (x - 1) := by
  obtain ⟨hlt, hbound⟩ := lt_and_sub_le_of_sum_max_le compColorOneCard compColorOtherCard hx hsum
  have ha : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, compColorOneCard K) =
      (colorClass φ c₀).ncard := sum_compColorOneCard φ c₀ i
  have hb : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, compColorOtherCard K) =
      (colorClass φ i).ncard := sum_compColorOtherCard φ c₀ i
  have ha_real : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOneCard K : ℝ)) =
      ((colorClass φ c₀).ncard : ℝ) := by exact_mod_cast ha
  have hb_real : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOtherCard K : ℝ)) =
      ((colorClass φ i).ncard : ℝ) := by exact_mod_cast hb
  refine ⟨by rwa [ha, hb] at hlt, fun K ↦ ?_⟩
  have hK := hbound K
  rwa [ha_real, hb_real] at hK

/-- **Lemma 12** (`\label{lem:subsetsum2}`): for any color $i$ and $x > 1$, if
$\sum_{j=1}^{q_i} \max(b_{i,j} - a_{i,j}, -1) \le -x$, then there exists a subset of components
$S \subseteq \mathrm{Components}(H_i)$ such that
$\frac{x - 1}{2} \le \sum_{K \in S} (a_{i,K} - b_{i,K}) \le
(|V_{c_0}| - |V_i|) - \frac{x - 1}{2}$. -/
theorem exists_comp_finset_sum_diff_mem_Icc_of_sum_max_le {V C : Type*} [Finite V]
    {G : SimpleGraph V} (φ : G.Coloring C) (c₀ i : C)
    [Fintype (bicolorSubgraph φ c₀ i).ConnectedComponent] {x : ℝ} (hx : 1 < x)
    (hsum : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent,
      max ((compColorOtherCard K : ℝ) - (compColorOneCard K : ℝ)) (-1)) ≤ -x) :
    ∃ S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent,
      (x - 1) / 2 ≤ (∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ))) ∧
        (∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ))) ≤
          (((colorClass φ c₀).ncard : ℝ) - ((colorClass φ i).ncard : ℝ)) - (x - 1) / 2 := by
  obtain ⟨S, hlow, hhigh⟩ :=
    exists_finset_sum_sub_mem_Icc_of_sum_max_le compColorOneCard compColorOtherCard hx hsum
  have ha_real : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOneCard K : ℝ)) =
      ((colorClass φ c₀).ncard : ℝ) := by exact_mod_cast sum_compColorOneCard φ c₀ i
  have hb_real : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOtherCard K : ℝ)) =
      ((colorClass φ i).ncard : ℝ) := by exact_mod_cast sum_compColorOtherCard φ c₀ i
  rw [ha_real, hb_real] at hhigh
  exact ⟨S, hlow, hhigh⟩

/-- **Lemma 13** (`\label{lem:subsetsum3}`): under the hypotheses of Lemma 9, there exist a color
$i \ne c_0$ and a subset of components $S \subseteq \mathrm{Components}(H_i)$ such that
$\frac{1}{4}\delta \le \sum_{K \in S} (a_{i,K} - b_{i,K}) \le
(|V_{c_0}| - |V_i|) - \frac{1}{4}\delta$, and after applying `kempeBatchChange φ c₀ i S`, both
color $c_0$ and color $i$ are used on at most $|V_{c_0}| - \frac{1}{4}\delta$ vertices. -/
theorem exists_color_and_comp_finset_sum_diff_mem_Icc {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} (φ : G.Coloring (Fin k)) (c₀ : Fin k) {α : ℤ}
    (hV : 3 ≤ Nat.card V) (hα : -4 ≤ α)
    (hgt : balancedThreshold (Nat.card V) k α < (colorClass φ c₀).ncard)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) + α) :
    ∃ i ∈ Finset.univ.erase c₀,
      ∃ S : Finset (bicolorSubgraph φ c₀ i).ConnectedComponent,
        1 / 4 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard ≤
            (∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ))) ∧
          (∑ K ∈ S, ((compColorOneCard K : ℝ) - (compColorOtherCard K : ℝ))) ≤
            (((colorClass φ c₀).ncard : ℝ) - ((colorClass φ i).ncard : ℝ)) -
              1 / 4 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard ∧
          ((colorClass (kempeBatchChange φ c₀ i S) c₀).ncard : ℝ) ≤
            ((colorClass φ c₀).ncard : ℝ) -
              1 / 4 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard ∧
          ((colorClass (kempeBatchChange φ c₀ i S) i).ncard : ℝ) ≤
            ((colorClass φ c₀).ncard : ℝ) -
              1 / 4 * excessDelta (Nat.card V) k α (colorClass φ c₀).ncard := by
  let _ : ∀ j : Fin k, Fintype (bicolorSubgraph φ c₀ j).ConnectedComponent :=
    fun _ ↦ Fintype.ofFinite _
  obtain ⟨i, hi, hsum⟩ :=
    exists_color_sum_penalty_le_neg_half_excessDelta hk φ c₀ hV hα hgt hbip
  obtain ⟨S, hlow, hhigh⟩ :=
    exists_finset_sum_sub_mem_Icc_excessDelta compColorOneCard compColorOtherCard
      hV hk hα hgt hsum
  have ha_real : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOneCard K : ℝ)) =
      ((colorClass φ c₀).ncard : ℝ) := by exact_mod_cast sum_compColorOneCard φ c₀ i
  have hb_real : (∑ K : (bicolorSubgraph φ c₀ i).ConnectedComponent, (compColorOtherCard K : ℝ)) =
      ((colorClass φ i).ncard : ℝ) := by exact_mod_cast sum_compColorOtherCard φ c₀ i
  rw [ha_real, hb_real] at hhigh
  have hc0_card := ncard_colorClass_kempeBatchChange_c0 φ c₀ i S
  have hi_card := ncard_colorClass_kempeBatchChange_i φ c₀ i S
  exact ⟨i, hi, S, hlow, hhigh, by linarith, by linarith⟩

end Papers.arxiv_2607_13025

end
