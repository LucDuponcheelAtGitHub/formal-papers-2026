module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.ComplexityDefs
public import Papers.arxiv_2604_15274.TractabilityMndILP

import Mathlib.Data.List.GetD

/-!
# Executable Clique-Type Reduction and Mixed-Type Partition (`arXiv:2604.15274`)

This module implements the executable WLOG independent-set merging (`mndReduceVerts`) and mixed-type
partition extraction (`mndTypeReps`, `mndTypeSizes`, `mndTypeEdgeBool`, `mndTypeArcBool`) used in
**Theorem 23** (`\label{thm:fpt-ndm}`, `paper.tex:923–1037`), proving exact equivalence with
`Quotient G'.toMixedGraph.mixedTypeSetoid` under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».mndEdgeBool`, `mndArcBool`, `sameMixedTypeBool`: decidable adjacency
  and mixed-type equivalence tests.
* `Papers.«arxiv-2604.15274».mndMergeStep`, `mndReduceVerts`, `mndSubgraph`: executable
  independent-set type merging.
* `Papers.«arxiv-2604.15274».mndTypeReps`, `mndTypeSizes`, `mndTypeEdgeBool`, `mndTypeArcBool`,
  `mndTypeEquiv`, `preorderOfList`: executable mixed-type partition and quotient bijection.

## Main results

* `Papers.«arxiv-2604.15274».mndReduceVerts_spec`: correctness of `mndReduceVerts`
  (`AllTypesClique`, preserved `Colorable k`, and `mnd(G') ≤ mnd(G)`).
* `Papers.«arxiv-2604.15274».mndTypeReps_length_eq_mnd`, `mndTypeSizes_getElem`,
  `mndTypeEdgeBool_iff`, `mndTypeArcBool_iff`: exact quotient correspondence.
-/

public section

namespace Papers.arxiv_2604_15274

open PaperLib

/-! ### 1. Executable Mixed-Type Relations and Clique-Type Reduction -/

/-- Decidable undirected-edge test on vertex labels of `G`. -/
@[expose]
def mndEdgeBool (G : MixedGraphInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (decide ((u, v) ∈ G.edges) || decide ((v, u) ∈ G.edges)) &&
    !decide ((u, v) ∈ G.arcs) && !decide ((v, u) ∈ G.arcs)

/-- Decidable directed-arc test on vertex labels of `G`. -/
@[expose]
def mndArcBool (G : MixedGraphInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) && decide ((u, v) ∈ G.arcs)

/-- Decidable mixed-type equivalence test inside vertex subset `V`. -/
@[expose]
def sameMixedTypeBool (G : MixedGraphInstance) (V : List ℕ) (u v : ℕ) : Bool :=
  V.all fun w ↦
    (decide (w = u) || decide (w = v) || (mndEdgeBool G u w == mndEdgeBool G v w)) &&
    (mndArcBool G w u == mndArcBool G w v) &&
    (mndArcBool G u w == mndArcBool G v w)

/-- One independent-set vertex deletion step: removes the first vertex having a non-adjacent
mixed twin in `V`, if any. -/
@[expose]
def mndMergeStep (G : MixedGraphInstance) (V : List ℕ) : List ℕ :=
  match V.find? fun v ↦
    V.any fun u ↦ decide (u ≠ v) && sameMixedTypeBool G V u v && !mndEdgeBool G u v with
  | none => V
  | some v => V.filter fun w ↦ decide (w ≠ v)

/-- Iterated independent-set merging producing an `AllTypesClique` vertex list `V'`. -/
@[expose]
def mndReduceVerts (G : MixedGraphInstance) : List ℕ :=
  let V₀ := G.vertices.dedup
  (mndMergeStep G)^[V₀.length] V₀

/-- Induced `MixedGraphInstance` on vertex list `V` (reusing `G.edges` and `G.arcs`). -/
abbrev mndSubgraph (G : MixedGraphInstance) (V : List ℕ) : MixedGraphInstance :=
  { vertices := V, edges := G.edges, arcs := G.arcs }

/-- Canonical mixed-type representative list of `(G, V)`. -/
@[expose]
def mndTypeReps (G : MixedGraphInstance) (V : List ℕ) : List ℕ :=
  V.foldl
    (fun reps v ↦ if reps.any (fun r ↦ sameMixedTypeBool G V r v) then reps else reps ++ [v]) []

/-- Class sizes `|C_t|` for each representative `r ∈ reps`. -/
@[expose]
def mndTypeSizes (G : MixedGraphInstance) (V reps : List ℕ) : List ℕ :=
  reps.map fun r ↦ (V.filter fun v ↦ sameMixedTypeBool G V r v).length

/-- Quotient edge test between representative indices `t₁, t₂`. -/
@[expose]
def mndTypeEdgeBool (G : MixedGraphInstance) (reps : List ℕ) (t₁ t₂ : ℕ) : Bool :=
  decide (t₁ ≠ t₂) && mndEdgeBool G (reps.getD t₁ 0) (reps.getD t₂ 0)

/-- Quotient arc test from representative index `t₁` to `t₂`. -/
@[expose]
def mndTypeArcBool (G : MixedGraphInstance) (reps : List ℕ) (t₁ t₂ : ℕ) : Bool :=
  mndArcBool G (reps.getD t₁ 0) (reps.getD t₂ 0)

theorem mndEdgeBool_eq_true_iff_mem (G : MixedGraphInstance) (u v : ℕ) :
    mndEdgeBool G u v = true ↔
      u ≠ v ∧ ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges) ∧ (u, v) ∉ G.arcs ∧ (v, u) ∉ G.arcs := by
  unfold mndEdgeBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  tauto

theorem mndArcBool_eq_true_iff_mem (G : MixedGraphInstance) (u v : ℕ) :
    mndArcBool G u v = true ↔ u ≠ v ∧ (u, v) ∈ G.arcs := by
  unfold mndArcBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem mndEdgeBool_symm (G : MixedGraphInstance) (u v : ℕ) :
    mndEdgeBool G u v = mndEdgeBool G v u := by
  rw [Bool.eq_iff_iff, mndEdgeBool_eq_true_iff_mem, mndEdgeBool_eq_true_iff_mem, ne_comm]
  tauto

@[simp]
theorem mndEdgeBool_self (G : MixedGraphInstance) (u : ℕ) : mndEdgeBool G u u = false := by
  rw [Bool.eq_false_iff, ne_eq, mndEdgeBool_eq_true_iff_mem]
  exact fun h ↦ h.1 rfl

@[simp]
theorem mndArcBool_self (G : MixedGraphInstance) (u : ℕ) : mndArcBool G u u = false := by
  rw [Bool.eq_false_iff, ne_eq, mndArcBool_eq_true_iff_mem]
  exact fun h ↦ h.1 rfl

@[simp]
theorem mndSubgraph_vertices (G : MixedGraphInstance) (V : List ℕ) :
    (mndSubgraph G V).vertices = V := rfl

@[simp]
theorem length_mndTypeSizes (G : MixedGraphInstance) (V reps : List ℕ) :
    (mndTypeSizes G V reps).length = reps.length := List.length_map _

theorem getElem_mndTypeSizes (G : MixedGraphInstance) (V reps : List ℕ) (i : ℕ)
    (hi : i < (mndTypeSizes G V reps).length) :
    (mndTypeSizes G V reps)[i] =
      (V.filter fun v ↦
        sameMixedTypeBool G V (reps[i]'(length_mndTypeSizes G V reps ▸ hi)) v).length := by
  unfold mndTypeSizes
  exact List.getElem_map _

theorem mndMergeStep_eq_filter_headD (G : MixedGraphInstance) (V : List ℕ) :
    mndMergeStep G V =
      let cands := V.filter fun v ↦
        V.any fun u ↦ decide (u ≠ v) && sameMixedTypeBool G V u v && !mndEdgeBool G u v
      if cands.isEmpty then V else V.filter fun w ↦ decide (w ≠ cands.headD 0) := by
  unfold mndMergeStep
  have hfind : ∀ (l : List ℕ) (p : ℕ → Bool),
      (match l.find? p with | none => V | some v => V.filter fun w ↦ decide (w ≠ v)) =
      (if (l.filter p).isEmpty then V else V.filter fun w ↦ decide (w ≠ (l.filter p).headD 0)) := by
    intro l p; induction l with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.find?_cons, List.filter_cons]
      cases p a with
      | true => simp
      | false => exact ih
  exact hfind V _

theorem mndEdgeBool_eq_true_iff (G : MixedGraphInstance) (V : List ℕ)
    (u v : {w // w ∈ V}) :
    mndEdgeBool G u.1 v.1 = true ↔ (mndSubgraph G V).toMixedGraph.Edge u v := by
  unfold mndEdgeBool
  rw [MixedGraphInstance.toMixedGraph_edge_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, ne_eq, Subtype.ext_iff]
  tauto

theorem mndArcBool_eq_true_iff (G : MixedGraphInstance) (V : List ℕ)
    (u v : {w // w ∈ V}) :
    mndArcBool G u.1 v.1 = true ↔ (mndSubgraph G V).toMixedGraph.Arc u v := by
  unfold mndArcBool
  rw [MixedGraphInstance.toMixedGraph_arc_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, Subtype.ext_iff]

theorem sameMixedTypeBool_eq_true_iff (G : MixedGraphInstance) (V : List ℕ)
    (u v : {w // w ∈ V}) :
    sameMixedTypeBool G V u.1 v.1 = true ↔
      (mndSubgraph G V).toMixedGraph.SameMixedType u v := by
  unfold sameMixedTypeBool
  rw [MixedGraph.sameMixedType_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext w
      obtain ⟨⟨he, _⟩, _⟩ := h w.1 w.2
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff]
      constructor
      · rintro ⟨huw, hne⟩
        refine ⟨?_, fun hwu ↦ huw.ne hwu.symm⟩
        have hne_u : w.1 ≠ u.1 := fun h1 ↦ huw.ne (Subtype.ext h1.symm)
        have hne_v : w.1 ≠ v.1 := fun h1 ↦ hne (Subtype.ext h1)
        have heq := he.resolve_left (by tauto)
        exact (mndEdgeBool_eq_true_iff G V v w).mp
          (heq ▸ (mndEdgeBool_eq_true_iff G V u w).mpr huw)
      · rintro ⟨hvw, hne⟩
        refine ⟨?_, fun hwv ↦ hvw.ne hwv.symm⟩
        have hne_u : w.1 ≠ u.1 := fun h1 ↦ hne (Subtype.ext h1)
        have hne_v : w.1 ≠ v.1 := fun h1 ↦ hvw.ne (Subtype.ext h1.symm)
        have heq := he.resolve_left (by tauto)
        exact (mndEdgeBool_eq_true_iff G V u w).mp
          (heq.symm ▸ (mndEdgeBool_eq_true_iff G V v w).mpr hvw)
    · ext w
      obtain ⟨⟨_, hin⟩, _⟩ := h w.1 w.2
      simp only [MixedGraph.mem_inNeigh_iff]
      rw [← mndArcBool_eq_true_iff G V w u, ← mndArcBool_eq_true_iff G V w v, hin]
    · ext w
      obtain ⟨_, hout⟩ := h w.1 w.2
      simp only [MixedGraph.mem_outNeigh_iff]
      rw [← mndArcBool_eq_true_iff G V u w, ← mndArcBool_eq_true_iff G V v w, hout]
  · rintro ⟨h1, h2, h3⟩ w hw
    let w' : {z // z ∈ V} := ⟨w, hw⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hwu : w = u.1
      · exact Or.inl (Or.inl hwu)
      · by_cases hwv : w = v.1
        · exact Or.inl (Or.inr hwv)
        · right
          have hiff : (mndSubgraph G V).toMixedGraph.Edge u w' ↔
              (mndSubgraph G V).toMixedGraph.Edge v w' := by
            have hmem := Set.ext_iff.mp h1 w'
            simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
              Subtype.ext_iff, w', hwu, hwv, not_false_eq_true, and_true] at hmem
            exact hmem
          rw [← mndEdgeBool_eq_true_iff G V u w', ← mndEdgeBool_eq_true_iff G V v w'] at hiff
          exact Bool.eq_iff_iff.mpr hiff
    · have hiff : (mndSubgraph G V).toMixedGraph.Arc w' u ↔
          (mndSubgraph G V).toMixedGraph.Arc w' v := by
        simpa [MixedGraph.mem_inNeigh_iff] using Set.ext_iff.mp h2 w'
      rw [← mndArcBool_eq_true_iff G V w' u, ← mndArcBool_eq_true_iff G V w' v] at hiff
      exact Bool.eq_iff_iff.mpr hiff
    · have hiff : (mndSubgraph G V).toMixedGraph.Arc u w' ↔
          (mndSubgraph G V).toMixedGraph.Arc v w' := by
        simpa [MixedGraph.mem_outNeigh_iff] using Set.ext_iff.mp h3 w'
      rw [← mndArcBool_eq_true_iff G V u w', ← mndArcBool_eq_true_iff G V v w'] at hiff
      exact Bool.eq_iff_iff.mpr hiff

private theorem mndMergeStep_spec (G : MixedGraphInstance) (V : List ℕ) (hnd : V.Nodup) :
    (mndMergeStep G V).Nodup ∧
    (∀ w ∈ mndMergeStep G V, w ∈ V) ∧
    (∀ k, (mndSubgraph G (mndMergeStep G V)).toMixedGraph.Colorable k ↔
      (mndSubgraph G V).toMixedGraph.Colorable k) ∧
    (mndSubgraph G (mndMergeStep G V)).toMixedGraph.mixedNeighborhoodDiversity ≤
      (mndSubgraph G V).toMixedGraph.mixedNeighborhoodDiversity ∧
    ((mndMergeStep G V).length < V.length ∨ (mndSubgraph G V).toMixedGraph.AllTypesClique) := by
  unfold mndMergeStep
  cases hfind : V.find? (fun v ↦
      V.any fun u ↦ decide (u ≠ v) && sameMixedTypeBool G V u v && !mndEdgeBool G u v) with
  | none =>
    refine ⟨hnd, (fun _ h ↦ h), (fun _ ↦ Iff.rfl), le_rfl, Or.inr ?_⟩
    intro u v hsame hne
    have hnone := List.find?_eq_none.mp hfind v.1 v.2
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.eq_false_iff, not_exists, not_and] at hnone
    have h1 := hnone u.1 u.2 ⟨Subtype.coe_ne_coe.mpr hne,
      (sameMixedTypeBool_eq_true_iff G V u v).mpr hsame⟩
    by_contra hno
    exact h1 (fun ht ↦ hno ((mndEdgeBool_eq_true_iff G V u v).mp ht))
  | some vVal =>
    have hv_in : vVal ∈ V := List.mem_of_find?_eq_some hfind
    have hv_pred := List.find?_some hfind
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.eq_false_iff] at hv_pred
    obtain ⟨uVal, hu_in, ⟨huv_ne, hsame_b⟩, hno_edge_b⟩ := hv_pred
    let u : {w // w ∈ V} := ⟨uVal, hu_in⟩
    let v : {w // w ∈ V} := ⟨vVal, hv_in⟩
    have hsame : (mndSubgraph G V).toMixedGraph.SameMixedType u v :=
      (sameMixedTypeBool_eq_true_iff G V u v).mp hsame_b
    have hno_edge : ¬ (mndSubgraph G V).toMixedGraph.Edge u v := fun he ↦
      hno_edge_b ((mndEdgeBool_eq_true_iff G V u v).mpr he)
    let V₁ := V.filter fun w ↦ decide (w ≠ vVal)
    have hV₁_sub : ∀ w ∈ V₁, w ∈ V := fun _ hw ↦ (List.mem_filter.mp hw).1
    have hu_V₁ : uVal ∈ V₁ := List.mem_filter.mpr ⟨hu_in, decide_eq_true huv_ne⟩
    have hnd₁ : V₁.Nodup := hnd.filter _
    have hlt_len : V₁.length < V.length := by
      have hss : V₁.toFinset ⊂ V.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw ↦ List.mem_toFinset.mpr (hV₁_sub w (List.mem_toFinset.mp hw)),
          fun heq ↦ ?_⟩
        have h1 : vVal ∈ V₁ := by rw [← List.mem_toFinset, heq, List.mem_toFinset]; exact hv_in
        exact (of_decide_eq_true (List.mem_filter.mp h1).2) rfl
      have hc := Finset.card_lt_card hss
      rwa [List.toFinset_card_of_nodup hnd₁, List.toFinset_card_of_nodup hnd] at hc
    have hcol : ∀ k, (mndSubgraph G V₁).toMixedGraph.Colorable k ↔
        (mndSubgraph G V).toMixedGraph.Colorable k := fun k ↦ by
      constructor
      · rintro ⟨c⟩
        let lift (w : {z // z ∈ V}) : {z // z ∈ V₁} :=
          if hw : w.1 = vVal then ⟨uVal, hu_V₁⟩
          else ⟨w.1, List.mem_filter.mpr ⟨w.2, decide_eq_true hw⟩⟩
        refine ⟨{
          color := fun w ↦ c.color (lift w)
          valid_edge := fun {a b} he ↦ by
            apply c.valid_edge
            rw [← mndEdgeBool_eq_true_iff] at he ⊢
            dsimp only [lift]
            split_ifs with ha hb hb
            · exfalso; unfold mndEdgeBool at he; simp [ha, hb] at he
            · have ha_eq : a = v := Subtype.ext ha
              have he' : (mndSubgraph G V).toMixedGraph.Edge v b :=
                (mndEdgeBool_eq_true_iff G V v b).mp (ha_eq ▸ he)
              have hbu : b ≠ u := fun h ↦ hno_edge (h ▸ he'.symm)
              have hmem : b ∈ (mndSubgraph G V).toMixedGraph.undirNeigh v \ {u} := ⟨he', hbu⟩
              rw [← hsame.1] at hmem
              exact (mndEdgeBool_eq_true_iff G V u b).mpr hmem.1
            · have hb_eq : b = v := Subtype.ext hb
              have he' : (mndSubgraph G V).toMixedGraph.Edge a v :=
                (mndEdgeBool_eq_true_iff G V a v).mp (hb_eq ▸ he)
              have hau : a ≠ u := fun h ↦ hno_edge (h ▸ he')
              have hmem : a ∈ (mndSubgraph G V).toMixedGraph.undirNeigh v \ {u} := ⟨he'.symm, hau⟩
              rw [← hsame.1] at hmem
              exact (mndEdgeBool_eq_true_iff G V a u).mpr hmem.1.symm
            · exact he
          valid_arc := fun {a b} harc ↦ by
            apply c.valid_arc
            rw [← mndArcBool_eq_true_iff] at harc ⊢
            dsimp only [lift]
            split_ifs with ha hb hb
            · exfalso; unfold mndArcBool at harc; simp [ha, hb] at harc
            · have ha_eq : a = v := Subtype.ext ha
              have ha' : (mndSubgraph G V).toMixedGraph.Arc v b :=
                (mndArcBool_eq_true_iff G V v b).mp (ha_eq ▸ harc)
              have hmem : b ∈ (mndSubgraph G V).toMixedGraph.outNeigh v := ha'
              rw [← hsame.2.2] at hmem
              exact (mndArcBool_eq_true_iff G V u b).mpr hmem
            · have hb_eq : b = v := Subtype.ext hb
              have ha' : (mndSubgraph G V).toMixedGraph.Arc a v :=
                (mndArcBool_eq_true_iff G V a v).mp (hb_eq ▸ harc)
              have hmem : a ∈ (mndSubgraph G V).toMixedGraph.inNeigh v := ha'
              rw [← hsame.2.1] at hmem
              exact (mndArcBool_eq_true_iff G V a u).mpr hmem
            · exact harc }⟩
      · rintro ⟨c⟩
        exact ⟨{
          color := fun w ↦ c.color ⟨w.1, hV₁_sub w.1 w.2⟩
          valid_edge := fun {a b} he ↦ by
            apply c.valid_edge
            exact (mndEdgeBool_eq_true_iff G V ⟨a.1, hV₁_sub _ a.2⟩ ⟨b.1, hV₁_sub _ b.2⟩).mp
              ((mndEdgeBool_eq_true_iff G V₁ a b).mpr he)
          valid_arc := fun {a b} ha ↦ by
            apply c.valid_arc
            exact (mndArcBool_eq_true_iff G V ⟨a.1, hV₁_sub _ a.2⟩ ⟨b.1, hV₁_sub _ b.2⟩).mp
              ((mndArcBool_eq_true_iff G V₁ a b).mpr ha) }⟩
    have hmnd : (mndSubgraph G V₁).toMixedGraph.mixedNeighborhoodDiversity ≤
        (mndSubgraph G V).toMixedGraph.mixedNeighborhoodDiversity := by
      let H := (mndSubgraph G V).toMixedGraph
      let H₁ := (mndSubgraph G V₁).toMixedGraph
      let f : {z // z ∈ V} → {z // z ∈ V₁} := fun w ↦
        if hw : w.1 = vVal then ⟨uVal, hu_V₁⟩
        else ⟨w.1, List.mem_filter.mpr ⟨w.2, decide_eq_true hw⟩⟩
      have hf_same : ∀ w : {z // z ∈ V},
          H.SameMixedType w ⟨(f w).1, hV₁_sub _ (f w).2⟩ := fun w ↦ by
        dsimp only [f]; split_ifs with hw
        · have hwv : w = v := Subtype.ext hw
          have hu' : (⟨uVal, hV₁_sub uVal hu_V₁⟩ : {z // z ∈ V}) = u := rfl
          rw [hu']
          exact hwv.symm ▸ hsame.symm
        · exact MixedGraph.SameMixedType.refl H w
      let φ : Quotient H.mixedTypeSetoid → Quotient H₁.mixedTypeSetoid :=
        fun q ↦ Quotient.liftOn q (fun w ↦ Quotient.mk H₁.mixedTypeSetoid (f w))
          fun a b hab ↦ Quotient.sound <| by
            have h1 : H.SameMixedType ⟨(f a).1, hV₁_sub _ (f a).2⟩
                ⟨(f b).1, hV₁_sub _ (f b).2⟩ :=
              (hf_same a).symm.trans (hab.trans (hf_same b))
            have h1b := (sameMixedTypeBool_eq_true_iff G V _ _).mpr h1
            apply (sameMixedTypeBool_eq_true_iff G V₁ (f a) (f b)).mp
            unfold sameMixedTypeBool at h1b ⊢
            rw [List.all_eq_true] at h1b ⊢
            exact fun w hw ↦ h1b w (hV₁_sub w hw)
      have hsurj : Function.Surjective φ := by
        intro q
        obtain ⟨w, rfl⟩ := Quotient.exists_rep q
        have hw_ne : w.1 ≠ vVal := of_decide_eq_true (List.mem_filter.mp w.2).2
        refine ⟨Quotient.mk H.mixedTypeSetoid ⟨w.1, hV₁_sub w.1 w.2⟩, ?_⟩
        change Quotient.mk H₁.mixedTypeSetoid (f ⟨w.1, hV₁_sub w.1 w.2⟩) =
          Quotient.mk H₁.mixedTypeSetoid w
        simp only [f, hw_ne, ↓reduceDIte]
      classical
      have _ : Finite (Quotient H.mixedTypeSetoid) :=
        Finite.of_surjective _ Quotient.mk_surjective
      have _ : Finite (Quotient H₁.mixedTypeSetoid) :=
        Finite.of_surjective _ Quotient.mk_surjective
      let _ : Fintype (Quotient H.mixedTypeSetoid) := Fintype.ofFinite _
      let _ : Fintype (Quotient H₁.mixedTypeSetoid) := Fintype.ofFinite _
      simpa [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient,
        Nat.card_eq_fintype_card] using
        Fintype.card_le_of_surjective φ hsurj
    exact ⟨hnd₁, hV₁_sub, hcol, hmnd, Or.inl hlt_len⟩

private theorem mndMergeStep_eq_self_of_allTypesClique (G : MixedGraphInstance) (V : List ℕ)
    (hall : (mndSubgraph G V).toMixedGraph.AllTypesClique) :
    mndMergeStep G V = V := by
  unfold mndMergeStep
  have hnone : V.find? (fun v ↦
      V.any fun u ↦ decide (u ≠ v) && sameMixedTypeBool G V u v && !mndEdgeBool G u v) = none := by
    rw [List.find?_eq_none]
    intro v hv
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.eq_false_iff, not_exists, not_and]
    rintro u hu ⟨huv, hsame⟩ hno
    have hsame' := (sameMixedTypeBool_eq_true_iff G V ⟨u, hu⟩ ⟨v, hv⟩).mp hsame
    exact hno ((mndEdgeBool_eq_true_iff G V ⟨u, hu⟩ ⟨v, hv⟩).mpr
      (hall ⟨u, hu⟩ ⟨v, hv⟩ hsame' (fun h ↦ huv (congrArg Subtype.val h))))
  rw [hnone]

/-- Full specification of `mndReduceVerts`: produces a deduplicated vertex subset `V'` whose
induced mixed graph has `AllTypesClique`, identical `k`-colorability, and `mnd(G') ≤ mnd(G)`. -/
theorem mndReduceVerts_spec (G : MixedGraphInstance) :
    let V' := mndReduceVerts G
    V'.Nodup ∧ (∀ v ∈ V', v ∈ G.vertices) ∧
    (mndSubgraph G V').toMixedGraph.AllTypesClique ∧
    (∀ k, (mndSubgraph G V').toMixedGraph.Colorable k ↔ G.toMixedGraph.Colorable k) ∧
    (mndSubgraph G V').toMixedGraph.mixedNeighborhoodDiversity ≤
      G.toMixedGraph.mixedNeighborhoodDiversity := by
  let V₀ := G.vertices.dedup
  have hV₀_eq : (∀ k, (mndSubgraph G V₀).toMixedGraph.Colorable k ↔ G.toMixedGraph.Colorable k) ∧
      (mndSubgraph G V₀).toMixedGraph.mixedNeighborhoodDiversity =
        G.toMixedGraph.mixedNeighborhoodDiversity := by
    let e : {v // v ∈ V₀} ≃ {v // v ∈ G.vertices} :=
      Equiv.subtypeEquivRight fun _ ↦ List.mem_dedup
    have he_edge : ∀ a b, (mndSubgraph G V₀).toMixedGraph.Edge a b ↔
        G.toMixedGraph.Edge (e a) (e b) := fun a b ↦ by
      rw [← mndEdgeBool_eq_true_iff G V₀, MixedGraphInstance.toMixedGraph_edge_iff]
      simp [mndEdgeBool, e, Subtype.ext_iff]; tauto
    have he_arc : ∀ a b, (mndSubgraph G V₀).toMixedGraph.Arc a b ↔
        G.toMixedGraph.Arc (e a) (e b) := fun a b ↦ by
      rw [← mndArcBool_eq_true_iff G V₀, MixedGraphInstance.toMixedGraph_arc_iff]
      simp [mndArcBool, e, Subtype.ext_iff]
    constructor
    · intro k; constructor
      · rintro ⟨c⟩
        exact ⟨{
          color := fun v ↦ c.color (e.symm v)
          valid_edge := fun {a b} he ↦ c.valid_edge ((he_edge _ _).mpr (by simpa using he))
          valid_arc := fun {a b} ha ↦ c.valid_arc ((he_arc _ _).mpr (by simpa using ha)) }⟩
      · rintro ⟨c⟩
        exact ⟨{
          color := fun v ↦ c.color (e v)
          valid_edge := fun he ↦ c.valid_edge ((he_edge _ _).mp he)
          valid_arc := fun ha ↦ c.valid_arc ((he_arc _ _).mp ha) }⟩
    · have hsame_iff : ∀ a b, (mndSubgraph G V₀).toMixedGraph.SameMixedType a b ↔
          G.toMixedGraph.SameMixedType (e a) (e b) := fun a b ↦ by
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · ext w
            have hw := Set.ext_iff.mp h1 (e.symm w)
            simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
              he_edge, e.apply_symm_apply, e.symm_apply_eq] at hw ⊢
            exact hw
          · ext w
            have hw := Set.ext_iff.mp h2 (e.symm w)
            simp only [MixedGraph.mem_inNeigh_iff, he_arc, e.apply_symm_apply] at hw ⊢
            exact hw
          · ext w
            have hw := Set.ext_iff.mp h3 (e.symm w)
            simp only [MixedGraph.mem_outNeigh_iff, he_arc, e.apply_symm_apply] at hw ⊢
            exact hw
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · ext w
            have hw := Set.ext_iff.mp h1 (e w)
            simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
              he_edge, e.injective.eq_iff] at hw ⊢
            exact hw
          · ext w
            have hw := Set.ext_iff.mp h2 (e w)
            simp only [MixedGraph.mem_inNeigh_iff, he_arc] at hw ⊢
            exact hw
          · ext w
            have hw := Set.ext_iff.mp h3 (e w)
            simp only [MixedGraph.mem_outNeigh_iff, he_arc] at hw ⊢
            exact hw
      let qe : Quotient (mndSubgraph G V₀).toMixedGraph.mixedTypeSetoid ≃
          Quotient G.toMixedGraph.mixedTypeSetoid :=
        { toFun := Quotient.lift (fun a ↦ Quotient.mk _ (e a)) fun _ _ h ↦
            Quotient.sound ((hsame_iff _ _).mp h)
          invFun := Quotient.lift (fun a ↦ Quotient.mk _ (e.symm a)) fun a b h ↦
            Quotient.sound ((hsame_iff _ _).mpr (by
              change G.toMixedGraph.SameMixedType a b at h
              simpa [e.apply_symm_apply] using h))
          left_inv := fun q ↦ by
            obtain ⟨a, rfl⟩ := Quotient.exists_rep q
            change Quotient.mk _ (e.symm (e a)) = Quotient.mk _ a
            rw [e.symm_apply_apply]
          right_inv := fun q ↦ by
            obtain ⟨a, rfl⟩ := Quotient.exists_rep q
            change Quotient.mk _ (e (e.symm a)) = Quotient.mk _ a
            rw [e.apply_symm_apply] }
      exact Nat.card_congr qe
  have hiter : ∀ t,
      let Vt := (mndMergeStep G)^[t] V₀
      Vt.Nodup ∧ (∀ v ∈ Vt, v ∈ V₀) ∧
      (∀ k, (mndSubgraph G Vt).toMixedGraph.Colorable k ↔
        (mndSubgraph G V₀).toMixedGraph.Colorable k) ∧
      (mndSubgraph G Vt).toMixedGraph.mixedNeighborhoodDiversity ≤
        (mndSubgraph G V₀).toMixedGraph.mixedNeighborhoodDiversity ∧
      (Vt.length + t ≤ V₀.length ∨ (mndSubgraph G Vt).toMixedGraph.AllTypesClique) := by
    intro t; induction t with
    | zero => exact ⟨List.nodup_dedup _, (fun _ h ↦ h), (fun _ ↦ Iff.rfl), le_rfl, Or.inl (by simp)⟩
    | succ t ih =>
      obtain ⟨hnd, hsub, hcol, hmnd, hlen_or⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hnd', hsub', hcol', hmnd', hstep⟩ := mndMergeStep_spec G _ hnd
      refine ⟨hnd', (fun v hv ↦ hsub v (hsub' v hv)), (fun k ↦ (hcol' k).trans (hcol k)),
        hmnd'.trans hmnd, ?_⟩
      rcases hlen_or with hlen | hall
      · rcases hstep with hlt | hall'
        · exact Or.inl (by omega)
        · right
          rwa [mndMergeStep_eq_self_of_allTypesClique G _ hall']
      · right
        rwa [mndMergeStep_eq_self_of_allTypesClique G _ hall]
  obtain ⟨hnd, hsub, hcol, hmnd, hlast⟩ := hiter V₀.length
  have hdef : mndReduceVerts G = (mndMergeStep G)^[V₀.length] V₀ := rfl
  have hall : (mndSubgraph G (mndReduceVerts G)).toMixedGraph.AllTypesClique := by
    rcases hlast with hlen0 | hall
    · have hempty : mndReduceVerts G = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hdef]; omega)
      rintro ⟨_, hu⟩
      simp only [hempty, List.not_mem_nil] at hu
    · exact hall
  exact ⟨hnd, (fun v hv ↦ List.mem_dedup.mp (hsub v hv)), hall,
    (fun k ↦ (hcol k).trans (hV₀_eq.1 k)), hV₀_eq.2 ▸ hmnd⟩

/-! ### 2. Mixed-Type Partition Bijection -/

theorem mndTypeReps_inv (G : MixedGraphInstance) (V : List ℕ) :
    let reps := mndTypeReps G V
    (∀ r ∈ reps, r ∈ V) ∧
    (∀ v ∈ V, ∃ r ∈ reps, sameMixedTypeBool G V r v = true) ∧
    (∀ (i j : ℕ) (hi : i < reps.length) (hj : j < reps.length),
      sameMixedTypeBool G V reps[i] reps[j] = true → i = j) := by
  have hgen : ∀ l : List ℕ, (∀ v ∈ l, v ∈ V) →
      let reps := l.foldl (fun reps v ↦
        if reps.any (fun r ↦ sameMixedTypeBool G V r v) then reps else reps ++ [v]) []
      (∀ r ∈ reps, r ∈ V) ∧
      (∀ v ∈ l, ∃ r ∈ reps, sameMixedTypeBool G V r v = true) ∧
      (∀ (i j : ℕ) (hi : i < reps.length) (hj : j < reps.length),
        sameMixedTypeBool G V reps[i] reps[j] = true → i = j) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), fun _ _ hi _ _ ↦ absurd hi (by simp)⟩
    | append_singleton xs v ih =>
      intro hsub
      obtain ⟨hsub_r, hcov_r, hinj_r⟩ := ih fun w hw ↦ hsub w (List.mem_append_left _ hw)
      have hvV : v ∈ V := hsub v (List.mem_append_right _ List.mem_cons_self)
      set reps := xs.foldl (fun reps w ↦
        if reps.any (fun r ↦ sameMixedTypeBool G V r w) then reps else reps ++ [w]) []
      have hfold_eq : (xs ++ [v]).foldl (fun reps w ↦
          if reps.any (fun r ↦ sameMixedTypeBool G V r w) then reps else reps ++ [w]) [] =
          if reps.any (fun r ↦ sameMixedTypeBool G V r v) then reps else reps ++ [v] := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      suffices h : ∀ out : List ℕ,
          out = (if reps.any (fun r ↦ sameMixedTypeBool G V r v) then reps else reps ++ [v]) →
          (∀ r ∈ out, r ∈ V) ∧
          (∀ w ∈ xs ++ [v], ∃ r ∈ out, sameMixedTypeBool G V r w = true) ∧
          (∀ (i j : ℕ) (hi : i < out.length) (hj : j < out.length),
            sameMixedTypeBool G V out[i] out[j] = true → i = j) from
        h _ hfold_eq
      intro out hout
      by_cases hany : reps.any (fun r ↦ sameMixedTypeBool G V r v) = true
      · simp only [hany, ↓reduceIte] at hout
        subst hout
        refine ⟨hsub_r, (fun w hw ↦ ?_), hinj_r⟩
        rcases List.mem_append.mp hw with h1 | h2
        · exact hcov_r w h1
        · rw [List.mem_singleton.mp h2]; exact List.any_eq_true.mp hany
      · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hout
        subst hout
        have hnot : ∀ r ∈ reps, sameMixedTypeBool G V r v ≠ true := fun r hr ht ↦
          hany (List.any_eq_true.mpr ⟨r, hr, ht⟩)
        refine ⟨(fun r hr ↦ ?_), (fun w hw ↦ ?_), fun i j hi hj hsame ↦ ?_⟩
        · rcases List.mem_append.mp hr with h1 | h2
          · exact hsub_r r h1
          · rw [List.mem_singleton.mp h2]; exact hvV
        · rcases List.mem_append.mp hw with h1 | h2
          · obtain ⟨r, hr, hs⟩ := hcov_r w h1
            exact ⟨r, List.mem_append_left _ hr, hs⟩
          · rw [List.mem_singleton.mp h2]
            exact ⟨v, List.mem_append_right _ List.mem_cons_self,
              (sameMixedTypeBool_eq_true_iff G V ⟨v, hvV⟩ ⟨v, hvV⟩).mpr
                (MixedGraph.SameMixedType.refl _ _)⟩
        · rw [List.length_append, List.length_singleton] at hi hj
          by_cases hi_lt : i < reps.length <;> by_cases hj_lt : j < reps.length
          · rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt] at hsame
            exact hinj_r i j hi_lt hj_lt hsame
          · have hj_eq : j = reps.length := by omega
            subst hj_eq
            simp only [List.getElem_append_left hi_lt, List.getElem_append_right le_rfl,
              Nat.sub_self, List.getElem_singleton] at hsame
            exact (hnot _ (List.getElem_mem hi_lt) hsame).elim
          · have hi_eq : i = reps.length := by omega
            subst hi_eq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
              List.getElem_append_left hj_lt] at hsame
            have hsym := (sameMixedTypeBool_eq_true_iff G V ⟨v, hvV⟩
              ⟨reps[j], hsub_r _ (List.getElem_mem hj_lt)⟩).mp hsame |>.symm
            exact (hnot _ (List.getElem_mem hj_lt)
              ((sameMixedTypeBool_eq_true_iff G V _ _).mpr hsym)).elim
          · omega
  exact hgen V fun _ h ↦ h

/-- Bijection between `Fin (mndTypeReps G V).length` and the mixed-type quotient of `(G, V)`. -/
noncomputable def mndTypeEquiv (G : MixedGraphInstance) (V : List ℕ) :
    Fin (mndTypeReps G V).length ≃ Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid :=
  Equiv.ofBijective
    (fun i ↦ Quotient.mk _ ⟨(mndTypeReps G V)[i.1],
      (mndTypeReps_inv G V).1 _ (List.getElem_mem i.2)⟩)
    ⟨fun i j heq ↦ by
      have hsame : (mndSubgraph G V).toMixedGraph.SameMixedType
          ⟨(mndTypeReps G V)[i.1], (mndTypeReps_inv G V).1 _ (List.getElem_mem i.2)⟩
          ⟨(mndTypeReps G V)[j.1], (mndTypeReps_inv G V).1 _ (List.getElem_mem j.2)⟩ :=
        Quotient.exact heq
      exact Fin.ext ((mndTypeReps_inv G V).2.2 i.1 j.1 i.2 j.2
        ((sameMixedTypeBool_eq_true_iff G V _ _).mpr hsame)),
     fun q ↦ by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      obtain ⟨r, hr, hsame⟩ := (mndTypeReps_inv G V).2.1 v.1 v.2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      refine ⟨⟨i, hi⟩, Quotient.sound ?_⟩
      exact (sameMixedTypeBool_eq_true_iff G V _ _).mp hsame⟩

theorem mndTypeReps_length_eq_mnd (G : MixedGraphInstance) (V : List ℕ) :
    (mndTypeReps G V).length = (mndSubgraph G V).toMixedGraph.mixedNeighborhoodDiversity := by
  rw [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient,
    ← Nat.card_congr (mndTypeEquiv G V), Nat.card_fin]

theorem mndTypeSizes_getElem {G : MixedGraphInstance} {V : List ℕ} (hnd : V.Nodup)
    (t : Fin (mndTypeReps G V).length) :
    (mndTypeSizes G V (mndTypeReps G V))[t.1]'(by simp [mndTypeSizes]) =
      (typeClassFinset (mndSubgraph G V).toMixedGraph (mndTypeEquiv G V t)).card := by
  classical
  simp only [mndTypeSizes, List.getElem_map]
  set r := (mndTypeReps G V)[t.1]
  have hrV : r ∈ V := (mndTypeReps_inv G V).1 r (List.getElem_mem t.2)
  have hfilt_nd : (V.filter fun v ↦ sameMixedTypeBool G V r v).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hfilt_nd]
  let f : {v : {w // w ∈ V} // v ∈ typeClassFinset (mndSubgraph G V).toMixedGraph
      (mndTypeEquiv G V t)} ≃
      {v : ℕ // v ∈ (V.filter fun w ↦ sameMixedTypeBool G V r w).toFinset} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1, by
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨v.2, (sameMixedTypeBool_eq_true_iff G V ⟨r, hrV⟩ v).mpr ?_⟩
        exact Quotient.exact ((mem_typeClassFinset_iff _ _ _).mp hv).symm⟩
      invFun := fun ⟨v, hv⟩ ↦
        have hv' := List.mem_filter.mp (List.mem_toFinset.mp hv)
        ⟨⟨v, hv'.1⟩, (mem_typeClassFinset_iff _ _ _).mpr <|
          Quotient.sound ((sameMixedTypeBool_eq_true_iff G V ⟨r, hrV⟩ ⟨v, hv'.1⟩).mp hv'.2).symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  simpa only [Fintype.card_coe] using (Fintype.card_congr f).symm

theorem mndTypeEdgeBool_iff (G : MixedGraphInstance) (V : List ℕ)
    (t₁ t₂ : Fin (mndTypeReps G V).length) :
    mndTypeEdgeBool G (mndTypeReps G V) t₁.1 t₂.1 = true ↔
      (mndSubgraph G V).toMixedGraph.TypeEdge (mndTypeEquiv G V t₁) (mndTypeEquiv G V t₂) := by
  unfold mndTypeEdgeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem t₁.2, List.getElem?_eq_getElem t₂.2, Option.getD_some]
  have hne_iff : t₁.1 ≠ t₂.1 ↔ mndTypeEquiv G V t₁ ≠ mndTypeEquiv G V t₂ := by
    rw [ne_eq, ne_eq, (mndTypeEquiv G V).injective.eq_iff, Fin.ext_iff]
  constructor
  · rintro ⟨hne, he⟩
    have hne' := hne_iff.mp hne
    exact ⟨hne', ⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₁.2)⟩,
      ⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₂.2)⟩, rfl, rfl,
      (mndEdgeBool_eq_true_iff G V _ _).mp he⟩
  · intro hte
    refine ⟨hne_iff.mpr hte.1, ?_⟩
    exact (mndEdgeBool_eq_true_iff G V ⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₁.2)⟩
      ⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₂.2)⟩).mpr
      (((mndSubgraph G V).toMixedGraph.typeEdge_iff_forall hte.1).mp hte _ _ rfl rfl)

theorem mndTypeArcBool_iff (G : MixedGraphInstance) (V : List ℕ)
    (t₁ t₂ : Fin (mndTypeReps G V).length) :
    mndTypeArcBool G (mndTypeReps G V) t₁.1 t₂.1 = true ↔
      (mndSubgraph G V).toMixedGraph.TypeArc (mndTypeEquiv G V t₁) (mndTypeEquiv G V t₂) := by
  unfold mndTypeArcBool
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t₁.2,
    List.getElem?_eq_getElem t₂.2, Option.getD_some]
  constructor
  · intro ha
    exact ⟨⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₁.2)⟩,
      ⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₂.2)⟩, rfl, rfl,
      (mndArcBool_eq_true_iff G V _ _).mp ha⟩
  · intro hta
    exact (mndArcBool_eq_true_iff G V ⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₁.2)⟩
      ⟨_, (mndTypeReps_inv G V).1 _ (List.getElem_mem t₂.2)⟩).mpr
      ((mndSubgraph G V).toMixedGraph.typeArc_iff_forall.mp hta _ _ rfl rfl)

/-- Constructs a `TypeEndpointPreorder` on the mixed-type quotient from an aligned endpoint-pair
list `ps`. -/
@[expose]
noncomputable def preorderOfList (G : MixedGraphInstance) (V : List ℕ) (ℓ : ℕ)
    (ps : List (ℕ × ℕ)) (hps_len : ps.length = (mndTypeReps G V).length)
    (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ) :
    TypeEndpointPreorder (Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid) where
  numEndpoints := ℓ
  low := fun C ↦
    let t := (mndTypeEquiv G V).symm C
    ⟨ps[t.1].1, lt_trans (hps_ord _ (List.getElem_mem (hps_len.symm ▸ t.2))).1
      (hps_ord _ (List.getElem_mem (hps_len.symm ▸ t.2))).2⟩
  high := fun C ↦
    let t := (mndTypeEquiv G V).symm C
    ⟨ps[t.1].2, (hps_ord _ (List.getElem_mem (hps_len.symm ▸ t.2))).2⟩
  low_lt_high := fun C ↦ by
    let t := (mndTypeEquiv G V).symm C
    exact (hps_ord _ (List.getElem_mem (hps_len.symm ▸ t.2))).1

@[simp]
theorem preorderOfList_numEndpoints (G : MixedGraphInstance) (V : List ℕ) (ℓ : ℕ)
    (ps : List (ℕ × ℕ)) (hps_len : ps.length = (mndTypeReps G V).length)
    (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ) :
    (preorderOfList G V ℓ ps hps_len hps_ord).numEndpoints = ℓ := rfl

theorem preorderOfList_low_val (G : MixedGraphInstance) (V : List ℕ) (ℓ : ℕ)
    (ps : List (ℕ × ℕ)) (hps_len : ps.length = (mndTypeReps G V).length)
    (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ)
    (C : Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid) :
    ((preorderOfList G V ℓ ps hps_len hps_ord).low C).1 =
      (ps[((mndTypeEquiv G V).symm C).1]'(hps_len.symm ▸ ((mndTypeEquiv G V).symm C).2)).1 := rfl

theorem preorderOfList_high_val (G : MixedGraphInstance) (V : List ℕ) (ℓ : ℕ)
    (ps : List (ℕ × ℕ)) (hps_len : ps.length = (mndTypeReps G V).length)
    (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ)
    (C : Quotient (mndSubgraph G V).toMixedGraph.mixedTypeSetoid) :
    ((preorderOfList G V ℓ ps hps_len hps_ord).high C).1 =
      (ps[((mndTypeEquiv G V).symm C).1]'(hps_len.symm ▸ ((mndTypeEquiv G V).symm C).2)).2 := rfl

end Papers.arxiv_2604_15274
