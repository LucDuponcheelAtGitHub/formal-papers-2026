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

public import Papers.arxiv_2604_15274.HardnessListColoring

import CslibFrontier.Computability.Complexity.NatCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.List.GetD

/-!
# `W[1]`-Hardness of Mixed Coloring for Feedback Vertex Set and Pathwidth (`arXiv:2604.15274`)

This module formalizes **Lemma 18** (`\label{lem:para-list-coloring-to-mixed-coloring}`) and
**Theorem 19** (`\label{thm:w1-fvs-pw}`) of Section 3 (`paper.tex:784–799`, Appendix
`paper.tex:1366–1388`) under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».listColoringToMixedColoring`: directed-path gadget reduction from
  `ListColoring` to `MixedColoring` preserving `fvs` and increasing `pw` by at most `2`
  (`paper.tex:1366–1388`).

## Main results

* `Papers.«arxiv-2604.15274».lem_para_list_coloring_to_mixed_coloring`: **Lemma 18**
  (`\label{lem:para-list-coloring-to-mixed-coloring}`, `paper.tex:789–792, 1366–1388`) —
  parameterized reductions w.r.t. pathwidth and feedback vertex set from `ListColoring` to
  `MixedColoring`.
* `Papers.«arxiv-2604.15274».thm_w1_fvs_pw`: **Theorem 19** (`\label{thm:w1-fvs-pw}`,
  `paper.tex:796–799`) — `MixedColoring` is `W[1]`-hard w.r.t. feedback vertex set and w.r.t.
  pathwidth.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Lemma 18 (`lem:para-list-coloring-to-mixed-coloring`, `paper.tex:789–792, 1366–1388`) -/

private def pairNatCodec : NatCodec (ℕ × ℕ) :=
  NatCodec.nat.pair NatCodec.nat

private def lcOrigVert (v : ℕ) : ℕ := 2 * v

private def lcPathVert (v j i : ℕ) : ℕ := 2 * Nat.pair (Nat.pair v j) i + 1

private theorem lcOrigVert_ne_lcPathVert (u v j i : ℕ) :
    lcOrigVert u ≠ lcPathVert v j i := by
  unfold lcOrigVert lcPathVert; omega

private theorem lcOrigVert_injective : Function.Injective lcOrigVert := by
  intro a b h; unfold lcOrigVert at h; omega

private theorem lcPathVert_injective {v₁ j₁ i₁ v₂ j₂ i₂ : ℕ}
    (h : lcPathVert v₁ j₁ i₁ = lcPathVert v₂ j₂ i₂) : v₁ = v₂ ∧ j₁ = j₂ ∧ i₁ = i₂ := by
  unfold lcPathVert at h
  have hp := Nat.pair_eq_pair.mp (by omega : Nat.pair (Nat.pair v₁ j₁) i₁ =
    Nat.pair (Nat.pair v₂ j₂) i₂)
  have hp' := Nat.pair_eq_pair.mp hp.1
  exact ⟨hp'.1, hp'.2, hp.2⟩

/-- Distinct colors appearing across all color lists of declared vertices of `x`. -/
private def allDistinctColors (x : ListColoringInstance) : List ℕ :=
  let raw := x.graph.distinctVertices.flatMap fun v ↦ x.colorListOf v
  selectDistinct raw (List.replicate raw.length true)

private theorem mem_allDistinctColors (x : ListColoringInstance) (c : ℕ) :
    c ∈ allDistinctColors x ↔ ∃ v ∈ x.graph.distinctVertices, c ∈ x.colorListOf v := by
  unfold allDistinctColors
  rw [mem_selectDistinct_replicate, List.mem_flatMap]

private theorem nodup_allDistinctColors (x : ListColoringInstance) :
    (allDistinctColors x).Nodup :=
  nodup_selectDistinct _ _

/-- Polynomial-time reduction from `ListColoring` to `MixedColoring` (`paper.tex:1366–1388`):
for each vertex `v` and each forbidden color index `j` (`C[j] ∉ L(v)`), attach an `ℓ`-vertex
directed path `P^{v, j}` to `v` via the single edge `{v, w^{v, j}_j}`. -/
def listColoringToMixedColoring (x : ListColoringInstance) : MixedColoringInstance :=
  let vs := x.graph.distinctVertices
  let C := allDistinctColors x
  let ℓ := C.length
  if ℓ == 0 then
    if vs.isEmpty then ⟨⟨[], [], []⟩, 0⟩ else ⟨⟨[0], [], []⟩, 0⟩
  else
    let origVerts := vs.map lcOrigVert
    let pathVerts := vs.flatMap fun v ↦
      ((List.range ℓ).filter fun j ↦ !(decide (C.getD j 0 ∈ x.colorListOf v))).flatMap fun j ↦
        (List.range ℓ).map fun i ↦ lcPathVert v j i
    let origEdges := x.graph.edges.map fun e ↦ (lcOrigVert e.1, lcOrigVert e.2)
    let attachEdges := vs.flatMap fun v ↦
      ((List.range ℓ).filter fun j ↦ !(decide (C.getD j 0 ∈ x.colorListOf v))).map fun j ↦
        (lcOrigVert v, lcPathVert v j j)
    let pathArcs := vs.flatMap fun v ↦
      ((List.range ℓ).filter fun j ↦ !(decide (C.getD j 0 ∈ x.colorListOf v))).flatMap fun j ↦
        (List.range (ℓ - 1)).map fun i ↦ (lcPathVert v j i, lcPathVert v j (i + 1))
    ⟨⟨origVerts ++ pathVerts, origEdges ++ attachEdges, pathArcs⟩, ℓ⟩

private def lcGadgetGraph (x : ListColoringInstance) : MixedGraphInstance :=
  let vs := x.graph.distinctVertices
  let C := allDistinctColors x
  let ℓ := C.length
  let origVerts := vs.map lcOrigVert
  let pathVerts := vs.flatMap fun v ↦
    ((List.range ℓ).filter fun j ↦ !(decide (C.getD j 0 ∈ x.colorListOf v))).flatMap fun j ↦
      (List.range ℓ).map fun i ↦ lcPathVert v j i
  let origEdges := x.graph.edges.map fun e ↦ (lcOrigVert e.1, lcOrigVert e.2)
  let attachEdges := vs.flatMap fun v ↦
    ((List.range ℓ).filter fun j ↦ !(decide (C.getD j 0 ∈ x.colorListOf v))).map fun j ↦
      (lcOrigVert v, lcPathVert v j j)
  let pathArcs := vs.flatMap fun v ↦
    ((List.range ℓ).filter fun j ↦ !(decide (C.getD j 0 ∈ x.colorListOf v))).flatMap fun j ↦
      (List.range (ℓ - 1)).map fun i ↦ (lcPathVert v j i, lcPathVert v j (i + 1))
  ⟨origVerts ++ pathVerts, origEdges ++ attachEdges, pathArcs⟩

private theorem listColoringToMixedColoring_eq_of_zero_empty {x : ListColoringInstance}
    (hℓ : (allDistinctColors x).length = 0) (hvs : x.graph.distinctVertices.isEmpty = true) :
    listColoringToMixedColoring x = ⟨⟨[], [], []⟩, 0⟩ := by
  unfold listColoringToMixedColoring; dsimp only
  simp only [beq_iff_eq, hℓ, ↓reduceIte, hvs]

private theorem listColoringToMixedColoring_eq_of_zero_nonempty {x : ListColoringInstance}
    (hℓ : (allDistinctColors x).length = 0) (hvs : x.graph.distinctVertices.isEmpty = false) :
    listColoringToMixedColoring x = ⟨⟨[0], [], []⟩, 0⟩ := by
  unfold listColoringToMixedColoring; dsimp only
  simp only [beq_iff_eq, hℓ, ↓reduceIte, hvs, Bool.false_eq_true]

private theorem listColoringToMixedColoring_eq_of_pos {x : ListColoringInstance}
    (hℓ : (allDistinctColors x).length ≠ 0) :
    listColoringToMixedColoring x = ⟨lcGadgetGraph x, (allDistinctColors x).length⟩ := by
  unfold listColoringToMixedColoring; dsimp only
  simp only [beq_iff_eq, hℓ, ↓reduceIte]
  rfl

private theorem listColoringToMixedColoring_mem_iff (x : ListColoringInstance) :
    x ∈ ListColoring ↔ listColoringToMixedColoring x ∈ MixedColoring := by
  classical
  set vs := x.graph.distinctVertices
  set C := allDistinctColors x
  set ℓ := C.length
  by_cases hℓ : ℓ = 0
  · by_cases hvs : vs.isEmpty = true
    · have hout := listColoringToMixedColoring_eq_of_zero_empty hℓ hvs
      rw [hout, mem_ListColoring_iff, mem_MixedColoring_iff]
      have hnil : x.graph.vertices = [] := by
        have hvs_nil : vs = [] := List.isEmpty_iff.mp hvs
        cases h : x.graph.vertices with
        | nil => rfl
        | cons v _ =>
          have : v ∈ vs := Graph.mem_distinctVertices.mpr (by simp [h])
          rw [hvs_nil] at this; cases this
      constructor
      · intro _
        refine ⟨⟨fun v ↦ (List.not_mem_nil v.2).elim,
          fun {u _} _ ↦ (List.not_mem_nil u.2).elim,
          fun {u _} _ ↦ (List.not_mem_nil u.2).elim⟩⟩
      · intro _
        exact ⟨fun v ↦ (by rw [hnil] at v; exact (List.not_mem_nil v.2).elim),
          fun v ↦ (by rw [hnil] at v; exact (List.not_mem_nil v.2).elim),
          fun u _ _ ↦ (by rw [hnil] at u; exact (List.not_mem_nil u.2).elim)⟩
    · have hne_vs : vs ≠ [] := fun h ↦ hvs (List.isEmpty_iff.mpr h)
      obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil vs hne_vs
      have hvs_f : vs.isEmpty = false := Bool.eq_false_iff.mpr hvs
      have hout := listColoringToMixedColoring_eq_of_zero_nonempty hℓ hvs_f
      rw [hout, mem_ListColoring_iff, mem_MixedColoring_iff]
      constructor
      · rintro ⟨c, hcL, _⟩
        have hmemC : c ⟨v₀, Graph.mem_distinctVertices.mp hv₀⟩ ∈ C :=
          (mem_allDistinctColors x _).mpr ⟨v₀, hv₀, hcL _⟩
        have hpos : 0 < ℓ := List.length_pos_of_mem hmemC
        omega
      · rintro ⟨⟨f, _, _⟩⟩
        exact Fin.elim0 (f ⟨0, by simp⟩)
  · have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    set G' : MixedGraphInstance := lcGadgetGraph x
    have hout : listColoringToMixedColoring x = ⟨G', ℓ⟩ :=
      listColoringToMixedColoring_eq_of_pos hℓ
    rw [hout, mem_ListColoring_iff, mem_MixedColoring_iff]
    have hmem_orig : ∀ v, lcOrigVert v ∈ G'.vertices ↔ v ∈ vs := fun v ↦ by
      simp only [G', lcGadgetGraph, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_filter, List.mem_range]
      constructor
      · rintro (⟨u, hu, heq⟩ | ⟨_, _, _, _, _, _, heq⟩)
        · exact lcOrigVert_injective heq ▸ hu
        · exact (lcOrigVert_ne_lcPathVert _ _ _ _ heq.symm).elim
      · intro hv; exact Or.inl ⟨v, hv, rfl⟩
    have hmem_path : ∀ v j i, lcPathVert v j i ∈ G'.vertices ↔
        v ∈ vs ∧ j < ℓ ∧ C.getD j 0 ∉ x.colorListOf v ∧ i < ℓ := fun v j i ↦ by
      simp only [G', lcGadgetGraph, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (⟨_, _, heq⟩ | ⟨v', hv', j', ⟨hj', hforb⟩, i', hi', heq⟩)
        · exact (lcOrigVert_ne_lcPathVert _ _ _ _ heq).elim
        · obtain ⟨rfl, rfl, rfl⟩ := lcPathVert_injective heq
          exact ⟨hv', hj', hforb, hi'⟩
      · rintro ⟨hv, hj, hforb, hi⟩
        exact Or.inr ⟨v, hv, j, ⟨hj, hforb⟩, i, hi, rfl⟩
    have harc_mem : ∀ a b, (a, b) ∈ G'.arcs ↔
        ∃ v ∈ vs, ∃ j < ℓ, C.getD j 0 ∉ x.colorListOf v ∧ ∃ i, i + 1 < ℓ ∧
          a = lcPathVert v j i ∧ b = lcPathVert v j (i + 1) := by
      intro a b
      simp only [G', lcGadgetGraph, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq]
      constructor
      · rintro ⟨v, hv, j, ⟨hj, hforb⟩, i, hi, rfl, rfl⟩
        exact ⟨v, hv, j, hj, hforb, i, by dsimp only [C, ℓ] at *; omega, rfl, rfl⟩
      · rintro ⟨v, hv, j, hj, hforb, i, hi, rfl, rfl⟩
        exact ⟨v, hv, j, ⟨hj, hforb⟩, i, by dsimp only [C, ℓ] at *; omega, rfl, rfl⟩
    have hno_arc_even : ∀ a b, a % 2 = 0 ∨ b % 2 = 0 → (a, b) ∉ G'.arcs := by
      intro a b hev hmem
      obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := (harc_mem a b).mp hmem
      unfold lcPathVert at hev; omega
    have hM_arc : ∀ (u w : {z // z ∈ G'.vertices}),
        G'.toMixedGraph.Arc u w ↔ (u.1, w.1) ∈ G'.arcs := fun u w ↦ by
      rw [MixedGraphInstance.toMixedGraph_arc_iff]
      constructor
      · exact And.right
      · intro h
        obtain ⟨_, _, _, _, _, _, _, hu, hw⟩ := (harc_mem u.1 w.1).mp h
        refine ⟨fun heq ↦ ?_, h⟩
        have := (lcPathVert_injective (hu.symm.trans ((congrArg Subtype.val heq).trans hw))).2.2
        omega
    have hM_edge : ∀ (u w : {z // z ∈ G'.vertices}),
        G'.toMixedGraph.Edge u w ↔
          (u.1 ≠ w.1 ∧ ((u.1, w.1) ∈ G'.edges ∨ (w.1, u.1) ∈ G'.edges)) := fun u w ↦ by
      rw [MixedGraphInstance.toMixedGraph_edge_iff]
      constructor
      · exact fun ⟨hne, hor, _, _⟩ ↦ ⟨Subtype.coe_ne_coe.mpr hne, hor⟩
      · rintro ⟨hne, hor⟩
        have hev : u.1 % 2 = 0 ∨ w.1 % 2 = 0 := by
          rcases hor with h | h <;> rcases List.mem_append.mp h with h1 | h2
          · obtain ⟨e, _, heq⟩ := List.mem_map.mp h1
            left; rw [← (Prod.mk.inj heq).1]; unfold lcOrigVert; omega
          · obtain ⟨v, _, h'⟩ := List.mem_flatMap.mp h2
            obtain ⟨j, _, heq⟩ := List.mem_map.mp h'
            left; rw [← (Prod.mk.inj heq).1]; unfold lcOrigVert; omega
          · obtain ⟨e, _, heq⟩ := List.mem_map.mp h1
            right; rw [← (Prod.mk.inj heq).1]; unfold lcOrigVert; omega
          · obtain ⟨v, _, h'⟩ := List.mem_flatMap.mp h2
            obtain ⟨j, _, heq⟩ := List.mem_map.mp h'
            right; rw [← (Prod.mk.inj heq).1]; unfold lcOrigVert; omega
        exact ⟨Subtype.coe_ne_coe.mp hne, hor, hno_arc_even u.1 w.1 hev,
          hno_arc_even w.1 u.1 hev.symm⟩
    constructor
    · rintro ⟨c, hcL, hcAdj⟩
      let f : {z // z ∈ G'.vertices} → Fin ℓ := fun z ↦
        if hz : z.1 % 2 = 0 then
          if hv : z.1 / 2 ∈ x.graph.vertices then
            let idx := C.idxOf (c ⟨z.1 / 2, hv⟩)
            if hlt : idx < ℓ then ⟨idx, hlt⟩ else ⟨0, hℓ_pos⟩
          else ⟨0, hℓ_pos⟩
        else
          let i := (Nat.unpair (z.1 / 2)).2
          if hlt : i < ℓ then ⟨i, hlt⟩ else ⟨0, hℓ_pos⟩
      have hf_orig : ∀ (v : ℕ) (hv : v ∈ vs) (hm : lcOrigVert v ∈ G'.vertices),
          (f ⟨lcOrigVert v, hm⟩).1 = C.idxOf (c ⟨v, Graph.mem_distinctVertices.mp hv⟩) := by
        intro v hv hm
        have hmod : lcOrigVert v % 2 = 0 := by unfold lcOrigVert; omega
        have hdiv : lcOrigVert v / 2 = v := by unfold lcOrigVert; omega
        have hv' : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
        have hmemC : c ⟨v, hv'⟩ ∈ C := (mem_allDistinctColors x _).mpr ⟨v, hv, hcL _⟩
        have hlt : C.idxOf (c ⟨v, hv'⟩) < ℓ := List.idxOf_lt_length_of_mem hmemC
        simp [f, hmod, hdiv, hv', hlt]
      have hf_path : ∀ (v j i : ℕ) (hi : i < ℓ) (hm : lcPathVert v j i ∈ G'.vertices),
          (f ⟨lcPathVert v j i, hm⟩).1 = i := by
        intro v j i hi hm
        have hmod : lcPathVert v j i % 2 ≠ 0 := by unfold lcPathVert; omega
        have hdiv : lcPathVert v j i / 2 = Nat.pair (Nat.pair v j) i := by unfold lcPathVert; omega
        simp [f, hmod, hdiv, Nat.unpair_pair, hi]
      refine ⟨⟨f, fun {u w} hE ↦ ?_, fun {u w} hA ↦ ?_⟩⟩
      · obtain ⟨hne, hor⟩ := (hM_edge u w).mp hE
        have hstep : ∀ (a b : {z // z ∈ G'.vertices}),
            a.1 ≠ b.1 → (a.1, b.1) ∈ G'.edges → f a ≠ f b := by
          intro a b hab hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · obtain ⟨⟨u₀, v₀⟩, he, heq⟩ := List.mem_map.mp h1
            obtain ⟨ha, hb⟩ := Prod.mk.inj heq
            have hu_vs : u₀ ∈ vs := (hmem_orig u₀).mp (ha ▸ a.2)
            have hv_vs : v₀ ∈ vs := (hmem_orig v₀).mp (hb ▸ b.2)
            have hne_uv : u₀ ≠ v₀ := fun h ↦ hab (by rw [← ha, ← hb, h])
            have hadj : x.graph.induced.Adj ⟨u₀, Graph.mem_distinctVertices.mp hu_vs⟩
                ⟨v₀, Graph.mem_distinctVertices.mp hv_vs⟩ :=
              Graph.toSimpleGraph_adj.mpr ⟨hne_uv, Or.inl he⟩
            have hcne := hcAdj _ _ hadj
            have ha' : a = ⟨lcOrigVert u₀, ha ▸ a.2⟩ := Subtype.ext ha.symm
            have hb' : b = ⟨lcOrigVert v₀, hb ▸ b.2⟩ := Subtype.ext hb.symm
            intro hfeq
            have hval := congrArg Fin.val hfeq
            rw [ha', hb', hf_orig u₀ hu_vs, hf_orig v₀ hv_vs] at hval
            have hcu : c ⟨u₀, Graph.mem_distinctVertices.mp hu_vs⟩ ∈ C :=
              (mem_allDistinctColors x _).mpr ⟨u₀, hu_vs, hcL _⟩
            have hcv : c ⟨v₀, Graph.mem_distinctVertices.mp hv_vs⟩ ∈ C :=
              (mem_allDistinctColors x _).mpr ⟨v₀, hv_vs, hcL _⟩
            have hu_lt := List.idxOf_lt_length_of_mem hcu
            have hv_lt := List.idxOf_lt_length_of_mem hcv
            have hget : C[C.idxOf (c ⟨u₀, Graph.mem_distinctVertices.mp hu_vs⟩)]'hu_lt =
                C[C.idxOf (c ⟨v₀, Graph.mem_distinctVertices.mp hv_vs⟩)]'hv_lt := by
              congr 1
            rw [List.getElem_idxOf hu_lt, List.getElem_idxOf hv_lt] at hget
            exact hcne hget
          · obtain ⟨v₀, hv₀, h'⟩ := List.mem_flatMap.mp h2
            obtain ⟨j, hj, heq⟩ := List.mem_map.mp h'
            simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
              decide_eq_false_iff_not] at hj
            obtain ⟨ha, hb⟩ := Prod.mk.inj heq
            have ha' : a = ⟨lcOrigVert v₀, ha ▸ a.2⟩ := Subtype.ext ha.symm
            have hb' : b = ⟨lcPathVert v₀ j j, hb ▸ b.2⟩ := Subtype.ext hb.symm
            intro hfeq
            have hval := congrArg Fin.val hfeq
            rw [ha', hb', hf_orig v₀ hv₀, hf_path v₀ j j hj.1] at hval
            have hcv : c ⟨v₀, Graph.mem_distinctVertices.mp hv₀⟩ ∈ C :=
              (mem_allDistinctColors x _).mpr ⟨v₀, hv₀, hcL _⟩
            have hv_lt := List.idxOf_lt_length_of_mem hcv
            have hget : C.getD j 0 = c ⟨v₀, Graph.mem_distinctVertices.mp hv₀⟩ := by
              rw [List.getD_eq_getElem _ _ hj.1]
              have : C[j]'hj.1 = C[C.idxOf (c ⟨v₀, Graph.mem_distinctVertices.mp hv₀⟩)]'hv_lt := by
                congr 1; exact hval.symm
              rw [this, List.getElem_idxOf hv_lt]
            exact hj.2 (hget ▸ hcL _)
        rcases hor with h | h
        · exact hstep u w hne h
        · exact (hstep w u hne.symm h).symm
      · obtain ⟨v₀, _, j, _, _, i, hi, hu, hw⟩ := (harc_mem u.1 w.1).mp ((hM_arc u w).mp hA)
        have hu' : u = ⟨lcPathVert v₀ j i, hu ▸ u.2⟩ := Subtype.ext hu
        have hw' : w = ⟨lcPathVert v₀ j (i + 1), hw ▸ w.2⟩ := Subtype.ext hw
        rw [Fin.lt_def, hu', hw', hf_path v₀ j i (by omega), hf_path v₀ j (i + 1) hi]
        omega
    · rintro ⟨c⟩
      have hpath_col : ∀ (v j i : ℕ) (hv : v ∈ vs) (hj : j < ℓ)
          (hforb : C.getD j 0 ∉ x.colorListOf v) (hi : i < ℓ),
          (c.color ⟨lcPathVert v j i, (hmem_path v j i).mpr ⟨hv, hj, hforb, hi⟩⟩).1 = i := by
        intro v j i hv hj hforb hi
        have hwalk : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < ℓ),
            ∃ p : G'.toMixedGraph.DirWalk
              ⟨lcPathVert v j a, (hmem_path v j a).mpr ⟨hv, hj, hforb, by omega⟩⟩
              ⟨lcPathVert v j b, (hmem_path v j b).mpr ⟨hv, hj, hforb, hb⟩⟩,
              p.length = b - a := by
          intro a b ha hb
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
          induction d with
          | zero => exact ⟨.nil, by simp⟩
          | succ d ih =>
            obtain ⟨p, hp⟩ := ih (by omega) (by omega)
            have hstep : G'.toMixedGraph.Arc
                ⟨lcPathVert v j (a + d), (hmem_path v j (a + d)).mpr ⟨hv, hj, hforb, by omega⟩⟩
                ⟨lcPathVert v j (a + d + 1), (hmem_path v j (a + d + 1)).mpr
                  ⟨hv, hj, hforb, hb⟩⟩ :=
              (hM_arc _ _).mpr ((harc_mem _ _).mpr ⟨v, hv, j, hj, hforb, a + d, hb, rfl, rfl⟩)
            exact ⟨p.append (.cons hstep .nil), by
              rw [MixedGraph.DirWalk.length_append, hp]; simp⟩
        obtain ⟨p₁, hp₁⟩ := hwalk 0 i (Nat.zero_le i) hi
        obtain ⟨p₂, hp₂⟩ := hwalk i (ℓ - 1) (by omega) (by omega)
        have h1 := c.color_add_length_le p₁
        have h2 := c.color_add_length_le p₂
        rw [hp₁] at h1; rw [hp₂] at h2
        have hlt_end : (c.color ⟨lcPathVert v j (ℓ - 1),
            (hmem_path v j (ℓ - 1)).mpr ⟨hv, hj, hforb, by omega⟩⟩).1 < ℓ := (c.color _).2
        omega
      let col : {v // v ∈ x.graph.vertices} → ℕ := fun v ↦
        C.getD (c.color ⟨lcOrigVert v.1, (hmem_orig v.1).mpr
          (Graph.mem_distinctVertices.mpr v.2)⟩).1 0
      refine ⟨col, fun v ↦ ?_, fun u w hadj ↦ ?_⟩
      · set j := (c.color ⟨lcOrigVert v.1, (hmem_orig v.1).mpr
          (Graph.mem_distinctVertices.mpr v.2)⟩).1
        have hj : j < ℓ := (c.color _).2
        by_contra hnot
        have hm_p : lcPathVert v.1 j j ∈ G'.vertices :=
          (hmem_path v.1 j j).mpr ⟨Graph.mem_distinctVertices.mpr v.2, hj, hnot, hj⟩
        have hE : G'.toMixedGraph.Edge
            ⟨lcOrigVert v.1, (hmem_orig v.1).mpr (Graph.mem_distinctVertices.mpr v.2)⟩
            ⟨lcPathVert v.1 j j, hm_p⟩ := by
          refine (hM_edge _ _).mpr ⟨lcOrigVert_ne_lcPathVert _ _ _ _, Or.inl ?_⟩
          refine List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨v.1, Graph.mem_distinctVertices.mpr v.2, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩)
          simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact ⟨hj, hnot⟩
        have hne := c.valid_edge hE
        have hp_c := hpath_col v.1 j j (Graph.mem_distinctVertices.mpr v.2) hj hnot hj
        exact hne (Fin.ext hp_c.symm)
      · rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
        have hE : G'.toMixedGraph.Edge
            ⟨lcOrigVert u.1, (hmem_orig u.1).mpr (Graph.mem_distinctVertices.mpr u.2)⟩
            ⟨lcOrigVert w.1, (hmem_orig w.1).mpr (Graph.mem_distinctVertices.mpr w.2)⟩ := by
          refine (hM_edge _ _).mpr ⟨fun h ↦ hadj.1 (lcOrigVert_injective h), ?_⟩
          rcases hadj.2 with h1 | h2
          · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨(u.1, w.1), h1, rfl⟩))
          · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(w.1, u.1), h2, rfl⟩))
        have hne_fin := c.valid_edge hE
        have hne_val : (c.color ⟨lcOrigVert u.1, _⟩).1 ≠ (c.color ⟨lcOrigVert w.1, _⟩).1 :=
          Fin.val_ne_of_ne hne_fin
        have hu_lt := (c.color ⟨lcOrigVert u.1,
          (hmem_orig u.1).mpr (Graph.mem_distinctVertices.mpr u.2)⟩).2
        have hw_lt := (c.color ⟨lcOrigVert w.1,
          (hmem_orig w.1).mpr (Graph.mem_distinctVertices.mpr w.2)⟩).2
        dsimp only [col]
        rw [List.getD_eq_getElem _ _ hu_lt, List.getD_eq_getElem _ _ hw_lt]
        intro heq
        exact hne_val ((List.Nodup.getElem_inj_iff (nodup_allDistinctColors x)).mp heq)

/-- Feedback vertex set bound for `listColoringToMixedColoring` (`paper.tex:1380`): adding
pendant directed paths creates no cycles, so `fvs(G') ≤ fvs(G)`. -/
private theorem fvsInstParam_listColoringToMixedColoring_le (x : ListColoringInstance) :
    fvsInstParam (listColoringToMixedColoring x) ≤ fvsListParam x := by
  classical
  by_cases hℓ : (allDistinctColors x).length = 0
  · by_cases hvs : x.graph.distinctVertices.isEmpty = true
    · have hout := listColoringToMixedColoring_eq_of_zero_empty hℓ hvs
      rw [hout, fvsInstParam_eq, fvsListParam_eq, MixedGraph.feedbackVertexNum_eq_underlying]
      have hfvs : (⟨[], [],
        []⟩ : MixedGraphInstance).toMixedGraph.underlyingGraph.IsFeedbackVertexSet
          ∅ := SimpleGraph.isFeedbackVertexSet_iff.mpr fun u _ _ ↦ (List.not_mem_nil u.1.2).elim
      have hle := hfvs.feedbackVertexNum_le
      rw [Set.encard_empty] at hle
      exact (ENat.toNat_le_of_le_natCast hle).trans (Nat.zero_le _)
    · have hvs_f : x.graph.distinctVertices.isEmpty = false := Bool.eq_false_iff.mpr hvs
      have hout := listColoringToMixedColoring_eq_of_zero_nonempty hℓ hvs_f
      rw [hout, fvsInstParam_eq, fvsListParam_eq, MixedGraph.feedbackVertexNum_eq_underlying]
      have hfvs :
          (⟨[0], [], []⟩ : MixedGraphInstance).toMixedGraph.underlyingGraph.IsFeedbackVertexSet
            ∅ := SimpleGraph.isFeedbackVertexSet_iff.mpr fun u p hp ↦ by
        cases p with
        | nil => exact hp.ne_nil rfl
        | @cons _ b _ hab _ =>
          have hsub : u = b := Subtype.ext (Subtype.ext (by
            have h1 := List.mem_singleton.mp u.1.2
            have h2 := List.mem_singleton.mp b.1.2
            exact h1.trans h2.symm))
          exact hab.ne hsub
      have hle := hfvs.feedbackVertexNum_le
      rw [Set.encard_empty] at hle
      exact (ENat.toNat_le_of_le_natCast hle).trans (Nat.zero_le _)
  · set vs := x.graph.distinctVertices
    set C := allDistinctColors x
    set ℓ := C.length
    set G' : MixedGraphInstance := lcGadgetGraph x
    rw [listColoringToMixedColoring_eq_of_pos hℓ, fvsInstParam_eq, fvsListParam_eq,
      MixedGraph.feedbackVertexNum_eq_underlying]
    obtain ⟨S, hS_enc, hS_fvs⟩ := x.graph.induced.feedbackVertexNum_exists
    have hS_acyc : (x.graph.induced.induce Sᶜ).IsAcyclic :=
      SimpleGraph.isFeedbackVertexSet_iff.mp hS_fvs
    let S' : Set {z // z ∈ G'.vertices} :=
      {z | ∃ v : {u // u ∈ x.graph.vertices}, v ∈ S ∧ z.1 = lcOrigVert v.1}
    let depth : ℕ → ℕ := fun n ↦
      if n % 2 = 0 then 0
      else
        let p := Nat.unpair (n / 2)
        let j := (Nat.unpair p.1).2
        let i := p.2
        (if j ≤ i then i - j else j - i) + 1
    have hdepth_even : ∀ n, n % 2 = 0 → depth n = 0 := fun n h ↦ by simp [depth, h]
    have hdepth_path : ∀ v j i,
        depth (lcPathVert v j i) = (if j ≤ i then i - j else j - i) + 1 := fun v j i ↦ by
      have hm : lcPathVert v j i % 2 ≠ 0 := by unfold lcPathVert; omega
      have hd : lcPathVert v j i / 2 = Nat.pair (Nat.pair v j) i := by unfold lcPathVert; omega
      simp [depth, hm, hd, Nat.unpair_pair]
    have hv_cases : ∀ z ∈ G'.vertices,
        (∃ v ∈ vs, z = lcOrigVert v) ∨
        (∃ v ∈ vs, ∃ j < ℓ, ∃ i < ℓ, z = lcPathVert v j i) := by
      intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
        exact Or.inl ⟨v, hv, rfl⟩
      · obtain ⟨v, hv, h'⟩ := List.mem_flatMap.mp h2
        obtain ⟨j, hj, h''⟩ := List.mem_flatMap.mp h'
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h''
        simp only [List.mem_filter, List.mem_range] at hj
        exact Or.inr ⟨v, hv, j, hj.1, i, List.mem_range.mp hi, rfl⟩
    have hadj_cases : ∀ (a b : {z // z ∈ G'.vertices}),
        G'.toMixedGraph.underlyingGraph.Adj a b →
        (∃ u v, a.1 = lcOrigVert u ∧ b.1 = lcOrigVert v ∧ x.graph.toSimpleGraph.Adj u v) ∨
        (∃ v j, (a.1 = lcOrigVert v ∧ b.1 = lcPathVert v j j) ∨
                (b.1 = lcOrigVert v ∧ a.1 = lcPathVert v j j)) ∨
        (∃ v j i, (a.1 = lcPathVert v j i ∧ b.1 = lcPathVert v j (i + 1)) ∨
                  (b.1 = lcPathVert v j i ∧ a.1 = lcPathVert v j (i + 1))) := by
      intro a b hab
      rw [MixedGraph.underlyingGraph_adj, MixedGraphInstance.toMixedGraph_edge_iff,
        MixedGraphInstance.toMixedGraph_arc_iff, MixedGraphInstance.toMixedGraph_arc_iff] at hab
      rcases hab with ⟨hne, hor, _, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
      · have hne' : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hne
        rcases hor with h | h <;> rcases List.mem_append.mp h with h1 | h2
        · obtain ⟨⟨u, v⟩, he, heq⟩ := List.mem_map.mp h1
          obtain ⟨ha1, hb1⟩ := Prod.mk.inj heq
          left; exact ⟨u, v, ha1.symm, hb1.symm, Graph.toSimpleGraph_adj.mpr
            ⟨fun heq' ↦ hne' (by rw [← ha1, ← hb1, heq']), Or.inl he⟩⟩
        · obtain ⟨v, _, h'⟩ := List.mem_flatMap.mp h2
          obtain ⟨j, _, heq⟩ := List.mem_map.mp h'
          obtain ⟨ha1, hb1⟩ := Prod.mk.inj heq
          right; left; exact ⟨v, j, Or.inl ⟨ha1.symm, hb1.symm⟩⟩
        · obtain ⟨⟨u, v⟩, he, heq⟩ := List.mem_map.mp h1
          obtain ⟨hb1, ha1⟩ := Prod.mk.inj heq
          left; exact ⟨v, u, ha1.symm, hb1.symm, Graph.toSimpleGraph_adj.mpr
            ⟨fun heq' ↦ hne' (by rw [← ha1, ← hb1, heq']), Or.inr he⟩⟩
        · obtain ⟨v, _, h'⟩ := List.mem_flatMap.mp h2
          obtain ⟨j, _, heq⟩ := List.mem_map.mp h'
          obtain ⟨hb1, ha1⟩ := Prod.mk.inj heq
          right; left; exact ⟨v, j, Or.inr ⟨hb1.symm, ha1.symm⟩⟩
      · obtain ⟨v, _, h'⟩ := List.mem_flatMap.mp ha
        obtain ⟨j, _, h''⟩ := List.mem_flatMap.mp h'
        obtain ⟨i, _, heq⟩ := List.mem_map.mp h''
        obtain ⟨ha1, hb1⟩ := Prod.mk.inj heq
        right; right; exact ⟨v, j, i, Or.inl ⟨ha1.symm, hb1.symm⟩⟩
      · obtain ⟨v, _, h'⟩ := List.mem_flatMap.mp ha
        obtain ⟨j, _, h''⟩ := List.mem_flatMap.mp h'
        obtain ⟨i, _, heq⟩ := List.mem_map.mp h''
        obtain ⟨hb1, ha1⟩ := Prod.mk.inj heq
        right; right; exact ⟨v, j, i, Or.inr ⟨hb1.symm, ha1.symm⟩⟩
    have huniq_parent : ∀ (a b c : {z // z ∈ G'.vertices}),
        0 < depth a.1 →
        G'.toMixedGraph.underlyingGraph.Adj a b → depth b.1 ≤ depth a.1 →
        G'.toMixedGraph.underlyingGraph.Adj a c → depth c.1 ≤ depth a.1 → b = c := by
      intro a b c hda hab hdb hac hdc
      rcases hv_cases a.1 a.2 with ⟨v, _, ha⟩ | ⟨v, _, j, _, i, _, ha⟩
      · rw [ha, hdepth_even _ (by unfold lcOrigVert; omega)] at hda; omega
      · have hstep_parent : ∀ y : {z // z ∈ G'.vertices},
            G'.toMixedGraph.underlyingGraph.Adj a y → depth y.1 ≤ depth a.1 →
            y.1 = if i = j then lcOrigVert v
                  else if j < i then lcPathVert v j (i - 1)
                  else lcPathVert v j (i + 1) := by
          intro y hay hdy
          rw [ha, hdepth_path] at hdy
          rcases hadj_cases a y hay with ⟨_, _, ha', _, _⟩ | ⟨v', j', h | h⟩ | ⟨v', j', i', h | h⟩
          · exact (lcOrigVert_ne_lcPathVert _ _ _ _ (ha'.symm.trans ha)).elim
          · exact (lcOrigVert_ne_lcPathVert _ _ _ _ (h.1.symm.trans ha)).elim
          · obtain ⟨rfl, rfl, rfl⟩ := lcPathVert_injective (ha.symm.trans h.2)
            simp [h.1]
          · obtain ⟨rfl, rfl, rfl⟩ := lcPathVert_injective (ha.symm.trans h.1)
            rw [h.2, hdepth_path] at hdy
            split_ifs at hdy <;> split_ifs <;> omega
          · obtain ⟨rfl, rfl, heq⟩ := lcPathVert_injective (ha.symm.trans h.2)
            rw [h.1, hdepth_path] at hdy
            split_ifs at hdy <;> split_ifs
            all_goals first | omega | exact h.1.trans (congrArg (lcPathVert v j) (by omega))
        exact Subtype.ext ((hstep_parent b hab hdb).trans (hstep_parent c hac hdc).symm)
    have hS'_fvs : G'.toMixedGraph.underlyingGraph.IsFeedbackVertexSet S' := by
      rw [SimpleGraph.isFeedbackVertexSet_iff]
      intro u p hp
      let H := G'.toMixedGraph.underlyingGraph.induce S'ᶜ
      let supp : Finset {z : {w // w ∈ G'.vertices} // z ∈ S'ᶜ} := p.support.toFinset
      have hne : supp.Nonempty := ⟨u, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
      obtain ⟨v₀, hv₀S, hv₀max⟩ := supp.exists_max_image (fun z ↦ depth z.1.1) hne
      have hv₀_mem : v₀ ∈ p.support := List.mem_toFinset.mp hv₀S
      by_cases hdx : 0 < depth v₀.1.1
      · have hq_cyc : (p.rotate v₀ hv₀_mem).IsCycle :=
          (SimpleGraph.Walk.isCycle_rotate hv₀_mem).mpr hp
        have hq_sub : ∀ z ∈ (p.rotate v₀ hv₀_mem).support, z ∈ p.support := fun z hz ↦ by
          have h1 : z ∈ (p.rotate v₀ hv₀_mem).toSubgraph.verts :=
            (p.rotate v₀ hv₀_mem).mem_verts_toSubgraph.mpr hz
          rw [SimpleGraph.Walk.toSubgraph_rotate p hv₀_mem] at h1
          exact p.mem_verts_toSubgraph.mp h1
        generalize p.rotate v₀ hv₀_mem = q at hq_cyc hq_sub
        cases q with
        | nil => exact hq_cyc.ne_nil rfl
        | @cons _ b _ hxb q1 =>
          cases hrev : q1.reverse with
          | nil => exact H.loopless.irrefl v₀ hxb
          | @cons _ c _ hxc q2 =>
            have hb_mem : b ∈ p.support := hq_sub b (by simp)
            have hc_mem : c ∈ p.support := by
              have h1 : c ∈ q1.reverse.support := by rw [hrev]; simp
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
              exact hq_sub c (List.mem_cons_of_mem _ h1)
            have hbc : b = c := Subtype.ext (huniq_parent v₀.1 b.1 c.1 hdx hxb
              (hv₀max b (List.mem_toFinset.mpr hb_mem)) hxc
              (hv₀max c (List.mem_toFinset.mpr hc_mem)))
            have hedg_last : s(c, v₀) ∈ q1.edges := by
              have h1 : s(v₀, c) ∈ q1.reverse.edges := by rw [hrev]; simp
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
              rwa [Sym2.eq_swap]
            have hnd_e := hq_cyc.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
            rw [← hbc, Sym2.eq_swap] at hedg_last
            exact hnd_e.1 hedg_last
      · have hall_even : ∀ z ∈ p.support, z.1.1 % 2 = 0 := fun z hz ↦ by
          have hle := hv₀max z (List.mem_toFinset.mpr hz)
          have hd0 : depth z.1.1 = 0 := by omega
          by_contra hodd
          rcases hv_cases z.1.1 z.1.2 with ⟨v, _, hv⟩ | ⟨v, _, j, _, i, _, hv⟩
          · rw [hv] at hodd; unfold lcOrigVert at hodd; omega
          · rw [hv, hdepth_path] at hd0; omega
        have hdown : ∀ {a b : {z : {w // w ∈ G'.vertices} // z ∈ S'ᶜ}}
            (w : H.Walk a b) (hw : ∀ z ∈ w.support, z.1.1 % 2 = 0),
            ∃ (a' b' : {v : {u // u ∈ x.graph.vertices} // v ∈ Sᶜ})
              (w' : (x.graph.induced.induce Sᶜ).Walk a' b'),
              a.1.1 = lcOrigVert a'.1.1 ∧ b.1.1 = lcOrigVert b'.1.1 ∧
              w'.support.map (fun z ↦ lcOrigVert z.1.1) = w.support.map (fun z ↦ z.1.1) ∧
              w'.edges.map (Sym2.map fun z ↦ lcOrigVert z.1.1) =
                w.edges.map (Sym2.map fun z ↦ z.1.1) ∧
              w'.length = w.length := by
          intro a b w hw
          induction w with
          | @nil a =>
            rcases hv_cases a.1.1 a.1.2 with ⟨v, hv, ha⟩ | ⟨v, _, j, _, i, _, ha⟩
            · have hv_in : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
              have hv_notS : (⟨v, hv_in⟩ : {u // u ∈ x.graph.vertices}) ∉ S := fun hS' ↦
                a.2 ⟨⟨v, hv_in⟩, hS', ha⟩
              exact ⟨⟨⟨v, hv_in⟩, hv_notS⟩, ⟨⟨v, hv_in⟩, hv_notS⟩, .nil, ha, ha,
                by simp [ha], rfl, rfl⟩
            · have := hw a (by simp); rw [ha] at this; unfold lcPathVert at this; omega
          | @cons a b c hab w1 ih =>
            obtain ⟨b', c', w1', hb', hc', hsupp', hedges', hlen'⟩ :=
              ih (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz))
            rcases hadj_cases a.1 b.1 hab with ⟨u₀, v₁, ha1, hb1, hadj⟩ | ⟨_, _, h | h⟩ |
                ⟨_, _, _, h | h⟩
            · have hv_eq : v₁ = b'.1.1 := lcOrigVert_injective (hb1.symm.trans hb')
              subst hv_eq
              have hu_vs : u₀ ∈ vs := by
                rcases hv_cases a.1.1 a.1.2 with ⟨v', hv', ha'⟩ | ⟨_, _, _, _, _, _, ha'⟩
                · exact lcOrigVert_injective (ha1.symm.trans ha') ▸ hv'
                · exact (lcOrigVert_ne_lcPathVert _ _ _ _ (ha1.symm.trans ha')).elim
              have hu_in : u₀ ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hu_vs
              have hu_notS : (⟨u₀, hu_in⟩ : {u // u ∈ x.graph.vertices}) ∉ S := fun hS' ↦
                a.2 ⟨⟨u₀, hu_in⟩, hS', ha1⟩
              have hadj' : (x.graph.induced.induce Sᶜ).Adj ⟨⟨u₀, hu_in⟩, hu_notS⟩ b' := hadj
              refine ⟨⟨⟨u₀, hu_in⟩, hu_notS⟩, c', .cons hadj' w1', ha1, hc', ?_, ?_, ?_⟩
              · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
                  List.map_cons, List.map_cons, ha1, hsupp']
              · simp [ha1, hb', hedges']
              · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hlen']
            · have := hw b (by simp); rw [h.2] at this; unfold lcPathVert at this; omega
            · have := hw a (by simp); rw [h.2] at this; unfold lcPathVert at this; omega
            · have := hw a (by simp); rw [h.1] at this; unfold lcPathVert at this; omega
            · have := hw b (by simp); rw [h.1] at this; unfold lcPathVert at this; omega
        obtain ⟨u', u'', p', hu', hu'', hsupp', hedges', hlen'⟩ := hdown p hall_even
        have heq_u : u' = u'' :=
          Subtype.ext (Subtype.ext (lcOrigVert_injective (hu'.symm.trans hu'')))
        subst heq_u
        have hp'_cyc : p'.IsCycle := by
          refine SimpleGraph.Walk.IsCycle.mk ⟨⟨?_⟩, ?_⟩ ?_
          · have hp_end : (p.edges.map (Sym2.map fun z ↦ z.1.1)).Nodup :=
              hp.edges_nodup.map (Sym2.map.injective fun a b h ↦ Subtype.ext (Subtype.ext h))
            rw [← hedges'] at hp_end
            exact List.Nodup.of_map _ hp_end
          · intro hnil
            rw [hnil, SimpleGraph.Walk.length_nil] at hlen'
            exact hp.ne_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hlen'.symm).eq_nil
          · have hmap_tail : p'.support.tail.map (fun z ↦ lcOrigVert z.1.1) =
                p.support.tail.map (fun z ↦ z.1.1) := by
              have h := congrArg List.tail hsupp'
              simpa only [List.map_tail] using h
            have hp_nd : (p.support.tail.map (fun z ↦ z.1.1)).Nodup :=
              hp.support_nodup.map (fun a b h ↦ Subtype.ext (Subtype.ext h))
            rw [← hmap_tail] at hp_nd
            exact List.Nodup.of_map _ hp_nd
        exact hS_acyc p' hp'_cyc
    have hcard : S'.encard ≤ S.encard := by
      let f : {v : {u // u ∈ x.graph.vertices} // v ∈ S} → {z // z ∈ G'.vertices} := fun v ↦
        ⟨lcOrigVert v.1.1, List.mem_append_left _
          (List.mem_map.mpr ⟨v.1.1, Graph.mem_distinctVertices.mpr v.1.2, rfl⟩)⟩
      have hsub : S' ⊆ f '' Set.univ := fun z ⟨v, hvS, hz⟩ ↦
        ⟨⟨v, hvS⟩, trivial, Subtype.ext hz.symm⟩
      calc S'.encard ≤ (f '' Set.univ).encard := Set.encard_le_encard hsub
        _ ≤ (Set.univ : Set {v : {u // u ∈ x.graph.vertices} // v ∈ S}).encard :=
            Set.encard_image_le f Set.univ
        _ = S.encard := by rw [Set.encard_univ, ENat.card_coe_set_eq]
    have hle := hS'_fvs.feedbackVertexNum_le.trans (hcard.trans (by rw [hS_enc]))
    exact ENat.toNat_le_toNat hle SimpleGraph.feedbackVertexNum_ne_top_of_finite

/-- Pathwidth bound for `listColoringToMixedColoring` (`paper.tex:1382–1387`): inserting a path
decomposition of each pendant path `P^{v, j}` inside a bag containing `v` increases the pathwidth
by at most `2`. -/
private theorem pwInstParam_listColoringToMixedColoring_le (x : ListColoringInstance) :
    pwInstParam (listColoringToMixedColoring x) ≤ pwListParam x + 2 := by
  classical
  by_cases hℓ : (allDistinctColors x).length = 0
  · by_cases hvs : x.graph.distinctVertices.isEmpty = true
    · have hout := listColoringToMixedColoring_eq_of_zero_empty hℓ hvs
      rw [hout, pwInstParam_eq, pwListParam_eq, MixedGraph.pathwidth_eq_underlying]
      refine SimpleGraph.pathwidth_le_iff.mpr ⟨1, fun _ ↦ ∅,
        ⟨Nat.one_pos, by ext v; exact (List.not_mem_nil v.2).elim,
          fun u _ _ ↦ (List.not_mem_nil u.2).elim,
          fun _ _ _ _ _ _ h ↦ h.1⟩, fun _ ↦ ⟨Set.finite_empty, by simp⟩⟩
    · have hvs_f : x.graph.distinctVertices.isEmpty = false := Bool.eq_false_iff.mpr hvs
      have hout := listColoringToMixedColoring_eq_of_zero_nonempty hℓ hvs_f
      rw [hout, pwInstParam_eq, pwListParam_eq, MixedGraph.pathwidth_eq_underlying]
      refine SimpleGraph.pathwidth_le_iff.mpr ⟨1, fun _ ↦ Set.univ,
        ⟨Nat.one_pos, by
          ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨0, trivial⟩,
          fun _ _ _ ↦ ⟨0, trivial, trivial⟩, fun _ _ _ _ _ _ _ ↦ trivial⟩,
        fun _ ↦ ⟨Set.toFinite _, by
          have hcard : (Set.univ : Set {v : ℕ // v ∈ ([0] : List ℕ)}).ncard = 1 := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card]
            have heq : {v : ℕ // v ∈ ([0] : List ℕ)} ≃ Unit :=
              { toFun := fun _ ↦ ()
                invFun := fun _ ↦ ⟨0, by simp⟩
                left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (List.mem_singleton.mp hv).symm
                right_inv := fun () ↦ rfl }
            rw [Fintype.card_congr heq]; rfl
          change (Set.univ : Set {v : ℕ // v ∈ ([0] : List ℕ)}).ncard ≤ _
          omega⟩⟩
  · set vs := x.graph.distinctVertices
    set C := allDistinctColors x
    set ℓ := C.length
    have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    set G' : MixedGraphInstance := lcGadgetGraph x
    rw [listColoringToMixedColoring_eq_of_pos hℓ, pwInstParam_eq, pwListParam_eq,
      MixedGraph.pathwidth_eq_underlying]
    set w := x.graph.induced.pathwidth
    obtain ⟨m, X, ⟨hm_pos, hX_cov, hX_edge, hX_run⟩, hX_bags⟩ :=
      SimpleGraph.pathwidth_le_iff.mp (le_refl w)
    have hhost_ex : ∀ v : {u // u ∈ x.graph.vertices}, ∃ t : Fin m, v ∈ X t := fun v ↦ by
      have : v ∈ ⋃ t, X t := by rw [hX_cov]; trivial
      exact Set.mem_iUnion.mp this
    choose host hhost using hhost_ex
    let liftBag : Set {u // u ∈ x.graph.vertices} → Set {z // z ∈ G'.vertices} := fun B ↦
      {z | ∃ v ∈ B, z.1 = lcOrigVert v.1}
    have hlift_ncard : ∀ B : Set {u // u ∈ x.graph.vertices}, (liftBag B).ncard ≤ B.ncard := by
      intro B
      let g : {u // u ∈ x.graph.vertices} → {z // z ∈ G'.vertices} := fun v ↦
        ⟨lcOrigVert v.1, List.mem_append_left _ (List.mem_map.mpr
          ⟨v.1, Graph.mem_distinctVertices.mpr v.2, rfl⟩)⟩
      have heq : liftBag B = g '' B := by
        ext z; constructor
        · rintro ⟨v, hvB, hz⟩; exact ⟨v, hvB, Subtype.ext hz.symm⟩
        · rintro ⟨v, hvB, rfl⟩; exact ⟨v, hvB, rfl⟩
      rw [heq]
      exact Set.ncard_image_le (Set.toFinite B)
    let pendantsAt (t : Fin m) : List (ℕ × ℕ) :=
      vs.flatMap fun v ↦
        if hv : v ∈ x.graph.vertices then
          if host ⟨v, hv⟩ = t then
            ((List.range ℓ).filter fun j ↦ !(decide (C.getD j 0 ∈ x.colorListOf v))).map
              fun j ↦ (v, j)
          else []
        else []
    let segSet (v j i : ℕ) : Set {z // z ∈ G'.vertices} :=
      {z | z.1 = lcPathVert v j i ∨ (i + 1 < ℓ ∧ z.1 = lcPathVert v j (i + 1))}
    have hseg_ncard : ∀ v j i, (segSet v j i).ncard ≤ 2 := by
      intro v j i
      let S₁ : Set {z // z ∈ G'.vertices} := {z | z.1 = lcPathVert v j i}
      let S₂ : Set {z // z ∈ G'.vertices} := {z | z.1 = lcPathVert v j (i + 1)}
      have hsub : segSet v j i ⊆ S₁ ∪ S₂ := fun z hz ↦ by
        rcases hz with h1 | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have h1 : S₁.ncard ≤ 1 := by
        by_cases hne : S₁.Nonempty
        · obtain ⟨a, ha⟩ := hne
          have hsub1 : S₁ ⊆ {a} := fun b hb ↦ Subtype.ext (hb.trans ha.symm)
          exact (Set.ncard_le_ncard hsub1 (Set.finite_singleton a)).trans (by simp)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le 1
      have h2 : S₂.ncard ≤ 1 := by
        by_cases hne : S₂.Nonempty
        · obtain ⟨a, ha⟩ := hne
          have hsub2 : S₂ ⊆ {a} := fun b hb ↦ Subtype.ext (hb.trans ha.symm)
          exact (Set.ncard_le_ncard hsub2 (Set.finite_singleton a)).trans (by simp)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le 1
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_union_le S₁ S₂).trans (by omega))
    let blockEntries (t : Fin m) : List (Fin m × Option ((ℕ × ℕ) × ℕ)) :=
      (t, none) :: (pendantsAt t).flatMap fun vj ↦
        (List.range ℓ).map fun i ↦ (t, some (vj, i))
    let entries : List (Fin m × Option ((ℕ × ℕ) × ℕ)) :=
      (List.finRange m).flatMap blockEntries
    have hentries_ne : 0 < entries.length := by
      have h0 : (⟨0, hm_pos⟩, none) ∈ entries := by
        simp only [entries, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨⟨0, hm_pos⟩, by simp [blockEntries]⟩
      exact List.length_pos_of_mem h0
    let entryBag : (Fin m × Option ((ℕ × ℕ) × ℕ)) → Set {z // z ∈ G'.vertices} := fun e ↦
      match e.2 with
      | none => liftBag (X e.1)
      | some (vj, i) => liftBag (X e.1) ∪ segSet vj.1 vj.2 i
    let X' : Fin entries.length → Set {z // z ∈ G'.vertices} := fun idx ↦
      entryBag (entries[idx.1]'idx.2)
    have hfst_le : ∀ (a b : Fin entries.length), a ≤ b →
        (entries[a.1]'a.2).1 ≤ (entries[b.1]'b.2).1 := by
      have hpair : (entries.map Prod.fst).Pairwise (· ≤ ·) := by
        have hblk : ∀ t : Fin m, (blockEntries t).map Prod.fst =
            List.replicate (blockEntries t).length t := by
          intro t
          refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          rcases List.mem_cons.mp he with rfl | hrest
          · rfl
          · obtain ⟨vj, _, h'⟩ := List.mem_flatMap.mp hrest
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp h'
            rfl
        have hflat : entries.map Prod.fst =
            (List.finRange m).flatMap fun t ↦ List.replicate (blockEntries t).length t := by
          simp only [entries, List.map_flatMap, hblk]
        rw [hflat, List.pairwise_flatMap]
        refine ⟨fun t _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
        refine List.Pairwise.imp (fun hlt ↦ ?_) (List.pairwise_lt_finRange m)
        intro x hx y hy
        rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
        exact le_of_lt hlt
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h := (List.pairwise_iff_getElem.mp hpair) a.1 b.1
          (by rw [List.length_map]; exact a.2) (by rw [List.length_map]; exact b.2) hlt
        simpa [List.getElem_map] using h
    have hpendants_nodup : ∀ t, (pendantsAt t).Nodup := fun t ↦ by
      refine List.nodup_flatMap.mpr ⟨fun v _ ↦ ?_, ?_⟩
      · split_ifs
        · exact (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2
        · exact List.nodup_nil
        · exact List.nodup_nil
      · refine x.graph.nodup_distinctVertices.imp fun {u v} huv ↦
          List.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        dsimp only at hp1 hp2
        split_ifs at hp1 <;> split_ifs at hp2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
          exact huv (Prod.mk.inj heq).1.symm
        all_goals first | exact (List.not_mem_nil hp1).elim | exact (List.not_mem_nil hp2).elim
    have hpend_at_iff : ∀ t v j, (v, j) ∈ pendantsAt t ↔
        ∃ hv : v ∈ x.graph.vertices, host ⟨v, hv⟩ = t ∧ j < ℓ ∧
          C.getD j 0 ∉ x.colorListOf v := by
      intro t v j
      simp only [pendantsAt, List.mem_flatMap]
      constructor
      · rintro ⟨v', hv', hmem⟩
        split_ifs at hmem with hv ht
        · obtain ⟨j', hj', heq⟩ := List.mem_map.mp hmem
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
            decide_eq_false_iff_not] at hj'
          exact ⟨hv, ht, hj'.1, hj'.2⟩
        · cases hmem
        · cases hmem
      · rintro ⟨hv, ht, hj, hforb⟩
        refine ⟨v, Graph.mem_distinctVertices.mpr hv, ?_⟩
        simp only [hv, ht, ↓reduceDIte, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range,
          Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨j, ⟨hj, hforb⟩, rfl⟩
    have hentries_some_order : ∀ (a b : Fin entries.length) (vj : ℕ × ℕ) (i₁ i₂ : ℕ),
        a < b →
        (entries[a.1]'a.2).2 = some (vj, i₁) →
        (entries[b.1]'b.2).2 = some (vj, i₂) → i₁ < i₂ := by
      have hpw : ∀ (vj : ℕ × ℕ),
          entries.Pairwise fun e₁ e₂ ↦
            ∀ i₁ i₂, e₁.2 = some (vj, i₁) → e₂.2 = some (vj, i₂) → i₁ < i₂ := by
        intro ⟨v, j⟩
        rw [List.pairwise_flatMap]
        refine ⟨fun t _ ↦ ?_, ?_⟩
        · simp only [blockEntries, List.pairwise_cons]
          refine ⟨by simp, ?_⟩
          rw [List.pairwise_flatMap]
          refine ⟨fun vj' _ ↦ ?_, ?_⟩
          · rw [List.pairwise_map]
            refine List.Pairwise.imp (fun hlt i₁ i₂ h1 h2 ↦ ?_) List.pairwise_lt_range
            have h1' := Option.some.inj h1; have h2' := Option.some.inj h2
            rw [← (Prod.mk.inj h1').2, ← (Prod.mk.inj h2').2]; exact hlt
          · refine (hpendants_nodup t).imp fun {vj₁ vj₂} hne ↦ ?_
            intro e₁ he₁ e₂ he₂ i₁ i₂ h1 h2
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₁
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₂
            have h1' := (Prod.mk.inj (Option.some.inj h1)).1
            have h2' := (Prod.mk.inj (Option.some.inj h2)).1
            exact (hne (h1'.trans h2'.symm)).elim
        · refine (List.pairwise_lt_finRange m).imp fun {t₁ t₂} hlt ↦ ?_
          intro e₁ he₁ e₂ he₂ i₁ i₂ h1 h2
          rcases List.mem_cons.mp he₁ with rfl | he₁'
          · cases h1
          rcases List.mem_cons.mp he₂ with rfl | he₂'
          · cases h2
          obtain ⟨vj₁, hvj₁, h'₁⟩ := List.mem_flatMap.mp he₁'
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'₁
          obtain ⟨vj₂, hvj₂, h'₂⟩ := List.mem_flatMap.mp he₂'
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'₂
          have h1' : vj₁ = (v, j) := (Prod.mk.inj (Option.some.inj h1)).1
          have h2' : vj₂ = (v, j) := (Prod.mk.inj (Option.some.inj h2)).1
          subst h1'; subst h2'
          obtain ⟨_, ht₁, _, _⟩ := (hpend_at_iff t₁ v j).mp hvj₁
          obtain ⟨_, ht₂, _, _⟩ := (hpend_at_iff t₂ v j).mp hvj₂
          exact (ne_of_lt hlt (ht₁.symm.trans ht₂)).elim
      intro a b vj i₁ i₂ hlt h1 h2
      exact (List.pairwise_iff_getElem.mp (hpw vj)) a.1 b.1 a.2 b.2 hlt i₁ i₂ h1 h2
    have hentries_adj_of_succ : ∀ (a b : Fin entries.length) (vj : ℕ × ℕ) (i : ℕ),
        a < b →
        (entries[a.1]'a.2).2 = some (vj, i) →
        (entries[b.1]'b.2).2 = some (vj, i + 1) → b.1 = a.1 + 1 := by
      intro a b vj i hab ha hb
      have hmem_a : entries[a.1]'a.2 ∈ entries := List.getElem_mem a.2
      obtain ⟨t, _, ht_blk⟩ := List.mem_flatMap.mp hmem_a
      have hcont : ∀ (L : List (Fin m × Option ((ℕ × ℕ) × ℕ))),
          (∀ x y, x < y → (hx : x < L.length) → (hy : y < L.length) →
            (L[x]'hx).2 = some (vj, i) → (L[y]'hy).2 = some (vj, i + 1) → y = x + 1) →
          ∀ (p q : List (Fin m × Option ((ℕ × ℕ) × ℕ))),
            (∀ e ∈ p, e.2 ≠ some (vj, i) ∧ e.2 ≠ some (vj, i + 1)) →
            (∀ e ∈ q, e.2 ≠ some (vj, i) ∧ e.2 ≠ some (vj, i + 1)) →
            ∀ x y, x < y → (hx : x < (p ++ L ++ q).length) → (hy : y < (p ++ L ++ q).length) →
              ((p ++ L ++ q)[x]'hx).2 = some (vj, i) →
              ((p ++ L ++ q)[y]'hy).2 = some (vj, i + 1) → y = x + 1 := by
        intro L hL p q hp hq x y hxy hx hy h1 h2
        have hx_ge : p.length ≤ x := by
          by_contra hlt; push Not at hlt
          have h1' : x < (p ++ L).length := by simp; omega
          have hget : (p ++ L ++ q)[x]'hx = p[x]'hlt := by
            rw [List.getElem_append_left h1', List.getElem_append_left hlt]
          exact (hp _ (List.getElem_mem hlt)).1 (hget ▸ h1)
        have hy_ge : p.length ≤ y := by omega
        have hx_lt : x < p.length + L.length := by
          by_contra hge; push Not at hge
          have hget : (p ++ L ++ q)[x]'hx = q[x - (p ++ L).length]'(by simp at hx ⊢; omega) := by
            rw [List.getElem_append_right (by simp; omega)]
          exact (hq _ (List.getElem_mem _)).1 (hget ▸ h1)
        have hy_lt : y < p.length + L.length := by
          by_contra hge; push Not at hge
          have hget : (p ++ L ++ q)[y]'hy = q[y - (p ++ L).length]'(by simp at hy ⊢; omega) := by
            rw [List.getElem_append_right (by simp; omega)]
          exact (hq _ (List.getElem_mem _)).2 (hget ▸ h2)
        have hgx : (p ++ L ++ q)[x]'hx = L[x - p.length]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right hx_ge]
        have hgy : (p ++ L ++ q)[y]'hy = L[y - p.length]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right hy_ge]
        have hres := hL (x - p.length) (y - p.length) (by omega) (by omega) (by omega)
          (hgx ▸ h1) (hgy ▸ h2)
        omega
      have ht_mem : vj ∈ pendantsAt t := by
        rcases List.mem_cons.mp ht_blk with heq | hrest
        · rw [heq] at ha; cases ha
        · obtain ⟨vj', hvj', h'⟩ := List.mem_flatMap.mp hrest
          obtain ⟨r, _, heq⟩ := List.mem_map.mp h'
          rw [← heq] at ha
          have hEq := (Prod.mk.inj (Option.some.inj ha)).1
          exact hEq ▸ hvj'
      obtain ⟨l₁, l₂, hfin⟩ := List.append_of_mem (List.mem_finRange t)
      obtain ⟨u₁, u₂, hpend⟩ := List.append_of_mem ht_mem
      have hsplit : entries =
          (l₁.flatMap blockEntries ++ (t, none) :: u₁.flatMap
            (fun vj' ↦ (List.range ℓ).map fun r ↦ (t, some (vj', r)))) ++
          ((List.range ℓ).map fun r ↦ (t, some (vj, r))) ++
          (u₂.flatMap (fun vj' ↦ (List.range ℓ).map fun r ↦ (t, some (vj', r))) ++
            l₂.flatMap blockEntries) := by
        dsimp only [entries]
        rw [hfin, List.flatMap_append, List.flatMap_cons]
        dsimp only [blockEntries]
        rw [hpend, List.flatMap_append, List.flatMap_cons]
        simp only [List.append_assoc, List.cons_append]
      have hnd_fin : (l₁ ++ t :: l₂).Nodup := hfin ▸ List.nodup_finRange m
      have hnd_p : (u₁ ++ vj :: u₂).Nodup := hpend ▸ hpendants_nodup t
      have ht_not_l1 : t ∉ l₁ := fun h ↦ by
        rw [List.nodup_append] at hnd_fin
        exact hnd_fin.2.2 t h t (List.mem_cons_self ..) rfl
      have ht_not_l2 : t ∉ l₂ := fun h ↦ by
        rw [List.nodup_append, List.nodup_cons] at hnd_fin
        exact hnd_fin.2.1.1 h
      have hvj_not_u1 : vj ∉ u₁ := fun h ↦ by
        rw [List.nodup_append] at hnd_p
        exact hnd_p.2.2 vj h vj (List.mem_cons_self ..) rfl
      have hvj_not_u2 : vj ∉ u₂ := fun h ↦ by
        rw [List.nodup_append, List.nodup_cons] at hnd_p
        exact hnd_p.2.1.1 h
      have hdisj_t : ∀ t' ≠ t, ∀ e ∈ blockEntries t', ∀ r, e.2 ≠ some (vj, r) := by
        intro t' ht' e he r hEq
        rcases List.mem_cons.mp he with rfl | hrest
        · cases hEq
        · obtain ⟨vj', hvj', h'⟩ := List.mem_flatMap.mp hrest
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'
          have hveq : vj' = vj := (Prod.mk.inj (Option.some.inj hEq)).1
          rw [hveq] at hvj'
          obtain ⟨_, ht₁, _, _⟩ := (hpend_at_iff t vj.1 vj.2).mp ht_mem
          obtain ⟨_, ht₂, _, _⟩ := (hpend_at_iff t' vj.1 vj.2).mp hvj'
          exact ht' (ht₂.symm.trans ht₁)
      have hmid_ok : ∀ x y, x < y →
          (hx : x < ((List.range ℓ).map fun r ↦ (t, some (vj, r))).length) →
          (hy : y < ((List.range ℓ).map fun r ↦ (t, some (vj, r))).length) →
          (((List.range ℓ).map fun r ↦ (t, some (vj, r)))[x]'hx).2 = some (vj, i) →
          (((List.range ℓ).map fun r ↦ (t, some (vj, r)))[y]'hy).2 = some (vj, i + 1) →
          y = x + 1 := by
        intro x y _ hx hy h1 h2
        simp only [List.getElem_map, List.getElem_range, Option.some.injEq, Prod.mk.injEq] at h1 h2
        omega
      have hp_ok : ∀ e ∈ (l₁.flatMap blockEntries ++ (t, none) :: u₁.flatMap
          (fun vj' ↦ (List.range ℓ).map fun r ↦ (t, some (vj', r)))),
          e.2 ≠ some (vj, i) ∧ e.2 ≠ some (vj, i + 1) := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨t', ht', he'⟩ := List.mem_flatMap.mp h1
          have hne : t' ≠ t := fun h ↦ ht_not_l1 (h ▸ ht')
          exact ⟨hdisj_t t' hne e he' i, hdisj_t t' hne e he' (i + 1)⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ⟨by simp, by simp⟩
          · obtain ⟨vj', hvj', h'⟩ := List.mem_flatMap.mp h3
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp h'
            have hne : vj' ≠ vj := fun h ↦ hvj_not_u1 (h ▸ hvj')
            exact ⟨fun h ↦ hne (Prod.mk.inj (Option.some.inj h)).1,
              fun h ↦ hne (Prod.mk.inj (Option.some.inj h)).1⟩
      have hq_ok : ∀ e ∈ (u₂.flatMap
          (fun vj' ↦ (List.range ℓ).map fun r ↦ (t, some (vj', r))) ++
          l₂.flatMap blockEntries),
          e.2 ≠ some (vj, i) ∧ e.2 ≠ some (vj, i + 1) := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨vj', hvj', h'⟩ := List.mem_flatMap.mp h1
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp h'
          have hne : vj' ≠ vj := fun h ↦ hvj_not_u2 (h ▸ hvj')
          exact ⟨fun h ↦ hne (Prod.mk.inj (Option.some.inj h)).1,
            fun h ↦ hne (Prod.mk.inj (Option.some.inj h)).1⟩
        · obtain ⟨t', ht', he'⟩ := List.mem_flatMap.mp h2
          have hne : t' ≠ t := fun h ↦ ht_not_l2 (h ▸ ht')
          exact ⟨hdisj_t t' hne e he' i, hdisj_t t' hne e he' (i + 1)⟩
      have hget_eq : ∀ k (hk : k < entries.length),
          entries[k]'hk =
            ((l₁.flatMap blockEntries ++ (t, none) :: u₁.flatMap
              (fun vj' ↦ (List.range ℓ).map fun r ↦ (t, some (vj', r)))) ++
              ((List.range ℓ).map fun r ↦ (t, some (vj, r))) ++
              (u₂.flatMap (fun vj' ↦ (List.range ℓ).map fun r ↦ (t, some (vj', r))) ++
                l₂.flatMap blockEntries))[k]'(hsplit ▸ hk) := by
        intro k hk; congr 1
      exact hcont _ hmid_ok _ _ hp_ok hq_ok a.1 b.1 hab (hsplit ▸ a.2) (hsplit ▸ b.2)
        (hget_eq a.1 a.2 ▸ ha) (hget_eq b.1 b.2 ▸ hb)
    refine SimpleGraph.pathwidth_le_iff.mpr ⟨entries.length, X', ⟨hentries_ne, ?_, ?_, ?_⟩,
      fun idx ↦ ?_⟩
    · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases List.mem_append.mp z.2 with h1 | h2
      · obtain ⟨v, hv, hz⟩ := List.mem_map.mp h1
        have hv_in : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
        let t := host ⟨v, hv_in⟩
        have hmem_e : (t, none) ∈ entries := by
          simp only [entries, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨t, List.mem_cons_self ..⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_e
        refine ⟨⟨idx, hidx_lt⟩, ?_⟩
        dsimp only [X']; rw [hidx_eq]
        exact ⟨⟨v, hv_in⟩, hhost ⟨v, hv_in⟩, hz.symm⟩
      · obtain ⟨v, hv, h'⟩ := List.mem_flatMap.mp h2
        obtain ⟨j, hj, h''⟩ := List.mem_flatMap.mp h'
        obtain ⟨i, hi, hz⟩ := List.mem_map.mp h''
        simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not] at hj
        have hv_in : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
        let t := host ⟨v, hv_in⟩
        have hvj_mem : (v, j) ∈ pendantsAt t :=
          (hpend_at_iff t v j).mpr ⟨hv_in, rfl, hj.1, hj.2⟩
        have hmem_e : (t, some ((v, j), i)) ∈ entries := by
          simp only [entries, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨t, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨(v, j), hvj_mem, List.mem_map.mpr ⟨i, hi, rfl⟩⟩)⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_e
        refine ⟨⟨idx, hidx_lt⟩, ?_⟩
        dsimp only [X']; rw [hidx_eq]
        exact Or.inr (Or.inl hz.symm)
    · intro a b hab
      rw [MixedGraph.underlyingGraph_adj, MixedGraphInstance.toMixedGraph_edge_iff,
        MixedGraphInstance.toMixedGraph_arc_iff, MixedGraphInstance.toMixedGraph_arc_iff] at hab
      have hcover_edge : ∀ (u₀ w₀ : {z // z ∈ G'.vertices}),
          u₀.1 ≠ w₀.1 → (u₀.1, w₀.1) ∈ G'.edges → ∃ idx, u₀ ∈ X' idx ∧ w₀ ∈ X' idx := by
        intro u₀ w₀ hne hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · obtain ⟨⟨u, v⟩, he, heq⟩ := List.mem_map.mp h1
          obtain ⟨hu1, hv1⟩ := Prod.mk.inj heq
          dsimp only at hu1 hv1
          have hu_in : u ∈ x.graph.vertices := by
            rcases List.mem_append.mp u₀.2 with h' | h'
            · obtain ⟨u', hu', heq'⟩ := List.mem_map.mp h'
              exact Graph.mem_distinctVertices.mp (lcOrigVert_injective (hu1.trans heq'.symm) ▸ hu')
            · obtain ⟨_, _, h''⟩ := List.mem_flatMap.mp h'
              obtain ⟨_, _, h'''⟩ := List.mem_flatMap.mp h''
              obtain ⟨_, _, heq'⟩ := List.mem_map.mp h'''
              exact (lcOrigVert_ne_lcPathVert _ _ _ _ (hu1.trans heq'.symm)).elim
          have hv_in : v ∈ x.graph.vertices := by
            rcases List.mem_append.mp w₀.2 with h' | h'
            · obtain ⟨v', hv', heq'⟩ := List.mem_map.mp h'
              exact Graph.mem_distinctVertices.mp (lcOrigVert_injective (hv1.trans heq'.symm) ▸ hv')
            · obtain ⟨_, _, h''⟩ := List.mem_flatMap.mp h'
              obtain ⟨_, _, h'''⟩ := List.mem_flatMap.mp h''
              obtain ⟨_, _, heq'⟩ := List.mem_map.mp h'''
              exact (lcOrigVert_ne_lcPathVert _ _ _ _ (hv1.trans heq'.symm)).elim
          have hadj : x.graph.induced.Adj ⟨u, hu_in⟩ ⟨v, hv_in⟩ :=
            Graph.toSimpleGraph_adj.mpr ⟨fun h ↦ hne (by
              have huv : u = v := h
              rw [← hu1, ← hv1, huv]), Or.inl he⟩
          obtain ⟨t, hut, hvt⟩ := hX_edge hadj
          have hmem_e : (t, none) ∈ entries := by
            simp only [entries, List.mem_flatMap, List.mem_finRange, true_and]
            exact ⟨t, List.mem_cons_self ..⟩
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_e
          refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
          · dsimp only [X']; rw [hidx_eq]; exact ⟨⟨u, hu_in⟩, hut, hu1.symm⟩
          · dsimp only [X']; rw [hidx_eq]; exact ⟨⟨v, hv_in⟩, hvt, hv1.symm⟩
        · obtain ⟨v, hv, h'⟩ := List.mem_flatMap.mp h2
          obtain ⟨j, hj, heq⟩ := List.mem_map.mp h'
          simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
            decide_eq_false_iff_not] at hj
          obtain ⟨hu1, hv1⟩ := Prod.mk.inj heq
          have hv_in : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
          let t := host ⟨v, hv_in⟩
          have hvj_mem : (v, j) ∈ pendantsAt t :=
            (hpend_at_iff t v j).mpr ⟨hv_in, rfl, hj.1, hj.2⟩
          have hmem_e : (t, some ((v, j), j)) ∈ entries := by
            simp only [entries, List.mem_flatMap, List.mem_finRange, true_and]
            exact ⟨t, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
              ⟨(v, j), hvj_mem, List.mem_map.mpr ⟨j, List.mem_range.mpr hj.1, rfl⟩⟩)⟩
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_e
          refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
          · dsimp only [X']; rw [hidx_eq]; exact Or.inl ⟨⟨v, hv_in⟩, hhost ⟨v, hv_in⟩, hu1.symm⟩
          · dsimp only [X']; rw [hidx_eq]; exact Or.inr (Or.inl hv1.symm)
      have hcover_arc : ∀ (u₀ w₀ : {z // z ∈ G'.vertices}),
          (u₀.1, w₀.1) ∈ G'.arcs → ∃ idx, u₀ ∈ X' idx ∧ w₀ ∈ X' idx := by
        intro u₀ w₀ hmem
        obtain ⟨v, hv, h'⟩ := List.mem_flatMap.mp hmem
        obtain ⟨j, hj, h''⟩ := List.mem_flatMap.mp h'
        obtain ⟨i, hi, heq⟩ := List.mem_map.mp h''
        simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not] at hj
        have hi_lt : i + 1 < ℓ := by have := List.mem_range.mp hi; dsimp only [C, ℓ] at *; omega
        obtain ⟨hu1, hv1⟩ := Prod.mk.inj heq
        have hv_in : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
        let t := host ⟨v, hv_in⟩
        have hvj_mem : (v, j) ∈ pendantsAt t :=
          (hpend_at_iff t v j).mpr ⟨hv_in, rfl, hj.1, hj.2⟩
        have hmem_e : (t, some ((v, j), i)) ∈ entries := by
          simp only [entries, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨t, List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨(v, j), hvj_mem, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩⟩)⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_e
        refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
        · dsimp only [X']; rw [hidx_eq]; exact Or.inr (Or.inl hu1.symm)
        · dsimp only [X']; rw [hidx_eq]; exact Or.inr (Or.inr ⟨hi_lt, hv1.symm⟩)
      rcases hab with ⟨hne, h1 | h2, _, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
      · exact hcover_edge a b (Subtype.coe_ne_coe.mpr hne) h1
      · obtain ⟨idx, h1, h2⟩ := hcover_edge b a (Subtype.coe_ne_coe.mpr hne.symm) h2
        exact ⟨idx, h2, h1⟩
      · exact hcover_arc a b ha
      · obtain ⟨idx, h1, h2⟩ := hcover_arc b a ha; exact ⟨idx, h2, h1⟩
    · intro a b c hab hbc z ⟨hza, hzc⟩
      rcases List.mem_append.mp z.2 with h1 | h2
      · obtain ⟨v, _, hz⟩ := List.mem_map.mp h1
        have hmem_iff : ∀ idx : Fin entries.length, z ∈ X' idx ↔
            ∃ u ∈ X (entries[idx.1]'idx.2).1, z.1 = lcOrigVert u.1 := by
          intro idx
          dsimp only [X', entryBag]
          cases hopt : (entries[idx.1]'idx.2).2 with
          | none => exact Iff.rfl
          | some p =>
            simp only [Set.mem_union]
            refine ⟨fun h ↦ h.elim id fun hseg ↦ ?_, Or.inl⟩
            rcases hseg with h' | ⟨_, h'⟩ <;>
              exact (lcOrigVert_ne_lcPathVert _ _ _ _ (hz.trans h')).elim
        obtain ⟨u₁, hu₁, heq₁⟩ := (hmem_iff a).mp hza
        obtain ⟨u₂, hu₂, heq₂⟩ := (hmem_iff c).mp hzc
        have hu_eq : u₁ = u₂ := Subtype.ext (lcOrigVert_injective (heq₁.symm.trans heq₂))
        subst hu_eq
        have hub : u₁ ∈ X (entries[b.1]'b.2).1 :=
          hX_run (hfst_le a b hab) (hfst_le b c hbc) ⟨hu₁, hu₂⟩
        exact (hmem_iff b).mpr ⟨u₁, hub, heq₁⟩
      · obtain ⟨v, _, h'⟩ := List.mem_flatMap.mp h2
        obtain ⟨j, _, h''⟩ := List.mem_flatMap.mp h'
        obtain ⟨k, _, hz⟩ := List.mem_map.mp h''
        have hmem_odd : ∀ idx : Fin entries.length, z ∈ X' idx →
            ∃ r, (entries[idx.1]'idx.2).2 = some ((v, j), r) ∧ (r = k ∨ r + 1 = k) := by
          intro idx hzidx
          dsimp only [X', entryBag] at hzidx
          cases hopt : (entries[idx.1]'idx.2).2 with
          | none =>
            rw [hopt] at hzidx
            obtain ⟨u, _, heq⟩ := hzidx
            exact (lcOrigVert_ne_lcPathVert _ _ _ _ (heq.symm.trans hz.symm)).elim
          | some p =>
            rw [hopt] at hzidx
            rcases hzidx with ⟨u, _, heq⟩ | (hseg | ⟨_, hseg⟩)
            · exact (lcOrigVert_ne_lcPathVert _ _ _ _ (heq.symm.trans hz.symm)).elim
            · obtain ⟨rfl, rfl, rfl⟩ := lcPathVert_injective (hz.trans hseg)
              exact ⟨p.2, rfl, Or.inl rfl⟩
            · obtain ⟨rfl, rfl, hk⟩ := lcPathVert_injective (hz.trans hseg)
              exact ⟨p.2, rfl, Or.inr hk.symm⟩
        rcases eq_or_lt_of_le hab with rfl | hab_lt
        · exact hza
        rcases eq_or_lt_of_le hbc with rfl | hbc_lt
        · exact hzc
        obtain ⟨r₁, hr₁, h1⟩ := hmem_odd a hza
        obtain ⟨r₂, hr₂, h2⟩ := hmem_odd c hzc
        have hlt_r := hentries_some_order a c (v, j) r₁ r₂ (lt_trans hab_lt hbc_lt) hr₁ hr₂
        have hr_succ : r₂ = r₁ + 1 := by omega
        subst hr_succ
        have hc_eq := hentries_adj_of_succ a c (v, j) r₁ (lt_trans hab_lt hbc_lt) hr₁ hr₂
        have : a.1 < b.1 := hab_lt
        have : b.1 < c.1 := hbc_lt
        omega
    · have hfin : Finite {z // z ∈ G'.vertices} :=
        Finite.of_equiv {z // z ∈ G'.vertices.toFinset}
          (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset)
      refine ⟨@Set.toFinite _ (X' idx) (@Subtype.finite _ hfin _), ?_⟩
      dsimp only [X', entryBag]
      have hbase : (liftBag (X (entries[idx.1]'idx.2).1)).ncard ≤ w + 1 :=
        (hlift_ncard _).trans (hX_bags (entries[idx.1]'idx.2).1).2
      rcases hopt : (entries[idx.1]'idx.2).2 with _ | ⟨vj, i⟩
      · dsimp only; omega
      · dsimp only
        have h2 := hseg_ncard vj.1 vj.2 i
        have hu := Set.ncard_union_le (liftBag (X (entries[idx.1]'idx.2).1)) (segSet vj.1 vj.2 i)
        omega

private theorem computableInPolyTime_colorListOf {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → ListColoringInstance} {v : γ → ℕ}
    (hx : ComputableInPolyTime x enc encListColoringInstance)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a ↦ (x a).colorListOf (v a)) enc (encList encNat) := by
  have hfind : ComputableInPolyTime
      (fun a ↦ (x a).lists.find? fun p ↦ p.1 == v a)
      enc (encOption (encPair encNat (encList encNat))) := by
    refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encNat (encList encNat)).comp (ComputableInPolyTime.snd _ _))
      (hv.comp (ComputableInPolyTime.fst _ _))
  have hmap : ComputableInPolyTime
      (fun a ↦ ((x a).lists.find? fun p ↦ p.1 == v a).map Prod.snd)
      enc (encOption (encList encNat)) :=
    ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encNat (encList encNat)).comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.optionGetDWithInput hmap (ComputableInPolyTime.const [])).of_enc_eq
    fun _ ↦ rfl

private theorem computableInPolyTime_allDistinctColors :
    ComputableInPolyTime allDistinctColors encListColoringInstance (encList encNat) := by
  have hvs : ComputableInPolyTime (fun x : ListColoringInstance ↦ x.graph.distinctVertices)
      encListColoringInstance (encList encNat) := by fun_prop
  have hraw : ComputableInPolyTime
      (fun x : ListColoringInstance ↦ x.graph.distinctVertices.flatMap fun v ↦ x.colorListOf v)
      encListColoringInstance (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hvs
      (computableInPolyTime_colorListOf
        (ComputableInPolyTime.fst encListColoringInstance encNat)
        (ComputableInPolyTime.snd encListColoringInstance encNat))
  have hrep : ComputableInPolyTime
      (fun x : ListColoringInstance ↦
        List.replicate (x.graph.distinctVertices.flatMap fun v ↦ x.colorListOf v).length true)
      encListColoringInstance encBits :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ ↦ rfl).comp
      ((ComputableInPolyTime.length_list encNat).comp hraw)
  have hres := (computableInPolyTime_selectDistinct encNat).comp (hraw.prod hrep)
  have heq : (fun x : ListColoringInstance ↦
      selectDistinct (x.graph.distinctVertices.flatMap fun v ↦ x.colorListOf v)
        (List.replicate (x.graph.distinctVertices.flatMap fun v ↦ x.colorListOf v).length true)) =
      allDistinctColors := by
    funext x; rfl
  rw [← heq]
  exact hres

private theorem computableInPolyTime_lcOrigVert :
    ComputableInPolyTime lcOrigVert encNat encNat := by
  unfold lcOrigVert
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    ComputableInPolyTime.id'

private theorem computableInPolyTime_lcPathVert {γ : Type} {enc : γ ↪ List Bool}
    {v j i : γ → ℕ}
    (hv : ComputableInPolyTime v enc encNat)
    (hj : ComputableInPolyTime j enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ lcPathVert (v a) (j a) (i a)) enc encNat := by
  unfold lcPathVert
  have hp1 : ComputableInPolyTime (fun a ↦ Nat.pair (v a) (j a)) enc encNat :=
    (by unfold pairNatCodec; fun_prop :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ pairNatCodec p)
        (encPair encNat encUnary) encNat).comp (hv.prod hj)
  have hp2 : ComputableInPolyTime (fun a ↦ Nat.pair (Nat.pair (v a) (j a)) (i a)) enc encNat :=
    (by unfold pairNatCodec; fun_prop :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ pairNatCodec p)
        (encPair encNat encUnary) encNat).comp (hp1.prod hi)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hp2)
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_listColoringToMixedColoring :
    ComputableInPolyTime listColoringToMixedColoring
      encListColoringInstance encMixedColoringInstance := by
  have hvs : ComputableInPolyTime (fun x : ListColoringInstance ↦ x.graph.distinctVertices)
      encListColoringInstance (encList encNat) := by fun_prop
  have hC := computableInPolyTime_allDistinctColors
  have hℓ : ComputableInPolyTime (fun x : ListColoringInstance ↦ (allDistinctColors x).length)
      encListColoringInstance encUnary := (ComputableInPolyTime.length_list encNat).comp hC
  have hcond0 := ComputableInPolyTime.unary_beq hℓ (ComputableInPolyTime.const 0)
  have hcond_empty := (ComputableInPolyTime.listIsEmpty' encNat).comp hvs
  have hforb : ComputableInPolyTime
      (fun p : ListColoringInstance × ℕ ↦
        (List.range (allDistinctColors p.1).length).filter fun j ↦
          !(decide ((allDistinctColors p.1).getD j 0 ∈ p.1.colorListOf p.2)))
      (encPair encListColoringInstance encNat) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (hℓ.comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem
        (computableInPolyTime_colorListOf
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.listGetDWithInput
          (hC.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _) 0)))
  have horigV : ComputableInPolyTime
      (fun x : ListColoringInstance ↦ x.graph.distinctVertices.map lcOrigVert)
      encListColoringInstance (encList encNat) :=
    (ComputableInPolyTime.map computableInPolyTime_lcOrigVert).comp hvs
  have hpathV : ComputableInPolyTime
      (fun x : ListColoringInstance ↦
        x.graph.distinctVertices.flatMap fun v ↦
          ((List.range (allDistinctColors x).length).filter fun j ↦
            !(decide ((allDistinctColors x).getD j 0 ∈ x.colorListOf v))).flatMap fun j ↦
            (List.range (allDistinctColors x).length).map fun i ↦ lcPathVert v j i)
      encListColoringInstance (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hvs
      (ComputableInPolyTime.flatMapWithInput hforb
        (ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp
            (hℓ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
          (computableInPolyTime_lcPathVert
            ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))))
  have horigE : ComputableInPolyTime
      (fun x : ListColoringInstance ↦
        x.graph.edges.map fun e ↦ (lcOrigVert e.1, lcOrigVert e.2))
      encListColoringInstance (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map
      ((computableInPolyTime_lcOrigVert.comp (ComputableInPolyTime.fst encNat encNat)).prod
        (computableInPolyTime_lcOrigVert.comp (ComputableInPolyTime.snd encNat encNat)))).comp
      (show ComputableInPolyTime (fun x : ListColoringInstance ↦ x.graph.edges) _ _ by fun_prop)
  have hattachE : ComputableInPolyTime
      (fun x : ListColoringInstance ↦
        x.graph.distinctVertices.flatMap fun v ↦
          ((List.range (allDistinctColors x).length).filter fun j ↦
            !(decide ((allDistinctColors x).getD j 0 ∈ x.colorListOf v))).map fun j ↦
            (lcOrigVert v, lcPathVert v j j))
      encListColoringInstance (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hvs
      (ComputableInPolyTime.mapWithInput hforb
        ((computableInPolyTime_lcOrigVert.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (computableInPolyTime_lcPathVert
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _))))
  have hpathA : ComputableInPolyTime
      (fun x : ListColoringInstance ↦
        x.graph.distinctVertices.flatMap fun v ↦
          ((List.range (allDistinctColors x).length).filter fun j ↦
            !(decide ((allDistinctColors x).getD j 0 ∈ x.colorListOf v))).flatMap fun j ↦
            (List.range ((allDistinctColors x).length - 1)).map fun i ↦
              (lcPathVert v j i, lcPathVert v j (i + 1)))
      encListColoringInstance (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hvs
      (ComputableInPolyTime.flatMapWithInput hforb
        (ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp
            (ComputableInPolyTime.unary_sub'
              (hℓ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
              (ComputableInPolyTime.const 1)))
          ((computableInPolyTime_lcPathVert
              ((ComputableInPolyTime.snd _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.snd _ _)).prod
            (computableInPolyTime_lcPathVert
              ((ComputableInPolyTime.snd _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
              (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
                (ComputableInPolyTime.const 1))))))
  have hV := (ComputableInPolyTime.listAppend encNat).comp (horigV.prod hpathV)
  have hE := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (horigE.prod hattachE)
  have hmain := encMixedColoringInstance_mk_polyTime
    (encMixedGraphInstance_mk_polyTime hV hE hpathA)
    (ComputableInPolyTime.unary_to_binary.comp hℓ)
  have hzero := ComputableInPolyTime.ite' hcond_empty
    (ComputableInPolyTime.const (encOut := encMixedColoringInstance) ⟨⟨[], [], []⟩, 0⟩)
    (ComputableInPolyTime.const (encOut := encMixedColoringInstance) ⟨⟨[0], [], []⟩, 0⟩)
  have hite := ComputableInPolyTime.ite' hcond0 hzero hmain
  refine Eq.mp ?_ hite
  exact congrArg (fun f ↦ ComputableInPolyTime f encListColoringInstance encMixedColoringInstance)
    (funext fun x ↦ by dsimp only [Function.comp_def, listColoringToMixedColoring])

/-- **Lemma 18 (`\label{lem:para-list-coloring-to-mixed-coloring}`,
`paper.tex:789–792, 1366–1388`)**: there exists a parameterized reduction from `ListColoring` to
`MixedColoring` with respect to pathwidth as well as with respect to feedback vertex set. -/
theorem lem_para_list_coloring_to_mixed_coloring :
    FPTReducible encListColoringInstance encMixedColoringInstance
      pwListParam pwInstParam ListColoring MixedColoring ∧
    FPTReducible encListColoringInstance encMixedColoringInstance
      fvsListParam fvsInstParam ListColoring MixedColoring :=
  ⟨FPTReducible.of_computableInPolyTime computableInPolyTime_listColoringToMixedColoring
      (h := fun k ↦ k + 2) pwInstParam_listColoringToMixedColoring_le
      listColoringToMixedColoring_mem_iff,
   FPTReducible.of_computableInPolyTime computableInPolyTime_listColoringToMixedColoring
      (h := id) fvsInstParam_listColoringToMixedColoring_le
      listColoringToMixedColoring_mem_iff⟩

/-! ### 2. Theorem 19 (`thm:w1-fvs-pw`, `paper.tex:796–799`) -/

private theorem pathwidth_le_vertexCoverNum {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.pathwidth ≤ H.vertexCoverNum.toNat := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC_enc, hC_cov⟩ := H.vertexCoverNum_exists
  have hvc : H.vertexCoverNum.toNat = C.ncard := by rw [← hC_enc, Set.ncard_def]
  rw [hvc]
  let n := Fintype.card V
  let eqV : Fin n ≃ V := (Fintype.equivFin V).symm
  let X : Fin (n + 1) → Set V := Fin.lastCases C (fun i ↦ insert (eqV i) C)
  refine SimpleGraph.pathwidth_le_iff.mpr ⟨n + 1, X, ⟨Nat.succ_pos n, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(eqV.symm v).castSucc, by simp [X, eqV.apply_symm_apply]⟩
  · intro u v huv
    rcases hC_cov huv with hu | hv
    · exact ⟨(eqV.symm v).castSucc, by simp [X, hu], by simp [X, eqV.apply_symm_apply]⟩
    · exact ⟨(eqV.symm u).castSucc, by simp [X, eqV.apply_symm_apply], by simp [X, hv]⟩
  · intro i j k hij hjk v ⟨hvi, hvk⟩
    by_cases hvC : v ∈ C
    · exact Fin.lastCases (by simp [X, hvC]) (fun _ ↦ by simp [X, hvC]) j
    · have huniq : ∀ t : Fin (n + 1), v ∈ X t → t = (eqV.symm v).castSucc := fun t ht ↦ by
        refine Fin.lastCases ?_ (fun a ↦ ?_) t ht
        · intro h; simp only [X, Fin.lastCases_last] at h; exact (hvC h).elim
        · intro h; simp only [X, Fin.lastCases_castSucc, Set.mem_insert_iff, hvC, or_false] at h
          exact congrArg Fin.castSucc
            (eqV.injective (by simpa [eqV.apply_symm_apply] using h.symm))
      have hik : i = k := (huniq i hvi).trans (huniq k hvk).symm
      have hij' : i = j := le_antisymm hij (hik ▸ hjk)
      exact hij' ▸ hvi
  · refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp only [X, Fin.lastCases_last]; exact ⟨Set.toFinite _, Nat.le_succ _⟩
    · simp only [X, Fin.lastCases_castSucc]; exact ⟨Set.toFinite _, Set.ncard_insert_le _ _⟩

private theorem fvsListParam_le_vcListParam (x : ListColoringInstance) :
    fvsListParam x ≤ vcListParam x := by
  classical
  obtain ⟨C, hC_enc, hC_cov⟩ := x.graph.induced.vertexCoverNum_exists
  have hfvs := (SimpleGraph.IsFeedbackVertexSet.of_isVertexCover hC_cov).feedbackVertexNum_le
  rw [hC_enc] at hfvs
  exact ENat.toNat_le_toNat hfvs SimpleGraph.vertexCoverNum_ne_top_of_finite

/-- **Theorem 19 (`\label{thm:w1-fvs-pw}`, `paper.tex:796–799`)**: `MixedColoring` is `W[1]`-hard
with respect to feedback vertex set as well as with respect to pathwidth. -/
theorem thm_w1_fvs_pw :
    WHard 1 encMixedColoringInstance fvsInstParam MixedColoring ∧
    WHard 1 encMixedColoringInstance pwInstParam MixedColoring := by
  have hvc_to_fvs : FPTReducible encListColoringInstance encListColoringInstance
      vcListParam fvsListParam ListColoring ListColoring :=
    FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
      (h := id) fvsListParam_le_vcListParam (fun _ ↦ Iff.rfl)
  have hvc_to_pw : FPTReducible encListColoringInstance encListColoringInstance
      vcListParam pwListParam ListColoring ListColoring :=
    FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
      (h := id) (fun x ↦ pathwidth_le_vertexCoverNum x.graph.induced) (fun _ ↦ Iff.rfl)
  exact ⟨(thm_list_coloring_w1_vc.trans hvc_to_fvs).trans
      lem_para_list_coloring_to_mixed_coloring.2,
    (thm_list_coloring_w1_vc.trans hvc_to_pw).trans
      lem_para_list_coloring_to_mixed_coloring.1⟩

end Papers.arxiv_2604_15274
