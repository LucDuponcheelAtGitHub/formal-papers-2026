module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.CanonicalPlans

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Polynomial-Time Graph and Plan Primitives (`arXiv:2602.00690v1`)

This module supplies computable polynomial-time graph, painting, and plan-verification primitives
on `Cslib.Complexity.Graph` and `PaintingInstance`, together with exact semantic equivalence
theorems linking them to `SimpleGraph` and `Papers.arxiv_2602_00690` predicates.

## Main definitions

* `templateColor`: computable color lookup agreeing with `PaintingInstance.template`.
* `maskToVerts`, `bfsMask`, `bfsVerts`: polynomial-time bounded-iteration BFS inside any subset.
* `isPaintingAreaBool`, `isConnectedBool`, `connectedComponentsList`: computable painting-area
  recognition, connectedness test, and canonical connected-component decomposition.
* `isDominatingListBool`, `isInducedP4TupleBool`, `isCographBool`, `isCoGemFreeBool`: computable
  dominating-set, induced `P₄`, cograph, and co-gem-free recognizers.
* `usedColorsSorted`: sorted deduplicated list of template colors.
* `evalPlanBool`, `isValidPlanBool`: polynomial-time painting-plan evaluator and verifier.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Template color lookup -/

section TemplateLookup

/-- Computable lookup of the template color of vertex `v` in `inst` (defaulting to `0`). -/
def templateColor (inst : PaintingInstance) (v : ℕ) : ℕ :=
  ((inst.graph.distinctVertices.zip inst.colors).find? fun p ↦ p.1 == v).elim 0 Prod.snd

/-- On every declared vertex of `inst.graph`, `templateColor` agrees with `inst.template`. -/
theorem templateColor_eq_template (inst : PaintingInstance) (v : {x // x ∈ inst.graph.vertices}) :
    templateColor inst v.1 = inst.template v := by
  unfold templateColor
  rw [PaintingInstance.template_eq_getD]
  set V := inst.graph.distinctVertices
  set C := inst.colors
  have hnodup : V.Nodup := inst.graph.nodup_distinctVertices
  have hvV : v.1 ∈ V := inst.graph.mem_distinctVertices.mpr v.2
  have hidx_lt : V.idxOf v.1 < V.length := List.idxOf_lt_length_iff.mpr hvV
  have hVidx : V[V.idxOf v.1] = v.1 := List.getElem_idxOf hidx_lt
  by_cases hlt : V.idxOf v.1 < C.length
  · have hlen_zip : V.idxOf v.1 < (V.zip C).length := by simp [hlt, hidx_lt]
    have hfind : (V.zip C).find? (fun p ↦ p.1 == v.1) = some (v.1, C[V.idxOf v.1]) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp, V.idxOf v.1, hlen_zip, ?_, ?_⟩
      · simp [List.getElem_zip, hVidx]
      · intro j hj
        simp only [List.getElem_zip, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hEq
        have hjV : j < V.length := by omega
        have hinj : (⟨j, hjV⟩ : Fin V.length) = ⟨V.idxOf v.1, hidx_lt⟩ :=
          List.nodup_iff_injective_getElem.mp hnodup (hEq.trans hVidx.symm)
        simp at hinj
        omega
    rw [hfind, Option.elim_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  · have hfind : (V.zip C).find? (fun p ↦ p.1 == v.1) = none := by
      rw [List.find?_eq_none]
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip] at hj
      simp only [List.getElem_zip, beq_iff_eq]
      intro hEq
      have hjV : j < V.length := by omega
      have hinj : (⟨j, hjV⟩ : Fin V.length) = ⟨V.idxOf v.1, hidx_lt⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup (hEq.trans hVidx.symm)
      simp at hinj
      omega
    rw [hfind, Option.elim_none, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl

private theorem computableInPolyTime_beq_nat {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x ↦ f x == g x) enc encBool :=
  ComputableInPolyTime.decide_eq' hf hg

/-- `templateColor` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_templateColor :
    ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ templateColor p.1 p.2)
      (encPair encPaintingInstance encNat) encNat := by
  unfold templateColor
  have hG : ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ p.1.graph)
      (encPair encPaintingInstance encNat) encGraph :=
    encPaintingInstance_graph_polyTime (ComputableInPolyTime.fst encPaintingInstance encNat)
  have hC : ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ p.1.colors)
      (encPair encPaintingInstance encNat) (encList encNat) :=
    encPaintingInstance_colors_polyTime (ComputableInPolyTime.fst encPaintingInstance encNat)
  have hzip : ComputableInPolyTime
      (fun p : PaintingInstance × ℕ ↦ p.1.graph.distinctVertices.zip p.1.colors)
      (encPair encPaintingInstance encNat) (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp
      ((Graph.computableInPolyTime_distinctVertices.comp hG).prod hC)
  have hpred : ComputableInPolyTime
      (fun r : (PaintingInstance × ℕ) × (ℕ × ℕ) ↦ r.2.1 == r.1.2)
      (encPair (encPair encPaintingInstance encNat) (encPair encNat encNat)) encBool :=
    computableInPolyTime_beq_nat
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encPaintingInstance encNat) (encPair encNat encNat)))
      ((ComputableInPolyTime.snd encPaintingInstance encNat).comp
        (ComputableInPolyTime.fst (encPair encPaintingInstance encNat) (encPair encNat encNat)))
  have hfind : ComputableInPolyTime
      (fun p : PaintingInstance × ℕ ↦
        (p.1.graph.distinctVertices.zip p.1.colors).find? fun q ↦ q.1 == p.2)
      (encPair encPaintingInstance encNat) (encOption (encPair encNat encNat)) :=
    ComputableInPolyTime.findWithInput hzip hpred
  exact ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd (encPair encPaintingInstance encNat) (encPair encNat encNat)))

/-- Compositional `fun_prop` rule for `templateColor`. -/
@[fun_prop]
theorem computableInPolyTime_templateColor_comp {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → PaintingInstance} {v : γ → ℕ}
    (hinst : ComputableInPolyTime inst enc encPaintingInstance)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x ↦ templateColor (inst x) (v x)) enc encNat :=
  computableInPolyTime_templateColor.comp (hinst.prod hv)

end TemplateLookup

/-! ### Bitmask BFS, reachability, painting areas, and connected components -/

section GraphBFS

/-- Decode a Boolean mask aligned with `G.distinctVertices` into the selected vertex list. -/
def maskToVerts (G : Cslib.Complexity.Graph) (mask : List Bool) : List ℕ :=
  ((G.distinctVertices.zip mask).filter Prod.snd).map Prod.fst

/-- Membership characterization of `maskToVerts`. -/
theorem mem_maskToVerts_iff {G : Cslib.Complexity.Graph} {mask : List Bool} {v : ℕ}
    (hlen : mask.length = G.distinctVertices.length) :
    v ∈ maskToVerts G mask ↔
      ∃ (i : ℕ) (hi : i < G.distinctVertices.length),
        G.distinctVertices[i] = v ∧ mask[i]'(hlen ▸ hi) = true := by
  unfold maskToVerts
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_filter] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp.1
    have hiV : i < G.distinctVertices.length := by
      rw [List.length_zip, hlen, min_self] at hi; exact hi
    refine ⟨i, hiV, by simp [List.getElem_zip], ?_⟩
    simpa [List.getElem_zip] using hp.2
  · rintro ⟨i, hi, hv, hm⟩
    refine ⟨(G.distinctVertices[i], mask[i]'(hlen ▸ hi)), List.mem_filter.mpr ⟨?_, hm⟩, hv⟩
    have hi_zip : i < (G.distinctVertices.zip mask).length := by simp [hlen, hi]
    have hget : (G.distinctVertices.zip mask)[i] = (G.distinctVertices[i], mask[i]'(hlen ▸ hi)) :=
      List.getElem_zip
    rw [← hget]
    exact List.getElem_mem hi_zip

/-- `maskToVerts` is a sublist of `G.distinctVertices`. -/
theorem maskToVerts_sublist (G : Cslib.Complexity.Graph) (mask : List Bool) :
    (maskToVerts G mask).Sublist G.distinctVertices := by
  unfold maskToVerts
  have hzip : ∀ (l₁ : List ℕ) (l₂ : List Bool), ((l₁.zip l₂).map Prod.fst).Sublist l₁ := by
    intro l₁
    induction l₁ with
    | nil => intro _; simp
    | cons a as ih =>
      intro l₂
      cases l₂ with
      | nil => simp
      | cons b bs => exact List.Sublist.cons_cons a (ih bs)
  exact ((List.filter_sublist).map Prod.fst).trans (hzip G.distinctVertices mask)

/-- `maskToVerts` is duplicate-free. -/
theorem nodup_maskToVerts (G : Cslib.Complexity.Graph) (mask : List Bool) :
    (maskToVerts G mask).Nodup :=
  G.nodup_distinctVertices.sublist (maskToVerts_sublist G mask)

/-- `maskToVerts` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_maskToVerts :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List Bool ↦ maskToVerts p.1 p.2)
      (encPair encGraph encBits) (encList encNat) := by
  unfold maskToVerts
  have hbits : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List Bool ↦ p.2)
      (encPair encGraph encBits) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd encGraph encBits)
  have hzip : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List Bool ↦ p.1.distinctVertices.zip p.2)
      (encPair encGraph encBits) (encList (encPair encNat encBool)) :=
    (ComputableInPolyTime.zip encNat encBool).comp
      ((Graph.computableInPolyTime_distinctVertices.comp
        (ComputableInPolyTime.fst encGraph encBits)).prod hbits)
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List Bool ↦
        (p.1.distinctVertices.zip p.2).filter Prod.snd)
      (encPair encGraph encBits) (encList (encPair encNat encBool)) :=
    (ComputableInPolyTime.filter (ComputableInPolyTime.snd encNat encBool)).comp hzip
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encBool)).comp hfilt

/-- Compositional `fun_prop` rule for `maskToVerts`. -/
@[fun_prop]
theorem computableInPolyTime_maskToVerts_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {mask : γ → List Bool}
    (hG : ComputableInPolyTime G enc encGraph) (hmask : ComputableInPolyTime mask enc encBits) :
    ComputableInPolyTime (fun x ↦ maskToVerts (G x) (mask x)) enc (encList encNat) :=
  computableInPolyTime_maskToVerts.comp (hG.prod hmask)

/-- One BFS relaxation step inside `allowed`: mark every vertex in `allowed` adjacent to the
current reached frontier. -/
def bfsStep (G : Cslib.Complexity.Graph) (allowed : List ℕ) (cur : List Bool) : List Bool :=
  let front := maskToVerts G cur
  (G.distinctVertices.zip cur).map fun p ↦
    p.2 || (allowed.contains p.1 && front.any fun w ↦ G.adjBool w p.1)

/-- Initial BFS mask marking `start` if it belongs to `allowed`. -/
def bfsInit (G : Cslib.Complexity.Graph) (allowed : List ℕ) (start : ℕ) : List Bool :=
  G.distinctVertices.map fun v ↦ allowed.contains v && (v == start)

/-- Full BFS bitmask after `|V|` iterations from `start` inside `allowed`. -/
def bfsMask (G : Cslib.Complexity.Graph) (allowed : List ℕ) (start : ℕ) : List Bool :=
  (bfsStep G allowed)^[G.distinctVertices.length] (bfsInit G allowed start)

/-- List of vertices reachable from `start` inside `G[allowed]`, in the order of
`G.distinctVertices`. -/
def bfsVerts (G : Cslib.Complexity.Graph) (allowed : List ℕ) (start : ℕ) : List ℕ :=
  maskToVerts G (bfsMask G allowed start)

theorem length_bfsInit (G : Cslib.Complexity.Graph) (allowed : List ℕ) (start : ℕ) :
    (bfsInit G allowed start).length = G.distinctVertices.length := by
  simp [bfsInit]

theorem length_bfsStep (G : Cslib.Complexity.Graph) (allowed : List ℕ) (cur : List Bool)
    (hlen : cur.length = G.distinctVertices.length) :
    (bfsStep G allowed cur).length = G.distinctVertices.length := by
  simp [bfsStep, hlen]

theorem length_bfsStep_iterate (G : Cslib.Complexity.Graph) (allowed : List ℕ) (start : ℕ)
    (k : ℕ) :
    ((bfsStep G allowed)^[k] (bfsInit G allowed start)).length = G.distinctVertices.length := by
  induction k with
  | zero => exact length_bfsInit G allowed start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact length_bfsStep G allowed _ ih

theorem length_bfsMask (G : Cslib.Complexity.Graph) (allowed : List ℕ) (start : ℕ) :
    (bfsMask G allowed start).length = G.distinctVertices.length :=
  length_bfsStep_iterate G allowed start G.distinctVertices.length

/-- Exact `k`-step reachability characterization of `bfsStep^[k] (bfsInit ...)`. -/
private theorem bfsStep_iterate_getElem_eq_true_iff (G : Cslib.Complexity.Graph)
    (allowed : List ℕ) (start : ℕ) :
    ∀ (k : ℕ) (i : ℕ) (hi : i < G.distinctVertices.length),
      ((bfsStep G allowed)^[k] (bfsInit G allowed start))[i]'(by
          rw [length_bfsStep_iterate]; exact hi) = true ↔
        ∃ (hu : start ∈ G.vertices) (hv : G.distinctVertices[i] ∈ G.vertices)
          (huA : start ∈ allowed) (hvA : G.distinctVertices[i] ∈ allowed)
          (w : (G.induced.induce {x | x.1 ∈ allowed}).Walk
            ⟨⟨start, hu⟩, huA⟩ ⟨⟨G.distinctVertices[i], hv⟩, hvA⟩),
          w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [Function.iterate_zero_apply, bfsInit, List.getElem_map, Bool.and_eq_true,
      List.contains_iff_mem, beq_iff_eq]
    constructor
    · rintro ⟨hvA, hEq⟩
      rw [← hEq]
      have hv : G.distinctVertices[i] ∈ G.vertices :=
        G.mem_distinctVertices.mp (List.getElem_mem hi)
      exact ⟨hv, hv, hvA, hvA, .nil, le_rfl⟩
    · rintro ⟨_, _, _, hvA, w, hw⟩
      cases w with
      | nil => exact ⟨hvA, rfl⟩
      | cons _ _ => simp at hw
  | succ k ih =>
    intro i hi
    set cur := (bfsStep G allowed)^[k] (bfsInit G allowed start)
    have hcur_len : cur.length = G.distinctVertices.length :=
      length_bfsStep_iterate G allowed start k
    have hstep_eq : ((bfsStep G allowed)^[k + 1] (bfsInit G allowed start))[i]'(by
          rw [length_bfsStep_iterate]; exact hi) =
        (cur[i]'(hcur_len ▸ hi) ||
          (allowed.contains G.distinctVertices[i] &&
            (maskToVerts G cur).any fun w ↦ G.adjBool w G.distinctVertices[i])) := by
      simp only [Function.iterate_succ_apply', bfsStep, cur, List.getElem_map, List.getElem_zip]
    rw [hstep_eq, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true]
    constructor
    · rintro (hcur | ⟨hvA, w_v, hw_mem, hadj⟩)
      · obtain ⟨hu, hv, huA, hvA, p, hp⟩ := (ih i hi).mp hcur
        exact ⟨hu, hv, huA, hvA, p, Nat.le_succ_of_le hp⟩
      · obtain ⟨j, hj, rfl, hcurj⟩ := (mem_maskToVerts_iff hcur_len).mp hw_mem
        obtain ⟨hu, hw, huA, hwA, p, hp⟩ := (ih j hj).mp hcurj
        have hv : G.distinctVertices[i] ∈ G.vertices :=
          G.mem_distinctVertices.mp (List.getElem_mem hi)
        have hadj' : (G.induced.induce {x | x.1 ∈ allowed}).Adj
            ⟨⟨G.distinctVertices[j], hw⟩, hwA⟩ ⟨⟨G.distinctVertices[i], hv⟩, hvA⟩ := by
          simpa [Graph.induced_adj, Graph.adjBool_eq_true_iff] using hadj
        refine ⟨hu, hv, huA, hvA, p.append (.cons hadj' .nil), ?_⟩
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
        omega
    · rintro ⟨hu, hv, huA, hvA, p, hp⟩
      by_cases hle : p.length ≤ k
      · exact Or.inl ((ih i hi).mpr ⟨hu, hv, huA, hvA, p, hle⟩)
      · have hpos : 0 < p.length := by omega
        have hrev_pos : 0 < p.reverse.length := by simpa using hpos
        cases hr : p.reverse with
        | nil => simp [hr] at hrev_pos
        | @cons _ b _ hadj_rev q =>
          right
          refine ⟨hvA, b.1.1, ?_, ?_⟩
          · have hb_mem : b.1.1 ∈ G.distinctVertices := G.mem_distinctVertices.mpr b.1.2
            obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hb_mem
            refine (mem_maskToVerts_iff hcur_len).mpr ⟨j, hj, hjb, (ih j hj).mpr ?_⟩
            have hq_len : q.length ≤ k := by
              have hlen_rev : p.reverse.length = p.length := Walk.length_reverse p
              rw [hr, Walk.length_cons] at hlen_rev
              omega
            have hbA : G.distinctVertices[j] ∈ allowed := by
              have hb2 : b.1.1 ∈ allowed := b.2
              rwa [← hjb] at hb2
            have hbG : G.distinctVertices[j] ∈ G.vertices :=
              G.mem_distinctVertices.mp (List.getElem_mem hj)
            have hb_sub :
                (⟨⟨G.distinctVertices[j], hbG⟩, hbA⟩ :
                  {x : {y // y ∈ G.vertices} | x.1 ∈ allowed}) = b := by
              ext; exact hjb
            refine ⟨hu, hbG, huA, hbA, hb_sub ▸ q.reverse, ?_⟩
            have hlen_cast : (hb_sub ▸ q.reverse).length = q.length := by
              cases hb_sub
              simp
            exact hlen_cast.le.trans hq_len
          · rw [Graph.adjBool_eq_true_iff]
            exact hadj_rev.symm

/-- Exact reachability characterization of `bfsVerts`: `v ∈ bfsVerts G allowed u` iff both `u` and
`v` are declared vertices in `allowed` reachable from each other inside `G[allowed]`. -/
theorem mem_bfsVerts_iff {G : Cslib.Complexity.Graph} {allowed : List ℕ} {u v : ℕ} :
    v ∈ bfsVerts G allowed u ↔
      ∃ (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) (huA : u ∈ allowed) (hvA : v ∈ allowed),
        (G.induced.induce {x | x.1 ∈ allowed}).Reachable ⟨⟨u, hu⟩, huA⟩ ⟨⟨v, hv⟩, hvA⟩ := by
  unfold bfsVerts
  rw [mem_maskToVerts_iff (length_bfsMask G allowed u)]
  constructor
  · rintro ⟨i, hi, rfl, htrue⟩
    obtain ⟨hu, hv, huA, hvA, w, _⟩ :=
      (bfsStep_iterate_getElem_eq_true_iff G allowed u G.distinctVertices.length i hi).mp htrue
    exact ⟨hu, hv, huA, hvA, ⟨w⟩⟩
  · rintro ⟨hu, hv, huA, hvA, hreach⟩
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp (G.mem_distinctVertices.mpr hv)
    refine ⟨i, hi, hiv, (bfsStep_iterate_getElem_eq_true_iff G allowed u
      G.distinctVertices.length i hi).mpr ?_⟩
    subst hiv
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    have hq_len : q.1.length ≤ G.distinctVertices.length := by
      have hcard : q.1.support.length ≤ Fintype.card {x : {y // y ∈ G.vertices} | x.1 ∈ allowed} :=
        q.2.support_nodup.length_le_card
      have hsub_card : Fintype.card {x : {y // y ∈ G.vertices} | x.1 ∈ allowed} ≤
          Fintype.card {y // y ∈ G.vertices} :=
        Fintype.card_subtype_le _
      have hlen_supp : q.1.length + 1 = q.1.support.length := (Walk.length_support q.1).symm
      rw [G.card_vertexSubtype, ← G.length_distinctVertices] at hsub_card
      omega
    exact ⟨hu, hv, huA, hvA, q.1, hq_len⟩

/-- Every element of `bfsVerts G allowed u` lies in `G.distinctVertices`. -/
theorem bfsVerts_subset_distinctVertices (G : Cslib.Complexity.Graph) (allowed : List ℕ) (u : ℕ) :
    ∀ v ∈ bfsVerts G allowed u, v ∈ G.distinctVertices :=
  fun _ hv ↦ (maskToVerts_sublist G _).subset hv

/-- `bfsVerts` is duplicate-free. -/
theorem nodup_bfsVerts (G : Cslib.Complexity.Graph) (allowed : List ℕ) (u : ℕ) :
    (bfsVerts G allowed u).Nodup :=
  nodup_maskToVerts G _

/-- `bfsStep` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List Bool ↦ bfsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encBits) encBits := by
  unfold bfsStep
  have hcur_list : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List Bool ↦ p.2)
      (encPair (encPair encGraph (encList encNat)) encBits) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp
      (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encBits)
  have hzip : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List Bool ↦ p.1.1.distinctVertices.zip p.2)
      (encPair (encPair encGraph (encList encNat)) encBits) (encList (encPair encNat encBool)) :=
    (ComputableInPolyTime.zip encNat encBool).comp
      ((Graph.computableInPolyTime_distinctVertices.comp
        ((ComputableInPolyTime.fst encGraph (encList encNat)).comp
          (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encBits))).prod hcur_list)
  have hmap : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List Bool ↦
        (p.1.1.distinctVertices.zip p.2).map fun q ↦
          q.2 || (p.1.2.contains q.1 && (maskToVerts p.1.1 p.2).any fun w ↦ p.1.1.adjBool w q.1))
      (encPair (encPair encGraph (encList encNat)) encBits) (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput hzip ?_
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hmap

/-- `bfsInit` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bfsInit :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦ bfsInit p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBits := by
  unfold bfsInit
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  have hV : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦ p.1.1.distinctVertices)
      encP (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp
      ((ComputableInPolyTime.fst encGraph (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat))
  have hcont : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦ r.1.1.2.contains r.2)
      (encPair encP encNat) encBool :=
    ComputableInPolyTime.contains
      ((ComputableInPolyTime.snd encGraph (encList encNat)).comp
        ((ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat).comp
          (ComputableInPolyTime.fst encP encNat)))
      (ComputableInPolyTime.snd encP encNat)
  have hbeq : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦ r.2 == r.1.2)
      (encPair encP encNat) encBool :=
    computableInPolyTime_beq_nat
      (ComputableInPolyTime.snd encP encNat)
      ((ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
        (ComputableInPolyTime.fst encP encNat))
  have hmap : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦
        p.1.1.distinctVertices.map fun v ↦ p.1.2.contains v && (v == p.2))
      encP (encList encBool) :=
    ComputableInPolyTime.mapWithInput hV (ComputableInPolyTime.bool_and' hcont hbeq)
  exact (bits_encList_polyTime encBool).2.comp hmap

/-- `bfsMask` is uniformly polynomial-time via `iterateWith_spec`. -/
@[fun_prop]
theorem computableInPolyTime_bfsMask :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦ bfsMask p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBits := by
  unfold bfsMask
  have hcount : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦ p.1.1.distinctVertices.length)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (by fun_prop)
  have hsize : PolyBounded
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦
        (encPair (encPair encGraph (encList encNat)) encNat p).length)
      (fun p ↦ (encPair (encPair encGraph (encList encNat)) encNat p).length) :=
    PolyBounded.self
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encPair (encPair encGraph (encList encNat)) encNat)
    (encPar := encPair encGraph (encList encNat))
    (encState := encBits)
    (par := Prod.fst)
    (count := fun p ↦ p.1.1.distinctVertices.length)
    (init := fun p ↦ bfsInit p.1.1 p.1.2 p.2)
    (step := fun q st ↦ bfsStep q.1 q.2 st)
    (ComputableInPolyTime.fst _ encNat) hcount computableInPolyTime_bfsInit
    computableInPolyTime_bfsStep
    (fun p _ st ↦ st.length = p.1.1.distinctVertices.length)
    (fun p ↦ length_bfsInit p.1.1 p.1.2 p.2)
    (fun p _ st _ hlen ↦ length_bfsStep p.1.1 p.1.2 st hlen)
    hsize
    (fun p _ st _ hlen ↦ by
      change st.length ≤ (encPair (encPair encGraph (encList encNat)) encNat p).length
      rw [hlen]
      have h1 : p.1.1.distinctVertices.length ≤ (encGraph p.1.1).length :=
        p.1.1.length_distinctVertices_le
      have h2 : (encGraph p.1.1).length ≤ (encPair encGraph (encList encNat) p.1).length := by
        simp [encPair, length_frame]; omega
      have h3 : (encPair encGraph (encList encNat) p.1).length ≤
          (encPair (encPair encGraph (encList encNat)) encNat p).length := by
        simp [encPair, length_frame]; omega
      omega)
  exact hiter.1

/-- `bfsVerts` is uniformly polynomial-time. -/
theorem computableInPolyTime_bfsVerts :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦ bfsVerts p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
  computableInPolyTime_maskToVerts_comp
    ((ComputableInPolyTime.fst encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat))
    computableInPolyTime_bfsMask

/-- Compositional polynomial-time rule for `bfsVerts`. -/
theorem computableInPolyTime_bfsVerts_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {allowed : γ → List ℕ} {start : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hA : ComputableInPolyTime allowed enc (encList encNat))
    (hS : ComputableInPolyTime start enc encNat) :
    ComputableInPolyTime (fun x ↦ bfsVerts (G x) (allowed x) (start x)) enc (encList encNat) := by
  have h1 := ComputableInPolyTime.pair (enc := encPair encGraph (encList encNat)) hG hA
  have h2 := ComputableInPolyTime.pair
    (enc := encPair (encPair encGraph (encList encNat)) encNat) h1 hS
  have h3 := computableInPolyTime_bfsVerts.comp' h2
  exact h3

/-- Computable painting-area check: `A ∩ V(G)` is nonempty and connected in `G`. -/
def isPaintingAreaBool (G : Cslib.Complexity.Graph) (A : List ℕ) : Bool :=
  let verts := G.distinctVertices.filter fun v ↦ A.contains v
  !verts.isEmpty &&
    (let reach := bfsVerts G verts (verts.headD 0)
     verts.all fun v ↦ reach.contains v)

/-- Semantic equivalence of `isPaintingAreaBool` and `IsPaintingArea`. -/
theorem isPaintingAreaBool_eq_true_iff (G : Cslib.Complexity.Graph) (A : List ℕ) :
    isPaintingAreaBool G A = true ↔ IsPaintingArea G.induced {v | v.1 ∈ A} := by
  unfold isPaintingAreaBool
  set verts := G.distinctVertices.filter fun v ↦ A.contains v
  have hmem_verts : ∀ u : ℕ, u ∈ verts ↔ u ∈ G.vertices ∧ u ∈ A := by
    intro u
    simp [verts, G.mem_distinctVertices]
  rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    isPaintingArea_iff]
  constructor
  · rintro ⟨hne, hall⟩
    cases hvs : verts with
    | nil => exact (hne hvs).elim
    | cons v₀ rest =>
      have hv₀_mem : v₀ ∈ verts := by simp [hvs]
      obtain ⟨hv₀G, hv₀A⟩ := (hmem_verts v₀).mp hv₀_mem
      refine ⟨⟨⟨v₀, hv₀G⟩, hv₀A⟩, fun u w ↦ ?_⟩
      have hreach_v₀ : ∀ z : {x : {y // y ∈ G.vertices} | x.1 ∈ A},
          (G.induced.induce {x | x.1 ∈ A}).Reachable ⟨⟨v₀, hv₀G⟩, hv₀A⟩ z := by
        intro z
        have hz_verts : z.1.1 ∈ verts := (hmem_verts z.1.1).mpr ⟨z.1.2, z.2⟩
        have hz_reach : z.1.1 ∈ bfsVerts G verts v₀ := by
          have := hall z.1.1 hz_verts
          simpa [hvs] using this
        obtain ⟨_, _, _, _, hreach⟩ := mem_bfsVerts_iff.mp hz_reach
        obtain ⟨p⟩ := hreach
        let φ : (G.induced.induce {x | x.1 ∈ verts}) →g (G.induced.induce {x | x.1 ∈ A}) :=
          ⟨fun q ↦ ⟨q.1, ((hmem_verts q.1.1).mp q.2).2⟩, fun h ↦ h⟩
        exact ⟨p.map φ⟩
      exact (hreach_v₀ u).symm.trans (hreach_v₀ w)
  · rintro ⟨⟨⟨u₀, hu₀G⟩, hu₀A⟩, hpre⟩
    have hu₀_verts : u₀ ∈ verts := (hmem_verts u₀).mpr ⟨hu₀G, hu₀A⟩
    have hne : verts ≠ [] := List.ne_nil_of_mem hu₀_verts
    refine ⟨hne, fun v hv_verts ↦ ?_⟩
    cases hvs : verts with
    | nil => exact (hne hvs).elim
    | cons v₀ rest =>
      have hv₀_mem : v₀ ∈ verts := by simp [hvs]
      obtain ⟨hv₀G, hv₀A⟩ := (hmem_verts v₀).mp hv₀_mem
      obtain ⟨hvG, hvA⟩ := (hmem_verts v).mp hv_verts
      simp only [List.headD_cons, List.contains_iff_mem]
      refine mem_bfsVerts_iff.mpr ⟨hv₀G, hvG, hvs ▸ hv₀_mem, hvs ▸ hv_verts, ?_⟩
      obtain ⟨p⟩ := hpre ⟨⟨v₀, hv₀G⟩, hv₀A⟩ ⟨⟨v, hvG⟩, hvA⟩
      let ψ : (G.induced.induce {x | x.1 ∈ A}) →g (G.induced.induce {x | x.1 ∈ v₀ :: rest}) :=
        ⟨fun q ↦ ⟨q.1, hvs ▸ (hmem_verts q.1.1).mpr ⟨q.1.2, q.2⟩⟩, fun h ↦ h⟩
      exact ⟨p.map ψ⟩

/-- `isPaintingAreaBool` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isPaintingAreaBool :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ ↦ isPaintingAreaBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isPaintingAreaBool
  have hverts : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ ↦
        p.1.distinctVertices.filter fun v ↦ p.2.contains v)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) (by fun_prop)
  have hne : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ ↦
        !(p.1.distinctVertices.filter fun v ↦ p.2.contains v).isEmpty)
      (encPair encGraph (encList encNat)) encBool :=
    ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.listIsEmpty' encNat).comp hverts)
  have hhead : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ ↦
        (p.1.distinctVertices.filter fun v ↦ p.2.contains v).headD 0)
      (encPair encGraph (encList encNat)) encNat :=
    (ComputableInPolyTime.headD 0).comp hverts
  have hreach : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ ↦
        bfsVerts p.1 (p.1.distinctVertices.filter fun v ↦ p.2.contains v)
          ((p.1.distinctVertices.filter fun v ↦ p.2.contains v).headD 0))
      (encPair encGraph (encList encNat)) (encList encNat) :=
    computableInPolyTime_bfsVerts_comp
      (ComputableInPolyTime.fst encGraph (encList encNat)) hverts hhead
  have hall : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ ↦
        (p.1.distinctVertices.filter fun v ↦ p.2.contains v).all fun v ↦
          (bfsVerts p.1 (p.1.distinctVertices.filter fun v ↦ p.2.contains v)
            ((p.1.distinctVertices.filter fun v ↦ p.2.contains v).headD 0)).contains v)
      (encPair encGraph (encList encNat)) encBool :=
    ComputableInPolyTime.allWith
      (ComputableInPolyTime.contains
        (ComputableInPolyTime.fst (encList encNat) encNat)
        (ComputableInPolyTime.snd (encList encNat) encNat))
      hreach hverts
  exact ComputableInPolyTime.bool_and' hne hall

/-- Compositional `fun_prop` rule for `isPaintingAreaBool`. -/
@[fun_prop]
theorem computableInPolyTime_isPaintingAreaBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {A : γ → List ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hA : ComputableInPolyTime A enc (encList encNat)) :
    ComputableInPolyTime (fun x ↦ isPaintingAreaBool (G x) (A x)) enc encBool :=
  computableInPolyTime_isPaintingAreaBool.comp (hG.prod hA)

/-- Computable connectedness check for `G.induced`. -/
def isConnectedBool (G : Cslib.Complexity.Graph) : Bool :=
  isPaintingAreaBool G G.distinctVertices

/-- Semantic equivalence of `isConnectedBool` and `G.induced.Connected`. -/
theorem isConnectedBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isConnectedBool G = true ↔ G.induced.Connected := by
  unfold isConnectedBool
  rw [isPaintingAreaBool_eq_true_iff]
  have huniv : ({v : {x // x ∈ G.vertices} | v.1 ∈ G.distinctVertices} :
      Set {x // x ∈ G.vertices}) = Set.univ := by
    ext v; simp [G.mem_distinctVertices, v.2]
  rw [huniv]
  constructor
  · intro h
    obtain ⟨v₀, _⟩ := h.nonempty
    have : Nonempty {x // x ∈ G.vertices} := ⟨v₀⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
    exact ⟨p.map (Embedding.induce Set.univ).toHom⟩
  · exact isPaintingArea_univ

/-- `isConnectedBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isConnectedBool :
    ComputableInPolyTime isConnectedBool encGraph encBool := by
  unfold isConnectedBool
  fun_prop

/-- Canonical list of connected components of `G`, each represented as a nonempty sublist of
`G.distinctVertices` indexed by its first vertex. -/
def connectedComponentsList (G : Cslib.Complexity.Graph) : List (List ℕ) :=
  (G.distinctVertices.filter fun v ↦
    (bfsVerts G G.distinctVertices v).headD 0 == v).map fun v ↦
      bfsVerts G G.distinctVertices v

/-- Every component returned by `connectedComponentsList` is a valid painting area. -/
theorem isPaintingArea_of_mem_connectedComponentsList {G : Cslib.Complexity.Graph} {C : List ℕ}
    (hC : C ∈ connectedComponentsList G) :
    IsPaintingArea G.induced {v | v.1 ∈ C} := by
  unfold connectedComponentsList at hC
  obtain ⟨v₀, hv₀_filt, rfl⟩ := List.mem_map.mp hC
  have hv₀V : v₀ ∈ G.vertices := G.mem_distinctVertices.mp (List.mem_filter.mp hv₀_filt).1
  rw [isPaintingArea_iff]
  have hv₀_in : v₀ ∈ bfsVerts G G.distinctVertices v₀ :=
    mem_bfsVerts_iff.mpr ⟨hv₀V, hv₀V, G.mem_distinctVertices.mpr hv₀V,
      G.mem_distinctVertices.mpr hv₀V, Reachable.rfl⟩
  refine ⟨⟨⟨v₀, hv₀V⟩, hv₀_in⟩, fun u w ↦ ?_⟩
  let S : Set {y // y ∈ G.vertices} := {x | x.1 ∈ bfsVerts G G.distinctVertices v₀}
  have hreach_v₀ : ∀ z : S, (G.induced.induce S).Reachable ⟨⟨v₀, hv₀V⟩, hv₀_in⟩ z := by
    intro z
    obtain ⟨_, _, _, _, hreach⟩ := mem_bfsVerts_iff.mp z.2
    obtain ⟨p⟩ := hreach
    have hlift : ∀ {a b : {x : {y // y ∈ G.vertices} | x.1 ∈ G.distinctVertices}}
        (r : (G.induced.induce {x | x.1 ∈ G.distinctVertices}).Walk a b)
        (ha : a.1 ∈ S),
        ∃ hb : b.1 ∈ S, (G.induced.induce S).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b r
      induction r with
      | nil => intro ha; exact ⟨ha, Reachable.rfl⟩
      | @cons x y z hxy r' ih =>
        intro hx
        obtain ⟨_, _, _, _, hrx⟩ := mem_bfsVerts_iff.mp hx
        have hy : y.1 ∈ S :=
          mem_bfsVerts_iff.mpr ⟨hv₀V, y.1.2, G.mem_distinctVertices.mpr hv₀V, y.2,
            hrx.trans (Adj.reachable hxy)⟩
        obtain ⟨hz, hr'⟩ := ih hy
        have hadj' : (G.induced.induce S).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hxy
        exact ⟨hz, (Adj.reachable hadj').trans hr'⟩
    exact (hlift p hv₀_in).2
  exact (hreach_v₀ u).symm.trans (hreach_v₀ w)

/-- Two vertices reachable from each other in `G.induced` have identical `bfsVerts`. -/
theorem bfsVerts_univ_eq_of_reachable {G : Cslib.Complexity.Graph}
    {u v : {x // x ∈ G.vertices}} (h : G.induced.Reachable u v) :
    bfsVerts G G.distinctVertices u.1 = bfsVerts G G.distinctVertices v.1 := by
  have hsub_u := maskToVerts_sublist G (bfsMask G G.distinctVertices u.1)
  have hsub_v := maskToVerts_sublist G (bfsMask G G.distinctVertices v.1)
  have hext : ∀ w : ℕ, w ∈ bfsVerts G G.distinctVertices u.1 ↔
      w ∈ bfsVerts G G.distinctVertices v.1 := by
    intro w
    simp only [mem_bfsVerts_iff]
    have huv : (G.induced.induce {x | x.1 ∈ G.distinctVertices}).Reachable
        ⟨u, G.mem_distinctVertices.mpr u.2⟩ ⟨v, G.mem_distinctVertices.mpr v.2⟩ := by
      obtain ⟨p⟩ := h
      exact ⟨p.induce _ fun x _ ↦ G.mem_distinctVertices.mpr x.2⟩
    constructor
    · rintro ⟨_, hw, _, hwA, hr⟩
      exact ⟨v.2, hw, G.mem_distinctVertices.mpr v.2, hwA, huv.symm.trans hr⟩
    · rintro ⟨_, hw, _, hwA, hr⟩
      exact ⟨u.2, hw, G.mem_distinctVertices.mpr u.2, hwA, huv.trans hr⟩
  have hgen : ∀ (base l₁ l₂ : List ℕ), base.Nodup → l₁.Sublist base → l₂.Sublist base →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro base
    induction base with
    | nil =>
      intro l₁ l₂ _ h1 h2 _
      rw [List.sublist_nil.mp h1, List.sublist_nil.mp h2]
    | cons a bs ih =>
      intro l₁ l₂ hnd h1 h2 heq
      obtain ⟨ha_not, hnd_bs⟩ := List.nodup_cons.mp hnd
      cases h1 with
      | cons _ h1' =>
        cases h2 with
        | cons _ h2' =>
          exact ih _ _ hnd_bs h1' h2' heq
        | cons_cons _ h2' =>
          exfalso
          exact ha_not (h1'.subset ((heq a).mpr List.mem_cons_self))
      | cons_cons _ h1' =>
        cases h2 with
        | cons _ h2' =>
          exfalso
          exact ha_not (h2'.subset ((heq a).mp List.mem_cons_self))
        | cons_cons _ h2' =>
          congr 1
          refine ih _ _ hnd_bs h1' h2' fun x ↦ ?_
          by_cases hx : x = a
          · subst hx
            exact iff_of_false (fun h ↦ ha_not (h1'.subset h)) (fun h ↦ ha_not (h2'.subset h))
          · simpa [hx] using heq x
  exact hgen G.distinctVertices _ _ G.nodup_distinctVertices hsub_u hsub_v hext

/-- Every declared vertex `v` belongs to `bfsVerts G G.distinctVertices v.1`, which appears in
`connectedComponentsList G`. -/
theorem bfsVerts_mem_connectedComponentsList {G : Cslib.Complexity.Graph}
    (v : {x // x ∈ G.vertices}) :
    bfsVerts G G.distinctVertices v.1 ∈ connectedComponentsList G := by
  have hv_in : v.1 ∈ bfsVerts G G.distinctVertices v.1 :=
    mem_bfsVerts_iff.mpr ⟨v.2, v.2, G.mem_distinctVertices.mpr v.2,
      G.mem_distinctVertices.mpr v.2, Reachable.rfl⟩
  cases hcomp : bfsVerts G G.distinctVertices v.1 with
  | nil => simp [hcomp] at hv_in
  | cons r rest =>
    have hr_mem : r ∈ bfsVerts G G.distinctVertices v.1 := by simp [hcomp]
    obtain ⟨_, hrG, _, _, hreach⟩ := mem_bfsVerts_iff.mp hr_mem
    have hvr : G.induced.Reachable v ⟨r, hrG⟩ := by
      obtain ⟨p⟩ := hreach
      exact ⟨p.map (Embedding.induce _).toHom⟩
    have heq_bfs : bfsVerts G G.distinctVertices r = bfsVerts G G.distinctVertices v.1 :=
      (bfsVerts_univ_eq_of_reachable hvr).symm
    unfold connectedComponentsList
    rw [List.mem_map]
    refine ⟨r, List.mem_filter.mpr ⟨G.mem_distinctVertices.mpr hrG, ?_⟩, heq_bfs.trans hcomp⟩
    simp [heq_bfs, hcomp]

/-- `connectedComponentsList` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_connectedComponentsList :
    ComputableInPolyTime connectedComponentsList encGraph (encList (encList encNat)) := by
  unfold connectedComponentsList
  have hbfs : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦ bfsVerts p.1 p.1.distinctVertices p.2)
      (encPair encGraph encNat) (encList encNat) :=
    computableInPolyTime_bfsVerts_comp
      (ComputableInPolyTime.fst encGraph encNat)
      (Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst encGraph encNat))
      (ComputableInPolyTime.snd encGraph encNat)
  have hfilt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        G.distinctVertices.filter fun v ↦ (bfsVerts G G.distinctVertices v).headD 0 == v)
      encGraph (encList encNat) :=
    ComputableInPolyTime.filterWithInput Graph.computableInPolyTime_distinctVertices
      (computableInPolyTime_beq_nat
        ((ComputableInPolyTime.headD 0).comp hbfs)
        (ComputableInPolyTime.snd encGraph encNat))
  exact ComputableInPolyTime.mapWithInput hfilt hbfs

/-- Every vertex in a component returned by `connectedComponentsList G` belongs to `G.vertices`. -/
theorem subset_vertices_of_mem_connectedComponentsList {G : Cslib.Complexity.Graph}
    {C : List ℕ} (hC : C ∈ connectedComponentsList G) : ∀ v ∈ C, v ∈ G.vertices := by
  unfold connectedComponentsList at hC
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hC
  intro v hv
  exact G.mem_distinctVertices.mp (bfsVerts_subset_distinctVertices _ _ _ v hv)

/-- Distinct components in `connectedComponentsList G` are vertex-disjoint. -/
theorem disjoint_of_mem_connectedComponentsList {G : Cslib.Complexity.Graph}
    {C₁ C₂ : List ℕ} (hC₁ : C₁ ∈ connectedComponentsList G)
    (hC₂ : C₂ ∈ connectedComponentsList G) (hne : C₁ ≠ C₂) {v : ℕ} (hv₁ : v ∈ C₁) :
    v ∉ C₂ := by
  intro hv₂
  unfold connectedComponentsList at hC₁ hC₂
  obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hC₁
  obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp hC₂
  obtain ⟨hr₁G, hvG, _, _, hreach₁⟩ := mem_bfsVerts_iff.mp hv₁
  obtain ⟨hr₂G, _, _, _, hreach₂⟩ := mem_bfsVerts_iff.mp hv₂
  have h1 : G.induced.Reachable ⟨r₁, hr₁G⟩ ⟨v, hvG⟩ := by
    obtain ⟨p⟩ := hreach₁; exact ⟨p.map (Embedding.induce _).toHom⟩
  have h2 : G.induced.Reachable ⟨r₂, hr₂G⟩ ⟨v, hvG⟩ := by
    obtain ⟨p⟩ := hreach₂; exact ⟨p.map (Embedding.induce _).toHom⟩
  exact hne (bfsVerts_univ_eq_of_reachable (h1.trans h2.symm))

/-- `connectedComponentsList G` is duplicate-free. -/
theorem nodup_connectedComponentsList (G : Cslib.Complexity.Graph) :
    (connectedComponentsList G).Nodup := by
  unfold connectedComponentsList
  rw [List.nodup_map_iff_inj_on (G.nodup_distinctVertices.filter _)]
  intro r₁ hr₁ r₂ hr₂ hEq
  have h1 : (bfsVerts G G.distinctVertices r₁).headD 0 = r₁ :=
    beq_iff_eq.mp (List.mem_filter.mp hr₁).2
  have h2 : (bfsVerts G G.distinctVertices r₂).headD 0 = r₂ :=
    beq_iff_eq.mp (List.mem_filter.mp hr₂).2
  exact h1.symm.trans (by rw [hEq]; exact h2)

end GraphBFS

/-! ### Dominating sets, induced `P₄`s, cographs, and co-gem-free graphs -/

section StructuralRecognizers

/-- Computable dominating-set check for a list `D` of vertices of `G`. -/
def isDominatingListBool (G : Cslib.Complexity.Graph) (D : List ℕ) : Bool :=
  G.distinctVertices.all fun v ↦ D.contains v || D.any fun d ↦ G.adjBool v d

/-- Semantic equivalence of `isDominatingListBool` when every element of `D` is a vertex of `G`. -/
theorem isDominatingListBool_eq_true_iff {G : Cslib.Complexity.Graph} {D : List ℕ}
    (hD : ∀ d ∈ D, d ∈ G.vertices) :
    isDominatingListBool G D = true ↔ G.induced.IsDominatingSet {v | v.1 ∈ D} := by
  unfold isDominatingListBool
  rw [List.all_eq_true, SimpleGraph.isDominatingSet_iff]
  constructor
  · intro hall v
    have hv := hall v.1 (G.mem_distinctVertices.mpr v.2)
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
      Graph.adjBool_eq_true_iff] at hv
    rcases hv with hvD | ⟨d, hdD, hadj⟩
    · exact Or.inl hvD
    · exact Or.inr ⟨⟨d, hD d hdD⟩, hdD, hadj⟩
  · intro hdom v hvV
    have hvG : v ∈ G.vertices := G.mem_distinctVertices.mp hvV
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
      Graph.adjBool_eq_true_iff]
    rcases hdom ⟨v, hvG⟩ with hvD | ⟨d, hdD, hadj⟩
    · exact Or.inl hvD
    · exact Or.inr ⟨d.1, hdD, hadj⟩

/-- `isDominatingListBool` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isDominatingListBool :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ ↦ isDominatingListBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isDominatingListBool
  fun_prop

/-- Compositional `fun_prop` rule for `isDominatingListBool`. -/
@[fun_prop]
theorem computableInPolyTime_isDominatingListBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {D : γ → List ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hD : ComputableInPolyTime D enc (encList encNat)) :
    ComputableInPolyTime (fun x ↦ isDominatingListBool (G x) (D x)) enc encBool :=
  computableInPolyTime_isDominatingListBool.comp (hG.prod hD)

/-- Computable check that `(a, b, c, d)` induces a `P₄` (`a - b - c - d`, no chords). -/
def isInducedP4TupleBool (G : Cslib.Complexity.Graph) (a b c d : ℕ) : Bool :=
  G.adjBool a b && G.adjBool b c && G.adjBool c d &&
    !G.adjBool a c && !G.adjBool a d && !G.adjBool b d

/-- Compositional polynomial-time rule for `isInducedP4TupleBool`. -/
theorem computableInPolyTime_isInducedP4TupleBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {a b c d : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hc : ComputableInPolyTime c enc encNat) (hd : ComputableInPolyTime d enc encNat) :
    ComputableInPolyTime (fun x ↦ isInducedP4TupleBool (G x) (a x) (b x) (c x) (d x))
      enc encBool := by
  unfold isInducedP4TupleBool
  have hab : ComputableInPolyTime (fun x ↦ (G x).adjBool (a x) (b x)) enc encBool := by fun_prop
  have hbc : ComputableInPolyTime (fun x ↦ (G x).adjBool (b x) (c x)) enc encBool := by fun_prop
  have hcd : ComputableInPolyTime (fun x ↦ (G x).adjBool (c x) (d x)) enc encBool := by fun_prop
  have hac : ComputableInPolyTime (fun x ↦ !(G x).adjBool (a x) (c x)) enc encBool := by fun_prop
  have had : ComputableInPolyTime (fun x ↦ !(G x).adjBool (a x) (d x)) enc encBool := by fun_prop
  have hbd : ComputableInPolyTime (fun x ↦ !(G x).adjBool (b x) (d x)) enc encBool := by fun_prop
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hab hbc) hcd) hac) had) hbd

/-- Characterization of `isInducedP4TupleBool` on declared vertices of `G`. -/
theorem isInducedP4TupleBool_eq_true_iff {G : Cslib.Complexity.Graph}
    {a b c d : {x // x ∈ G.vertices}} :
    isInducedP4TupleBool G a.1 b.1 c.1 d.1 = true ↔
      G.induced.Adj a b ∧ G.induced.Adj b c ∧ G.induced.Adj c d ∧
        ¬ G.induced.Adj a c ∧ ¬ G.induced.Adj a d ∧ ¬ G.induced.Adj b d := by
  simp only [isInducedP4TupleBool, Bool.and_eq_true, Bool.not_eq_true',
    Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff, Graph.induced_adj, and_assoc]

/-- A valid induced-`P₄` 4-tuple determines an `IsInducedP4` vertex subset `{a, b, c, d}`. -/
theorem isInducedP4_of_isInducedP4TupleBool {G : Cslib.Complexity.Graph}
    {a b c d : {x // x ∈ G.vertices}} (h : isInducedP4TupleBool G a.1 b.1 c.1 d.1 = true) :
    IsInducedP4 G.induced {v | v.1 ∈ ([a.1, b.1, c.1, d.1] : List ℕ)} := by
  obtain ⟨hab, hbc, hcd, hac, had, hbd⟩ := isInducedP4TupleBool_eq_true_iff.mp h
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hac_ne : a ≠ c := fun h ↦ had (h ▸ hcd)
  have hbd_ne : b ≠ d := fun h ↦ had (h ▸ hab)
  have had_ne : a ≠ d := fun h ↦ hbd (h ▸ hab.symm)
  let S : Set {x // x ∈ G.vertices} := {v | v.1 ∈ ([a.1, b.1, c.1, d.1] : List ℕ)}
  let f : Fin 4 → S
    | 0 => ⟨a, by simp [S]⟩
    | 1 => ⟨b, by simp [S]⟩
    | 2 => ⟨c, by simp [S]⟩
    | 3 => ⟨d, by simp [S]⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hval <;> first
      | rfl
      | exact (hab_ne hval).elim | exact (hab_ne hval.symm).elim
      | exact (hbc_ne hval).elim | exact (hbc_ne hval.symm).elim
      | exact (hcd_ne hval).elim | exact (hcd_ne hval.symm).elim
      | exact (hac_ne hval).elim | exact (hac_ne hval.symm).elim
      | exact (had_ne hval).elim | exact (had_ne hval.symm).elim
      | exact (hbd_ne hval).elim | exact (hbd_ne hval.symm).elim
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    simp only [S, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx
    · exact ⟨0, Subtype.ext (Subtype.ext hx.symm)⟩
    · exact ⟨1, Subtype.ext (Subtype.ext hx.symm)⟩
    · exact ⟨2, Subtype.ext (Subtype.ext hx.symm)⟩
    · exact ⟨3, Subtype.ext (Subtype.ext hx.symm)⟩
  let eqv : Fin 4 ≃ S := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine isInducedP4_iff.mpr ⟨⟨eqv, ?_⟩⟩
  intro i j
  change G.induced.Adj (f i).1 (f j).1 ↔ (pathGraph 4).Adj i j
  fin_cases i <;> fin_cases j <;> simp only [f, pathGraph_adj] <;> first
    | exact iff_of_false (G.induced.loopless.irrefl _) (by decide)
    | exact iff_of_true hab (by decide)
    | exact iff_of_true hab.symm (by decide)
    | exact iff_of_true hbc (by decide)
    | exact iff_of_true hbc.symm (by decide)
    | exact iff_of_true hcd (by decide)
    | exact iff_of_true hcd.symm (by decide)
    | exact iff_of_false hac (by decide)
    | exact iff_of_false (fun h ↦ hac h.symm) (by decide)
    | exact iff_of_false had (by decide)
    | exact iff_of_false (fun h ↦ had h.symm) (by decide)
    | exact iff_of_false hbd (by decide)
    | exact iff_of_false (fun h ↦ hbd h.symm) (by decide)

/-- Computable `O(n⁴)` cograph recognizer. -/
def isCographBool (G : Cslib.Complexity.Graph) : Bool :=
  let V := G.distinctVertices
  !(V.any fun a ↦ V.any fun b ↦ V.any fun c ↦ V.any fun d ↦ isInducedP4TupleBool G a b c d)

/-- Semantic equivalence of `isCographBool` and `G.induced.IsCograph`. -/
theorem isCographBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isCographBool G = true ↔ G.induced.IsCograph := by
  unfold isCographBool
  rw [Bool.not_eq_true', Bool.eq_false_iff, SimpleGraph.isCograph_iff_forall_four]
  simp only [ne_eq, List.any_eq_true, not_exists, not_and, G.mem_distinctVertices]
  constructor
  · intro hall a b c d hab hbc hcd hac had hbd
    exact hall a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2
      (isInducedP4TupleBool_eq_true_iff.mpr ⟨hab, hbc, hcd, hac, had, hbd⟩)
  · intro hcog a ha b hb c hc d hd htrue
    obtain ⟨hab, hbc, hcd, hac, had, hbd⟩ :=
      isInducedP4TupleBool_eq_true_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
        (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) |>.mp htrue
    exact hcog ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hab hbc hcd hac had hbd

/-- `isCographBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isCographBool :
    ComputableInPolyTime isCographBool encGraph encBool := by
  unfold isCographBool isInducedP4TupleBool
  fun_prop

/-- Computable `O(n⁵)` co-gem-free recognizer. -/
def isCoGemFreeBool (G : Cslib.Complexity.Graph) : Bool :=
  let V := G.distinctVertices
  !(V.any fun a ↦ V.any fun b ↦ V.any fun c ↦ V.any fun d ↦ V.any fun x ↦
    isInducedP4TupleBool G a b c d &&
      decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c) && decide (x ≠ d) &&
      !G.adjBool a x && !G.adjBool b x && !G.adjBool c x && !G.adjBool d x)

/-- Semantic equivalence of `isCoGemFreeBool` and `IsCoGemFree G.induced`. -/
theorem isCoGemFreeBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isCoGemFreeBool G = true ↔ IsCoGemFree G.induced := by
  unfold isCoGemFreeBool
  rw [Bool.not_eq_true', Bool.eq_false_iff, isCoGemFree_iff_forall_five]
  simp only [ne_eq, List.any_eq_true, not_exists, not_and, G.mem_distinctVertices]
  constructor
  · intro hall a b c d x hab hbc hcd hac had hbd hxa hxb hxc hxd hax hbx hcx hdx
    have hp4 : isInducedP4TupleBool G a.1 b.1 c.1 d.1 = true :=
      isInducedP4TupleBool_eq_true_iff.mpr ⟨hab, hbc, hcd, hac, had, hbd⟩
    refine hall a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 x.1 x.2 ?_
    simp only [hp4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Graph.adjBool_eq_false_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨trivial, Subtype.coe_ne_coe.mpr hxa⟩, Subtype.coe_ne_coe.mpr hxb⟩,
      Subtype.coe_ne_coe.mpr hxc⟩, Subtype.coe_ne_coe.mpr hxd⟩, hax⟩, hbx⟩, hcx⟩, hdx⟩
  · intro hcgf a ha b hb c hc d hd x hx htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Graph.adjBool_eq_false_iff] at htrue
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp4, hxa⟩, hxb⟩, hxc⟩, hxd⟩, hax⟩, hbx⟩, hcx⟩, hdx⟩ := htrue
    obtain ⟨hab, hbc, hcd, hac, had, hbd⟩ :=
      isInducedP4TupleBool_eq_true_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
        (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) |>.mp hp4
    exact hcgf ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨x, hx⟩ hab hbc hcd hac had hbd
      (Subtype.coe_ne_coe.mp hxa) (Subtype.coe_ne_coe.mp hxb)
      (Subtype.coe_ne_coe.mp hxc) (Subtype.coe_ne_coe.mp hxd) hax hbx hcx hdx

/-- `isCoGemFreeBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isCoGemFreeBool :
    ComputableInPolyTime isCoGemFreeBool encGraph encBool := by
  unfold isCoGemFreeBool isInducedP4TupleBool
  fun_prop

end StructuralRecognizers

/-! ### Sorted template colors, plan evaluation, and plan verification -/

section ColorsAndPlans

/-- Deduplicated, strictly increasing list of colors occurring in `inst.template`. -/
def usedColorsSorted (inst : PaintingInstance) : List ℕ :=
  let V := inst.graph.distinctVertices
  let raw := ((V.zipIdx).filter fun p ↦
    !((V.take p.2).any fun u ↦ templateColor inst u == templateColor inst p.1)).map fun p ↦
      templateColor inst p.1
  raw.mergeSort fun a b ↦ decide (a ≤ b)

/-- Membership in `usedColorsSorted inst` characterizes the image of `inst.template`. -/
theorem mem_usedColorsSorted_iff (inst : PaintingInstance) (c : ℕ) :
    c ∈ usedColorsSorted inst ↔ ∃ v : {x // x ∈ inst.graph.vertices}, inst.template v = c := by
  unfold usedColorsSorted
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  set V := inst.graph.distinctVertices
  constructor
  · rintro ⟨⟨v, i⟩, hfilt, rfl⟩
    have hv_zip := (List.mem_filter.mp hfilt).1
    rw [List.mem_zipIdx_iff_getElem?] at hv_zip
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hv_zip
    dsimp only at hget
    have hvV : v ∈ V := by rw [← hget]; exact List.getElem_mem hlt
    have hvG : v ∈ inst.graph.vertices := inst.graph.mem_distinctVertices.mp hvV
    exact ⟨⟨v, hvG⟩, (templateColor_eq_template inst ⟨v, hvG⟩).symm⟩
  · rintro ⟨v, rfl⟩
    have hvV : v.1 ∈ V := inst.graph.mem_distinctVertices.mpr v.2
    have hex : ∃ i : ℕ, i < V.length ∧ templateColor inst (V.getD i 0) = inst.template v := by
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hvV
      refine ⟨i, hi, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hiv]
      exact templateColor_eq_template inst v
    classical
    let i₀ := Nat.find hex
    obtain ⟨hi₀, hcol₀⟩ := Nat.find_spec hex
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some] at hcol₀
    refine ⟨(V[i₀], i₀), List.mem_filter.mpr ⟨?_, ?_⟩, hcol₀⟩
    · have hi_zip : i₀ < V.zipIdx.length := by rw [List.length_zipIdx]; exact hi₀
      have hget : V.zipIdx[i₀] = (V[i₀], i₀) := by simp
      rw [← hget]
      exact List.getElem_mem hi_zip
    · simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro u hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.length_take] at hj
      rw [List.getElem_take]
      intro hEq
      have hjV : j < V.length := by omega
      have hmin := Nat.find_min hex (m := j) (by omega)
      refine hmin ⟨hjV, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjV, Option.getD_some]
      exact hEq.trans hcol₀

/-- `usedColorsSorted inst` is duplicate-free. -/
theorem nodup_usedColorsSorted (inst : PaintingInstance) : (usedColorsSorted inst).Nodup := by
  unfold usedColorsSorted
  rw [List.Perm.nodup_iff (List.mergeSort_perm _ _)]
  set V := inst.graph.distinctVertices
  let kept := (V.zipIdx).filter fun p ↦
    !((V.take p.2).any fun u ↦ templateColor inst u == templateColor inst p.1)
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
  simp only [List.length_map] at ha hb
  simp only [List.getElem_map] at hEq
  ext
  by_contra hne
  have hmem_a : kept[a] ∈ kept := List.getElem_mem ha
  have hmem_b : kept[b] ∈ kept := List.getElem_mem hb
  have hidx_lt : ∀ {x y : ℕ} (hx : x < kept.length) (hy : y < kept.length),
      x < y → kept[x].2 < kept[y].2 := by
    intro x y hx hy hxy
    have hpw_zip : V.zipIdx.Pairwise (fun p q ↦ p.2 < q.2) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_zipIdx, zero_add]
      exact hij
    have hpw_kept : kept.Pairwise (fun p q ↦ p.2 < q.2) := hpw_zip.filter _
    exact List.pairwise_iff_getElem.mp hpw_kept x y hx hy hxy
  have hget_V : ∀ p ∈ kept, ∃ hlt : p.2 < V.length, V[p.2] = p.1 := by
    intro p hp
    have hzip := (List.mem_filter.mp hp).1
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    exact List.getElem?_eq_some_iff.mp hzip
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h2 : kept[a].2 < kept[b].2 := hidx_lt ha hb hlt
    have hnot := (List.mem_filter.mp hmem_b).2
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnot
    obtain ⟨haV, haEq⟩ := hget_V kept[a] hmem_a
    have ha_in_take : kept[a].1 ∈ V.take kept[b].2 := by
      rw [List.mem_iff_getElem]
      refine ⟨kept[a].2, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take]; exact haEq
    exact hnot kept[a].1 ha_in_take hEq
  · have h2 : kept[b].2 < kept[a].2 := hidx_lt hb ha hgt
    have hnot := (List.mem_filter.mp hmem_a).2
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnot
    obtain ⟨hbV, hbEq⟩ := hget_V kept[b] hmem_b
    have hb_in_take : kept[b].1 ∈ V.take kept[a].2 := by
      rw [List.mem_iff_getElem]
      refine ⟨kept[b].2, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take]; exact hbEq
    exact hnot kept[b].1 hb_in_take hEq.symm

/-- `usedColorsSorted inst` is strictly increasing. -/
theorem pairwise_lt_usedColorsSorted (inst : PaintingInstance) :
    (usedColorsSorted inst).Pairwise (· < ·) := by
  have hpw_le : (usedColorsSorted inst).Pairwise (· ≤ ·) := by
    unfold usedColorsSorted
    exact (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
      (fun a b c hab hbc ↦ by simpa using le_trans (by simpa using hab) (by simpa using hbc))
      (fun a b ↦ by simpa using le_total a b) _).imp fun {a b} hab ↦ by simpa using hab
  have hnd := nodup_usedColorsSorted inst
  rw [List.pairwise_iff_getElem] at hpw_le ⊢
  intro i j hi hj hij
  have hne : (usedColorsSorted inst)[i] ≠ (usedColorsSorted inst)[j] := by
    intro hEq
    have hinj : (⟨i, hi⟩ : Fin (usedColorsSorted inst).length) = ⟨j, hj⟩ :=
      List.nodup_iff_injective_getElem.mp hnd hEq
    simp at hinj
    omega
  exact lt_of_le_of_ne (hpw_le i j hi hj hij) hne

/-- The length of `usedColorsSorted inst` equals `(Finset.univ.image inst.template).card`. -/
theorem length_usedColorsSorted (inst : PaintingInstance) :
    (usedColorsSorted inst).length = (Finset.univ.image inst.template).card := by
  rw [← List.toFinset_card_of_nodup (nodup_usedColorsSorted inst)]
  congr 1
  ext c
  simp [List.mem_toFinset, mem_usedColorsSorted_iff]

/-- `usedColorsSorted` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_usedColorsSorted :
    ComputableInPolyTime usedColorsSorted encPaintingInstance (encList encNat) := by
  unfold usedColorsSorted
  refine ComputableInPolyTime.mergeSortWithInput ?_ ?_
    (fun _ a b c hab hbc ↦ le_trans hab hbc) (fun _ a b ↦ le_total a b)
  · have hV : ComputableInPolyTime (fun inst : PaintingInstance ↦ inst.graph.distinctVertices)
        encPaintingInstance (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp
        (encPaintingInstance_graph_polyTime ComputableInPolyTime.id')
    have hzip : ComputableInPolyTime
        (fun inst : PaintingInstance ↦ inst.graph.distinctVertices.zipIdx)
        encPaintingInstance (encList (encPair encNat encUnary)) :=
      (ComputableInPolyTime.zipIdx encNat).comp hV
    have hfilt : ComputableInPolyTime
        (fun inst : PaintingInstance ↦
          (inst.graph.distinctVertices.zipIdx).filter fun p ↦
            !((inst.graph.distinctVertices.take p.2).any fun u ↦
              templateColor inst u == templateColor inst p.1))
        encPaintingInstance (encList (encPair encNat encUnary)) := by
      refine ComputableInPolyTime.filterWithInput hzip ?_
      have hV' : ComputableInPolyTime
          (fun q : PaintingInstance × (ℕ × ℕ) ↦ q.1.graph.distinctVertices)
          (encPair encPaintingInstance (encPair encNat encUnary)) (encList encNat) :=
        hV.comp (ComputableInPolyTime.fst encPaintingInstance (encPair encNat encUnary))
      have htake : ComputableInPolyTime
          (fun q : PaintingInstance × (ℕ × ℕ) ↦ q.1.graph.distinctVertices.take q.2.2)
          (encPair encPaintingInstance (encPair encNat encUnary)) (encList encNat) :=
        ComputableInPolyTime.listTakeWithInput hV' (by fun_prop)
      have hany : ComputableInPolyTime
          (fun q : PaintingInstance × (ℕ × ℕ) ↦
            (q.1.graph.distinctVertices.take q.2.2).any fun u ↦
              templateColor q.1 u == templateColor q.1 q.2.1)
          (encPair encPaintingInstance (encPair encNat encUnary)) encBool := by
        let encQ := encPair encPaintingInstance (encPair encNat encUnary)
        refine ComputableInPolyTime.anyWithInput htake ?_
        have hinst' : ComputableInPolyTime
            (fun r : (PaintingInstance × (ℕ × ℕ)) × ℕ ↦ r.1.1)
            (encPair encQ encNat) encPaintingInstance :=
          (ComputableInPolyTime.fst encPaintingInstance (encPair encNat encUnary)).comp
            (ComputableInPolyTime.fst encQ encNat)
        have hv1 : ComputableInPolyTime
            (fun r : (PaintingInstance × (ℕ × ℕ)) × ℕ ↦ r.1.2.1)
            (encPair encQ encNat) encNat :=
          (ComputableInPolyTime.fst encNat encUnary).comp
            ((ComputableInPolyTime.snd encPaintingInstance (encPair encNat encUnary)).comp
              (ComputableInPolyTime.fst encQ encNat))
        exact computableInPolyTime_beq_nat
          (computableInPolyTime_templateColor_comp hinst' (ComputableInPolyTime.snd encQ encNat))
          (computableInPolyTime_templateColor_comp hinst' hv1)
      exact ComputableInPolyTime.bool_not.comp hany
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact computableInPolyTime_templateColor_comp
      (ComputableInPolyTime.fst encPaintingInstance (encPair encNat encUnary))
      ((ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.snd encPaintingInstance (encPair encNat encUnary)))
  · exact ComputableInPolyTime.binary_le' (by fun_prop) (by fun_prop)

/-- Compositional `fun_prop` rule for `usedColorsSorted`. -/
@[fun_prop]
theorem computableInPolyTime_usedColorsSorted_comp {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → PaintingInstance} (hinst : ComputableInPolyTime inst enc encPaintingInstance) :
    ComputableInPolyTime (fun x ↦ usedColorsSorted (inst x)) enc (encList encNat) :=
  computableInPolyTime_usedColorsSorted.comp hinst

/-- Computable evaluation of an encoded painting plan `P` at vertex `v`. -/
def evalPlanBool (P : EncodedPlan) (v : ℕ) : Option ℕ :=
  (P.reverse.find? fun σ ↦ σ.1.contains v).map Prod.snd

/-- Evaluating the empty encoded plan returns `none`. -/
theorem evalPlanBool_nil (v : ℕ) : evalPlanBool [] v = none := by rfl

/-- Evaluating a singleton encoded plan at `v` yields `some σ.2` iff `v ∈ σ.1`. -/
theorem evalPlanBool_singleton (σ : EncodedStroke) (v : ℕ) :
    evalPlanBool [σ] v = if v ∈ σ.1 then some σ.2 else none := by
  unfold evalPlanBool
  by_cases hv : v ∈ σ.1 <;> simp [hv]

/-- Evaluating a concatenated encoded plan prefers the suffix over the prefix. -/
theorem evalPlanBool_append (P₁ P₂ : EncodedPlan) (v : ℕ) :
    evalPlanBool (P₁ ++ P₂) v = (evalPlanBool P₂ v).or (evalPlanBool P₁ v) := by
  unfold evalPlanBool
  rw [List.reverse_append, List.find?_append]
  cases P₂.reverse.find? fun σ ↦ σ.1.contains v <;> rfl

/-- If no stroke in `P` contains `v`, then `evalPlanBool P v = none`. -/
theorem evalPlanBool_eq_none_of_forall_notMem {P : EncodedPlan} {v : ℕ}
    (h : ∀ σ ∈ P, v ∉ σ.1) : evalPlanBool P v = none := by
  unfold evalPlanBool
  have hfind : (P.reverse.find? fun σ ↦ σ.1.contains v) = none := by
    rw [List.find?_eq_none]
    intro σ hσ
    cases hc : σ.1.contains v
    · simp
    · exact (h σ (List.mem_reverse.mp hσ) (List.contains_iff_mem.mp hc)).elim
  rw [hfind, Option.map_none]

/-- Exact agreement between `evalPlanBool` and `applyPlan (decodePlan G P) emptyPainting`. -/
theorem evalPlanBool_eq_applyPlan (G : Cslib.Complexity.Graph) (P : EncodedPlan)
    (v : {x // x ∈ G.vertices}) :
    evalPlanBool P v.1 = applyPlan (decodePlan G P) emptyPainting v := by
  induction P using List.reverseRecOn with
  | nil =>
    simp [evalPlanBool, decodePlan_nil, applyPlan_nil, emptyPainting_apply]
  | append_singleton Q σ ih =>
    unfold evalPlanBool at ih ⊢
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.find?_cons, decodePlan_append, decodePlan_cons, decodePlan_nil,
      applyPlan_append, applyPlan_cons, applyPlan_nil]
    by_cases hv : v.1 ∈ σ.1
    · have hcont : σ.1.contains v.1 = true := List.contains_iff_mem.mpr hv
      rw [hcont]
      exact (applyStroke_of_mem (show v ∈ (decodeStroke G σ).area from hv)).symm
    · have hcont : σ.1.contains v.1 = false := by
        cases h : σ.1.contains v.1
        · rfl
        · exact (hv (List.contains_iff_mem.mp h)).elim
      rw [hcont]
      exact ih.trans (applyStroke_of_notMem (show v ∉ (decodeStroke G σ).area from hv)).symm

/-- `evalPlanBool` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_evalPlanBool :
    ComputableInPolyTime (fun p : EncodedPlan × ℕ ↦ evalPlanBool p.1 p.2)
      (encPair encEncodedPlan encNat) (encOption encNat) := by
  unfold evalPlanBool
  have hfind : ComputableInPolyTime
      (fun p : EncodedPlan × ℕ ↦ p.1.reverse.find? fun σ ↦ σ.1.contains p.2)
      (encPair encEncodedPlan encNat) (encOption encEncodedStroke) := by
    refine ComputableInPolyTime.findWithInput
      ((ComputableInPolyTime.listReverse encEncodedStroke).comp
        (ComputableInPolyTime.fst encEncodedPlan encNat)) ?_
    fun_prop
  exact ComputableInPolyTime.optionMapWithInput hfind (by fun_prop)

/-- Compositional `fun_prop` rule for `evalPlanBool`. -/
@[fun_prop]
theorem computableInPolyTime_evalPlanBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {P : γ → EncodedPlan} {v : γ → ℕ}
    (hP : ComputableInPolyTime P enc encEncodedPlan)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x ↦ evalPlanBool (P x) (v x)) enc (encOption encNat) :=
  computableInPolyTime_evalPlanBool.comp (hP.prod hv)

/-- Computable verifier checking whether an `EncodedPlan` is a valid painting plan for `inst`. -/
def isValidPlanBool (inst : PaintingInstance) (P : EncodedPlan) : Bool :=
  !P.isEmpty &&
    P.all (fun σ ↦ isPaintingAreaBool inst.graph σ.1) &&
    inst.graph.distinctVertices.all fun v ↦ evalPlanBool P v == some (templateColor inst v)

/-- Semantic equivalence of `isValidPlanBool` and `IsPaintingPlan`. -/
theorem isValidPlanBool_eq_true_iff (inst : PaintingInstance) (P : EncodedPlan) :
    isValidPlanBool inst P = true ↔
      IsPaintingPlan inst.graph.induced inst.template (decodePlan inst.graph P) := by
  unfold isValidPlanBool
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.all_eq_true, isPaintingPlan_iff]
  constructor
  · rintro ⟨⟨hne, hareas⟩, hpaint⟩
    refine ⟨mt decodePlan_eq_nil_iff.mp hne, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := mem_decodePlan_iff.mp hτ
      exact (isPaintingAreaBool_eq_true_iff inst.graph σ.1).mp (hareas σ hσ)
    · funext v
      have hv := hpaint v.1 (inst.graph.mem_distinctVertices.mpr v.2)
      rw [beq_iff_eq, evalPlanBool_eq_applyPlan inst.graph P v,
        templateColor_eq_template inst v] at hv
      exact hv
  · rintro ⟨hne, hareas, hpaint⟩
    refine ⟨⟨mt decodePlan_eq_nil_iff.mpr hne, fun σ hσ ↦ ?_⟩, fun v hvV ↦ ?_⟩
    · exact (isPaintingAreaBool_eq_true_iff inst.graph σ.1).mpr
        (hareas (decodeStroke inst.graph σ) (mem_decodePlan_iff.mpr ⟨σ, hσ, rfl⟩))
    · have hvG : v ∈ inst.graph.vertices := inst.graph.mem_distinctVertices.mp hvV
      rw [beq_iff_eq, evalPlanBool_eq_applyPlan inst.graph P ⟨v, hvG⟩,
        templateColor_eq_template inst ⟨v, hvG⟩]
      exact congrFun hpaint ⟨v, hvG⟩

/-- `isValidPlanBool` is uniformly polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isValidPlanBool :
    ComputableInPolyTime (fun p : PaintingInstance × EncodedPlan ↦ isValidPlanBool p.1 p.2)
      (encPair encPaintingInstance encEncodedPlan) encBool := by
  unfold isValidPlanBool
  have hG : ComputableInPolyTime (fun p : PaintingInstance × EncodedPlan ↦ p.1.graph)
      (encPair encPaintingInstance encEncodedPlan) encGraph :=
    encPaintingInstance_graph_polyTime (ComputableInPolyTime.fst encPaintingInstance encEncodedPlan)
  have hV : ComputableInPolyTime
      (fun p : PaintingInstance × EncodedPlan ↦ p.1.graph.distinctVertices)
      (encPair encPaintingInstance encEncodedPlan) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hne : ComputableInPolyTime (fun p : PaintingInstance × EncodedPlan ↦ !p.2.isEmpty)
      (encPair encPaintingInstance encEncodedPlan) encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encEncodedStroke).comp
        (ComputableInPolyTime.snd encPaintingInstance encEncodedPlan))
  have hall1 : ComputableInPolyTime
      (fun p : PaintingInstance × EncodedPlan ↦
        p.2.all fun σ ↦ isPaintingAreaBool p.1.graph σ.1)
      (encPair encPaintingInstance encEncodedPlan) encBool :=
    ComputableInPolyTime.allWith
      (computableInPolyTime_isPaintingAreaBool_comp
        (ComputableInPolyTime.fst encGraph encEncodedStroke)
        ((ComputableInPolyTime.fst (encList encNat) encNat).comp
          (ComputableInPolyTime.snd encGraph encEncodedStroke)))
      hG (ComputableInPolyTime.snd encPaintingInstance encEncodedPlan)
  have hall2 : ComputableInPolyTime
      (fun p : PaintingInstance × EncodedPlan ↦
        p.1.graph.distinctVertices.all fun v ↦ evalPlanBool p.2 v == some (templateColor p.1 v))
      (encPair encPaintingInstance encEncodedPlan) encBool := by
    let encP := encPair encPaintingInstance encEncodedPlan
    refine ComputableInPolyTime.allWithInput hV ?_
    have hev : ComputableInPolyTime
        (fun r : (PaintingInstance × EncodedPlan) × ℕ ↦ evalPlanBool r.1.2 r.2)
        (encPair encP encNat) (encOption encNat) :=
      computableInPolyTime_evalPlanBool_comp
        ((ComputableInPolyTime.snd encPaintingInstance encEncodedPlan).comp
          (ComputableInPolyTime.fst encP encNat))
        (ComputableInPolyTime.snd encP encNat)
    have hsome : ComputableInPolyTime
        (fun r : (PaintingInstance × EncodedPlan) × ℕ ↦ some (templateColor r.1.1 r.2))
        (encPair encP encNat) (encOption encNat) :=
      (ComputableInPolyTime.optionSome encNat).comp
        (computableInPolyTime_templateColor_comp
          ((ComputableInPolyTime.fst encPaintingInstance encEncodedPlan).comp
            (ComputableInPolyTime.fst encP encNat))
          (ComputableInPolyTime.snd encP encNat))
    convert ComputableInPolyTime.decide_eq' hev hsome using 1
    funext r
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hall1) hall2

/-- Compositional `fun_prop` rule for `isValidPlanBool`. -/
@[fun_prop]
theorem computableInPolyTime_isValidPlanBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → PaintingInstance} {P : γ → EncodedPlan}
    (hinst : ComputableInPolyTime inst enc encPaintingInstance)
    (hP : ComputableInPolyTime P enc encEncodedPlan) :
    ComputableInPolyTime (fun x ↦ isValidPlanBool (inst x) (P x)) enc encBool :=
  computableInPolyTime_isValidPlanBool.comp (hinst.prod hP)

end ColorsAndPlans

end Papers.arxiv_2602_00690
