module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26538.SuperpathEntries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Correctness and Amortized Complexity of Superpath Deletion

This module proves correctness and runtime bounds for the Section 4.3 pointer and separator
operations (`main.tex:523-648, 709`) defined in `Papers.arxiv_2603_26538.SuperpathEntries`:

* `computeSuperpathIndexTimed_spec`: exact correctness of `pathsTo`, `lists`, `downPtrs`, and
  `suffixMap` (`scanBlock p.length (idx.suffixMap p)` returns all vertex-paths ending with `p`).
* `computeSuperpathIndexTimed_time_le`: `(computeSuperpathIndexTimed D).time ≤ (2 * N + 4) * 2^N`.
* `followDownPtrsTimed` / `deleteSuperpathsTimed`: concrete horizontal-scan + downward-pointer
  deletion of superpaths, with `deleteSuperpathsTimed_spec` and multi-call `scanBlock` bound
  `sum_scanBlock_length_le`.
-/

public section

namespace Papers.arxiv_2603_26538

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.DFS

/-! ### Correctness and `O(N · 2^N)` build bound for `computeSuperpathIndexTimed` -/

section Invariant

variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem filter_beq_map_of_nodup {α β : Type*} [DecidableEq α] {ls : List α}
    (hnd : ls.Nodup) (q : α) (f : α → β) :
    (ls.filter (fun p ↦ p == q)).map f = if q ∈ ls then [f q] else [] := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, beq_iff_eq, List.mem_cons]
    by_cases hxq : x = q
    · subst hxq
      have hnil : xs.filter (fun p ↦ p == x) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy hxy; exact hnd.1 ((beq_iff_eq.1 hxy) ▸ hy)
      simp [hnil]
    · simp only [hxq, ↓reduceIte, Ne.symm hxq, false_or]
      exact ih hnd.2

private structure TopoPtrInv (D : Digraph W) [DecidableRel D.Adj]
    (pref : List W) (st : SuperpathBuildState W) : Prop where
  nodup_paths : ∀ v, (st.pathsTo v).Nodup
  entries_eq : ∀ v, entriesPaths (st.lists v) = st.pathsTo v
  valid_lists : ∀ v, ValidEntryList (st.lists v)
  suffix_exact : ∀ v, SuffixScanExact (st.lists v)
  seps_pos : ∀ v n, .sep n ∈ st.lists v → 1 ≤ n
  paths_spec : ∀ v p, p ∈ st.pathsTo v ↔
    StDAG.IsVertexPath D p ∧ p.getLast? = some v ∧ ∀ x ∈ p.dropLast, x ∈ pref
  ptrs_done : ∀ u ∈ pref, ∀ q ∈ st.pathsTo u,
    st.downPtrs q = (digraphAdjList D u).map (fun v ↦ q ++ [v])
  ptrs_todo : ∀ q, (∀ u ∈ pref, q ∉ st.pathsTo u) → st.downPtrs q = []

private structure SuccStepInv (D : Digraph W) [DecidableRel D.Adj]
    (pref : List W) (u : W) (rem : List W) (st : SuperpathBuildState W) : Prop where
  nodup : ∀ w, (st.pathsTo w).Nodup
  entries : ∀ w, entriesPaths (st.lists w) = st.pathsTo w
  valid : ∀ w, ValidEntryList (st.lists w)
  suf : ∀ w, SuffixScanExact (st.lists w)
  seps : ∀ w n, .sep n ∈ st.lists w → 1 ≤ n
  u_full : ∀ p, p ∈ st.pathsTo u ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some u
  w_spec : ∀ w p, p ∈ st.pathsTo w →
    StDAG.IsVertexPath D p ∧ p.getLast? = some w ∧
    (∀ x ∈ p.dropLast, x ∈ pref ∨ (x = u ∧ w ∉ rem))

private theorem extendAlongEdgeWithPtrs_succInv (D : Digraph W) [DecidableRel D.Adj]
    {pref us : List W} {u v : W} {vs : List W}
    (htopo : IsTopologicalOrder (digraphAdjList D) (pref ++ u :: us))
    (hu_np : u ∉ pref) (hv_notin : v ∉ vs) (huv : D.Adj u v)
    (st : SuperpathBuildState W) (h : SuccStepInv D pref u (v :: vs) st) :
    let r := extendAlongEdgeWithPtrs u v st
    let st' := r.ret
    SuccStepInv D pref u vs st' ∧
    st'.pathsTo u = st.pathsTo u ∧
    (∀ q, st'.downPtrs q = st.downPtrs q ++ if q ∈ st.pathsTo u then [q ++ [v]] else []) ∧
    (∀ w p, p ∈ st'.pathsTo w ↔
      p ∈ st.pathsTo w ∨ (w = v ∧ ∃ q ∈ st.pathsTo u, p = q ++ [v])) ∧
    r.time ≤ 2 * ((st.pathsTo u).map List.length).sum := by
  have huv_ne : u ≠ v := fun heq ↦ by
    have hlt := idxOf_lt_of_adj htopo huv; rw [heq] at hlt; exact lt_irrefl _ hlt
  let r := extendAlongEdgeWithPtrs u v st
  let st' := r.ret
  have hst'_u : st'.pathsTo u = st.pathsTo u := by
    simp [st', r, extendAlongEdgeWithPtrs_ret, huv_ne]
  have hptrs_eq : ∀ q, st'.downPtrs q =
      st.downPtrs q ++ if q ∈ st.pathsTo u then [q ++ [v]] else [] := by
    intro q
    simp only [st', r, extendAlongEdgeWithPtrs_ret, extendEntriesStep_snd, h.entries u]
    convert congrArg (st.downPtrs q ++ ·) (filter_beq_map_of_nodup (h.nodup u) q _)
  have hpaths_eq : ∀ w p, p ∈ st'.pathsTo w ↔
      p ∈ st.pathsTo w ∨ (w = v ∧ ∃ q ∈ st.pathsTo u, p = q ++ [v]) := by
    intro w p
    simp only [st', r, extendAlongEdgeWithPtrs_ret]
    by_cases hwv : w = v
    · subst hwv; simp [eq_comm]
    · simp [hwv]
  have hl'_eq : ∀ w, st'.lists w =
      if w = v then st.lists v ++ (.sep 1 :: (st.lists u).map (extendEntry v)) else st.lists w := by
    intro w
    simp only [st', r, extendAlongEdgeWithPtrs_ret]
  have h_v : ∀ p, p ∈ st.pathsTo v →
      p = [v] ∨ (2 ≤ p.length ∧ p.dropLast.getLast? ≠ some u) := by
    intro p hp
    have hw := h.w_spec v p hp
    cases p with
    | nil => exact absurd rfl hw.1.ne_nil
    | cons a rest =>
      cases rest with
      | nil =>
        left; have := hw.2.1
        simp only [List.getLast?_singleton, Option.some.injEq] at this; rw [this]
      | cons b tl =>
        right; refine ⟨by simp, fun hgl ↦ ?_⟩
        have hne_dl : (a :: b :: tl).dropLast ≠ [] := by simp
        have hu_dl : u ∈ (a :: b :: tl).dropLast := by
          have := List.getLast_mem hne_dl
          rw [List.getLast?_eq_some_getLast hne_dl, Option.some.injEq] at hgl
          rwa [hgl] at this
        rcases hw.2.2 u hu_dl with hup | ⟨_, hv_notin_rem⟩
        · exact hu_np hup
        · exact hv_notin_rem List.mem_cons_self
  have hnodup' : ∀ w, (st'.pathsTo w).Nodup := by
    intro w
    simp only [st', r, extendAlongEdgeWithPtrs_ret]
    by_cases hwv : w = v
    · subst hwv; simp only [↓reduceIte]
      have hmap_nd : ((st.pathsTo u).map (· ++ [w])).Nodup :=
        (h.nodup u).map fun _ _ heq ↦ List.append_inj_left' heq rfl
      refine List.nodup_append.2 ⟨h.nodup w, hmap_nd, fun a ha b hb heq ↦ ?_⟩
      subst heq
      rcases List.mem_map.1 hb with ⟨q, hqu, rfl⟩
      have hq_spec := (h.u_full q).1 hqu
      have hq_ne := hq_spec.1.ne_nil
      have hq_gl : q.getLast hq_ne = u := by
        have := hq_spec.2
        rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at this
        exact this
      rcases h_v (q ++ [w]) ha with hsing | ⟨_, hne_u⟩
      · have : q.length + 1 = 1 := by simpa using congrArg List.length hsing
        exact hq_ne (List.eq_nil_of_length_eq_zero (by omega))
      · apply hne_u
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
        simp [List.getLast?_eq_some_getLast hq_ne, hq_gl]
    · simp [hwv, h.nodup w]
  have hentries' : ∀ w, entriesPaths (st'.lists w) = st'.pathsTo w := by
    intro w; rw [hl'_eq w]
    simp only [st', r, extendAlongEdgeWithPtrs_ret]
    by_cases hwv : w = v
    · subst hwv; simp [entriesPaths_append, entriesPaths_map_extendEntry, h.entries w, h.entries u]
    · simp [hwv, h.entries w]
  have hvalid' : ∀ w, ValidEntryList (st'.lists w) := by
    intro w; rw [hl'_eq w]
    by_cases hwv : w = v
    · subst hwv; simp only [↓reduceIte]
      exact validEntryList_append_sep (h.valid w) (validEntryList_map_extendEntry w (h.valid u))
    · simp [hwv, h.valid w]
  have hseps' : ∀ w n, .sep n ∈ st'.lists w → 1 ≤ n := by
    intro w n hn; rw [hl'_eq w] at hn
    by_cases hwv : w = v
    · subst hwv; simp only [↓reduceIte, List.mem_append, List.mem_cons, List.mem_map] at hn
      rcases hn with h1 | h1 | ⟨x, _, hx⟩
      · exact h.seps w n h1
      · cases h1; exact le_rfl
      · cases x with
        | path _ => simp [extendEntry_path] at hx
        | sep _ => simp [extendEntry_sep] at hx; omega
    · simp only [hwv, ↓reduceIte] at hn; exact h.seps w n hn
  have hsuf' : ∀ w, SuffixScanExact (st'.lists w) := by
    intro w; rw [hl'_eq w]
    by_cases hwv : w = v
    · subst hwv; simp only [↓reduceIte]
      refine suffixScanExact_append_sep_block (h.suf w)
        (suffixScanExact_map_extendEntry w (h.suf u)) (h.seps w)
        (fun n hn ↦ by
          rcases List.mem_map.1 hn with ⟨x, _, hx⟩
          cases x with
          | path _ => simp [extendEntry_path] at hx
          | sep _ => simp [extendEntry_sep] at hx; omega)
        (fun q hq ↦ by
          rw [entriesPaths_map_extendEntry, List.mem_map] at hq
          rcases hq with ⟨_, _, rfl⟩; simp)
        (fun q hq ↦ h_v q (h.entries w ▸ hq))
        (fun q hq ↦ by
          rw [entriesPaths_map_extendEntry, h.entries u, List.mem_map] at hq
          rcases hq with ⟨q₀, hq₀, rfl⟩
          have hq₀_spec := (h.u_full q₀).1 hq₀
          have hpos : 1 ≤ q₀.length := List.length_pos_iff.2 hq₀_spec.1.ne_nil
          refine ⟨by simp; omega, ?_⟩
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          simpa using hq₀_spec.2)
    · simp [hwv, h.suf w]
  have hu_full' : ∀ p, p ∈ st'.pathsTo u ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some u := by
    intro p; rw [hst'_u, h.u_full p]
  have hw_spec' : ∀ w p, p ∈ st'.pathsTo w →
      StDAG.IsVertexPath D p ∧ p.getLast? = some w ∧
      (∀ x ∈ p.dropLast, x ∈ pref ∨ (x = u ∧ w ∉ vs)) := by
    intro w p hp
    rcases (hpaths_eq w p).1 hp with hp0 | ⟨hwv, q, hqu, rfl⟩
    · have hw := h.w_spec w p hp0
      refine ⟨hw.1, hw.2.1, fun x hx ↦ ?_⟩
      rcases hw.2.2 x hx with hxp | ⟨rfl, hnr⟩
      · exact Or.inl hxp
      · exact Or.inr ⟨rfl, fun hmem ↦ hnr (List.mem_cons_of_mem v hmem)⟩
    · subst w
      have hq := (h.u_full q).1 hqu
      have hch : (q ++ [v]).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hq.1.isChain, List.isChain_singleton v, fun a ha b hb ↦ ?_⟩
        rw [hq.2, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact huv
      refine ⟨⟨List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil _ _), hch⟩, by simp,
        fun x hx ↦ ?_⟩
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hx
      simp only [List.dropLast_singleton, List.append_nil] at hx
      have hq_ne := hq.1.ne_nil
      have hq_gl : q.getLast hq_ne = u := by
        have := hq.2; rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at this
        exact this
      have hq_split : q = q.dropLast ++ [u] := by
        conv_lhs => rw [← List.dropLast_append_getLast hq_ne, hq_gl]
      rw [hq_split, List.mem_append, List.mem_singleton] at hx
      rcases hx with hxdl | rfl
      · rcases (h.w_spec u q hqu).2.2 x hxdl with hxp | ⟨rfl, _⟩
        · exact Or.inl hxp
        · exact Or.inr ⟨rfl, hv_notin⟩
      · exact Or.inr ⟨rfl, hv_notin⟩
  have htime' : r.time ≤ 2 * ((st.pathsTo u).map List.length).sum := by
    have hsep := countP_isSep_succ_le_entriesPaths_length (h.valid u)
    rw [h.entries u] at hsep
    have hlen_le_sum : (st.pathsTo u).length ≤ ((st.pathsTo u).map List.length).sum := by
      have haux : ∀ (ps : List (List W)), (∀ p ∈ ps, 1 ≤ p.length) →
          ps.length ≤ (ps.map List.length).sum := by
        intro ps hpos
        induction ps with
        | nil => simp
        | cons a as iha =>
          have ha := hpos a (by simp)
          have has := iha fun b hb ↦ hpos b (by simp [hb])
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact haux (st.pathsTo u) fun p hp ↦ List.length_pos_iff.2 ((h.w_spec u p hp).1.ne_nil)
    have htr : r.time = (extendEntriesStep v (st.lists u) st.downPtrs).time + 1 :=
      extendAlongEdgeWithPtrs_time u v st
    rw [htr, extendEntriesStep_time, sum_entryExtendCost_eq, h.entries u]
    omega
  exact ⟨⟨hnodup', hentries', hvalid', hsuf', hseps', hu_full', hw_spec'⟩,
    hst'_u, hptrs_eq, hpaths_eq, htime'⟩

private theorem processSuccessorsWithPtrs_succInv (D : Digraph W) [DecidableRel D.Adj]
    {pref us : List W} {u : W}
    (htopo : IsTopologicalOrder (digraphAdjList D) (pref ++ u :: us))
    (hu_np : u ∉ pref) (succs : List W) (hnd_s : succs.Nodup)
    (hs_adj : ∀ v ∈ succs, D.Adj u v)
    (st : SuperpathBuildState W) (h : SuccStepInv D pref u succs st) :
    let r := processSuccessorsWithPtrs u succs st
    let st' := r.ret
    SuccStepInv D pref u [] st' ∧
    st'.pathsTo u = st.pathsTo u ∧
    (∀ q, st'.downPtrs q =
      st.downPtrs q ++ if q ∈ st.pathsTo u then succs.map (fun v ↦ q ++ [v]) else []) ∧
    (∀ w p, p ∈ st'.pathsTo w ↔
      p ∈ st.pathsTo w ∨ (w ∈ succs ∧ ∃ q ∈ st.pathsTo u, p = q ++ [w])) ∧
    r.time ≤ succs.length * (2 * ((st.pathsTo u).map List.length).sum) := by
  induction succs generalizing st with
  | nil => simp [processSuccessorsWithPtrs_nil, h]
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd_s
    have huv := hs_adj v List.mem_cons_self
    have hstep := extendAlongEdgeWithPtrs_succInv D htopo hu_np hnd_s.1 huv st h
    set r1 := extendAlongEdgeWithPtrs u v st
    set st1 := r1.ret
    have hrec := ih hnd_s.2 (fun w hw ↦ hs_adj w (List.mem_cons_of_mem v hw)) st1 hstep.1
    dsimp only
    rw [processSuccessorsWithPtrs_cons, TimeM.ret_bind]
    refine ⟨hrec.1, hrec.2.1.trans hstep.2.1, ?_, ?_, ?_⟩
    · intro q
      rw [hrec.2.2.1 q, hstep.2.2.1 q, hstep.2.1]
      by_cases hqu : q ∈ st.pathsTo u <;> simp [hqu, List.append_assoc]
    · intro w p
      rw [hrec.2.2.2.1 w p, hstep.2.2.2.1 w p, hstep.2.1]
      by_cases hwv : w = v
      · subst hwv; simp [hnd_s.1]
      · simp [hwv]
    · have htime_eq : (do
          let st' ← extendAlongEdgeWithPtrs u v st
          processSuccessorsWithPtrs u vs st').time =
          r1.time + (processSuccessorsWithPtrs u vs st1).time := rfl
      have hrt := hrec.2.2.2.2
      rw [hstep.2.1] at hrt
      have hst1 := hstep.2.2.2.2
      have hmul : (v :: vs).length * (2 * ((st.pathsTo u).map List.length).sum) =
          2 * ((st.pathsTo u).map List.length).sum +
          vs.length * (2 * ((st.pathsTo u).map List.length).sum) := by
        simp only [List.length_cons]; ring
      rw [htime_eq, hmul]
      exact Nat.add_le_add hst1 hrt

private theorem processTopoOrderWithPtrs_inv (D : Digraph W) [DecidableRel D.Adj]
    (_hacyc : Relation.Acyclic D.Adj) :
    ∀ (pref suf : List W) (st : SuperpathBuildState W),
      IsTopologicalOrder (digraphAdjList D) (pref ++ suf) →
      TopoPtrInv D pref st →
      let r := processTopoOrderWithPtrs D suf st
      let st' := r.ret
      TopoPtrInv D (pref ++ suf) st' ∧
      r.time ≤ 2 * (suf.map (fun u ↦ (digraphAdjList D u).length *
        ((st'.pathsTo u).map List.length).sum)).sum := by
  intro pref suf
  induction suf generalizing pref with
  | nil => intro st _ hinv; simpa [processTopoOrderWithPtrs_nil] using hinv
  | cons u us ih =>
    intro st htopo hinv
    have hu_np : u ∉ pref :=
      fun hu ↦ (List.nodup_append.1 htopo.nodup).2.2 u hu u List.mem_cons_self rfl
    have hu_full : ∀ p, p ∈ st.pathsTo u ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some u := by
      intro p
      rw [hinv.paths_spec u p]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hp, hlast⟩ ↦ ⟨hp, hlast, fun x hx ↦ ?_⟩⟩
      have hlt_xu : (pref ++ u :: us).idxOf x < (pref ++ u :: us).idxOf u := by
        have hp_pw := List.isChain_iff_pairwise.1 (isChain_idxOf_lt_of_isVertexPath htopo hp)
        have hne := hp.ne_nil
        have hl : p.getLast hne = u := by
          rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast; exact hlast
        have hpsplit : p = p.dropLast ++ [u] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne, hl]
        rw [hpsplit, List.pairwise_append] at hp_pw
        exact hp_pw.2.2 x hx u List.mem_cons_self
      rcases List.mem_append.1 (htopo.mem x) with hxp | hxus
      · exact hxp
      · exfalso
        have h1 : (pref ++ u :: us).idxOf u = pref.length := by
          rw [List.idxOf_append_of_notMem hu_np, List.idxOf_cons_self]; omega
        have hx_np : x ∉ pref :=
          fun hxp ↦ (List.nodup_append.1 htopo.nodup).2.2 x hxp x hxus rfl
        have h2 : pref.length ≤ (pref ++ u :: us).idxOf x := by
          rw [List.idxOf_append_of_notMem hx_np]; omega
        omega
    have hsucc := processSuccessorsWithPtrs_succInv D htopo hu_np (digraphAdjList D u)
      (nodup_digraphAdjList D u) (fun v hv ↦ (edge_digraphAdjList_iff D u v).1 hv) st
      ⟨hinv.nodup_paths, hinv.entries_eq, hinv.valid_lists, hinv.suffix_exact, hinv.seps_pos,
        hu_full, fun w p hp ↦ by
          have hw := (hinv.paths_spec w p).1 hp
          exact ⟨hw.1, hw.2.1, fun x hx ↦ Or.inl (hw.2.2 x hx)⟩⟩
    set r1 := processSuccessorsWithPtrs u (digraphAdjList D u) st
    set st1 := r1.ret
    have hinv1 : TopoPtrInv D (pref ++ [u]) st1 := by
      refine ⟨hsucc.1.nodup, hsucc.1.entries, hsucc.1.valid, hsucc.1.suf, hsucc.1.seps,
        ?_, ?_, ?_⟩
      · intro v p
        rw [hsucc.2.2.2.1 v p, hinv.paths_spec v p]
        constructor
        · rintro (⟨hp, hl, hdl⟩ | ⟨hv_adj, q, hqu, rfl⟩)
          · exact ⟨hp, hl, fun x hx ↦ List.mem_append_left [u] (hdl x hx)⟩
          · have hq := (hu_full q).1 hqu
            have hadj : D.Adj u v := (edge_digraphAdjList_iff D u v).1 hv_adj
            have hch : (q ++ [v]).IsChain D.Adj := by
              rw [List.isChain_append]
              refine ⟨hq.1.isChain, List.isChain_singleton v, fun a ha b hb ↦ ?_⟩
              rw [hq.2, Option.mem_def, Option.some.injEq] at ha
              rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              rw [← ha, ← hb]; exact hadj
            refine ⟨⟨List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil _ _), hch⟩,
              by simp, fun x hx ↦ ?_⟩
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hx
            simp only [List.dropLast_singleton, List.append_nil] at hx
            have hq_ne := hq.1.ne_nil
            have hq_gl : q.getLast hq_ne = u := by
              have := hq.2; rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at this
              exact this
            have hq_split : q = q.dropLast ++ [u] := by
              conv_lhs => rw [← List.dropLast_append_getLast hq_ne, hq_gl]
            rw [hq_split, List.mem_append, List.mem_singleton] at hx
            rcases hx with hxdl | rfl
            · exact List.mem_append_left [u] (((hinv.paths_spec u q).1 hqu).2.2 x hxdl)
            · exact List.mem_append_right pref List.mem_cons_self
        · rintro ⟨hp, hl, hdl⟩
          by_cases hu_mem : u ∈ p.dropLast
          · right
            have hne := hp.ne_nil
            have hdl_ne : p.dropLast ≠ [] := fun h0 ↦ by simp [h0] at hu_mem
            have hp_split : p = p.dropLast ++ [v] := by
              have hgl : p.getLast hne = v := by
                rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl; exact hl
              conv_lhs => rw [← List.dropLast_append_getLast hne, hgl]
            have hdl_ch : p.dropLast.IsChain D.Adj := by
              have := hp.isChain; rw [hp_split, List.isChain_append] at this; exact this.1
            have hdl_vp : StDAG.IsVertexPath D p.dropLast := ⟨hdl_ne, hdl_ch⟩
            have hdl_last : p.dropLast.getLast hdl_ne = u := by
              set w := p.dropLast.getLast hdl_ne
              by_contra hwu
              have hpw := List.isChain_iff_pairwise.1
                (isChain_idxOf_lt_of_isVertexPath htopo hdl_vp)
              have hdl_split : p.dropLast = p.dropLast.dropLast ++ [w] :=
                (List.dropLast_append_getLast hdl_ne).symm
              have hu_prev : u ∈ p.dropLast.dropLast := by
                have := hu_mem
                rw [hdl_split, List.mem_append, List.mem_singleton] at this
                exact this.resolve_right (Ne.symm hwu)
              rw [hdl_split, List.pairwise_append] at hpw
              have hlt := hpw.2.2 u hu_prev w List.mem_cons_self
              have hw_in : w ∈ pref := by
                have := hdl w (List.getLast_mem hdl_ne)
                rw [List.mem_append, List.mem_singleton] at this
                exact this.resolve_right hwu
              have h1 : (pref ++ u :: us).idxOf u = pref.length := by
                rw [List.idxOf_append_of_notMem hu_np, List.idxOf_cons_self]; omega
              have h2 : (pref ++ u :: us).idxOf w < pref.length := by
                rw [List.idxOf_append_of_mem hw_in]; exact List.idxOf_lt_length_iff.2 hw_in
              omega
            have hadj_uv : D.Adj u v := by
              have hch := List.isChain_append.1 (hp_split ▸ hp.isChain)
              exact hch.2.2 u (by rw [List.getLast?_eq_some_getLast hdl_ne, hdl_last]; rfl)
                v (by simp)
            refine ⟨(edge_digraphAdjList_iff D u v).2 hadj_uv, p.dropLast,
              (hu_full p.dropLast).2 ⟨hdl_vp, ?_⟩, hp_split⟩
            rw [List.getLast?_eq_some_getLast hdl_ne, hdl_last]
          · left; refine ⟨hp, hl, fun x hx ↦ ?_⟩
            have := hdl x hx; rw [List.mem_append, List.mem_singleton] at this
            exact this.resolve_right (fun hxu ↦ hu_mem (hxu ▸ hx))
      · intro w hw q hq
        rw [hsucc.2.2.1 q]
        rcases List.mem_append.1 hw with hwp | hwu
        · have hw_ne : w ≠ u := fun h ↦ hu_np (h ▸ hwp)
          have hq_prev : q ∈ st.pathsTo w := by
            rcases (hsucc.2.2.2.1 w q).1 hq with h0 | ⟨hw_adj, _, _, _⟩
            · exact h0
            · exfalso
              have hlt := idxOf_lt_of_adj htopo ((edge_digraphAdjList_iff D u w).1 hw_adj)
              have h1 : (pref ++ u :: us).idxOf u = pref.length := by
                rw [List.idxOf_append_of_notMem hu_np, List.idxOf_cons_self]; omega
              have h2 : (pref ++ u :: us).idxOf w < pref.length := by
                rw [List.idxOf_append_of_mem hwp]; exact List.idxOf_lt_length_iff.2 hwp
              omega
          have hq_nu : q ∉ st.pathsTo u := by
            intro hqu
            have h1 := ((hinv.paths_spec w q).1 hq_prev).2.1
            have h2 := ((hinv.paths_spec u q).1 hqu).2.1
            rw [h1, Option.some.injEq] at h2; exact hw_ne h2
          simp [hinv.ptrs_done w hwp q hq_prev, hq_nu]
        · have hwu' : w = u := List.mem_singleton.1 hwu
          subst w
          rw [hsucc.2.1] at hq
          have hq_none : ∀ w' ∈ pref, q ∉ st.pathsTo w' := by
            intro w' hw' hqw'
            have h1 := ((hinv.paths_spec u q).1 hq).2.1
            have h2 := ((hinv.paths_spec w' q).1 hqw').2.1
            rw [h1, Option.some.injEq] at h2; exact hu_np (h2 ▸ hw')
          simp [hinv.ptrs_todo q hq_none, hq]
      · intro q hq_none
        rw [hsucc.2.2.1 q]
        have hq_prev : ∀ w ∈ pref, q ∉ st.pathsTo w := fun w hw hqw ↦
          hq_none w (List.mem_append_left [u] hw) ((hsucc.2.2.2.1 w q).2 (Or.inl hqw))
        have hq_nu : q ∉ st.pathsTo u := fun hqu ↦
          hq_none u (List.mem_append_right pref List.mem_cons_self) (hsucc.2.1 ▸ hqu)
        simp [hinv.ptrs_todo q hq_prev, hq_nu]
    have htopo' : IsTopologicalOrder (digraphAdjList D) ((pref ++ [u]) ++ us) := by
      simpa [List.append_assoc] using htopo
    have hrec := ih (pref ++ [u]) st1 htopo' hinv1
    have hsum_u_eq : ((st.pathsTo u).map List.length).sum =
        (((processTopoOrderWithPtrs D us st1).ret.pathsTo u).map List.length).sum := by
      have htf : (st.pathsTo u).toFinset =
          ((processTopoOrderWithPtrs D us st1).ret.pathsTo u).toFinset := by
        ext p
        simp only [List.mem_toFinset, hrec.1.paths_spec u p, hu_full p]
        refine ⟨fun ⟨hp, hl⟩ ↦ ⟨hp, hl, fun x hx ↦ ?_⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
        have hx1 := ((hinv.paths_spec u p).1 ((hu_full p).2 ⟨hp, hl⟩)).2.2 x hx
        exact List.mem_append_left us (List.mem_append_left [u] hx1)
      rw [← List.sum_toFinset _ (hinv.nodup_paths u),
        ← List.sum_toFinset _ (hrec.1.nodup_paths u), htf]
    dsimp only
    rw [processTopoOrderWithPtrs_cons, TimeM.ret_bind]
    refine ⟨by simpa [List.append_assoc] using hrec.1, ?_⟩
    have htime_eq : (do
        let st' ← processSuccessorsWithPtrs u (digraphAdjList D u) st
        processTopoOrderWithPtrs D us st').time =
        (processSuccessorsWithPtrs u (digraphAdjList D u) st).time +
        (processTopoOrderWithPtrs D us
          (processSuccessorsWithPtrs u (digraphAdjList D u) st).ret).time := by
      simp only [TimeM.time_bind]
    have hr1_le := hsucc.2.2.2.2
    rw [hsum_u_eq] at hr1_le
    have hrec_le := hrec.2
    dsimp only [r1, st1] at hr1_le hrec_le
    change (do
        let st' ← processSuccessorsWithPtrs u (digraphAdjList D u) st
        processTopoOrderWithPtrs D us st').time ≤ _
    rw [htime_eq]
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h2 : (digraphAdjList D u).length *
        (2 * (((processTopoOrderWithPtrs D us (processSuccessorsWithPtrs u
          (digraphAdjList D u) st).ret).ret.pathsTo u).map List.length).sum) =
        2 * ((digraphAdjList D u).length *
        (((processTopoOrderWithPtrs D us (processSuccessorsWithPtrs u
          (digraphAdjList D u) st).ret).ret.pathsTo u).map List.length).sum) := by ring
    omega

private theorem initBuildState_inv (D : Digraph W) [DecidableRel D.Adj] :
    TopoPtrInv D [] (initBuildStateLoop Finset.univ.toList
      { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).ret := by
  rw [initBuildStateLoop_ret]
  refine ⟨fun v ↦ by simp, fun v ↦ by simp, fun v ↦ by simp [validEntryList_singleton],
    fun v ↦ by simp [suffixScanExact_singleton], fun v n hn ↦ by simp at hn, ?_,
    fun u hu ↦ by simp at hu, fun _ _ ↦ rfl⟩
  intro v p
  simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte, List.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton v⟩, rfl, fun _ h ↦ by simp at h⟩
  · rintro ⟨hp, hlast, hdl⟩
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons a rest =>
      cases rest with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; rw [hlast]
      | cons _ _ => exact absurd (hdl a (by simp)) (by simp)

/-- Full specification of `computeSuperpathIndexTimed`: matches `computeAllVertexPathsTimed`,
preserves structural invariants, and yields exact horizontal suffix-scan & downward-pointer
specifications. -/
theorem computeSuperpathIndexTimed_spec (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    let idx := (computeSuperpathIndexTimed D).ret
    (∀ v, (idx.pathsTo v).Nodup ∧
      ∀ p, p ∈ idx.pathsTo v ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some v) ∧
    (∀ v, entriesPaths (idx.lists v) = idx.pathsTo v) ∧
    (∀ v, ValidEntryList (idx.lists v)) ∧
    (∀ p (_hp : StDAG.IsVertexPath D p),
      NoAdjSeps (idx.suffixMap p) ∧
      (scanBlock p.length (idx.suffixMap p)).Nodup ∧
      ∀ q, q ∈ scanBlock p.length (idx.suffixMap p) ↔
        StDAG.IsVertexPath D q ∧ q.getLast? = p.getLast? ∧ p <:+ q) ∧
    (∀ q (hq : StDAG.IsVertexPath D q) q',
      q' ∈ idx.downPtrs q ↔ ∃ v, D.Adj (q.getLast hq.ne_nil) v ∧ q' = q ++ [v]) ∧
    (∀ q, (idx.downPtrs q).length ≤ Fintype.card W) := by
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hfull := processTopoOrderWithPtrs_inv D hacyc [] (dagTopoOrder D) _
    htopo (initBuildState_inv D)
  set built := (processTopoOrderWithPtrs D (dagTopoOrder D) _).ret
  have hinv := hfull.1
  have hpaths : ∀ v, (built.pathsTo v).Nodup ∧
      ∀ p, p ∈ built.pathsTo v ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some v := by
    intro v
    refine ⟨hinv.nodup_paths v, fun p ↦ ?_⟩
    rw [hinv.paths_spec v p]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hp, hl⟩ ↦ ⟨hp, hl, fun x _ ↦ htopo.mem x⟩⟩
  have hdisj : ∀ u v, u ≠ v → ∀ p, .path p ∈ built.lists u → .path p ∉ built.lists v := by
    intro u v huv p hu hv
    rw [← mem_entriesPaths_iff_mem_path, hinv.entries_eq u] at hu
    rw [← mem_entriesPaths_iff_mem_path, hinv.entries_eq v] at hv
    have h1 := ((hpaths u).2 p).1 hu |>.2
    have h2 := ((hpaths v).2 p).1 hv |>.2
    rw [h1, Option.some.injEq] at h2
    exact huv h2
  have hnd_entries : ∀ u, (entriesPaths (built.lists u)).Nodup := by
    intro u; rw [hinv.entries_eq u]; exact (hpaths u).1
  have hsuf_map : ∀ p (hp : StDAG.IsVertexPath D p),
      NoAdjSeps ((buildSuffixMapLoop built.lists Finset.univ.toList (fun _ ↦ [])).ret p) ∧
      (scanBlock p.length
        ((buildSuffixMapLoop built.lists Finset.univ.toList (fun _ ↦ [])).ret p)).Nodup ∧
      ∀ q, q ∈ scanBlock p.length
          ((buildSuffixMapLoop built.lists Finset.univ.toList (fun _ ↦ [])).ret p) ↔
        StDAG.IsVertexPath D q ∧ q.getLast? = p.getLast? ∧ p <:+ q := by
    intro p hp
    set u := p.getLast hp.ne_nil
    have hpu : p ∈ built.pathsTo u :=
      ((hpaths u).2 p).2 ⟨hp, List.getLast?_eq_some_getLast hp.ne_nil⟩
    have hpu_l : .path p ∈ built.lists u :=
      mem_entriesPaths_iff_mem_path.1 (by rw [hinv.entries_eq u]; exact hpu)
    rcases buildSuffixMapLoop_ret_of_mem hdisj hnd_entries (Finset.nodup_toList Finset.univ)
      (Finset.mem_toList.2 (Finset.mem_univ u)) hpu_l (fun _ ↦ []) with
      ⟨pref, suf, heq, hhead, hret⟩
    cases suf with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [hret]
      have hno : NoAdjSeps (.path p :: xs) :=
        noAdjSeps_of_append_right (heq ▸ (hinv.valid_lists u).noAdj)
      have hnd_xs : (entriesPaths (.path p :: xs)).Nodup := by
        have := heq ▸ hnd_entries u
        rw [entriesPaths_append] at this
        exact (List.nodup_append.1 this).2.1
      have hsub_nodup : (scanBlock p.length (.path p :: xs)).Nodup :=
        nodup_scanBlock_of_nodup_entriesPaths p.length (.path p :: xs) hnd_xs
      refine ⟨hno, hsub_nodup, fun q ↦ ?_⟩
      rw [mem_scanBlock_of_suffixScanExact (hinv.suffix_exact u) heq q,
        hinv.entries_eq u, ((hpaths u).2 q)]
      simp only [u, List.getLast?_eq_some_getLast hp.ne_nil]
      tauto
  have hptrs_all : ∀ q (hq : StDAG.IsVertexPath D q) q',
      q' ∈ built.downPtrs q ↔ ∃ v, D.Adj (q.getLast hq.ne_nil) v ∧ q' = q ++ [v] := by
    intro q hq q'
    set u := q.getLast hq.ne_nil
    have hqu : q ∈ built.pathsTo u :=
      ((hpaths u).2 q).2 ⟨hq, List.getLast?_eq_some_getLast hq.ne_nil⟩
    have hu_in : u ∈ ([] ++ dagTopoOrder D) := by simpa using htopo.mem u
    rw [hinv.ptrs_done u hu_in q hqu, List.mem_map]
    exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨v, (edge_digraphAdjList_iff D u v).1 hv, hq.symm⟩,
      fun ⟨v, hv, hq⟩ ↦ ⟨v, (edge_digraphAdjList_iff D u v).2 hv, hq.symm⟩⟩
  have hptrs_len : ∀ q, (built.downPtrs q).length ≤ Fintype.card W := by
    intro q
    by_cases hex : ∃ u ∈ ([] ++ dagTopoOrder D), q ∈ built.pathsTo u
    · rcases hex with ⟨u, hu, hqu⟩
      rw [hinv.ptrs_done u hu q hqu, List.length_map]
      rw [← List.toFinset_card_of_nodup (nodup_digraphAdjList D u)]
      exact Finset.card_le_univ _
    · push Not at hex
      rw [hinv.ptrs_todo q hex]
      simp
  dsimp only
  rw [computeSuperpathIndexTimed_ret D]
  exact ⟨hpaths, hinv.entries_eq, hinv.valid_lists, hsuf_map, hptrs_all, hptrs_len⟩

/-- Runtime bound for `computeSuperpathIndexTimed` (`main.tex:690, 1112`):
`(computeSuperpathIndexTimed D).time ≤ (2 * N + 4) * 2^N`. -/
theorem computeSuperpathIndexTimed_time_le (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) :
    (computeSuperpathIndexTimed D).time ≤
      (2 * Fintype.card W + 4) * 2 ^ Fintype.card W := by
  set N := Fintype.card W
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  have hfull := processTopoOrderWithPtrs_inv D hacyc [] (dagTopoOrder D) _
    htopo (initBuildState_inv D)
  set built := (processTopoOrderWithPtrs D (dagTopoOrder D) _).ret
  have hinv := hfull.1
  have hpaths : ∀ v, (built.pathsTo v).Nodup ∧
      ∀ p, p ∈ built.pathsTo v ↔ StDAG.IsVertexPath D p ∧ p.getLast? = some v := by
    intro v
    refine ⟨hinv.nodup_paths v, fun p ↦ ?_⟩
    rw [hinv.paths_spec v p]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hp, hl⟩ ↦ ⟨hp, hl, fun x _ ↦ htopo.mem x⟩⟩
  set mEdges := (Finset.univ.filter (fun e : W × W ↦ D.Adj e.1 e.2)).card
  have h2m_le : 2 * mEdges + N ≤ N * N := by
    have hinj : Function.Injective (fun e : { e : W × W // D.Adj e.1 e.2 } ↦
        ((dagTopoOrder D).idxOf e.1.1, (dagTopoOrder D).idxOf e.1.2)) := by
      intro ⟨a, _⟩ ⟨b, _⟩ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> exact idxOf_injective_of_isTopologicalOrder htopo
        (by first | exact heq.1 | exact heq.2)
    let ltPairs : Finset (ℕ × ℕ) :=
      (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.1 < p.2)
    let gtPairs : Finset (ℕ × ℕ) :=
      (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.2 < p.1)
    let diagPairs : Finset (ℕ × ℕ) := (Finset.range N).image (fun i ↦ (i, i))
    have hsub : (Finset.univ : Finset { e : W × W // D.Adj e.1 e.2 }).image
        (fun e ↦ ((dagTopoOrder D).idxOf e.1.1, (dagTopoOrder D).idxOf e.1.2)) ⊆ ltPairs := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨⟨⟨u, v⟩, hadj⟩, _, rfl⟩
      have hlen := length_eq_card_of_isTopologicalOrder htopo
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ?_,
        Finset.mem_range.2 ?_⟩, idxOf_lt_of_adj htopo hadj⟩
      · exact Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.2 (htopo.mem u)) hlen
      · exact Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.2 (htopo.mem v)) hlen
    have hdisj : Disjoint ltPairs gtPairs := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [ltPairs, gtPairs, Finset.mem_filter] at h1 h2; omega
    have hdisj_diag : Disjoint (ltPairs ∪ gtPairs) diagPairs := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [ltPairs, gtPairs, diagPairs, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image] at h1 h2
      rcases h2 with ⟨i, _, hi⟩
      cases hi
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    have hunion_sub : (ltPairs ∪ gtPairs) ∪ diagPairs ⊆ Finset.range N ×ˢ Finset.range N := by
      intro ⟨a, b⟩ h
      simp only [ltPairs, gtPairs, diagPairs, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, Finset.mem_product, Finset.mem_range] at h ⊢
      rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨i, hi, heq⟩
      · exact h1
      · exact h1
      · cases heq; exact ⟨hi, hi⟩
    have hbij : gtPairs.card = ltPairs.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq; cases heq; rfl
      · intro ⟨a, b⟩ h
        simp only [ltPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
        exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_range.2 h.1.2, Finset.mem_range.2 h.1.1⟩, h.2⟩, rfl⟩
    have hdiag_card : diagPairs.card = N := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by cases h; rfl), Finset.card_range]
    have htot := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_diag, Finset.card_union_of_disjoint hdisj,
      hbij, hdiag_card, Finset.card_product, Finset.card_range] at htot
    have hm_card : mEdges = (Finset.univ : Finset { e : W × W // D.Adj e.1 e.2 }).card := by
      symm
      refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
      · intro ⟨e, he⟩ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
      · intro ⟨a, _⟩ _ ⟨b, _⟩ _ h; subst h; rfl
      · intro e he; exact ⟨⟨e, (Finset.mem_filter.1 he).2⟩, Finset.mem_univ _, rfl⟩
    have hm_le_lt : mEdges ≤ ltPairs.card := by
      rw [hm_card, ← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsub
    omega
  have hN_edges_le : N + mEdges ≤ 2 ^ N := by
    by_cases hpos : 1 ≤ N
    · have hle_pow : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 2 * m + n ≤ n * n → n + m ≤ 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ih =>
          intro m hm
          cases k with
          | zero => simp at hm ⊢; omega
          | succ r =>
            have hk1 : r + 2 ≤ 2 ^ (r + 1) := by
              clear hm ih
              induction r with
              | zero => simp
              | succ t iht => rw [pow_succ]; omega
            by_cases hmk : r + 1 ≤ m
            · set m' := m - (r + 1)
              have hm_eq : m = m' + (r + 1) := by omega
              rw [hm_eq] at hm
              have hsub := ih (by omega) m' (by nlinarith)
              rw [pow_succ]; omega
            · rw [pow_succ]; omega
      exact hle_pow N hpos mEdges h2m_le
    · have hN0 : N = 0 := by omega
      have : IsEmpty W := Fintype.card_eq_zero_iff.1 hN0
      have hm0 : mEdges = 0 := by
        simp [mEdges]
      simp [hN0, hm0]
  have htf_all : ∀ u : W, (built.pathsTo u).toFinset =
      ((computeAllVertexPathsTimed D).ret u).toFinset := by
    intro u; ext p
    rw [List.mem_toFinset, List.mem_toFinset, (hpaths u).2 p,
      (mem_computeAllVertexPaths_iff D hacyc u).2 p]
  have hsum_paths : ∑ u : W, (digraphAdjList D u).length *
      ((built.pathsTo u).map List.length).sum ≤ vertexPathWorstCaseOps N := by
    have hcongr : ∀ u : W, ((built.pathsTo u).map List.length).sum =
        (((computeAllVertexPathsTimed D).ret u).map List.length).sum := by
      intro u
      rw [← List.sum_toFinset _ (hpaths u).1,
        ← List.sum_toFinset _ (mem_computeAllVertexPaths_iff D hacyc u).1, htf_all u]
    calc ∑ u : W, (digraphAdjList D u).length * ((built.pathsTo u).map List.length).sum
        = ∑ u : W, (digraphAdjList D u).length *
            (((computeAllVertexPathsTimed D).ret u).map List.length).sum :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hcongr u]
      _ ≤ vertexPathWorstCaseOps N := sum_length_computeAllVertexPaths_le D hacyc
  have htopo_time : (processTopoOrderWithPtrs D (dagTopoOrder D)
      (initBuildStateLoop (Finset.univ : Finset W).toList
        { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).ret).time ≤
      2 * vertexPathWorstCaseOps N := by
    have huniv : (dagTopoOrder D).toFinset = Finset.univ := by
      ext v; simp [htopo.mem v]
    have hsum_eq : ((dagTopoOrder D).map (fun u ↦ (digraphAdjList D u).length *
        ((built.pathsTo u).map List.length).sum)).sum =
        ∑ u : W, (digraphAdjList D u).length * ((built.pathsTo u).map List.length).sum := by
      rw [← List.sum_toFinset _ htopo.nodup, huniv]
    have hrec := hfull.2
    rw [hsum_eq] at hrec
    exact le_trans hrec (Nat.mul_le_mul_left 2 hsum_paths)
  have hsuf_time : (buildSuffixMapLoop built.lists (Finset.univ : Finset W).toList
      (fun _ ↦ [])).time ≤ 2 * 2 ^ N := by
    rw [buildSuffixMapLoop_time, ← List.sum_toFinset _ (Finset.nodup_toList Finset.univ),
      Finset.toList_toFinset]
    have hsum_len : ∑ u : W, (built.lists u).length ≤ 2 * ∑ u : W, (built.pathsTo u).length := by
      have hsub : ∑ u : W, (built.lists u).length ≤
          ∑ u : W, ((built.pathsTo u).length + (built.pathsTo u).length) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [length_eq_countP_add_entriesPaths, hinv.entries_eq u]
        have hsep := countP_isSep_succ_le_entriesPaths_length (hinv.valid_lists u)
        rw [hinv.entries_eq u] at hsep
        dsimp only [built] at hsep ⊢
        omega
      rw [Finset.sum_add_distrib] at hsub
      omega
    have hall_len : ∑ u : W, (built.pathsTo u).length = (allVertexPaths D).length := by
      have hcard_u : ∀ u : W, (built.pathsTo u).length =
          ((computeAllVertexPathsTimed D).ret u).length := by
        intro u
        rw [← List.toFinset_card_of_nodup (hpaths u).1,
          ← List.toFinset_card_of_nodup (mem_computeAllVertexPaths_iff D hacyc u).1, htf_all u]
      rw [allVertexPaths_eq D, List.length_flatMap,
        ← List.sum_toFinset _ (Finset.nodup_toList Finset.univ), Finset.toList_toFinset]
      exact Finset.sum_congr rfl fun u _ ↦ hcard_u u
    have hvp_le : (allVertexPaths D).length ≤ 2 ^ N :=
      le_trans (length_allVertexPaths_le D hacyc) (Nat.sub_le _ _)
    omega
  have hinit_time : (initBuildStateLoop (Finset.univ : Finset W).toList
      { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).time = N := by
    rw [initBuildStateLoop_time, Finset.length_toList, Finset.card_univ]
  have hN_le_pow : N ≤ 2 ^ N := by
    clear hN_edges_le h2m_le htopo_time hsuf_time hinit_time
    induction N with
    | zero => simp
    | succ k ih => rw [pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
  have hworst : vertexPathWorstCaseOps N ≤ N * 2 ^ N := vertexPathWorstCaseOps_le N
  have htime_eq := computeSuperpathIndexTimed_time D
  dsimp only [built, mEdges] at htime_eq hinit_time htopo_time hsuf_time ⊢
  rw [htime_eq, hinit_time]
  calc (N + (Finset.univ.filter (fun e : W × W ↦ D.Adj e.1 e.2)).card) + N +
        (processTopoOrderWithPtrs D (dagTopoOrder D)
          (initBuildStateLoop (Finset.univ : Finset W).toList
            { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).ret).time +
        (buildSuffixMapLoop built.lists (Finset.univ : Finset W).toList (fun _ ↦ [])).time
      ≤ 2 ^ N + 2 ^ N + 2 * (N * 2 ^ N) + 2 * 2 ^ N := by dsimp only [built]; omega
    _ = (2 * N + 4) * 2 ^ N := by ring

end Invariant

/-! ### Concrete superpath deletion via pointers & separators (`main.tex:527-536, 709`) -/

section Deletion

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Recursively follow downward pointers `downPtrs` from `qs`, marking all reachable
vertex-paths in `deleted` (`main.tex:528-536`). -/
noncomputable def followDownPtrsTimed (downPtrs : List W → List (List W))
    (hptrs_len : ∀ q, (downPtrs q).length ≤ Fintype.card W)
    (allPaths : Finset (List W)) :
    List (List W) → Finset (List W) → TimeM ℕ (Finset (List W))
  | [], deleted => pure deleted
  | q :: qs, deleted => do
    TimeM.tick 1
    if q ∈ allPaths ∧ q ∉ deleted then
      let ptrs := downPtrs q
      TimeM.tick ptrs.length
      followDownPtrsTimed downPtrs hptrs_len allPaths (ptrs ++ qs) (insert q deleted)
    else
      followDownPtrsTimed downPtrs hptrs_len allPaths qs deleted
termination_by qs deleted => Fintype.card W * (allPaths \ deleted).card + qs.length
decreasing_by
  · rename_i hq
    have hmem : q ∈ allPaths \ deleted := Finset.mem_sdiff.2 hq
    have hcard : (allPaths \ insert q deleted).card = (allPaths \ deleted).card - 1 := by
      rw [show allPaths \ insert q deleted = (allPaths \ deleted).erase q by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto]
      exact Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ (allPaths \ deleted).card := Finset.card_pos.2 ⟨q, hmem⟩
    have hlen := hptrs_len q
    simp only [List.length_append, List.length_cons]
    rw [hcard]
    have : Fintype.card W * ((allPaths \ deleted).card - 1) + Fintype.card W =
        Fintype.card W * (allPaths \ deleted).card := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, Nat.mul_add, mul_one]
    omega
  · simp only [List.length_cons]; omega

theorem followDownPtrsTimed_spec (downPtrs : List W → List (List W))
    (hptrs_len : ∀ q, (downPtrs q).length ≤ Fintype.card W)
    (allPaths : Finset (List W))
    (hptrs_all : ∀ q ∈ allPaths, ∀ q' ∈ downPtrs q, q' ∈ allPaths) :
    ∀ (m : ℕ) (qs : List (List W)) (deleted : Finset (List W)),
      Fintype.card W * (allPaths \ deleted).card + qs.length = m →
      deleted ⊆ allPaths →
      (∀ q ∈ qs, q ∈ allPaths) →
      (∀ d ∈ deleted, ∀ q' ∈ downPtrs d, q' ∈ deleted ∨ q' ∈ qs) →
      let r := followDownPtrsTimed downPtrs hptrs_len allPaths qs deleted
      deleted ⊆ r.ret ∧
      r.ret ⊆ allPaths ∧
      (∀ d ∈ r.ret, ∀ q' ∈ downPtrs d, q' ∈ r.ret) ∧
      (∀ q ∈ qs, q ∈ r.ret) ∧
      (∀ q ∈ r.ret, q ∈ deleted ∨
        ∃ q₀ ∈ qs, Relation.ReflTransGen (fun a b ↦ b ∈ downPtrs a) q₀ q) ∧
      r.time ≤ (2 * Fintype.card W + 2) * (r.ret.card - deleted.card) + qs.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro qs deleted hm hdel_sub hqs_all hinv
    have _hq := hqs_all
    cases qs with
    | nil =>
      rw [followDownPtrsTimed.eq_def]
      refine ⟨Finset.Subset.rfl, hdel_sub, fun d hd q' hq' ↦ ?_,
        fun q hq ↦ by simp at hq, fun q hq ↦ Or.inl hq, by simp⟩
      rcases hinv d hd q' hq' with h | h
      · exact h
      · simp at h
    | cons q qs =>
      by_cases hq : q ∈ allPaths ∧ q ∉ deleted
      · have hmem : q ∈ allPaths \ deleted := Finset.mem_sdiff.2 hq
        have hcard : (allPaths \ insert q deleted).card = (allPaths \ deleted).card - 1 := by
          rw [show allPaths \ insert q deleted = (allPaths \ deleted).erase q by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto]
          exact Finset.card_erase_of_mem hmem
        have hpos : 1 ≤ (allPaths \ deleted).card := Finset.card_pos.2 ⟨q, hmem⟩
        have hlen := hptrs_len q
        have hlt : Fintype.card W * (allPaths \ insert q deleted).card +
            (downPtrs q ++ qs).length < m := by
          rw [← hm, hcard, List.length_append, List.length_cons]
          have : Fintype.card W * ((allPaths \ deleted).card - 1) + Fintype.card W =
              Fintype.card W * (allPaths \ deleted).card := by
            conv_rhs => rw [← Nat.sub_add_cancel hpos, Nat.mul_add, mul_one]
          omega
        have hrec := ih _ hlt (downPtrs q ++ qs) (insert q deleted) rfl
          (Finset.insert_subset_iff.2 ⟨hq.1, hdel_sub⟩)
          (fun x hx ↦ by
            rcases List.mem_append.1 hx with h1 | h2
            · exact hptrs_all q hq.1 x h1
            · exact hqs_all x (List.mem_cons_of_mem q h2))
          (fun d hd q' hq' ↦ by
            rcases Finset.mem_insert.1 hd with rfl | hd0
            · exact Or.inr (List.mem_append_left qs hq')
            · rcases hinv d hd0 q' hq' with h1 | h2
              · exact Or.inl (Finset.mem_insert_of_mem h1)
              · rcases List.mem_cons.1 h2 with rfl | h2'
                · exact Or.inl (Finset.mem_insert_self _ _)
                · exact Or.inr (List.mem_append_right (downPtrs q) h2'))
        have heq_step : followDownPtrsTimed downPtrs hptrs_len allPaths (q :: qs) deleted =
            (do TimeM.tick 1
                TimeM.tick (downPtrs q).length
                followDownPtrsTimed downPtrs hptrs_len allPaths (downPtrs q ++ qs)
                  (insert q deleted)) := by
          rw [followDownPtrsTimed.eq_def]; simp [hq]
        rw [heq_step]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        refine ⟨Finset.Subset.trans (Finset.subset_insert _ _) hrec.1, hrec.2.1, hrec.2.2.1,
          fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx'
          · exact hrec.1 (Finset.mem_insert_self _ _)
          · exact hrec.2.2.2.1 x (List.mem_append_right _ hx')
        · rcases hrec.2.2.2.2.1 x hx with hx1 | ⟨q₀, hq₀, hreach⟩
          · rcases Finset.mem_insert.1 hx1 with rfl | hx0
            · exact Or.inr ⟨x, List.mem_cons_self, .refl⟩
            · exact Or.inl hx0
          · rcases List.mem_append.1 hq₀ with hq1 | hq2
            · exact Or.inr ⟨q, List.mem_cons_self, .head hq1 hreach⟩
            · exact Or.inr ⟨q₀, List.mem_cons_of_mem q hq2, hreach⟩
        · have hrt := hrec.2.2.2.2.2
          have hcard_ins : (insert q deleted).card = deleted.card + 1 :=
            Finset.card_insert_of_notMem hq.2
          have hle_ret : deleted.card + 1 ≤
              (followDownPtrsTimed downPtrs hptrs_len allPaths (downPtrs q ++ qs)
                (insert q deleted)).ret.card := by
            rw [← hcard_ins]; exact Finset.card_le_card hrec.1
          rw [hcard_ins, List.length_append] at hrt
          simp only [List.length_cons]
          have hsplit : (2 * Fintype.card W + 2) *
              ((followDownPtrsTimed downPtrs hptrs_len allPaths (downPtrs q ++ qs)
                (insert q deleted)).ret.card - deleted.card) =
              (2 * Fintype.card W + 2) *
              ((followDownPtrsTimed downPtrs hptrs_len allPaths (downPtrs q ++ qs)
                (insert q deleted)).ret.card - (deleted.card + 1)) +
              (2 * Fintype.card W + 2) := by
            have : ∀ a b c : ℕ, b + 1 ≤ a → c * (a - b) = c * (a - (b + 1)) + c := by
              intro a b c hab; rw [show a - b = (a - (b + 1)) + 1 by omega, Nat.mul_add, mul_one]
            exact this _ _ _ hle_ret
          omega
      · have hq_in : q ∈ deleted := by
          have := hqs_all q List.mem_cons_self
          tauto
        have hlt : Fintype.card W * (allPaths \ deleted).card + qs.length < m := by
          rw [← hm, List.length_cons]; omega
        have hrec := ih _ hlt qs deleted rfl hdel_sub
          (fun x hx ↦ hqs_all x (List.mem_cons_of_mem q hx))
          (fun d hd q' hq' ↦ by
            rcases hinv d hd q' hq' with h1 | h2
            · exact Or.inl h1
            · rcases List.mem_cons.1 h2 with rfl | h2'
              · exact Or.inl hq_in
              · exact Or.inr h2')
        have heq_step : followDownPtrsTimed downPtrs hptrs_len allPaths (q :: qs) deleted =
            (do TimeM.tick 1
                followDownPtrsTimed downPtrs hptrs_len allPaths qs deleted) := by
          rw [followDownPtrsTimed.eq_def]; simp [hq]
        rw [heq_step]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun x hx ↦ ?_, fun x hx ↦ ?_, by omega⟩
        · rcases List.mem_cons.1 hx with rfl | hx'
          · exact hrec.1 hq_in
          · exact hrec.2.2.2.1 x hx'
        · rcases hrec.2.2.2.2.1 x hx with h1 | ⟨q₀, hq₀, hreach⟩
          · exact Or.inl h1
          · exact Or.inr ⟨q₀, List.mem_cons_of_mem q hq₀, hreach⟩

/-- Concrete Section 4.3 superpath deletion (`main.tex:527-536`): scans horizontally along
`idx.suffixMap p` up to the first separator `< p.length`, then follows `idx.downPtrs`
recursively to mark all superpaths of `p` in `deleted`. -/
noncomputable def deleteSuperpathsTimed (idx : SuperpathIndex W)
    (hptrs_len : ∀ q, (idx.downPtrs q).length ≤ Fintype.card W)
    (allPaths : Finset (List W)) (p : List W) (deleted : Finset (List W)) :
    TimeM ℕ (Finset (List W)) := do
  let suffixExts ← scanBlockTimed p.length (idx.suffixMap p)
  followDownPtrsTimed idx.downPtrs hptrs_len allPaths suffixExts deleted

omit [Fintype W] [DecidableEq W] in
private theorem isVertexPath_prefix_of_append {D : Digraph W} {pref post : List W}
    (hp : StDAG.IsVertexPath D (pref ++ post)) (hne : pref ≠ []) :
    StDAG.IsVertexPath D pref := by
  refine ⟨hne, ?_⟩
  have hch := hp.isChain
  rw [List.isChain_append] at hch
  exact hch.1

omit [Fintype W] [DecidableEq W] in
private theorem reach_downPtrs_iff_prefix {D : Digraph W}
    (downPtrs : List W → List (List W))
    (hptrs : ∀ q (hq : StDAG.IsVertexPath D q) q',
      q' ∈ downPtrs q ↔ ∃ v, D.Adj (q.getLast hq.ne_nil) v ∧ q' = q ++ [v]) :
    (∀ q₀ q, StDAG.IsVertexPath D q₀ →
      Relation.ReflTransGen (fun a b ↦ b ∈ downPtrs a) q₀ q →
      StDAG.IsVertexPath D q ∧ q₀ <+: q) ∧
    (∀ q₀ post, StDAG.IsVertexPath D (q₀ ++ post) → q₀ ≠ [] →
      Relation.ReflTransGen (fun a b ↦ b ∈ downPtrs a) q₀ (q₀ ++ post)) := by
  constructor
  · intro q₀ q hq₀ hreach
    induction hreach with
    | refl => exact ⟨hq₀, List.prefix_refl q₀⟩
    | tail _ hstep ih =>
      rename_i b c _
      rcases (hptrs b ih.1 c).1 hstep with ⟨v, hadj, rfl⟩
      have hch : (b ++ [v]).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨ih.1.isChain, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast ih.1.ne_nil, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]; exact hadj
      exact ⟨⟨List.append_ne_nil_of_right_ne_nil b (List.cons_ne_nil _ _), hch⟩,
        ih.2.trans ⟨[v], rfl⟩⟩
  · intro q₀ post hq hne
    induction post using List.reverseRecOn with
    | nil => simp only [List.append_nil]; exact Relation.ReflTransGen.refl
    | append_singleton a v ih =>
      rw [← List.append_assoc] at hq
      have hqa := isVertexPath_prefix_of_append hq (List.append_ne_nil_of_left_ne_nil hne a)
      have hreach := ih hqa
      have hadj : D.Adj ((q₀ ++ a).getLast (List.append_ne_nil_of_left_ne_nil hne a)) v := by
        have hch := List.isChain_append.1 hq.isChain
        exact hch.2.2 _ (List.getLast?_eq_some_getLast _) v (by simp)
      rw [← List.append_assoc]
      exact Relation.ReflTransGen.tail hreach ((hptrs (q₀ ++ a) hqa _).2 ⟨v, hadj, rfl⟩)

/-- Exact correctness and amortized single-step bound of `deleteSuperpathsTimed`
(`main.tex:527-536, 709`). -/
theorem deleteSuperpathsTimed_spec (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj)
    (allPaths : Finset (List W))
    (hall_iff : ∀ q, q ∈ allPaths ↔ StDAG.IsVertexPath D q)
    {p : List W} (hp : StDAG.IsVertexPath D p)
    {deleted : Finset (List W)} (hdel_sub : deleted ⊆ allPaths)
    (hdel_closed : ∀ d ∈ deleted, ∀ q' ∈ (computeSuperpathIndexTimed D).ret.downPtrs d,
      q' ∈ deleted) :
    let idx := (computeSuperpathIndexTimed D).ret
    let hlen := (computeSuperpathIndexTimed_spec D hacyc).2.2.2.2.2
    let r := deleteSuperpathsTimed idx hlen allPaths p deleted
    r.ret = deleted ∪ allPaths.filter (fun q ↦ p.IsInfix q) ∧
    (r.ret ⊆ allPaths) ∧
    (∀ d ∈ r.ret, ∀ q' ∈ idx.downPtrs d, q' ∈ r.ret) ∧
    r.time ≤ 3 * (scanBlock p.length (idx.suffixMap p)).length + 1 +
      (2 * Fintype.card W + 2) * (r.ret.card - deleted.card) := by
  have hspec := computeSuperpathIndexTimed_spec D hacyc
  set idx := (computeSuperpathIndexTimed D).ret
  set hlen := hspec.2.2.2.2.2
  have hsuf_p := hspec.2.2.2.1 p hp
  have hptrs_all : ∀ q ∈ allPaths, ∀ q' ∈ idx.downPtrs q, q' ∈ allPaths := by
    intro q hq q' hq'
    have hq_vp : StDAG.IsVertexPath D q := (hall_iff q).1 hq
    rcases (hspec.2.2.2.2.1 q hq_vp q').1 hq' with ⟨v, hadj, rfl⟩
    rw [hall_iff]
    refine ⟨List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil _ _), ?_⟩
    rw [List.isChain_append]
    refine ⟨hq_vp.isChain, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast hq_vp.ne_nil, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hadj
  set suffixExts := scanBlock p.length (idx.suffixMap p)
  have hqs_all : ∀ q ∈ suffixExts, q ∈ allPaths := by
    intro q hq
    exact (hall_iff q).2 ((hsuf_p.2.2 q).1 hq).1
  have hfd := followDownPtrsTimed_spec idx.downPtrs hlen allPaths hptrs_all
    _ suffixExts deleted rfl hdel_sub hqs_all (fun d hd q' hq' ↦ Or.inl (hdel_closed d hd q' hq'))
  have hreach := reach_downPtrs_iff_prefix idx.downPtrs hspec.2.2.2.2.1
  have hscan_time := scanBlockTimed_time_le (pLen := p.length) hsuf_p.1
  have hscan_ret : (scanBlockTimed p.length (idx.suffixMap p)).ret = suffixExts :=
    scanBlockTimed_ret p.length (idx.suffixMap p)
  have hdel_ret_eq : (deleteSuperpathsTimed idx hlen allPaths p deleted).ret =
      (followDownPtrsTimed idx.downPtrs hlen allPaths suffixExts deleted).ret := by
    simp only [deleteSuperpathsTimed, TimeM.ret_bind, hscan_ret]
  have hret_eq : (deleteSuperpathsTimed idx hlen allPaths p deleted).ret =
      deleted ∪ allPaths.filter (fun q ↦ p.IsInfix q) := by
    rw [hdel_ret_eq]
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      rcases hfd.2.2.2.2.1 q hq with hd | ⟨q₀, hq₀, hreach_q⟩
      · exact Or.inl hd
      · right
        refine ⟨hfd.2.1 hq, ?_⟩
        have hq₀_spec := (hsuf_p.2.2 q₀).1 hq₀
        rcases hq₀_spec.2.2 with ⟨pref, hpref⟩
        rcases (hreach.1 q₀ q hq₀_spec.1 hreach_q).2 with ⟨post, hpost⟩
        exact ⟨pref, post, by rw [← hpost, ← hpref, List.append_assoc]⟩
    · rintro (hd | ⟨hq_all, pref, post, hq_eq⟩)
      · exact hfd.1 hd
      · have hq_vp := (hall_iff q).1 hq_all
        set q₀ := pref ++ p
        have hq₀_vp : StDAG.IsVertexPath D q₀ := by
          have hq' : StDAG.IsVertexPath D (q₀ ++ post) := by
            simpa [q₀, List.append_assoc, hq_eq] using hq_vp
          exact isVertexPath_prefix_of_append hq'
            (List.append_ne_nil_of_right_ne_nil pref hp.ne_nil)
        have hq₀_last : q₀.getLast? = p.getLast? := by
          rw [List.getLast?_append_of_ne_nil pref hp.ne_nil]
        have hq₀_scan : q₀ ∈ suffixExts :=
          (hsuf_p.2.2 q₀).2 ⟨hq₀_vp, hq₀_last, ⟨pref, rfl⟩⟩
        have hq₀_ret := hfd.2.2.2.1 q₀ hq₀_scan
        have hreach_q : Relation.ReflTransGen (fun a b ↦ b ∈ idx.downPtrs a) q₀ q := by
          have hq' : StDAG.IsVertexPath D (q₀ ++ post) := by
            simpa [q₀, List.append_assoc, hq_eq] using hq_vp
          simpa [q₀, List.append_assoc, hq_eq] using
            hreach.2 q₀ post hq' (List.append_ne_nil_of_right_ne_nil pref hp.ne_nil)
        have hclose : ∀ a b, Relation.ReflTransGen (fun x y ↦ y ∈ idx.downPtrs x) a b →
            a ∈ (followDownPtrsTimed idx.downPtrs hlen allPaths suffixExts deleted).ret →
            b ∈ (followDownPtrsTimed idx.downPtrs hlen allPaths suffixExts deleted).ret := by
          intro a b hab ha
          induction hab with
          | refl => exact ha
          | tail _ hbc ih => exact hfd.2.2.1 _ ih _ hbc
        exact hclose q₀ q hreach_q hq₀_ret
  dsimp only
  refine ⟨hret_eq, ?_, ?_, ?_⟩
  · rw [hdel_ret_eq]; exact hfd.2.1
  · rw [hdel_ret_eq]; exact hfd.2.2.1
  · have hdel_time_eq : (deleteSuperpathsTimed idx hlen allPaths p deleted).time =
        (scanBlockTimed p.length (idx.suffixMap p)).time +
        (followDownPtrsTimed idx.downPtrs hlen allPaths suffixExts deleted).time := by
      simp only [deleteSuperpathsTimed, TimeM.time_bind, hscan_ret]
    have hcard_eq : (followDownPtrsTimed idx.downPtrs hlen allPaths suffixExts deleted).ret.card =
        (deleteSuperpathsTimed idx hlen allPaths p deleted).ret.card := by
      rw [hdel_ret_eq]
    have hrt := hfd.2.2.2.2.2
    rw [hcard_eq] at hrt
    dsimp only [idx, suffixExts, hlen] at hdel_time_eq hrt hscan_time ⊢
    rw [hdel_time_eq]
    omega

/-- Amortized horizontal-scan bound across all calls: summing `scanBlock` output lengths over
any duplicate-free list `ps` of vertex-paths is at most `N * allPaths.card`, because each
`q ∈ allPaths` has at most one suffix `p` of any given length `k ∈ {1, ..., N}`
(`main.tex:532-536, 709`). -/
theorem sum_scanBlock_length_le (D : Digraph W) [DecidableRel D.Adj]
    (hacyc : Relation.Acyclic D.Adj) (allPaths : Finset (List W))
    (hall_iff : ∀ q, q ∈ allPaths ↔ StDAG.IsVertexPath D q)
    (ps : List (List W)) (hnd : ps.Nodup) (hps : ∀ p ∈ ps, StDAG.IsVertexPath D p) :
    let idx := (computeSuperpathIndexTimed D).ret
    (ps.map (fun p ↦ (scanBlock p.length (idx.suffixMap p)).length)).sum ≤
      Fintype.card W * allPaths.card := by
  have hspec := computeSuperpathIndexTimed_spec D hacyc
  have htopo := isTopologicalOrder_dagTopoOrder D hacyc
  set idx := (computeSuperpathIndexTimed D).ret
  let S : Finset ((p : List W) × List W) :=
    ps.toFinset.sigma (fun p ↦ (scanBlock p.length (idx.suffixMap p)).toFinset)
  have hsum_eq : (ps.map (fun p ↦ (scanBlock p.length (idx.suffixMap p)).length)).sum = S.card := by
    rw [← List.sum_toFinset _ hnd, Finset.card_sigma]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact (List.toFinset_card_of_nodup (hspec.2.2.2.1 p (hps p (List.mem_toFinset.1 hp))).2.1).symm
  dsimp only
  rw [hsum_eq]
  have hle := Finset.card_le_card_of_injOn
    (f := fun x : (p : List W) × List W ↦ (x.1.length, x.2))
    (s := S) (t := Finset.Icc 1 (Fintype.card W) ×ˢ allPaths)
    (fun ⟨p, q⟩ hx ↦ by
      rcases Finset.mem_sigma.1 hx with ⟨hp, hq⟩
      have hp_vp := hps p (List.mem_toFinset.1 hp)
      have hq_spec := (hspec.2.2.2.1 p hp_vp).2.2 q |>.1 (List.mem_toFinset.1 hq)
      have hpos : 1 ≤ p.length := List.length_pos_iff.2 hp_vp.ne_nil
      have hlen : p.length ≤ Fintype.card W := by
        rw [← List.toFinset_card_of_nodup (nodup_of_isVertexPath htopo hp_vp)]
        exact Finset.card_le_univ _
      exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hpos, hlen⟩, (hall_iff q).2 hq_spec.1⟩)
    (fun ⟨p₁, q₁⟩ hx₁ ⟨p₂, q₂⟩ hx₂ heq ↦ by
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hlen, rfl⟩
      rcases Finset.mem_sigma.1 hx₁ with ⟨hp₁, hq₁⟩
      rcases Finset.mem_sigma.1 hx₂ with ⟨hp₂, hq₂⟩
      have hs1 := ((hspec.2.2.2.1 p₁ (hps p₁ (List.mem_toFinset.1 hp₁))).2.2 q₁).1
        (List.mem_toFinset.1 hq₁)
      have hs2 := ((hspec.2.2.2.1 p₂ (hps p₂ (List.mem_toFinset.1 hp₂))).2.2 q₁).1
        (List.mem_toFinset.1 hq₂)
      rcases hs1.2.2 with ⟨t₁, ht₁⟩
      rcases hs2.2.2 with ⟨t₂, ht₂⟩
      have hlen_t : t₁.length = t₂.length := by
        have h1 := congrArg List.length ht₁
        have h2 := congrArg List.length ht₂
        simp only [List.length_append] at h1 h2
        omega
      have hp_eq : p₁ = p₂ := by
        have hd := congrArg (List.drop t₁.length) (ht₁.trans ht₂.symm)
        rw [List.drop_left, hlen_t, List.drop_left] at hd
        exact hd
      subst hp_eq; rfl)
  rw [Finset.card_product, Nat.card_Icc] at hle
  simpa using hle

end Deletion

end Papers.arxiv_2603_26538
