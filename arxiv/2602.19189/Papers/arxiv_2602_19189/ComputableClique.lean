module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2602_19189.ComputableComponents

import Mathlib.Tactic.Linarith

/-!
# Computable Clique-Boundary Check Subroutine (`tCheckClique`)

This module provides the `O(n + m)` timed subroutine `tCheckClique`: given an adjacency-list
graph `G : AdjGraph n`, an active-subgraph indicator `inU`, and a component list `M`, it tests
whether the external neighborhood `N_{G_U}(M)` is a clique in `G`, returning `none` if it is a
clique or `some (u, v)` with distinct non-adjacent `u, v ∈ N_{G_U}(M)`.

## Main declarations

- `Papers.arxiv_2602_19189.tCheckClique`
- `Papers.arxiv_2602_19189.tCheckClique_time_le`
- `Papers.arxiv_2602_19189.tCheckClique_spec`
-/

public section

namespace Papers.arxiv_2602_19189

open Cslib.Algorithms.Lean
open SimpleGraph

section CheckClique

private def collectExtItem {n : ℕ} (inU inM : Array Bool)
    (st : Array Bool × List (Fin n)) (w : Fin n) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  if inU.getD w.1 false && !inM.getD w.1 false && !st.1.getD w.1 false then
    ⟨(st.1.setIfInBounds w.1 true, w :: st.2), 4⟩
  else
    ⟨st, 3⟩

private def findNonCliqueCand {n : ℕ} (G : AdjGraph n) (inS : Array Bool) (k : ℕ)
    (acc : Option (Fin n)) (u : Fin n) : TimeM ℕ (Option (Fin n)) :=
  match acc with
  | some u0 => tTick (some u0)
  | none => do
    let cnt ← tFoldl (G.adj u) 0 fun c w ↦
      if inS.getD w.1 false then ⟨c + 1, 2⟩ else ⟨c, 2⟩
    if cnt + 1 < k then tTick (some u) else tTick none

private def findUnmarkedOther {n : ℕ} (inNbr : Array Bool) (u : Fin n) :
    List (Fin n) → TimeM ℕ (Option (Fin n))
  | [] => tTick none
  | v :: vs =>
    if decide (v ≠ u) && !inNbr.getD v.1 false then tTick (some v)
    else do
      ✓
      findUnmarkedOther inNbr u vs

private lemma findUnmarkedOther_time_le {n : ℕ} (inNbr : Array Bool) (u : Fin n)
    (S : List (Fin n)) :
    (findUnmarkedOther inNbr u S).time ≤ S.length + 1 := by
  induction S with
  | nil => simp [findUnmarkedOther]
  | cons v vs ih =>
    simp only [findUnmarkedOther, List.length_cons]
    split_ifs <;> simp only [tTick_time, TimeM.time_bind, TimeM.time_tick] <;> omega

private lemma findUnmarkedOther_spec {n : ℕ} (inNbr : Array Bool) (u : Fin n)
    (S : List (Fin n)) :
    (∀ v : Fin n, (findUnmarkedOther inNbr u S).ret = some v →
      v ∈ S ∧ v ≠ u ∧ inNbr.getD v.1 false = false) ∧
    ((findUnmarkedOther inNbr u S).ret = none →
      ∀ v ∈ S, v ≠ u → inNbr.getD v.1 false = true) := by
  induction S with
  | nil => simp [findUnmarkedOther]
  | cons v vs ih =>
    simp only [findUnmarkedOther]
    by_cases hc : (decide (v ≠ u) && !inNbr.getD v.1 false) = true
    · have hne : v ≠ u := by
        simpa using (Bool.and_eq_true _ _ |>.mp hc).1
      have hnv : inNbr.getD v.1 false = false := by
        simpa using (Bool.and_eq_true _ _ |>.mp hc).2
      simp only [hc, ↓reduceIte, tTick_ret]
      exact ⟨fun w hw ↦ by
          injection hw with hvw; subst hvw; exact ⟨by simp, hne, hnv⟩,
        fun h ↦ nomatch h⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
      refine ⟨fun w hw ↦ ?_, fun hnone x hx hxu ↦ ?_⟩
      · obtain ⟨hmem, hwu, hnw⟩ := ih.1 w hw
        exact ⟨by simp [hmem], hwu, hnw⟩
      · rcases List.mem_cons.mp hx with rfl | hxs
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and] at hc
          cases hgv : inNbr.getD x.1 false
          · exact (hc hxu hgv).elim
          · rfl
        · exact ih.2 hnone x hxs hxu

/-- Test whether the external neighborhood `S = N_{G_U}(M)` of `M` in `G[U]` is a clique, returning
`none` if `S` is a clique or `some (u, v)` with distinct non-adjacent `u, v ∈ S`. -/
@[nolint defsWithUnderscore]
def tCheckClique {n : ℕ} (G : AdjGraph n) (inU : Array Bool) (M : List (Fin n)) :
    TimeM ℕ (Option (Fin n × Fin n)) := do
  let inM ← tMarkList n M
  let inS0 ← tArrReplicate n false
  let col ← tFoldl M (inS0, ([] : List (Fin n))) fun st m ↦
    tFoldl (G.adj m) st (collectExtItem inU inM)
  let inS := col.1
  let S := col.2
  let k := S.length
  let cand ← tFoldl S none (findNonCliqueCand G inS k)
  match cand with
  | none => tTick none
  | some u =>
    let inNbr ← tMarkList n (G.adj u)
    let ov ← findUnmarkedOther inNbr u S
    match ov with
    | none => tTick none
    | some v => tTick (some (u, v))

private lemma collectExt_spec {n : ℕ} (G : AdjGraph n) (inU inM : Array Bool)
    (M : List (Fin n)) :
    let res := M.foldl (fun st m ↦
      (G.adj m).foldl (fun s w ↦ (collectExtItem inU inM s w).ret) st)
      (Array.replicate n false, ([] : List (Fin n)))
    res.1.size = n ∧ res.2.Nodup ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔ z ∈ res.2) ∧
    (∀ z : Fin n, z ∈ res.2 ↔
      (inU.getD z.1 false = true ∧ inM.getD z.1 false = false ∧ ∃ m ∈ M, z ∈ G.adj m)) := by
  have hinner : ∀ (l : List (Fin n)) (st : Array Bool × List (Fin n)),
      st.1.size = n → st.2.Nodup →
      (∀ z : Fin n, st.1.getD z.1 false = true ↔ z ∈ st.2) →
      let r := l.foldl (fun s w ↦ (collectExtItem inU inM s w).ret) st
      r.1.size = n ∧ r.2.Nodup ∧
      (∀ z : Fin n, r.1.getD z.1 false = true ↔ z ∈ r.2) ∧
      (∀ z : Fin n, z ∈ r.2 ↔ z ∈ st.2 ∨
        (z ∈ l ∧ inU.getD z.1 false = true ∧ inM.getD z.1 false = false)) := by
    intro l; induction l with
    | nil =>
      intro st hsz hnd hiff
      refine ⟨hsz, hnd, hiff, fun z ↦ ⟨fun hz ↦ Or.inl hz, fun h ↦ by
        rcases h with hz | ⟨hz, _⟩
        · exact hz
        · simp at hz⟩⟩
    | cons w l ih =>
      intro st hsz hnd hiff
      rw [List.foldl_cons]
      by_cases hc : (inU.getD w.1 false && !inM.getD w.1 false && !st.1.getD w.1 false) = true
      · have hc1 : inU.getD w.1 false = true :=
          (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc).1).1
        have hc2 : inM.getD w.1 false = false := by
          simpa using (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc).1).2
        have hc3 : st.1.getD w.1 false = false := by
          simpa using (Bool.and_eq_true _ _ |>.mp hc).2
        have hw_not_st : w ∉ st.2 := fun hmem ↦ by
          have := (hiff w).mpr hmem; rw [hc3] at this; exact Bool.noConfusion this
        have hiff' : ∀ z : Fin n,
            (st.1.setIfInBounds w.1 true).getD z.1 false = true ↔ z ∈ w :: st.2 := by
          intro z
          rw [arrGetD_setIfInBounds_bool hsz w z true, List.mem_cons]
          by_cases hwz : w = z
          · rw [hwz]; simp
          · have hzw : z ≠ w := fun h ↦ hwz h.symm
            rw [ite_eq_right_iff.mpr (fun h ↦ (hwz h).elim), hiff z]
            simp only [hzw, false_or]
        have hstep := ih (st.1.setIfInBounds w.1 true, w :: st.2)
          (by simpa [Array.size_setIfInBounds] using hsz)
          (List.nodup_cons.mpr ⟨hw_not_st, hnd⟩) hiff'
        have hret : (collectExtItem inU inM st w).ret =
            (st.1.setIfInBounds w.1 true, w :: st.2) := by
          simp only [collectExtItem, hc, ↓reduceIte]
        rw [hret]
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun z ↦ ?_⟩
        rw [hstep.2.2.2 z]
        constructor
        · rintro (hz | ⟨hzl, hzu, hzm⟩)
          · rcases List.mem_cons.mp hz with hzw | hzs
            · rw [hzw]; exact Or.inr ⟨by simp, hc1, hc2⟩
            · exact Or.inl hzs
          · exact Or.inr ⟨by simp [hzl], hzu, hzm⟩
        · rintro (hzs | ⟨hzl, hzu, hzm⟩)
          · exact Or.inl (by simp [hzs])
          · rcases List.mem_cons.mp hzl with hzw | hzl'
            · rw [hzw]; exact Or.inl (by simp)
            · exact Or.inr ⟨hzl', hzu, hzm⟩
      · have hstep := ih st hsz hnd hiff
        have hret : (collectExtItem inU inM st w).ret = st := by
          simp only [collectExtItem, hc, Bool.false_eq_true, ↓reduceIte]
        rw [hret]
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun z ↦ ?_⟩
        rw [hstep.2.2.2 z]
        constructor
        · rintro (hz | ⟨hzl, hzu, hzm⟩)
          · exact Or.inl hz
          · exact Or.inr ⟨by simp [hzl], hzu, hzm⟩
        · rintro (hzs | ⟨hzl, hzu, hzm⟩)
          · exact Or.inl hzs
          · rcases List.mem_cons.mp hzl with hzw | hzl'
            · rw [hzw] at hzu hzm
              simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hc
              cases hgv : st.1.getD w.1 false
              · exact (hc ⟨hzu, hzm⟩ hgv).elim
              · rw [← hzw] at hgv; exact Or.inl ((hiff z).mp hgv)
            · exact Or.inr ⟨hzl', hzu, hzm⟩
  have houter : ∀ (ms : List (Fin n)) (st : Array Bool × List (Fin n)),
      st.1.size = n → st.2.Nodup →
      (∀ z : Fin n, st.1.getD z.1 false = true ↔ z ∈ st.2) →
      let r := ms.foldl (fun st m ↦
        (G.adj m).foldl (fun s w ↦ (collectExtItem inU inM s w).ret) st) st
      r.1.size = n ∧ r.2.Nodup ∧
      (∀ z : Fin n, r.1.getD z.1 false = true ↔ z ∈ r.2) ∧
      (∀ z : Fin n, z ∈ r.2 ↔ z ∈ st.2 ∨
        (inU.getD z.1 false = true ∧ inM.getD z.1 false = false ∧ ∃ m ∈ ms, z ∈ G.adj m)) := by
    intro ms; induction ms with
    | nil =>
      intro st hsz hnd hiff
      refine ⟨hsz, hnd, hiff, fun z ↦ ⟨fun hz ↦ Or.inl hz, fun h ↦ by
        rcases h with hz | ⟨_, _, m, hm, _⟩
        · exact hz
        · simp at hm⟩⟩
    | cons m ms ih =>
      intro st hsz hnd hiff
      rw [List.foldl_cons]
      have h1 := hinner (G.adj m) st hsz hnd hiff
      have h2 := ih _ h1.1 h1.2.1 h1.2.2.1
      refine ⟨h2.1, h2.2.1, h2.2.2.1, fun z ↦ ?_⟩
      rw [h2.2.2.2 z, h1.2.2.2 z]
      constructor
      · rintro ((hz | ⟨hzg, hzu, hzm⟩) | ⟨hzu, hzm, w, hw, hzw⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨hzu, hzm, m, by simp, hzg⟩
        · exact Or.inr ⟨hzu, hzm, w, by simp [hw], hzw⟩
      · rintro (hz | ⟨hzu, hzm, w, hw, hzw⟩)
        · exact Or.inl (Or.inl hz)
        · rcases List.mem_cons.mp hw with hwm | hwms
          · rw [hwm] at hzw; exact Or.inl (Or.inr ⟨hzw, hzu, hzm⟩)
          · exact Or.inr ⟨hzu, hzm, w, hwms, hzw⟩
  have hinit := houter M (Array.replicate n false, []) Array.size_replicate List.nodup_nil
    (fun z ↦ by rw [arrGetD_replicate_bool false z]; simp)
  refine ⟨hinit.1, hinit.2.1, hinit.2.2.1, fun z ↦ ?_⟩
  simpa using hinit.2.2.2 z

private lemma list_sum_linear {n : ℕ} (G : AdjGraph n) (l : List (Fin n)) (a b : ℕ) :
    (l.map fun z ↦ a * (G.adj z).length + b).sum =
      a * (l.map fun z ↦ (G.adj z).length).sum + b * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

theorem tCheckClique_time_le {n : ℕ} (G : AdjGraph n) (inU : Array Bool)
    (M : List (Fin n)) (hM : M.Nodup) :
    (tCheckClique G inU M).time ≤ 14 * n + 16 * G.numEdges + 14 := by
  have ht1 := tMarkList_time_le n M
  have hM_len : M.length ≤ n := by
    calc M.length = M.toFinset.card := (List.toFinset_card_of_nodup hM).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hcol_bound : (tFoldl M (Array.replicate n false, ([] : List (Fin n))) fun st m ↦
      tFoldl (G.adj m) st (collectExtItem inU (tMarkList n M).ret)).time ≤
      10 * G.numEdges + 3 * n + 1 := by
    have hfold := tFoldl_time_le_sum M (Array.replicate n false, ([] : List (Fin n)))
      (fun st m ↦ tFoldl (G.adj m) st (collectExtItem inU (tMarkList n M).ret))
      (fun m ↦ 5 * (G.adj m).length + 1)
      (fun b m _ ↦ tFoldl_time_le (G.adj m) b _ 4 fun s w _ ↦ by
        dsimp only [collectExtItem]; split_ifs <;> simp)
    have hlin := list_sum_linear G M 5 1
    have hsum := G.sum_adj_length_le_of_nodup hM
    rw [hlin] at hfold
    omega
  have hcol_spec := collectExt_spec G inU (tMarkList n M).ret M
  set col := (tFoldl M (Array.replicate n false, ([] : List (Fin n))) fun st m ↦
    tFoldl (G.adj m) st (collectExtItem inU (tMarkList n M).ret)).ret
  have hcol_eq : col = M.foldl (fun st m ↦
      (G.adj m).foldl (fun s w ↦ (collectExtItem inU (tMarkList n M).ret s w).ret) st)
      (Array.replicate n false, ([] : List (Fin n))) := by
    simp only [col, tFoldl_ret]
  have hS_nd : col.2.Nodup := by rw [hcol_eq]; exact hcol_spec.2.1
  have hS_len : col.2.length ≤ n := by
    calc col.2.length = col.2.toFinset.card := (List.toFinset_card_of_nodup hS_nd).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hcand_bound : (tFoldl col.2 (none : Option (Fin n))
      (findNonCliqueCand G col.1 col.2.length)).time ≤
      6 * G.numEdges + 3 * n + 1 := by
    have hfold := tFoldl_time_le_sum col.2 (none : Option (Fin n))
      (findNonCliqueCand G col.1 col.2.length)
      (fun u ↦ 3 * (G.adj u).length + 2)
      (fun b u _ ↦ by
        dsimp only [findNonCliqueCand]
        cases b with
        | some u0 => simp
        | none =>
          simp only [TimeM.time_bind]
          have hcnt := tFoldl_time_le (G.adj u) 0
            (fun c w ↦ if col.1.getD w.1 false then ⟨c + 1, 2⟩ else ⟨c, 2⟩) 2
            (fun _ _ _ ↦ by split_ifs <;> simp)
          split_ifs <;> simp only [tTick_time] <;> omega)
    have hlin := list_sum_linear G col.2 3 2
    have hsum := G.sum_adj_length_le_of_nodup hS_nd
    rw [hlin] at hfold
    omega
  simp only [tCheckClique, TimeM.time_bind, tArrReplicate_time, tArrReplicate_ret]
  change (tMarkList n M).time + (n + 1 +
    ((tFoldl M (Array.replicate n false, []) fun st m ↦
      tFoldl (G.adj m) st (collectExtItem inU (tMarkList n M).ret)).time +
      ((tFoldl col.2 none (findNonCliqueCand G col.1 col.2.length)).time +
        (match (tFoldl col.2 none (findNonCliqueCand G col.1 col.2.length)).ret with
        | none => tTick none
        | some u => do
          let inNbr ← tMarkList n (G.adj u)
          let ov ← findUnmarkedOther inNbr u col.2
          match ov with
          | none => tTick none
          | some v => tTick (some (u, v))).time))) ≤
    14 * n + 16 * G.numEdges + 14
  cases hcand : (tFoldl col.2 (none : Option (Fin n))
      (findNonCliqueCand G col.1 col.2.length)).ret with
  | none =>
    simp only [tTick_time]
    omega
  | some u =>
    have hm2 := tMarkList_time_le n (G.adj u)
    have hu_len : (G.adj u).length ≤ n := by
      calc (G.adj u).length = (G.adj u).toFinset.card :=
            (List.toFinset_card_of_nodup (G.nodup u)).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have ho := findUnmarkedOther_time_le (tMarkList n (G.adj u)).ret u col.2
    simp only [TimeM.time_bind]
    cases (findUnmarkedOther (tMarkList n (G.adj u)).ret u col.2).ret <;>
      simp only [tTick_time] <;> omega

theorem tCheckClique_spec {n : ℕ} (G : AdjGraph n) (inU : Array Bool)
    (M : List (Fin n)) :
    let S := {z : Fin n | inU.getD z.1 false = true ∧ z ∉ M ∧ ∃ m ∈ M, z ∈ G.adj m}
    ((tCheckClique G inU M).ret = none → G.toSimpleGraph.IsClique S) ∧
    (∀ u v : Fin n, (tCheckClique G inU M).ret = some (u, v) →
      u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ G.toSimpleGraph.Adj u v) := by
  intro S
  have hS_mem : ∀ z : Fin n,
      (inU.getD z.1 false = true ∧ (tMarkList n M).ret.getD z.1 false = false ∧
        ∃ m ∈ M, z ∈ G.adj m) ↔ z ∈ S := by
    intro z
    rw [tMarkList_getD]
    simp only [decide_eq_false_iff_not]
    rfl
  have hcol_spec := collectExt_spec G inU (tMarkList n M).ret M
  set col := (tFoldl M (Array.replicate n false, ([] : List (Fin n))) fun st m ↦
    tFoldl (G.adj m) st (collectExtItem inU (tMarkList n M).ret)).ret
  have hcol_eq : col = M.foldl (fun st m ↦
      (G.adj m).foldl (fun s w ↦ (collectExtItem inU (tMarkList n M).ret s w).ret) st)
      (Array.replicate n false, ([] : List (Fin n))) := by
    simp only [col, tFoldl_ret]
  have hS_nd : col.2.Nodup := by rw [hcol_eq]; exact hcol_spec.2.1
  have hS_in : ∀ z : Fin n, col.1.getD z.1 false = true ↔ z ∈ col.2 := by
    rw [hcol_eq]; exact hcol_spec.2.2.1
  have hS_iff : ∀ z : Fin n, z ∈ col.2 ↔ z ∈ S := by
    intro z; rw [hcol_eq, hcol_spec.2.2.2 z, hS_mem z]
  have hcnt_spec : ∀ (l : List (Fin n)) (c : ℕ),
      (l.foldl (fun a w ↦
        (if col.1.getD w.1 false then TimeM.mk (a + 1) 2 else TimeM.mk a 2).ret) c) =
        c + (l.filter fun w ↦ col.1.getD w.1 false).length := by
    intro l; induction l with
    | nil => intro c; simp
    | cons w l ih =>
      intro c
      rw [List.foldl_cons, List.filter_cons]
      by_cases hw : col.1.getD w.1 false = true
      · simp only [hw, ↓reduceIte, List.length_cons]
        rw [ih (c + 1)]; omega
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        rw [ih c]
  have hcount_iff : ∀ u ∈ col.2,
      ((G.adj u).filter fun w ↦ col.1.getD w.1 false).length + 1 < col.2.length ↔
      ∃ v ∈ col.2, v ≠ u ∧ v ∉ G.adj u := by
    intro u hu
    let sub := (G.adj u).filter fun w ↦ col.1.getD w.1 false
    have hsub_nd : sub.Nodup := (G.nodup u).filter _
    have hsub_ss : sub.toFinset ⊆ col.2.toFinset.erase u := by
      intro w hw
      simp only [sub, List.mem_toFinset, List.mem_filter, hS_in] at hw
      refine Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr hw.2⟩
      intro hwu; rw [hwu] at hw; exact G.loopless u hw.1
    have hcard_er : (col.2.toFinset.erase u).card + 1 = col.2.length := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hu),
        List.toFinset_card_of_nodup hS_nd]
      have hpos : 0 < col.2.length := List.length_pos_of_mem hu
      omega
    have hsub_len : ((G.adj u).filter fun w ↦ col.1.getD w.1 false).length = sub.toFinset.card :=
      (List.toFinset_card_of_nodup hsub_nd).symm
    constructor
    · intro hlt
      have hcard_lt : sub.toFinset.card < (col.2.toFinset.erase u).card := by omega
      obtain ⟨v, hv1, hv2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      rw [Finset.mem_erase, List.mem_toFinset] at hv1
      simp only [sub, List.mem_toFinset, List.mem_filter, hS_in, not_and] at hv2
      exact ⟨v, hv1.2, hv1.1, fun hadj ↦ hv2 hadj hv1.2⟩
    · rintro ⟨v, hv, hvu, hnv⟩
      have hv_er : v ∈ col.2.toFinset.erase u :=
        Finset.mem_erase.mpr ⟨hvu, List.mem_toFinset.mpr hv⟩
      have hv_not : v ∉ sub.toFinset := by
        simp only [sub, List.mem_toFinset, List.mem_filter]
        exact fun h ↦ hnv h.1
      have hps : sub.toFinset ⊂ col.2.toFinset.erase u :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ss, fun heq ↦ hv_not (heq ▸ hv_er)⟩
      have hlt := Finset.card_lt_card hps
      omega
  have hcand_fold : ∀ (l : List (Fin n)) (acc : Option (Fin n)),
      (acc = none → ∀ x ∈ col.2, x ∉ l →
        ((G.adj x).filter fun w ↦ col.1.getD w.1 false).length + 1 ≥ col.2.length) →
      (∀ u0, acc = some u0 → u0 ∈ col.2 ∧
        ((G.adj u0).filter fun w ↦ col.1.getD w.1 false).length + 1 < col.2.length) →
      (∀ x ∈ l, x ∈ col.2) →
      let res := l.foldl (fun a u ↦ (findNonCliqueCand G col.1 col.2.length a u).ret) acc
      (res = none → ∀ u ∈ col.2,
        ((G.adj u).filter fun w ↦ col.1.getD w.1 false).length + 1 ≥ col.2.length) ∧
      (∀ u0, res = some u0 → u0 ∈ col.2 ∧
        ((G.adj u0).filter fun w ↦ col.1.getD w.1 false).length + 1 < col.2.length) := by
    intro l; induction l with
    | nil =>
      intro acc hnone hsome _
      refine ⟨fun h x hx ↦ hnone h x hx (by simp), hsome⟩
    | cons u l ih =>
      intro acc hnone hsome hsub
      rw [List.foldl_cons]
      dsimp only [findNonCliqueCand]
      cases acc with
      | some a =>
        simp only [tTick_ret]
        refine ih (some a) (fun h ↦ nomatch h) hsome
          (fun x hx ↦ hsub x (by simp [hx]))
      | none =>
        simp only [TimeM.ret_bind, tFoldl_ret]
        have hcnt_eq := hcnt_spec (G.adj u) 0
        rw [Nat.zero_add] at hcnt_eq
        rw [hcnt_eq]
        by_cases hlt : ((G.adj u).filter fun w ↦ col.1.getD w.1 false).length + 1 < col.2.length
        · simp only [hlt, ↓reduceIte, tTick_ret]
          exact ih (some u) (fun h ↦ nomatch h)
            (fun u0 hu0 ↦ by injection hu0 with heq; subst heq; exact ⟨hsub u (by simp), hlt⟩)
            (fun x hx ↦ hsub x (by simp [hx]))
        · simp only [hlt, ↓reduceIte, tTick_ret]
          refine ih none ?_ (fun _ h ↦ nomatch h)
            (fun x hx ↦ hsub x (by simp [hx]))
          intro _ x hx hxl
          by_cases hxu : x = u
          · subst hxu; omega
          · exact hnone rfl x hx (fun hmem ↦ by
              rcases List.mem_cons.mp hmem with h1 | h2
              · exact hxu h1
              · exact hxl h2)
  have hcand_res := hcand_fold col.2 none (fun _ x hx hxn ↦ (hxn hx).elim)
    (fun _ h ↦ nomatch h) (fun x hx ↦ hx)
  simp only [tCheckClique, TimeM.ret_bind, tArrReplicate_ret]
  set cand := (tFoldl col.2 (none : Option (Fin n))
    (findNonCliqueCand G col.1 col.2.length)).ret
  have hcand_eq : cand = col.2.foldl (fun a u ↦
      (findNonCliqueCand G col.1 col.2.length a u).ret) none := by
    simp only [cand, tFoldl_ret]
  cases hcand : cand with
  | none =>
    simp only [tTick_ret]
    refine ⟨fun _ u hu v hv huv ↦ ?_, fun _ _ h ↦ nomatch h⟩
    have hge := hcand_res.1 (hcand_eq ▸ hcand) u ((hS_iff u).mpr hu)
    by_contra hnadj
    have hlt := (hcount_iff u ((hS_iff u).mpr hu)).mpr
      ⟨v, (hS_iff v).mpr hv, huv.symm, hnadj⟩
    omega
  | some u =>
    have ⟨hu_mem, hu_lt⟩ := hcand_res.2 u (hcand_eq ▸ hcand)
    have hspec := findUnmarkedOther_spec (tMarkList n (G.adj u)).ret u col.2
    dsimp only
    simp only [TimeM.ret_bind]
    cases hfv : (findUnmarkedOther (tMarkList n (G.adj u)).ret u col.2).ret with
    | none =>
      exfalso
      obtain ⟨v, hv_mem, hvu, hnv⟩ := (hcount_iff u hu_mem).mp hu_lt
      have hbad := hspec.2 hfv v hv_mem hvu
      rw [tMarkList_getD, decide_eq_true_iff] at hbad
      exact hnv hbad
    | some v =>
      simp only [tTick_ret]
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · intro a b hab
        injection hab with heq
        cases heq
        obtain ⟨hv_mem, hvu, hnv⟩ := hspec.1 v hfv
        rw [tMarkList_getD, decide_eq_false_iff_not] at hnv
        exact ⟨(hS_iff u).mp hu_mem, (hS_iff v).mp hv_mem, hvu.symm, hnv⟩

end CheckClique

end Papers.arxiv_2602_19189
