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

public import Papers.arxiv_2602_19189.ComputableClique
public import Papers.arxiv_2602_19189.ComputableAbsorb
public import Papers.arxiv_2602_19189.Convexity

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import Mathlib.Tactic.Linarith

/-!
# Computable Monophonic Convex Hull Subroutine (`cmsaHull`)

This module implements the concrete computable monophonic convex-hull algorithm `cmsaHull` on the
adjacency-list graph carrier `AdjGraph n`, together with its full correctness proof
(`cmsaHull_correct` matching `SimpleGraph.monophonicHull`) and worst-case `TimeM ℕ` RAM-operation
bound `O(n (n + m))` (`cmsaHull_time_le`).

## Main declarations

- `Papers.arxiv_2602_19189.cmsaHull`
- `Papers.arxiv_2602_19189.cmsaHull_time_le`
- `Papers.arxiv_2602_19189.cmsaHull_correct`

## Source correspondence

- `main.tex`, Section 2 (lines 256–264) and Section 3 (lines 316–343).
-/

public section

namespace Papers.arxiv_2602_19189

open Cslib.Algorithms.Lean
open SimpleGraph

private structure CmsaData (n : ℕ) where
  inH : Array Bool
  inDead : Array Bool
  hList : List (Fin n)
  active : Array Bool
  activeList : List (Fin n)

private def cmsaInitSeedItem {n : ℕ} (inU : Array Bool)
    (st : Array Bool × List (Fin n)) (w : Fin n) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  if inU.getD w.1 false && !st.1.getD w.1 false then
    ⟨(st.1.setIfInBounds w.1 true, w :: st.2), 4⟩
  else
    ⟨st, 3⟩

private def cmsaInitActItem {n : ℕ} (inU inH : Array Bool)
    (st : Array Bool × List (Fin n)) (x : Fin n) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  if inU.getD x.1 false && !inH.getD x.1 false then
    ⟨(st.1.setIfInBounds x.1 true, x :: st.2), 4⟩
  else
    ⟨st, 3⟩

private def cmsaMarkDead {n : ℕ} (M : List (Fin n)) (inDead active : Array Bool) :
    TimeM ℕ (Array Bool × Array Bool) :=
  tFoldl M (inDead, active) fun st x ↦
    ⟨(st.1.setIfInBounds x.1 true, st.2.setIfInBounds x.1 false), 3⟩

private def cmsaAbsorbList {n : ℕ} (P : List (Fin n)) (inH active : Array Bool)
    (hList : List (Fin n)) : TimeM ℕ (Array Bool × Array Bool × List (Fin n)) :=
  tFoldl P (inH, active, hList) fun st x ↦
    if st.1.getD x.1 false then ⟨st, 2⟩
    else ⟨(st.1.setIfInBounds x.1 true, st.2.1.setIfInBounds x.1 false, x :: st.2.2), 4⟩

private def cmsaFilterActive {n : ℕ} (active : Array Bool) (xs : List (Fin n)) :
    TimeM ℕ (List (Fin n)) :=
  tFoldl xs [] fun acc x ↦
    if active.getD x.1 false then ⟨x :: acc, 2⟩ else ⟨acc, 2⟩

private def cmsaScanComps {n : ℕ} (G : AdjGraph n) (inU : Array Bool) :
    List (List (Fin n)) → CmsaData n → TimeM ℕ (CmsaData n)
  | [], st => tTick st
  | M :: Ms, st => do
    let chk ← tCheckClique G inU M
    match chk with
    | none =>
      let da ← cmsaMarkDead M st.inDead st.active
      cmsaScanComps G inU Ms { st with inDead := da.1, active := da.2 }
    | some (u, v) =>
      let P ← tAbsorbPath G M u v
      let ha ← cmsaAbsorbList P st.inH st.active st.hList
      tTick { st with inH := ha.1, active := ha.2.1, hList := ha.2.2 }

private def cmsaRound {n : ℕ} (G : AdjGraph n) (inU : Array Bool) :
    ℕ → CmsaData n → TimeM ℕ (CmsaData n)
  | 0, st => tTick st
  | fuel + 1, st =>
    if st.activeList.isEmpty then tTick st
    else do
      let Ms ← tComponents G st.active st.activeList
      let st1 ← cmsaScanComps G inU Ms st
      let actL ← cmsaFilterActive st1.active st.activeList
      cmsaRound G inU fuel { st1 with activeList := actL }

/-- Computable monophonic convex hull of `seed ∩ U` inside the induced subgraph `G[U]`, returning
the duplicate-free list of hull vertices and charging honest RAM step counts in `TimeM ℕ`. -/
@[nolint defsWithUnderscore]
def cmsaHull {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n)) : TimeM ℕ (List (Fin n)) := do
  let inU ← tMarkList n U
  let inH0 ← tArrReplicate n false
  let initH ← tFoldl seed (inH0, ([] : List (Fin n))) (cmsaInitSeedItem inU)
  let act0 ← tArrReplicate n false
  let allV ← tFinList n
  let initAct ← tFoldl allV (act0, ([] : List (Fin n))) (cmsaInitActItem inU initH.1)
  let inDead0 ← tArrReplicate n false
  let finSt ← cmsaRound G inU n ⟨initH.1, inDead0, initH.2, initAct.1, initAct.2⟩
  tTick finSt.hList

private def actPot (n : ℕ) (active : Array Bool) : ℕ :=
  ((List.finRange n).map fun z ↦ if active.getD z.1 false then 1 else 0).sum

private lemma actPot_le (n : ℕ) (active : Array Bool) : actPot n active ≤ n := by
  have hgen : ∀ l : List (Fin n),
      (l.map fun z ↦ if active.getD z.1 false then 1 else 0).sum ≤ l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      split_ifs <;> omega
  simpa [actPot, List.length_finRange] using hgen (List.finRange n)

private lemma actPot_drop_of_mem (n : ℕ) (active active' : Array Bool)
    (hmono : ∀ z : Fin n, active'.getD z.1 false = true → active.getD z.1 false = true)
    (m : Fin n) (hm : active.getD m.1 false = true) (hm' : active'.getD m.1 false = false) :
    actPot n active' + 1 ≤ actPot n active := by
  have hgen : ∀ l : List (Fin n),
      (m ∈ l → (l.map fun z ↦ if active'.getD z.1 false then 1 else 0).sum + 1 ≤
        (l.map fun z ↦ if active.getD z.1 false then 1 else 0).sum) ∧
      (l.map fun z ↦ if active'.getD z.1 false then 1 else 0).sum ≤
        (l.map fun z ↦ if active.getD z.1 false then 1 else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      have ha_le : (if active'.getD a.1 false then 1 else 0) ≤
          if active.getD a.1 false then 1 else 0 := by
        cases h1 : active'.getD a.1 false
        · simp
        · rw [hmono a h1]
      refine ⟨fun hm_mem ↦ ?_, by omega⟩
      rcases hm_mem with rfl | hml
      · simp only [hm', Bool.false_eq_true, ↓reduceIte, hm]
        omega
      · have := ih.1 hml
        omega
  exact (hgen (List.finRange n)).1 (List.mem_finRange m)

private lemma actPot_le_of_mono (n : ℕ) (a' a : Array Bool)
    (hm : ∀ z : Fin n, a'.getD z.1 false = true → a.getD z.1 false = true) :
    actPot n a' ≤ actPot n a := by
  have hgen : ∀ l : List (Fin n),
      (l.map fun z ↦ if a'.getD z.1 false then 1 else 0).sum ≤
        (l.map fun z ↦ if a.getD z.1 false then 1 else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      cases h1 : a'.getD x.1 false
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hm x h1]; simp only [↓reduceIte]; omega
  exact hgen (List.finRange n)

private lemma cmsaInitSeed_spec {n : ℕ} (inU : Array Bool) (U seed : List (Fin n))
    (hinU : ∀ z : Fin n, inU.getD z.1 false = decide (z ∈ U)) :
    let res := (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
      (cmsaInitSeedItem inU)).ret
    res.1.size = n ∧ res.2.Nodup ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔ z ∈ res.2) ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔ z ∈ U ∧ z ∈ seed) := by
  have hfold : ∀ (l : List (Fin n)) (st : Array Bool × List (Fin n)),
      st.1.size = n → st.2.Nodup →
      (∀ z : Fin n, st.1.getD z.1 false = true ↔ z ∈ st.2) →
      let r := (tFoldl l st (cmsaInitSeedItem inU)).ret
      r.1.size = n ∧ r.2.Nodup ∧
      (∀ z : Fin n, r.1.getD z.1 false = true ↔ z ∈ r.2) ∧
      (∀ z : Fin n, r.1.getD z.1 false = true ↔
        st.1.getD z.1 false = true ∨ (z ∈ U ∧ z ∈ l)) := by
    intro l; induction l with
    | nil =>
      intro st hsz hnd hiff
      simp only [tFoldl_nil, tTick_ret]
      exact ⟨hsz, hnd, hiff, fun z ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨_, h02⟩ ↦ by simp at h02)⟩⟩
    | cons w l ih =>
      intro st hsz hnd hiff
      simp only [tFoldl_cons, TimeM.ret_bind]
      dsimp only [cmsaInitSeedItem]
      by_cases hc : (inU.getD w.1 false && !st.1.getD w.1 false) = true
      · have hwU : w ∈ U := by
          have := (Bool.and_eq_true _ _ |>.mp hc).1
          rw [hinU w, decide_eq_true_eq] at this; exact this
        have hwf : st.1.getD w.1 false = false := by
          simpa using (Bool.and_eq_true _ _ |>.mp hc).2
        have hw_not : w ∉ st.2 := fun h ↦ by
          have := (hiff w).mpr h; rw [hwf] at this; exact Bool.noConfusion this
        have hiff' : ∀ z : Fin n,
            (st.1.setIfInBounds w.1 true).getD z.1 false = true ↔ z ∈ w :: st.2 := by
          intro z
          rw [arrGetD_setIfInBounds_bool hsz w z true, List.mem_cons]
          by_cases hwz : w = z
          · subst hwz; simp
          · simp only [hwz, ↓reduceIte, hiff z, Ne.symm hwz, false_or]
        have hrec := ih (st.1.setIfInBounds w.1 true, w :: st.2)
          (by simpa [Array.size_setIfInBounds] using hsz)
          (List.nodup_cons.mpr ⟨hw_not, hnd⟩) hiff'
        simp only [hc, ↓reduceIte]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun z ↦ ?_⟩
        rw [hrec.2.2.2 z, arrGetD_setIfInBounds_bool hsz w z true, List.mem_cons]
        by_cases hwz : w = z
        · subst hwz; simp [hwU]
        · simp only [hwz, ↓reduceIte, Ne.symm hwz, false_or]
      · have hrec := ih st hsz hnd hiff
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun z ↦ ?_⟩
        rw [hrec.2.2.2 z, List.mem_cons]
        constructor
        · rintro (hz | ⟨hzU, hzl⟩)
          · exact Or.inl hz
          · exact Or.inr ⟨hzU, Or.inr hzl⟩
        · rintro (hz | ⟨hzU, rfl | hzl⟩)
          · exact Or.inl hz
          · simp only [Bool.and_eq_true, hinU, decide_eq_true_eq, Bool.not_eq_true',
              not_and] at hc
            cases hzv : st.1.getD z.1 false
            · exact (hc hzU hzv).elim
            · exact Or.inl rfl
          · exact Or.inr ⟨hzU, hzl⟩
  have h0 := hfold seed (Array.replicate n false, []) Array.size_replicate List.nodup_nil
    (fun z ↦ by rw [arrGetD_replicate_bool false z]; simp)
  refine ⟨h0.1, h0.2.1, h0.2.2.1, fun z ↦ ?_⟩
  rw [h0.2.2.2 z, arrGetD_replicate_bool false z]
  simp

private lemma cmsaInitAct_spec {n : ℕ} (inU inH : Array Bool) (U : List (Fin n))
    (hinU : ∀ z : Fin n, inU.getD z.1 false = decide (z ∈ U)) :
    let res := (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
      (cmsaInitActItem inU inH)).ret
    res.1.size = n ∧ res.2.Nodup ∧
    (∀ z : Fin n, z ∈ res.2 ↔ res.1.getD z.1 false = true) ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔ z ∈ U ∧ inH.getD z.1 false = false) := by
  have hfold : ∀ (l : List (Fin n)) (st : Array Bool × List (Fin n)),
      l.Nodup → st.1.size = n → st.2.Nodup →
      (∀ z ∈ st.2, z ∉ l ∧ st.1.getD z.1 false = true) →
      (∀ z : Fin n, st.1.getD z.1 false = true → z ∈ st.2) →
      let r := (tFoldl l st (cmsaInitActItem inU inH)).ret
      r.1.size = n ∧ r.2.Nodup ∧
      (∀ z : Fin n, z ∈ r.2 ↔ r.1.getD z.1 false = true) ∧
      (∀ z : Fin n, r.1.getD z.1 false = true ↔
        st.1.getD z.1 false = true ∨ (z ∈ l ∧ z ∈ U ∧ inH.getD z.1 false = false)) := by
    intro l; induction l with
    | nil =>
      intro st _ hsz hnd hmem hrev
      simp only [tFoldl_nil, tTick_ret]
      exact ⟨hsz, hnd, fun z ↦ ⟨fun hz ↦ (hmem z hz).2, hrev z⟩,
        fun z ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨h01, _⟩ ↦ by simp at h01)⟩⟩
    | cons x l ih =>
      intro st hlnd hsz hnd hmem hrev
      rw [List.nodup_cons] at hlnd
      simp only [tFoldl_cons, TimeM.ret_bind]
      dsimp only [cmsaInitActItem]
      by_cases hc : (inU.getD x.1 false && !inH.getD x.1 false) = true
      · have hxU : x ∈ U := by
          have := (Bool.and_eq_true _ _ |>.mp hc).1
          rw [hinU x, decide_eq_true_eq] at this; exact this
        have hxH : inH.getD x.1 false = false := by
          simpa using (Bool.and_eq_true _ _ |>.mp hc).2
        have hx_not : x ∉ st.2 := fun h ↦ (hmem x h).1 (by simp)
        have hmem' :
            ∀ z ∈ x :: st.2, z ∉ l ∧ (st.1.setIfInBounds x.1 true).getD z.1 false = true := by
          intro z hz
          rw [arrGetD_setIfInBounds_bool hsz x z true]
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact ⟨hlnd.1, by simp⟩
          · have hz_orig := hmem z hzs
            have hxz : x ≠ z := fun h ↦ hz_orig.1 (by simp [h])
            exact ⟨fun hzl ↦ hz_orig.1 (by simp [hzl]), by simp [hxz, hz_orig.2]⟩
        have hrev' : ∀ z : Fin n,
            (st.1.setIfInBounds x.1 true).getD z.1 false = true → z ∈ x :: st.2 := by
          intro z hz
          rw [arrGetD_setIfInBounds_bool hsz x z true] at hz
          rw [List.mem_cons]
          by_cases hxz : x = z
          · exact Or.inl hxz.symm
          · simp only [hxz, ↓reduceIte] at hz; exact Or.inr (hrev z hz)
        have hrec := ih (st.1.setIfInBounds x.1 true, x :: st.2) hlnd.2
          (by simpa [Array.size_setIfInBounds] using hsz)
          (List.nodup_cons.mpr ⟨hx_not, hnd⟩) hmem' hrev'
        simp only [hc, ↓reduceIte]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun z ↦ ?_⟩
        rw [hrec.2.2.2 z, arrGetD_setIfInBounds_bool hsz x z true, List.mem_cons]
        by_cases hxz : x = z
        · subst hxz; simp [hxU, hxH]
        · simp only [hxz, ↓reduceIte, Ne.symm hxz, false_or]
      · have hmem' : ∀ z ∈ st.2, z ∉ l ∧ st.1.getD z.1 false = true :=
          fun z hz ↦ ⟨fun hzl ↦ (hmem z hz).1 (by simp [hzl]), (hmem z hz).2⟩
        have hrec := ih st hlnd.2 hsz hnd hmem' hrev
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun z ↦ ?_⟩
        rw [hrec.2.2.2 z, List.mem_cons]
        constructor
        · rintro (hz | ⟨hzl, hzU, hzH⟩)
          · exact Or.inl hz
          · exact Or.inr ⟨Or.inr hzl, hzU, hzH⟩
        · rintro (hz | ⟨rfl | hzl, hzU, hzH⟩)
          · exact Or.inl hz
          · simp only [Bool.and_eq_true, hinU, decide_eq_true_eq, Bool.not_eq_true',
              not_and] at hc
            exact (hc hzU hzH).elim
          · exact Or.inr ⟨hzl, hzU, hzH⟩
  rw [tFinList_ret]
  have h0 := hfold (List.finRange n) (Array.replicate n false, []) (List.nodup_finRange n)
    Array.size_replicate List.nodup_nil (fun _ h ↦ by simp at h)
    (fun z hz ↦ by rw [arrGetD_replicate_bool false z] at hz; exact Bool.noConfusion hz)
  refine ⟨h0.1, h0.2.1, h0.2.2.1, fun z ↦ ?_⟩
  rw [h0.2.2.2 z, arrGetD_replicate_bool false z]
  simp [List.mem_finRange z]

private lemma cmsaMarkDead_time_le {n : ℕ} (M : List (Fin n)) (inDead active : Array Bool) :
    (cmsaMarkDead M inDead active).time ≤ 4 * M.length + 1 :=
  tFoldl_time_le M (inDead, active) _ 3 (fun _ _ _ ↦ le_rfl)

private lemma cmsaMarkDead_spec {n : ℕ} (M : List (Fin n)) (inDead active : Array Bool)
    (hd : inDead.size = n) (ha : active.size = n) :
    let res := (cmsaMarkDead M inDead active).ret
    res.1.size = n ∧ res.2.size = n ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔ inDead.getD z.1 false = true ∨ z ∈ M) ∧
    (∀ z : Fin n, res.2.getD z.1 false = true ↔ active.getD z.1 false = true ∧ z ∉ M) := by
  have hfold : ∀ (l : List (Fin n)) (st : Array Bool × Array Bool),
      st.1.size = n → st.2.size = n →
      let res := (tFoldl l st fun s x ↦
        ⟨(s.1.setIfInBounds x.1 true, s.2.setIfInBounds x.1 false), 3⟩).ret
      res.1.size = n ∧ res.2.size = n ∧
      (∀ z : Fin n, res.1.getD z.1 false = true ↔ st.1.getD z.1 false = true ∨ z ∈ l) ∧
      (∀ z : Fin n, res.2.getD z.1 false = true ↔ st.2.getD z.1 false = true ∧ z ∉ l) := by
    intro l; induction l with
    | nil =>
      intro st hd0 ha0
      simp only [tFoldl_nil, tTick_ret]
      exact ⟨hd0, ha0, fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun h0 ↦ by simp at h0)⟩,
        fun _ ↦ ⟨fun h ↦ ⟨h, by simp⟩, fun h ↦ h.1⟩⟩
    | cons x xs ih =>
      intro st hd0 ha0
      simp only [tFoldl_cons, TimeM.ret_bind]
      have hrec := ih (st.1.setIfInBounds x.1 true, st.2.setIfInBounds x.1 false)
        (by simpa [Array.size_setIfInBounds] using hd0)
        (by simpa [Array.size_setIfInBounds] using ha0)
      refine ⟨hrec.1, hrec.2.1, fun z ↦ ?_, fun z ↦ ?_⟩
      · rw [hrec.2.2.1 z, arrGetD_setIfInBounds_bool hd0 x z true, List.mem_cons]
        by_cases hxz : x = z
        · subst hxz; simp
        · simp [hxz, Ne.symm hxz]
      · rw [hrec.2.2.2 z, arrGetD_setIfInBounds_bool ha0 x z false, List.mem_cons]
        by_cases hxz : x = z
        · subst hxz; simp
        · simp [hxz, Ne.symm hxz]
  exact hfold M (inDead, active) hd ha

private lemma cmsaAbsorbList_time_le {n : ℕ} (P : List (Fin n))
    (inH active : Array Bool) (hList : List (Fin n)) :
    (cmsaAbsorbList P inH active hList).time ≤ 5 * P.length + 1 :=
  tFoldl_time_le P (inH, active, hList) _ 4 (fun st x _ ↦ by
    split_ifs <;> simp)

private lemma cmsaAbsorbList_spec {n : ℕ} (P : List (Fin n))
    (inH active : Array Bool) (hList : List (Fin n))
    (hh : inH.size = n) (ha : active.size = n) (hnd : hList.Nodup)
    (hiff : ∀ z : Fin n, inH.getD z.1 false = true ↔ z ∈ hList)
    (hdisj : ∀ z : Fin n, inH.getD z.1 false = true → active.getD z.1 false = false) :
    let res := (cmsaAbsorbList P inH active hList).ret
    res.1.size = n ∧ res.2.1.size = n ∧ res.2.2.Nodup ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔ z ∈ res.2.2) ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔ inH.getD z.1 false = true ∨ z ∈ P) ∧
    (∀ z : Fin n, res.2.1.getD z.1 false = true ↔ active.getD z.1 false = true ∧ z ∉ P) := by
  have hfold : ∀ (l : List (Fin n)) (st : Array Bool × Array Bool × List (Fin n)),
      st.1.size = n → st.2.1.size = n → st.2.2.Nodup →
      (∀ z : Fin n, st.1.getD z.1 false = true ↔ z ∈ st.2.2) →
      (∀ z : Fin n, st.1.getD z.1 false = true → st.2.1.getD z.1 false = false) →
      let res := (tFoldl l st fun s x ↦
        if s.1.getD x.1 false then ⟨s, 2⟩
        else ⟨(s.1.setIfInBounds x.1 true, s.2.1.setIfInBounds x.1 false, x :: s.2.2), 4⟩).ret
      res.1.size = n ∧ res.2.1.size = n ∧ res.2.2.Nodup ∧
      (∀ z : Fin n, res.1.getD z.1 false = true ↔ z ∈ res.2.2) ∧
      (∀ z : Fin n, res.1.getD z.1 false = true ↔ st.1.getD z.1 false = true ∨ z ∈ l) ∧
      (∀ z : Fin n, res.2.1.getD z.1 false = true ↔ st.2.1.getD z.1 false = true ∧ z ∉ l) := by
    intro l; induction l with
    | nil =>
      intro st hh0 ha0 hnd0 hiff0 _
      simp only [tFoldl_nil, tTick_ret]
      exact ⟨hh0, ha0, hnd0, hiff0, fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun h0 ↦ by simp at h0)⟩,
        fun _ ↦ ⟨fun h ↦ ⟨h, by simp⟩, fun h ↦ h.1⟩⟩
    | cons x xs ih =>
      intro st hh0 ha0 hnd0 hiff0 hdisj0
      simp only [tFoldl_cons, TimeM.ret_bind]
      by_cases hxh : st.1.getD x.1 false = true
      · simp only [hxh, ↓reduceIte]
        have hrec := ih st hh0 ha0 hnd0 hiff0 hdisj0
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun z ↦ ?_, fun z ↦ ?_⟩
        · rw [hrec.2.2.2.2.1 z, List.mem_cons]
          constructor
          · rintro (hz | hzxs)
            · exact Or.inl hz
            · exact Or.inr (Or.inr hzxs)
          · rintro (hz | rfl | hzxs)
            · exact Or.inl hz
            · exact Or.inl hxh
            · exact Or.inr hzxs
        · rw [hrec.2.2.2.2.2 z, List.mem_cons]
          constructor
          · rintro ⟨hza, hnz⟩
            refine ⟨hza, fun h ↦ ?_⟩
            rcases h with rfl | hxs
            · rw [hdisj0 z hxh] at hza; exact Bool.noConfusion hza
            · exact hnz hxs
          · rintro ⟨hza, hnz⟩
            exact ⟨hza, fun hxs ↦ hnz (Or.inr hxs)⟩
      · have hxf : st.1.getD x.1 false = false := Bool.eq_false_iff.mpr hxh
        have hx_not : x ∉ st.2.2 := fun h ↦ hxh ((hiff0 x).mpr h)
        have hiff' : ∀ z : Fin n,
            (st.1.setIfInBounds x.1 true).getD z.1 false = true ↔ z ∈ x :: st.2.2 := by
          intro z
          rw [arrGetD_setIfInBounds_bool hh0 x z true, List.mem_cons]
          by_cases hxz : x = z
          · subst hxz; simp
          · simp only [hxz, ↓reduceIte, hiff0 z, Ne.symm hxz, false_or]
        have hdisj' : ∀ z : Fin n, (st.1.setIfInBounds x.1 true).getD z.1 false = true →
            (st.2.1.setIfInBounds x.1 false).getD z.1 false = false := by
          intro z hz
          rw [arrGetD_setIfInBounds_bool hh0 x z true] at hz
          rw [arrGetD_setIfInBounds_bool ha0 x z false]
          by_cases hxz : x = z
          · simp [hxz]
          · simp only [hxz, ↓reduceIte] at hz ⊢
            exact hdisj0 z hz
        have hrec := ih (st.1.setIfInBounds x.1 true, st.2.1.setIfInBounds x.1 false, x :: st.2.2)
          (by simpa [Array.size_setIfInBounds] using hh0)
          (by simpa [Array.size_setIfInBounds] using ha0)
          (List.nodup_cons.mpr ⟨hx_not, hnd0⟩) hiff' hdisj'
        rw [hxf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun z ↦ ?_, fun z ↦ ?_⟩
        · rw [hrec.2.2.2.2.1 z, arrGetD_setIfInBounds_bool hh0 x z true, List.mem_cons]
          by_cases hxz : x = z
          · subst hxz; simp
          · simp [hxz, Ne.symm hxz]
        · rw [hrec.2.2.2.2.2 z, arrGetD_setIfInBounds_bool ha0 x z false, List.mem_cons]
          by_cases hxz : x = z
          · subst hxz; simp
          · simp [hxz, Ne.symm hxz]
  exact hfold P (inH, active, hList) hh ha hnd hiff hdisj

private lemma cmsaFilterActive_time_le {n : ℕ} (active : Array Bool) (xs : List (Fin n)) :
    (cmsaFilterActive active xs).time ≤ 3 * xs.length + 1 :=
  tFoldl_time_le xs [] _ 2 (fun _ x _ ↦ by split_ifs <;> simp)

private lemma cmsaFilterActive_spec {n : ℕ} (active : Array Bool) (xs : List (Fin n))
    (hnd : xs.Nodup) :
    let res := (cmsaFilterActive active xs).ret
    res.Nodup ∧ ∀ z : Fin n, z ∈ res ↔ z ∈ xs ∧ active.getD z.1 false = true := by
  have hfold : ∀ (l acc : List (Fin n)), l.Nodup → acc.Nodup →
      (∀ z ∈ acc, z ∉ l ∧ active.getD z.1 false = true) →
      let r := (tFoldl l acc fun a x ↦
        if active.getD x.1 false then ⟨x :: a, 2⟩ else ⟨a, 2⟩).ret
      r.Nodup ∧ ∀ z : Fin n, z ∈ r ↔ z ∈ acc ∨ (z ∈ l ∧ active.getD z.1 false = true) := by
    intro l; induction l with
    | nil =>
      intro acc _ hand _
      simp only [tFoldl_nil, tTick_ret]
      exact ⟨hand, fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨h01, _⟩ ↦ by simp at h01)⟩⟩
    | cons x l ih =>
      intro acc hlnd hand hmem
      rw [List.nodup_cons] at hlnd
      simp only [tFoldl_cons, TimeM.ret_bind]
      by_cases hxa : active.getD x.1 false = true
      · have hx_not : x ∉ acc := fun h ↦ (hmem x h).1 (by simp)
        have hmem' : ∀ z ∈ x :: acc, z ∉ l ∧ active.getD z.1 false = true := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hza
          · exact ⟨hlnd.1, hxa⟩
          · have ho := hmem z hza; exact ⟨fun hzl ↦ ho.1 (by simp [hzl]), ho.2⟩
        have hrec := ih (x :: acc) hlnd.2 (List.nodup_cons.mpr ⟨hx_not, hand⟩) hmem'
        simp only [hxa, ↓reduceIte]
        refine ⟨hrec.1, fun z ↦ ?_⟩
        rw [hrec.2 z, List.mem_cons, List.mem_cons]
        by_cases hzx : z = x
        · subst hzx; simp [hxa]
        · simp [hzx]
      · have hxf : active.getD x.1 false = false := Bool.eq_false_iff.mpr hxa
        have hmem' : ∀ z ∈ acc, z ∉ l ∧ active.getD z.1 false = true :=
          fun z hz ↦ ⟨fun hzl ↦ (hmem z hz).1 (by simp [hzl]), (hmem z hz).2⟩
        have hrec := ih acc hlnd.2 hand hmem'
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hrec.1, fun z ↦ ?_⟩
        rw [hrec.2 z, List.mem_cons]
        constructor
        · rintro (hz | ⟨hzl, hza⟩)
          · exact Or.inl hz
          · exact Or.inr ⟨Or.inr hzl, hza⟩
        · rintro (hz | ⟨rfl | hzl, hza⟩)
          · exact Or.inl hz
          · rw [hxf] at hza; exact Bool.noConfusion hza
          · exact Or.inr ⟨hzl, hza⟩
  have h0 := hfold xs [] hnd List.nodup_nil (fun _ h ↦ by simp at h)
  refine ⟨h0.1, fun z ↦ ?_⟩
  simpa [cmsaFilterActive] using h0.2 z

private lemma walk_mem_support_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {z : V} (hz : z ∈ p.support) : ∃ k ≤ p.length, p.getVert k = z := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, hz.symm⟩
  | cons hadj q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, hkv⟩ := ih hzq
      exact ⟨k + 1, by simp [hk], hkv⟩

private lemma monophonicConvex_compl_of_isClique {V : Type*} (G : SimpleGraph V)
    (Uset M : Set V)
    (hclique : G.IsClique {z : V | z ∈ Uset ∧ z ∉ M ∧ ∃ m ∈ M, G.Adj z m}) :
    (G.induce Uset).IsMonophonicConvex {x : Uset | x.1 ∉ M} := by
  let GU := G.induce Uset
  let T : Set Uset := {x : Uset | x.1 ∉ M}
  rw [GU.isMonophonicConvex_iff_forall_isInducedPath]
  intro a b ha hb p hp z hz
  by_contra hzm
  have hmemM : z.1 ∈ M := not_not.mp hzm
  obtain ⟨k, hk_le, hkv⟩ := walk_mem_support_exists_getVert p hz
  have hkvM : (p.getVert k).1 ∈ M := by rw [hkv]; exact hmemM
  have hleft : ∀ m : ℕ, (p.getVert 0).1 ∉ M → (p.getVert m).1 ∈ M →
      ∃ i < m, (p.getVert i).1 ∉ M ∧ (p.getVert (i + 1)).1 ∈ M := by
    intro m; induction m with
    | zero => intro h0 h0'; exact (h0 h0').elim
    | succ m ih =>
      intro h0 hm1
      by_cases hmm : (p.getVert m).1 ∈ M
      · obtain ⟨i, hi, hi1, hi2⟩ := ih h0 hmm
        exact ⟨i, Nat.lt_succ_of_lt hi, hi1, hi2⟩
      · exact ⟨m, Nat.lt_succ_self m, hmm, hm1⟩
  have hright : ∀ d : ℕ, ∀ m : ℕ, m + d = p.length →
      (p.getVert m).1 ∈ M → (p.getVert p.length).1 ∉ M →
      ∃ j : ℕ, m ≤ j ∧ j < p.length ∧ (p.getVert j).1 ∈ M ∧ (p.getVert (j + 1)).1 ∉ M := by
    intro d; induction d with
    | zero =>
      intro m hmd hm hlen
      have hme : m = p.length := by omega
      rw [hme] at hm
      exact (hlen hm).elim
    | succ d ih =>
      intro m hmd hm hlen
      by_cases hm1 : (p.getVert (m + 1)).1 ∈ M
      · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ih (m + 1) (by omega) hm1 hlen
        exact ⟨j, by omega, hj2, hj3, hj4⟩
      · exact ⟨m, le_rfl, by omega, hm, hm1⟩
  have ha0 : (p.getVert 0).1 ∉ M := by simpa [SimpleGraph.Walk.getVert_zero] using ha
  have hb0 : (p.getVert p.length).1 ∉ M := by simpa [SimpleGraph.Walk.getVert_length] using hb
  obtain ⟨i, hi_lt, hi_out, hi1_in⟩ := hleft k ha0 hkvM
  obtain ⟨j, hj_ge, hj_lt, hj_in, hj1_out⟩ :=
    hright (p.length - k) k (by omega) hkvM hb0
  have hadj_i : GU.Adj (p.getVert i) (p.getVert (i + 1)) :=
    (hp.adj_getVert_iff (by omega) (by omega)).mpr (Or.inl rfl)
  have hadj_j : GU.Adj (p.getVert j) (p.getVert (j + 1)) :=
    (hp.adj_getVert_iff (by omega) (by omega)).mpr (Or.inl rfl)
  have hx1_S : (p.getVert i).1 ∈ {z : V | z ∈ Uset ∧ z ∉ M ∧ ∃ m ∈ M, G.Adj z m} :=
    ⟨(p.getVert i).2, hi_out, (p.getVert (i + 1)).1, hi1_in, hadj_i⟩
  have hx2_S : (p.getVert (j + 1)).1 ∈ {z : V | z ∈ Uset ∧ z ∉ M ∧ ∃ m ∈ M, G.Adj z m} :=
    ⟨(p.getVert (j + 1)).2, hj1_out, (p.getVert j).1, hj_in, hadj_j.symm⟩
  have hne : (p.getVert i).1 ≠ (p.getVert (j + 1)).1 := by
    intro heq
    have hinj := hp.isPath.getVert_injOn (by simp; omega : i ∈ Set.Iic p.length)
      (by simp; omega : j + 1 ∈ Set.Iic p.length) (Subtype.ext heq)
    omega
  have hadj_12 : GU.Adj (p.getVert i) (p.getVert (j + 1)) :=
    hclique hx1_S hx2_S hne
  have hcons := (hp.adj_getVert_iff (by omega) (by omega)).mp hadj_12
  omega

private structure CmsaInv {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n))
    (st : CmsaData n) : Prop where
  hinH_sz : st.inH.size = n
  hinDead_sz : st.inDead.size = n
  hact_sz : st.active.size = n
  hactL_nd : st.activeList.Nodup
  hactL_sup : ∀ z : Fin n, st.active.getD z.1 false = true → z ∈ st.activeList
  hhL_nd : st.hList.Nodup
  hhL_iff : ∀ z : Fin n, st.inH.getD z.1 false = true ↔ z ∈ st.hList
  inH_sub : ∀ z : Fin n, st.inH.getD z.1 false = true → z ∈ U
  inDead_sub : ∀ z : Fin n, st.inDead.getD z.1 false = true → z ∈ U
  disj_HD : ∀ z : Fin n, st.inH.getD z.1 false = true → st.inDead.getD z.1 false = false
  act_iff : ∀ z : Fin n, st.active.getD z.1 false = true ↔
    (z ∈ U ∧ st.inH.getD z.1 false = false ∧ st.inDead.getD z.1 false = false)
  seed_sub : ∀ z : Fin n, z ∈ seed → z ∈ U → st.inH.getD z.1 false = true
  H_sub_K : ∀ z : Fin n, st.inH.getD z.1 false = true →
    z ∈ Subtype.val '' (G.toSimpleGraph.induce {x : Fin n | x ∈ U}).monophonicHull
      (Subtype.val ⁻¹' ({x : Fin n | x ∈ U} ∩ {x : Fin n | x ∈ seed}))
  K_disj_dead : ∀ z : Fin n,
    z ∈ Subtype.val '' (G.toSimpleGraph.induce {x : Fin n | x ∈ U}).monophonicHull
      (Subtype.val ⁻¹' ({x : Fin n | x ∈ U} ∩ {x : Fin n | x ∈ seed})) →
    st.inDead.getD z.1 false = false
  anti_DA : ∀ d a : Fin n, st.inDead.getD d.1 false = true →
    st.active.getD a.1 false = true → ¬ G.toSimpleGraph.Adj d a

private lemma cmsaScanComps_inv {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n))
    (inU : Array Bool) (hinU : ∀ z : Fin n, inU.getD z.1 false = decide (z ∈ U)) :
    ∀ (Ms : List (List (Fin n))) (st : CmsaData n),
      CmsaInv G U seed st →
      (∀ M ∈ Ms, M ≠ [] ∧ M.Nodup ∧
        (∀ x ∈ M, st.active.getD x.1 false = true) ∧
        (∀ x y, x ∈ M → y ∈ M → ∃ p : G.toSimpleGraph.Walk x y, ∀ w ∈ p.support, w ∈ M) ∧
        (∀ x ∈ M, ∀ z : Fin n, st.active.getD z.1 false = true →
          G.toSimpleGraph.Adj x z → z ∈ M)) →
      Ms.Pairwise List.Disjoint →
      let r := cmsaScanComps G inU Ms st
      CmsaInv G U seed r.ret ∧
      (r.ret.activeList = st.activeList) ∧
      (∀ z : Fin n, r.ret.active.getD z.1 false = true → st.active.getD z.1 false = true) ∧
      (Ms ≠ [] → actPot n r.ret.active + 1 ≤ actPot n st.active) ∧
      actPot n r.ret.active * (46 * n + 28 * G.numEdges + 41) + r.time ≤
        actPot n st.active * (46 * n + 28 * G.numEdges + 41) + 1 := by
  intro Ms; induction Ms with
  | nil =>
    intro st hinv _ _
    dsimp only [cmsaScanComps]
    simp only [tTick_ret, tTick_time]
    exact ⟨hinv, trivial, fun _ h ↦ h, fun h ↦ (h rfl).elim, le_rfl⟩
  | cons M Ms ih =>
    intro st hinv hMs hpw
    simp only [cmsaScanComps, TimeM.time_bind, TimeM.ret_bind]
    have hM := hMs M (by simp)
    have hM_nd : M.Nodup := hM.2.1
    have hchk_t := tCheckClique_time_le G inU M hM_nd
    have hchk_s := tCheckClique_spec G inU M
    have hS_eq : ∀ z : Fin n,
        (inU.getD z.1 false = true ∧ z ∉ M ∧ ∃ m ∈ M, z ∈ G.adj m) ↔
        (z ∈ U ∧ z ∉ M ∧ ∃ m ∈ M, G.toSimpleGraph.Adj z m) := by
      intro z
      rw [hinU z, decide_eq_true_eq]
      constructor
      · rintro ⟨hzU, hzM, m, hm, hzm⟩
        exact ⟨hzU, hzM, m, hm, ((G.toSimpleGraph_adj m z).mpr hzm).symm⟩
      · rintro ⟨hzU, hzM, m, hm, hzm⟩
        exact ⟨hzU, hzM, m, hm, (G.toSimpleGraph_adj m z).mp hzm.symm⟩
    have hS_inH : ∀ z : Fin n,
        (inU.getD z.1 false = true ∧ z ∉ M ∧ ∃ m ∈ M, z ∈ G.adj m) →
        st.inH.getD z.1 false = true := by
      intro z hz
      obtain ⟨hzU, hzM, m, hm, hadj⟩ := (hS_eq z).mp hz
      have hm_act : st.active.getD m.1 false = true := hM.2.2.1 m hm
      have hna : st.active.getD z.1 false = false := by
        cases hza : st.active.getD z.1 false
        · rfl
        · exact (hzM (hM.2.2.2.2 m hm z hza hadj.symm)).elim
      have hnd : st.inDead.getD z.1 false = false := by
        cases hzd : st.inDead.getD z.1 false
        · rfl
        · exact (hinv.anti_DA z m hzd hm_act hadj).elim
      cases hzh : st.inH.getD z.1 false
      · have hact_t := (hinv.act_iff z).mpr ⟨hzU, hzh, hnd⟩
        rw [hna] at hact_t; exact Bool.noConfusion hact_t
      · rfl
    rw [List.pairwise_cons] at hpw
    cases hchk_eq : (tCheckClique G inU M).ret with
    | none =>
      have hclq : G.toSimpleGraph.IsClique
          {z : Fin n | z ∈ U ∧ z ∉ M ∧ ∃ m ∈ M, G.toSimpleGraph.Adj z m} := by
        have hc := hchk_s.1 hchk_eq
        intro a ha b hb hab
        exact hc ((hS_eq a).mpr ha) ((hS_eq b).mpr hb) hab
      have hda_t := cmsaMarkDead_time_le M st.inDead st.active
      have hda_s := cmsaMarkDead_spec M st.inDead st.active hinv.hinDead_sz hinv.hact_sz
      set da := (cmsaMarkDead M st.inDead st.active).ret
      let st1 : CmsaData n := { st with inDead := da.1, active := da.2 }
      have hconv := monophonicConvex_compl_of_isClique G.toSimpleGraph
        {x : Fin n | x ∈ U} {x : Fin n | x ∈ M} hclq
      have hK_disj_M : ∀ z : Fin n,
          z ∈ Subtype.val '' (G.toSimpleGraph.induce {x : Fin n | x ∈ U}).monophonicHull
            (Subtype.val ⁻¹' ({x : Fin n | x ∈ U} ∩ {x : Fin n | x ∈ seed})) →
          z ∉ M := by
        rintro z ⟨⟨w, hwU⟩, hwK, rfl⟩
        have hseed_sub : (Subtype.val ⁻¹' ({x : Fin n | x ∈ U} ∩ {x : Fin n | x ∈ seed})) ⊆
            {x : {x : Fin n | x ∈ U} | x.1 ∉ M} := by
          intro x ⟨hxU, hxS⟩ hxM
          have hxH := hinv.seed_sub x.1 hxS hxU
          have hx_act := hM.2.2.1 x.1 hxM
          have hxH_f := ((hinv.act_iff x.1).mp hx_act).2.1
          rw [hxH] at hxH_f; exact Bool.noConfusion hxH_f
        have hsub := SimpleGraph.monophonicHull_min hseed_sub hconv
        exact hsub hwK
      have hinv1 : CmsaInv G U seed st1 := by
        refine ⟨hinv.hinH_sz, hda_s.1, hda_s.2.1, hinv.hactL_nd, ?_, hinv.hhL_nd, hinv.hhL_iff,
          hinv.inH_sub, ?_, ?_, ?_, hinv.seed_sub, hinv.H_sub_K, ?_, ?_⟩
        · dsimp only [st1]
          exact fun z hz ↦ hinv.hactL_sup z ((hda_s.2.2.2 z).mp hz).1
        · intro z hz
          dsimp only [st1] at hz
          rw [hda_s.2.2.1 z] at hz
          rcases hz with hzd | hzM
          · exact hinv.inDead_sub z hzd
          · exact ((hinv.act_iff z).mp (hM.2.2.1 z hzM)).1
        · intro z hzH
          dsimp only [st1]
          rw [Bool.eq_false_iff]; intro hzd
          rw [hda_s.2.2.1 z] at hzd
          rcases hzd with hzd0 | hzM
          · rw [hinv.disj_HD z hzH] at hzd0; exact Bool.noConfusion hzd0
          · have hf := ((hinv.act_iff z).mp (hM.2.2.1 z hzM)).2.1
            rw [hzH] at hf; exact Bool.noConfusion hf
        · intro z
          dsimp only [st1]
          rw [hda_s.2.2.2 z, hinv.act_iff z]
          simp only [Bool.eq_false_iff, ne_eq]
          rw [hda_s.2.2.1 z, not_or]
          exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
            fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩
        · intro z hzK
          dsimp only [st1]
          rw [Bool.eq_false_iff]; intro hzd
          rw [hda_s.2.2.1 z] at hzd
          rcases hzd with hzd0 | hzM
          · rw [hinv.K_disj_dead z hzK] at hzd0; exact Bool.noConfusion hzd0
          · exact hK_disj_M z hzK hzM
        · intro d a hdd haa hadj
          dsimp only [st1] at hdd haa
          rw [hda_s.2.2.1 d] at hdd
          rw [hda_s.2.2.2 a] at haa
          rcases hdd with hdd0 | hdM
          · exact hinv.anti_DA d a hdd0 haa.1 hadj
          · exact haa.2 (hM.2.2.2.2 d hdM a haa.1 hadj)
      have hMs' : ∀ B ∈ Ms, B ≠ [] ∧ B.Nodup ∧
          (∀ x ∈ B, st1.active.getD x.1 false = true) ∧
          (∀ x y, x ∈ B → y ∈ B → ∃ p : G.toSimpleGraph.Walk x y, ∀ w ∈ p.support, w ∈ B) ∧
          (∀ x ∈ B, ∀ z : Fin n, st1.active.getD z.1 false = true →
            G.toSimpleGraph.Adj x z → z ∈ B) := by
        intro B hB
        have hBo := hMs B (List.mem_cons_of_mem M hB)
        refine ⟨hBo.1, hBo.2.1, fun x hx ↦ ?_, hBo.2.2.2.1, fun x hx z hz hadj ↦ ?_⟩
        · dsimp only [st1]
          rw [hda_s.2.2.2 x]
          exact ⟨hBo.2.2.1 x hx, fun hxM ↦ hpw.1 B hB hxM hx⟩
        · dsimp only [st1] at hz
          rw [hda_s.2.2.2 z] at hz
          exact hBo.2.2.2.2 x hx z hz.1 hadj
      have hrec := ih st1 hinv1 hMs' hpw.2
      obtain ⟨m0, hm0⟩ := List.exists_mem_of_ne_nil M hM.1
      have hdrop1 : actPot n st1.active + 1 ≤ actPot n st.active := by
        refine actPot_drop_of_mem n st.active st1.active
          (fun z hz ↦ ((hda_s.2.2.2 z).mp hz).1) m0 (hM.2.2.1 m0 hm0) ?_
        rw [Bool.eq_false_iff]; intro h
        exact ((hda_s.2.2.2 m0).mp h).2 hm0
      have hM_len : M.length ≤ n := by
        calc M.length = M.toFinset.card := (List.toFinset_card_of_nodup hM_nd).symm
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have hdrop_rec :
          actPot n (cmsaScanComps G inU Ms st1).ret.active + 1 ≤ actPot n st.active := by
        have hle := actPot_le_of_mono n (cmsaScanComps G inU Ms st1).ret.active st1.active
          hrec.2.2.1
        omega
      refine ⟨hrec.1, hrec.2.1, fun z hz ↦ ((hda_s.2.2.2 z).mp (hrec.2.2.1 z hz)).1,
        fun _ ↦ hdrop_rec, ?_⟩
      simp only [TimeM.time_bind, TimeM.ret_bind]
      have hmul : (actPot n st1.active + 1) * (46 * n + 28 * G.numEdges + 41) ≤
          actPot n st.active * (46 * n + 28 * G.numEdges + 41) :=
        Nat.mul_le_mul_right _ hdrop1
      have hrt := hrec.2.2.2.2
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [st1, da] at hrt hmul hdrop_rec ⊢
      omega
    | some uv =>
      rcases uv with ⟨u, v⟩
      obtain ⟨hu_S, hv_S, huv, hnadj⟩ := hchk_s.2 u v hchk_eq
      have hu_inH : st.inH.getD u.1 false = true := hS_inH u hu_S
      have hv_inH : st.inH.getD v.1 false = true := hS_inH v hv_S
      obtain ⟨-, huM, m1, hm1, hum1⟩ := (hS_eq u).mp hu_S
      obtain ⟨-, hvM, m2, hm2, hvm2⟩ := (hS_eq v).mp hv_S
      obtain ⟨q, hq_supp⟩ := hM.2.2.2.1 m1 m2 hm1 hm2
      let q' : G.toSimpleGraph.Walk u v := (SimpleGraph.Walk.cons hum1 q).concat hvm2.symm
      let Sset : Set (Fin n) := {w : Fin n | w ∈ q'.support}
      have hreach : (G.toSimpleGraph.induce Sset).Reachable
          ⟨u, q'.start_mem_support⟩ ⟨v, q'.end_mem_support⟩ :=
        ⟨q'.induce Sset fun _ hw ↦ hw⟩
      obtain ⟨p0, hp0_ind, -⟩ := hreach.exists_isInducedPath_length_eq_dist
      let p : G.toSimpleGraph.Walk u v := p0.map (SimpleGraph.Embedding.induce Sset).toHom
      have hp_path : p.IsPath := (hp0_ind.map_embedding (SimpleGraph.Embedding.induce Sset)).isPath
      have hp_int : walkInternalVerts p ⊆ {z : Fin n | z ∈ M} := by
        intro w hw
        obtain ⟨hw_supp, hwu, hwv⟩ := mem_walkInternalVerts_iff.mp hw
        have hw_map : w ∈ (p0.map (SimpleGraph.Embedding.induce Sset).toHom).support := hw_supp
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hw_map
        obtain ⟨⟨w0, hw0_q'⟩, -, rfl⟩ := hw_map
        change w0 ∈ q'.support at hw0_q'
        dsimp only [q'] at hw0_q'
        rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_cons] at hw0_q'
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hw0_q'
        rcases hw0_q' with rfl | hwm | rfl | hnil
        · exact (hwu rfl).elim
        · exact hq_supp w0 hwm
        · exact (hwv rfl).elim
        · simp at hnil
      have habs_t := tAbsorbPath_time_le G M hM_nd u v
      have habs_s := tAbsorbPath_spec G M hM_nd u v huM hvM huv hnadj ⟨p, hp_path, hp_int⟩
      set P := (tAbsorbPath G M u v).ret
      obtain ⟨hP_ne, hP_nd, hP_M, p_abs, hp_abs_ind, hp_abs_int⟩ := habs_s
      have hdisj : ∀ z : Fin n, st.inH.getD z.1 false = true →
          st.active.getD z.1 false = false := by
        intro z hz
        rw [Bool.eq_false_iff]; intro hza
        have hf := ((hinv.act_iff z).mp hza).2.1
        rw [hz] at hf; exact Bool.noConfusion hf
      have ha_t := cmsaAbsorbList_time_le P st.inH st.active st.hList
      have ha_s := cmsaAbsorbList_spec P st.inH st.active st.hList hinv.hinH_sz hinv.hact_sz
        hinv.hhL_nd hinv.hhL_iff hdisj
      set ha := (cmsaAbsorbList P st.inH st.active st.hList).ret
      let st1 : CmsaData n := { st with inH := ha.1, active := ha.2.1, hList := ha.2.2 }
      have hP_K : ∀ z ∈ P,
          z ∈ Subtype.val '' (G.toSimpleGraph.induce {x : Fin n | x ∈ U}).monophonicHull
            (Subtype.val ⁻¹' ({x : Fin n | x ∈ U} ∩ {x : Fin n | x ∈ seed})) := by
        intro z hzP
        have hsubU : ∀ x ∈ p_abs.support, x ∈ {w : Fin n | w ∈ U} := by
          intro x hx
          by_cases hxu : x = u
          · rw [hxu]; exact hinv.inH_sub u hu_inH
          · by_cases hxv : x = v
            · rw [hxv]; exact hinv.inH_sub v hv_inH
            · have hxP : x ∈ P := by
                have := mem_walkInternalVerts_iff.mpr ⟨hx, hxu, hxv⟩
                rw [hp_abs_int] at this; exact this
              exact ((hinv.act_iff x).mp (hM.2.2.1 x (hP_M x hxP))).1
        let p_U := p_abs.induce {w : Fin n | w ∈ U} hsubU
        have hp_U_ind : p_U.IsInducedPath := hp_abs_ind.induce hsubU
        obtain ⟨⟨u', hu'U⟩, hu'K, hu'eq⟩ := hinv.H_sub_K u hu_inH
        obtain ⟨⟨v', hv'U⟩, hv'K, hv'eq⟩ := hinv.H_sub_K v hv_inH
        dsimp only at hu'eq hv'eq
        subst hu'eq; subst hv'eq
        have hconv :=
          (G.toSimpleGraph.induce
            {x : Fin n | x ∈ U}).isMonophonicConvex_iff_forall_isInducedPath.mp
            (SimpleGraph.isMonophonicConvex_monophonicHull _ _) hu'K hv'K hp_U_ind
        have hz_int : z ∈ walkInternalVerts p_abs := by rw [hp_abs_int]; exact hzP
        have hz_supp := (mem_walkInternalVerts_iff.mp hz_int).1
        have hzU : z ∈ {w : Fin n | w ∈ U} := hsubU z hz_supp
        have hmem_ind : ∀ {a b : Fin n} (w : G.toSimpleGraph.Walk a b)
            (hwU : ∀ y ∈ w.support, y ∈ ({t : Fin n | t ∈ U} : Set (Fin n)))
            (x : Fin n) (hxU : x ∈ U) (hxw : x ∈ w.support),
            (⟨x, hxU⟩ : {t : Fin n | t ∈ U}) ∈ (w.induce _ hwU).support := by
          intro a b w
          induction w with
          | nil =>
            intro hwU x hxU hxw
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hxw
            simp only [SimpleGraph.Walk.induce_nil, SimpleGraph.Walk.support_nil,
              List.mem_singleton]
            exact Subtype.ext hxw
          | cons hadj q ihw =>
            intro hwU x hxU hxw
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hxw
            simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.support_cons, List.mem_cons]
            rcases hxw with rfl | hxq
            · exact Or.inl rfl
            · exact Or.inr (ihw _ x hxU hxq)
        have hz_pU : (⟨z, hzU⟩ : {w : Fin n | w ∈ U}) ∈ p_U.support :=
          hmem_ind p_abs hsubU z hzU hz_supp
        exact ⟨⟨z, hzU⟩, hconv hz_pU, rfl⟩
      have hinv1 : CmsaInv G U seed st1 := by
        refine ⟨ha_s.1, hinv.hinDead_sz, ha_s.2.1, hinv.hactL_nd, ?_,
          ha_s.2.2.1, ha_s.2.2.2.1, ?_, hinv.inDead_sub, ?_, ?_, ?_, ?_, hinv.K_disj_dead, ?_⟩
        · dsimp only [st1]
          exact fun z hz ↦ hinv.hactL_sup z ((ha_s.2.2.2.2.2 z).mp hz).1
        · intro z hz
          dsimp only [st1] at hz
          rw [ha_s.2.2.2.2.1 z] at hz
          rcases hz with hzH | hzP
          · exact hinv.inH_sub z hzH
          · exact ((hinv.act_iff z).mp (hM.2.2.1 z (hP_M z hzP))).1
        · intro z hz
          dsimp only [st1] at hz ⊢
          rw [ha_s.2.2.2.2.1 z] at hz
          rcases hz with hzH | hzP
          · exact hinv.disj_HD z hzH
          · exact ((hinv.act_iff z).mp (hM.2.2.1 z (hP_M z hzP))).2.2
        · intro z
          dsimp only [st1]
          rw [ha_s.2.2.2.2.2 z, hinv.act_iff z]
          simp only [Bool.eq_false_iff, ne_eq]
          rw [ha_s.2.2.2.2.1 z, not_or]
          exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, ⟨h2, h4⟩, h3⟩,
            fun ⟨h1, ⟨h2, h4⟩, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩
        · intro z hzs hzU
          dsimp only [st1]
          rw [ha_s.2.2.2.2.1 z]
          exact Or.inl (hinv.seed_sub z hzs hzU)
        · intro z hz
          dsimp only [st1] at hz
          rw [ha_s.2.2.2.2.1 z] at hz
          rcases hz with hzH | hzP
          · exact hinv.H_sub_K z hzH
          · exact hP_K z hzP
        · intro d a hdd haa hadj
          dsimp only [st1] at hdd haa
          rw [ha_s.2.2.2.2.2 a] at haa
          exact hinv.anti_DA d a hdd haa.1 hadj
      obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil P hP_ne
      have hdrop1 : actPot n st1.active + 1 ≤ actPot n st.active := by
        refine actPot_drop_of_mem n st.active st1.active
          (fun z hz ↦ ((ha_s.2.2.2.2.2 z).mp hz).1) p0 (hM.2.2.1 p0 (hP_M p0 hp0)) ?_
        rw [Bool.eq_false_iff]; intro h
        exact ((ha_s.2.2.2.2.2 p0).mp h).2 hp0
      have hP_len : P.length ≤ n := by
        calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hP_nd).symm
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have hmul : (actPot n st1.active + 1) * (46 * n + 28 * G.numEdges + 41) ≤
          actPot n st.active * (46 * n + 28 * G.numEdges + 41) :=
        Nat.mul_le_mul_right _ hdrop1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      refine ⟨hinv1, rfl, fun z hz ↦ ((ha_s.2.2.2.2.2 z).mp hz).1, fun _ ↦ hdrop1, ?_⟩
      simp only [TimeM.time_bind, TimeM.ret_bind, tTick_time, tTick_ret]
      have hP_eq : P = (tAbsorbPath G M u v).ret := rfl
      have hact_eq : st1.active =
          (cmsaAbsorbList (tAbsorbPath G M u v).ret st.inH st.active st.hList).ret.2.1 := rfl
      rw [hP_eq] at ha_t hP_len
      rw [hact_eq] at hmul
      omega

private lemma cmsaRound_inv {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n))
    (inU : Array Bool) (hinU : ∀ z : Fin n, inU.getD z.1 false = decide (z ∈ U)) :
    ∀ (fuel : ℕ) (st : CmsaData n),
      CmsaInv G U seed st →
      (∀ z : Fin n, z ∈ st.activeList → st.active.getD z.1 false = true) →
      actPot n st.active ≤ fuel →
      let r := cmsaRound G inU fuel st
      CmsaInv G U seed r.ret ∧
      r.ret.activeList = [] ∧
      r.time ≤ actPot n st.active * (63 * n + 36 * G.numEdges + 51) + 1 := by
  intro fuel; induction fuel with
  | zero =>
    intro st hinv hactL_sub hpot
    dsimp only [cmsaRound]
    simp only [tTick_ret, tTick_time]
    have hact0 : actPot n st.active = 0 := by omega
    have hnil : st.activeList = [] := by
      cases hl : st.activeList with
      | nil => rfl
      | cons a l =>
        have ha : st.active.getD a.1 false = true := hactL_sub a (by rw [hl]; simp)
        have hdrop : actPot n st.active + 1 ≤ actPot n st.active := by
          have := actPot_drop_of_mem n st.active (Array.replicate n false)
            (fun z hz ↦ by rw [arrGetD_replicate_bool false z] at hz; exact Bool.noConfusion hz)
            a ha (arrGetD_replicate_bool false a)
          omega
        omega
    exact ⟨hinv, hnil, by simp⟩
  | succ fuel ih =>
    intro st hinv hactL_sub hpot
    dsimp only [cmsaRound]
    cases hne : st.activeList.isEmpty with
    | true =>
      have hnil : st.activeList = [] := List.isEmpty_iff.mp hne
      simp only [↓reduceIte, tTick_ret, tTick_time]
      exact ⟨hinv, hnil, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
      have hcomp_t := tComponents_time_le G st.active st.activeList
      have hcomp_s := tComponents_spec G st.active st.activeList
      set Ms := (tComponents G st.active st.activeList).ret
      have hactL_len : st.activeList.length ≤ n := by
        calc st.activeList.length = st.activeList.toFinset.card :=
              (List.toFinset_card_of_nodup hinv.hactL_nd).symm
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have hMs_ne : Ms ≠ [] := by
        cases hl : st.activeList with
        | nil => rw [hl] at hne; simp at hne
        | cons x0 _ =>
          have hx0 : st.active.getD x0.1 false = true := hactL_sub x0 (by rw [hl]; simp)
          obtain ⟨M0, hM0, _⟩ := hcomp_s.2.2 x0 (by rw [hl]; simp) hx0
          exact List.ne_nil_of_mem hM0
      have hMs_cond : ∀ M ∈ Ms, M ≠ [] ∧ M.Nodup ∧
          (∀ x ∈ M, st.active.getD x.1 false = true) ∧
          (∀ x y, x ∈ M → y ∈ M → ∃ p : G.toSimpleGraph.Walk x y, ∀ w ∈ p.support, w ∈ M) ∧
          (∀ x ∈ M, ∀ z : Fin n, st.active.getD z.1 false = true →
            G.toSimpleGraph.Adj x z → z ∈ M) := by
        intro M hM
        have h := hcomp_s.1 M hM
        rw [isCompList_iff] at h
        refine ⟨h.1, h.2.1, h.2.2.1, fun x y hx hy ↦ ?_, fun x hx z hz hadj ↦
          h.2.2.2.2 x hx z ((G.toSimpleGraph_adj x z).mp hadj) hz⟩
        obtain ⟨p0⟩ := h.2.2.2.1 ⟨x, hx⟩ ⟨y, hy⟩
        have hsupp : ∀ {a b : {z : Fin n | z ∈ M}}
            (q : (G.toSimpleGraph.induce {z : Fin n | z ∈ M}).Walk a b) (w : Fin n),
            w ∈ (q.map (SimpleGraph.Embedding.induce {z : Fin n | z ∈ M}).toHom).support →
            w ∈ M := by
          intro a b q w hwm
          revert hwm
          induction q with
          | @nil x =>
            intro hwm
            simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
              List.mem_singleton] at hwm
            rw [hwm]; exact x.2
          | @cons x y z _ q ihq =>
            intro hwm
            simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
              List.mem_cons] at hwm
            rcases hwm with rfl | hwm'
            · exact x.2
            · exact ihq hwm'
        exact ⟨p0.map (SimpleGraph.Embedding.induce {z : Fin n | z ∈ M}).toHom, hsupp p0⟩
      have hpw : Ms.Pairwise List.Disjoint := hcomp_s.2.1.imp fun {A B} hAB a ha hb ↦ hAB a ha hb
      have hscan := cmsaScanComps_inv G U seed inU hinU Ms st hinv hMs_cond hpw
      set st1 := (cmsaScanComps G inU Ms st).ret
      have hfilt_t := cmsaFilterActive_time_le st1.active st.activeList
      have hfilt_s := cmsaFilterActive_spec st1.active st.activeList hinv.hactL_nd
      set actL := (cmsaFilterActive st1.active st.activeList).ret
      have hinv2 : CmsaInv G U seed { st1 with activeList := actL } := by
        refine ⟨hscan.1.hinH_sz, hscan.1.hinDead_sz, hscan.1.hact_sz, hfilt_s.1, fun z hz ↦ ?_,
          hscan.1.hhL_nd, hscan.1.hhL_iff, hscan.1.inH_sub, hscan.1.inDead_sub, hscan.1.disj_HD,
          hscan.1.act_iff, hscan.1.seed_sub, hscan.1.H_sub_K, hscan.1.K_disj_dead,
          hscan.1.anti_DA⟩
        rw [hfilt_s.2 z]
        exact ⟨hinv.hactL_sup z (hscan.2.2.1 z hz), hz⟩
      have hactL_sub2 :
          ∀ z : Fin n, z ∈ ({ st1 with activeList := actL } : CmsaData n).activeList →
            ({ st1 with activeList := actL } : CmsaData n).active.getD z.1 false = true := by
        intro z hz
        rw [hfilt_s.2 z] at hz
        exact hz.2
      have hdrop : actPot n st1.active + 1 ≤ actPot n st.active := hscan.2.2.2.1 hMs_ne
      have hrec := ih { st1 with activeList := actL } hinv2 hactL_sub2 (by dsimp only; omega)
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have hscan_t :
          actPot n st1.active * (46 * n + 28 * G.numEdges + 41) +
            (cmsaScanComps G inU Ms st).time ≤
          actPot n st.active * (46 * n + 28 * G.numEdges + 41) + 1 := hscan.2.2.2.2
      have hrec_t :
          (cmsaRound G inU fuel { st1 with activeList := actL }).time ≤
            actPot n st1.active * (63 * n + 36 * G.numEdges + 51) + 1 := hrec.2.2
      have hmul1 : actPot n st1.active * (63 * n + 36 * G.numEdges + 51) =
          actPot n st1.active * (46 * n + 28 * G.numEdges + 41) +
            actPot n st1.active * (17 * n + 8 * G.numEdges + 10) := by ring
      have hmul2 : (actPot n st1.active + 1) * (17 * n + 8 * G.numEdges + 10) ≤
          actPot n st.active * (17 * n + 8 * G.numEdges + 10) :=
        Nat.mul_le_mul_right _ hdrop
      have hmul3 : actPot n st.active * (63 * n + 36 * G.numEdges + 51) =
          actPot n st.active * (46 * n + 28 * G.numEdges + 41) +
            actPot n st.active * (17 * n + 8 * G.numEdges + 10) := by ring
      rw [Nat.add_mul, Nat.one_mul] at hmul2
      omega

private lemma cmsaInit_inv {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n)) :
    let inU := (tMarkList n U).ret
    let initH := (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
      (cmsaInitSeedItem inU)).ret
    let initAct := (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
      (cmsaInitActItem inU initH.1)).ret
    CmsaInv G U seed ⟨initH.1, Array.replicate n false, initH.2, initAct.1, initAct.2⟩ := by
  have hinU : ∀ z : Fin n, (tMarkList n U).ret.getD z.1 false = decide (z ∈ U) :=
    tMarkList_getD n U
  have hH := cmsaInitSeed_spec (tMarkList n U).ret U seed hinU
  have hA := cmsaInitAct_spec (tMarkList n U).ret
    (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
      (cmsaInitSeedItem (tMarkList n U).ret)).ret.1 U hinU
  refine ⟨hH.1, Array.size_replicate, hA.1, hA.2.1, fun z hz ↦ (hA.2.2.1 z).mpr hz, hH.2.1,
    hH.2.2.1, fun z hz ↦ ((hH.2.2.2 z).mp hz).1,
    fun z hz ↦ by rw [arrGetD_replicate_bool false z] at hz; exact Bool.noConfusion hz,
    fun z _ ↦ arrGetD_replicate_bool false z,
    fun z ↦ ?_,
    fun z hzS hzU ↦ (hH.2.2.2 z).mpr ⟨hzU, hzS⟩,
    fun z hzH ↦ ?_,
    fun z _ ↦ arrGetD_replicate_bool false z,
    fun d _ hdd _ ↦ by rw [arrGetD_replicate_bool false d] at hdd; exact Bool.noConfusion hdd⟩
  · rw [hA.2.2.2 z, arrGetD_replicate_bool false z]; simp
  · obtain ⟨hzU, hzS⟩ := (hH.2.2.2 z).mp hzH
    exact ⟨⟨z, hzU⟩, SimpleGraph.subset_monophonicHull _ _ ⟨hzU, hzS⟩, rfl⟩

/-- Worst-case `TimeM ℕ` RAM-operation bound for `cmsaHull`: at most `O(n(n + m) + |U| + |seed|)`
ticks (i.e. `O(n(n + m))` for duplicate-free lists of length `≤ n`). -/
theorem cmsaHull_time_le {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n)) :
    (cmsaHull G U seed).time ≤
      63 * n * n + 36 * n * G.numEdges + 63 * n + 2 * U.length + 5 * seed.length + 11 := by
  have hinU : ∀ z : Fin n, (tMarkList n U).ret.getD z.1 false = decide (z ∈ U) :=
    tMarkList_getD n U
  have hA := cmsaInitAct_spec (tMarkList n U).ret
    (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
      (cmsaInitSeedItem (tMarkList n U).ret)).ret.1 U hinU
  have hm := tMarkList_time_le n U
  have hs := tFoldl_time_le seed (Array.replicate n false, ([] : List (Fin n)))
    (cmsaInitSeedItem (tMarkList n U).ret) 4 (fun st w _ ↦ by
    dsimp only [cmsaInitSeedItem]; split_ifs <;> simp)
  have hf := tFinList_time n
  have ha := tFoldl_time_le (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
    (cmsaInitActItem (tMarkList n U).ret
      (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitSeedItem (tMarkList n U).ret)).ret.1) 4 (fun st x _ ↦ by
    dsimp only [cmsaInitActItem]; split_ifs <;> simp)
  have hf_len : (tFinList n).ret.length = n := by rw [tFinList_ret, List.length_finRange]
  have hr := cmsaRound_inv G U seed (tMarkList n U).ret hinU n
    ⟨(tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitSeedItem (tMarkList n U).ret)).ret.1,
      Array.replicate n false,
      (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitSeedItem (tMarkList n U).ret)).ret.2,
      (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitActItem (tMarkList n U).ret
          (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
            (cmsaInitSeedItem (tMarkList n U).ret)).ret.1)).ret.1,
      (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitActItem (tMarkList n U).ret
          (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
            (cmsaInitSeedItem (tMarkList n U).ret)).ret.1)).ret.2⟩
    (cmsaInit_inv G U seed) (fun z hz ↦ (hA.2.2.1 z).mp hz) (actPot_le n _)
  have hpot_le : actPot n
      (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitActItem (tMarkList n U).ret
          (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
            (cmsaInitSeedItem (tMarkList n U).ret)).ret.1)).ret.1 ≤ n :=
    actPot_le n _
  have hmul : actPot n
      (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitActItem (tMarkList n U).ret
          (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
            (cmsaInitSeedItem (tMarkList n U).ret)).ret.1)).ret.1 *
      (63 * n + 36 * G.numEdges + 51) ≤
      n * (63 * n + 36 * G.numEdges + 51) := Nat.mul_le_mul_right _ hpot_le
  have hr_t : (cmsaRound G (tMarkList n U).ret n
      { inH := (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
          (cmsaInitSeedItem (tMarkList n U).ret)).ret.1,
        inDead := Array.replicate n false,
        hList := (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
          (cmsaInitSeedItem (tMarkList n U).ret)).ret.2,
        active := (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
          (cmsaInitActItem (tMarkList n U).ret
            (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
              (cmsaInitSeedItem (tMarkList n U).ret)).ret.1)).ret.1,
        activeList := (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
          (cmsaInitActItem (tMarkList n U).ret
            (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
              (cmsaInitSeedItem (tMarkList n U).ret)).ret.1)).ret.2 }).time ≤
      actPot n (tFoldl (tFinList n).ret (Array.replicate n false, ([] : List (Fin n)))
        (cmsaInitActItem (tMarkList n U).ret
          (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
            (cmsaInitSeedItem (tMarkList n U).ret)).ret.1)).ret.1 *
        (63 * n + 36 * G.numEdges + 51) + 1 := hr.2.2
  simp only [cmsaHull, TimeM.time_bind, tArrReplicate_time, tArrReplicate_ret, tTick_time]
  rw [hf_len] at ha
  have hexp : n * (63 * n + 36 * G.numEdges + 51) =
      63 * n * n + 36 * n * G.numEdges + 51 * n := by ring
  omega

/-- Full correctness of `cmsaHull`: returns a duplicate-free list whose vertex set equals the
monophonic convex hull of `seed ∩ U` in the induced subgraph `G[U]`. -/
theorem cmsaHull_correct {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n)) :
    let Uset : Set (Fin n) := {z : Fin n | z ∈ U}
    (cmsaHull G U seed).ret.Nodup ∧
    {z : Fin n | z ∈ (cmsaHull G U seed).ret} =
      Subtype.val '' (G.toSimpleGraph.induce Uset).monophonicHull
        (Subtype.val ⁻¹' (Uset ∩ {z : Fin n | z ∈ seed})) := by
  have hinU : ∀ z : Fin n, (tMarkList n U).ret.getD z.1 false = decide (z ∈ U) :=
    tMarkList_getD n U
  have hA := cmsaInitAct_spec (tMarkList n U).ret
    (tFoldl seed (Array.replicate n false, ([] : List (Fin n)))
      (cmsaInitSeedItem (tMarkList n U).ret)).ret.1 U hinU
  have hr := cmsaRound_inv G U seed (tMarkList n U).ret hinU n _
    (cmsaInit_inv G U seed) (fun z hz ↦ (hA.2.2.1 z).mp hz) (actPot_le n _)
  set finSt := (cmsaRound G (tMarkList n U).ret n _).ret
  have hinv : CmsaInv G U seed finSt := hr.1
  have hnil : finSt.activeList = [] := hr.2.1
  have hres : (cmsaHull G U seed).ret = finSt.hList := rfl
  rw [hres]
  refine ⟨hinv.hhL_nd, Set.ext fun z ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [← hinv.hhL_iff z]
  constructor
  · exact hinv.H_sub_K z
  · intro hzK
    obtain ⟨⟨w, hwU⟩, hwK, rfl⟩ := hzK
    have hna : finSt.active.getD w.1 false = false := by
      cases hwa : finSt.active.getD w.1 false
      · rfl
      · have hmem := hinv.hactL_sup w hwa
        rw [hnil] at hmem; simp at hmem
    have hnd := hinv.K_disj_dead w ⟨⟨w, hwU⟩, hwK, rfl⟩
    cases hwh : finSt.inH.getD w.1 false
    · have hact := (hinv.act_iff w).mpr ⟨hwU, hwh, hnd⟩
      rw [hna] at hact; exact Bool.noConfusion hact
    · rfl

end Papers.arxiv_2602_19189


