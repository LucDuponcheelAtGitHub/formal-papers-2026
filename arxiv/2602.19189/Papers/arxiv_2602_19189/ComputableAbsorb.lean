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

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import Mathlib.Tactic.Linarith

/-!
# Computable Shortest-Path Absorption Subroutine (`tAbsorbPath`)

This module provides the `O(n + m)` BFS-based shortest-path finder `tAbsorbPath`: given `G`, a
subset `M`, and non-adjacent `u, v ∉ M` joined by a path whose internal vertices lie in `M`, it
returns a nonempty `Nodup` list of internal vertices in `M` lying on an induced `u`–`v` path.

## Main declarations

- `Papers.arxiv_2602_19189.tAbsorbPath`
- `Papers.arxiv_2602_19189.tAbsorbPath_time_le`
- `Papers.arxiv_2602_19189.tAbsorbPath_spec`
-/

public section

namespace Papers.arxiv_2602_19189

open Cslib.Algorithms.Lean
open SimpleGraph

section AbsorbPath

private lemma list_sum_linear {n : ℕ} (G : AdjGraph n) (l : List (Fin n)) (a b : ℕ) :
    (l.map fun z ↦ a * (G.adj z).length + b).sum =
      a * (l.map fun z ↦ (G.adj z).length).sum + b * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private def bfsReach {n : ℕ} (G : AdjGraph n) (M : List (Fin n)) (u : Fin n)
    (k : ℕ) (z : Fin n) : Prop :=
  ∃ p : G.toSimpleGraph.Walk u z, p.length = k + 1 ∧ ∀ t ∈ p.support.tail, t ∈ M

private def bfsStepItem {n : ℕ} (inM : Array Bool) (d : ℕ) (src : Fin n)
    (s : Array Bool × Array ℕ × Array (Fin n) × List (Fin n)) (y : Fin n) :
    TimeM ℕ (Array Bool × Array ℕ × Array (Fin n) × List (Fin n)) :=
  if inM.getD y.1 false && !s.1.getD y.1 false then
    ⟨(s.1.setIfInBounds y.1 true, s.2.1.setIfInBounds y.1 d,
      s.2.2.1.setIfInBounds y.1 src, y :: s.2.2.2), 5⟩
  else
    ⟨s, 3⟩

private def tBfs {n : ℕ} (G : AdjGraph n) (inM : Array Bool) :
    ℕ → List (Fin n) → ℕ → Array Bool → Array ℕ → Array (Fin n) →
      TimeM ℕ (Array Bool × Array ℕ × Array (Fin n))
  | 0, _, _, vis, dArr, par => tTick (vis, dArr, par)
  | _ + 1, [], _, vis, dArr, par => tTick (vis, dArr, par)
  | fuel + 1, curr, d, vis, dArr, par => do
    let step ← tFoldl curr (vis, dArr, par, ([] : List (Fin n))) fun st x ↦
      tFoldl (G.adj x) st (bfsStepItem inM (d + 1) x)
    tBfs G inM fuel step.2.2.2 (d + 1) step.1 step.2.1 step.2.2.1

private def tBacktrack {n : ℕ} (par : Array (Fin n)) :
    ℕ → Fin n → List (Fin n) → TimeM ℕ (List (Fin n))
  | 0, cur, acc => tTick (cur :: acc)
  | k + 1, cur, acc => do
    let p : TimeM ℕ (Fin n) := ⟨par.getD cur.1 cur, 1⟩
    let prev ← p
    tBacktrack par k prev (cur :: acc)

private def bestNbrStep {n : ℕ} (vis : Array Bool) (dArr : Array ℕ)
    (acc : Option (Fin n)) (w : Fin n) : TimeM ℕ (Option (Fin n)) :=
  if vis.getD w.1 false then
    match acc with
    | none => tTick (some w)
    | some b =>
      if dArr.getD w.1 0 < dArr.getD b.1 0 then tTick (some w) else tTick (some b)
  else
    tTick acc

/-- Find an induced path between non-adjacent vertices `u, v ∉ M` whose internal vertices all
lie in `M` (given `N(u) ∩ M ≠ ∅` and `N(v) ∩ M ≠ ∅`), returning the nonempty list of internal
vertices in `O(n + m)` operations. -/
@[nolint defsWithUnderscore]
def tAbsorbPath {n : ℕ} (G : AdjGraph n) (M : List (Fin n)) (u v : Fin n) :
    TimeM ℕ (List (Fin n)) := do
  let inM ← tMarkList n M
  let vis0 ← tArrReplicate n false
  let dArr0 ← tArrReplicate n 0
  let par0 ← tArrReplicate n u
  let init ← tFoldl (G.adj u) (vis0, dArr0, par0, ([] : List (Fin n))) (bfsStepItem inM 0 u)
  let bfsRes ← tBfs G inM n init.2.2.2 0 init.1 init.2.1 init.2.2.1
  let ob ← tFoldl (G.adj v) none (bestNbrStep bfsRes.1 bfsRes.2.1)
  match ob with
  | none => tTick []
  | some w0 =>
    let k := min (bfsRes.2.1.getD w0.1 0) n
    tBacktrack bfsRes.2.2 k w0 []

private def bfsVisPot {n : ℕ} (G : AdjGraph n) (vis : Array Bool) : ℕ :=
  ((List.finRange n).map fun z ↦
    if !vis.getD z.1 false then 6 * (G.adj z).length + 9 else 0).sum

private def bfsListPot {n : ℕ} (G : AdjGraph n) (l : List (Fin n)) : ℕ :=
  (l.map fun z ↦ 6 * (G.adj z).length + 7).sum

private lemma bfsVisPot_set_of_false {n : ℕ} (G : AdjGraph n) {vis : Array Bool}
    (hvis : vis.size = n) (y : Fin n) (hy : vis.getD y.1 false = false) :
    bfsVisPot G (vis.setIfInBounds y.1 true) + (6 * (G.adj y).length + 9) = bfsVisPot G vis := by
  have hgen : ∀ l : List (Fin n), l.Nodup → y ∈ l →
      (l.map fun z ↦ if !(vis.setIfInBounds y.1 true).getD z.1 false then
        6 * (G.adj z).length + 9 else 0).sum + (6 * (G.adj y).length + 9) =
      (l.map fun z ↦ if !vis.getD z.1 false then 6 * (G.adj z).length + 9 else 0).sum := by
    intro l; induction l with
    | nil => intro _ hmem; simp at hmem
    | cons a l ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rw [arrGetD_setIfInBounds_bool hvis y a true]
      rcases List.mem_cons.mp hmem with rfl | hyl
      · have hrest : (l.map fun z ↦ if !(vis.setIfInBounds y.1 true).getD z.1 false then
            6 * (G.adj z).length + 9 else 0).sum =
            (l.map fun z ↦ if !vis.getD z.1 false then 6 * (G.adj z).length + 9 else 0).sum := by
          congr 1; refine List.map_congr_left fun z hz ↦ ?_
          have hyz : y ≠ z := fun h ↦ hnd.1 (h ▸ hz)
          rw [arrGetD_setIfInBounds_bool hvis y z true,
            ite_eq_right_iff.mpr fun h ↦ (hyz h).elim]
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hy, Bool.not_false]
        omega
      · have hya : y ≠ a := fun h ↦ hnd.1 (h ▸ hyl)
        have ih' := ih hnd.2 hyl
        simp only [ite_eq_right_iff.mpr fun h ↦ (hya h).elim]
        omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange y)

private lemma bfsStep_pot {n : ℕ} (G : AdjGraph n) (inM : Array Bool) (d : ℕ) (src : Fin n)
    (l : List (Fin n)) (st : Array Bool × Array ℕ × Array (Fin n) × List (Fin n))
    (hsz : st.1.size = n) :
    let r := tFoldl l st (bfsStepItem inM d src)
    r.ret.1.size = n ∧
    bfsVisPot G r.ret.1 + bfsListPot G r.ret.2.2.2 + r.time ≤
      bfsVisPot G st.1 + bfsListPot G st.2.2.2 + 6 * l.length + 1 := by
  induction l generalizing st with
  | nil => simp [hsz]
  | cons y l ih =>
    simp only [tFoldl_cons, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    dsimp only [bfsStepItem]
    by_cases hc : (inM.getD y.1 false && !st.1.getD y.1 false) = true
    · have hyf : st.1.getD y.1 false = false := by
        simpa using (Bool.and_eq_true _ _ |>.mp hc).2
      have hrec := ih (st.1.setIfInBounds y.1 true, st.2.1.setIfInBounds y.1 d,
        st.2.2.1.setIfInBounds y.1 src, y :: st.2.2.2)
        (by simpa [Array.size_setIfInBounds] using hsz)
      have hdrop := bfsVisPot_set_of_false G hsz y hyf
      simp only [hc, ↓reduceIte] at hrec ⊢
      simp only [bfsListPot, List.map_cons, List.sum_cons] at hrec ⊢
      exact ⟨hrec.1, by omega⟩
    · have hrec := ih st hsz
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
      exact ⟨hrec.1, by omega⟩

private lemma tBfs_pot {n : ℕ} (G : AdjGraph n) (inM : Array Bool) :
    ∀ (fuel : ℕ) (curr : List (Fin n)) (d : ℕ)
      (vis : Array Bool) (dArr : Array ℕ) (par : Array (Fin n)),
      vis.size = n →
      bfsVisPot G (tBfs G inM fuel curr d vis dArr par).ret.1 +
          (tBfs G inM fuel curr d vis dArr par).time ≤
        bfsVisPot G vis + bfsListPot G curr + fuel + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro curr d vis dArr par _
    simp [tBfs]
  | succ fuel ih =>
    intro curr d vis dArr par hvis
    cases curr with
    | nil => simp [tBfs]; omega
    | cons c0 cs =>
      have hlayer : ∀ (xs : List (Fin n))
          (st : Array Bool × Array ℕ × Array (Fin n) × List (Fin n)), st.1.size = n →
          let res := tFoldl xs st fun s x ↦ tFoldl (G.adj x) s (bfsStepItem inM (d + 1) x)
          res.ret.1.size = n ∧
          bfsVisPot G res.ret.1 + bfsListPot G res.ret.2.2.2 + res.time ≤
            bfsVisPot G st.1 + bfsListPot G st.2.2.2 + bfsListPot G xs + 1 := by
        intro xs; induction xs with
        | nil => intro st hsz; simp [hsz]
        | cons x xs ihx =>
          intro st hsz
          simp only [tFoldl_cons, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
            bfsListPot, List.map_cons, List.sum_cons]
          have h1 := bfsStep_pot G inM (d + 1) x (G.adj x) st hsz
          have h2 := ihx (tFoldl (G.adj x) st (bfsStepItem inM (d + 1) x)).ret h1.1
          simp only [bfsListPot] at h1 h2 ⊢
          exact ⟨h2.1, by omega⟩
      let step := tFoldl (c0 :: cs) (vis, dArr, par, ([] : List (Fin n))) fun s x ↦
        tFoldl (G.adj x) s (bfsStepItem inM (d + 1) x)
      have hl := hlayer (c0 :: cs) (vis, dArr, par, []) hvis
      have hnil : bfsListPot G ([] : List (Fin n)) = 0 := rfl
      have hrec := ih step.ret.2.2.2 (d + 1) step.ret.1 step.ret.2.1 step.ret.2.2.1 hl.1
      change step.ret.1.size = n ∧
        bfsVisPot G step.ret.1 + bfsListPot G step.ret.2.2.2 + step.time ≤
          bfsVisPot G vis + bfsListPot G [] + bfsListPot G (c0 :: cs) + 1 at hl
      rw [hnil] at hl
      simp only [tBfs, TimeM.time_bind, TimeM.ret_bind]
      change bfsVisPot G (tBfs G inM fuel step.ret.2.2.2 (d + 1) step.ret.1 step.ret.2.1
          step.ret.2.2.1).ret.1 +
          (step.time + (tBfs G inM fuel step.ret.2.2.2 (d + 1) step.ret.1 step.ret.2.1
            step.ret.2.2.1).time) ≤
        bfsVisPot G vis + bfsListPot G (c0 :: cs) + (fuel + 1) + 1
      omega

private lemma tBacktrack_time_le {n : ℕ} (par : Array (Fin n)) (k : ℕ)
    (cur : Fin n) (acc : List (Fin n)) :
    (tBacktrack par k cur acc).time ≤ 2 * k + 1 := by
  induction k generalizing cur acc with
  | zero => simp [tBacktrack]
  | succ k ih =>
    have hrec := ih (par.getD cur.1 cur) (cur :: acc)
    simp only [tBacktrack, TimeM.time_bind]
    change 1 + (tBacktrack par k (par.getD cur.1 cur) (cur :: acc)).time ≤ 2 * (k + 1) + 1
    omega

theorem tAbsorbPath_time_le {n : ℕ} (G : AdjGraph n) (M : List (Fin n)) (hM : M.Nodup)
    (u v : Fin n) :
    (tAbsorbPath G M u v).time ≤ 26 * n + 12 * G.numEdges + 20 := by
  have hm := tMarkList_time_le n M
  have hM_len : M.length ≤ n := by
    calc M.length = M.toFinset.card := (List.toFinset_card_of_nodup hM).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hu_len : (G.adj u).length ≤ n := by
    calc (G.adj u).length = (G.adj u).toFinset.card :=
          (List.toFinset_card_of_nodup (G.nodup u)).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hv_len : (G.adj v).length ≤ n := by
    calc (G.adj v).length = (G.adj v).toFinset.card :=
          (List.toFinset_card_of_nodup (G.nodup v)).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  let init := tFoldl (G.adj u)
    (Array.replicate n false, Array.replicate n 0, Array.replicate n u, ([] : List (Fin n)))
    (bfsStepItem (tMarkList n M).ret 0 u)
  have hinit := bfsStep_pot G (tMarkList n M).ret 0 u (G.adj u)
    (Array.replicate n false, Array.replicate n 0, Array.replicate n u, [])
    Array.size_replicate
  have hnil : bfsListPot G ([] : List (Fin n)) = 0 := rfl
  change init.ret.1.size = n ∧
    bfsVisPot G init.ret.1 + bfsListPot G init.ret.2.2.2 + init.time ≤
      bfsVisPot G (Array.replicate n false) + bfsListPot G [] +
        6 * (G.adj u).length + 1 at hinit
  rw [hnil] at hinit
  let bfsRes := tBfs G (tMarkList n M).ret n init.ret.2.2.2 0
    init.ret.1 init.ret.2.1 init.ret.2.2.1
  have hbfs := tBfs_pot G (tMarkList n M).ret n init.ret.2.2.2 0
    init.ret.1 init.ret.2.1 init.ret.2.2.1 hinit.1
  change bfsVisPot G bfsRes.ret.1 + bfsRes.time ≤
    bfsVisPot G init.ret.1 + bfsListPot G init.ret.2.2.2 + n + 1 at hbfs
  have hvis0 : bfsVisPot G (Array.replicate n false) ≤ 12 * G.numEdges + 9 * n := by
    have hsum : bfsVisPot G (Array.replicate n false) =
        ((List.finRange n).map fun z ↦ 6 * (G.adj z).length + 9).sum := by
      simp only [bfsVisPot]
      congr 1; refine List.map_congr_left fun z _ ↦ ?_
      rw [arrGetD_replicate_bool false z]; rfl
    have hlin := list_sum_linear G (List.finRange n) 6 9
    rw [List.length_finRange] at hlin
    have hdeg := G.sumDeg_eq_two_mul_numEdges
    rw [AdjGraph.sumDeg_def] at hdeg
    omega
  let ob := tFoldl (G.adj v) (none : Option (Fin n))
    (bestNbrStep bfsRes.ret.1 bfsRes.ret.2.1)
  have hob := tFoldl_time_le (G.adj v) (none : Option (Fin n))
    (bestNbrStep bfsRes.ret.1 bfsRes.ret.2.1) 1 (fun acc w _ ↦ by
    dsimp only [bestNbrStep]
    by_cases hw : bfsRes.ret.1.getD w.1 false = true
    · simp only [hw, ↓reduceIte]
      cases acc with
      | none => exact le_rfl
      | some b =>
        by_cases hlt : bfsRes.ret.2.1.getD w.1 0 < bfsRes.ret.2.1.getD b.1 0 <;>
          simp only [hlt, ↓reduceIte, tTick_time, le_refl]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, tTick_time, le_refl])
  change ob.time ≤ (1 + 1) * (G.adj v).length + 1 at hob
  have htime : (tAbsorbPath G M u v).time = (tMarkList n M).time +
      ((n + 1) + ((n + 1) + ((n + 1) + (init.time + (bfsRes.time + (ob.time +
        (match ob.ret with
        | none => (tTick ([] : List (Fin n))).time
        | some w0 =>
          (tBacktrack bfsRes.ret.2.2
            (min (bfsRes.ret.2.1.getD w0.1 0) n) w0 []).time))))))) := by
    simp only [tAbsorbPath, TimeM.time_bind, tArrReplicate_time, tArrReplicate_ret]
    cases ob.ret <;> rfl
  rw [htime]
  cases hob_ret : ob.ret with
  | none =>
    dsimp only
    simp only [tTick_time]
    omega
  | some w0 =>
    dsimp only
    have hbt := tBacktrack_time_le bfsRes.ret.2.2
      (min (bfsRes.ret.2.1.getD w0.1 0) n) w0 []
    have hmin : min (bfsRes.ret.2.1.getD w0.1 0) n ≤ n := Nat.min_le_right _ _
    omega

private lemma bfsScan_spec {n : ℕ} (_G : AdjGraph n) (inM : Array Bool) (M : List (Fin n))
    (hinM : ∀ z : Fin n, inM.getD z.1 false = decide (z ∈ M)) (d : ℕ) (src : Fin n)
    (l : List (Fin n)) (vis : Array Bool) (dArr : Array ℕ) (par : Array (Fin n))
    (next : List (Fin n)) (hvis : vis.size = n) (hd : dArr.size = n) (hp : par.size = n)
    (hnd : next.Nodup) (hnv : ∀ z ∈ next, vis.getD z.1 false = true) :
    let res := (tFoldl l (vis, dArr, par, next) (bfsStepItem inM d src)).ret
    res.1.size = n ∧ res.2.1.size = n ∧ res.2.2.1.size = n ∧ res.2.2.2.Nodup ∧
    (∀ z ∈ res.2.2.2, res.1.getD z.1 false = true) ∧
    (∀ z : Fin n, vis.getD z.1 false = true →
      res.1.getD z.1 false = true ∧ res.2.1.getD z.1 0 = dArr.getD z.1 0 ∧
        res.2.2.1.getD z.1 z = par.getD z.1 z) ∧
    (∀ z : Fin n, res.1.getD z.1 false = true ↔
      vis.getD z.1 false = true ∨ (z ∈ l ∧ z ∈ M)) ∧
    (∀ z : Fin n, z ∈ res.2.2.2 ↔
      z ∈ next ∨ (vis.getD z.1 false = false ∧ z ∈ l ∧ z ∈ M)) ∧
    (∀ z : Fin n, vis.getD z.1 false = false → res.1.getD z.1 false = true →
      res.2.1.getD z.1 0 = d ∧ res.2.2.1.getD z.1 z = src) := by
  induction l generalizing vis dArr par next with
  | nil =>
    simp only [tFoldl_nil, tTick_ret]
    exact ⟨hvis, hd, hp, hnd, hnv, fun _ hz ↦ ⟨hz, trivial, trivial⟩,
      fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun h0 ↦ by simp at h0)⟩,
      fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun h0 ↦ by simp at h0)⟩,
      fun z hzf hzt ↦ by rw [hzf] at hzt; exact Bool.noConfusion hzt⟩
  | cons y l ih =>
    simp only [tFoldl_cons, TimeM.ret_bind]
    dsimp only [bfsStepItem]
    by_cases hc : (inM.getD y.1 false && !vis.getD y.1 false) = true
    · have hyM : y ∈ M := by
        have h1 := (Bool.and_eq_true _ _ |>.mp hc).1
        rw [hinM y, decide_eq_true_eq] at h1
        exact h1
      have hyf : vis.getD y.1 false = false := by
        simpa using (Bool.and_eq_true _ _ |>.mp hc).2
      have hy_not : y ∉ next := fun hmem ↦ by
        have := hnv y hmem; rw [hyf] at this; exact Bool.noConfusion this
      have hnv' : ∀ z ∈ y :: next, (vis.setIfInBounds y.1 true).getD z.1 false = true := by
        intro z hz
        rw [arrGetD_setIfInBounds_bool hvis y z true]
        rcases List.mem_cons.mp hz with hzy | hzn
        · rw [hzy]; simp
        · by_cases hyz : y = z <;> simp [hyz, hnv z hzn]
      have hrec := ih (vis.setIfInBounds y.1 true) (dArr.setIfInBounds y.1 d)
        (par.setIfInBounds y.1 src) (y :: next)
        (by simpa [Array.size_setIfInBounds] using hvis)
        (by simpa [Array.size_setIfInBounds] using hd)
        (by simpa [Array.size_setIfInBounds] using hp)
        (List.nodup_cons.mpr ⟨hy_not, hnd⟩) hnv'
      simp only [hc, ↓reduceIte]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro z hz
        have hne : y ≠ z := fun heq ↦ by rw [heq, hz] at hyf; exact Bool.noConfusion hyf
        have h1 : (vis.setIfInBounds y.1 true).getD z.1 false = true := by
          rw [arrGetD_setIfInBounds_bool hvis y z true, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
          exact hz
        have hr := hrec.2.2.2.2.2.1 z h1
        refine ⟨hr.1, ?_, ?_⟩
        · rw [hr.2.1, arrGetD_setIfInBounds_gen hd y z d 0 0,
            ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
        · rw [hr.2.2, arrGetD_setIfInBounds_gen hp y z src z z,
            ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
      · intro z
        rw [hrec.2.2.2.2.2.2.1 z, arrGetD_setIfInBounds_bool hvis y z true, List.mem_cons]
        by_cases hyz : y = z
        · subst hyz; simp [hyM]
        · have hzy : z ≠ y := fun h ↦ hyz h.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)]
          simp only [hzy, false_or]
      · intro z
        rw [hrec.2.2.2.2.2.2.2.1 z, arrGetD_setIfInBounds_bool hvis y z true, List.mem_cons,
          List.mem_cons]
        by_cases hyz : y = z
        · subst hyz; simp [hyf, hyM]
        · have hzy : z ≠ y := fun h ↦ hyz h.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)]
          constructor
          · rintro ((hz | hzn) | ⟨hzf, hzl, hzM⟩)
            · exact (hzy hz).elim
            · exact Or.inl hzn
            · exact Or.inr ⟨hzf, Or.inr hzl, hzM⟩
          · rintro (hzn | ⟨hzf, hzy' | hzl, hzM⟩)
            · exact Or.inl (Or.inr hzn)
            · exact (hzy hzy').elim
            · exact Or.inr ⟨hzf, hzl, hzM⟩
      · intro z hzf hzt
        by_cases hyz : y = z
        · subst hyz
          have h1 : (vis.setIfInBounds y.1 true).getD y.1 false = true := by
            rw [arrGetD_setIfInBounds_bool hvis y y true]; simp
          have hr := hrec.2.2.2.2.2.1 y h1
          refine ⟨?_, ?_⟩
          · rw [hr.2.1, arrGetD_setIfInBounds_gen hd y y d 0 0]; simp
          · rw [hr.2.2, arrGetD_setIfInBounds_gen hp y y src y y]; simp
        · have h1 : (vis.setIfInBounds y.1 true).getD z.1 false = false := by
            rw [arrGetD_setIfInBounds_bool hvis y z true,
              ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)]
            exact hzf
          exact hrec.2.2.2.2.2.2.2.2 z h1 hzt
    · have hrec := ih vis dArr par next hvis hd hp hnd hnv
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, ?_,
        hrec.2.2.2.2.2.2.2.2⟩
      · intro z
        rw [hrec.2.2.2.2.2.2.1 z, List.mem_cons]
        constructor
        · rintro (hz | ⟨hzl, hzM⟩)
          · exact Or.inl hz
          · exact Or.inr ⟨Or.inr hzl, hzM⟩
        · rintro (hz | ⟨hzy | hzl, hzM⟩)
          · exact Or.inl hz
          · rw [← hzy] at hc
            simp only [Bool.and_eq_true, hinM, decide_eq_true_eq, Bool.not_eq_true',
              not_and] at hc
            cases hzv : vis.getD z.1 false
            · exact (hc hzM hzv).elim
            · exact Or.inl rfl
          · exact Or.inr ⟨hzl, hzM⟩
      · intro z
        rw [hrec.2.2.2.2.2.2.2.1 z, List.mem_cons]
        constructor
        · rintro (hzn | ⟨hzf, hzl, hzM⟩)
          · exact Or.inl hzn
          · exact Or.inr ⟨hzf, Or.inr hzl, hzM⟩
        · rintro (hzn | ⟨hzf, hzy | hzl, hzM⟩)
          · exact Or.inl hzn
          · rw [← hzy] at hc
            simp only [Bool.and_eq_true, hinM, decide_eq_true_eq, Bool.not_eq_true',
              not_and] at hc
            exact (hc hzM hzf).elim
          · exact Or.inr ⟨hzf, hzl, hzM⟩

private structure BfsInv {n : ℕ} (G : AdjGraph n) (M : List (Fin n)) (u : Fin n)
    (curr : List (Fin n)) (d : ℕ) (vis : Array Bool) (dArr : Array ℕ)
    (par : Array (Fin n)) : Prop where
  hvis_sz : vis.size = n
  hd_sz : dArr.size = n
  hpar_sz : par.size = n
  mem_M : ∀ z : Fin n, vis.getD z.1 false = true → z ∈ M
  d_le : ∀ z : Fin n, vis.getD z.1 false = true → dArr.getD z.1 0 ≤ d
  curr_iff : ∀ z : Fin n, z ∈ curr ↔ (vis.getD z.1 false = true ∧ dArr.getD z.1 0 = d)
  curr_nd : curr.Nodup
  reach : ∀ z : Fin n, vis.getD z.1 false = true → bfsReach G M u (dArr.getD z.1 0) z
  par_zero : ∀ z : Fin n, vis.getD z.1 false = true → dArr.getD z.1 0 = 0 →
    G.toSimpleGraph.Adj u z
  par_succ : ∀ z : Fin n, ∀ k : ℕ, vis.getD z.1 false = true → dArr.getD z.1 0 = k + 1 →
    vis.getD (par.getD z.1 z).1 false = true ∧
      dArr.getD (par.getD z.1 z).1 0 = k ∧
      G.toSimpleGraph.Adj (par.getD z.1 z) z
  complete : ∀ k ≤ d, ∀ z : Fin n, bfsReach G M u k z →
    vis.getD z.1 false = true ∧ dArr.getD z.1 0 ≤ k

private lemma tBfs_step_inv {n : ℕ} (G : AdjGraph n) (inM : Array Bool) (M : List (Fin n))
    (hinM : ∀ z : Fin n, inM.getD z.1 false = decide (z ∈ M)) (u : Fin n)
    (curr : List (Fin n)) (d : ℕ) (vis : Array Bool) (dArr : Array ℕ) (par : Array (Fin n))
    (hinv : BfsInv G M u curr d vis dArr par) :
    let step := (tFoldl curr (vis, dArr, par, ([] : List (Fin n))) fun st x ↦
      tFoldl (G.adj x) st (bfsStepItem inM (d + 1) x)).ret
    BfsInv G M u step.2.2.2 (d + 1) step.1 step.2.1 step.2.2.1 := by
  have hfold : ∀ (xs : List (Fin n))
      (st : Array Bool × Array ℕ × Array (Fin n) × List (Fin n)),
      st.1.size = n → st.2.1.size = n → st.2.2.1.size = n → st.2.2.2.Nodup →
      (∀ z ∈ st.2.2.2, st.1.getD z.1 false = true ∧ vis.getD z.1 false = false ∧
        st.2.1.getD z.1 0 = d + 1 ∧ st.2.2.1.getD z.1 z ∈ curr ∧
        G.toSimpleGraph.Adj (st.2.2.1.getD z.1 z) z) →
      (∀ z : Fin n, vis.getD z.1 false = true →
        st.1.getD z.1 false = true ∧ st.2.1.getD z.1 0 = dArr.getD z.1 0 ∧
          st.2.2.1.getD z.1 z = par.getD z.1 z) →
      (∀ z : Fin n, st.1.getD z.1 false = true →
        vis.getD z.1 false = true ∨ z ∈ st.2.2.2) →
      (∀ z : Fin n, st.1.getD z.1 false = true → z ∈ M) →
      (∀ x ∈ xs, x ∈ curr) →
      let res := (tFoldl xs st fun s x ↦ tFoldl (G.adj x) s (bfsStepItem inM (d + 1) x)).ret
      res.1.size = n ∧ res.2.1.size = n ∧ res.2.2.1.size = n ∧ res.2.2.2.Nodup ∧
      (∀ z ∈ res.2.2.2, res.1.getD z.1 false = true ∧ vis.getD z.1 false = false ∧
        res.2.1.getD z.1 0 = d + 1 ∧ res.2.2.1.getD z.1 z ∈ curr ∧
        G.toSimpleGraph.Adj (res.2.2.1.getD z.1 z) z) ∧
      (∀ z : Fin n, vis.getD z.1 false = true →
        res.1.getD z.1 false = true ∧ res.2.1.getD z.1 0 = dArr.getD z.1 0 ∧
          res.2.2.1.getD z.1 z = par.getD z.1 z) ∧
      (∀ z : Fin n, res.1.getD z.1 false = true →
        vis.getD z.1 false = true ∨ z ∈ res.2.2.2) ∧
      (∀ z : Fin n, res.1.getD z.1 false = true → z ∈ M) ∧
      (∀ x ∈ xs, ∀ z ∈ G.adj x, z ∈ M → res.1.getD z.1 false = true) := by
    intro xs; induction xs with
    | nil =>
      intro st h1 h2 h3 h4 h5 h6 h7 h8 _
      simp only [tFoldl_nil, tTick_ret]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ hx ↦ by simp at hx⟩
    | cons x xs ih =>
      intro st h1 h2 h3 h4 h5 h6 h7 h8 hxs
      simp only [tFoldl_cons, TimeM.ret_bind]
      have hx_curr : x ∈ curr := hxs x (by simp)
      have hs := bfsScan_spec G inM M hinM (d + 1) x (G.adj x) st.1 st.2.1 st.2.2.1 st.2.2.2
        h1 h2 h3 h4 (fun z hz ↦ (h5 z hz).1)
      let st1 := (tFoldl (G.adj x) st (bfsStepItem inM (d + 1) x)).ret
      have h5' : ∀ z ∈ st1.2.2.2, st1.1.getD z.1 false = true ∧ vis.getD z.1 false = false ∧
          st1.2.1.getD z.1 0 = d + 1 ∧ st1.2.2.1.getD z.1 z ∈ curr ∧
          G.toSimpleGraph.Adj (st1.2.2.1.getD z.1 z) z := by
        intro z hz
        have hzv : st1.1.getD z.1 false = true := hs.2.2.2.2.1 z hz
        rcases (hs.2.2.2.2.2.2.2.1 z).mp hz with hzn | ⟨hzf, hzg, hzM⟩
        · have hstz := h5 z hzn
          have hm := hs.2.2.2.2.2.1 z hstz.1
          exact ⟨hzv, hstz.2.1, hm.2.1 ▸ hstz.2.2.1, hm.2.2 ▸ hstz.2.2.2.1,
            hm.2.2 ▸ hstz.2.2.2.2⟩
        · have hzv_v : vis.getD z.1 false = false := by
            cases hgv : vis.getD z.1 false
            · rfl
            · have := (h6 z hgv).1; rw [this] at hzf; exact Bool.noConfusion hzf
          have hset := hs.2.2.2.2.2.2.2.2 z hzf hzv
          exact ⟨hzv, hzv_v, hset.1, hset.2 ▸ hx_curr, hset.2 ▸ hzg⟩
      have h6' : ∀ z : Fin n, vis.getD z.1 false = true →
          st1.1.getD z.1 false = true ∧ st1.2.1.getD z.1 0 = dArr.getD z.1 0 ∧
            st1.2.2.1.getD z.1 z = par.getD z.1 z := by
        intro z hz
        have hstz := h6 z hz
        have hm := hs.2.2.2.2.2.1 z hstz.1
        exact ⟨hm.1, hm.2.1 ▸ hstz.2.1, hm.2.2 ▸ hstz.2.2⟩
      have h7' : ∀ z : Fin n, st1.1.getD z.1 false = true →
          vis.getD z.1 false = true ∨ z ∈ st1.2.2.2 := by
        intro z hz
        rw [hs.2.2.2.2.2.2.1 z] at hz
        rcases hz with hst | ⟨hzg, hzM⟩
        · rcases h7 z hst with hv | hzn
          · exact Or.inl hv
          · exact Or.inr ((hs.2.2.2.2.2.2.2.1 z).mpr (Or.inl hzn))
        · cases hgv : st.1.getD z.1 false
          · exact Or.inr ((hs.2.2.2.2.2.2.2.1 z).mpr (Or.inr ⟨hgv, hzg, hzM⟩))
          · rcases h7 z hgv with hv | hzn
            · exact Or.inl hv
            · exact Or.inr ((hs.2.2.2.2.2.2.2.1 z).mpr (Or.inl hzn))
      have h8' : ∀ z : Fin n, st1.1.getD z.1 false = true → z ∈ M := by
        intro z hz
        rw [hs.2.2.2.2.2.2.1 z] at hz
        rcases hz with hst | ⟨_, hzM⟩
        · exact h8 z hst
        · exact hzM
      have hrec := ih st1 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 h5' h6' h7' h8'
        (fun w hw ↦ hxs w (by simp [hw]))
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, fun w hw z hzw hzM ↦ ?_⟩
      rcases List.mem_cons.mp hw with hwx | hwxs
      · rw [hwx] at hzw
        have hst1z : st1.1.getD z.1 false = true :=
          (hs.2.2.2.2.2.2.1 z).mpr (Or.inr ⟨hzw, hzM⟩)
        rcases h7' z hst1z with hv | hzn
        · exact (hrec.2.2.2.2.2.1 z hv).1
        · have hmem_res : ∀ (ys : List (Fin n))
              (q : Array Bool × Array ℕ × Array (Fin n) × List (Fin n)),
              q.1.size = n → q.2.1.size = n → q.2.2.1.size = n → q.2.2.2.Nodup →
              (∀ a ∈ q.2.2.2, q.1.getD a.1 false = true) →
              ∀ a : Fin n, q.1.getD a.1 false = true →
                (tFoldl ys q fun s u' ↦ tFoldl (G.adj u') s (bfsStepItem inM (d + 1) u')).ret.1.getD
                  a.1 false = true := by
            intro ys; induction ys with
            | nil => intro q _ _ _ _ _ a ha; exact ha
            | cons y0 ys ihy =>
              intro q q1 q2 q3 q4 q5 a ha
              simp only [tFoldl_cons, TimeM.ret_bind]
              have hs0 := bfsScan_spec G inM M hinM (d + 1) y0 (G.adj y0) q.1 q.2.1 q.2.2.1 q.2.2.2
                q1 q2 q3 q4 q5
              exact ihy _ hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1 a
                (hs0.2.2.2.2.2.1 a ha).1
          exact hmem_res xs st1 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 z hst1z
      · exact hrec.2.2.2.2.2.2.2.2 w hwxs z hzw hzM
  have hf := hfold curr (vis, dArr, par, []) hinv.hvis_sz hinv.hd_sz hinv.hpar_sz
    List.nodup_nil (fun _ h ↦ by simp at h) (fun _ hz ↦ ⟨hz, rfl, rfl⟩)
    (fun _ hz ↦ Or.inl hz) hinv.mem_M (fun _ hx ↦ hx)
  set step := (tFoldl curr (vis, dArr, par, ([] : List (Fin n))) fun st x ↦
    tFoldl (G.adj x) st (bfsStepItem inM (d + 1) x)).ret
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.2.2.2.1, ?_, ?_, hf.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hf.2.2.2.2.2.2.1 z hz with hv | hzn
    · have := hinv.d_le z hv
      have hm := hf.2.2.2.2.2.1 z hv
      omega
    · have := (hf.2.2.2.2.1 z hzn).2.2.1
      omega
  · intro z; constructor
    · intro hzn
      have hz := hf.2.2.2.2.1 z hzn
      exact ⟨hz.1, hz.2.2.1⟩
    · rintro ⟨hzv, hzd⟩
      rcases hf.2.2.2.2.2.2.1 z hzv with hv | hzn
      · have := hinv.d_le z hv
        have hm := hf.2.2.2.2.2.1 z hv
        omega
      · exact hzn
  · intro z hz
    rcases hf.2.2.2.2.2.2.1 z hz with hv | hzn
    · have hm := hf.2.2.2.2.2.1 z hv
      rw [hm.2.1]
      exact hinv.reach z hv
    · have hzn' := hf.2.2.2.2.1 z hzn
      rw [hzn'.2.2.1]
      have hx_vis := ((hinv.curr_iff _).mp hzn'.2.2.2.1).1
      have hx_d := ((hinv.curr_iff _).mp hzn'.2.2.2.1).2
      obtain ⟨p, hplen, hpsupp⟩ := hinv.reach _ hx_vis
      rw [hx_d] at hplen
      refine ⟨p.concat hzn'.2.2.2.2, by simp [hplen], fun t ht ↦ ?_⟩
      rw [SimpleGraph.Walk.support_concat] at ht
      have hne : p.support ≠ [] := SimpleGraph.Walk.support_ne_nil p
      cases hsup : p.support with
      | nil => exact (hne hsup).elim
      | cons s tl =>
        rw [hsup, List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at ht
        rcases ht with htl | rfl
        · exact hpsupp t (hsup ▸ htl)
        · exact hf.2.2.2.2.2.2.2.1 t hz
  · intro z hz hzd0
    rcases hf.2.2.2.2.2.2.1 z hz with hv | hzn
    · exact hinv.par_zero z hv ((hf.2.2.2.2.2.1 z hv).2.1 ▸ hzd0)
    · have := (hf.2.2.2.2.1 z hzn).2.2.1; omega
  · intro z k hz hdk
    rcases hf.2.2.2.2.2.2.1 z hz with hv | hzn
    · have hm := hf.2.2.2.2.2.1 z hv
      have hps := hinv.par_succ z k hv (hm.2.1 ▸ hdk)
      have hmp := hf.2.2.2.2.2.1 (par.getD z.1 z) hps.1
      rw [hm.2.2]
      exact ⟨hmp.1, hmp.2.1 ▸ hps.2.1, hps.2.2⟩
    · have hzn' := hf.2.2.2.2.1 z hzn
      have hk : k = d := by omega
      subst hk
      have hcurr := (hinv.curr_iff _).mp hzn'.2.2.2.1
      have hm := hf.2.2.2.2.2.1 _ hcurr.1
      exact ⟨hm.1, hm.2.1 ▸ hcurr.2, hzn'.2.2.2.2⟩
  · intro k hk z ⟨p, hplen, hpsupp⟩
    by_cases hkd : k ≤ d
    · obtain ⟨hzv, hzd⟩ := hinv.complete k hkd z ⟨p, hplen, hpsupp⟩
      have hm := hf.2.2.2.2.2.1 z hzv
      exact ⟨hm.1, hm.2.1 ▸ hzd⟩
    · have hkd1 : k = d + 1 := by omega
      subst hkd1
      have hrev_len : p.reverse.length = d + 2 := by simp [hplen]
      cases hprev : p.reverse with
      | nil => rw [hprev] at hrev_len; simp at hrev_len
      | @cons _ x _ hzx q =>
        have hqlen : q.length = d + 1 := by
          have : (SimpleGraph.Walk.cons hzx q).length = d + 2 := hprev ▸ hrev_len
          simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at this
          exact this
        have hp_eq : p = q.reverse.concat hzx.symm := by
          rw [← p.reverse_reverse, hprev, SimpleGraph.Walk.reverse_cons,
            ← SimpleGraph.Walk.concat_eq_append]
        have htail : p.support.tail = q.reverse.support.tail ++ [z] := by
          rw [hp_eq, SimpleGraph.Walk.support_concat]
          have hne : q.reverse.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
          cases hqs : q.reverse.support with
          | nil => exact (hne hqs).elim
          | cons s tl => simp
        have hqsupp : ∀ t ∈ q.reverse.support.tail, t ∈ M :=
          fun t ht ↦ hpsupp t (htail ▸ List.mem_append_left _ ht)
        have hzM : z ∈ M := hpsupp z (htail ▸ List.mem_append_right _ (by simp))
        obtain ⟨hxv, hxd⟩ := hinv.complete d le_rfl x ⟨q.reverse, by simp [hqlen], hqsupp⟩
        by_cases hxd_lt : dArr.getD x.1 0 < d
        · obtain ⟨r, hrlen, hrsupp⟩ := hinv.reach x hxv
          have hr1 : bfsReach G M u (dArr.getD x.1 0 + 1) z := by
            refine ⟨r.concat hzx.symm, by simp [hrlen], fun t ht ↦ ?_⟩
            rw [SimpleGraph.Walk.support_concat] at ht
            have hne : r.support ≠ [] := SimpleGraph.Walk.support_ne_nil r
            cases hrs : r.support with
            | nil => exact (hne hrs).elim
            | cons s tl =>
              rw [hrs, List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at ht
              rcases ht with htl | rfl
              · exact hrsupp t (hrs ▸ htl)
              · exact hzM
          obtain ⟨hzv, hzd⟩ := hinv.complete (dArr.getD x.1 0 + 1) (by omega) z hr1
          have hm := hf.2.2.2.2.2.1 z hzv
          exact ⟨hm.1, by omega⟩
        · have hxd_eq : dArr.getD x.1 0 = d := by omega
          have hx_curr : x ∈ curr := (hinv.curr_iff x).mpr ⟨hxv, hxd_eq⟩
          have hz_vis : step.1.getD z.1 false = true :=
            hf.2.2.2.2.2.2.2.2 x hx_curr z ((G.toSimpleGraph_adj x z).mp hzx.symm) hzM
          refine ⟨hz_vis, ?_⟩
          rcases hf.2.2.2.2.2.2.1 z hz_vis with hv | hzn
          · have := hinv.d_le z hv
            have hm := hf.2.2.2.2.2.1 z hv
            omega
          · have := (hf.2.2.2.2.1 z hzn).2.2.1
            omega

private lemma BfsInv.exists_d_le {n : ℕ} {G : AdjGraph n} {M : List (Fin n)} {u : Fin n}
    {curr : List (Fin n)} {d : ℕ} {vis : Array Bool} {dArr : Array ℕ} {par : Array (Fin n)}
    (hinv : BfsInv G M u curr d vis dArr par) :
    ∀ m : ℕ, ∀ z : Fin n, vis.getD z.1 false = true → dArr.getD z.1 0 = m →
      ∀ k ≤ m, ∃ y : Fin n, vis.getD y.1 false = true ∧ dArr.getD y.1 0 = k := by
  intro m; induction m with
  | zero =>
    intro z hz hdz k hk
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨z, hz, hdz⟩
  | succ m ih =>
    intro z hz hdz k hk
    by_cases hkm : k = m + 1
    · subst hkm; exact ⟨z, hz, hdz⟩
    · obtain ⟨hpv, hpd, -⟩ := hinv.par_succ z m hz hdz
      exact ih _ hpv hpd k (by omega)

private lemma BfsInv.d_lt_n {n : ℕ} {G : AdjGraph n} {M : List (Fin n)} {u : Fin n}
    {curr : List (Fin n)} {d : ℕ} {vis : Array Bool} {dArr : Array ℕ} {par : Array (Fin n)}
    (hinv : BfsInv G M u curr d vis dArr par) {z : Fin n}
    (hz : vis.getD z.1 false = true) : dArr.getD z.1 0 < n := by
  classical
  have hfind : ∀ k : Fin (dArr.getD z.1 0 + 1),
      ∃ y : Fin n, vis.getD y.1 false = true ∧ dArr.getD y.1 0 = k.1 :=
    fun k ↦ hinv.exists_d_le (dArr.getD z.1 0) z hz rfl k.1 (Nat.lt_succ_iff.mp k.2)
  let f : Fin (dArr.getD z.1 0 + 1) → Fin n := fun k ↦ Classical.choose (hfind k)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha := (Classical.choose_spec (hfind a)).2
    have hb := (Classical.choose_spec (hfind b)).2
    have heq : dArr.getD (f a).1 0 = dArr.getD (f b).1 0 :=
      congrArg (fun x : Fin n ↦ dArr.getD x.1 0) hab
    exact Fin.ext (ha.symm.trans (heq.trans hb))
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hle
  omega

private lemma tBfs_inv {n : ℕ} (G : AdjGraph n) (inM : Array Bool) (M : List (Fin n))
    (hinM : ∀ z : Fin n, inM.getD z.1 false = decide (z ∈ M)) (u : Fin n) :
    ∀ (fuel : ℕ) (curr : List (Fin n)) (d : ℕ)
      (vis : Array Bool) (dArr : Array ℕ) (par : Array (Fin n)),
      fuel + d = n → BfsInv G M u curr d vis dArr par →
      ∃ dFinal : ℕ,
        let res := (tBfs G inM fuel curr d vis dArr par).ret
        BfsInv G M u [] dFinal res.1 res.2.1 res.2.2 := by
  intro fuel; induction fuel with
  | zero =>
    intro curr d vis dArr par hsum hinv
    have hd : d = n := by omega
    have hnil : curr = [] := by
      cases curr with
      | nil => rfl
      | cons c0 _ =>
        have hc := (hinv.curr_iff c0).mp (by simp)
        have hlt := hinv.d_lt_n hc.1
        omega
    refine ⟨d, ?_⟩
    simpa [tBfs, hnil] using hinv
  | succ fuel ih =>
    intro curr d vis dArr par hsum hinv
    cases curr with
    | nil => exact ⟨d, by simpa [tBfs] using hinv⟩
    | cons c0 cs =>
      simp only [tBfs, TimeM.ret_bind]
      exact ih _ (d + 1) _ _ _ (by omega)
        (tBfs_step_inv G inM M hinM u (c0 :: cs) d vis dArr par hinv)

private lemma BfsInv.complete_all {n : ℕ} {G : AdjGraph n} {M : List (Fin n)} {u : Fin n}
    {dFinal : ℕ} {vis : Array Bool} {dArr : Array ℕ} {par : Array (Fin n)}
    (hinv : BfsInv G M u [] dFinal vis dArr par) :
    ∀ k : ℕ, ∀ z : Fin n, bfsReach G M u k z →
      vis.getD z.1 false = true ∧ dArr.getD z.1 0 ≤ k := by
  intro k; induction k with
  | zero => exact hinv.complete 0 (Nat.zero_le _)
  | succ k ih =>
    intro z hr
    by_cases hle : k + 1 ≤ dFinal
    · exact hinv.complete (k + 1) hle z hr
    · obtain ⟨p, hplen, hpsupp⟩ := hr
      have hrev_len : p.reverse.length = k + 2 := by simp [hplen]
      cases hprev : p.reverse with
      | nil => rw [hprev] at hrev_len; simp at hrev_len
      | @cons _ x _ hzx q =>
        have hqlen : q.length = k + 1 := by
          have : (SimpleGraph.Walk.cons hzx q).length = k + 2 := hprev ▸ hrev_len
          simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at this
          exact this
        have hp_eq : p = q.reverse.concat hzx.symm := by
          rw [← p.reverse_reverse, hprev, SimpleGraph.Walk.reverse_cons,
            ← SimpleGraph.Walk.concat_eq_append]
        have htail : p.support.tail = q.reverse.support.tail ++ [z] := by
          rw [hp_eq, SimpleGraph.Walk.support_concat]
          have hne : q.reverse.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
          cases hqs : q.reverse.support with
          | nil => exact (hne hqs).elim
          | cons s tl => simp
        have hqsupp : ∀ t ∈ q.reverse.support.tail, t ∈ M :=
          fun t ht ↦ hpsupp t (htail ▸ List.mem_append_left _ ht)
        have hzM : z ∈ M := hpsupp z (htail ▸ List.mem_append_right _ (by simp))
        obtain ⟨hxv, -⟩ := ih x ⟨q.reverse, by simp [hqlen], hqsupp⟩
        have hxd_le : dArr.getD x.1 0 ≤ dFinal := hinv.d_le x hxv
        have hxd_ne : dArr.getD x.1 0 ≠ dFinal := fun heq ↦ by
          have := (hinv.curr_iff x).mpr ⟨hxv, heq⟩; simp at this
        obtain ⟨r, hrlen, hrsupp⟩ := hinv.reach x hxv
        have hr1 : bfsReach G M u (dArr.getD x.1 0 + 1) z := by
          refine ⟨r.concat hzx.symm, by simp [hrlen], fun t ht ↦ ?_⟩
          rw [SimpleGraph.Walk.support_concat] at ht
          have hne : r.support ≠ [] := SimpleGraph.Walk.support_ne_nil r
          cases hrs : r.support with
          | nil => exact (hne hrs).elim
          | cons s tl =>
            rw [hrs, List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at ht
            rcases ht with htl | rfl
            · exact hrsupp t (hrs ▸ htl)
            · exact hzM
        obtain ⟨hzv, hzd⟩ := hinv.complete (dArr.getD x.1 0 + 1) (by omega) z hr1
        exact ⟨hzv, by omega⟩

private lemma bestNbrStep_spec {n : ℕ} (vis : Array Bool) (dArr : Array ℕ) :
    ∀ (l : List (Fin n)) (acc : Option (Fin n)),
      let res := (tFoldl l acc (bestNbrStep vis dArr)).ret
      (res = none → acc = none ∧ ∀ w ∈ l, vis.getD w.1 false = false) ∧
      (∀ b : Fin n, res = some b →
        (acc = some b ∨ b ∈ l) ∧
        (acc = none → vis.getD b.1 false = true) ∧
        (∀ b0, acc = some b0 → vis.getD b0.1 false = true → vis.getD b.1 false = true) ∧
        (∀ w ∈ l, vis.getD w.1 false = true → dArr.getD b.1 0 ≤ dArr.getD w.1 0) ∧
        (∀ b0, acc = some b0 → dArr.getD b.1 0 ≤ dArr.getD b0.1 0)) := by
  intro l; induction l with
  | nil =>
    intro acc
    simp only [tFoldl_nil, tTick_ret]
    refine ⟨fun h ↦ ⟨h, fun _ hw ↦ by simp at hw⟩, fun b hb ↦ ?_⟩
    exact ⟨Or.inl hb, (fun ha ↦ by rw [ha] at hb; exact nomatch hb),
      (fun b0 ha hb0 ↦ by rw [ha] at hb; injection hb with h; exact h ▸ hb0),
      (fun _ hw ↦ by simp at hw),
      (fun b0 ha ↦ by rw [ha] at hb; injection hb with h; exact h ▸ le_rfl)⟩
  | cons w ws ih =>
    intro acc
    simp only [tFoldl_cons, TimeM.ret_bind]
    dsimp only [bestNbrStep]
    by_cases hw : vis.getD w.1 false = true
    · simp only [hw, ↓reduceIte]
      cases acc with
      | none =>
        have hrec := ih (some w)
        simp only [tTick_ret]
        refine ⟨(fun h ↦ by have := (hrec.1 h).1; cases this), fun b hb ↦ ?_⟩
        obtain ⟨h1, -, h3, h4, h5⟩ := hrec.2 b hb
        refine ⟨?_, (fun _ ↦ h3 w rfl hw), (fun _ h0 ↦ nomatch h0), ?_, (fun _ h0 ↦ nomatch h0)⟩
        · rcases h1 with h1 | h1
          · injection h1 with heq; exact Or.inr (heq ▸ by simp)
          · exact Or.inr (by simp [h1])
        · intro x hx hxv
          rcases List.mem_cons.mp hx with hxw | hxs
          · exact hxw ▸ h5 w rfl
          · exact h4 x hxs hxv
      | some b0 =>
        by_cases hlt : dArr.getD w.1 0 < dArr.getD b0.1 0
        · simp only [hlt, ↓reduceIte, tTick_ret]
          have hrec := ih (some w)
          refine ⟨(fun h ↦ by have := (hrec.1 h).1; cases this), fun b hb ↦ ?_⟩
          obtain ⟨h1, -, h3, h4, h5⟩ := hrec.2 b hb
          refine ⟨?_, (fun h0 ↦ nomatch h0), ?_, ?_, ?_⟩
          · rcases h1 with h1 | h1
            · injection h1 with heq; exact Or.inr (heq ▸ by simp)
            · exact Or.inr (by simp [h1])
          · intro _ _ _; exact h3 w rfl hw
          · intro x hx hxv
            rcases List.mem_cons.mp hx with hxw | hxs
            · exact hxw ▸ h5 w rfl
            · exact h4 x hxs hxv
          · intro _ ha; injection ha with heq; subst heq; exact le_trans (h5 w rfl) (le_of_lt hlt)
        · simp only [hlt, ↓reduceIte, tTick_ret]
          have hrec := ih (some b0)
          refine ⟨(fun h ↦ by have := (hrec.1 h).1; cases this), fun b hb ↦ ?_⟩
          obtain ⟨h1, -, h3, h4, h5⟩ := hrec.2 b hb
          refine ⟨?_, (fun h0 ↦ nomatch h0), ?_, ?_, ?_⟩
          · rcases h1 with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (by simp [h1])
          · intro _ ha hb0; injection ha with heq; exact h3 _ (congrArg some heq) hb0
          · intro x hx hxv
            rcases List.mem_cons.mp hx with rfl | hxs
            · exact le_trans (h5 b0 rfl) (by omega)
            · exact h4 x hxs hxv
          · intro _ ha; injection ha with heq; subst heq; exact h5 _ rfl
    · have hwf : vis.getD w.1 false = false := Bool.eq_false_iff.mpr hw
      rw [hwf]
      simp only [Bool.false_eq_true, ↓reduceIte, tTick_ret]
      have hrec := ih acc
      refine ⟨fun h ↦ ⟨(hrec.1 h).1, fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact hwf
          · exact (hrec.1 h).2 x hxs⟩,
        fun b hb ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hrec.2 b hb
      exact ⟨h1.imp id (fun hmem ↦ by simp [hmem]), h2, h3,
        fun x hx hxv ↦ by
          rcases List.mem_cons.mp hx with rfl | hxs
          · rw [hwf] at hxv; exact Bool.noConfusion hxv
          · exact h4 x hxs hxv,
        h5⟩

private def pathList {n : ℕ} (par : Array (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0, cur => [cur]
  | k + 1, cur => pathList par k (par.getD cur.1 cur) ++ [cur]

private lemma tBacktrack_eq_pathList {n : ℕ} (par : Array (Fin n)) (k : ℕ)
    (cur : Fin n) (acc : List (Fin n)) :
    (tBacktrack par k cur acc).ret = pathList par k cur ++ acc := by
  induction k generalizing cur acc with
  | zero => simp [tBacktrack, pathList]
  | succ k ih =>
    simp only [tBacktrack, TimeM.ret_bind, pathList, List.append_assoc]
    exact ih (par.getD cur.1 cur) (cur :: acc)

private lemma walk_getVert_concat {V : Type*} {G : SimpleGraph V} {u x y : V}
    (q : G.Walk u x) (hxy : G.Adj x y) (i : ℕ) :
    (q.concat hxy).getVert i = if i ≤ q.length then q.getVert i else y := by
  revert hxy i
  induction q with
  | nil =>
    intro hxy i
    cases i with
    | zero => rfl
    | succ i =>
      cases i <;> rfl
  | cons hadj q0 ih =>
    intro hxy i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.getVert_cons_succ,
        SimpleGraph.Walk.length_cons, Nat.succ_le_succ_iff]
      exact ih hxy i

private lemma pathList_walk {n : ℕ} {G : AdjGraph n} {M : List (Fin n)} {u : Fin n}
    {curr : List (Fin n)} {d : ℕ} {vis : Array Bool} {dArr : Array ℕ} {par : Array (Fin n)}
    (hinv : BfsInv G M u curr d vis dArr par) :
    ∀ t : ℕ, ∀ cur : Fin n, vis.getD cur.1 false = true → dArr.getD cur.1 0 = t →
      ∃ q : G.toSimpleGraph.Walk u cur,
        q.length = t + 1 ∧
        q.support = u :: pathList par t cur ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t + 1 →
          vis.getD (q.getVert i).1 false = true ∧ dArr.getD (q.getVert i).1 0 = i - 1 := by
  intro t; induction t with
  | zero =>
    intro cur hz hdz
    have hadj := hinv.par_zero cur hz hdz
    refine ⟨SimpleGraph.Walk.cons hadj .nil, rfl, rfl, fun i hi1 hi2 ↦ ?_⟩
    have hi : i = 1 := by omega
    subst hi
    have hgv1 : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).getVert 1 = cur := rfl
    rw [hgv1]
    exact ⟨hz, hdz⟩
  | succ t ih =>
    intro cur hz hdz
    obtain ⟨hpv, hpd, hadj⟩ := hinv.par_succ cur t hz hdz
    obtain ⟨q0, hq0_len, hq0_supp, hq0_vert⟩ := ih (par.getD cur.1 cur) hpv hpd
    refine ⟨q0.concat hadj, by simp [hq0_len], ?_, fun i hi1 hi2 ↦ ?_⟩
    · rw [SimpleGraph.Walk.support_concat, hq0_supp]; rfl
    · rw [walk_getVert_concat q0 hadj i, hq0_len]
      by_cases hil : i ≤ t + 1
      · simp only [hil, ↓reduceIte]
        exact hq0_vert i hi1 hil
      · have hi_eq : i = t + 2 := by omega
        subst hi_eq
        simp only [hil, ↓reduceIte]
        exact ⟨hz, by omega⟩

/-- `tAbsorbPath` finds an induced path between non-adjacent `u, v ∉ M` whose internal vertices
are the returned nonempty `Nodup` list inside `M`. -/
theorem tAbsorbPath_spec {n : ℕ} (G : AdjGraph n) (M : List (Fin n)) (_hM : M.Nodup)
    (u v : Fin n) (huM : u ∉ M) (hvM : v ∉ M) (huv : u ≠ v)
    (hnadj : ¬ G.toSimpleGraph.Adj u v)
    (hpath : ∃ p : G.toSimpleGraph.Walk u v, p.IsPath ∧ walkInternalVerts p ⊆ {z : Fin n | z ∈ M}) :
    let res := (tAbsorbPath G M u v).ret
    res ≠ [] ∧ res.Nodup ∧ (∀ z ∈ res, z ∈ M) ∧
    ∃ p : G.toSimpleGraph.Walk u v, p.IsInducedPath ∧
      walkInternalVerts p = {z : Fin n | z ∈ res} := by
  let inM := (tMarkList n M).ret
  have hinM : ∀ z : Fin n, inM.getD z.1 false = decide (z ∈ M) :=
    fun z ↦ tMarkList_getD n M z
  let init := (tFoldl (G.adj u)
    (Array.replicate n false, Array.replicate n 0, Array.replicate n u, ([] : List (Fin n)))
    (bfsStepItem inM 0 u)).ret
  have hinit_scan := bfsScan_spec G inM M hinM 0 u (G.adj u)
    (Array.replicate n false) (Array.replicate n 0) (Array.replicate n u) []
    Array.size_replicate Array.size_replicate Array.size_replicate List.nodup_nil
    (fun _ h ↦ by simp at h)
  have hinit_inv : BfsInv G M u init.2.2.2 0 init.1 init.2.1 init.2.2.1 := by
    refine ⟨hinit_scan.1, hinit_scan.2.1, hinit_scan.2.2.1, ?_, ?_, ?_, hinit_scan.2.2.2.1,
      ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases (hinit_scan.2.2.2.2.2.2.1 z).mp hz with h0 | ⟨_, hzM⟩
      · rw [arrGetD_replicate_bool false z] at h0; exact Bool.noConfusion h0
      · exact hzM
    · intro z hz
      have h0 : (Array.replicate n false).getD z.1 false = false := arrGetD_replicate_bool false z
      rw [(hinit_scan.2.2.2.2.2.2.2.2 z h0 hz).1]
    · intro z
      rw [hinit_scan.2.2.2.2.2.2.2.1 z, hinit_scan.2.2.2.2.2.2.1 z]
      have h0 : (Array.replicate n false).getD z.1 false = false := arrGetD_replicate_bool false z
      simp only [List.not_mem_nil, false_or, h0, Bool.false_eq_true, true_and]
      constructor
      · intro h
        have hz : init.1.getD z.1 false = true := (hinit_scan.2.2.2.2.2.2.1 z).mpr (Or.inr h)
        exact ⟨h, (hinit_scan.2.2.2.2.2.2.2.2 z h0 hz).1⟩
      · rintro ⟨h, -⟩; exact h
    · intro z hz
      have h0 : (Array.replicate n false).getD z.1 false = false := arrGetD_replicate_bool false z
      rw [(hinit_scan.2.2.2.2.2.2.2.2 z h0 hz).1]
      rcases (hinit_scan.2.2.2.2.2.2.1 z).mp hz with hr | ⟨hzu, hzM⟩
      · rw [h0] at hr; exact Bool.noConfusion hr
      · refine ⟨((G.toSimpleGraph_adj u z).mpr hzu).toWalk, rfl, fun t ht ↦ ?_⟩
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at ht
        exact ht ▸ hzM
    · intro z hz _
      rcases (hinit_scan.2.2.2.2.2.2.1 z).mp hz with hr | ⟨hzu, _⟩
      · rw [arrGetD_replicate_bool false z] at hr; exact Bool.noConfusion hr
      · exact (G.toSimpleGraph_adj u z).mpr hzu
    · intro z k hz hdk
      have h0 : (Array.replicate n false).getD z.1 false = false := arrGetD_replicate_bool false z
      have h0d := (hinit_scan.2.2.2.2.2.2.2.2 z h0 hz).1
      change init.2.1.getD z.1 0 = 0 at h0d
      change init.2.1.getD z.1 0 = k + 1 at hdk
      omega
    · intro k hk z ⟨p, hplen, hpsupp⟩
      have hk0 : k = 0 := by omega
      subst hk0
      cases hp : p with
      | nil => rw [hp] at hplen; simp at hplen
      | cons huw q =>
        have hq0 : q.length = 0 := by
          rw [hp] at hplen
          simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hplen
          exact hplen
        cases q with
        | cons _ _ => simp at hq0
        | nil =>
          have hw_adj : z ∈ G.adj u := (G.toSimpleGraph_adj u z).mp huw
          have hzM : z ∈ M := hpsupp z (by rw [hp]; simp)
          have hzv : init.1.getD z.1 false = true :=
            (hinit_scan.2.2.2.2.2.2.1 z).mpr (Or.inr ⟨hw_adj, hzM⟩)
          have h0 : (Array.replicate n false).getD z.1 false = false :=
            arrGetD_replicate_bool false z
          exact ⟨hzv, by rw [(hinit_scan.2.2.2.2.2.2.2.2 z h0 hzv).1]⟩
  obtain ⟨dFinal, hbfs_inv⟩ :=
    tBfs_inv G inM M hinM u n init.2.2.2 0 init.1 init.2.1 init.2.2.1 (by omega) hinit_inv
  let bfsRes := (tBfs G inM n init.2.2.2 0 init.1 init.2.1 init.2.2.1).ret
  change BfsInv G M u [] dFinal bfsRes.1 bfsRes.2.1 bfsRes.2.2 at hbfs_inv
  obtain ⟨q0, hq0_path, hq0_int⟩ := hpath
  have hrev_len : 2 ≤ q0.length := by
    cases hq : q0 with
    | nil => exact (huv rfl).elim
    | cons hux q1 =>
      cases q1 with
      | nil => exact (hnadj hux).elim
      | cons _ _ => simp
  have hq0_rev : 2 ≤ q0.reverse.length := by simpa using hrev_len
  cases hqrev : q0.reverse with
  | nil => rw [hqrev] at hq0_rev; simp at hq0_rev
  | @cons _ w _ hvw q1 =>
    have hq1_len : 1 ≤ q1.length := by
      have : 2 ≤ (SimpleGraph.Walk.cons hvw q1).length := hqrev ▸ hq0_rev
      simp only [SimpleGraph.Walk.length_cons] at this
      omega
    obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q1.length ≠ 0)
    have hq0_eq : q0 = q1.reverse.concat hvw.symm := by
      rw [← q0.reverse_reverse, hqrev, SimpleGraph.Walk.reverse_cons,
        ← SimpleGraph.Walk.concat_eq_append]
    have hreach_w : bfsReach G M u k0 w := by
      refine ⟨q1.reverse, by simp [hk0], fun t ht ↦ hq0_int ?_⟩
      have hmem_tail : t ∈ q1.reverse.support := List.mem_of_mem_tail ht
      have hmem_supp : t ∈ q0.support := by
        rw [hq0_eq, SimpleGraph.Walk.support_concat]
        exact List.mem_append_left _ hmem_tail
      refine mem_walkInternalVerts_iff.mpr ⟨hmem_supp, ?_, ?_⟩
      · intro htu
        rw [htu] at ht
        have hnd := hq0_path.support_nodup
        rw [hq0_eq, SimpleGraph.Walk.support_concat] at hnd
        have hnd1 := (List.nodup_append.mp hnd).1
        cases hqr : q1.reverse with
        | nil => rw [hqr] at ht; simp at ht
        | cons _ _ =>
          rw [hqr, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd1
          rw [hqr, SimpleGraph.Walk.support_cons, List.tail_cons] at ht
          exact hnd1.1 ht
      · intro htv
        rw [htv] at hmem_tail
        have hnd := hq0_path.support_nodup
        rw [hq0_eq, SimpleGraph.Walk.support_concat] at hnd
        exact (List.nodup_append.mp hnd).2.2 v hmem_tail v (by simp) rfl
    obtain ⟨hwv_vis, -⟩ := hbfs_inv.complete_all k0 w hreach_w
    have hw_adj : w ∈ G.adj v := (G.toSimpleGraph_adj v w).mp hvw
    have hob := bestNbrStep_spec bfsRes.1 bfsRes.2.1 (G.adj v) none
    set ob := (tFoldl (G.adj v) (none : Option (Fin n)) (bestNbrStep bfsRes.1 bfsRes.2.1)).ret
    cases hob_eq : ob with
    | none =>
      exfalso
      have hfalse := (hob.1 hob_eq).2 w hw_adj
      rw [hwv_vis] at hfalse; exact Bool.noConfusion hfalse
    | some w0 =>
      obtain ⟨hw0_or, hw0_vis_fn, -, hw0_min, -⟩ := hob.2 w0 hob_eq
      have hw0_adj : w0 ∈ G.adj v := hw0_or.elim (fun h ↦ by cases h) id
      have hw0_vis : bfsRes.1.getD w0.1 false = true := hw0_vis_fn rfl
      have hw0_lt : bfsRes.2.1.getD w0.1 0 < n := hbfs_inv.d_lt_n hw0_vis
      have hmin : min (bfsRes.2.1.getD w0.1 0) n = bfsRes.2.1.getD w0.1 0 :=
        Nat.min_eq_left (by omega)
      set t := bfsRes.2.1.getD w0.1 0
      obtain ⟨q, hq_len, hq_supp, hq_vert⟩ := pathList_walk hbfs_inv t w0 hw0_vis rfl
      have hw0v_adj : G.toSimpleGraph.Adj w0 v := ((G.toSimpleGraph_adj v w0).mpr hw0_adj).symm
      let p : G.toSimpleGraph.Walk u v := q.concat hw0v_adj
      have hp_len : p.length = t + 2 := by simp [p, hq_len]
      have hres_eq : (tAbsorbPath G M u v).ret = pathList bfsRes.2.2 t w0 := by
        simp only [tAbsorbPath, TimeM.ret_bind, tArrReplicate_ret]
        change (match ob with
          | none => tTick ([] : List (Fin n))
          | some w0 => tBacktrack bfsRes.2.2 (min (bfsRes.2.1.getD w0.1 0) n) w0 []).ret =
          pathList bfsRes.2.2 t w0
        rw [hob_eq]
        dsimp only
        rw [hmin, tBacktrack_eq_pathList]
        simp
      have hp_supp : p.support = u :: pathList bfsRes.2.2 t w0 ++ [v] := by
        simp [p, SimpleGraph.Walk.support_concat, hq_supp]
      have hp_vert0 : p.getVert 0 = u := SimpleGraph.Walk.getVert_zero p
      have hp_vert_end : p.getVert (t + 2) = v := by
        simpa [hp_len] using SimpleGraph.Walk.getVert_length p
      have hp_vert_mid : ∀ i : ℕ, 1 ≤ i → i ≤ t + 1 →
          p.getVert i = q.getVert i ∧
          bfsRes.1.getD (p.getVert i).1 false = true ∧
          bfsRes.2.1.getD (p.getVert i).1 0 = i - 1 := by
        intro i hi1 hi2
        have hgv := walk_getVert_concat q hw0v_adj i
        rw [hq_len] at hgv
        have hi_le : i ≤ t + 1 := hi2
        rw [hgv]
        split_ifs
        exact ⟨rfl, hq_vert i hi1 hi2⟩
      have hp_ind : p.IsInducedPath := by
        rw [SimpleGraph.Walk.isInducedPath_iff_getVert]
        refine ⟨?_, ?_⟩
        · intro i j hij
          dsimp only at hij
          have hi : i.1 ≤ t + 2 := Nat.le_of_lt_succ (by rw [← hp_len]; exact i.isLt)
          have hj : j.1 ≤ t + 2 := Nat.le_of_lt_succ (by rw [← hp_len]; exact j.isLt)
          ext
          by_cases hi0 : i.1 = 0
          · rw [hi0, hp_vert0] at hij
            by_cases hj0 : j.1 = 0
            · omega
            · by_cases hje : j.1 = t + 2
              · rw [hje, hp_vert_end] at hij; exact (huv hij).elim
              · have hvm := hbfs_inv.mem_M _ (hp_vert_mid j.1 (by omega) (by omega)).2.1
                rw [← hij] at hvm; exact (huM hvm).elim
          · by_cases hie : i.1 = t + 2
            · rw [hie, hp_vert_end] at hij
              by_cases hj0 : j.1 = 0
              · rw [hj0, hp_vert0] at hij; exact (huv hij.symm).elim
              · by_cases hje : j.1 = t + 2
                · omega
                · have hvm := hbfs_inv.mem_M _ (hp_vert_mid j.1 (by omega) (by omega)).2.1
                  rw [← hij] at hvm; exact (hvM hvm).elim
            · by_cases hj0 : j.1 = 0
              · rw [hj0, hp_vert0] at hij
                have hvm := hbfs_inv.mem_M _ (hp_vert_mid i.1 (by omega) (by omega)).2.1
                rw [hij] at hvm; exact (huM hvm).elim
              · by_cases hje : j.1 = t + 2
                · rw [hje, hp_vert_end] at hij
                  have hvm := hbfs_inv.mem_M _ (hp_vert_mid i.1 (by omega) (by omega)).2.1
                  rw [hij] at hvm; exact (hvM hvm).elim
                · have di := (hp_vert_mid i.1 (by omega) (by omega)).2.2
                  have dj := (hp_vert_mid j.1 (by omega) (by omega)).2.2
                  rw [hij] at di; omega
        · have hord : ∀ a b : ℕ, a < b → b ≤ t + 2 →
              G.toSimpleGraph.Adj (p.getVert a) (p.getVert b) → a + 1 = b := by
            intro a b hab hb hadj
            by_cases ha0 : a = 0
            · subst ha0
              rw [hp_vert0] at hadj
              by_cases hbe : b = t + 2
              · rw [hbe, hp_vert_end] at hadj; exact (hnadj hadj).elim
              · have hm := hp_vert_mid b (by omega) (by omega)
                have hreach_b : bfsReach G M u 0 (p.getVert b) := by
                  refine ⟨hadj.toWalk, rfl, fun s hs ↦ ?_⟩
                  simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
                    SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton] at hs
                  exact hs ▸ hbfs_inv.mem_M _ hm.2.1
                have hd0 := (hbfs_inv.complete_all 0 _ hreach_b).2
                omega
            · by_cases hbe : b = t + 2
              · subst hbe
                rw [hp_vert_end] at hadj
                have hm := hp_vert_mid a (by omega) (by omega)
                have hadj_v : p.getVert a ∈ G.adj v :=
                  (G.toSimpleGraph_adj v _).mp hadj.symm
                have hle_min := hw0_min _ hadj_v hm.2.1
                change t ≤ bfsRes.2.1.getD (p.getVert a).1 0 at hle_min
                omega
              · have hma := hp_vert_mid a (by omega) (by omega)
                have hmb := hp_vert_mid b (by omega) (by omega)
                obtain ⟨ra, hra_len, hra_supp⟩ := hbfs_inv.reach _ hma.2.1
                rw [hma.2.2] at hra_len
                have hreach_b : bfsReach G M u ((a - 1) + 1) (p.getVert b) := by
                  refine ⟨ra.concat hadj, by simp [hra_len], fun s hs ↦ ?_⟩
                  rw [SimpleGraph.Walk.support_concat] at hs
                  have hne : ra.support ≠ [] := SimpleGraph.Walk.support_ne_nil ra
                  cases hrs : ra.support with
                  | nil => exact (hne hrs).elim
                  | cons s0 tl =>
                    rw [hrs, List.cons_append, List.tail_cons, List.mem_append,
                      List.mem_singleton] at hs
                    rcases hs with htl | rfl
                    · exact hra_supp s (hrs ▸ htl)
                    · exact hbfs_inv.mem_M _ hmb.2.1
                have hd_le := (hbfs_inv.complete_all ((a - 1) + 1) _ hreach_b).2
                omega
          intro i j hi hj hadj
          rw [hp_len] at hi hj
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact Or.inl (hord i j hlt hj hadj)
          · exact (G.toSimpleGraph.ne_of_adj hadj rfl).elim
          · exact Or.inr (hord j i hgt hi hadj.symm)
      have hpl_mem : ∀ k : ℕ, ∀ cur : Fin n,
          bfsRes.1.getD cur.1 false = true → bfsRes.2.1.getD cur.1 0 = k →
          ∀ z ∈ pathList bfsRes.2.2 k cur, z ∈ M := by
        intro k; induction k with
        | zero =>
          intro cur hc _ z hz
          simp only [pathList, List.mem_singleton] at hz
          exact hz ▸ hbfs_inv.mem_M cur hc
        | succ k ih =>
          intro cur hc hdc z hz
          simp only [pathList, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | hzc
          · obtain ⟨hpv, hpd, -⟩ := hbfs_inv.par_succ cur k hc hdc
            exact ih _ hpv hpd z hz
          · exact hzc ▸ hbfs_inv.mem_M cur hc
      have hpl_ne : pathList bfsRes.2.2 t w0 ≠ [] := by
        cases t <;> simp [pathList]
      have hpl_nd : (pathList bfsRes.2.2 t w0).Nodup := by
        have hnd := hp_ind.isPath.support_nodup
        rw [hp_supp, List.cons_append, List.nodup_cons] at hnd
        exact (List.nodup_append.mp hnd.2).1
      have hp_int : walkInternalVerts p = {z : Fin n | z ∈ pathList bfsRes.2.2 t w0} := by
        ext z
        rw [mem_walkInternalVerts_iff_mem_tail_dropLast hp_ind.isPath, hp_supp,
          List.cons_append, List.tail_cons, List.dropLast_concat]
        rfl
      change (tAbsorbPath G M u v).ret ≠ [] ∧ (tAbsorbPath G M u v).ret.Nodup ∧
        (∀ z ∈ (tAbsorbPath G M u v).ret, z ∈ M) ∧
        ∃ p : G.toSimpleGraph.Walk u v, p.IsInducedPath ∧
          walkInternalVerts p = {z : Fin n | z ∈ (tAbsorbPath G M u v).ret}
      rw [hres_eq]
      exact ⟨hpl_ne, hpl_nd, hpl_mem t w0 hw0_vis rfl, ⟨p, hp_ind, hp_int⟩⟩

end AbsorbPath

end Papers.arxiv_2602_19189

