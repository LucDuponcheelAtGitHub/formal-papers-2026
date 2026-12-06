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

public import Papers.arxiv_2602_19189.ComputableCMSA
public import Papers.arxiv_2602_19189.Propositions

import Mathlib.Tactic.Ring

/-!
# Timed Subroutines for Computable RDA (Algorithm 2)

This module formalizes the CMSA interface predicates (`IsCMSACorrect`, `CMSACostHypothesis`,
`isCMSACorrect_cmsaHull`) together with the four timed RAM subroutines used inside each iteration
of `rdaExec`:
- `tMcsMinVert`: find `v ∈ U` minimizing `α` in `O(|U|)` ticks;
- `tClosedNbrsInU`: build `N_{G_U}[v]` in `O(n + |G.adj v|)` (`O(n + m)`) ticks;
- `tRdaNextVerts`: build `N_{G_U}[U \ H]` in `O(n + m)` ticks;
- `tCheckNotSubsetAny`: test `∀ W ∈ acc, ¬ (H ⊆ W)` in `O(n + |H| + ∑ |W| + |acc|)` ticks.

## Main declarations

- `Papers.arxiv_2602_19189.IsCMSACorrect`, `Papers.arxiv_2602_19189.CMSACostHypothesis`,
  `Papers.arxiv_2602_19189.isCMSACorrect_cmsaHull`
- `Papers.arxiv_2602_19189.tMcsMinVert`, `Papers.arxiv_2602_19189.tMcsMinVert_time_le`,
  `Papers.arxiv_2602_19189.tMcsMinVert_spec`
- `Papers.arxiv_2602_19189.tClosedNbrsInU`, `Papers.arxiv_2602_19189.tClosedNbrsInU_time_le`,
  `Papers.arxiv_2602_19189.tClosedNbrsInU_spec`
- `Papers.arxiv_2602_19189.tRdaNextVerts`, `Papers.arxiv_2602_19189.tRdaNextVerts_time_le`,
  `Papers.arxiv_2602_19189.tRdaNextVerts_spec`
- `Papers.arxiv_2602_19189.tCheckNotSubsetAny`,
  `Papers.arxiv_2602_19189.tCheckNotSubsetAny_time_le`,
  `Papers.arxiv_2602_19189.tCheckNotSubsetAny_spec`

## Source correspondence

- `main.tex`, Section 3 (lines 316–343): Algorithm 2 (RDA) and Proposition 3.4.
-/

public section

namespace Papers.arxiv_2602_19189

open Cslib.Algorithms.Lean
open SimpleGraph

/-! ### 1. External CMSA Interface & Concrete `cmsaHull` Correctness -/

section CMSAInterface

/-- Exactness specification for a monophonic convex hull subroutine `cmsa` on `AdjGraph n`:
for every graph `G`, active vertex list `U`, and seed list `seed`, `(cmsa G U seed).ret` is
duplicate-free and has vertex set equal to `(G[U]).monophonicHull (U ∩ seed)`. -/
@[expose, nolint defsWithUnderscore] def IsCMSACorrect
    (cmsa : {n : ℕ} → AdjGraph n → List (Fin n) → List (Fin n) → TimeM ℕ (List (Fin n))) :
    Prop :=
  ∀ {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n)),
    let Uset : Set (Fin n) := {z : Fin n | z ∈ U}
    (cmsa G U seed).ret.Nodup ∧
      {z : Fin n | z ∈ (cmsa G U seed).ret} =
        Subtype.val '' (G.toSimpleGraph.induce Uset).monophonicHull
          (Subtype.val ⁻¹' (Uset ∩ {z : Fin n | z ∈ seed}))

/-- Amortized `O((|U \ next| + 1) * m + n)` step-cost hypothesis for an external CMSA subroutine
(omitted from `main.tex`, cited to `heng2024algorithms`), matching Proposition 3.4's `O(nm)`
complexity claim across all RDA iterations. -/
@[expose, nolint defsWithUnderscore] def CMSACostHypothesis
    (cmsa : {n : ℕ} → AdjGraph n → List (Fin n) → List (Fin n) → TimeM ℕ (List (Fin n))) :
    Prop :=
  ∃ C : ℕ, ∀ {n : ℕ} (G : AdjGraph n) (U seed : List (Fin n)),
    U.Nodup → seed.Nodup → (∀ z ∈ seed, z ∈ U) →
    let Uset : Set (Fin n) := {z : Fin n | z ∈ U}
    let Hset : Set (Fin n) := {z : Fin n | z ∈ (cmsa G U seed).ret}
    (cmsa G U seed).time ≤
      C * ((U.length - (rdaNextVerts G.toSimpleGraph Uset Hset).ncard + 1) *
        max 1 G.numEdges + n + 1)

/-- The concrete computable subroutine `cmsaHull` satisfies `IsCMSACorrect` unconditionally. -/
theorem isCMSACorrect_cmsaHull : IsCMSACorrect (@cmsaHull) :=
  fun G U seed ↦ cmsaHull_correct G U seed

end CMSAInterface

/-! ### 2. Timed `O(n + m)` RDA Iteration Subroutines -/

section Subroutines

private lemma list_sum_map_linear {α : Type*} (xs : List α) (f : α → ℕ) (a b : ℕ) :
    (xs.map fun x ↦ a * f x + b).sum = a * (xs.map f).sum + b * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private def tMcsMinStep {n : ℕ} (α : Fin n → ℕ) (best w : Fin n) : TimeM ℕ (Fin n) :=
  if α w < α best then tTick w else tTick best

/-- Find a vertex `v ∈ U` minimizing `α` in `O(|U|)` RAM operations. -/
@[nolint defsWithUnderscore]
def tMcsMinVert {n : ℕ} (α : Fin n → ℕ) (U : List (Fin n)) (hU : U ≠ []) :
    TimeM ℕ (Fin n) :=
  match U with
  | [] => False.elim (hU rfl)
  | u₀ :: us => tFoldl us u₀ (tMcsMinStep α)

private lemma tMcsMinStep_foldl_spec {n : ℕ} {U_all : List (Fin n)} (α : Fin n → ℕ)
    (us : List (Fin n)) (best : Fin n) (hbest : best ∈ U_all)
    (hus : ∀ x ∈ us, x ∈ U_all) :
    (tFoldl us best (tMcsMinStep α)).ret ∈ U_all ∧
      α (tFoldl us best (tMcsMinStep α)).ret ≤ α best ∧
      ∀ x ∈ us, α (tFoldl us best (tMcsMinStep α)).ret ≤ α x := by
  induction us generalizing best with
  | nil =>
    simp only [tFoldl_nil, tTick_ret, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, le_rfl]
    exact hbest
  | cons y ys ih =>
    have hyU : y ∈ U_all := hus y (List.mem_cons_self)
    have hysU : ∀ x ∈ ys, x ∈ U_all := fun x hx ↦ hus x (List.mem_cons_of_mem _ hx)
    simp only [tFoldl_cons, TimeM.ret_bind]
    have hstep_mem : (tMcsMinStep α best y).ret ∈ U_all := by
      dsimp only [tMcsMinStep]; split_ifs <;> simp [hbest, hyU]
    have hstep_le_best : α (tMcsMinStep α best y).ret ≤ α best := by
      dsimp only [tMcsMinStep]; split_ifs with h
      · exact Nat.le_of_lt h
      · exact le_rfl
    have hstep_le_y : α (tMcsMinStep α best y).ret ≤ α y := by
      dsimp only [tMcsMinStep]; split_ifs with h
      · exact le_rfl
      · exact Nat.not_lt.mp h
    obtain ⟨hm, hb, hys⟩ := ih (tMcsMinStep α best y).ret hstep_mem hysU
    refine ⟨hm, le_trans hb hstep_le_best, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxy
    · exact le_trans hb hstep_le_y
    · exact hys x hxy

/-- Time bound for `tMcsMinVert`: at most `2 * U.length + 1` ticks. -/
theorem tMcsMinVert_time_le {n : ℕ} (α : Fin n → ℕ) (U : List (Fin n)) (hU : U ≠ []) :
    (tMcsMinVert α U hU).time ≤ 2 * U.length + 1 := by
  cases U with
  | nil => exact False.elim (hU rfl)
  | cons u₀ us =>
    have hf := tFoldl_time_le us u₀ (tMcsMinStep α) 1 fun b a _ ↦ by
      dsimp only [tMcsMinStep]; split_ifs <;> simp
    simp only [tMcsMinVert, List.length_cons] at hf ⊢
    omega

/-- Correctness of `tMcsMinVert`: returns an element `v ∈ U` minimizing `α` on `U`. -/
theorem tMcsMinVert_spec {n : ℕ} (α : Fin n → ℕ) (U : List (Fin n)) (hU : U ≠ []) :
    (tMcsMinVert α U hU).ret ∈ U ∧
      ∀ x ∈ U, α (tMcsMinVert α U hU).ret ≤ α x := by
  cases U with
  | nil => exact False.elim (hU rfl)
  | cons u₀ us =>
    obtain ⟨hm, hb, hus⟩ := tMcsMinStep_foldl_spec (U_all := u₀ :: us) α us u₀
      List.mem_cons_self (fun _ hx ↦ List.mem_cons_of_mem _ hx)
    refine ⟨hm, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact hb
    · exact hus x hxs

private def tAddVert {n : ℕ} (st : Array Bool × List (Fin n)) (y : Fin n) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  if !st.1.getD y.1 false then
    ⟨(st.1.setIfInBounds y.1 true, y :: st.2), 3⟩
  else
    ⟨st, 2⟩

private lemma tAddVert_time_le {n : ℕ} (st : Array Bool × List (Fin n)) (y : Fin n) :
    (tAddVert st y).time ≤ 3 := by
  dsimp only [tAddVert]; split_ifs <;> simp

private lemma tAddVert_spec {n : ℕ} (st : Array Bool × List (Fin n)) (y : Fin n)
    (hsz : st.1.size = n) (hnd : st.2.Nodup)
    (hget : ∀ z : Fin n, st.1.getD z.1 false = decide (z ∈ st.2)) :
    (tAddVert st y).ret.1.size = n ∧
      (tAddVert st y).ret.2.Nodup ∧
      (∀ z : Fin n,
        (tAddVert st y).ret.1.getD z.1 false = decide (z ∈ (tAddVert st y).ret.2)) ∧
      (∀ z : Fin n, z ∈ (tAddVert st y).ret.2 ↔ z = y ∨ z ∈ st.2) := by
  dsimp only [tAddVert]
  split_ifs with h
  · have hy_not : y ∉ st.2 := by
      intro hmem
      have hg := hget y
      simp only [hmem, decide_true] at hg
      simp [hg] at h
    refine ⟨by simp [hsz], List.nodup_cons.mpr ⟨hy_not, hnd⟩, fun z ↦ ?_, fun z ↦ by simp⟩
    rw [arrGetD_setIfInBounds_bool hsz y z true]
    by_cases hzy : y = z
    · subst hzy; simp
    · simp [hzy, hget z, Ne.symm hzy]
  · have hy_in : y ∈ st.2 := by
      have hty : st.1.getD y.1 false = true := by simpa using h
      rw [hget y] at hty
      exact of_decide_eq_true hty
    refine ⟨hsz, hnd, hget, fun z ↦ ?_⟩
    constructor
    · intro hz; exact Or.inr hz
    · rintro (rfl | hz)
      · exact hy_in
      · exact hz

private def tAddNextNbr {n : ℕ} (inU : Array Bool)
    (st : Array Bool × List (Fin n)) (y : Fin n) :
    TimeM ℕ (Array Bool × List (Fin n)) :=
  if inU.getD y.1 false then tAddVert st y else tTick st

private lemma tAddNextNbr_time_le {n : ℕ} (inU : Array Bool)
    (st : Array Bool × List (Fin n)) (y : Fin n) :
    (tAddNextNbr inU st y).time ≤ 3 := by
  dsimp only [tAddNextNbr]; split_ifs
  · exact tAddVert_time_le st y
  · simp

private lemma tAddNextNbr_foldl_spec {n : ℕ} (inU : Array Bool)
    (xs : List (Fin n)) (st : Array Bool × List (Fin n))
    (hsz : st.1.size = n) (hnd : st.2.Nodup)
    (hget : ∀ z : Fin n, st.1.getD z.1 false = decide (z ∈ st.2)) :
    (tFoldl xs st (tAddNextNbr inU)).ret.1.size = n ∧
      (tFoldl xs st (tAddNextNbr inU)).ret.2.Nodup ∧
      (∀ z : Fin n, (tFoldl xs st (tAddNextNbr inU)).ret.1.getD z.1 false =
        decide (z ∈ (tFoldl xs st (tAddNextNbr inU)).ret.2)) ∧
      (∀ z : Fin n, z ∈ (tFoldl xs st (tAddNextNbr inU)).ret.2 ↔
        z ∈ st.2 ∨ (inU.getD z.1 false = true ∧ z ∈ xs)) := by
  induction xs generalizing st with
  | nil =>
    simp only [tFoldl_nil, tTick_ret, List.not_mem_nil, and_false, or_false, iff_self, implies_true,
      and_true]
    exact ⟨hsz, hnd, hget⟩
  | cons x xs ih =>
    simp only [tFoldl_cons, TimeM.ret_bind]
    have hstep :
        (tAddNextNbr inU st x).ret.1.size = n ∧
        (tAddNextNbr inU st x).ret.2.Nodup ∧
        (∀ z : Fin n, (tAddNextNbr inU st x).ret.1.getD z.1 false =
          decide (z ∈ (tAddNextNbr inU st x).ret.2)) ∧
        (∀ z : Fin n, z ∈ (tAddNextNbr inU st x).ret.2 ↔
          z ∈ st.2 ∨ (inU.getD z.1 false = true ∧ z = x)) := by
      dsimp only [tAddNextNbr]
      split_ifs with hxu
      · obtain ⟨hs1, hnd1, hg1, hm1⟩ := tAddVert_spec st x hsz hnd hget
        refine ⟨hs1, hnd1, hg1, fun z ↦ ?_⟩
        rw [hm1 z]
        constructor
        · rintro (rfl | hz)
          · exact Or.inr ⟨hxu, rfl⟩
          · exact Or.inl hz
        · rintro (hz | ⟨_, rfl⟩)
          · exact Or.inr hz
          · exact Or.inl rfl
      · refine ⟨hsz, hnd, hget, fun z ↦ ?_⟩
        constructor
        · intro hz; exact Or.inl hz
        · rintro (hz | ⟨hzu, rfl⟩)
          · exact hz
          · simp [hzu] at hxu
    obtain ⟨hs2, hnd2, hg2, hm2⟩ := ih (tAddNextNbr inU st x).ret hstep.1 hstep.2.1 hstep.2.2.1
    refine ⟨hs2, hnd2, hg2, fun z ↦ ?_⟩
    rw [hm2 z, hstep.2.2.2 z]
    constructor
    · rintro ((hz | ⟨hzu, rfl⟩) | ⟨hzu, hzx⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨hzu, List.mem_cons_self⟩
      · exact Or.inr ⟨hzu, List.mem_cons_of_mem _ hzx⟩
    · rintro (hz | ⟨hzu, hzx⟩)
      · exact Or.inl (Or.inl hz)
      · rcases List.mem_cons.mp hzx with rfl | hmem
        · exact Or.inl (Or.inr ⟨hzu, rfl⟩)
        · exact Or.inr ⟨hzu, hmem⟩

/-- Compute a duplicate-free list of the closed neighborhood `N_{G_U}[v]` of `v` inside `U`
in `O(n + |G.adj v|)` (`O(n + m)`) RAM operations. -/
@[nolint defsWithUnderscore]
def tClosedNbrsInU {n : ℕ} (G : AdjGraph n) (U : List (Fin n)) (v : Fin n) :
    TimeM ℕ (List (Fin n)) := do
  let inU ← tMarkList n U
  let seed0 ← tArrReplicate n false
  let init ←
    if inU.getD v.1 false then
      let arr1 ← tArrSet seed0 v true
      tTick (arr1, [v])
    else tTick (seed0, ([] : List (Fin n)))
  let res ← tFoldl (G.adj v) init (tAddNextNbr inU)
  tTick res.2

/-- Time bound for `tClosedNbrsInU`: at most `4 * n + 8 * G.numEdges + 7` when `U.Nodup`. -/
theorem tClosedNbrsInU_time_le {n : ℕ} (G : AdjGraph n) (U : List (Fin n)) (v : Fin n)
    (hU_nd : U.Nodup) :
    (tClosedNbrsInU G U v).time ≤ 4 * n + 8 * G.numEdges + 7 := by
  have hm := tMarkList_time_le n U
  have hf := tFoldl_time_le (G.adj v) (if (tMarkList n U).ret.getD v.1 false then
      ((Array.replicate n false).setIfInBounds v.1 true, [v])
    else (Array.replicate n false, ([] : List (Fin n))))
    (tAddNextNbr (tMarkList n U).ret) 3 (fun b a _ ↦ tAddNextNbr_time_le _ b a)
  have hU_len : U.length ≤ n := by simpa using hU_nd.length_le_card
  have hadj_len : (G.adj v).length ≤ 2 * G.numEdges := by
    have hsum := G.sum_adj_length_le_of_nodup (List.nodup_singleton v)
    simpa using hsum
  by_cases hv : (tMarkList n U).ret.getD v.1 false = true
  · simp only [hv, ↓reduceIte] at hf
    have ht_if : (do
        let init ← if (tMarkList n U).ret.getD v.1 false then do
            let arr1 ← tArrSet (Array.replicate n false) v true
            tTick (arr1, [v])
          else tTick (Array.replicate n false, ([] : List (Fin n)))
        let res ← tFoldl (G.adj v) init (tAddNextNbr (tMarkList n U).ret)
        tTick res.2).time =
        2 + (tFoldl (G.adj v) ((Array.replicate n false).setIfInBounds v.1 true, [v])
          (tAddNextNbr (tMarkList n U).ret)).time + 1 := by
      simp [hv]; omega
    simp only [tClosedNbrsInU, TimeM.time_bind, tArrReplicate_time, tArrReplicate_ret]
    rw [ht_if]
    omega
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hf
    have ht_if : (do
        let init ← if (tMarkList n U).ret.getD v.1 false then do
            let arr1 ← tArrSet (Array.replicate n false) v true
            tTick (arr1, [v])
          else tTick (Array.replicate n false, ([] : List (Fin n)))
        let res ← tFoldl (G.adj v) init (tAddNextNbr (tMarkList n U).ret)
        tTick res.2).time =
        1 + (tFoldl (G.adj v) (Array.replicate n false, ([] : List (Fin n)))
          (tAddNextNbr (tMarkList n U).ret)).time + 1 := by
      simp [hv]; omega
    simp only [tClosedNbrsInU, TimeM.time_bind, tArrReplicate_time, tArrReplicate_ret]
    rw [ht_if]
    omega

/-- Correctness of `tClosedNbrsInU`: returns a duplicate-free list contained in `U` whose vertex
set equals `G.toSimpleGraph.closedNeighborSet v ∩ {z | z ∈ U}`. -/
theorem tClosedNbrsInU_spec {n : ℕ} (G : AdjGraph n) (U : List (Fin n)) (v : Fin n) :
    (tClosedNbrsInU G U v).ret.Nodup ∧
      (∀ w ∈ (tClosedNbrsInU G U v).ret, w ∈ U) ∧
      {z : Fin n | z ∈ (tClosedNbrsInU G U v).ret} =
        G.toSimpleGraph.closedNeighborSet v ∩ {z : Fin n | z ∈ U} := by
  set inU := (tMarkList n U).ret
  have hinU : ∀ z : Fin n, inU.getD z.1 false = decide (z ∈ U) := tMarkList_getD n U
  set seed0 := Array.replicate n false
  let init : Array Bool × List (Fin n) :=
    if inU.getD v.1 false then (seed0.setIfInBounds v.1 true, [v]) else (seed0, [])
  have hinit_sz : init.1.size = n := by
    dsimp only [init]; split_ifs <;> simp [seed0]
  have hinit_nd : init.2.Nodup := by
    dsimp only [init]; split_ifs <;> simp
  have hinit_get : ∀ z : Fin n, init.1.getD z.1 false = decide (z ∈ init.2) := by
    intro z
    dsimp only [init]
    split_ifs
    · rw [arrGetD_setIfInBounds_bool (Array.size_replicate) v z true]
      by_cases hzv : v = z
      · subst hzv; simp
      · rw [arrGetD_replicate_bool]
        simp [hzv, Ne.symm hzv]
    · rw [arrGetD_replicate_bool]; simp
  have hf := tAddNextNbr_foldl_spec inU (G.adj v) init hinit_sz hinit_nd hinit_get
  have hret_eq : (tClosedNbrsInU G U v).ret = (tFoldl (G.adj v) init (tAddNextNbr inU)).ret.2 := by
    simp only [tClosedNbrsInU, TimeM.ret_bind, tArrReplicate_ret]
    split_ifs with hv <;> simp [init, inU, seed0, hv]
  rw [hret_eq]
  have hmem_iff : ∀ z : Fin n,
      z ∈ (tFoldl (G.adj v) init (tAddNextNbr inU)).ret.2 ↔
        z ∈ G.toSimpleGraph.closedNeighborSet v ∩ {w : Fin n | w ∈ U} := by
    intro z
    rw [hf.2.2.2 z]
    simp only [Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet, Set.mem_ofPred_eq,
      AdjGraph.toSimpleGraph_adj, hinU z, decide_eq_true_eq]
    dsimp only [init]
    split_ifs with hv
    · simp only [hinU v, decide_eq_true_eq] at hv
      simp only [List.mem_singleton]
      constructor
      · rintro (rfl | ⟨hzU, hzv⟩)
        · exact ⟨Or.inl rfl, hv⟩
        · exact ⟨Or.inr hzv, hzU⟩
      · rintro ⟨rfl | hzv, hzU⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzU, hzv⟩
    · simp only [hinU v, decide_eq_true_eq] at hv
      simp only [List.not_mem_nil, false_or]
      constructor
      · rintro ⟨hzU, hzv⟩; exact ⟨Or.inr hzv, hzU⟩
      · rintro ⟨rfl | hzv, hzU⟩
        · exact False.elim (hv hzU)
        · exact ⟨hzU, hzv⟩
  refine ⟨hf.2.1, fun w hw ↦ ((hmem_iff w).mp hw).2, Set.ext hmem_iff⟩

private def tAddNextFromVert {n : ℕ} (G : AdjGraph n) (inU inH : Array Bool)
    (st : Array Bool × List (Fin n)) (x : Fin n) :
    TimeM ℕ (Array Bool × List (Fin n)) := do
  if !inH.getD x.1 false then
    let st0 ← tAddVert st x
    tFoldl (G.adj x) st0 (tAddNextNbr inU)
  else
    tTick st

private lemma tAddNextFromVert_time_le {n : ℕ} (G : AdjGraph n) (inU inH : Array Bool)
    (st : Array Bool × List (Fin n)) (x : Fin n) :
    (tAddNextFromVert G inU inH st x).time ≤ 4 * (G.adj x).length + 4 := by
  dsimp only [tAddNextFromVert]
  split_ifs
  · have ha := tAddVert_time_le st x
    have hf := tFoldl_time_le (G.adj x) (tAddVert st x).ret (tAddNextNbr inU) 3
      fun b a _ ↦ tAddNextNbr_time_le _ b a
    simp only [TimeM.time_bind]
    omega
  · simp

private lemma tAddNextFromVert_foldl_spec {n : ℕ} (G : AdjGraph n) (inU inH : Array Bool)
    (xs : List (Fin n)) (st : Array Bool × List (Fin n))
    (hsz : st.1.size = n) (hnd : st.2.Nodup)
    (hget : ∀ z : Fin n, st.1.getD z.1 false = decide (z ∈ st.2)) :
    (tFoldl xs st (tAddNextFromVert G inU inH)).ret.1.size = n ∧
      (tFoldl xs st (tAddNextFromVert G inU inH)).ret.2.Nodup ∧
      (∀ z : Fin n, (tFoldl xs st (tAddNextFromVert G inU inH)).ret.1.getD z.1 false =
        decide (z ∈ (tFoldl xs st (tAddNextFromVert G inU inH)).ret.2)) ∧
      (∀ z : Fin n, z ∈ (tFoldl xs st (tAddNextFromVert G inU inH)).ret.2 ↔
        z ∈ st.2 ∨ ∃ x ∈ xs, inH.getD x.1 false = false ∧
          (z = x ∨ (inU.getD z.1 false = true ∧ G.toSimpleGraph.Adj x z))) := by
  induction xs generalizing st with
  | nil =>
    simp only [tFoldl_nil, tTick_ret, List.not_mem_nil, false_and, exists_false, or_false,
      iff_self, implies_true, and_true]
    exact ⟨hsz, hnd, hget⟩
  | cons x xs ih =>
    simp only [tFoldl_cons, TimeM.ret_bind]
    have hstep :
        (tAddNextFromVert G inU inH st x).ret.1.size = n ∧
        (tAddNextFromVert G inU inH st x).ret.2.Nodup ∧
        (∀ z : Fin n, (tAddNextFromVert G inU inH st x).ret.1.getD z.1 false =
          decide (z ∈ (tAddNextFromVert G inU inH st x).ret.2)) ∧
        (∀ z : Fin n, z ∈ (tAddNextFromVert G inU inH st x).ret.2 ↔
          z ∈ st.2 ∨ (inH.getD x.1 false = false ∧
            (z = x ∨ (inU.getD z.1 false = true ∧ G.toSimpleGraph.Adj x z)))) := by
      dsimp only [tAddNextFromVert]
      split_ifs with hxH
      · have hxH' : inH.getD x.1 false = false := by simpa using hxH
        obtain ⟨hs0, hnd0, hg0, hm0⟩ := tAddVert_spec st x hsz hnd hget
        obtain ⟨hs1, hnd1, hg1, hm1⟩ := tAddNextNbr_foldl_spec inU (G.adj x) (tAddVert st x).ret
          hs0 hnd0 hg0
        refine ⟨hs1, hnd1, hg1, fun z ↦ ?_⟩
        simp only [TimeM.ret_bind]
        rw [hm1 z, hm0 z]
        simp only [AdjGraph.toSimpleGraph_adj]
        constructor
        · rintro ((rfl | hz) | ⟨hzU, hzx⟩)
          · exact Or.inr ⟨hxH', Or.inl rfl⟩
          · exact Or.inl hz
          · exact Or.inr ⟨hxH', Or.inr ⟨hzU, hzx⟩⟩
        · rintro (hz | ⟨_, rfl | ⟨hzU, hzx⟩⟩)
          · exact Or.inl (Or.inr hz)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hzU, hzx⟩
      · have hxH' : inH.getD x.1 false = true := by simpa using hxH
        refine ⟨hsz, hnd, hget, fun z ↦ ?_⟩
        simp [hxH']
    obtain ⟨hs2, hnd2, hg2, hm2⟩ := ih (tAddNextFromVert G inU inH st x).ret
      hstep.1 hstep.2.1 hstep.2.2.1
    refine ⟨hs2, hnd2, hg2, fun z ↦ ?_⟩
    rw [hm2 z, hstep.2.2.2 z]
    constructor
    · rintro ((hz | hcur) | ⟨y, hyxs, hyH, hrel⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨x, List.mem_cons_self, hcur⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hyxs, hyH, hrel⟩
    · rintro (hz | ⟨y, hy, hyH, hrel⟩)
      · exact Or.inl (Or.inl hz)
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact Or.inl (Or.inr ⟨hyH, hrel⟩)
        · exact Or.inr ⟨y, hmem, hyH, hrel⟩

/-- Compute a duplicate-free list representing `rdaNextVerts G U H = N_{G_U}[U \ H]`
in `O(n + m)` RAM operations (when `U.Nodup` and `H.Nodup`). -/
@[nolint defsWithUnderscore]
def tRdaNextVerts {n : ℕ} (G : AdjGraph n) (U H : List (Fin n)) :
    TimeM ℕ (List (Fin n)) := do
  let inU ← tMarkList n U
  let inH ← tMarkList n H
  let inNext0 ← tArrReplicate n false
  let st1 ← tFoldl U (inNext0, ([] : List (Fin n))) (tAddNextFromVert G inU inH)
  tTick st1.2

/-- Time bound for `tRdaNextVerts`: at most `12 * n + 8 * G.numEdges + 7` when `U.Nodup` and
`H.Nodup`. -/
theorem tRdaNextVerts_time_le {n : ℕ} (G : AdjGraph n) (U H : List (Fin n))
    (hU_nd : U.Nodup) (hH_nd : H.Nodup) :
    (tRdaNextVerts G U H).time ≤ 12 * n + 8 * G.numEdges + 7 := by
  have hmU := tMarkList_time_le n U
  have hmH := tMarkList_time_le n H
  have hf := tFoldl_time_le_sum U (Array.replicate n false, ([] : List (Fin n)))
    (tAddNextFromVert G (tMarkList n U).ret (tMarkList n H).ret)
    (fun x ↦ 4 * (G.adj x).length + 4)
    (fun b x _ ↦ tAddNextFromVert_time_le G _ _ b x)
  have hsum_eq := list_sum_map_linear U (fun x ↦ (G.adj x).length) 4 4
  have hadj : (U.map fun x ↦ (G.adj x).length).sum ≤ 2 * G.numEdges :=
    G.sum_adj_length_le_of_nodup hU_nd
  have hU_len : U.length ≤ n := by simpa using hU_nd.length_le_card
  have hH_len : H.length ≤ n := by simpa using hH_nd.length_le_card
  simp only [tRdaNextVerts, TimeM.time_bind, tArrReplicate_time, tArrReplicate_ret, tTick_time]
  omega

/-- Correctness of `tRdaNextVerts`: returns a duplicate-free list whose vertex set equals
`rdaNextVerts G.toSimpleGraph {z | z ∈ U} {z | z ∈ H}`. -/
theorem tRdaNextVerts_spec {n : ℕ} (G : AdjGraph n) (U H : List (Fin n)) :
    (tRdaNextVerts G U H).ret.Nodup ∧
      {z : Fin n | z ∈ (tRdaNextVerts G U H).ret} =
        rdaNextVerts G.toSimpleGraph {z : Fin n | z ∈ U} {z : Fin n | z ∈ H} := by
  set inU := (tMarkList n U).ret
  set inH := (tMarkList n H).ret
  have hinU : ∀ z : Fin n, inU.getD z.1 false = decide (z ∈ U) := tMarkList_getD n U
  have hinH : ∀ z : Fin n, inH.getD z.1 false = decide (z ∈ H) := tMarkList_getD n H
  have hinit_get : ∀ z : Fin n,
      (Array.replicate n false).getD z.1 false = decide (z ∈ ([] : List (Fin n))) :=
    fun z ↦ by rw [arrGetD_replicate_bool]; simp
  have hf := tAddNextFromVert_foldl_spec G inU inH U (Array.replicate n false, [])
    Array.size_replicate List.nodup_nil hinit_get
  have hret_eq : (tRdaNextVerts G U H).ret =
      (tFoldl U (Array.replicate n false, []) (tAddNextFromVert G inU inH)).ret.2 := by
    simp [tRdaNextVerts, inU, inH]
  rw [hret_eq]
  refine ⟨hf.2.1, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hf.2.2.2 z]
  simp only [List.not_mem_nil, false_or, hinH, hinU, decide_eq_false_iff_not, decide_eq_true_eq]
  rw [rdaNextVerts_def]
  simp only [Set.mem_image, SimpleGraph.mem_setClosedNeighborSet, Set.mem_preimage,
    Set.mem_sdiff, Set.mem_ofPred_eq, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨x, hxU, hxH, h_eq⟩
    rcases h_eq with rfl | ⟨hzU, hxz⟩
    · exact ⟨⟨z, hxU⟩, Or.inl ⟨hxU, hxH⟩, rfl⟩
    · exact ⟨⟨z, hzU⟩, Or.inr ⟨⟨x, hxU⟩, ⟨hxU, hxH⟩, hxz⟩, rfl⟩
  · rintro ⟨⟨w, hwU⟩, h_or, hwz⟩
    subst hwz
    rcases h_or with ⟨_, hwH⟩ | ⟨⟨x, hxU⟩, ⟨_, hxH⟩, hxw⟩
    · exact ⟨w, hwU, hwH, Or.inl rfl⟩
    · exact ⟨x, hxU, hxH, Or.inr ⟨hwU, hxw⟩⟩

private def tCountItem {n : ℕ} (inH : Array Bool) (c : ℕ) (w : Fin n) : TimeM ℕ ℕ :=
  if inH.getD w.1 false then ⟨c + 1, 2⟩ else ⟨c, 2⟩

private def tCheckSubItem {n : ℕ} (inH : Array Bool) (hLen : ℕ)
    (ok : Bool) (W : List (Fin n)) : TimeM ℕ Bool :=
  if !ok then tTick false
  else do
    let cnt ← tFoldl W 0 (tCountItem inH)
    if cnt == hLen then tTick false else tTick true

/-- Test whether `∀ W ∈ acc, ¬ (H ⊆ W)` in `O(n + |H| + ∑_{W ∈ acc} |W| + |acc|)` RAM
operations (which is `O(n + m)` along any MCS RDA run by Leimer's bound). -/
@[nolint defsWithUnderscore]
def tCheckNotSubsetAny {n : ℕ} (H : List (Fin n)) (acc : List (List (Fin n))) :
    TimeM ℕ Bool := do
  let inH ← tMarkList n H
  tFoldl acc true (tCheckSubItem inH H.length)

private lemma tCountIn_ret {n : ℕ} (inH : Array Bool) (W : List (Fin n)) (c₀ : ℕ) :
    (tFoldl W c₀ (tCountItem inH)).ret =
      c₀ + (W.filter fun w ↦ inH.getD w.1 false).length := by
  induction W generalizing c₀ with
  | nil => simp
  | cons w ws ih =>
    simp only [tFoldl_cons, TimeM.ret_bind, List.filter_cons, tCountItem]
    split_ifs with hw
    · rw [ih (c₀ + 1), List.length_cons]; omega
    · rw [ih c₀]

private lemma tCheckSubItem_time_le {n : ℕ} (inH : Array Bool) (hLen : ℕ)
    (ok : Bool) (W : List (Fin n)) :
    (tCheckSubItem inH hLen ok W).time ≤ 3 * W.length + 2 := by
  dsimp only [tCheckSubItem]
  split_ifs with hok
  · simp
  · have hf := tFoldl_time_le W 0 (tCountItem inH) 2 fun c w _ ↦ by
      dsimp only [tCountItem]; split_ifs <;> simp
    simp only [TimeM.time_bind]
    split_ifs <;> simp <;> omega

private lemma filter_length_eq_iff_subset {α : Type*} [DecidableEq α]
    {H W : List α} (hH : H.Nodup) (hW : W.Nodup) :
    (W.filter fun w ↦ decide (w ∈ H)).length = H.length ↔ ∀ z ∈ H, z ∈ W := by
  let sF := (W.filter fun w ↦ decide (w ∈ H)).toFinset
  let sH := H.toFinset
  have hsF_card : sF.card = (W.filter fun w ↦ decide (w ∈ H)).length :=
    List.toFinset_card_of_nodup (hW.filter _)
  have hsH_card : sH.card = H.length := List.toFinset_card_of_nodup hH
  have hsub : sF ⊆ sH := by
    intro z hz
    simp only [sF, sH, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz ⊢
    exact hz.2
  rw [← hsF_card, ← hsH_card]
  constructor
  · intro heq z hzH
    have heqSet : sF = sH := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzF : z ∈ sF := by rw [heqSet]; exact List.mem_toFinset.mpr hzH
    simp only [sF, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hzF
    exact hzF.1
  · intro hHW
    have hsup : sH ⊆ sF := by
      intro z hz
      simp only [sF, sH, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz ⊢
      exact ⟨hHW z hz, hz⟩
    rw [Finset.Subset.antisymm hsub hsup]

/-- Time bound for `tCheckNotSubsetAny` in terms of `n`, `H.length`, `acc.length`, and
`(acc.map List.length).sum`. -/
theorem tCheckNotSubsetAny_time_le {n : ℕ} (H : List (Fin n)) (acc : List (List (Fin n))) :
    (tCheckNotSubsetAny H acc).time ≤
      n + 2 * H.length + 3 * (acc.map List.length).sum + 3 * acc.length + 3 := by
  have hm := tMarkList_time_le n H
  have hf := tFoldl_time_le_sum acc true (tCheckSubItem (tMarkList n H).ret H.length)
    (fun W ↦ 3 * W.length + 2)
    (fun ok W _ ↦ tCheckSubItem_time_le _ _ ok W)
  have hsum_eq := list_sum_map_linear acc List.length 3 2
  simp only [tCheckNotSubsetAny, TimeM.time_bind]
  omega

/-- Correctness of `tCheckNotSubsetAny`: returns `true` iff `H` is not a subset of any `W ∈ acc`
when `H` and all lists in `acc` are duplicate-free. -/
theorem tCheckNotSubsetAny_spec {n : ℕ} (H : List (Fin n)) (acc : List (List (Fin n)))
    (hH_nd : H.Nodup) (hacc_nd : ∀ W ∈ acc, W.Nodup) :
    (tCheckNotSubsetAny H acc).ret = true ↔ ∀ W ∈ acc, ¬ (∀ z ∈ H, z ∈ W) := by
  set inH := (tMarkList n H).ret
  have hinH : ∀ z : Fin n, inH.getD z.1 false = decide (z ∈ H) := tMarkList_getD n H
  have hfold : ∀ (ls : List (List (Fin n))) (init : Bool),
      (∀ W ∈ ls, W.Nodup) →
      ((tFoldl ls init (tCheckSubItem inH H.length)).ret = true ↔
        init = true ∧ ∀ W ∈ ls, ¬ (∀ z ∈ H, z ∈ W)) := by
    intro ls
    induction ls with
    | nil => intro init _; simp
    | cons W Ws ih =>
      intro init hls
      have hW_nd : W.Nodup := hls W List.mem_cons_self
      have hWs_nd : ∀ W' ∈ Ws, W'.Nodup := fun W' hW' ↦ hls W' (List.mem_cons_of_mem _ hW')
      simp only [tFoldl_cons, TimeM.ret_bind]
      rw [ih _ hWs_nd]
      have hstep : (tCheckSubItem inH H.length init W).ret = true ↔
          init = true ∧ ¬ (∀ z ∈ H, z ∈ W) := by
        dsimp only [tCheckSubItem]
        cases init
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
          rw [tCountIn_ret, zero_add]
          have hcongr : (W.filter fun w ↦ inH.getD w.1 false) =
              W.filter fun w ↦ decide (w ∈ H) := by
            congr 1; funext w; exact hinH w
          rw [hcongr]
          split_ifs with hc
          · simp only [tTick_ret, Bool.false_eq_true, true_and, false_iff, not_not]
            have heq : (W.filter fun w ↦ decide (w ∈ H)).length = H.length := by simpa using hc
            exact (filter_length_eq_iff_subset hH_nd hW_nd).mp heq
          · simp only [tTick_ret, true_and, true_iff]
            have hne : (W.filter fun w ↦ decide (w ∈ H)).length ≠ H.length := by simpa using hc
            intro hsub
            exact hne ((filter_length_eq_iff_subset hH_nd hW_nd).mpr hsub)
      constructor
      · rintro ⟨hs, hWs⟩
        obtain ⟨hi, hnot⟩ := hstep.mp hs
        refine ⟨hi, fun W' hW' ↦ ?_⟩
        rcases List.mem_cons.mp hW' with rfl | hmem
        · exact hnot
        · exact hWs W' hmem
      · rintro ⟨hi, hall⟩
        refine ⟨hstep.mpr ⟨hi, hall W List.mem_cons_self⟩,
          fun W' hW' ↦ hall W' (List.mem_cons_of_mem _ hW')⟩
  simpa [tCheckNotSubsetAny, inH] using hfold acc true hacc_nd

end Subroutines

end Papers.arxiv_2602_19189
