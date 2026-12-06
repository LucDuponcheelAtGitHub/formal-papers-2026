module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2605_11545.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Computable Indexing, Sorted-Subset Enumeration, and Matrix Zero-Padding

This module provides the polynomial-time data-structure primitives shared by both rank-gap
reductions of `arXiv:2605.11545`:

* `Papers.arxiv_2605_11545.listIdx`: first-occurrence index lookup in a list, used for both
  variable reindexing and monomial-basis indexing.
* `Papers.arxiv_2605_11545.sortedInsert`, `sortedUnion`: strictly-increasing `List ℕ` set
  operations with polynomial-time certificates.
* `Papers.arxiv_2605_11545.enumSubsetsLE`, `enumNonemptySubsetsLE`: budget-capped polynomial-time
  enumerators of $\mathcal{V}_{n, d}$ and $\mathcal{U}_{n, d}$, with exact equivalences whenever
  the unary budget `B` dominates $(n + 1)^d$ (resp. $(n + 2)^d$).
* `Papers.arxiv_2605_11545.padMatrix`, `unpadMatrix`, `padConstraints`: zero-padding of square
  matrices from dimension `N₀` to `N ≥ N₀`, preserving matrix rank and zero-ness.
-/

public section

namespace Papers.arxiv_2605_11545

open Turing.MultiTapeTM

/-! ### 1. First-occurrence list indexing (`listIdx`) -/

/-- First-occurrence index of `x` in `l` (returning `0` if `x ∉ l`). -/
@[expose] def listIdx {α : Type*} [BEq α] (l : List α) (x : α) : ℕ :=
  ((l.zipIdx.find? fun p => p.1 == x).getD (x, 0)).2

private theorem find?_zipIdx_eq_some {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (hx : x ∈ l) :
    ∃ p : α × ℕ, (l.zipIdx.find? fun q => q.1 == x) = some p ∧ p.1 = x ∧ p.2 < l.length ∧
      l[p.2]? = some x := by
  have hex : ∃ q ∈ l.zipIdx, (q.1 == x) = true := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨(l[i], i), List.mem_zipIdx_iff_getElem?.2 ?_, by simp⟩
    simp [List.getElem?_eq_getElem hi]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hmem := List.mem_of_find?_eq_some hp
  have hpred : (p.1 == x) = true := List.find?_some (p := fun q : α × ℕ => q.1 == x) hp
  have hp1 : p.1 = x := beq_iff_eq.1 hpred
  have hget : l[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.1 hmem
  rw [hp1] at hget
  have hlt : p.2 < l.length := (List.getElem?_eq_some_iff.1 hget).1
  exact ⟨p, hp, hp1, hlt, hget⟩

theorem listIdx_lt {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l) :
    listIdx l x < l.length := by
  obtain ⟨p, hp, _, hlt, _⟩ := find?_zipIdx_eq_some hx
  simpa [listIdx, hp] using hlt

theorem getElem?_listIdx {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l) :
    l[listIdx l x]? = some x := by
  obtain ⟨p, hp, _, _, hget⟩ := find?_zipIdx_eq_some hx
  simpa [listIdx, hp] using hget

theorem getElem_listIdx {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l) :
    l[listIdx l x]'(listIdx_lt hx) = x := by
  have h := getElem?_listIdx hx
  rw [List.getElem?_eq_getElem (listIdx_lt hx)] at h
  exact Option.some.inj h

theorem getD_listIdx {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l)
    (d : α) : l.getD (listIdx l x) d = x := by
  rw [List.getD_eq_getElem?_getD, getElem?_listIdx hx]
  rfl

theorem listIdx_injOn {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (h : listIdx l x = listIdx l y) : x = y := by
  have hx' := getElem?_listIdx hx
  have hy' := getElem?_listIdx hy
  rw [h] at hx'
  exact Option.some.inj (hx'.symm.trans hy')

theorem listIdx_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    listIdx l l[i] = i := by
  have hmem : l[i] ∈ l := List.getElem_mem hi
  have hget := getElem_listIdx hmem
  exact (List.Nodup.getElem_inj_iff hnd).1 hget

theorem computableInPolyTime_listIdx {α γ : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α} {x : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hx : ComputableInPolyTime x encIn encA) :
    ComputableInPolyTime (fun g => listIdx (l g) (x g)) encIn encUnary := by
  have hzip : ComputableInPolyTime (fun g => (l g).zipIdx) encIn
      (encList (encPair encA encUnary)) :=
    (ComputableInPolyTime.zipIdx encA).comp hl
  have hpred : ComputableInPolyTime
      (fun p : γ × (α × ℕ) => p.2.1 == x p.1)
      (encPair encIn (encPair encA encUnary)) encBool :=
    ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encA encUnary).comp
        (ComputableInPolyTime.snd encIn (encPair encA encUnary)))
      (hx.comp (ComputableInPolyTime.fst encIn (encPair encA encUnary)))
  have hfind := ComputableInPolyTime.findWithInput (test := fun g q => q.1 == x g) hzip hpred
  exact (hfind.optionGetDWithInput (hx.prod (.const 0))).snd'

/-! ### 2. Strictly-increasing `List ℕ` set operations (`sortedInsert`, `sortedUnion`) -/

/-- Insert `a : ℕ` into a strictly increasing `List ℕ`, maintaining strict order and no
duplicates. -/
@[expose] def sortedInsert (a : ℕ) (s : List ℕ) : List ℕ :=
  if s.contains a then s
  else (s.filter fun x => decide (x < a)) ++ (a :: s.filter fun x => decide (a < x))

theorem mem_sortedInsert {a x : ℕ} {s : List ℕ} :
    x ∈ sortedInsert a s ↔ x = a ∨ x ∈ s := by
  dsimp only [sortedInsert]
  by_cases h : s.contains a = true
  · rw [ite_eq_left h]
    have ha : a ∈ s := List.contains_iff_mem.1 h
    exact ⟨fun hx => Or.inr hx, fun h' => h'.elim (fun e => e ▸ ha) id⟩
  · rw [ite_eq_right h]
    simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases Nat.lt_trichotomy x a with hlt | rfl | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hx, hgt⟩)

theorem pairwise_sortedInsert {a : ℕ} {s : List ℕ} (hs : s.Pairwise (· < ·)) :
    (sortedInsert a s).Pairwise (· < ·) := by
  dsimp only [sortedInsert]
  split_ifs
  · exact hs
  · rw [List.pairwise_append]
    refine ⟨hs.sublist List.filter_sublist,
      List.pairwise_cons.2 ⟨?_, hs.sublist List.filter_sublist⟩, ?_⟩
    · intro x hx
      exact of_decide_eq_true (List.mem_filter.1 hx).2
    · intro x hx y hy
      have hxa : x < a := of_decide_eq_true (List.mem_filter.1 hx).2
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hxa
      · have hay : a < y := of_decide_eq_true (List.mem_filter.1 hy').2
        omega

theorem pairwise_eq_of_mem_iff {s t : List ℕ}
    (hs : s.Pairwise (· < ·)) (ht : t.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b bs => exact False.elim ((hmem b).2 (List.mem_cons_self ..) |> List.not_mem_nil)
  | cons a as ih =>
    cases t with
    | nil => exact False.elim ((hmem a).1 (List.mem_cons_self ..) |> List.not_mem_nil)
    | cons b bs =>
      have ha_lt : ∀ x ∈ as, a < x := (List.pairwise_cons.1 hs).1
      have hb_lt : ∀ x ∈ bs, b < x := (List.pairwise_cons.1 ht).1
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).1 (List.mem_cons_self ..)
        have hb_in : b ∈ a :: as := (hmem b).2 (List.mem_cons_self ..)
        rcases List.mem_cons.1 ha_in with rfl | habs
        · rfl
        · rcases List.mem_cons.1 hb_in with hba | hbas
          · exact hba.symm
          · have h1 := hb_lt a habs
            have h2 := ha_lt b hbas
            omega
      subst hab
      congr 1
      refine ih (List.pairwise_cons.1 hs).2 (List.pairwise_cons.1 ht).2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.1 (Or.inr hxa) with rfl | hxb
        · exact False.elim ((Nat.lt_irrefl x) (ha_lt x hxa))
        · exact hxb
      · intro hxb
        rcases hx.2 (Or.inr hxb) with rfl | hxa
        · exact False.elim ((Nat.lt_irrefl x) (hb_lt x hxb))
        · exact hxa

private theorem sum_filter_disjoint_le {α : Type*} (s : List α) (f : α → ℕ)
    (p q : α → Bool) (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    ((s.filter p).map f).sum + ((s.filter q).map f).sum ≤ (s.map f).sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p x <;> cases hq : q x
    · simp; omega
    · simp; omega
    · simp; omega
    · exact False.elim (hdisj x ⟨hp, hq⟩)

theorem length_encList_sortedInsert_le (a : ℕ) (s : List ℕ) :
    (encList encUnary (sortedInsert a s)).length ≤
      (encList encUnary s).length + (2 * a + 1) := by
  dsimp only [sortedInsert]
  split_ifs
  · omega
  · simp only [length_encList, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      encUnary_apply, List.length_replicate]
    have hdisj : ∀ x : ℕ, ¬ (decide (x < a) = true ∧ decide (a < x) = true) := by
      intro x ⟨h1, h2⟩
      rw [decide_eq_true_eq] at h1 h2
      omega
    have hle := sum_filter_disjoint_le s (fun x => 2 * x + 1)
      (fun x => decide (x < a)) (fun x => decide (a < x)) hdisj
    omega

theorem computableInPolyTime_sortedInsert :
    ComputableInPolyTime (fun p : ℕ × List ℕ => sortedInsert p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold sortedInsert
  fun_prop

/-- Set union on strictly increasing `List ℕ`s. -/
@[expose] def sortedUnion (s t : List ℕ) : List ℕ :=
  t.foldl (fun acc a => sortedInsert a acc) s

theorem mem_sortedUnion {s t : List ℕ} {x : ℕ} :
    x ∈ sortedUnion s t ↔ x ∈ s ∨ x ∈ t := by
  dsimp only [sortedUnion]
  induction t generalizing s with
  | nil => simp
  | cons a ts ih =>
    simp only [List.foldl_cons, ih, mem_sortedInsert, List.mem_cons]
    tauto

theorem pairwise_sortedUnion {s t : List ℕ} (hs : s.Pairwise (· < ·)) :
    (sortedUnion s t).Pairwise (· < ·) := by
  dsimp only [sortedUnion]
  induction t generalizing s with
  | nil => exact hs
  | cons a ts ih =>
    simp only [List.foldl_cons]
    exact ih (pairwise_sortedInsert hs)

theorem computableInPolyTime_sortedUnion :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => sortedUnion p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  have hstep : ComputableInPolyTime (fun p : List ℕ × ℕ => sortedInsert p.2 p.1)
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    computableInPolyTime_sortedInsert.comp
      ((ComputableInPolyTime.snd (encList encUnary) encUnary).prod
        (ComputableInPolyTime.fst (encList encUnary) encUnary))
  have hbound : ∀ (s t : List ℕ) (i : ℕ),
      (encList encUnary ((t.take i).foldl (fun acc a => sortedInsert a acc) s)).length ≤
        (encList encUnary s).length + (encList encUnary t).length := by
    intro s t i
    have hgen : ∀ (u acc : List ℕ),
        (encList encUnary (u.foldl (fun acc a => sortedInsert a acc) acc)).length ≤
          (encList encUnary acc).length + (encList encUnary u).length := by
      intro u
      induction u with
      | nil => intro acc; simp
      | cons a us ih =>
        intro acc
        simp only [List.foldl_cons]
        have h1 := ih (sortedInsert a acc)
        have h2 := length_encList_sortedInsert_le a acc
        have h3 : (encList encUnary (a :: us)).length =
            (2 * a + 1) + (encList encUnary us).length := by
          simp [length_encList, encUnary_apply]
        omega
    exact (hgen (t.take i) s).trans
      (Nat.add_le_add_left (length_encList_take_le encUnary t i) _)
  exact ComputableInPolyTime.foldl'
    (encIn := encPair (encList encUnary) (encList encUnary))
    (encA := encUnary) (encB := encList encUnary) (encL := encList encUnary)
    (list := Prod.snd) (init := Prod.fst) (step := fun acc a => sortedInsert a acc)
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _) hstep
    (B := fun p => (encPair (encList encUnary) (encList encUnary) p).length)
    .self fun p i _ => by
      have h1 := hbound p.1 p.2 i
      rw [length_encPair]
      omega

/-! ### 3. Budget-capped polynomial-time subset enumeration -/

/-- Expand a frontier of strictly increasing lists in `{0, ..., n - 1}` by one strictly larger
element. -/
@[expose] def nextSubsetLayer (n : ℕ) (front : List (List ℕ)) : List (List ℕ) :=
  front.flatMap fun s =>
    let start := if s.isEmpty then 0 else s.reverse.headD 0 + 1
    (List.range (n - start)).map fun k => s ++ [start + k]

/-- One budget-capped layer step for subset enumeration: `(all, front) ↦ (all ++ nxt, nxt)`
truncated to `B` elements. -/
@[expose] def subsetStep (p : ℕ × ℕ) (st : List (List ℕ) × List (List ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let nxt := (nextSubsetLayer p.1 st.2).take p.2
  ((st.1 ++ nxt).take p.2, nxt)

/-- Budget-capped enumeration of all subsets of `{0, ..., n - 1}` of size `≤ d` as strictly
increasing `List ℕ`s. -/
@[expose] def enumSubsetsLE (n d B : ℕ) : List (List ℕ) :=
  ((subsetStep (n, B))^[d] ([[]], [[]])).1

theorem enumSubsetsLE_length_le_of_pos {n d B : ℕ} (hd : 0 < d) :
    (enumSubsetsLE n d B).length ≤ B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hd)
  dsimp only [enumSubsetsLE]
  rw [Function.iterate_succ_apply']
  exact List.length_take_le _ _

/-- Budget-capped enumeration of all nonempty subsets of `{0, ..., n}` of size `≤ d` as strictly
increasing `List ℕ`s. -/
@[expose] def enumNonemptySubsetsLE (n d B : ℕ) : List (List ℕ) :=
  ((subsetStep (n + 1, B))^[d] ([], [[]])).1

theorem enumNonemptySubsetsLE_length_le_of_pos {n d B : ℕ} (hd : 0 < d) :
    (enumNonemptySubsetsLE n d B).length ≤ B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hd)
  dsimp only [enumNonemptySubsetsLE]
  rw [Function.iterate_succ_apply']
  exact List.length_take_le _ _

private theorem length_nextSubsetLayer_le (n : ℕ) (front : List (List ℕ)) :
    (nextSubsetLayer n front).length ≤ front.length * n := by
  induction front with
  | nil => simp [nextSubsetLayer]
  | cons s fs ih =>
    simp only [nextSubsetLayer, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    have hsub : n - (if s.isEmpty then 0 else s.reverse.headD 0 + 1) ≤ n := Nat.sub_le _ _
    have hmul : (fs.length + 1) * n = fs.length * n + n := by
      simp only [Nat.add_mul, one_mul]
    omega

private theorem sum_pow_le_succ_pow (n : ℕ) :
    ∀ d : ℕ, ((List.range (d + 1)).map fun j => n ^ j).sum ≤ (n + 1) ^ d
  | 0 => by simp
  | d + 1 => by
    have ih := sum_pow_le_succ_pow n d
    have hsplit : ∀ m : ℕ, ((List.range (m + 1)).map (fun j => n ^ j)).sum =
        1 + n * ((List.range m).map (fun j => n ^ j)).sum := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        conv_lhs =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ihk]
        conv_rhs =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
        rw [mul_add, ← pow_succ']
        omega
    rw [hsplit (d + 1), pow_succ']
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have h2 : n * ((List.range (d + 1)).map (fun j => n ^ j)).sum ≤ n * (n + 1) ^ d :=
      Nat.mul_le_mul_left n ih
    nlinarith

private theorem headD_reverse_eq_getLast {s : List ℕ} (hs : s ≠ []) :
    s.reverse.headD 0 = s.getLast hs := by
  rw [List.headD_eq_head?_getD, List.head?_reverse, List.getLast?_eq_some_getLast hs]
  rfl

private theorem mem_nextSubsetLayer_iff {n : ℕ} {front : List (List ℕ)} {t : List ℕ}
    (hfront : ∀ s ∈ front, s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < n) :
    t ∈ nextSubsetLayer n front ↔
      ∃ (s : List ℕ) (x : ℕ), s ∈ front ∧ x < n ∧ (∀ y ∈ s, y < x) ∧ t = s ++ [x] := by
  simp only [nextSubsetLayer, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨s, hs, k, hk, rfl⟩
    refine ⟨s, (if s.isEmpty then 0 else s.reverse.headD 0 + 1) + k, hs, ?_, ?_, rfl⟩
    · omega
    · intro y hy
      have hne : s ≠ [] := fun h => by subst h; simp at hy
      have hne_b : s.isEmpty = false := by cases s with | nil => contradiction | cons _ _ => rfl
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte, headD_reverse_eq_getLast hne]
      have hle : y ≤ s.getLast hne := by
        have hsplit := List.dropLast_append_getLast hne
        have hp := (hfront _ hs).1
        rw [← hsplit, List.pairwise_append] at hp
        rw [← hsplit, List.mem_append] at hy
        rcases hy with hy1 | hy2
        · exact (hp.2.2 y hy1 _ (List.mem_singleton_self _)).le
        · rw [List.mem_singleton.1 hy2]
      omega
  · rintro ⟨s, x, hs, hxn, hlt, rfl⟩
    refine ⟨s, hs, ?_⟩
    by_cases hne : s = []
    · subst hne
      exact ⟨x, by simpa using hxn, by simp⟩
    · have hne_b : s.isEmpty = false := by cases s with | nil => contradiction | cons _ _ => rfl
      have hlast_lt : s.getLast hne < x := hlt _ (List.getLast_mem hne)
      have hlast_lt_n : s.getLast hne < n := (hfront s hs).2 _ (List.getLast_mem hne)
      refine ⟨x - (s.getLast hne + 1), ?_, ?_⟩
      · simp only [hne_b, Bool.false_eq_true, ↓reduceIte, headD_reverse_eq_getLast hne]
        omega
      · simp only [hne_b, Bool.false_eq_true, ↓reduceIte, headD_reverse_eq_getLast hne]
        congr 1; congr 1; omega

private theorem nodup_nextSubsetLayer {n : ℕ} {front : List (List ℕ)}
    (hnd : front.Nodup) : (nextSubsetLayer n front).Nodup := by
  dsimp only [nextSubsetLayer]
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · refine List.Nodup.map (fun k₁ k₂ h => ?_) List.nodup_range
    have h1 := List.append_cancel_left h
    have h2 := List.cons.inj h1 |>.1
    omega
  · refine List.Pairwise.imp_of_mem (fun {s₁ s₂} _ _ hne => ?_) hnd
    intro t ht₁ ht₂
    simp only [List.mem_map, List.mem_range] at ht₁ ht₂
    rcases ht₁ with ⟨k₁, _, rfl⟩
    rcases ht₂ with ⟨k₂, _, heq⟩
    have hlen : (s₁ ++ [_]).length = (s₂ ++ [_]).length := congrArg List.length heq.symm
    have hs : s₁ = s₂ := by
      have h := List.append_inj heq.symm (by simp at hlen; omega)
      exact h.1
    exact hne hs

private theorem subsetStep_invariant_exact (n d B : ℕ) (nonempty : Bool) (hB : (n + 1) ^ d ≤ B) :
    ∀ i ≤ d,
      let init := if nonempty then ([], [[]]) else ([[]], [[]])
      let st := (subsetStep (n, B))^[i] init
      st.1.Nodup ∧ st.2.Nodup ∧
      (∀ s, s ∈ st.2 ↔ s.Pairwise (· < ·) ∧ s.length = i ∧ ∀ x ∈ s, x < n) ∧
      (∀ s, s ∈ st.1 ↔ s.Pairwise (· < ·) ∧ (if nonempty then 1 ≤ s.length else True) ∧
        s.length ≤ i ∧ ∀ x ∈ s, x < n) ∧
      st.2.length ≤ n ^ i ∧
      st.1.length ≤ ((List.range (i + 1)).map fun j => n ^ j).sum := by
  intro i hi
  induction i with
  | zero =>
    cases nonempty <;> simp only [Function.iterate_zero_apply, Bool.false_eq_true, ite_false,
      ite_true, List.nodup_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, and_self,
      List.mem_singleton, List.length_nil, pow_zero, List.length_singleton, le_refl,
      List.range_succ, List.range_zero, List.nil_append, List.map_singleton, List.sum_singleton,
      true_and]
    · refine ⟨fun s => ?_, fun s => ?_, trivial⟩
      · constructor
        · rintro rfl; simp
        · rintro ⟨_, hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
      · constructor
        · rintro rfl; simp
        · rintro ⟨_, hlen, _⟩; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    · refine ⟨fun s => ?_, fun s => ?_, Nat.zero_le _⟩
      · constructor
        · rintro rfl; simp
        · rintro ⟨_, hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
      · constructor
        · intro h; simp at h
        · rintro ⟨_, h1, h0, _⟩; omega
  | succ i ih =>
    obtain ⟨hnd1, hnd2, hfront, hall, hlen2, hlen1⟩ := ih (Nat.le_of_succ_le hi)
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := (subsetStep (n, B))^[i] (if nonempty then ([], [[]]) else ([[]], [[]]))
    have hnxt_len : (nextSubsetLayer n st.2).length ≤ n ^ (i + 1) := by
      calc (nextSubsetLayer n st.2).length
          ≤ st.2.length * n := length_nextSubsetLayer_le n st.2
        _ ≤ n ^ i * n := Nat.mul_le_mul_right n hlen2
        _ = n ^ (i + 1) := (pow_succ n i).symm
    have hsum_le_B : ((List.range (i + 2)).map fun j => n ^ j).sum ≤ B := by
      calc ((List.range (i + 2)).map fun j => n ^ j).sum
          ≤ (n + 1) ^ (i + 1) := sum_pow_le_succ_pow n (i + 1)
        _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hi
        _ ≤ B := hB
    have hpow_le_sum : n ^ (i + 1) ≤ ((List.range (i + 2)).map fun j => n ^ j).sum := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    have htake_nxt : (nextSubsetLayer n st.2).take B = nextSubsetLayer n st.2 :=
      List.take_of_length_le (hnxt_len.trans (hpow_le_sum.trans hsum_le_B))
    have hall_nxt_len : (st.1 ++ nextSubsetLayer n st.2).length ≤
        ((List.range (i + 2)).map fun j => n ^ j).sum := by
      rw [List.length_append, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      omega
    have htake_all : (st.1 ++ (nextSubsetLayer n st.2).take B).take B =
        st.1 ++ nextSubsetLayer n st.2 := by
      rw [htake_nxt]
      exact List.take_of_length_le (hall_nxt_len.trans hsum_le_B)
    dsimp only [subsetStep]
    rw [htake_all, htake_nxt]
    have hfront_new : ∀ s, s ∈ nextSubsetLayer n st.2 ↔
        s.Pairwise (· < ·) ∧ s.length = i + 1 ∧ ∀ x ∈ s, x < n := by
      intro t
      rw [mem_nextSubsetLayer_iff (fun s hs => ⟨(hfront s).1 hs |>.1, (hfront s).1 hs |>.2.2⟩)]
      constructor
      · rintro ⟨s, x, hs, hxn, hlt, rfl⟩
        obtain ⟨hsp, hslen, hsbound⟩ := (hfront s).1 hs
        refine ⟨?_, by simp [hslen], fun y hy => ?_⟩
        · rw [List.pairwise_append]
          exact ⟨hsp, List.pairwise_singleton _ _, fun y hy z hz => by
            rw [List.mem_singleton.1 hz]; exact hlt y hy⟩
        · rcases List.mem_append.1 hy with h1 | h2
          · exact hsbound y h1
          · rw [List.mem_singleton.1 h2]; exact hxn
      · rintro ⟨htp, htlen, htbound⟩
        have hne : t ≠ [] := fun h => by subst h; simp at htlen
        let s := t.dropLast
        let x := t.getLast hne
        have ht_eq : s ++ [x] = t := List.dropLast_append_getLast hne
        rw [← ht_eq] at htp htlen htbound
        rw [List.pairwise_append] at htp
        have hs_mem : s ∈ st.2 := (hfront s).2 ⟨htp.1, by simp at htlen; omega,
          fun y hy => htbound y (List.mem_append_left _ hy)⟩
        exact ⟨s, x, hs_mem, htbound x (List.mem_append_right _ (List.mem_singleton_self x)),
          fun y hy => htp.2.2 y hy x (List.mem_singleton_self x), ht_eq.symm⟩
    have hnd_nxt : (nextSubsetLayer n st.2).Nodup := nodup_nextSubsetLayer hnd2
    have hnd_all : (st.1 ++ nextSubsetLayer n st.2).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd1, hnd_nxt, fun s₁ hs₁ s₂ hs₂ hEq => ?_⟩
      subst hEq
      have h1 := ((hall s₁).1 hs₁).2.2.1
      have h2 := ((hfront_new s₁).1 hs₂).2.1
      omega
    refine ⟨hnd_all, hnd_nxt, hfront_new, fun s => ?_, hnxt_len, hall_nxt_len⟩
    rw [List.mem_append, hall s, hfront_new s]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, Nat.le_succ_of_le h3, h4⟩
      · refine ⟨h1, ?_, h2.le, h3⟩
        cases nonempty <;> simp [h2]
    · rintro ⟨h1, h2, h3, h4⟩
      rcases Nat.lt_or_eq_of_le h3 with hlt | heq
      · exact Or.inl ⟨h1, h2, Nat.lt_succ_iff.1 hlt, h4⟩
      · exact Or.inr ⟨h1, heq, h4⟩

theorem enumSubsetsLE_nodup {n d B : ℕ} (hB : (n + 1) ^ d ≤ B) :
    (enumSubsetsLE n d B).Nodup :=
  (subsetStep_invariant_exact n d B false hB d le_rfl).1

theorem mem_enumSubsetsLE_iff {n d B : ℕ} (hB : (n + 1) ^ d ≤ B) {s : List ℕ} :
    s ∈ enumSubsetsLE n d B ↔ s.Pairwise (· < ·) ∧ s.length ≤ d ∧ ∀ x ∈ s, x < n := by
  simpa [enumSubsetsLE] using (subsetStep_invariant_exact n d B false hB d le_rfl).2.2.2.1 s

theorem enumNonemptySubsetsLE_nodup {n d B : ℕ} (hB : (n + 2) ^ d ≤ B) :
    (enumNonemptySubsetsLE n d B).Nodup :=
  (subsetStep_invariant_exact (n + 1) d B true hB d le_rfl).1

theorem mem_enumNonemptySubsetsLE_iff {n d B : ℕ} (hB : (n + 2) ^ d ≤ B) {s : List ℕ} :
    s ∈ enumNonemptySubsetsLE n d B ↔
      s.Pairwise (· < ·) ∧ 1 ≤ s.length ∧ s.length ≤ d ∧ ∀ x ∈ s, x < n + 1 := by
  simpa [enumNonemptySubsetsLE] using
    (subsetStep_invariant_exact (n + 1) d B true hB d le_rfl).2.2.2.1 s

/-- Convert a `Finset (Fin m)` to its canonical strictly increasing `List ℕ`. -/
@[expose] def finsetFinToList {m : ℕ} (S : Finset (Fin m)) : List ℕ :=
  (S.sort (· ≤ ·)).map Fin.val

theorem finsetFinToList_eq_map {m : ℕ} (S : Finset (Fin m)) :
    finsetFinToList S = (S.sort (· ≤ ·)).map Fin.val :=
  rfl

theorem mem_finsetFinToList {m : ℕ} {S : Finset (Fin m)} {x : ℕ} :
    x ∈ finsetFinToList S ↔ ∃ h : x < m, (⟨x, h⟩ : Fin m) ∈ S := by
  simp only [finsetFinToList, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨h, hi⟩; exact ⟨⟨x, h⟩, hi, rfl⟩

theorem pairwise_finsetFinToList {m : ℕ} (S : Finset (Fin m)) :
    (finsetFinToList S).Pairwise (· < ·) := by
  have hlt := S.pairwise_sort (· ≤ ·)
  have hnd := S.sort_nodup (· ≤ ·)
  have hstrict : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem (fun {a b} _ _ h => ?_) (hlt.and hnd)
    exact lt_of_le_of_ne h.1 h.2
  exact hstrict.map Fin.val fun _ _ h => h

theorem length_finsetFinToList {m : ℕ} (S : Finset (Fin m)) :
    (finsetFinToList S).length = S.card := by
  simp [finsetFinToList]

theorem finsetFinToList_lt {m : ℕ} (S : Finset (Fin m)) {x : ℕ} (hx : x ∈ finsetFinToList S) :
    x < m :=
  (mem_finsetFinToList.1 hx).1

theorem finsetFinToList_injective {m : ℕ} : Function.Injective (finsetFinToList (m := m)) := by
  intro S T h
  ext i
  have h1 : i.val ∈ finsetFinToList S ↔ i.val ∈ finsetFinToList T := by rw [h]
  simpa [mem_finsetFinToList] using h1

theorem finsetFinToList_union {m : ℕ} (S T : Finset (Fin m)) :
    sortedUnion (finsetFinToList S) (finsetFinToList T) = finsetFinToList (S ∪ T) := by
  refine pairwise_eq_of_mem_iff (pairwise_sortedUnion (pairwise_finsetFinToList S))
    (pairwise_finsetFinToList (S ∪ T)) fun x => ?_
  simp only [mem_sortedUnion, mem_finsetFinToList, Finset.mem_union]
  constructor
  · rintro (⟨h, hS⟩ | ⟨h, hT⟩)
    · exact ⟨h, Or.inl hS⟩
    · exact ⟨h, Or.inr hT⟩
  · rintro ⟨h, hS | hT⟩
    · exact Or.inl ⟨h, hS⟩
    · exact Or.inr ⟨h, hT⟩

/-- Convert a bounded `List ℕ` into a `Finset (Fin m)`. -/
@[expose] def listToFinsetFin (m : ℕ) (s : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => i.val ∈ s

theorem listToFinsetFin_eq_filter (m : ℕ) (s : List ℕ) :
    listToFinsetFin m s = Finset.univ.filter fun i : Fin m => i.val ∈ s :=
  rfl

theorem finsetFinToList_listToFinsetFin {m : ℕ} {s : List ℕ}
    (hp : s.Pairwise (· < ·)) (hlt : ∀ x ∈ s, x < m) :
    finsetFinToList (listToFinsetFin m s) = s := by
  refine pairwise_eq_of_mem_iff (pairwise_finsetFinToList _) hp fun x => ?_
  simp only [mem_finsetFinToList, listToFinsetFin, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hlt x hx, hx⟩⟩

theorem listToFinsetFin_finsetFinToList {m : ℕ} (S : Finset (Fin m)) :
    listToFinsetFin m (finsetFinToList S) = S := by
  ext i
  simp [listToFinsetFin, mem_finsetFinToList]

/-- Exact bijection between `Fin (enumSubsetsLE n d B).length` and `subsetsLE n d` when
`(n + 1) ^ d ≤ B`. -/
def enumSubsetsLEEquiv {n d B : ℕ} (hB : (n + 1) ^ d ≤ B) :
    Fin (enumSubsetsLE n d B).length ≃ subsetsLE n d where
  toFun i :=
    let s := (enumSubsetsLE n d B)[i.val]'i.isLt
    ⟨listToFinsetFin n s, by
      have hs := (mem_enumSubsetsLE_iff hB).1 (List.getElem_mem i.isLt)
      rw [mem_subsetsLE, ← length_finsetFinToList, finsetFinToList_listToFinsetFin hs.1 hs.2.2]
      exact hs.2.1⟩
  invFun S :=
    ⟨listIdx (enumSubsetsLE n d B) (finsetFinToList S.1),
      listIdx_lt ((mem_enumSubsetsLE_iff hB).2 ⟨pairwise_finsetFinToList S.1,
        by rw [length_finsetFinToList]; exact mem_subsetsLE.1 S.2,
        fun _ hx => finsetFinToList_lt S.1 hx⟩)⟩
  left_inv i := by
    apply Fin.ext
    have hs := (mem_enumSubsetsLE_iff hB).1 (List.getElem_mem i.isLt)
    dsimp only
    rw [finsetFinToList_listToFinsetFin hs.1 hs.2.2]
    exact listIdx_getElem_of_nodup (enumSubsetsLE_nodup hB) i.isLt
  right_inv S := by
    apply Subtype.ext
    dsimp only
    have hmem : finsetFinToList S.1 ∈ enumSubsetsLE n d B :=
      (mem_enumSubsetsLE_iff hB).2 ⟨pairwise_finsetFinToList S.1,
        by rw [length_finsetFinToList]; exact mem_subsetsLE.1 S.2,
        fun _ hx => finsetFinToList_lt S.1 hx⟩
    rw [getElem_listIdx hmem, listToFinsetFin_finsetFinToList]

theorem enumSubsetsLEEquiv_apply_val {n d B : ℕ} (hB : (n + 1) ^ d ≤ B)
    (i : Fin (enumSubsetsLE n d B).length) :
    (enumSubsetsLEEquiv hB i).1 = listToFinsetFin n ((enumSubsetsLE n d B)[i.val]'i.isLt) := by
  rfl

theorem enumSubsetsLEEquiv_symm_val {n d B : ℕ} (hB : (n + 1) ^ d ≤ B)
    (S : subsetsLE n d) :
    ((enumSubsetsLEEquiv hB).symm S).val =
      listIdx (enumSubsetsLE n d B) (finsetFinToList S.1) := by
  rfl

/-- Exact bijection between `Fin (enumNonemptySubsetsLE n d B).length` and `nonemptySubsetsLE n d`
when `(n + 2) ^ d ≤ B`. -/
def enumNonemptySubsetsLEEquiv {n d B : ℕ} (hB : (n + 2) ^ d ≤ B) :
    Fin (enumNonemptySubsetsLE n d B).length ≃ nonemptySubsetsLE n d where
  toFun i :=
    let s := (enumNonemptySubsetsLE n d B)[i.val]'i.isLt
    ⟨listToFinsetFin (n + 1) s, by
      have hs := (mem_enumNonemptySubsetsLE_iff hB).1 (List.getElem_mem i.isLt)
      rw [mem_nonemptySubsetsLE, ← length_finsetFinToList,
        finsetFinToList_listToFinsetFin hs.1 hs.2.2.2]
      exact ⟨hs.2.1, hs.2.2.1⟩⟩
  invFun S :=
    ⟨listIdx (enumNonemptySubsetsLE n d B) (finsetFinToList S.1),
      listIdx_lt ((mem_enumNonemptySubsetsLE_iff hB).2 ⟨pairwise_finsetFinToList S.1,
        by rw [length_finsetFinToList]; exact (mem_nonemptySubsetsLE.1 S.2).1,
        by rw [length_finsetFinToList]; exact (mem_nonemptySubsetsLE.1 S.2).2,
        fun _ hx => finsetFinToList_lt S.1 hx⟩)⟩
  left_inv i := by
    apply Fin.ext
    have hs := (mem_enumNonemptySubsetsLE_iff hB).1 (List.getElem_mem i.isLt)
    dsimp only
    rw [finsetFinToList_listToFinsetFin hs.1 hs.2.2.2]
    exact listIdx_getElem_of_nodup (enumNonemptySubsetsLE_nodup hB) i.isLt
  right_inv S := by
    apply Subtype.ext
    dsimp only
    have hmem : finsetFinToList S.1 ∈ enumNonemptySubsetsLE n d B :=
      (mem_enumNonemptySubsetsLE_iff hB).2 ⟨pairwise_finsetFinToList S.1,
        by rw [length_finsetFinToList]; exact (mem_nonemptySubsetsLE.1 S.2).1,
        by rw [length_finsetFinToList]; exact (mem_nonemptySubsetsLE.1 S.2).2,
        fun _ hx => finsetFinToList_lt S.1 hx⟩
    rw [getElem_listIdx hmem, listToFinsetFin_finsetFinToList]

theorem enumNonemptySubsetsLEEquiv_apply_val {n d B : ℕ} (hB : (n + 2) ^ d ≤ B)
    (i : Fin (enumNonemptySubsetsLE n d B).length) :
    (enumNonemptySubsetsLEEquiv hB i).1 =
      listToFinsetFin (n + 1) ((enumNonemptySubsetsLE n d B)[i.val]'i.isLt) := by
  rfl

theorem enumNonemptySubsetsLEEquiv_symm_val {n d B : ℕ} (hB : (n + 2) ^ d ≤ B)
    (S : nonemptySubsetsLE n d) :
    ((enumNonemptySubsetsLEEquiv hB).symm S).val =
      listIdx (enumNonemptySubsetsLE n d B) (finsetFinToList S.1) := by
  rfl

/-! ### 4. Polynomial-time computability of `enumSubsetsLE` and `enumNonemptySubsetsLE` -/

private theorem subsetStep_size_invariant (n B : ℕ) (init : List (List ℕ) × List (List ℕ))
    (hinit : (∀ s ∈ init.1, s.length = 0 ∧ ∀ x ∈ s, x < n) ∧
      (∀ s ∈ init.2, s.length = 0 ∧ ∀ x ∈ s, x < n) ∧
      init.1.length ≤ B + 1 ∧ init.2.length ≤ B + 1) :
    ∀ i : ℕ,
      let st := (subsetStep (n, B))^[i] init
      (∀ s ∈ st.1, s.length ≤ i ∧ ∀ x ∈ s, x < n) ∧
      (∀ s ∈ st.2, s.length ≤ i ∧ ∀ x ∈ s, x < n) ∧
      st.1.length ≤ B + 1 ∧ st.2.length ≤ B + 1 := by
  intro i
  induction i with
  | zero =>
    simpa only [Function.iterate_zero_apply, Nat.le_zero] using hinit
  | succ i ih =>
    obtain ⟨h1, h2, hl1, hl2⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := (subsetStep (n, B))^[i] init
    have hnxt : ∀ s ∈ (nextSubsetLayer n st.2).take B, s.length ≤ i + 1 ∧ ∀ x ∈ s, x < n := by
      intro s hs
      have hmem := List.mem_of_mem_take hs
      simp only [nextSubsetLayer, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨u, hu, k, hk, rfl⟩
      obtain ⟨hulen, hubd⟩ := h2 u hu
      refine ⟨by simp; omega, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy1 | hy2
      · exact hubd y hy1
      · rw [List.mem_singleton.1 hy2]; omega
    refine ⟨fun s hs => ?_, hnxt, ?_, ?_⟩
    · have hmem := List.mem_of_mem_take hs
      rcases List.mem_append.1 hmem with hs1 | hs2
      · exact ⟨(h1 s hs1).1.trans (Nat.le_succ i), (h1 s hs1).2⟩
      · exact hnxt s hs2
    · exact (List.length_take_le B _).trans (Nat.le_succ B)
    · exact (List.length_take_le B _).trans (Nat.le_succ B)

private theorem computableInPolyTime_subsetStep :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List (List ℕ)) => subsetStep q.1 q.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encUnary)) (encList (encList encUnary))))
      (encPair (encList (encList encUnary)) (encList (encList encUnary))) := by
  let encS := encList encUnary
  let encLS := encList encS
  let encP := encPair encUnary encLS
  let encPS := encPair encP encS
  let encPSK := encPair encPS encUnary
  let encQ := encPair (encPair encUnary encUnary) (encPair encLS encLS)
  have hstart : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ =>
        if p.2.isEmpty then 0 else p.2.reverse.headD 0 + 1) encPS encUnary := by
    have hs : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ => p.2) encPS encS :=
      ComputableInPolyTime.snd encP encS
    have hemp := (ComputableInPolyTime.listIsEmpty' encUnary).comp hs
    have hrev := (ComputableInPolyTime.listReverse encUnary).comp hs
    have hhd := (ComputableInPolyTime.headD (encA := encUnary) (encL := encS) 0).comp hrev
    have hsucc := ComputableInPolyTime.unary_add' hhd (.const 1)
    exact hemp.ite' (.const 0) hsucc
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ =>
        List.range (p.1.1 - (if p.2.isEmpty then 0 else p.2.reverse.headD 0 + 1)))
      encPS encS := by
    have hn : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ => p.1.1)
        encPS encUnary :=
      (ComputableInPolyTime.fst encUnary encLS).comp (ComputableInPolyTime.fst encP encS)
    exact ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_sub' hn hstart)
  have hext : ComputableInPolyTime
      (fun r : ((ℕ × List (List ℕ)) × List ℕ) × ℕ =>
        r.1.2 ++ [(if r.1.2.isEmpty then 0 else r.1.2.reverse.headD 0 + 1) + r.2])
      encPSK encS := by
    have hs : ComputableInPolyTime (fun r : ((ℕ × List (List ℕ)) × List ℕ) × ℕ => r.1.2)
        encPSK encS :=
      (ComputableInPolyTime.snd encP encS).comp (ComputableInPolyTime.fst encPS encUnary)
    have hst := hstart.comp (ComputableInPolyTime.fst encPS encUnary)
    have hk : ComputableInPolyTime (fun r : ((ℕ × List (List ℕ)) × List ℕ) × ℕ => r.2)
        encPSK encUnary :=
      ComputableInPolyTime.snd encPS encUnary
    have hval := ComputableInPolyTime.unary_add' hst hk
    have hsing := ComputableInPolyTime.cons' hval (.const [])
    exact (ComputableInPolyTime.listAppend encUnary).comp (hs.prod hsing)
  have hnext : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) => nextSubsetLayer q.1 q.2) encP encLS := by
    unfold nextSubsetLayer
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd encUnary encLS)
      (ComputableInPolyTime.mapWithInput hrange hext)
  unfold subsetStep
  have hq11 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List (List ℕ)) => q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hq12 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List (List ℕ)) => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hq21 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List (List ℕ)) => q.2.1) encQ encLS :=
    (ComputableInPolyTime.fst encLS encLS).comp (ComputableInPolyTime.snd _ _)
  have hq22 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List (List ℕ)) => q.2.2) encQ encLS :=
    (ComputableInPolyTime.snd encLS encLS).comp (ComputableInPolyTime.snd _ _)
  have hnxt : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        (nextSubsetLayer q.1.1 q.2.2).take q.1.2) encQ encLS :=
    ComputableInPolyTime.listTakeWithInput (hnext.comp (hq11.prod hq22)) hq12
  have hall := ComputableInPolyTime.listTakeWithInput
    ((ComputableInPolyTime.listAppend encS).comp (hq21.prod hnxt)) hq12
  exact hall.prod hnxt

private theorem computableInPolyTime_enum_aux (nonempty : Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        ((subsetStep (p.1.1, p.2))^[p.1.2] (if nonempty then ([], [[]]) else ([[]], [[]]))).1)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encSt := encPair (encList (encList encUnary)) (encList (encList encUnary))
  let init0 : List (List ℕ) × List (List ℕ) := if nonempty then ([], [[]]) else ([[]], [[]])
  let bound : (ℕ × ℕ) × ℕ → ℕ := fun p =>
    3 * ((p.2 + 1) * (2 * (p.1.2 * (2 * p.1.1 + 1)) + 1)) + 1
  have hbound : PolyBounded (fun p : (ℕ × ℕ) × ℕ => (encIn p).length) bound :=
    ComputableInPolyTime.polyBounded (by dsimp [bound]; fun_prop)
  have hiter := ComputableInPolyTime.iterateWith (encIn := encIn) (encState := encSt)
    (encPar := encPair encUnary encUnary)
    (par := fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2))
    (count := fun p : (ℕ × ℕ) × ℕ => p.1.2)
    (init := fun _ => init0)
    (step := subsetStep)
    (by fun_prop) (by fun_prop) (.const init0)
    computableInPolyTime_subsetStep hbound (fun p i hi => by
      have hinit :
          (∀ s ∈ init0.1, s.length = 0 ∧ ∀ x ∈ s, x < p.1.1) ∧
          (∀ s ∈ init0.2, s.length = 0 ∧ ∀ x ∈ s, x < p.1.1) ∧
          init0.1.length ≤ p.2 + 1 ∧ init0.2.length ≤ p.2 + 1 := by
        dsimp only [init0]; cases nonempty <;> simp
      obtain ⟨h1, h2, hl1, hl2⟩ := subsetStep_size_invariant p.1.1 p.2 init0 hinit i
      have hlist_bd : ∀ l : List (List ℕ), (∀ s ∈ l, s.length ≤ i ∧ ∀ x ∈ s, x < p.1.1) →
          l.length ≤ p.2 + 1 →
          (encList (encList encUnary) l).length ≤
            (p.2 + 1) * (2 * (p.1.2 * (2 * p.1.1 + 1)) + 1) := by
        intro l hl hllen
        refine (length_encList_le (encList encUnary) l (b := p.1.2 * (2 * p.1.1 + 1)) ?_).trans
          (Nat.mul_le_mul_right _ hllen)
        intro s hs
        obtain ⟨hslen, hsx⟩ := hl s hs
        refine (length_encList_le encUnary s (b := p.1.1) ?_).trans
          (Nat.mul_le_mul_right _ (hslen.trans hi))
        intro x hx
        simp only [encUnary_apply, List.length_replicate]
        exact (hsx x hx).le
      rw [length_encPair]
      have hb1 := hlist_bd _ h1 hl1
      have hb2 := hlist_bd _ h2 hl2
      dsimp only [bound]
      omega)
  exact hiter.fst'

theorem computableInPolyTime_enumSubsetsLE :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => enumSubsetsLE p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) :=
  computableInPolyTime_enum_aux false

theorem computableInPolyTime_enumNonemptySubsetsLE :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => enumNonemptySubsetsLE p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  have h := (computableInPolyTime_enum_aux true).comp
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((p.1.1 + 1, p.1.2), p.2))
      (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encPair encUnary encUnary) encUnary))
  exact h

/-! ### 5. Zero-padding square matrices and preserving matrix rank -/

/-- Zero-pad an `N₀ × N₀` matrix to an `N × N` matrix (`N₀ ≤ N`). -/
@[expose] def padMatrix {K : Type*} [Zero K] {N₀ N : ℕ} (_h : N₀ ≤ N)
    (B : Matrix (Fin N₀) (Fin N₀) K) : Matrix (Fin N) (Fin N) K :=
  fun i j => if hi : i.val < N₀ then if hj : j.val < N₀ then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

theorem padMatrix_apply {K : Type*} [Zero K] {N₀ N : ℕ} (h : N₀ ≤ N)
    (B : Matrix (Fin N₀) (Fin N₀) K) (i j : Fin N) :
    padMatrix h B i j =
      if hi : i.val < N₀ then if hj : j.val < N₀ then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 :=
  rfl

/-- Extract the top-left `N₀ × N₀` block of an `N × N` matrix (`N₀ ≤ N`). -/
@[expose] def unpadMatrix {K : Type*} {N₀ N : ℕ} (h : N₀ ≤ N)
    (A : Matrix (Fin N) (Fin N) K) : Matrix (Fin N₀) (Fin N₀) K :=
  fun i j => A (Fin.castLE h i) (Fin.castLE h j)

theorem unpadMatrix_apply {K : Type*} {N₀ N : ℕ} (h : N₀ ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (i j : Fin N₀) :
    unpadMatrix h A i j = A (Fin.castLE h i) (Fin.castLE h j) :=
  rfl

theorem unpadMatrix_padMatrix {K : Type*} [Zero K] {N₀ N : ℕ} (h : N₀ ≤ N)
    (B : Matrix (Fin N₀) (Fin N₀) K) : unpadMatrix h (padMatrix h B) = B := by
  ext i j
  simp [unpadMatrix, padMatrix, i.isLt, j.isLt]

theorem padMatrix_unpadMatrix {K : Type*} [Zero K] {N₀ N : ℕ} (h : N₀ ≤ N)
    {A : Matrix (Fin N) (Fin N) K}
    (hzero : ∀ i j : Fin N, (N₀ ≤ i.val ∨ N₀ ≤ j.val) → A i j = 0) :
    padMatrix h (unpadMatrix h A) = A := by
  ext i j
  dsimp only [padMatrix, unpadMatrix]
  split_ifs with hi hj
  · rfl
  · exact (hzero i j (Or.inr (Nat.not_lt.1 hj))).symm
  · exact (hzero i j (Or.inl (Nat.not_lt.1 hi))).symm

theorem padMatrix_eq_zero_iff {K : Type*} [Zero K] {N₀ N : ℕ} (h : N₀ ≤ N)
    (B : Matrix (Fin N₀) (Fin N₀) K) : padMatrix h B = 0 ↔ B = 0 := by
  constructor
  · intro h0
    rw [← unpadMatrix_padMatrix h B, h0]
    ext i j; rfl
  · rintro rfl
    ext i j; simp [padMatrix]

theorem rank_padMatrix {K : Type*} [Field K] {N₀ N : ℕ} (h : N₀ ≤ N)
    (B : Matrix (Fin N₀) (Fin N₀) K) : (padMatrix h B).rank = B.rank := by
  let P : Matrix (Fin N) (Fin N₀) K := fun i j => if i.val = j.val then 1 else 0
  let Q : Matrix (Fin N₀) (Fin N) K := fun i j => if i.val = j.val then 1 else 0
  have hPBQ : P * B * Q = padMatrix h B := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [P, Q, padMatrix]
    by_cases hi : i.val < N₀
    · rw [dite_eq_left hi]
      have h1 : ∀ k : Fin N₀, (∑ l : Fin N₀, (if i.val = l.val then (1 : K) else 0) * B l k) =
          B ⟨i.val, hi⟩ k := by
        intro k
        rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin N₀)]
        · simp
        · intro l _ hl
          have hne : i.val ≠ l.val := fun e => hl (Fin.ext e.symm)
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      simp_rw [h1]
      by_cases hj : j.val < N₀
      · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j.val, hj⟩ : Fin N₀)]
        · simp
        · intro k _ hk
          have hne : k.val ≠ j.val := fun e => hk (Fin.ext e)
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · rw [dite_eq_right hj]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : k.val ≠ j.val := by omega
        simp [hne]
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz : (∑ l : Fin N₀, (if i.val = l.val then (1 : K) else 0) * B l k) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hne : i.val ≠ l.val := by omega
        simp [hne]
      rw [hz, zero_mul]
  have hQP : Q * padMatrix h B * P = B := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [P, Q, padMatrix]
    have h1 : ∀ k : Fin N,
        (∑ l : Fin N, (if i.val = l.val then (1 : K) else 0) *
          (if hl : l.val < N₀ then if hk : k.val < N₀ then B ⟨l.val, hl⟩ ⟨k.val, hk⟩ else 0
            else 0)) =
        if hk : k.val < N₀ then B i ⟨k.val, hk⟩ else 0 := by
      intro k
      rw [Finset.sum_eq_single (Fin.castLE h i)]
      · simp [i.isLt]
      · intro l _ hl
        have hne : i.val ≠ l.val := fun e => hl (Fin.ext e.symm)
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    simp_rw [h1]
    rw [Finset.sum_eq_single (Fin.castLE h j)]
    · simp [j.isLt]
    · intro k _ hk
      have hne : k.val ≠ j.val := fun e => hk (Fin.ext e)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  apply le_antisymm
  · rw [← hPBQ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [← hQP]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Reindexing rows and columns of a square matrix by an equivalence preserves rank. -/
theorem rank_reindex_eq {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α K) : (Matrix.reindex e e M).rank = M.rank := by
  apply le_antisymm
  · exact Matrix.rank_submatrix_le M e.symm e.symm
  · have h := Matrix.rank_submatrix_le (Matrix.reindex e e M) e e
    rw [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
      Matrix.submatrix_id_id] at h
    exact h

/-- Linear constraints forcing all entries `(i, j)` with `N₀ ≤ i ∨ N₀ ≤ j` in an `N × N` matrix
to equal `0`. -/
@[expose] def padConstraints (K : Type*) [One K] (N₀ N : ℕ) : List (List (ℕ × ℕ × K)) :=
  (List.range N).flatMap fun i =>
    ((List.range N).filter fun j => decide (N₀ ≤ i) || decide (N₀ ≤ j)).map fun j =>
      [(i, j, (1 : K))]

theorem evalConstraint_padConstraints_iff {K : Type*} [Semiring K] {N₀ N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) :
    (∀ c ∈ padConstraints K N₀ N, MatrixSubspaceInstance.evalConstraint N c A = 0) ↔
      ∀ i j : Fin N, (N₀ ≤ i.val ∨ N₀ ≤ j.val) → A i j = 0 := by
  simp only [padConstraints, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h i j hij
    have hc := h [(i.val, j.val, 1)] ⟨i.val, i.isLt, j.val, ⟨j.isLt, hij⟩, rfl⟩
    simpa [MatrixSubspaceInstance.evalConstraint_eq_sum, i.isLt, j.isLt] using hc
  · rintro h c ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
    simpa [MatrixSubspaceInstance.evalConstraint_eq_sum, hi, hj] using h ⟨i, hi⟩ ⟨j, hj⟩ hij

theorem computableInPolyTime_padConstraints (K : Type) [Field K] [Fintype K] :
    ComputableInPolyTime (fun p : ℕ × ℕ => padConstraints K p.1 p.2)
      (encPair encUnary encUnary)
      (encList (encList (encPair encNat (encPair encNat (encFinField K))))) := by
  unfold padConstraints
  have h1 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ × ℕ => (1 : K))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) (encFinField K) :=
    .const (1 : K)
  have hEntry : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => [(q.1.2, q.2, (1 : K))])
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList (encPair encNat (encPair encNat (encFinField K)))) := by
    have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat := by fun_prop
    have hj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat := by fun_prop
    exact ComputableInPolyTime.cons' (hi.prod (hj.prod (.const (1 : K)))) (.const [])
  have hRow : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        ((List.range q.1.2).filter fun j => decide (q.1.1 ≤ q.2) || decide (q.1.1 ≤ j)).map
          fun j => [(q.2, j, (1 : K))])
      (encPair (encPair encUnary encUnary) encUnary)
      (encList (encList (encPair encNat (encPair encNat (encFinField K))))) := by
    refine ComputableInPolyTime.mapWithInput ?_ hEntry
    refine ComputableInPolyTime.filterWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.flatMapWithInput (by fun_prop) hRow

end Papers.arxiv_2605_11545
