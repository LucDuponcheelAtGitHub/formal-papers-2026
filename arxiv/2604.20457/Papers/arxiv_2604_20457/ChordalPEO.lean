module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Card
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Polynomial-Time Chordal Recognition and Simplicial Elimination

This module implements and verifies polynomial-time list-update primitives and simplicial-vertex
elimination (`findRevPEO`) on concrete Boolean adjacency matrices `adj : List (List Bool)`
(encoded by `encList encBits`).

## Main definitions

* `bitsSet`, `listSet`: total index-update operations on `List Bool` and `List α`.
* `adjEntry`, `IsValidAdjMatrix`, `graphOfAdj`: adjacency-matrix graph representation.
* `isSimplicialIn`, `peoStep`, `findRevPEO`, `IsRevPEO`: polynomial-time simplicial elimination.

## Main results

* `computableInPolyTime_bitsSet`, `computableInPolyTime_listSet`, `computableInPolyTime_adjEntry`.
* `findRevPEO_spec`: a valid adjacency matrix defines a chordal graph if and only if
  `(findRevPEO adj).length = adj.length`, in which case `findRevPEO adj` is a valid reversed
  perfect elimination ordering.
* `computableInPolyTime_findRevPEO`: polynomial-time computability of `findRevPEO`.
-/

public section

namespace Papers.arxiv_2604_20457

open SimpleGraph Turing.MultiTapeTM

section ListAndGraphPrimitives

/-- Update position `i` of a bit list `l` to `v` (no-op if `i ≥ l.length`). -/
def bitsSet (l : List Bool) (i : ℕ) (v : Bool) : List Bool :=
  if i < l.length then l.take i ++ v :: l.drop (i + 1) else l

/-- Update position `i` of a list `l` to `v` (no-op if `i ≥ l.length`). -/
def listSet {α : Type} (l : List α) (i : ℕ) (v : α) : List α :=
  if i < l.length then l.take i ++ v :: l.drop (i + 1) else l

theorem bitsSet_length (l : List Bool) (i : ℕ) (v : Bool) :
    (bitsSet l i v).length = l.length := by
  unfold bitsSet
  split_ifs with h
  · simp; omega
  · rfl

theorem listSet_length {α : Type} (l : List α) (i : ℕ) (v : α) :
    (listSet l i v).length = l.length := by
  unfold listSet
  split_ifs with h
  · simp; omega
  · rfl

theorem bitsSet_getD (l : List Bool) (i j : ℕ) (v d : Bool) :
    (bitsSet l i v).getD j d = if j = i ∧ i < l.length then v else l.getD j d := by
  unfold bitsSet
  split_ifs with h1 h2 h2
  · rcases h2 with ⟨rfl, _⟩
    have hlen : (l.take j).length = j := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · simp only [List.getD_eq_getElem?_getD]
    have hji : j ≠ i := fun heq ↦ h2 ⟨heq, h1⟩
    have hlen : (l.take i).length = i := by simp; omega
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    · rw [List.getElem?_append_right (by omega), hlen]
      have hsub : j - i = (j - (i + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ, List.getElem?_drop,
        Nat.add_comm (i + 1), Nat.sub_add_cancel (by omega)]
  · exact (h1 h2.2).elim
  · rfl

theorem listSet_getD {α : Type} (l : List α) (i j : ℕ) (v d : α) :
    (listSet l i v).getD j d = if j = i ∧ i < l.length then v else l.getD j d := by
  unfold listSet
  split_ifs with h1 h2 h2
  · rcases h2 with ⟨rfl, _⟩
    have hlen : (l.take j).length = j := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · simp only [List.getD_eq_getElem?_getD]
    have hji : j ≠ i := fun heq ↦ h2 ⟨heq, h1⟩
    have hlen : (l.take i).length = i := by simp; omega
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    · rw [List.getElem?_append_right (by omega), hlen]
      have hsub : j - i = (j - (i + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ, List.getElem?_drop,
        Nat.add_comm (i + 1), Nat.sub_add_cancel (by omega)]
  · exact (h1 h2.2).elim
  · rfl

theorem computableInPolyTime_bitsSet :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × Bool ↦ bitsSet p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) encBool) encBits := by
  unfold bitsSet
  have h1 : ComputableInPolyTime (fun p : (List Bool × ℕ) × Bool ↦ p.1.1)
      (encPair (encPair encBits encUnary) encBool) encBits := by polytime
  have h2 : ComputableInPolyTime (fun p : (List Bool × ℕ) × Bool ↦ p.1.2)
      (encPair (encPair encBits encUnary) encBool) encUnary := by polytime
  have h3 : ComputableInPolyTime (fun p : (List Bool × ℕ) × Bool ↦ p.2)
      (encPair (encPair encBits encUnary) encBool) encBool := by polytime
  have hcond : ComputableInPolyTime (fun p : (List Bool × ℕ) × Bool ↦ decide (p.1.2 < p.1.1.length))
      (encPair (encPair encBits encUnary) encBool) encBool :=
    ComputableInPolyTime.unary_lt' h2 (ComputableInPolyTime.length_bits.comp h1)
  have htake := ComputableInPolyTime.bitsTakeWithInput h1 h2
  have hdrop := ComputableInPolyTime.bitsDropWithInput h1
    (ComputableInPolyTime.unary_succ.comp h2)
  have hcons := ComputableInPolyTime.bitsCons h3 hdrop
  exact ComputableInPolyTime.ite_decide hcond (ComputableInPolyTime.bitsAppend htake hcons) h1

theorem computableInPolyTime_listSet {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (List α × ℕ) × α ↦ listSet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encA) encUnary) encA) (encList encA) := by
  unfold listSet
  have h1 : ComputableInPolyTime (fun p : (List α × ℕ) × α ↦ p.1.1)
      (encPair (encPair (encList encA) encUnary) encA) (encList encA) := by polytime
  have h2 : ComputableInPolyTime (fun p : (List α × ℕ) × α ↦ p.1.2)
      (encPair (encPair (encList encA) encUnary) encA) encUnary := by polytime
  have h3 : ComputableInPolyTime (fun p : (List α × ℕ) × α ↦ p.2)
      (encPair (encPair (encList encA) encUnary) encA) encA := by polytime
  have hcond : ComputableInPolyTime (fun p : (List α × ℕ) × α ↦ decide (p.1.2 < p.1.1.length))
      (encPair (encPair (encList encA) encUnary) encA) encBool :=
    ComputableInPolyTime.unary_lt' h2 ((ComputableInPolyTime.length_list encA).comp h1)
  have htake := ComputableInPolyTime.listTakeWithInput h1 h2
  have hdrop := ComputableInPolyTime.listDropWithInput h1
    (ComputableInPolyTime.unary_succ.comp h2)
  have hcons := ComputableInPolyTime.cons' h3 hdrop
  exact ComputableInPolyTime.ite_decide hcond (ComputableInPolyTime.listAppend' htake hcons) h1

/-- Entry `(u, v)` of a Boolean adjacency matrix (defaults to `false` out of bounds). -/
def adjEntry (adj : List (List Bool)) (u v : ℕ) : Bool :=
  (adj.getD u []).getD v false

theorem adjEntry_eq (adj : List (List Bool)) (u v : ℕ) :
    adjEntry adj u v = (adj.getD u []).getD v false := by
  rfl

theorem computableInPolyTime_adjEntry :
    ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ adjEntry p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) encUnary) encUnary) encBool := by
  unfold adjEntry
  have hadj : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair (encList encBits) encUnary) encUnary) (encList encBits) := by polytime
  have hu : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair (encList encBits) encUnary) encUnary) encUnary := by polytime
  have hv : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.2)
      (encPair (encPair (encList encBits) encUnary) encUnary) encUnary := by polytime
  exact ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hadj hu []) hv false

/-- Predicate asserting that `adj` is a square, irreflexive, symmetric Boolean adjacency matrix. -/
def IsValidAdjMatrix (adj : List (List Bool)) : Prop :=
  (∀ row ∈ adj, row.length = adj.length) ∧
  (∀ u < adj.length, adjEntry adj u u = false) ∧
  (∀ u < adj.length, ∀ v < adj.length, adjEntry adj u v = adjEntry adj v u)

theorem isValidAdjMatrix_iff (adj : List (List Bool)) :
    IsValidAdjMatrix adj ↔
      (∀ row ∈ adj, row.length = adj.length) ∧
      (∀ u < adj.length, adjEntry adj u u = false) ∧
      (∀ u < adj.length, ∀ v < adj.length, adjEntry adj u v = adjEntry adj v u) := by
  rfl

/-- Simple graph on `Fin adj.length` represented by an adjacency matrix `adj`. -/
def graphOfAdj (adj : List (List Bool)) : SimpleGraph (Fin adj.length) where
  Adj u v := u ≠ v ∧ adjEntry adj u.1 v.1 = true ∧ adjEntry adj v.1 u.1 = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem graphOfAdj_adj_iff {adj : List (List Bool)} (hvalid : IsValidAdjMatrix adj)
    {u v : Fin adj.length} :
    (graphOfAdj adj).Adj u v ↔ adjEntry adj u.1 v.1 = true := by
  constructor
  · exact fun h ↦ h.2.1
  · intro h
    refine ⟨?_, h, ?_⟩
    · rintro rfl
      have h0 := hvalid.2.1 u.1 u.2
      rw [h] at h0
      exact Bool.false_ne_true h0.symm
    · rw [hvalid.2.2 v.1 v.2 u.1 u.2]; exact h

end ListAndGraphPrimitives

section ChordalRecognitionPEO

/-- Tests whether vertex `v` is alive in `alive` and simplicial in the induced subgraph of `adj`
on `alive`. -/
def isSimplicialIn (adj : List (List Bool)) (alive : List Bool) (v : ℕ) : Bool :=
  alive.getD v false &&
    (List.range adj.length).all fun u ↦
      !(alive.getD u false && adjEntry adj v u) ||
      (List.range adj.length).all fun w ↦
        !(alive.getD w false && adjEntry adj v w && !(u == w)) || adjEntry adj u w

theorem isSimplicialIn_iff {adj : List (List Bool)} (hvalid : IsValidAdjMatrix adj)
    {alive : List Bool} {v : Fin adj.length} :
    isSimplicialIn adj alive v.1 = true ↔
      alive.getD v.1 false = true ∧
      ∀ u w : Fin adj.length,
        alive.getD u.1 false = true → alive.getD w.1 false = true →
        (graphOfAdj adj).Adj v u → (graphOfAdj adj).Adj v w → u ≠ w →
        (graphOfAdj adj).Adj u w := by
  simp only [isSimplicialIn, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    beq_iff_eq]
  constructor
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun u w hu hw hvu hvw huw ↦ ?_⟩
    have h1 := hall u.1 u.2
    have hvu' : adjEntry adj v.1 u.1 = true := (graphOfAdj_adj_iff hvalid).mp hvu
    have hvw' : adjEntry adj v.1 w.1 = true := (graphOfAdj_adj_iff hvalid).mp hvw
    rcases h1 with (huF | hvuF) | hall2
    · exact (Bool.false_ne_true (huF.symm.trans hu)).elim
    · exact (Bool.false_ne_true (hvuF.symm.trans hvu')).elim
    · rcases hall2 w.1 w.2 with ((hwF | hvwF) | heq) | huw'
      · exact (Bool.false_ne_true (hwF.symm.trans hw)).elim
      · exact (Bool.false_ne_true (hvwF.symm.trans hvw')).elim
      · exact (huw (Fin.ext heq)).elim
      · exact (graphOfAdj_adj_iff hvalid).mpr huw'
  · rintro ⟨hv, hsimp⟩
    refine ⟨hv, fun u hu ↦ ?_⟩
    by_cases hau : alive.getD u false = true ∧ adjEntry adj v.1 u = true
    · right
      intro w hw
      by_cases haw : alive.getD w false = true ∧ adjEntry adj v.1 w = true ∧ u ≠ w
      · right
        exact (graphOfAdj_adj_iff hvalid).mp (hsimp ⟨u, hu⟩ ⟨w, hw⟩ hau.1 haw.1
          ((graphOfAdj_adj_iff hvalid).mpr hau.2) ((graphOfAdj_adj_iff hvalid).mpr haw.2.1)
          (fun h ↦ haw.2.2 (congrArg Fin.val h)))
      · left
        by_cases h1 : alive.getD w false = true
        · by_cases h2 : adjEntry adj v.1 w = true
          · right; by_contra hne; exact haw ⟨h1, h2, hne⟩
          · left; right; exact Bool.eq_false_iff.mpr h2
        · left; left; exact Bool.eq_false_iff.mpr h1
    · left
      by_cases h1 : alive.getD u false = true
      · right; exact Bool.eq_false_iff.mpr fun h2 ↦ hau ⟨h1, h2⟩
      · left; exact Bool.eq_false_iff.mpr h1

/-- One elimination step: find the smallest simplicial vertex in `alive`, remove it from `alive`,
and prepend it to `rpeo`. -/
def peoStep (adj : List (List Bool)) (st : List Bool × List ℕ) : List Bool × List ℕ :=
  ((List.range adj.length).find? (isSimplicialIn adj st.1)).elim st
    fun v ↦ (bitsSet st.1 v false, v :: st.2)

/-- Compute a reversed perfect elimination ordering by iterating `peoStep` `adj.length` times. -/
def findRevPEO (adj : List (List Bool)) : List ℕ :=
  ((peoStep adj)^[adj.length] (List.replicate adj.length true, [])).2

/-- Specification of a valid reversed perfect elimination ordering `rpeo` for `adj`. -/
structure IsRevPEO (adj : List (List Bool)) (rpeo : List ℕ) : Prop where
  length_eq : rpeo.length = adj.length
  nodup : rpeo.Nodup
  lt_len : ∀ x ∈ rpeo, x < adj.length
  clique : ∀ (c a b : ℕ) (hc : c < rpeo.length) (ha : a < c) (hb : b < c), a ≠ b →
    adjEntry adj rpeo[c] rpeo[a] = true →
    adjEntry adj rpeo[c] rpeo[b] = true →
    adjEntry adj rpeo[a] rpeo[b] = true

/-- Prefix invariant maintained by `peoStep`. -/
private def PeoInv (adj : List (List Bool)) (st : List Bool × List ℕ) : Prop :=
  st.1.length = adj.length ∧
  st.2.Nodup ∧
  (∀ x ∈ st.2, x < adj.length) ∧
  (∀ u < adj.length, st.1.getD u false = true ↔ u ∉ st.2) ∧
  (∀ v ∈ st.2, ∀ u w : ℕ, u < adj.length → w < adj.length → u ≠ w →
    (st.1.getD u false = true ∨ ∃ i j, ∃ hi : i < st.2.length, ∃ hj : j < st.2.length,
      st.2[i] = u ∧ st.2[j] = v ∧ i < j) →
    (st.1.getD w false = true ∨ ∃ i j, ∃ hi : i < st.2.length, ∃ hj : j < st.2.length,
      st.2[i] = w ∧ st.2[j] = v ∧ i < j) →
    adjEntry adj v u = true → adjEntry adj v w = true → adjEntry adj u w = true)

private lemma peoInv_init (adj : List (List Bool)) :
    PeoInv adj (List.replicate adj.length true, []) := by
  refine ⟨by simp, List.nodup_nil, by simp, fun u hu ↦ ?_, by simp⟩
  simp [List.getD_eq_getElem?_getD, hu]

private lemma peoInv_step {adj : List (List Bool)} (hvalid : IsValidAdjMatrix adj)
    {st : List Bool × List ℕ} (hinv : PeoInv adj st) :
    PeoInv adj (peoStep adj st) ∧ (peoStep adj st).2.length ≤ st.2.length + 1 := by
  rcases hinv with ⟨hlen, hnod, hlt, halive, hsimp⟩
  unfold peoStep
  cases hfind : (List.range adj.length).find? (isSimplicialIn adj st.1) with
  | none =>
    simp only [Option.elim_none]
    exact ⟨⟨hlen, hnod, hlt, halive, hsimp⟩, Nat.le_succ _⟩
  | some v =>
    simp only [Option.elim_some]
    have hv_mem := List.mem_of_find?_eq_some hfind
    have hv_lt : v < adj.length := List.mem_range.mp hv_mem
    have hv_simp := List.find?_some hfind
    obtain ⟨hv_alive, hv_cl⟩ := (isSimplicialIn_iff hvalid (v := ⟨v, hv_lt⟩)).mp hv_simp
    have hv_notMem : v ∉ st.2 := (halive v hv_lt).mp hv_alive
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl⟩
    · simp [bitsSet_length, hlen]
    · exact List.nodup_cons.mpr ⟨hv_notMem, hnod⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact hv_lt
      · exact hlt x hx2
    · intro u hu
      rw [bitsSet_getD, hlen]
      simp only [List.mem_cons, not_or]
      by_cases huv : u = v
      · subst huv; simp [hv_lt]
      · simp only [huv, false_and, ↓reduceIte, not_false_eq_true, true_and, halive u hu]
    · intro x hx u w hu hw huw hux hwx hxu hxw
      rcases List.mem_cons.mp hx with rfl | hx2
      · have hu_alive : st.1.getD u false = true := by
          rcases hux with h1 | ⟨i, j, hi, hj, hiu, hjv, hij⟩
          · rw [bitsSet_getD, hlen] at h1
            split_ifs at h1
            exact h1
          · have hj0 : j = 0 := by
              by_contra hne
              cases j with
              | zero => exact hne rfl
              | succ j' =>
                simp only [List.getElem_cons_succ] at hjv
                exact hv_notMem (hjv ▸ List.getElem_mem _)
            omega
        have hw_alive : st.1.getD w false = true := by
          rcases hwx with h1 | ⟨i, j, hi, hj, hiw, hjv, hij⟩
          · rw [bitsSet_getD, hlen] at h1
            split_ifs at h1
            exact h1
          · have hj0 : j = 0 := by
              by_contra hne
              cases j with
              | zero => exact hne rfl
              | succ j' =>
                simp only [List.getElem_cons_succ] at hjv
                exact hv_notMem (hjv ▸ List.getElem_mem _)
            omega
        exact (graphOfAdj_adj_iff hvalid).mp (hv_cl ⟨u, hu⟩ ⟨w, hw⟩ hu_alive hw_alive
          ((graphOfAdj_adj_iff hvalid).mpr hxu) ((graphOfAdj_adj_iff hvalid).mpr hxw)
          (fun h ↦ huw (congrArg Fin.val h)))
      · have hlift : ∀ z < adj.length,
            ((bitsSet st.1 v false).getD z false = true ∨
              ∃ i j, ∃ hi : i < (v :: st.2).length, ∃ hj : j < (v :: st.2).length,
                (v :: st.2)[i] = z ∧ (v :: st.2)[j] = x ∧ i < j) →
            (st.1.getD z false = true ∨
              ∃ i j, ∃ hi : i < st.2.length, ∃ hj : j < st.2.length,
                st.2[i] = z ∧ st.2[j] = x ∧ i < j) := by
          intro z hz hcond
          rcases hcond with h1 | ⟨i, j, hi, hj, hiz, hjx, hij⟩
          · left
            rw [bitsSet_getD, hlen] at h1
            split_ifs at h1
            exact h1
          · cases i with
            | zero =>
              simp only [List.getElem_cons_zero] at hiz
              exact .inl (hiz ▸ hv_alive)
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hiz hjx
                exact .inr ⟨i', j', by simpa using hi, by simpa using hj, hiz, hjx, by omega⟩
        exact hsimp x hx2 u w hu hw huw (hlift u hu hux) (hlift w hw hwx) hxu hxw

/-- **PEO correctness**: for a valid adjacency matrix `adj`, `graphOfAdj adj` is chordal if and
only if `(findRevPEO adj).length = adj.length`, in which case `findRevPEO adj` is a valid reversed
perfect elimination ordering. -/
theorem findRevPEO_spec {adj : List (List Bool)} (hvalid : IsValidAdjMatrix adj) :
    ((graphOfAdj adj).IsChordal ↔ (findRevPEO adj).length = adj.length) ∧
      ((graphOfAdj adj).IsChordal → IsRevPEO adj (findRevPEO adj)) := by
  have hinv_k : ∀ k : ℕ, PeoInv adj ((peoStep adj)^[k] (List.replicate adj.length true, [])) := by
    intro k
    induction k with
    | zero => exact peoInv_init adj
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (peoInv_step hvalid ih).1
  have hinv_fin := hinv_k adj.length
  have hisRev : (findRevPEO adj).length = adj.length → IsRevPEO adj (findRevPEO adj) := by
    intro hlen_eq
    rcases hinv_fin with ⟨_, hnod, hlt, _, hsimp⟩
    rw [findRevPEO] at hlen_eq ⊢
    refine ⟨hlen_eq, hnod, hlt, fun c a b hc ha hb hab hca hcb ↦ ?_⟩
    exact hsimp _ (List.getElem_mem hc) _ _
      (hlt _ (List.getElem_mem (by omega))) (hlt _ (List.getElem_mem (by omega)))
      (fun heq ↦ hab ((List.Nodup.getElem_inj_iff hnod).mp heq))
      (.inr ⟨a, c, by omega, hc, rfl, rfl, ha⟩)
      (.inr ⟨b, c, by omega, hc, rfl, rfl, hb⟩)
      hca hcb
  have hfwd : (graphOfAdj adj).IsChordal → (findRevPEO adj).length = adj.length := by
    intro hch
    have hstep_len : ∀ k ≤ adj.length,
        ((peoStep adj)^[k] (List.replicate adj.length true, [])).2.length = k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        set st := (peoStep adj)^[k] (List.replicate adj.length true, [])
        have hk_len : st.2.length = k := ih (by omega)
        have hst_inv : PeoInv adj st := hinv_k k
        rcases hst_inv with ⟨hlen, hnod, hlt, halive, _⟩
        let A : Set (Fin adj.length) := {u | st.1.getD u.1 false = true}
        have hA_ne : Nonempty A := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          have hsub : (Finset.univ : Finset (Fin adj.length)).image Fin.val ⊆ st.2.toFinset := by
            intro x hx
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
            have hfalse : st.1.getD u.1 false ≠ true := fun ht ↦ hne.false ⟨u, ht⟩
            have hmem : u.1 ∈ st.2 := by
              by_contra hnot
              exact hfalse ((halive u.1 u.2).mpr hnot)
            exact List.mem_toFinset.mpr hmem
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ,
            Fintype.card_fin] at hcard
          have hcard2 := List.toFinset_card_le st.2
          omega
        have hchA : ((graphOfAdj adj).induce A).IsChordal := hch.induce A
        obtain ⟨⟨v, hvA⟩, hv_simp⟩ := hchA.exists_isSimplicial
        have hv_test : isSimplicialIn adj st.1 v.1 = true := by
          rw [isSimplicialIn_iff hvalid]
          refine ⟨hvA, fun u w hu hw hvu hvw huw ↦ ?_⟩
          exact hv_simp (x := ⟨u, hu⟩) (y := ⟨w, hw⟩) hvu hvw
            (fun h ↦ huw (congrArg Subtype.val h))
        unfold peoStep
        cases hfind : (List.range adj.length).find? (isSimplicialIn adj st.1) with
        | none =>
          have hfalse := List.find?_eq_none.mp hfind v.1 (List.mem_range.mpr v.2)
          exact (hfalse hv_test).elim
        | some u =>
          simp [hk_len]
    exact hstep_len adj.length le_rfl
  have hbwd : (findRevPEO adj).length = adj.length → (graphOfAdj adj).IsChordal := by
    intro hlen_eq
    have hrev := hisRev hlen_eq
    rcases hrev with ⟨hlen, hnod, hlt, hcl⟩
    rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
    let n := adj.length
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    let f : Fin n → Fin n := fun i ↦
      ⟨(findRevPEO adj)[n - 1 - i.1]'(by omega),
        hlt _ (List.getElem_mem (by omega))⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : (findRevPEO adj)[n - 1 - i.1]'(by omega) =
          (findRevPEO adj)[n - 1 - j.1]'(by omega) := congrArg Fin.val hij
      have hidx := (List.Nodup.getElem_inj_iff hnod).mp hval
      exact Fin.ext (by omega)
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      (finCongr hcard).trans (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj))
    refine ⟨e, fun i j k hij hik hjk h1 h2 ↦ ?_⟩
    have hi_lt : i.1 < n := hcard ▸ i.2
    have hj_lt : j.1 < n := hcard ▸ j.2
    have hk_lt : k.1 < n := hcard ▸ k.2
    have hi' : (e i).1 = (findRevPEO adj)[n - 1 - i.1]'(by omega) := by simp [e, f]
    have hj' : (e j).1 = (findRevPEO adj)[n - 1 - j.1]'(by omega) := by simp [e, f]
    have hk' : (e k).1 = (findRevPEO adj)[n - 1 - k.1]'(by omega) := by simp [e, f]
    have h1' : adjEntry adj ((findRevPEO adj)[n - 1 - i.1]'(by omega))
        ((findRevPEO adj)[n - 1 - j.1]'(by omega)) = true := by
      rw [← hi', ← hj']; exact (graphOfAdj_adj_iff hvalid).mp h1
    have h2' : adjEntry adj ((findRevPEO adj)[n - 1 - i.1]'(by omega))
        ((findRevPEO adj)[n - 1 - k.1]'(by omega)) = true := by
      rw [← hi', ← hk']; exact (graphOfAdj_adj_iff hvalid).mp h2
    have h3 := hcl (n - 1 - i.1) (n - 1 - j.1) (n - 1 - k.1) (by omega) (by omega) (by omega)
      (by intro heq; exact hjk (Fin.ext (by omega))) h1' h2'
    rw [← hj', ← hk'] at h3
    exact (graphOfAdj_adj_iff hvalid).mpr h3
  exact ⟨⟨hfwd, hbwd⟩, fun hch ↦ hisRev (hfwd hch)⟩

theorem computableInPolyTime_isSimplicialIn :
    ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦
        isSimplicialIn p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) encBits) encUnary) encBool := by
  unfold isSimplicialIn
  let E0 := encPair (encPair (encList encBits) encBits) encUnary
  let E1 := encPair E0 encUnary
  have hadj2 : ComputableInPolyTime (fun q : (((List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ ↦
      q.1.1.1.1) (encPair E1 encUnary) (encList encBits) := by polytime
  have halive2 : ComputableInPolyTime (fun q : (((List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ ↦
      q.1.1.1.2) (encPair E1 encUnary) encBits := by polytime
  have hv2 : ComputableInPolyTime (fun q : (((List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ ↦
      q.1.1.2) (encPair E1 encUnary) encUnary := by polytime
  have hu2 : ComputableInPolyTime (fun q : (((List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ ↦
      q.1.2) (encPair E1 encUnary) encUnary := by polytime
  have hw2 : ComputableInPolyTime (fun q : (((List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ ↦
      q.2) (encPair E1 encUnary) encUnary := by polytime
  have hinner_body : ComputableInPolyTime
      (fun q : (((List (List Bool) × List Bool) × ℕ) × ℕ) × ℕ ↦
        !(q.1.1.1.2.getD q.2 false && adjEntry q.1.1.1.1 q.1.1.2 q.2 && !(q.1.2 == q.2)) ||
          adjEntry q.1.1.1.1 q.1.2 q.2) (encPair E1 encUnary) encBool := by
    have hwa := ComputableInPolyTime.bitsGetDWithInput halive2 hw2 false
    have hvw := computableInPolyTime_adjEntry.comp ((hadj2.prod hv2).prod hw2)
    have huw := computableInPolyTime_adjEntry.comp ((hadj2.prod hu2).prod hw2)
    have hneq := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hu2 hw2)
    have hlhs := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwa hvw) hneq)
    exact ComputableInPolyTime.bool_or' hlhs huw
  have hadj1 : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
      q.1.1.1) E1 (encList encBits) := by polytime
  have halive1 : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
      q.1.1.2) E1 encBits := by polytime
  have hv1 : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
      q.1.2) E1 encUnary := by polytime
  have hu1 : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
      q.2) E1 encUnary := by polytime
  have hrange1 : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ List.range q.1.1.1.length)
      E1 (encList encUnary) :=
    ComputableInPolyTime.unary_range' ((ComputableInPolyTime.length_list encBits).comp hadj1)
  have hall_w := ComputableInPolyTime.allWithInput
    (test := fun (q : ((List (List Bool) × List Bool) × ℕ) × ℕ) (w : ℕ) ↦
      !(q.1.1.2.getD w false && adjEntry q.1.1.1 q.1.2 w && !(q.2 == w)) ||
        adjEntry q.1.1.1 q.2 w)
    hrange1 hinner_body
  have houter_body : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
        !(q.1.1.2.getD q.2 false && adjEntry q.1.1.1 q.1.2 q.2) ||
          (List.range q.1.1.1.length).all fun w ↦
            !(q.1.1.2.getD w false && adjEntry q.1.1.1 q.1.2 w && !(q.2 == w)) ||
              adjEntry q.1.1.1 q.2 w) E1 encBool := by
    have hua := ComputableInPolyTime.bitsGetDWithInput halive1 hu1 false
    have hvu := computableInPolyTime_adjEntry.comp ((hadj1.prod hv1).prod hu1)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hua hvu)) hall_w
  have hadj0 : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.1.1)
      E0 (encList encBits) := by polytime
  have halive0 : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.1.2)
      E0 encBits := by polytime
  have hv0 : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.2)
      E0 encUnary := by polytime
  have hrange0 : ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × ℕ ↦ List.range p.1.1.length)
      E0 (encList encUnary) :=
    ComputableInPolyTime.unary_range' ((ComputableInPolyTime.length_list encBits).comp hadj0)
  have hall_u := ComputableInPolyTime.allWithInput
    (test := fun (p : (List (List Bool) × List Bool) × ℕ) (u : ℕ) ↦
      !(p.1.2.getD u false && adjEntry p.1.1 p.2 u) ||
        (List.range p.1.1.length).all fun w ↦
          !(p.1.2.getD w false && adjEntry p.1.1 p.2 w && !(u == w)) ||
            adjEntry p.1.1 u w)
    hrange0 houter_body
  have hva := ComputableInPolyTime.bitsGetDWithInput halive0 hv0 false
  exact ComputableInPolyTime.bool_and' hva hall_u

theorem computableInPolyTime_peoStep :
    ComputableInPolyTime (fun p : List (List Bool) × (List Bool × List ℕ) ↦ peoStep p.1 p.2)
      (encPair (encList encBits) (encPair encBits (encList encUnary)))
      (encPair encBits (encList encUnary)) := by
  unfold peoStep
  let EIn := encPair (encList encBits) (encPair encBits (encList encUnary))
  let ESt := encPair encBits (encList encUnary)
  have hadj : ComputableInPolyTime (fun p : List (List Bool) × (List Bool × List ℕ) ↦ p.1)
      EIn (encList encBits) := by polytime
  have hst : ComputableInPolyTime (fun p : List (List Bool) × (List Bool × List ℕ) ↦ p.2)
      EIn ESt := by polytime
  have hrange : ComputableInPolyTime
      (fun p : List (List Bool) × (List Bool × List ℕ) ↦ List.range p.1.length)
      EIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' ((ComputableInPolyTime.length_list encBits).comp hadj)
  have harg_test : ComputableInPolyTime
      (fun q : (List (List Bool) × (List Bool × List ℕ)) × ℕ ↦ ((q.1.1, q.1.2.1), q.2))
      (encPair EIn encUnary) (encPair (encPair (encList encBits) encBits) encUnary) := by polytime
  have htest : ComputableInPolyTime
      (fun q : (List (List Bool) × (List Bool × List ℕ)) × ℕ ↦
        isSimplicialIn q.1.1 q.1.2.1 q.2)
      (encPair EIn encUnary) encBool :=
    computableInPolyTime_isSimplicialIn.comp harg_test
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : List (List Bool) × (List Bool × List ℕ)) (v : ℕ) ↦
      isSimplicialIn p.1 p.2.1 v)
    hrange htest
  have harg_set : ComputableInPolyTime
      (fun q : (List (List Bool) × (List Bool × List ℕ)) × ℕ ↦ ((q.1.2.1, q.2), false))
      (encPair EIn encUnary) (encPair (encPair encBits encUnary) encBool) := by polytime
  have hv_q : ComputableInPolyTime
      (fun q : (List (List Bool) × (List Bool × List ℕ)) × ℕ ↦ q.2)
      (encPair EIn encUnary) encUnary := by polytime
  have hrpeo_q : ComputableInPolyTime
      (fun q : (List (List Bool) × (List Bool × List ℕ)) × ℕ ↦ q.1.2.2)
      (encPair EIn encUnary) (encList encUnary) := by polytime
  have hbody : ComputableInPolyTime
      (fun q : (List (List Bool) × (List Bool × List ℕ)) × ℕ ↦
        (bitsSet q.1.2.1 q.2 false, q.2 :: q.1.2.2))
      (encPair EIn encUnary) ESt :=
    (computableInPolyTime_bitsSet.comp harg_set).prod
      (ComputableInPolyTime.cons' hv_q hrpeo_q)
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (p : List (List Bool) × (List Bool × List ℕ)) (v : ℕ) ↦
      (bitsSet p.2.1 v false, v :: p.2.2))
    hfind hst hbody

theorem computableInPolyTime_findRevPEO :
    ComputableInPolyTime findRevPEO (encList encBits) (encList encUnary) := by
  unfold findRevPEO
  let ESt := encPair encBits (encList encUnary)
  have hinit : ComputableInPolyTime
      (fun adj : List (List Bool) ↦ (List.replicate adj.length true, ([] : List ℕ)))
      (encList encBits) ESt :=
    ((bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (ComputableInPolyTime.length_list encBits)
        (ComputableInPolyTime.const true))).prod (ComputableInPolyTime.const [])
  have hcount : ComputableInPolyTime (fun adj : List (List Bool) ↦ adj.length)
      (encList encBits) encUnary := ComputableInPolyTime.length_list encBits
  have hlen_le : ∀ adj : List (List Bool), adj.length ≤ (encList encBits adj).length := fun adj ↦
    SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) adj
  let inv (adj : List (List Bool)) (i : ℕ) (st : List Bool × List ℕ) : Prop :=
    st.1.length = adj.length ∧ st.2.length ≤ i ∧ ∀ x ∈ st.2, x < adj.length
  let sz (adj : List (List Bool)) : ℕ :=
    2 * adj.length + 1 + adj.length * (2 * adj.length + 1)
  have hsz_poly : PolyBounded (fun adj ↦ (encList encBits adj).length) sz := by
    have hL : PolyBounded (fun adj : List (List Bool) ↦ (encList encBits adj).length)
        (fun adj ↦ adj.length) := PolyBounded.self.mono hlen_le
    exact (((PolyBounded.const 2).mul hL).add (.const 1)).add
      (hL.mul (((PolyBounded.const 2).mul hL).add (.const 1)))
  have hiter := (ComputableInPolyTime.iterateWith_spec (encState := ESt) (step := peoStep)
    ComputableInPolyTime.id' hcount hinit computableInPolyTime_peoStep
    inv
    (fun adj ↦ ⟨by simp, by simp, by simp⟩)
    (fun adj i st _ ⟨h1, h2, h3⟩ ↦ by
      unfold peoStep
      cases hfind : (List.range adj.length).find? (isSimplicialIn adj st.1) with
      | none => exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
      | some v =>
        simp only [Option.elim_some]
        have hv : v < adj.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        refine ⟨by simp [bitsSet_length, h1], by simp; omega, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv
        · exact h3 x hx')
    hsz_poly
    (fun adj i st hi ⟨h1, h2, h3⟩ ↦ by
      have hlist_le : (encList encUnary st.2).length ≤ st.2.length * (2 * adj.length + 1) := by
        rw [length_encList]
        have hall : ∀ x ∈ st.2, 2 * (encUnary x).length + 1 ≤ 2 * adj.length + 1 := by
          intro x hx
          have hxlt := h3 x hx
          enc_len
        have hsum := List.sum_le_length_nsmul (st.2.map fun a ↦ 2 * (encUnary a).length + 1)
          (2 * adj.length + 1) (by
            intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact hall x hx)
        simpa [Nat.mul_comm] using hsum
      have hmul : st.2.length * (2 * adj.length + 1) ≤ adj.length * (2 * adj.length + 1) :=
        Nat.mul_le_mul_right _ (h2.trans hi)
      change (encPair encBits (encList encUnary) st).length ≤ sz adj
      dsimp only [sz]
      enc_len)).1
  exact (ComputableInPolyTime.snd encBits (encList encUnary)).comp hiter

end ChordalRecognitionPEO

end Papers.arxiv_2604_20457
