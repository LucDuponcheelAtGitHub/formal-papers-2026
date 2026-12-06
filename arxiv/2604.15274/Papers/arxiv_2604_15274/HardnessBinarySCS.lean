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

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Mathlib.Data.List.Sublists
public import Papers.arxiv_2604_15274.ComplexityDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `NP`-Hardness of Binary Shortest Common Supersequence (`arXiv:2604.15274`)

This module defines the binary **Shortest Common Supersequence** problem (`BinarySCS`,
`paper.tex:813–818, 1393–1394`) and proves its `NP`-hardness directly from `VertexCover` under
standard Lean axioms (Räihä–Ukkonen 1981).

## Main definitions

* `Papers.«arxiv-2604.15274».BinarySCSInstance`, `encBinarySCSInstance`,
  `Papers.«arxiv-2604.15274».BinarySCS`: shortest common supersequence over `{0, 1}`.
* `Papers.«arxiv-2604.15274».vertexCoverToBinarySCS`: polynomial-time reduction from
  `VertexCover` to `BinarySCS`.

## Main results

* `Papers.«arxiv-2604.15274».BinarySCS_npHard`: `BinarySCS` is `NP`-hard.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-! ### 1. Binary Shortest Common Supersequence -/

/-- An instance `(S, k)` of binary **Shortest Common Supersequence** (`paper.tex:1393–1394`):
a finite collection of binary strings over `{false, true}` and a length bound `k`. -/
@[ext]
structure BinarySCSInstance where
  /-- Input binary strings. -/
  strings : List (List Bool)
  /-- Maximum allowed supersequence length `k`. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `BinarySCSInstance`. -/
enc_structure encBinarySCSInstance : BinarySCSInstance where
  strings : (encList encBits),
  budget : encNat

attribute [scoped fun_prop] encBinarySCSInstance_strings_polyTime
  encBinarySCSInstance_budget_polyTime encBinarySCSInstance_mk_polyTime

/-- **Binary Shortest Common Supersequence** (`paper.tex:1393–1394`): existence of a binary string
`w` of length at most `x.budget` containing every string in `x.strings` as a subsequence. -/
def BinarySCS : Set BinarySCSInstance :=
  {x | ∃ w : List Bool, w.length ≤ x.budget ∧ ∀ s ∈ x.strings, List.Sublist s w}

theorem mem_BinarySCS_iff {x : BinarySCSInstance} :
    x ∈ BinarySCS ↔ ∃ w : List Bool, w.length ≤ x.budget ∧ ∀ s ∈ x.strings, List.Sublist s w :=
  Iff.rfl

/-! ### 2. `VertexCover → BinarySCS` Reduction -/

private def scsCapBinaryToUnary (cap val : ℕ) : ℕ :=
  Cslib.BitString.boundedBinaryValue cap (encNat val).reverse

private theorem scsCapBinaryToUnary_eq (cap val : ℕ) :
    scsCapBinaryToUnary cap val = min cap val := by
  simp [scsCapBinaryToUnary, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

private theorem computableInPolyTime_scsCapBinaryToUnary {γ : Type} {enc : γ ↪ List Bool}
    {cap val : γ → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hval : ComputableInPolyTime val enc encNat) :
    ComputableInPolyTime (fun x ↦ scsCapBinaryToUnary (cap x) (val x)) enc encUnary := by
  have hbits : ComputableInPolyTime (fun x ↦ (encNat (val x)).reverse) enc encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp hval)
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits

/-- Single block `0 1^M` (`false :: replicate M true`). -/
private def zeroOnesBlock (M : ℕ) : List Bool :=
  false :: List.replicate M true

/-- `r` repetitions of the block `0 1^M`. -/
private def repeatBlock (M r : ℕ) : List Bool :=
  (List.range r).flatMap fun _ ↦ zeroOnesBlock M

private theorem repeatBlock_zero (M : ℕ) : repeatBlock M 0 = [] := rfl

private theorem repeatBlock_succ (M r : ℕ) :
    repeatBlock M (r + 1) = repeatBlock M r ++ zeroOnesBlock M := by
  unfold repeatBlock
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem repeatBlock_add (M a b : ℕ) :
    repeatBlock M (a + b) = repeatBlock M a ++ repeatBlock M b := by
  induction b with
  | zero => simp [repeatBlock_zero]
  | succ b ih => rw [← Nat.add_assoc, repeatBlock_succ, repeatBlock_succ, ih, List.append_assoc]

private theorem repeatBlock_succ' (M r : ℕ) :
    repeatBlock M (r + 1) = zeroOnesBlock M ++ repeatBlock M r := by
  rw [Nat.add_comm, repeatBlock_add]
  simp [repeatBlock]

/-- Edge string `(0 1^M)^u · 0 · (0 1^M)^{v - u - 1} · 0 · (0 1^M)^{n - v}` for `u < v < n`. -/
private def edgeSCSString (n M u v : ℕ) : List Bool :=
  repeatBlock M u ++ [false] ++ repeatBlock M (v - u - 1) ++ [false] ++ repeatBlock M (n - v)

/-- Polynomial-time reduction from `VertexCover` to `BinarySCS`: for `k ≤ n` (`n = |V|`), set
`M = k + 1`, include the backbone `(0 1^M)^n` and one edge string `edgeSCSString n M u v` for each
edge `{V[u], V[v]}` (`u < v`), and set length budget `n * (M + 1) + k`. -/
def vertexCoverToBinarySCS (x : VertexCoverInstance) : BinarySCSInstance :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let k := scsCapBinaryToUnary (n + 1) x.k
  if n < k then
    ⟨[[false]], 0⟩
  else
    let M := k + 1
    let backbone := repeatBlock M n
    let edgeStrings := (List.range n).flatMap fun u ↦
      ((List.range n).filter fun v ↦
        decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v ↦
        edgeSCSString n M u v
    ⟨backbone :: edgeStrings, n * (M + 1) + k⟩

/-! ### 3. Greedy Block Decomposition and Sublist Elimination Lemmas -/

private theorem sublist_append_right_of_not_mem_head {α : Type*} {a : α} {xs p r : List α}
    (h : a :: xs <+ p ++ r) (ha : a ∉ p) : a :: xs <+ r := by
  induction p with
  | nil => simpa using h
  | cons hd tl ih =>
    rw [List.cons_append] at h
    have hne : hd ≠ a := fun heq ↦ ha (heq ▸ List.mem_cons_self ..)
    cases h with
    | cons _ h' => exact ih h' (fun hm ↦ ha (List.mem_cons_of_mem _ hm))
    | cons_cons _ _ => exact (hne rfl).elim

private theorem count_le_of_sublist {α : Type*} [BEq α]
    {l₁ l₂ : List α} (h : l₁ <+ l₂) (a : α) : l₁.count a ≤ l₂.count a := by
  induction h with
  | slnil => exact le_rfl
  | cons b _ ih =>
    rw [List.count_cons]; omega
  | cons_cons b _ ih =>
    rw [List.count_cons, List.count_cons]; omega

private theorem sublist_count_eq_tail_right {xs ys a b : List Bool} {x : Bool}
    (h : xs ++ ys <+ (a ++ [x]) ++ b)
    (hcnt : (a ++ [x]).count x ≤ xs.count x) : ys <+ b := by
  obtain ⟨l₁, l₂, hEq, h1, h2⟩ := List.sublist_append_iff.mp h
  have hc1 : l₁.count x ≤ xs.count x := (count_le_of_sublist h1 x).trans hcnt
  have hlen_le : l₁.length ≤ xs.length := by
    by_contra hgt
    push Not at hgt
    -- `l₁` strictly extends `xs`: split `l₁ = xs ++ tail` with `tail ≠ []`.
    have hpref : l₁.take xs.length = xs := by
      have := congrArg (List.take xs.length) hEq
      rw [List.take_left, List.take_append_of_le_length (le_of_lt hgt)] at this
      exact this.symm
    have hl1_split : l₁ = xs ++ l₁.drop xs.length := by
      conv_lhs => rw [← List.take_append_drop xs.length l₁]
      rw [hpref]
    have hdrop_ne : l₁.drop xs.length ≠ [] := by
      intro hd
      have := congrArg List.length hl1_split
      rw [hd, List.append_nil] at this
      omega
    -- Every element of `l₁` maps into `a ++ [x]`, yet `xs` already uses ALL `(a ++ [x]).count x`
    -- occurrences of `x`, including the final `[x]` — contradiction!
    have hsub_xs : xs ++ l₁.drop xs.length <+ a ++ [x] := hl1_split ▸ h1
    obtain ⟨m₁, m₂, hmEq, hm1, hm2⟩ := List.sublist_append_iff.mp hsub_xs
    -- Check `m₂`: since `m₂ <+ [x]`, either `m₂ = []` or `m₂ = [x]`.
    have hm2_cases : m₂ = [] ∨ m₂ = [x] := by
      cases m₂ with
      | nil => exact Or.inl rfl
      | cons c cs =>
        cases hm2 with
        | cons _ h' => cases h'
        | cons_cons _ h' =>
          cases cs with
          | nil => exact Or.inr rfl
          | cons _ _ => cases h'
    rcases hm2_cases with rfl | rfl
    · rw [List.append_nil] at hmEq
      have hx_le : xs.count x ≤ a.count x := by
        have hxs_sub : xs <+ a := (List.sublist_append_left xs _).trans (hmEq ▸ hm1)
        exact count_le_of_sublist hxs_sub x
      rw [List.count_append, List.count_singleton_self] at hcnt
      omega
    · -- `m₂ = [x]`, so `l₁.drop xs.length` ends with `x` (`xs ++ drop = m₁ ++ [x]`), hence `drop`
      -- has at least one `x`!
      have hdrop_has_x : x ∈ l₁.drop xs.length := by
        have hlast_eq : (xs ++ l₁.drop xs.length).getLast (by simp [hdrop_ne]) = x := by
          simp [hmEq]
        simp only [List.getLast_append_of_ne_nil _ hdrop_ne] at hlast_eq
        rw [← hlast_eq]
        exact List.getLast_mem hdrop_ne
      have hcnt_drop : 1 ≤ (l₁.drop xs.length).count x :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr hdrop_has_x)
      have hcnt_l1 : l₁.count x = xs.count x + (l₁.drop xs.length).count x := by
        conv_lhs => rw [hl1_split]
        exact List.count_append
      omega
  -- Since `l₁.length ≤ xs.length` and `xs ++ ys = l₁ ++ l₂`, `ys` is a suffix of `l₂`.
  have hys_sub : ys <+ l₂ := by
    have hdrop := congrArg (List.drop xs.length) hEq
    rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hlen_le, List.nil_append] at hdrop
    rw [hdrop]
    exact List.drop_sublist _ _
  exact hys_sub.trans h2

private theorem sublist_two_false_tail_right {xs a b : List Bool}
    (h : false :: false :: xs <+ a ++ b) (hcnt : a.count false ≤ 1) : false :: xs <+ b := by
  obtain ⟨l₁, l₂, hEq, h1, h2⟩ := List.sublist_append_iff.mp h
  have hc1 : l₁.count false ≤ 1 := (count_le_of_sublist h1 false).trans hcnt
  cases l₁ with
  | nil =>
    rw [List.nil_append] at hEq
    exact (List.sublist_cons_self false _).trans (hEq ▸ h2)
  | cons c cs =>
    cases cs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
      exact hEq.2 ▸ h2
    | cons d ds =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl, _⟩ := hEq
      simp only [List.count_cons_self] at hc1
      omega

/-- Take the shortest prefix of `w` containing `M` copies of `true` (when `M` `true`s exist). -/
private def takeMTrue : ℕ → List Bool → List Bool × List Bool
  | 0, w => ([], w)
  | _ + 1, [] => ([], [])
  | m + 1, true :: w =>
    let p := takeMTrue m w
    (true :: p.1, p.2)
  | m + 1, false :: w =>
    let p := takeMTrue (m + 1) w
    (false :: p.1, p.2)

private theorem takeMTrue_spec (M : ℕ) (w : List Bool) (h : M ≤ w.count true) :
    (takeMTrue M w).1 ++ (takeMTrue M w).2 = w ∧
    (takeMTrue M w).1.count true = M ∧
    (0 < M → ∃ init, (takeMTrue M w).1 = init ++ [true]) := by
  induction w generalizing M with
  | nil =>
    cases M with
    | zero => exact ⟨rfl, rfl, fun h0 ↦ (Nat.lt_irrefl 0 h0).elim⟩
    | succ m => simp at h
  | cons c w ih =>
    cases M with
    | zero => exact ⟨rfl, rfl, fun h0 ↦ (Nat.lt_irrefl 0 h0).elim⟩
    | succ m =>
      cases c with
      | false =>
        have h' : m + 1 ≤ w.count true := by simpa using h
        obtain ⟨happ, hcnt, hend⟩ := ih (m + 1) h'
        obtain ⟨init, hinit⟩ := hend (Nat.succ_pos m)
        refine ⟨by simp [takeMTrue, happ], by simp [takeMTrue, hcnt], fun _ ↦
          ⟨false :: init, by simp [takeMTrue, hinit]⟩⟩
      | true =>
        simp only [List.count_cons_self] at h
        obtain ⟨happ, hcnt, hend⟩ := ih m (by omega)
        refine ⟨by simp [takeMTrue, happ], by simp [takeMTrue, hcnt], fun _ ↦ ?_⟩
        cases m with
        | zero =>
          refine ⟨[], by simp [takeMTrue]⟩
        | succ m' =>
          obtain ⟨init, hinit⟩ := hend (Nat.succ_pos m')
          exact ⟨true :: init, by simp [takeMTrue, hinit]⟩

/-- Greedy split of `w` into `(pref, seg, rest)` for one block `0 1^M` (`M ≥ 1`): `pref` has no
`false`, `seg` starts with `false`, ends with `true`, and has `seg.count true = M`. -/
private theorem greedy_split_one {M : ℕ} (hM : 0 < M) {w : List Bool}
    (h : zeroOnesBlock M <+ w) :
    ∃ pref seg rest : List Bool,
      w = pref ++ seg ++ rest ∧
      false ∉ pref ∧
      (∃ mid, seg = false :: mid ++ [true]) ∧
      seg.count true = M ∧
      1 ≤ seg.count false := by
  induction w with
  | nil => cases h
  | cons c w ih =>
    cases c with
    | true =>
      have h' : zeroOnesBlock M <+ w := by
        cases h with
        | cons _ hsub => exact hsub
      obtain ⟨pref, seg, rest, heq, hnp, hseg, hct, hcf⟩ := ih h'
      exact ⟨true :: pref, seg, rest, by simp [heq],
        fun hm ↦ (List.mem_cons.mp hm).elim (by decide) hnp,
        hseg, hct, hcf⟩
    | false =>
      have hrep : List.replicate M true <+ w := by
        cases h with
        | cons _ hsub => exact (List.sublist_cons_self false _).trans hsub
        | cons_cons _ hsub => exact hsub
      have hcnt : M ≤ w.count true := by
        simpa [List.count_replicate_self] using count_le_of_sublist hrep true
      obtain ⟨happ, hc, hend⟩ := takeMTrue_spec M w hcnt
      obtain ⟨init, hinit⟩ := hend hM
      refine ⟨[], false :: (takeMTrue M w).1, (takeMTrue M w).2, by simp [happ], by simp,
        ⟨init, by rw [hinit]; rfl⟩, by simp [hc], by simp⟩

/-- Greedy decomposition of `w` with `(0 1^M)^n <+ w` (`M ≥ 1`) into `n` pairs `(pref_i, seg_i)`
plus a final `tail`. -/
private theorem greedy_split_many {M : ℕ} (hM : 0 < M) :
    ∀ (n : ℕ) (w : List Bool), repeatBlock M n <+ w →
      ∃ (prefs segs : Fin n → List Bool) (tail : List Bool),
        w = ((List.finRange n).flatMap fun i ↦ prefs i ++ segs i) ++ tail ∧
        (∀ i, false ∉ prefs i) ∧
        (∀ i, ∃ mid, segs i = false :: mid ++ [true]) ∧
        (∀ i, (segs i).count true = M) ∧
        (∀ i, 1 ≤ (segs i).count false) := by
  intro n
  induction n with
  | zero =>
    intro w _
    exact ⟨Fin.elim0, Fin.elim0, w, by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro w hsub
    rw [repeatBlock_succ'] at hsub
    have hfirst : zeroOnesBlock M <+ w := (List.sublist_append_left _ _).trans hsub
    obtain ⟨p0, s0, rest, hw, hnp0, ⟨mid0, hs0⟩, hct0, hcf0⟩ := greedy_split_one hM hfirst
    -- Since `zeroOnesBlock M ++ repeatBlock M n <+ (p0 ++ s0) ++ rest`, eliminate `p0` and `s0`:
    have h1 : zeroOnesBlock M ++ repeatBlock M n <+ s0 ++ rest := by
      rw [hw] at hsub
      have h' : false :: (List.replicate M true ++ repeatBlock M n) <+ p0 ++ (s0 ++ rest) := by
        simpa [zeroOnesBlock, List.append_assoc] using hsub
      simpa [zeroOnesBlock, List.append_assoc] using sublist_append_right_of_not_mem_head h' hnp0
    have h2 : repeatBlock M n <+ rest := by
      have hcnt : s0.count true ≤ (zeroOnesBlock M).count true := by
        simp [zeroOnesBlock, List.count_replicate_self, hct0]
      have hs0' : s0 = (false :: mid0) ++ [true] := by simp [hs0]
      rw [hs0'] at h1 hcnt
      exact sublist_count_eq_tail_right h1 hcnt
    obtain ⟨prefs, segs, tail, hrest, hnp, hmid, hct, hcf⟩ := ih rest h2
    refine ⟨Fin.cons p0 prefs, Fin.cons s0 segs, tail, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.cons_zero, Fin.cons_succ, List.append_assoc]
      rw [hw, hrest, List.append_assoc]
    · exact Fin.cases hnp0 hnp
    · exact Fin.cases ⟨mid0, hs0⟩ hmid
    · exact Fin.cases hct0 hct
    · exact Fin.cases hcf0 hcf

private theorem sublist_of_suffix_blocks {M n : ℕ}
    (prefs segs : Fin n → List Bool) (tail : List Bool)
    (hnp : ∀ i, false ∉ prefs i)
    (hmid : ∀ i, ∃ mid, segs i = false :: mid ++ [true])
    (hct : ∀ i, (segs i).count true = M) :
    ∀ (d i : ℕ), i + d ≤ n → ∀ (rest : List Bool),
      repeatBlock M d ++ rest <+
        (((List.finRange n).drop i).flatMap fun j ↦ prefs j ++ segs j) ++ tail →
      rest <+ (((List.finRange n).drop (i + d)).flatMap fun j ↦ prefs j ++ segs j) ++ tail := by
  intro d
  induction d with
  | zero =>
    intro i _ rest h
    simpa [repeatBlock_zero] using h
  | succ d ih =>
    intro i hid rest h
    have hi : i < n := by omega
    have hdrop : (List.finRange n).drop i = ⟨i, hi⟩ :: (List.finRange n).drop (i + 1) := by
      have hlen : i < (List.finRange n).length := by simp [hi]
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      simp
    rw [repeatBlock_succ', hdrop, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    have h1 : zeroOnesBlock M ++ (repeatBlock M d ++ rest) <+
        segs ⟨i, hi⟩ ++ ((((List.finRange n).drop (i + 1)).flatMap fun j ↦
          prefs j ++ segs j) ++ tail) := by
      have h' : false :: (List.replicate M true ++ (repeatBlock M d ++ rest)) <+
          prefs ⟨i, hi⟩ ++ (segs ⟨i, hi⟩ ++ ((((List.finRange n).drop (i + 1)).flatMap fun j ↦
            prefs j ++ segs j) ++ tail)) := by
        simpa [zeroOnesBlock, List.append_assoc] using h
      simpa [zeroOnesBlock, List.append_assoc] using
        sublist_append_right_of_not_mem_head h' (hnp ⟨i, hi⟩)
    obtain ⟨mid, hseg⟩ := hmid ⟨i, hi⟩
    have hcnt : ((false :: mid) ++ [true]).count true ≤ (zeroOnesBlock M).count true := by
      have : ((false :: mid) ++ [true]) = segs ⟨i, hi⟩ := by simp [hseg]
      rw [this, hct ⟨i, hi⟩]
      simp [zeroOnesBlock, List.count_replicate_self]
    have h2 : repeatBlock M d ++ rest <+
        (((List.finRange n).drop (i + 1)).flatMap fun j ↦ prefs j ++ segs j) ++ tail := by
      have hseg' : segs ⟨i, hi⟩ = (false :: mid) ++ [true] := by simp [hseg]
      rw [hseg'] at h1
      exact sublist_count_eq_tail_right h1 hcnt
    have h3 := ih (i + 1) (by omega) rest h2
    have heq : i + 1 + d = i + (d + 1) := by omega
    rwa [heq] at h3

private theorem count_bool_add (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

private theorem vertexCoverToBinarySCS_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vertexCoverToBinarySCS x ∈ BinarySCS := by
  classical
  set vs := x.graph.distinctVertices
  set n := vs.length
  set k := scsCapBinaryToUnary (n + 1) x.k
  have hk_eq : k = min (n + 1) x.k := scsCapBinaryToUnary_eq _ _
  by_cases hbig : n < k
  · have hout : vertexCoverToBinarySCS x = ⟨[[false]], 0⟩ := by
      unfold vertexCoverToBinarySCS
      dsimp only
      change (if n < scsCapBinaryToUnary (n + 1) x.k then _ else _) = _
      simp only [show scsCapBinaryToUnary (n + 1) x.k = k from rfl, hbig, ↓reduceIte]
    rw [hout, mem_VertexCover_iff, mem_BinarySCS_iff]
    constructor
    · rintro ⟨S, hSV, _, hScard⟩
      have hsub : S ⊆ x.graph.vertices.toFinset := fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
      have hle := Finset.card_le_card hsub
      rw [← x.graph.length_distinctVertices] at hle
      dsimp only [n, vs] at hbig
      rw [hk_eq] at hbig
      omega
    · rintro ⟨w, hlen, hsub⟩
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      have h1 := hsub [false] (by simp)
      rw [hnil] at h1
      cases h1
  · have hk_le_n : x.k ≤ n := by rw [hk_eq] at hbig; omega
    have hk_val : k = x.k := by rw [hk_eq]; omega
    set M := k + 1
    set backbone := repeatBlock M n
    set edgeStrings := (List.range n).flatMap fun u ↦
      ((List.range n).filter fun v ↦
        decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v ↦
        edgeSCSString n M u v
    have hout : vertexCoverToBinarySCS x = ⟨backbone :: edgeStrings, n * (M + 1) + k⟩ := by
      unfold vertexCoverToBinarySCS
      dsimp only
      change (if n < scsCapBinaryToUnary (n + 1) x.k then _ else _) = _
      simp only [show scsCapBinaryToUnary (n + 1) x.k = k from rfl, hbig, ↓reduceIte]
      rfl
    rw [hout, mem_VertexCover_iff, mem_BinarySCS_iff]
    constructor
    · rintro ⟨S, hSV, hScov, hScard⟩
      let w : List Bool := (List.range n).flatMap fun i ↦
        if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M
      have hw_len : w.length ≤ n * (M + 1) + k := by
        have hlen_map : w.length = ∑ i ∈ Finset.range n,
            (if vs.getD i 0 ∈ S then M + 2 else M + 1) := by
          dsimp only [w]
          rw [List.length_flatMap]
          have hsum : ∀ r : ℕ, ((List.range r).map fun i ↦
              (if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M).length).sum =
              ∑ i ∈ Finset.range r, (if vs.getD i 0 ∈ S then M + 2 else M + 1) := by
            intro r
            induction r with
            | zero => simp
            | succ r ih =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ih, Finset.sum_range_succ]
              congr 1
              split_ifs <;> simp [zeroOnesBlock]
          exact hsum n
        rw [hlen_map]
        have hsum_split : (∑ i ∈ Finset.range n, if vs.getD i 0 ∈ S then M + 2 else M + 1) =
            n * (M + 1) + ((Finset.range n).filter fun i ↦ vs.getD i 0 ∈ S).card := by
          have h1 : ∀ i ∈ Finset.range n,
              (if vs.getD i 0 ∈ S then M + 2 else M + 1) =
                (M + 1) + (if vs.getD i 0 ∈ S then 1 else 0) := fun i _ ↦ by
            split_ifs <;> omega
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
        rw [hsum_split]
        have hfilt_le : ((Finset.range n).filter fun i ↦ vs.getD i 0 ∈ S).card ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ vs.getD i 0)
            (fun i hi ↦ (Finset.mem_filter.mp hi).2) ?_
          intro i hi j hj heq
          dsimp only at heq
          have hi' : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hj' : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
          exact (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp heq
        omega
      -- Blockwise sublist helper:
      have htake_range : ∀ a d : ℕ, a + d ≤ n →
          ((List.range n).drop a).take d = List.range' a d := fun a d had ↦ by
        refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ by simp
      have hseg_sub : ∀ a b : ℕ, a ≤ b → b ≤ n →
          repeatBlock M (b - a) <+
            (((List.range n).drop a).take (b - a)).flatMap fun i ↦
              if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M := by
        intro a b hab hbn
        rw [htake_range a (b - a) (by omega)]
        generalize hd : b - a = d
        clear hab hbn hd b
        induction d with
        | zero => simp [repeatBlock_zero]
        | succ d ih =>
          rw [repeatBlock_succ, List.range'_concat, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          refine ih.append ?_
          split_ifs
          · exact List.sublist_cons_self false _
          · exact List.Sublist.refl _
      have hw_split : ∀ a b : ℕ, a ≤ b → b ≤ n →
          w = (((List.range n).take a).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
              ((((List.range n).drop a).take (b - a)).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
              (((List.range n).drop b).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) := by
        intro a b hab hbn
        dsimp only [w]
        rw [← List.flatMap_append, ← List.flatMap_append]
        congr 1
        have h1 : (List.range n).take a ++ ((List.range n).drop a).take (b - a) =
            (List.range n).take b := by
          have : b = a + (b - a) := by omega
          conv_rhs => rw [this, List.take_add]
        rw [h1, List.take_append_drop]
      refine ⟨w, hw_len, fun s hs ↦ ?_⟩
      rcases List.mem_cons.mp hs with rfl | hsE
      · have h0 := hseg_sub 0 n (Nat.zero_le n) le_rfl
        simpa [w, backbone] using h0
      · obtain ⟨u, hu, h'⟩ := List.mem_flatMap.mp hsE
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
        have hu_lt : u < n := List.mem_range.mp hu
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          Graph.adjBool_eq_true_iff] at hv
        obtain ⟨hv_lt, huv, hadj⟩ := hv
        have huV : vs.getD u 0 ∈ x.graph.vertices := by
          rw [List.getD_eq_getElem _ _ hu_lt]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hu_lt)
        have hvV : vs.getD v 0 ∈ x.graph.vertices := by
          rw [List.getD_eq_getElem _ _ hv_lt]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hv_lt)
        have hblock_at : ∀ j < n, (((List.range n).drop j).take 1).flatMap (fun i ↦
              if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) =
            if vs.getD j 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M := by
          intro j hj
          have h1 : ((List.range n).drop j).take 1 = [j] := by
            rw [htake_range j 1 (by omega)]; rfl
          rw [h1]; simp
        have hzero_sub : ∀ j < n, [false] <+
            (if vs.getD j 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) := by
          intro j _
          split_ifs
          · exact List.Sublist.cons_cons false (List.nil_sublist _)
          · exact List.Sublist.cons_cons false (List.nil_sublist _)
        rcases hScov _ huV _ hvV hadj with huS | hvS
        · -- `u ∈ S`: block `u` is `false :: zeroOnesBlock M`!
          unfold edgeSCSString
          by_cases hstep : v = u + 1
          · subst hstep
            rw [show u + 1 - u - 1 = 0 by omega, repeatBlock_zero, List.append_nil]
            rw [hw_split u (u + 1) (by omega) (le_of_lt hv_lt)]
            have h1 := hseg_sub 0 u (Nat.zero_le u) (by omega)
            have h2 := hblock_at u hu_lt
            have h3 := hseg_sub (u + 1) n (by omega) le_rfl
            have htake_u : ((List.range n).drop 0).take (u - 0) = (List.range n).take u := by simp
            have hdrop_u1 : ((List.range n).drop (u + 1)).take (n - (u + 1)) =
                (List.range n).drop (u + 1) := by
              rw [List.take_of_length_le]; simp
            rw [htake_u] at h1; rw [hdrop_u1] at h3
            have hmid : [false] ++ [false] <+
                (((List.range n).drop u).take (u + 1 - u)).flatMap (fun i ↦
                  if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) := by
              rw [show u + 1 - u = 1 by omega, h2]
              simp only [huS, ↓reduceIte]
              exact List.Sublist.cons_cons false (List.Sublist.cons_cons false (List.nil_sublist _))
            simpa [List.append_assoc] using (h1.append hmid).append h3
          · -- `u + 1 < v`: `false :: zeroOnesBlock M` absorbs `[false] ++ zeroOnesBlock M`,
            -- `u + 1 .. v - 1` absorbs `repeatBlock M (v - u - 2)`, block `v - 1` absorbs
            -- `[false]`, and `v .. n` absorbs `repeatBlock M (n - v)`!
            have hsplit5 : w =
                (((List.range n).take u).flatMap fun i ↦
                  if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
                ((((List.range n).drop u).take 1).flatMap fun i ↦
                  if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
                ((((List.range n).drop (u + 1)).take (v - 1 - (u + 1))).flatMap fun i ↦
                  if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
                ((((List.range n).drop (v - 1)).take 1).flatMap fun i ↦
                  if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
                (((List.range n).drop v).flatMap fun i ↦
                  if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) := by
              dsimp only [w]
              simp only [← List.flatMap_append]
              congr 1
              have h1 : (List.range n).take u ++ ((List.range n).drop u).take 1 =
                  (List.range n).take (u + 1) := by rw [List.take_add]
              have h2 : (List.range n).take (u + 1) ++
                  ((List.range n).drop (u + 1)).take (v - 1 - (u + 1)) =
                  (List.range n).take (v - 1) := by
                have : v - 1 = (u + 1) + (v - 1 - (u + 1)) := by omega
                conv_rhs => rw [this, List.take_add]
              have h3 : (List.range n).take (v - 1) ++ ((List.range n).drop (v - 1)).take 1 =
                  (List.range n).take v := by
                have : v = (v - 1) + 1 := by omega
                conv_rhs => rw [this, List.take_add]
              rw [h1, h2, h3, List.take_append_drop]
            rw [hsplit5]
            have hrb : repeatBlock M (v - u - 1) =
                zeroOnesBlock M ++ repeatBlock M (v - 1 - (u + 1)) := by
              have : v - u - 1 = (v - 1 - (u + 1)) + 1 := by omega
              rw [this, repeatBlock_succ']
            rw [hrb]
            let blk : ℕ → List Bool := fun i ↦
              if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M
            have h1 : repeatBlock M u <+ ((List.range n).take u).flatMap blk := by
              simpa [blk] using hseg_sub 0 u (Nat.zero_le u) (by omega)
            have h2 : [false] ++ zeroOnesBlock M <+
                (((List.range n).drop u).take 1).flatMap blk := by
              dsimp only [blk]; rw [hblock_at u hu_lt]; simp only [huS, ↓reduceIte]
              exact List.Sublist.refl _
            have h3 := hseg_sub (u + 1) (v - 1) (by omega) (by omega)
            have h4 : [false] <+ (((List.range n).drop (v - 1)).take 1).flatMap blk := by
              dsimp only [blk]; rw [hblock_at (v - 1) (by omega)]
              exact hzero_sub (v - 1) (by omega)
            have h5 : repeatBlock M (n - v) <+ ((List.range n).drop v).flatMap blk := by
              have h5' := hseg_sub v n (by omega) le_rfl
              have hlen : ((List.range n).drop v).length ≤ n - v := by simp
              rwa [List.take_of_length_le hlen] at h5'
            have hall := (((h1.append h2).append h3).append h4).append h5
            simpa only [blk, List.append_assoc] using hall
        · -- `v ∈ S`: block `v` is `false :: zeroOnesBlock M`!
          unfold edgeSCSString
          have hsplit5 : w =
              (((List.range n).take u).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
              ((((List.range n).drop u).take 1).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
              ((((List.range n).drop (u + 1)).take (v - (u + 1))).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
              ((((List.range n).drop v).take 1).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) ++
              (((List.range n).drop (v + 1)).flatMap fun i ↦
                if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M) := by
            dsimp only [w]
            simp only [← List.flatMap_append]
            congr 1
            have h1 : (List.range n).take u ++ ((List.range n).drop u).take 1 =
                (List.range n).take (u + 1) := by rw [List.take_add]
            have h2 : (List.range n).take (u + 1) ++
                ((List.range n).drop (u + 1)).take (v - (u + 1)) =
                (List.range n).take v := by
              have : v = (u + 1) + (v - (u + 1)) := by omega
              conv_rhs => rw [this, List.take_add]
            have h3 : (List.range n).take v ++ ((List.range n).drop v).take 1 =
                (List.range n).take (v + 1) := by rw [List.take_add]
            rw [h1, h2, h3, List.take_append_drop]
          rw [hsplit5]
          have hrb : repeatBlock M (n - v) = zeroOnesBlock M ++ repeatBlock M (n - (v + 1)) := by
            have : n - v = (n - (v + 1)) + 1 := by omega
            rw [this, repeatBlock_succ']
          rw [hrb]
          let blk : ℕ → List Bool := fun i ↦
            if vs.getD i 0 ∈ S then false :: zeroOnesBlock M else zeroOnesBlock M
          have h1 : repeatBlock M u <+ ((List.range n).take u).flatMap blk := by
            simpa [blk] using hseg_sub 0 u (Nat.zero_le u) (by omega)
          have h2 : [false] <+ (((List.range n).drop u).take 1).flatMap blk := by
            dsimp only [blk]; rw [hblock_at u hu_lt]; exact hzero_sub u hu_lt
          have h3 : repeatBlock M (v - u - 1) <+
              (((List.range n).drop (u + 1)).take (v - (u + 1))).flatMap blk := by
            have h3' := hseg_sub (u + 1) v (by omega) (by omega)
            rw [show v - (u + 1) = v - u - 1 by omega] at h3'
            exact h3'
          have h4 : [false] ++ zeroOnesBlock M <+
              (((List.range n).drop v).take 1).flatMap blk := by
            dsimp only [blk]; rw [hblock_at v hv_lt]; simp only [hvS, ↓reduceIte]
            exact List.Sublist.refl _
          have h5 : repeatBlock M (n - (v + 1)) <+ ((List.range n).drop (v + 1)).flatMap blk := by
            have h5' := hseg_sub (v + 1) n (by omega) le_rfl
            have hlen : ((List.range n).drop (v + 1)).length ≤ n - (v + 1) := by simp
            rwa [List.take_of_length_le hlen] at h5'
          have hall := (((h1.append h2).append h3).append h4).append h5
          simpa only [blk, List.append_assoc] using hall
    · -- Converse `(←)`: extract vertex cover of size `≤ k` from greedy block split, then pad!
      rintro ⟨w, hw_len, hw_sub⟩
      have hM_pos : 0 < M := Nat.succ_pos k
      have hbb : repeatBlock M n <+ w := hw_sub backbone (by simp)
      obtain ⟨prefs, segs, tail, hw_eq, hnp, hmid, hct, hcf⟩ := greedy_split_many hM_pos n w hbb
      let idxCov : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ (segs i).count false
      -- Helper: total length of `((List.finRange n).flatMap fun i ↦ prefs i ++ segs i) ++ tail`
      have hlen_segs : ∀ i : Fin n,
          (M + 1) + (if 2 ≤ (segs i).count false then 1 else 0) ≤ (segs i).length := by
        intro i
        have hsum := count_bool_add (segs i)
        have h1 := hct i
        have h2 := hcf i
        split_ifs <;> omega
      have hcard_idx : idxCov.card ≤ k := by
        have hsum_le : ∑ i : Fin n, ((M + 1) + (if 2 ≤ (segs i).count false then 1 else 0)) ≤
            w.length := by
          have hw_l : w.length = (∑ i : Fin n, ((prefs i).length + (segs i).length)) +
              tail.length := by
            rw [hw_eq, List.length_append, List.length_flatMap]
            congr 1
            rw [← Fin.sum_univ_def]
            refine Finset.sum_congr rfl fun i _ ↦ List.length_append
          rw [hw_l]
          have h1 : ∑ i : Fin n, ((M + 1) + (if 2 ≤ (segs i).count false then 1 else 0)) ≤
              ∑ i : Fin n, ((prefs i).length + (segs i).length) :=
            Finset.sum_le_sum fun i _ ↦ (hlen_segs i).trans (Nat.le_add_left _ _)
          omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum_le
        change n * (M + 1) + idxCov.card ≤ w.length at hsum_le
        dsimp only at hw_len
        omega
      -- Every edge `{vs[u], vs[v]}` (`u < v`) has `u ∈ idxCov` or `v ∈ idxCov`:
      have hcov_idx : ∀ (u v : Fin n), u.1 < v.1 →
          x.graph.toSimpleGraph.Adj (vs.getD u.1 0) (vs.getD v.1 0) →
          u ∈ idxCov ∨ v ∈ idxCov := by
        intro u v huv hadj
        by_contra hnot
        push Not at hnot
        obtain ⟨hu_not, hv_not⟩ := hnot
        have hu_c1 : (segs u).count false ≤ 1 := by
          simp only [idxCov, Finset.mem_filter, Finset.mem_univ, true_and] at hu_not; omega
        have hv_c1 : (segs v).count false ≤ 1 := by
          simp only [idxCov, Finset.mem_filter, Finset.mem_univ, true_and] at hv_not; omega
        have hmem_e : edgeSCSString n M u.1 v.1 ∈ edgeStrings := by
          simp only [edgeStrings, List.mem_flatMap, List.mem_map, List.mem_filter,
            List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
          exact ⟨u.1, u.2, v.1, ⟨v.2, huv, hadj⟩, rfl⟩
        have hsub0 : edgeSCSString n M u.1 v.1 <+ w := hw_sub _ (List.mem_cons_of_mem _ hmem_e)
        rw [hw_eq] at hsub0
        have hsub0' : repeatBlock M u.1 ++
            ([false] ++ repeatBlock M (v.1 - u.1 - 1) ++ [false] ++ repeatBlock M (n - v.1)) <+
            (((List.finRange n).drop 0).flatMap fun j ↦ prefs j ++ segs j) ++ tail := by
          simpa [edgeSCSString, List.append_assoc] using hsub0
        -- Step 1: eliminate prefix `repeatBlock M u.1`:
        have hstep1 := sublist_of_suffix_blocks prefs segs tail hnp hmid hct u.1 0
          (by omega) _ hsub0'
        simp only [Nat.zero_add] at hstep1
        -- Step 2: eliminate `prefs u` and `segs u` (using `hu_c1`!):
        have hdrop_u : (List.finRange n).drop u.1 = u :: (List.finRange n).drop (u.1 + 1) := by
          have hlen : u.1 < (List.finRange n).length := by simp [u.2]
          rw [← List.cons_getElem_drop_succ (h := hlen)]
          simp
        rw [hdrop_u, List.flatMap_cons, List.append_assoc, List.append_assoc] at hstep1
        -- `repeatBlock M (v.1 - u.1 - 1) ++ [false] ++ repeatBlock M (n - v.1)` has head `false`.
        have hstarts_false : ∀ (a b : ℕ), 0 < b →
            ∃ rest, repeatBlock M a ++ [false] ++ repeatBlock M b = false :: rest := by
          intro a b _
          cases a with
          | zero => exact ⟨repeatBlock M b, by simp [repeatBlock_zero]⟩
          | succ a' => exact ⟨List.replicate M true ++ repeatBlock M a' ++ [false] ++
              repeatBlock M b, by simp [repeatBlock_succ', zeroOnesBlock, List.append_assoc]⟩
        obtain ⟨r1, hr1⟩ := hstarts_false (v.1 - u.1 - 1) (n - v.1) (by omega)
        have hr1' : repeatBlock M (v.1 - u.1 - 1) ++ false :: repeatBlock M (n - v.1) =
            false :: r1 := by simpa [List.append_assoc] using hr1
        have hstep1a : false :: false :: r1 <+
            segs u ++ ((((List.finRange n).drop (u.1 + 1)).flatMap fun j ↦
              prefs j ++ segs j) ++ tail) := by
          have h' : false :: false :: r1 <+
              prefs u ++ (segs u ++ ((((List.finRange n).drop (u.1 + 1)).flatMap fun j ↦
                prefs j ++ segs j) ++ tail)) := by
            rw [← hr1']; simpa [List.append_assoc] using hstep1
          exact sublist_append_right_of_not_mem_head h' (hnp u)
        have hstep2 : repeatBlock M (v.1 - u.1 - 1) ++ ([false] ++ repeatBlock M (n - v.1)) <+
            (((List.finRange n).drop (u.1 + 1)).flatMap fun j ↦ prefs j ++ segs j) ++ tail := by
          have := sublist_two_false_tail_right hstep1a hu_c1
          simpa [List.append_assoc, ← hr1'] using this
        -- Step 3: eliminate `repeatBlock M (v.1 - u.1 - 1)`:
        have hstep3 := sublist_of_suffix_blocks prefs segs tail hnp hmid hct (v.1 - u.1 - 1)
          (u.1 + 1) (by omega) _ hstep2
        rw [show u.1 + 1 + (v.1 - u.1 - 1) = v.1 by omega] at hstep3
        -- Step 4: eliminate `prefs v` and `segs v` (using `hv_c1`!):
        have hdrop_v : (List.finRange n).drop v.1 = v :: (List.finRange n).drop (v.1 + 1) := by
          have hlen : v.1 < (List.finRange n).length := by simp [v.2]
          rw [← List.cons_getElem_drop_succ (h := hlen)]
          simp
        rw [hdrop_v, List.flatMap_cons, List.append_assoc, List.append_assoc] at hstep3
        have hnv : n - v.1 = (n - v.1 - 1) + 1 := by omega
        rw [hnv, repeatBlock_succ'] at hstep3
        have hstep3a : false :: false :: (List.replicate M true ++ repeatBlock M (n - v.1 - 1)) <+
            segs v ++ ((((List.finRange n).drop (v.1 + 1)).flatMap fun j ↦
              prefs j ++ segs j) ++ tail) := by
          have h' : false :: false :: (List.replicate M true ++ repeatBlock M (n - v.1 - 1)) <+
              prefs v ++ (segs v ++ ((((List.finRange n).drop (v.1 + 1)).flatMap fun j ↦
                prefs j ++ segs j) ++ tail)) := by
            simpa [zeroOnesBlock, List.append_assoc] using hstep3
          exact sublist_append_right_of_not_mem_head h' (hnp v)
        have hstep4 : repeatBlock M (n - v.1 - 1) ++ zeroOnesBlock M <+
            (((List.finRange n).drop (v.1 + 1)).flatMap fun j ↦ prefs j ++ segs j) ++ tail := by
          have h4 := sublist_two_false_tail_right hstep3a hv_c1
          have hcomm : zeroOnesBlock M ++ repeatBlock M (n - v.1 - 1) =
              repeatBlock M (n - v.1 - 1) ++ zeroOnesBlock M := by
            rw [← repeatBlock_succ', ← repeatBlock_succ]
          rw [← hcomm]
          simpa [zeroOnesBlock, List.append_assoc] using h4
        -- Step 5: eliminate `repeatBlock M (n - v.1 - 1)`:
        have hstep5 := sublist_of_suffix_blocks prefs segs tail hnp hmid hct (n - v.1 - 1)
          (v.1 + 1) (by omega) _ hstep4
        rw [show v.1 + 1 + (n - v.1 - 1) = n by omega,
          List.drop_of_length_le (by simp), List.flatMap_nil, List.nil_append] at hstep5
        -- Now `zeroOnesBlock M <+ tail`, so `M ≤ tail.count true`, giving `w.length ≥ n*(M+1) + M`!
        have htail_true : M ≤ tail.count true := by
          have := count_le_of_sublist hstep5 true
          simpa [zeroOnesBlock, List.count_replicate_self] using this
        have htail_len : M ≤ tail.length := htail_true.trans (List.count_le_length)
        have hw_lb : n * (M + 1) + M ≤ w.length := by
          have hw_l : w.length = (∑ i : Fin n, ((prefs i).length + (segs i).length)) +
              tail.length := by
            rw [hw_eq, List.length_append, List.length_flatMap]
            congr 1
            rw [← Fin.sum_univ_def]
            refine Finset.sum_congr rfl fun i _ ↦ List.length_append
          have h1 : n * (M + 1) ≤ ∑ i : Fin n, ((prefs i).length + (segs i).length) := by
            have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
              ((Nat.le_add_right (M + 1) _).trans (hlen_segs i)).trans
                (Nat.le_add_left (segs i).length (prefs i).length)
            simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
          omega
        dsimp only at hw_len
        omega
      -- Convert `idxCov` to a vertex cover `S₀ ⊆ vs.toFinset` of size `≤ x.k`, then pad to `x.k`!
      let S₀ : Finset ℕ := idxCov.image fun i ↦ vs.getD i.1 0
      have hS₀_sub : S₀ ⊆ vs.toFinset := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        rw [List.getD_eq_getElem _ _ i.2, List.mem_toFinset]
        exact List.getElem_mem i.2
      have hS₀_card : S₀.card ≤ x.k :=
        Finset.card_image_le.trans (hk_val ▸ hcard_idx)
      -- Pad `S₀` to size `x.k` inside `vs.toFinset` (possible since `x.k ≤ n = vs.toFinset.card`):
      have hrem_card : x.k - S₀.card ≤ (vs.toFinset \ S₀).card := by
        rw [Finset.card_sdiff_of_subset hS₀_sub,
          List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
        dsimp only [n, vs] at hk_le_n
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrem_card
      have hdisj_ST : Disjoint S₀ T :=
        Finset.disjoint_left.mpr fun a ha hT ↦ (Finset.mem_sdiff.mp (hT_sub hT)).2 ha
      refine ⟨S₀ ∪ T, fun v hv ↦ ?_, fun u hu v hv hadj ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hv with h1 | h2
        · exact Graph.mem_distinctVertices.mp (List.mem_toFinset.mp (hS₀_sub h1))
        · exact Graph.mem_distinctVertices.mp (List.mem_toFinset.mp
            (Finset.mem_sdiff.mp (hT_sub h2)).1)
      · obtain ⟨iu, hiu_lt, hiu_eq⟩ :=
          List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hu)
        obtain ⟨iv, hiv_lt, hiv_eq⟩ :=
          List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hv)
        have hne_i : iu ≠ iv := fun h ↦ by subst h; exact hadj.ne (hiu_eq.symm.trans hiv_eq)
        have hget_u : vs.getD iu 0 = u := by rw [List.getD_eq_getElem _ _ hiu_lt, hiu_eq]
        have hget_v : vs.getD iv 0 = v := by rw [List.getD_eq_getElem _ _ hiv_lt, hiv_eq]
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · rcases hcov_idx ⟨iu, hiu_lt⟩ ⟨iv, hiv_lt⟩ hlt (by rwa [hget_u, hget_v]) with h1 | h2
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨iu, hiu_lt⟩, h1, hget_u⟩))
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨iv, hiv_lt⟩, h2, hget_v⟩))
        · rcases hcov_idx ⟨iv, hiv_lt⟩ ⟨iu, hiu_lt⟩ hgt
            (by rw [hget_u, hget_v]; exact hadj.symm) with h1 | h2
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨iv, hiv_lt⟩, h1, hget_v⟩))
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨iu, hiu_lt⟩, h2, hget_u⟩))
      · rw [Finset.card_union_of_disjoint hdisj_ST, hT_card]; omega

/-! ### 4. Polynomial-Time Computability and `BinarySCS_npHard` -/

private theorem computableInPolyTime_zeroOnesBlock :
    ComputableInPolyTime zeroOnesBlock encUnary encBits := by
  unfold zeroOnesBlock
  have hrep : ComputableInPolyTime (fun M : ℕ ↦ List.replicate M true) encUnary encBits :=
    ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ ↦ rfl
  exact ComputableInPolyTime.listToBits.comp
    ((ComputableInPolyTime.const false).cons' (ComputableInPolyTime.bitsToList.comp hrep))

private theorem computableInPolyTime_repeatBlock {γ : Type} {enc : γ ↪ List Bool}
    {M r : γ → ℕ}
    (hM : ComputableInPolyTime M enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x ↦ repeatBlock (M x) (r x)) enc encBits := by
  unfold repeatBlock
  refine ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hr) ?_
  exact computableInPolyTime_zeroOnesBlock.comp (hM.comp (ComputableInPolyTime.fst enc encUnary))

private theorem computableInPolyTime_bitsAppend {γ : Type} {enc : γ ↪ List Bool}
    {a b : γ → List Bool}
    (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x ↦ a x ++ b x) enc encBits :=
  ComputableInPolyTime.listToBits.comp
    ((ComputableInPolyTime.listAppend encBool).comp
      ((ComputableInPolyTime.bitsToList.comp ha).prod
        (ComputableInPolyTime.bitsToList.comp hb)))

private theorem computableInPolyTime_edgeSCSString {γ : Type} {enc : γ ↪ List Bool}
    {n M u v : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x ↦ edgeSCSString (n x) (M x) (u x) (v x)) enc encBits := by
  unfold edgeSCSString
  have h1 := computableInPolyTime_repeatBlock hM hu
  have h2 := computableInPolyTime_bitsAppend h1 (ComputableInPolyTime.const [false])
  have hmid := computableInPolyTime_repeatBlock hM
    (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_sub' hv hu)
      (ComputableInPolyTime.const 1))
  have h3 := computableInPolyTime_bitsAppend h2 hmid
  have h4 := computableInPolyTime_bitsAppend h3 (ComputableInPolyTime.const [false])
  have htail := computableInPolyTime_repeatBlock hM (ComputableInPolyTime.unary_sub' hn hv)
  exact computableInPolyTime_bitsAppend h4 htail

private theorem computableInPolyTime_vertexCoverToBinarySCS :
    ComputableInPolyTime vertexCoverToBinarySCS encVertexCoverInstance encBinarySCSInstance := by
  have hvs : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := (ComputableInPolyTime.length_list encNat).comp hvs
  have hk : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        scsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.k)
      encVertexCoverInstance encUnary :=
    computableInPolyTime_scsCapBinaryToUnary
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)) (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        decide (x.graph.distinctVertices.length <
          scsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.k))
      encVertexCoverInstance encBool :=
    ComputableInPolyTime.unary_lt' hn hk
  have hM : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        scsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.k + 1)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)
  have hbb : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        repeatBlock (scsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.k + 1)
          x.graph.distinctVertices.length)
      encVertexCoverInstance encBits :=
    computableInPolyTime_repeatBlock hM hn
  have hrangeN := ComputableInPolyTime.range.comp hn
  have hedgeStrings : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        let vs := x.graph.distinctVertices
        let n := vs.length
        let M := scsCapBinaryToUnary (n + 1) x.k + 1
        (List.range n).flatMap fun u ↦
          ((List.range n).filter fun v ↦
            decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v ↦
            edgeSCSString n M u v)
      encVertexCoverInstance (encList encBits) := by
    refine ComputableInPolyTime.flatMapWithInput hrangeN ?_
    have hfilt : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ ↦
          (List.range p.1.graph.distinctVertices.length).filter fun v ↦
            decide (p.2 < v) &&
              p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                (p.1.graph.distinctVertices.getD v 0))
        (encPair encVertexCoverInstance encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrangeN.comp (ComputableInPolyTime.fst encVertexCoverInstance encUnary)) ?_
      have hx : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encVertexCoverInstance encUnary) encUnary) encVertexCoverInstance :=
        (ComputableInPolyTime.fst encVertexCoverInstance encUnary).comp
          (ComputableInPolyTime.fst _ _)
      have hu : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd encVertexCoverInstance encUnary).comp
          (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hlt := ComputableInPolyTime.unary_lt' hu hv
      have hgu := ComputableInPolyTime.listGetDWithInput (hvs.comp hx) hu 0
      have hgv := ComputableInPolyTime.listGetDWithInput (hvs.comp hx) hv 0
      have hadj := Graph.computableInPolyTime_adjBool_comp
        (encVertexCoverInstance_graph_polyTime hx) hgu hgv
      exact ComputableInPolyTime.bool_and.comp (hlt.prod hadj)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hx : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encVertexCoverInstance encUnary) encUnary) encVertexCoverInstance :=
      (ComputableInPolyTime.fst encVertexCoverInstance encUnary).comp
        (ComputableInPolyTime.fst _ _)
    have hu : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encVertexCoverInstance encUnary).comp
        (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact computableInPolyTime_edgeSCSString (hn.comp hx) (hM.comp hx) hu hv
  have hstrs : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        let vs := x.graph.distinctVertices
        let n := vs.length
        let M := scsCapBinaryToUnary (n + 1) x.k + 1
        repeatBlock M n ::
          (List.range n).flatMap fun u ↦
            ((List.range n).filter fun v ↦
              decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v ↦
              edgeSCSString n M u v)
      encVertexCoverInstance (encList encBits) :=
    hbb.cons' hedgeStrings
  have hbudget : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        x.graph.distinctVertices.length *
          (scsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.k + 1 + 1) +
          scsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.k)
      encVertexCoverInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 1)))
        hk)
  have hmain := encBinarySCSInstance_mk_polyTime hstrs hbudget
  have hite := ComputableInPolyTime.ite' hcond
    (ComputableInPolyTime.const (⟨[[false]], 0⟩ : BinarySCSInstance)) hmain
  have heq : (fun x : VertexCoverInstance ↦
      if decide (x.graph.distinctVertices.length <
          scsCapBinaryToUnary (x.graph.distinctVertices.length + 1) x.k) = true then
        (⟨[[false]], 0⟩ : BinarySCSInstance)
      else
        let vs := x.graph.distinctVertices
        let n := vs.length
        let k := scsCapBinaryToUnary (n + 1) x.k
        let M := k + 1
        ⟨repeatBlock M n ::
          (List.range n).flatMap (fun u ↦
            ((List.range n).filter fun v ↦
              decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v ↦
              edgeSCSString n M u v),
         n * (M + 1) + k⟩) = vertexCoverToBinarySCS := by
    funext x
    dsimp only [vertexCoverToBinarySCS]
    simp only [decide_eq_true_eq]
  rw [← heq]
  exact hite

/-- Binary **Shortest Common Supersequence** (`BinarySCS`) is `NP`-hard (`paper.tex:818, 1394`;
Räihä–Ukkonen 1981). -/
theorem BinarySCS_npHard : NPHard encBinarySCSInstance BinarySCS :=
  VertexCover_npHard.trans
    ⟨vertexCoverToBinarySCS, computableInPolyTime_vertexCoverToBinarySCS,
      vertexCoverToBinarySCS_mem_iff⟩

end Papers.arxiv_2604_15274
