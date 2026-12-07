module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2607_27159.ZamirDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-walk engine for Zamir's bounded-degree list-coloring algorithm

This module implements input normalization (`normListColor`), integer-fraction bounded-degree
checks (`isFracBounded`), fixed-width bit-chunk decoding (`decodeChunk`, `dropB`), and the
stackless branch walk (`zamirWalkStep`, `zamirWalk`) used by the inductive step of Zamir's
Theorem 5 (`thm:zamir`).

## Main definitions

* `Papers.arxiv_2607_27159.normListColor`: normalizes a `ListColorInstance` to exact shape
  `n × k` without changing list-colorability.
* `Papers.arxiv_2607_27159.isFracBounded`: polynomial-time check that at least `n / M` vertices
  have degree at most `Δ`.
* `Papers.arxiv_2607_27159.decodeChunk`, `Papers.arxiv_2607_27159.dropB`: fixed-width
  branch-index chunk decoding on binary words.
* `Papers.arxiv_2607_27159.zamirWalk`: `L_max`-step polynomial-time deterministic walk decoding
  one branching trajectory of Zamir's inductive step without an explicit recursion stack.

## Main results

* `Papers.arxiv_2607_27159.zamirWalk_sound`, `Papers.arxiv_2607_27159.zamirWalk_complete`:
  exact soundness and completeness of the branch-index walk.
* `Papers.arxiv_2607_27159.zamirWalk_type1_isFracBounded`: Type-1 leaves are
  `(1 / M_β, Δ)`-bounded.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Input normalization and `(1/M, Δ)`-boundedness -/

/-- Normalize a `ListColorInstance` so `lists` has exact length `G.n` and every entry has exact
length `k`, preserving `HasListColoringAdj k`. -/
def normListColor (k : ℕ) (inst : ListColorInstance) : ListColorInstance where
  G := inst.G
  lists := (List.range inst.G.n).map fun u =>
    (List.range k).map fun c => (inst.lists.getD u []).getD c false

/-- Graph field of `normListColor`. -/
@[simp] theorem normListColor_G (k : ℕ) (inst : ListColorInstance) :
    (normListColor k inst).G = inst.G := by rfl

/-- Lists field of `normListColor`. -/
theorem normListColor_lists (k : ℕ) (inst : ListColorInstance) :
    (normListColor k inst).lists =
      (List.range inst.G.n).map fun u =>
        (List.range k).map fun c => (inst.lists.getD u []).getD c false := by rfl

/-- Shape guarantees for `normListColor`. -/
theorem normListColor_wf (k : ℕ) (inst : ListColorInstance) :
    (normListColor k inst).lists.length = inst.G.n ∧
    ∀ l ∈ (normListColor k inst).lists, l.length = k := by
  refine ⟨by simp [normListColor_lists], fun l hl => ?_⟩
  rw [normListColor_lists, List.mem_map] at hl
  rcases hl with ⟨_, _, rfl⟩
  simp

/-- Normalization preserves `HasListColoringAdj k`. -/
theorem hasListColoringAdj_normListColor_iff (k : ℕ) (inst : ListColorInstance) :
    HasListColoringAdj k (normListColor k inst) ↔ HasListColoringAdj k inst := by
  rw [hasListColoringAdj_iff, hasListColoringAdj_iff, hasListColoring_iff, hasListColoring_iff]
  have hL : ∀ (u : Fin inst.G.n) (c : Fin k),
      c ∈ colorListOf k (normListColor k inst) u ↔ c ∈ colorListOf k inst u := by
    intro u c
    have h1 := mem_colorListOf_iff (k := k) (inst := normListColor k inst) (u := u) (c := c)
    have h2 := mem_colorListOf_iff (k := k) (inst := inst) (u := u) (c := c)
    rw [h1, h2, normListColor_lists,
      List.getD_eq_getElem ((List.range inst.G.n).map _) [] (by simp [u.isLt]),
      List.getElem_map, List.getElem_range,
      List.getD_eq_getElem ((List.range k).map _) false (by simp [c.isLt]),
      List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨col, hcol⟩
    exact ⟨col, fun u => (hL u (col u)).mp (hcol u)⟩
  · rintro ⟨col, hcol⟩
    exact ⟨col, fun u => (hL u (col u)).mpr (hcol u)⟩

/-- `normListColor k` is polynomial-time computable. -/
theorem computableInPolyTime_normListColor (k : ℕ) :
    ComputableInPolyTime (normListColor k) encListColorInstance encListColorInstance := by
  have hG := computableInPolyTime_listColor_G
  have hL := computableInPolyTime_listColor_lists
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hrow : ComputableInPolyTime
      (fun p : ListColorInstance × ℕ =>
        (List.range k).map fun c => (p.1.lists.getD p.2 []).getD c false)
      (encPair encListColorInstance encUnary) encBits :=
    mapToBitsWithInput (const (List.range k))
      (bitsGetDWithInput
        (listGetDWithInput (hL.comp (fst _ _ |>.comp (fst _ _)))
          (snd _ _ |>.comp (fst _ _)) [])
        (snd _ _) false)
  have hnewL := mapWithInput (f := fun (inst : ListColorInstance) (u : ℕ) =>
      (List.range k).map fun c => (inst.lists.getD u []).getD c false) (unary_range' hn) hrow
  exact (hG.prod hnewL).of_enc_eq fun inst => by
    rw [encListColorInstance_apply, normListColor_G, normListColor_lists]; rfl

/-- Integer-fraction bounded-degree check: `G.n ≤ M * |{u : deg_G(u) ≤ Δ}|`. -/
def isFracBounded (M Δ : ℕ) (G : AdjGraph) : Bool :=
  decide (G.n ≤ M * ((List.range G.n).filter fun u =>
    decide (degInMask G (List.replicate G.n true) u ≤ Δ)).length)

/-- Characterization of `isFracBounded`. -/
theorem isFracBounded_eq_true_iff (M Δ : ℕ) (G : AdjGraph) :
    isFracBounded M Δ G = true ↔
      G.n ≤ M * (Finset.univ.filter fun u : Fin G.n => G.toSimpleGraph.degree u ≤ Δ).card := by
  rw [isFracBounded, decide_eq_true_eq]
  have hlen : ((List.range G.n).filter fun u =>
      decide (degInMask G (List.replicate G.n true) u ≤ Δ)).length =
      (Finset.univ.filter fun u : Fin G.n => G.toSimpleGraph.degree u ≤ Δ).card := by
    let bs := (List.range G.n).map fun u =>
      decide (degInMask G (List.replicate G.n true) u ≤ Δ)
    have h1 : ((List.range G.n).filter fun u =>
        decide (degInMask G (List.replicate G.n true) u ≤ Δ)).length = bitWeight bs := by
      have haux : ∀ (l : List ℕ) (p : ℕ → Bool), (l.filter p).length = bitWeight (l.map p) := by
        intro l p
        induction l with
        | nil => simp [bitWeight_nil]
        | cons a l ih =>
          rw [List.filter_cons, List.map_cons, bitWeight_cons]
          cases p a
          · simp [ih]
          · simp [ih]; omega
      exact haux (List.range G.n) _
    rw [h1, bitWeight_eq_card_setOfBits (n := G.n) (by simp [bs])]
    congr 1; ext u
    rw [mem_setOfBits_iff]
    simp only [bs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getD_eq_getElem _ false (by simp [u.isLt]), List.getElem_map, List.getElem_range,
      decide_eq_true_eq, degInMask_all_eq_degree G u.isLt, Fin.eta]
  rw [hlen]

/-- `IsAlphaDeltaBounded` with `1 / M ≤ α` implies `isFracBounded M Δ G = true`. -/
theorem isFracBounded_of_isAlphaDeltaBounded {M Δ : ℕ} (hM : 1 ≤ M) {α : ℝ}
    (hα : (1 : ℝ) / M ≤ α) {G : AdjGraph} (hbd : IsAlphaDeltaBounded G.toSimpleGraph α Δ) :
    isFracBounded M Δ G = true := by
  rw [isFracBounded_eq_true_iff]
  rw [isAlphaDeltaBounded_iff, Fintype.card_fin] at hbd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (1 : ℝ) / M * (G.n : ℝ) ≤
      ((Finset.univ.filter fun u : Fin G.n => G.toSimpleGraph.degree u ≤ Δ).card : ℝ) :=
    (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg G.n)).trans hbd
  have h2 : (G.n : ℝ) ≤
      (M : ℝ) * ((Finset.univ.filter fun u : Fin G.n => G.toSimpleGraph.degree u ≤
        Δ).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hMpos.le
    rwa [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul] at hmul
  exact_mod_cast h2

/-- `isFracBounded M Δ` is polynomial-time computable. -/
theorem computableInPolyTime_isFracBounded (M Δ : ℕ) :
    ComputableInPolyTime (isFracBounded M Δ) AdjGraph.encAdjGraph encBool := by
  have hn := computableInPolyTime_adjGraph_n_unary
  have hall := (bitsReplicate true).comp hn
  have hdeg : ComputableInPolyTime
      (fun p : AdjGraph × ℕ => decide (degInMask p.1 (List.replicate p.1.n true) p.2 ≤ Δ))
      (encPair AdjGraph.encAdjGraph encUnary) encBool :=
    (unary_le'
      (computableInPolyTime_degInMask.comp
        (((fst _ _).prod (hall.comp (fst _ _))).prod (snd _ _)))
      (const Δ)).of_enc_eq fun _ => rfl
  have hfilt := filterWithInput (test := fun (G : AdjGraph) (u : ℕ) =>
      decide (degInMask G (List.replicate G.n true) u ≤ Δ)) (unary_range' hn) hdeg
  have hcnt := (ComputableInLogSpace.listLength (encOut :=
    encUnary)).computableInPolyTime.comp hfilt
  exact (unary_le' hn (unary_mul.comp ((const M).prod hcnt))).of_enc_eq fun G => by
    dsimp only [Function.comp_apply, isFracBounded]

/-! ### Fixed-width bit-chunk decoding for branch enumeration -/

/-- Read the low `b` bits of a little-endian bitvector as a natural number `< 2 ^ b`. -/
def decodeChunk (b : ℕ) (bs : List Bool) : ℕ :=
  match b with
  | 0 => 0
  | b' + 1 => (bs.headD false).toNat + 2 * decodeChunk b' bs.tail

/-- Drop `b` bits from the front of a bitvector (`List.tail^[b]`). -/
def dropB (b : ℕ) (bs : List Bool) : List Bool :=
  match b with
  | 0 => bs
  | b' + 1 => dropB b' bs.tail

/-- `decodeChunk b bs` is strictly less than `2 ^ b`. -/
theorem decodeChunk_lt (b : ℕ) (bs : List Bool) : decodeChunk b bs < 2 ^ b := by
  induction b generalizing bs with
  | zero => simp [decodeChunk]
  | succ b ih =>
    simp only [decodeChunk, pow_succ']
    have h1 : (bs.headD false).toNat ≤ 1 := by cases bs.headD false <;> decide
    have h2 := ih bs.tail
    omega

/-- `dropB b bs` never increases bitvector length. -/
theorem length_dropB_le (b : ℕ) (bs : List Bool) : (dropB b bs).length ≤ bs.length := by
  induction b generalizing bs with
  | zero => exact le_rfl
  | succ b ih =>
    exact (ih bs.tail).trans (by cases bs <;> simp)

/-- Decoding and dropping `b` bits from `Nat.bits (c + 2 ^ b * r)` recovers `(c, Nat.bits r)`. -/
theorem decodeChunk_dropB_bits (b : ℕ) :
    ∀ (c r : ℕ), c < 2 ^ b →
      decodeChunk b (Nat.bits (c + 2 ^ b * r)) = c ∧
      dropB b (Nat.bits (c + 2 ^ b * r)) = Nat.bits r := by
  induction b with
  | zero =>
    intro c r hc
    have hc0 : c = 0 := by simpa using hc
    subst hc0; simp [decodeChunk, dropB]
  | succ b ih =>
    intro c r hc
    have hc' : c / 2 < 2 ^ b := by rw [pow_succ'] at hc; omega
    have hsplit : c + 2 ^ (b + 1) * r = c % 2 + 2 * (c / 2 + 2 ^ b * r) := by
      have hdm := Nat.div_add_mod c 2
      rw [pow_succ']; linarith
    by_cases hz : c + 2 ^ (b + 1) * r = 0
    · have hc0 : c = 0 := by omega
      have hr0 : r = 0 := by
        have hpos : 0 < 2 ^ (b + 1) := Nat.two_pow_pos _
        nlinarith
      subst hc0; subst hr0
      have h0 := ih 0 0 (Nat.two_pow_pos b)
      simp only [Nat.mul_zero, add_zero, Nat.zero_bits] at h0 ⊢
      simp [decodeChunk, dropB, h0.1, h0.2]
    · have hbits : Nat.bits (c + 2 ^ (b + 1) * r) =
          decide (c % 2 = 1) :: Nat.bits (c / 2 + 2 ^ b * r) := by
        have hpos : c % 2 + 2 * (c / 2 + 2 ^ b * r) ≠ 0 := hsplit ▸ hz
        rw [hsplit]
        rcases Nat.mod_two_eq_zero_or_one c with hm | hm
        · rw [hm, zero_add]
          have hmne : c / 2 + 2 ^ b * r ≠ 0 := by omega
          have hba := Nat.bits_append_bit (c / 2 + 2 ^ b * r) false (fun h0 => absurd h0 hmne)
          simpa [Nat.bit_false] using hba
        · rw [hm]
          have hba := Nat.bits_append_bit (c / 2 + 2 ^ b * r) true (fun _ => rfl)
          simpa [Nat.bit_true, add_comm] using hba
      rw [hbits]
      have hrec := ih (c / 2) r hc'
      simp only [decodeChunk, dropB, List.headD_cons, List.tail_cons, hrec.1, hrec.2, and_true]
      rcases Nat.mod_two_eq_zero_or_one c with hm | hm <;> simp [hm] <;> omega

/-- Any length-`L` sequence of chunks `< 2 ^ b` is realized by some `idx < 2 ^ (b * L)`. -/
theorem exists_idx_of_chunks (b : ℕ) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, c < 2 ^ b) →
      ∃ idx < 2 ^ (b * cs.length),
        ∀ s (hs : s < cs.length), decodeChunk b ((dropB b)^[s] (Nat.bits idx)) = cs[s]'hs := by
  intro cs
  induction cs with
  | nil => intro _; exact ⟨0, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons c cs ih =>
    intro hcs
    have hc : c < 2 ^ b := hcs c List.mem_cons_self
    obtain ⟨idx', hidx', hrec⟩ := ih fun x hx => hcs x (List.mem_cons_of_mem c hx)
    refine ⟨c + 2 ^ b * idx', ?_, ?_⟩
    · rw [List.length_cons, Nat.mul_succ, pow_add]
      have : idx' + 1 ≤ 2 ^ (b * cs.length) := hidx'
      have hmul : 2 ^ b * (idx' + 1) ≤ 2 ^ b * 2 ^ (b * cs.length) := Nat.mul_le_mul_left _ this
      have hcomm : 2 ^ (b * cs.length) * 2 ^ b = 2 ^ b * 2 ^ (b * cs.length) := mul_comm _ _
      nlinarith
    · intro s hs
      obtain ⟨hd, hdrop⟩ := decodeChunk_dropB_bits b c idx' hc
      cases s with
      | zero => simpa using hd
      | succ s =>
        rw [Function.iterate_succ_apply, hdrop]
        exact hrec s (by simpa using hs)

/-- `decodeChunk b` is polynomial-time computable in unary. -/
theorem computableInPolyTime_decodeChunk (b : ℕ) :
    ComputableInPolyTime (decodeChunk b) encBits encUnary := by
  induction b with
  | zero => exact (const 0).of_enc_eq fun _ => rfl
  | succ b ih =>
    have hhead : ComputableInPolyTime (fun bs : List Bool => (bs.headD false).toNat)
        encBits encUnary :=
      bool_toUnary.comp (ComputableInLogSpace.bitsHeadD false).computableInPolyTime
    have htail := ih.comp bitsTail
    exact (unary_add' hhead (unary_mul.comp ((const 2).prod htail))).of_enc_eq fun bs => by
      dsimp only [Function.comp_apply, decodeChunk]

/-- `dropB b` is polynomial-time computable. -/
theorem computableInPolyTime_dropB (b : ℕ) :
    ComputableInPolyTime (dropB b) encBits encBits := by
  induction b with
  | zero => exact id'.of_enc_eq fun _ => rfl
  | succ b ih => exact (ih.comp bitsTail).of_enc_eq fun _ => rfl

/-! ### Stackless branching walk (`zamirWalkStep`, `zamirWalk`) -/

/-- State carried by one branching trajectory of Zamir's inductive step:
`((active, lists), (remBits, ok))`. -/
abbrev WalkState := (List Bool × List (List Bool)) × (List Bool × Bool)

/-- Canonical encoding of `WalkState`. -/
def encWalkState : WalkState ↪ List Bool :=
  encPair (encPair encBits (encList encBits)) (encPair encBits encBool)

/-- Explicit encoding equality for `encWalkState`. -/
theorem encWalkState_apply (st : WalkState) :
    encWalkState st =
      encPair (encPair encBits (encList encBits)) (encPair encBits encBool) st := by rfl

/-- Indicator bitvector of vertices in `I_mask` whose active degree is at most `Δ`. -/
def lowInIMask (G : AdjGraph) (I_mask active : List Bool) (Δ : ℕ) : List Bool :=
  (List.range G.n).map fun v =>
    I_mask.getD v false && active.getD v false && decide (degInMask G active v ≤ Δ)

/-- Indicator bitvector of vertices in `I_mask` whose active degree equals `Δ + 1`. -/
def curInIMask (G : AdjGraph) (I_mask active : List Bool) (Δ : ℕ) : List Bool :=
  (List.range G.n).map fun v =>
    I_mask.getD v false && active.getD v false && decide (degInMask G active v = Δ + 1)

/-- Type-1 termination predicate: `G.n ≤ M_β * |I_low|`. -/
def isWalkType1 (M_β Δ : ℕ) (G : AdjGraph) (I_mask active : List Bool) : Bool :=
  decide (G.n ≤ M_β * bitWeight (lowInIMask G I_mask active Δ))

/-- Find the first active vertex outside `I_mask` having at least `D` neighbors in `I_cur`,
returning `G.n` if none exists (Type-2 leaf). -/
def findHighBranchVertex (Δ D : ℕ) (G : AdjGraph) (I_mask active : List Bool) : ℕ :=
  let iCur := curInIMask G I_mask active Δ
  ((List.range G.n).filter fun w =>
    active.getD w false && !I_mask.getD w false && decide (D ≤ degInMask G iCur w)).headD G.n

/-- One deterministic step of the stackless branch walk for Zamir's inductive step. -/
def zamirWalkStep (k Δ M_β D b : ℕ) (par : AdjGraph × List Bool) (st : WalkState) : WalkState :=
  let G := par.1
  let I_mask := par.2
  let active := st.1.1
  let lists := st.1.2
  let rem := st.2.1
  let ok := st.2.2
  if !ok || isWalkType1 M_β Δ G I_mask active then st
  else
    let w := findHighBranchVertex Δ D G I_mask active
    if decide (w = G.n) then st
    else
      let c := decodeChunk b rem
      let rem' := dropB b rem
      if decide (c < k) && (lists.getD w []).getD c false then
        let active' := setBit active w false
        let lists' := (List.range G.n).map fun u =>
          if adjBit G w u then setBit (lists.getD u []) c false else lists.getD u []
        ((active', lists'), (rem', true))
      else
        ((active, lists), (rem', false))

/-- Maximum branching depth `L_max = ⌈n / (M_β * D)⌉`. -/
def zamirMaxDepth (M_β D n : ℕ) : ℕ :=
  (n + M_β * D - 1) / (M_β * D)

/-- Execute `zamirMaxDepth M_β D inst.G.n` steps of `zamirWalkStep` on branch index `idx`. -/
def zamirWalk (k Δ M_β D b : ℕ) (inst : ListColorInstance) (I_mask : List Bool) (idx : ℕ) :
    WalkState :=
  (zamirWalkStep k Δ M_β D b (inst.G, I_mask))^[zamirMaxDepth M_β D inst.G.n]
    ((List.replicate inst.G.n true, inst.lists), (Nat.bits idx, true))

/-- Extract the induced active `ListColorInstance` from a final `WalkState`. -/
def walkInducedInstance (G : AdjGraph) (st : WalkState) : ListColorInstance :=
  induceListColor ⟨G, st.1.2⟩ ((List.range G.n).filter fun u => st.1.1.getD u false)

/-- Indicator bitvector of `I_cur` indexed by the active vertices of `walkInducedInstance`. -/
def walkInducedICur (Δ : ℕ) (G : AdjGraph) (I_mask : List Bool) (st : WalkState) : List Bool :=
  let activeVs := (List.range G.n).filter fun u => st.1.1.getD u false
  let iCur := curInIMask G I_mask st.1.1 Δ
  activeVs.map fun u => iCur.getD u false

/-! ### Polynomial-time certificates for `zamirWalk` -/

private abbrev walkInEnc : (AdjGraph × List Bool) × List Bool ↪ List Bool :=
  encPair (encPair AdjGraph.encAdjGraph encBits) encBits

private theorem walkIn_G :
    ComputableInPolyTime (fun p : (AdjGraph × List Bool) × List Bool => p.1.1)
      walkInEnc AdjGraph.encAdjGraph :=
  (fst _ _).comp (fst _ _)

private theorem walkIn_I :
    ComputableInPolyTime (fun p : (AdjGraph × List Bool) × List Bool => p.1.2)
      walkInEnc encBits :=
  (snd _ _).comp (fst _ _)

private theorem walkIn_A :
    ComputableInPolyTime (fun p : (AdjGraph × List Bool) × List Bool => p.2)
      walkInEnc encBits :=
  snd _ _

private theorem walkIn_n :
    ComputableInPolyTime (fun p : (AdjGraph × List Bool) × List Bool => p.1.1.n)
      walkInEnc encUnary :=
  computableInPolyTime_adjGraph_n_unary.comp walkIn_G

private theorem computableInPolyTime_lowInIMask (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × List Bool => lowInIMask p.1.1 p.1.2 p.2 Δ)
      walkInEnc encBits := by
  have hcell : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ =>
        q.1.1.2.getD q.2 false && q.1.2.getD q.2 false && decide (degInMask q.1.1.1 q.1.2 q.2 ≤ Δ))
      (encPair walkInEnc encUnary) encBool :=
    (bool_and'
      (bool_and'
        (bitsGetDWithInput (walkIn_I.comp (fst walkInEnc encUnary)) (snd walkInEnc encUnary) false)
        (bitsGetDWithInput (walkIn_A.comp (fst walkInEnc encUnary)) (snd walkInEnc encUnary) false))
      (unary_le'
        (computableInPolyTime_degInMask.comp
          (((walkIn_G.comp (fst walkInEnc encUnary)).prod
            (walkIn_A.comp (fst walkInEnc encUnary))).prod (snd walkInEnc encUnary)))
        (const Δ))).of_enc_eq fun _ => rfl
  exact (mapToBitsWithInput (unary_range' walkIn_n) hcell).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_curInIMask (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × List Bool => curInIMask p.1.1 p.1.2 p.2 Δ)
      walkInEnc encBits := by
  have hcell : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ =>
        q.1.1.2.getD q.2 false && q.1.2.getD q.2 false &&
          decide (degInMask q.1.1.1 q.1.2 q.2 = Δ + 1))
      (encPair walkInEnc encUnary) encBool :=
    (bool_and'
      (bool_and'
        (bitsGetDWithInput (walkIn_I.comp (fst walkInEnc encUnary)) (snd walkInEnc encUnary) false)
        (bitsGetDWithInput (walkIn_A.comp (fst walkInEnc encUnary)) (snd walkInEnc encUnary) false))
      (unary_beq
        (computableInPolyTime_degInMask.comp
          (((walkIn_G.comp (fst walkInEnc encUnary)).prod
            (walkIn_A.comp (fst walkInEnc encUnary))).prod (snd walkInEnc encUnary)))
        (const (Δ + 1)))).of_enc_eq fun q => by
          dsimp only [Function.comp_apply, beq_iff_eq]
          cases h : decide (degInMask q.1.1.1 q.1.2 q.2 = Δ + 1) <;> simp_all
  exact (mapToBitsWithInput (unary_range' walkIn_n) hcell).of_enc_eq fun _ => rfl

/-- `isWalkType1 M_β Δ` is polynomial-time computable. -/
theorem computableInPolyTime_isWalkType1 (M_β Δ : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × List Bool => isWalkType1 M_β Δ p.1.1 p.1.2 p.2)
      (encPair (encPair AdjGraph.encAdjGraph encBits) encBits) encBool := by
  have hw := computableInPolyTime_bitWeight.comp (computableInPolyTime_lowInIMask Δ)
  exact (unary_le' walkIn_n (unary_mul.comp ((const M_β).prod hw))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_findHighBranchVertex (Δ D : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × List Bool => findHighBranchVertex Δ D p.1.1 p.1.2 p.2)
      walkInEnc encUnary := by
  let enc := walkInEnc
  have hG := walkIn_G
  have hI := walkIn_I
  have hA := walkIn_A
  have hn := walkIn_n
  have hic := computableInPolyTime_curInIMask Δ
  have htest : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × List Bool) × ℕ =>
        q.1.2.getD q.2 false && !q.1.1.2.getD q.2 false &&
          decide (D ≤ degInMask q.1.1.1 (curInIMask q.1.1.1 q.1.1.2 q.1.2 Δ) q.2))
      (encPair enc encUnary) encBool :=
    (bool_and'
      (bool_and'
        (bitsGetDWithInput (hA.comp (fst enc encUnary)) (snd enc encUnary) false)
        (bool_not.comp (bitsGetDWithInput (hI.comp (fst enc encUnary)) (snd enc encUnary) false)))
      (unary_le' (const D)
        (computableInPolyTime_degInMask.comp
          (((hG.comp (fst enc encUnary)).prod (hic.comp (fst enc encUnary))).prod
            (snd enc encUnary))))).of_enc_eq fun _ => rfl
  have hfilt := filterWithInput (test := fun (p : (AdjGraph × List Bool) × List Bool) (w : ℕ) =>
      p.2.getD w false && !p.1.2.getD w false &&
        decide (D ≤ degInMask p.1.1 (curInIMask p.1.1 p.1.2 p.2 Δ) w)) (unary_range' hn) htest
  exact (listHeadDWithInput hfilt hn).of_enc_eq fun _ => rfl

/-- `zamirWalkStep` is polynomial-time computable. -/
theorem computableInPolyTime_zamirWalkStep (k Δ M_β D b : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × WalkState => zamirWalkStep k Δ M_β D b p.1 p.2)
      (encPair (encPair AdjGraph.encAdjGraph encBits) encWalkState) encWalkState := by
  let encP := encPair AdjGraph.encAdjGraph encBits
  let enc := encPair encP encWalkState
  have hpar : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.1)
      enc encP := fst _ _
  have hst : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.2)
      enc encWalkState := snd _ _
  have hG : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.1.1)
      enc AdjGraph.encAdjGraph := (fst _ _).comp hpar
  have hA : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.2.1.1)
      enc encBits := (fst _ _).comp ((fst _ _).comp hst)
  have hL : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.2.1.2)
      enc (encList encBits) := (snd _ _).comp ((fst _ _).comp hst)
  have hrem : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.2.2.1)
      enc encBits := (fst _ _).comp ((snd _ _).comp hst)
  have hok : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.2.2.2)
      enc encBool := (snd _ _).comp ((snd _ _).comp hst)
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hstop := bool_or.comp ((bool_not.comp hok).prod
    ((computableInPolyTime_isWalkType1 M_β Δ).comp (hpar.prod hA)))
  have hw := (computableInPolyTime_findHighBranchVertex Δ D).comp (hpar.prod hA)
  have hwn := unary_beq hw hn
  have hc := (computableInPolyTime_decodeChunk b).comp hrem
  have hrem' := (computableInPolyTime_dropB b).comp hrem
  have hvalid := bool_and' (unary_lt' hc (const k))
    (bitsGetDWithInput (listGetDWithInput hL hw []) hc false)
  have hA' := computableInPolyTime_setBit.comp (hA.prod (hw.prod (const false)))
  have hLcell : ComputableInPolyTime
      (fun q : ((AdjGraph × List Bool) × WalkState) × ℕ =>
        if adjBit q.1.1.1 (findHighBranchVertex Δ D q.1.1.1 q.1.1.2 q.1.2.1.1) q.2 then
          setBit (q.1.2.1.2.getD q.2 []) (decodeChunk b q.1.2.2.1) false
        else q.1.2.1.2.getD q.2 [])
      (encPair enc encUnary) encBits :=
    let hl := listGetDWithInput (hL.comp (fst enc encUnary)) (snd enc encUnary) []
    ((computableInPolyTime_adjBit.comp
      ((hG.comp (fst enc encUnary)).prod
        ((hw.comp (fst enc encUnary)).prod (snd enc encUnary)))).ite
      (computableInPolyTime_setBit.comp
        (hl.prod ((hc.comp (fst enc encUnary)).prod (const false))))
      hl).of_enc_eq fun _ => rfl
  have hL' := mapWithInput (f := fun (p : (AdjGraph × List Bool) × WalkState) (u : ℕ) =>
      if adjBit p.1.1 (findHighBranchVertex Δ D p.1.1 p.1.2 p.2.1.1) u then
        setBit (p.2.1.2.getD u []) (decodeChunk b p.2.2.1) false
      else p.2.1.2.getD u []) (unary_range' hn) hLcell
  have hbr1 : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × WalkState =>
        ((setBit p.2.1.1 (findHighBranchVertex Δ D p.1.1 p.1.2 p.2.1.1) false,
          (List.range p.1.1.n).map fun u =>
            if adjBit p.1.1 (findHighBranchVertex Δ D p.1.1 p.1.2 p.2.1.1) u then
              setBit (p.2.1.2.getD u []) (decodeChunk b p.2.2.1) false
            else p.2.1.2.getD u []),
         (dropB b p.2.2.1, true))) enc encWalkState :=
    ((hA'.prod hL').prod (hrem'.prod (const true))).of_enc_eq fun _ => rfl
  have hbr2 : ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × WalkState =>
        ((p.2.1.1, p.2.1.2), (dropB b p.2.2.1, false))) enc encWalkState :=
    ((hA.prod hL).prod (hrem'.prod (const false))).of_enc_eq fun _ => rfl
  exact (hstop.ite hst (hwn.ite hst (hvalid.ite hbr1 hbr2))).of_enc_eq fun p => by
    dsimp only [Function.comp_apply, zamirWalkStep, beq_iff_eq]
    split_ifs <;> simp_all

/-- Shape preservation under a single step of `zamirWalkStep`. -/
theorem zamirWalkStep_preserves {k Δ M_β D b : ℕ} {G : AdjGraph} {I_mask : List Bool}
    {st : WalkState} {remLen : ℕ}
    (hA : st.1.1.length = G.n) (hL : st.1.2.length = G.n)
    (hLw : ∀ l ∈ st.1.2, l.length ≤ k) (hR : st.2.1.length ≤ remLen)
    (hI : ∀ v < G.n, I_mask.getD v false = true → st.1.1.getD v false = true) :
    let st' := zamirWalkStep k Δ M_β D b (G, I_mask) st
    st'.1.1.length = G.n ∧ st'.1.2.length = G.n ∧
    (∀ l ∈ st'.1.2, l.length ≤ k) ∧ st'.2.1.length ≤ remLen ∧
    (∀ v < G.n, I_mask.getD v false = true → st'.1.1.getD v false = true) ∧
    (∀ u < G.n, st'.1.1.getD u false = true → st.1.1.getD u false = true) := by
  dsimp only [zamirWalkStep]
  split_ifs with h1 h2 h3
  · exact ⟨hA, hL, hLw, hR, hI, fun _ _ h => h⟩
  · exact ⟨hA, hL, hLw, hR, hI, fun _ _ h => h⟩
  · refine ⟨by rw [length_setBit, hA], by simp, ?_, (length_dropB_le b _).trans hR, ?_, ?_⟩
    · intro l hl
      rcases List.mem_map.mp hl with ⟨u, hu, rfl⟩
      have hu_lt : u < st.1.2.length := hL.symm ▸ List.mem_range.mp hu
      have hlu : (st.1.2.getD u []).length ≤ k := by
        rw [List.getD_eq_getElem _ [] hu_lt]
        exact hLw _ (List.getElem_mem hu_lt)
      split_ifs
      · rwa [length_setBit]
      · exact hlu
    · intro v hv hvI
      rw [getD_setBit (hA.symm ▸ hv)]
      split_ifs with hvw
      · subst hvw
        exfalso
        set flt := (List.range G.n).filter fun w =>
          st.1.1.getD w false && !I_mask.getD w false &&
            decide (D ≤ degInMask G (curInIMask G I_mask st.1.1 Δ) w)
        have hfind : findHighBranchVertex Δ D G I_mask st.1.1 = flt.headD G.n := rfl
        cases hflt : flt with
        | nil =>
          have : findHighBranchVertex Δ D G I_mask st.1.1 = G.n := by rw [hfind, hflt]; rfl
          exact h2 (decide_eq_true this)
        | cons x xs =>
          have hmem : x ∈ flt := hflt ▸ List.mem_cons_self
          have hcond := (List.mem_filter.mp hmem).2
          have hxw : findHighBranchVertex Δ D G I_mask st.1.1 = x := by rw [hfind, hflt]; rfl
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          rw [← hxw, hvI] at hcond
          exact absurd hcond.1.2 (by decide)
      · exact hI v hv hvI
    · intro u hu huA
      rw [getD_setBit (hA.symm ▸ hu)] at huA
      split_ifs at huA
      exact huA
  · exact ⟨hA, hL, hLw, (length_dropB_le b _).trans hR, hI, fun _ _ h => h⟩

/-- `zamirWalk` is polynomial-time computable on normalized `(inst, I_mask, idx)` triples. -/
theorem computableInPolyTime_zamirWalk (k Δ M_β D b : ℕ) :
    ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ => zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2)
      (encPair (encPair encListColorInstance encBits) encNat) encWalkState := by
  let encP := encPair encListColorInstance encBits
  let enc := encPair encP encNat
  have hinst : ComputableInPolyTime (fun p : (ListColorInstance × List Bool) × ℕ => p.1.1)
      enc encListColorInstance := (fst _ _).comp (fst _ _)
  have hI : ComputableInPolyTime (fun p : (ListColorInstance × List Bool) × ℕ => p.1.2)
      enc encBits := (snd _ _).comp (fst _ _)
  have hidx : ComputableInPolyTime (fun p : (ListColorInstance × List Bool) × ℕ => p.2)
      enc encNat := snd _ _
  have hG := computableInPolyTime_listColor_G.comp hinst
  have hL := computableInPolyTime_listColor_lists.comp hinst
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hdepth : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ => zamirMaxDepth M_β D p.1.1.G.n)
      enc encUnary :=
    ((unary_div_const (M_β * D)).comp
      (unary_sub.comp ((unary_add' hn (const (M_β * D))).prod (const 1)))).of_enc_eq fun p => by
        dsimp only [Function.comp_apply, zamirMaxDepth]
  have hbits : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ => Nat.bits p.2) enc encBits :=
    (of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp hidx
  have hinit : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ =>
        ((List.replicate p.1.1.G.n true, p.1.1.lists), (Nat.bits p.2, true)))
      enc encWalkState :=
    ((((bitsReplicate true).comp hn).prod hL).prod (hbits.prod (const true))).of_enc_eq fun _ => rfl
  let B : (ListColorInstance × List Bool) × ℕ → ℕ :=
    fun p => 12 * (enc p).length + 32
  have hB : PolyBounded (fun p => (enc p).length) B := by
    refine PolyBounded.of_forall_le 44 1 fun p => ?_
    dsimp only [B]; ring_nf; omega
  have hstates : ∀ p i, i ≤ zamirMaxDepth M_β D p.1.1.G.n →
      (encWalkState ((zamirWalkStep k Δ M_β D b (p.1.1.G, p.1.2))^[i]
        ((List.replicate p.1.1.G.n true, p.1.1.lists), (Nat.bits p.2, true)))).length ≤ B p := by
    intro p i _
    have hinv : ∀ t,
        let st := (zamirWalkStep k Δ M_β D b (p.1.1.G, p.1.2))^[t]
          ((List.replicate p.1.1.G.n true, p.1.1.lists), (Nat.bits p.2, true))
        st.1.1.length = p.1.1.G.n ∧
        (encList encBits st.1.2).length ≤ (encList encBits p.1.1.lists).length +
          p.1.1.G.n ∧
        st.2.1.length ≤ (Nat.bits p.2).length := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        obtain ⟨hA, hLen, hR⟩ := ih
        rw [Function.iterate_succ_apply']
        set st := (zamirWalkStep k Δ M_β D b (p.1.1.G, p.1.2))^[t]
          ((List.replicate p.1.1.G.n true, p.1.1.lists), (Nat.bits p.2, true))
        dsimp only [zamirWalkStep]
        split_ifs
        · exact ⟨hA, hLen, hR⟩
        · exact ⟨hA, hLen, hR⟩
        · refine ⟨by rw [length_setBit, hA], ?_, (length_dropB_le b _).trans hR⟩
          have hsum_eq : ∀ (L : List (List Bool)),
              (encList encBits L).length = (L.map fun l => 2 * l.length + 1).sum := by
            intro L
            induction L with
            | nil => simp
            | cons a L ihL => simp [encList_cons, length_frame, ihL]
          have hlen_eq : ∀ (r u : ℕ), u < p.1.1.G.n →
              (((zamirWalkStep k Δ M_β D b (p.1.1.G, p.1.2))^[r]
                ((List.replicate p.1.1.G.n true, p.1.1.lists), (Nat.bits p.2, true))).1.2.getD
                  u []).length = (p.1.1.lists.getD u []).length := by
            intro r
            induction r with
            | zero => intro u _; rfl
            | succ r ihr =>
              intro u hu
              rw [Function.iterate_succ_apply']
              dsimp only [zamirWalkStep]
              split_ifs
              · exact ihr u hu
              · exact ihr u hu
              · rw [List.getD_eq_getElem _ [] (by simp [hu]), List.getElem_map, List.getElem_range]
                split_ifs
                · rw [length_setBit]; exact ihr u hu
                · exact ihr u hu
              · exact ihr u hu
          rw [hsum_eq]
          have hmap_eq : (((List.range p.1.1.G.n).map fun u =>
              if adjBit p.1.1.G (findHighBranchVertex Δ D p.1.1.G p.1.2 st.1.1) u then
                setBit (st.1.2.getD u []) (decodeChunk b st.2.1) false
              else st.1.2.getD u []).map fun l => 2 * l.length + 1).sum =
              ((List.range p.1.1.G.n).map fun u => 2 * (p.1.1.lists.getD u []).length + 1).sum := by
            rw [List.map_map]; congr 1; apply List.map_congr_left
            intro u hu; dsimp only [Function.comp_apply]
            have hu_lt := List.mem_range.mp hu
            split_ifs
            · rw [length_setBit, hlen_eq t u hu_lt]
            · rw [hlen_eq t u hu_lt]
          rw [hmap_eq, hsum_eq]
          have hrange_le : ∀ (m : ℕ) (ys : List (List Bool)),
              ((List.range m).map fun u => 2 * (ys.getD u []).length + 1).sum ≤
                (ys.map fun l => 2 * l.length + 1).sum + m := by
            intro m
            induction m with
            | zero => intro ys; simp
            | succ m ihm =>
              intro ys
              cases ys with
              | nil =>
                simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, List.getD_nil, List.length_nil, Nat.mul_zero, zero_add,
                  List.map_nil, List.sum_nil]
                have h0 : ((List.range m).map fun _ => (1 : ℕ)).sum = m := by simp
                rw [h0]
              | cons a ys =>
                rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.getD_cons_zero,
                  List.map_map, List.map_cons, List.sum_cons]
                have hfn : ((fun u => 2 * ((a :: ys).getD u []).length + 1) ∘ Nat.succ) =
                    fun u => 2 * (ys.getD u []).length + 1 := by funext u; simp
                rw [hfn]
                have hsub := ihm ys; omega
          exact hrange_le p.1.1.G.n p.1.1.lists
        · exact ⟨hA, hLen, (length_dropB_le b _).trans hR⟩
    obtain ⟨hA, hLen, hR⟩ := hinv i
    rw [encWalkState_apply, length_encPair, length_encPair, length_encPair]
    simp only [encBits_apply, encBool_apply, List.length_singleton, hA]
    have hn_le : p.1.1.G.n ≤ (encListColorInstance p.1.1).length := listColor_n_le_enc_length p.1.1
    have hL_le : (encList encBits p.1.1.lists).length ≤ (encListColorInstance p.1.1).length := by
      rw [encListColorInstance_apply, length_encPair]; dsimp only; omega
    have hbits_le : (Nat.bits p.2).length ≤ (enc p).length := by
      dsimp only [enc]; rw [length_encPair, encNat_apply]; omega
    have hinst_le : (encListColorInstance p.1.1).length ≤ (enc p).length := by
      dsimp only [enc, encP]; rw [length_encPair, length_encPair]; omega
    dsimp only [B]; omega
  exact iterateWith (hG.prod hI) hdepth hinit (computableInPolyTime_zamirWalkStep k Δ M_β D b)
    hB hstates

/-! ### Soundness, completeness, and Type-1 / Type-2 dichotomy of `zamirWalk` -/

/-- Soundness of one step: if `st'` has `ok = true` and its active induced instance is
list-colorable, then so is `st`'s active induced instance. -/
private theorem zamirWalkStep_sound {k Δ M_β D b : ℕ} {G : AdjGraph} {I_mask : List Bool}
    {st : WalkState} (hA : st.1.1.length = G.n)
    (hok' : (zamirWalkStep k Δ M_β D b (G, I_mask) st).2.2 = true)
    (hcol' : HasListColoringAdj k
      (walkInducedInstance G (zamirWalkStep k Δ M_β D b (G, I_mask) st))) :
    st.2.2 = true ∧ HasListColoringAdj k (walkInducedInstance G st) := by
  dsimp only [zamirWalkStep] at hok' hcol'
  split_ifs at hok' hcol' with h1 h2 h3
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    exact ⟨hok', hcol'⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    push Not at h1
    have hok : st.2.2 = true := by cases h : st.2.2 <;> simp_all
    exact ⟨hok, hcol'⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    push Not at h1
    have hok : st.2.2 = true := by cases h : st.2.2 <;> simp_all
    refine ⟨hok, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨hc_lt, hcw⟩ := h3
    set w := findHighBranchVertex Δ D G I_mask st.1.1
    set c := decodeChunk b st.2.1
    have hw_ne : w ≠ G.n := by simpa [decide_eq_true_eq] using h2
    have hw_lt : w < G.n := by
      set flt := (List.range G.n).filter fun x =>
        st.1.1.getD x false && !I_mask.getD x false &&
          decide (D ≤ degInMask G (curInIMask G I_mask st.1.1 Δ) x)
      have hfind : w = flt.headD G.n := rfl
      cases hflt : flt with
      | nil => exact absurd (by rw [hfind, hflt]; rfl) hw_ne
      | cons x xs =>
        have hx : x ∈ flt := hflt ▸ List.mem_cons_self
        have hxw : w = x := by rw [hfind, hflt]; rfl
        exact hxw ▸ List.mem_range.mp (List.mem_filter.mp hx).1
    dsimp only [walkInducedInstance] at hcol' ⊢
    set U := (List.range G.n).filter fun u => st.1.1.getD u false
    set U' := (List.range G.n).filter fun u => (setBit st.1.1 w false).getD u false
    set L' := (List.range G.n).map fun u =>
      if adjBit G w u then setBit (st.1.2.getD u []) c false else st.1.2.getD u []
    rw [hasListColoringAdj_iff, hasListColoring_iff] at hcol' ⊢
    rcases hcol' with ⟨col', hcol'⟩
    have hU'_nd : U'.Nodup := List.nodup_range.filter _
    have hmem_U' : ∀ u < G.n, st.1.1.getD u false = true → u ≠ w → u ∈ U' := by
      intro u hu huA hne
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hu, ?_⟩
      rw [getD_setBit (hA.symm ▸ hu)]
      simp only [hne, ↓reduceIte]
      exact huA
    classical
    have hex : ∀ i : Fin (induceListColor ⟨G, st.1.2⟩ U).G.n, ∃ col_i : Fin k,
        col_i ∈ colorListOf k (induceListColor ⟨G, st.1.2⟩ U) i ∧
        (U.getD i.val 0 = w → col_i = ⟨c, hc_lt⟩) ∧
        (∀ j : Fin (induceListColor ⟨G, L'⟩ U').G.n,
          U'.getD j.val 0 = U.getD i.val 0 → col_i = col' j) := by
      intro i
      have hi : i.val < U.length :=
        Nat.lt_of_lt_of_eq i.isLt (by rw [induceListColor_G, induceAdjGraph_n])
      have hu_mem : U.getD i.val 0 ∈ U := by
        rw [List.getD_eq_getElem _ 0 hi]; exact List.getElem_mem hi
      have hu_lt : U.getD i.val 0 < G.n := List.mem_range.mp (List.mem_filter.mp hu_mem).1
      have hu_A : st.1.1.getD (U.getD i.val 0) false = true := (List.mem_filter.mp hu_mem).2
      by_cases huw : U.getD i.val 0 = w
      · refine ⟨⟨c, hc_lt⟩, ?_, fun _ => rfl, fun j hj => ?_⟩
        · rw [mem_colorListOf_iff, induceListColor_lists,
            List.getD_eq_getElem (U.map _) [] (by simp [hi]), List.getElem_map,
            ← List.getD_eq_getElem _ 0 hi, huw]
          exact hcw
        · exfalso
          have hj_lt : j.val < U'.length :=
            Nat.lt_of_lt_of_eq j.isLt (by rw [induceListColor_G, induceAdjGraph_n])
          have hj_mem : w ∈ U' := by
            rw [← huw, ← hj, List.getD_eq_getElem _ 0 hj_lt]; exact List.getElem_mem hj_lt
          have hfalse := (List.mem_filter.mp hj_mem).2
          rw [getD_setBit (hA.symm ▸ hw_lt)] at hfalse
          simp at hfalse
      · have hu_in_U' := hmem_U' (U.getD i.val 0) hu_lt hu_A huw
        rcases List.mem_iff_getElem.mp hu_in_U' with ⟨j0, hj0, heq⟩
        have hj0' : j0 < (induceListColor ⟨G, L'⟩ U').G.n := by
          rw [induceListColor_G, induceAdjGraph_n]; exact hj0
        refine ⟨col' ⟨j0, hj0'⟩, ?_, fun h => absurd h huw, fun j hj => ?_⟩
        · have hc' := mem_colorListOf_iff.mp (hcol' ⟨j0, hj0'⟩)
          have hL'_len : L'.length = G.n := by simp [L']
          rw [induceListColor_lists,
            List.getD_eq_getElem (U'.map fun u => L'.getD u []) [] (by simp [hj0]),
            List.getElem_map, heq,
            List.getD_eq_getElem L' [] (hL'_len.symm ▸ hu_lt)] at hc'
          dsimp only [L'] at hc'
          rw [List.getElem_map, List.getElem_range] at hc'
          have hc_orig : (st.1.2.getD (U.getD i.val 0) []).getD (col' ⟨j0, hj0'⟩).val false =
            true := by
            split_ifs at hc' with hadj
            · by_cases hlt_l : (col' ⟨j0, hj0'⟩).val < (st.1.2.getD (U.getD i.val 0) []).length
              · rw [getD_setBit hlt_l] at hc'
                split_ifs at hc'
                exact hc'
              · rw [List.getD_eq_default _ false (by rw [length_setBit]; omega)] at hc'
                exact absurd hc' Bool.false_ne_true
            · exact hc'
          rw [mem_colorListOf_iff, induceListColor_lists,
            List.getD_eq_getElem (U.map _) [] (by simp [hi]), List.getElem_map,
            ← List.getD_eq_getElem _ 0 hi]
          exact hc_orig
        · have hj_lt : j.val < U'.length :=
            Nat.lt_of_lt_of_eq j.isLt (by rw [induceListColor_G, induceAdjGraph_n])
          rw [List.getD_eq_getElem _ 0 hj_lt] at hj
          have hfin : (⟨j.val, hj_lt⟩ : Fin U'.length) = ⟨j0, hj0⟩ :=
            List.nodup_iff_injective_getElem.mp hU'_nd (hj.trans heq.symm)
          congr 1; exact Fin.ext (congrArg Fin.val hfin).symm
    let col : Fin (induceListColor ⟨G, st.1.2⟩ U).G.n → Fin k := fun i => Classical.choose (hex i)
    have hspec : ∀ i, col i ∈ colorListOf k (induceListColor ⟨G, st.1.2⟩ U) i ∧
        (U.getD i.val 0 = w → col i = ⟨c, hc_lt⟩) ∧
        (∀ j, U'.getD j.val 0 = U.getD i.val 0 → col i = col' j) :=
      fun i => Classical.choose_spec (hex i)
    refine ⟨SimpleGraph.Coloring.mk col ?_, fun i => (hspec i).1⟩
    intro i1 i2 hadj heq
    rw [induceListColor_adj_iff] at hadj
    have hi1 : i1.val < U.length :=
      Nat.lt_of_lt_of_eq i1.isLt (by rw [induceListColor_G, induceAdjGraph_n])
    have hi2 : i2.val < U.length :=
      Nat.lt_of_lt_of_eq i2.isLt (by rw [induceListColor_G, induceAdjGraph_n])
    have hm1 : U.getD i1.val 0 ∈ U := by
      rw [List.getD_eq_getElem _ 0 hi1]; exact List.getElem_mem hi1
    have hm2 : U.getD i2.val 0 ∈ U := by
      rw [List.getD_eq_getElem _ 0 hi2]; exact List.getElem_mem hi2
    have hlt1 : U.getD i1.val 0 < G.n := List.mem_range.mp (List.mem_filter.mp hm1).1
    have hlt2 : U.getD i2.val 0 < G.n := List.mem_range.mp (List.mem_filter.mp hm2).1
    have hA1 : st.1.1.getD (U.getD i1.val 0) false = true := (List.mem_filter.mp hm1).2
    have hA2 : st.1.1.getD (U.getD i2.val 0) false = true := (List.mem_filter.mp hm2).2
    have hL'_len : L'.length = G.n := by simp [L']
    by_cases hw1 : U.getD i1.val 0 = w
    · have hw2 : U.getD i2.val 0 ≠ w := fun h => by
        rw [hw1, h, adjBit_irrefl] at hadj; exact absurd hadj Bool.false_ne_true
      rcases List.mem_iff_getElem.mp (hmem_U' _ hlt2 hA2 hw2) with ⟨j2, hj2, heq2⟩
      have hj2' : j2 < (induceListColor ⟨G, L'⟩ U').G.n := by
        rw [induceListColor_G, induceAdjGraph_n]; exact hj2
      have hc1 : col i1 = ⟨c, hc_lt⟩ := (hspec i1).2.1 hw1
      have hc2 : col i2 = col' ⟨j2, hj2'⟩ :=
        (hspec i2).2.2 ⟨j2, hj2'⟩ (by rw [List.getD_eq_getElem _ 0 hj2]; exact heq2)
      have hne_c : col' ⟨j2, hj2'⟩ = ⟨c, hc_lt⟩ := hc2.symm.trans (heq.symm.trans hc1)
      have hbad := mem_colorListOf_iff.mp (hcol' ⟨j2, hj2'⟩)
      rw [hne_c, induceListColor_lists,
        List.getD_eq_getElem (U'.map fun u => L'.getD u []) [] (by simp [hj2]),
        List.getElem_map, heq2,
        List.getD_eq_getElem L' [] (hL'_len.symm ▸ hlt2)] at hbad
      dsimp only [L'] at hbad
      rw [List.getElem_map, List.getElem_range] at hbad
      rw [hw1] at hadj; simp only [hadj, ↓reduceIte] at hbad
      by_cases hcl : c < (st.1.2.getD (U.getD i2.val 0) []).length
      · rw [getD_setBit hcl] at hbad; simp at hbad
      · rw [List.getD_eq_default _ false (by rw [length_setBit]; omega)] at hbad
        exact absurd hbad Bool.false_ne_true
    · by_cases hw2 : U.getD i2.val 0 = w
      · rcases List.mem_iff_getElem.mp (hmem_U' _ hlt1 hA1 hw1) with ⟨j1, hj1, heq1⟩
        have hj1' : j1 < (induceListColor ⟨G, L'⟩ U').G.n := by
          rw [induceListColor_G, induceAdjGraph_n]; exact hj1
        have hc2 : col i2 = ⟨c, hc_lt⟩ := (hspec i2).2.1 hw2
        have hc1 : col i1 = col' ⟨j1, hj1'⟩ :=
          (hspec i1).2.2 ⟨j1, hj1'⟩ (by rw [List.getD_eq_getElem _ 0 hj1]; exact heq1)
        have hne_c : col' ⟨j1, hj1'⟩ = ⟨c, hc_lt⟩ := hc1.symm.trans (heq.trans hc2)
        have hbad := mem_colorListOf_iff.mp (hcol' ⟨j1, hj1'⟩)
        rw [hne_c, induceListColor_lists,
          List.getD_eq_getElem (U'.map fun u => L'.getD u []) [] (by simp [hj1]),
          List.getElem_map, heq1,
          List.getD_eq_getElem L' [] (hL'_len.symm ▸ hlt1)] at hbad
        dsimp only [L'] at hbad
        rw [List.getElem_map, List.getElem_range] at hbad
        rw [hw2, adjBit_symm] at hadj; simp only [hadj, ↓reduceIte] at hbad
        by_cases hcl : c < (st.1.2.getD (U.getD i1.val 0) []).length
        · rw [getD_setBit hcl] at hbad; simp at hbad
        · rw [List.getD_eq_default _ false (by rw [length_setBit]; omega)] at hbad
          exact absurd hbad Bool.false_ne_true
      · rcases List.mem_iff_getElem.mp (hmem_U' _ hlt1 hA1 hw1) with ⟨j1, hj1, heq1⟩
        rcases List.mem_iff_getElem.mp (hmem_U' _ hlt2 hA2 hw2) with ⟨j2, hj2, heq2⟩
        have hj1' : j1 < (induceListColor ⟨G, L'⟩ U').G.n := by
          rw [induceListColor_G, induceAdjGraph_n]; exact hj1
        have hj2' : j2 < (induceListColor ⟨G, L'⟩ U').G.n := by
          rw [induceListColor_G, induceAdjGraph_n]; exact hj2
        have hc1 : col i1 = col' ⟨j1, hj1'⟩ :=
          (hspec i1).2.2 ⟨j1, hj1'⟩ (by rw [List.getD_eq_getElem _ 0 hj1]; exact heq1)
        have hc2 : col i2 = col' ⟨j2, hj2'⟩ :=
          (hspec i2).2.2 ⟨j2, hj2'⟩ (by rw [List.getD_eq_getElem _ 0 hj2]; exact heq2)
        have hadj' : (induceListColor ⟨G, L'⟩ U').G.toSimpleGraph.Adj ⟨j1, hj1'⟩ ⟨j2, hj2'⟩ := by
          rw [induceListColor_adj_iff, List.getD_eq_getElem _ 0 hj1, List.getD_eq_getElem _ 0 hj2,
            heq1, heq2]
          exact hadj
        exact col'.valid hadj' (hc1.symm.trans (heq.trans hc2))

/-- Soundness of `zamirWalk`: if any branch ends with `ok = true` and a list-colorable active
induced instance, then the original `inst` is `k`-list-colorable. -/
theorem zamirWalk_sound {k Δ M_β D b : ℕ} {inst : ListColorInstance} {I_mask : List Bool}
    {idx : ℕ} (hL : inst.lists.length = inst.G.n) (hLw : ∀ l ∈ inst.lists, l.length ≤ k)
    (hok : (zamirWalk k Δ M_β D b inst I_mask idx).2.2 = true)
    (hcol : HasListColoringAdj k
      (walkInducedInstance inst.G (zamirWalk k Δ M_β D b inst I_mask idx))) :
    HasListColoringAdj k inst := by
  have hsteps : ∀ t,
      let st_t := (zamirWalkStep k Δ M_β D b (inst.G, I_mask))^[t]
        ((List.replicate inst.G.n true, inst.lists), (Nat.bits idx, true))
      st_t.1.1.length = inst.G.n ∧ st_t.1.2.length = inst.G.n ∧
      (∀ l ∈ st_t.1.2, l.length ≤ k) ∧
      (∀ v < inst.G.n, I_mask.getD v false = true → st_t.1.1.getD v false = true) ∧
      (st_t.2.2 = true → HasListColoringAdj k (walkInducedInstance inst.G st_t) →
        HasListColoringAdj k inst) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp, hL, hLw, fun v hv _ => ?_, fun _ hc => ?_⟩
      · rw [Function.iterate_zero_apply, List.getD_eq_getElem _ false (by simp [hv]),
          List.getElem_replicate]
      · have hU : ((List.range inst.G.n).filter fun u =>
            (List.replicate inst.G.n true).getD u false) = List.range inst.G.n := by
          refine List.filter_eq_self.mpr fun u hu => ?_
          rw [List.getD_eq_getElem _ false (by simp [List.mem_range.mp hu]), List.getElem_replicate]
        rw [walkInducedInstance, Function.iterate_zero_apply] at hc
        rw [hU] at hc
        exact (hasListColoringAdj_induce_of_perm (List.Perm.refl _)).mp hc
    | succ t ih =>
      obtain ⟨hA, hLt, hLwt, hIt, hsnd⟩ := ih
      rw [Function.iterate_succ_apply']
      set st := (zamirWalkStep k Δ M_β D b (inst.G, I_mask))^[t]
        ((List.replicate inst.G.n true, inst.lists), (Nat.bits idx, true))
      have hp := zamirWalkStep_preserves (k := k) (Δ := Δ) (M_β := M_β) (D := D) (b := b)
        (G := inst.G) (I_mask := I_mask) (remLen := st.2.1.length)
        hA hLt hLwt le_rfl hIt
      refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, fun hok' hcol' => ?_⟩
      obtain ⟨hok0, hcol0⟩ := zamirWalkStep_sound hA hok' hcol'
      exact hsnd hok0 hcol0
  exact (hsteps (zamirMaxDepth M_β D inst.G.n)).2.2.2.2 hok hcol

/-- Completeness of `zamirWalk`: if `inst` is `k`-list-colorable and `k ≤ 2 ^ b`, then some
branch index `idx < 2 ^ (b * zamirMaxDepth M_β D inst.G.n)` yields `ok = true` and a
list-colorable active induced instance. -/
theorem zamirWalk_complete {k Δ M_β D b : ℕ} (hb : k ≤ 2 ^ b) {inst : ListColorInstance}
    (hL : inst.lists.length = inst.G.n) (hLw : ∀ l ∈ inst.lists, l.length = k)
    (I_mask : List Bool) (hcol : HasListColoringAdj k inst) :
    ∃ idx < 2 ^ (b * zamirMaxDepth M_β D inst.G.n),
      let st := zamirWalk k Δ M_β D b inst I_mask idx
      st.2.2 = true ∧ HasListColoringAdj k (walkInducedInstance inst.G st) := by
  rw [hasListColoringAdj_iff, hasListColoring_iff] at hcol
  rcases hcol with ⟨col, hcol⟩
  have hmain : ∀ (m : ℕ), ∃ (cs : List ℕ) (A : List Bool) (L : List (List Bool)) (stopped : Bool),
      cs.length = m ∧ (∀ c ∈ cs, c < 2 ^ b) ∧
      A.length = inst.G.n ∧ (∀ u < inst.G.n, (L.getD u []).length = k) ∧
      (∀ u : Fin inst.G.n, A.getD u.val false = true →
        (L.getD u.val []).getD (col u).val false = true) ∧
      (stopped = true → isWalkType1 M_β Δ inst.G I_mask A = true ∨
        findHighBranchVertex Δ D inst.G I_mask A = inst.G.n) ∧
      ∀ (rem0 : List Bool),
        (∀ s < m, decodeChunk b ((dropB b)^[s] rem0) = cs.getD s 0) →
        ∃ r : ℕ, (stopped = false → r = m) ∧
          (zamirWalkStep k Δ M_β D b (inst.G, I_mask))^[m]
            ((List.replicate inst.G.n true, inst.lists), (rem0, true)) =
          ((A, L), ((dropB b)^[r] rem0, true)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], List.replicate inst.G.n true, inst.lists, false, rfl,
        fun _ h => absurd h (by simp),
        by simp, fun u hu => ?_, fun u _ => mem_colorListOf_iff.mp (hcol u),
        fun h => absurd h (by decide), fun rem0 _ => ⟨0, fun _ => rfl, rfl⟩⟩
      rw [List.getD_eq_getElem _ [] (hL.symm ▸ hu)]
      exact hLw _ (List.getElem_mem (hL.symm ▸ hu))
    | succ m ih =>
      obtain ⟨cs, A, L, stopped, hclen, hcbound, hAlen, hLlen, hcolA, hstopProp, hrun⟩ := ih
      by_cases hstop : isWalkType1 M_β Δ inst.G I_mask A = true ∨
          findHighBranchVertex Δ D inst.G I_mask A = inst.G.n
      · refine ⟨cs ++ [0], A, L, true, by simp [hclen], fun c hc => ?_, hAlen, hLlen, hcolA,
          fun _ => hstop, fun rem0 hrem => ?_⟩
        · rcases List.mem_append.mp hc with h1 | h2
          · exact hcbound c h1
          · rw [List.mem_singleton.mp h2]; exact Nat.two_pow_pos b
        · obtain ⟨r, _, hst⟩ := hrun rem0 fun s hs => by
            have h1 := hrem s (by omega)
            rw [List.getD_eq_getElem _ 0 (by simp [hclen]; omega),
              List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ 0 (by omega)] at h1
            exact h1
          refine ⟨r, fun h => absurd h (by decide), ?_⟩
          rw [Function.iterate_succ_apply', hst]
          dsimp only [zamirWalkStep]
          rcases hstop with hs1 | hs2
          · simp [hs1]
          · simp [hs2]
      · push Not at hstop
        obtain ⟨hnt1, hwne⟩ := hstop
        have hst_false : stopped = false := by
          cases h : stopped
          · rfl
          · rcases hstopProp h with h1 | h2
            · exact absurd h1 hnt1
            · exact absurd h2 hwne
        set w := findHighBranchVertex Δ D inst.G I_mask A
        have hw_lt_and_A : w < inst.G.n ∧ A.getD w false = true := by
          set flt := (List.range inst.G.n).filter fun x =>
            A.getD x false && !I_mask.getD x false &&
              decide (D ≤ degInMask inst.G (curInIMask inst.G I_mask A Δ) x)
          have hfind : w = flt.headD inst.G.n := rfl
          cases hflt : flt with
          | nil => exact absurd (by rw [hfind, hflt]; rfl) hwne
          | cons x xs =>
            have hx : x ∈ flt := hflt ▸ List.mem_cons_self
            have hxw : w = x := by rw [hfind, hflt]; rfl
            obtain ⟨hrng, hcond⟩ := List.mem_filter.mp hx
            simp only [Bool.and_eq_true] at hcond
            exact ⟨hxw ▸ List.mem_range.mp hrng, hxw ▸ hcond.1.1⟩
        refine ⟨cs ++ [(col ⟨w, hw_lt_and_A.1⟩).val], setBit A w false,
          (List.range inst.G.n).map fun u =>
            if adjBit inst.G w u then setBit (L.getD u []) (col ⟨w, hw_lt_and_A.1⟩).val false
            else L.getD u [], false, by simp [hclen], fun c hc => ?_, by rw [length_setBit, hAlen],
          fun u hu => ?_, fun u huA => ?_, fun h => absurd h (by decide), fun rem0 hrem => ?_⟩
        · rcases List.mem_append.mp hc with h1 | h2
          · exact hcbound c h1
          · rw [List.mem_singleton.mp h2]
            exact lt_of_lt_of_le (col ⟨w, hw_lt_and_A.1⟩).isLt hb
        · rw [List.getD_eq_getElem _ [] (by simp [hu]), List.getElem_map, List.getElem_range]
          split_ifs
          · rw [length_setBit]; exact hLlen u hu
          · exact hLlen u hu
        · rw [getD_setBit (hAlen.symm ▸ u.isLt)] at huA
          split_ifs at huA with huw
          rw [List.getD_eq_getElem _ [] (by simp [u.isLt]), List.getElem_map,
            List.getElem_range]
          split_ifs with hadj
          · rw [getD_setBit (by rw [hLlen u.val u.isLt]; exact (col u).isLt)]
            have hcol_ne : (col u).val ≠ (col ⟨w, hw_lt_and_A.1⟩).val := by
              intro heq
              obtain ⟨_, _, hadj'⟩ := (adjBit_eq_true_iff inst.G w u.val).mp hadj
              exact col.valid hadj' (Fin.ext heq.symm)
            simp only [hcol_ne, ↓reduceIte]
            exact hcolA u huA
          · exact hcolA u huA
        · obtain ⟨r, hr, hst⟩ := hrun rem0 fun s hs => by
            have h1 := hrem s (by omega)
            rw [List.getD_eq_getElem _ 0 (by simp [hclen]; omega),
              List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ 0 (by omega)] at h1
            exact h1
          rw [hr hst_false] at hst
          have hcm : decodeChunk b ((dropB b)^[m] rem0) = (col ⟨w, hw_lt_and_A.1⟩).val := by
            have h1 := hrem m (Nat.lt_succ_self m)
            rw [List.getD_eq_getElem _ 0 (by simp [hclen]),
              List.getElem_append_right (by omega)] at h1
            simpa [hclen] using h1
          refine ⟨m + 1, fun _ => rfl, ?_⟩
          rw [Function.iterate_succ_apply', hst]
          dsimp only [zamirWalkStep]
          have hnt1' : isWalkType1 M_β Δ inst.G I_mask A = false := by
            cases h : isWalkType1 M_β Δ inst.G I_mask A <;> simp_all
          have hcw : (L.getD w []).getD (col ⟨w, hw_lt_and_A.1⟩).val false = true :=
            hcolA ⟨w, hw_lt_and_A.1⟩ hw_lt_and_A.2
          have hfw : findHighBranchVertex Δ D inst.G I_mask A = w := rfl
          rw [hfw]
          simp only [Bool.not_true, Bool.false_or, hnt1', Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq, hwne, hcm, (col ⟨w, hw_lt_and_A.1⟩).isLt, decide_true, hcw,
            Bool.true_and, Function.iterate_succ_apply']
  obtain ⟨cs, A, L, _, hclen, hcbound, _, _, hcolA, _, hrun⟩ := hmain (zamirMaxDepth M_β D inst.G.n)
  obtain ⟨idx, hidx, hchunks⟩ := exists_idx_of_chunks b cs hcbound
  rw [hclen] at hidx
  obtain ⟨_, _, hst⟩ := hrun (Nat.bits idx) fun s hs => by
    rw [List.getD_eq_getElem _ 0 (hclen.symm ▸ hs)]
    exact hchunks s (hclen.symm ▸ hs)
  refine ⟨idx, hidx, ?_, ?_⟩
  · rw [zamirWalk, hst]
  · rw [zamirWalk, hst, walkInducedInstance, hasListColoringAdj_iff, hasListColoring_iff]
    set U := (List.range inst.G.n).filter fun u => A.getD u false
    have hUlt : ∀ i : Fin (induceListColor ⟨inst.G, L⟩ U).G.n, U.getD i.val 0 < inst.G.n :=
      fun i => by
      have hi : i.val < U.length :=
        Nat.lt_of_lt_of_eq i.isLt (by rw [induceListColor_G, induceAdjGraph_n])
      rw [List.getD_eq_getElem _ 0 hi]
      exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
    refine ⟨SimpleGraph.Coloring.mk (fun i => col ⟨U.getD i.val 0, hUlt i⟩) ?_, fun i => ?_⟩
    · intro i j hadj heq
      rw [induceListColor_adj_iff, adjBit_eq_true_iff] at hadj
      rcases hadj with ⟨_, _, hadj'⟩
      exact col.valid hadj' heq
    · have hi : i.val < U.length :=
        Nat.lt_of_lt_of_eq i.isLt (by rw [induceListColor_G, induceAdjGraph_n])
      have hA_i : A.getD (U.getD i.val 0) false = true := by
        rw [List.getD_eq_getElem _ 0 hi]
        exact (List.mem_filter.mp (List.getElem_mem hi)).2
      rw [mem_colorListOf_iff, induceListColor_lists,
        List.getD_eq_getElem (U.map _) [] (by simp [hi]), List.getElem_map,
        ← List.getD_eq_getElem _ 0 hi]
      exact hcolA ⟨U.getD i.val 0, hUlt i⟩ hA_i

/-- Masked degree in an induced subgraph `induceAdjGraph G U` equals masked degree in `G` whenever
`mask` is supported on the active set `U`. -/
theorem degInMask_induced_eq {G : AdjGraph} {active mask : List Bool}
    (hsub : ∀ u < G.n, mask.getD u false = true → active.getD u false = true)
    (u : ℕ) (hu : u < ((List.range G.n).filter fun x => active.getD x false).length) :
    let U := (List.range G.n).filter fun x => active.getD x false
    let mask' := U.map fun x => mask.getD x false
    degInMask (induceAdjGraph G U) mask' u = degInMask G mask (U.getD u 0) := by
  intro U mask'
  have hu' : u < (induceAdjGraph G U).n := by rw [induceAdjGraph_n]; exact hu
  have hUm : U.getD u 0 ∈ U := by rw [List.getD_eq_getElem _ 0 hu]; exact List.getElem_mem hu
  have hUlt : U.getD u 0 < G.n := List.mem_range.mp (List.mem_filter.mp hUm).1
  rw [degInMask_eq_card (induceAdjGraph G U) mask' hu', degInMask_eq_card G mask hUlt]
  have hUnd : U.Nodup := List.nodup_range.filter _
  refine Finset.card_bij (fun (i : Fin (induceAdjGraph G U).n) _ =>
      (⟨U.getD i.val 0, by
        have hi : i.val < U.length := Nat.lt_of_lt_of_eq i.isLt (induceAdjGraph_n G U)
        rw [List.getD_eq_getElem _ 0 hi]
        exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1⟩ : Fin G.n))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hilt : i.val < U.length := Nat.lt_of_lt_of_eq i.isLt (induceAdjGraph_n G U)
    rw [List.getD_eq_getElem mask' false (by simp [mask', hilt]), List.getElem_map,
      ← List.getD_eq_getElem _ 0 hilt] at hi
    rw [induceAdjGraph_adj_iff, adjBit_eq_true_iff] at hi
    exact ⟨hi.1, hi.2.2.2⟩
  · intro i1 _ i2 _ heq
    have h1 : i1.val < U.length := Nat.lt_of_lt_of_eq i1.isLt (induceAdjGraph_n G U)
    have h2 : i2.val < U.length := Nat.lt_of_lt_of_eq i2.isLt (induceAdjGraph_n G U)
    have hv := congrArg Fin.val heq
    dsimp only at hv
    rw [List.getD_eq_getElem _ 0 h1, List.getD_eq_getElem _ 0 h2] at hv
    have hfin : (⟨i1.val, h1⟩ : Fin U.length) = ⟨i2.val, h2⟩ :=
      List.nodup_iff_injective_getElem.mp hUnd hv
    have hval : i1.val = i2.val := congrArg (Fin.val : Fin U.length → ℕ) hfin
    exact Fin.ext hval
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hvU : v.val ∈ U := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hsub v.val v.isLt hv.1⟩
    rcases List.mem_iff_getElem.mp hvU with ⟨i, hi, heq⟩
    have hi' : i < (induceAdjGraph G U).n := by rw [induceAdjGraph_n]; exact hi
    refine ⟨⟨i, hi'⟩, ?_, Fin.ext (by dsimp only; rw [List.getD_eq_getElem _ 0 hi]; exact heq)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem mask' false (by simp [mask', hi]), List.getElem_map, heq]; exact hv.1
    · rw [induceAdjGraph_adj_iff, adjBit_eq_true_iff, List.getD_eq_getElem _ 0 hi, heq]
      exact ⟨hUlt, v.isLt, hv.2⟩

/-- If `isWalkType1 M_β Δ G I_mask st.1.1 = true`, then `(walkInducedInstance G st).G` is
`(1 / M_β, Δ)`-bounded (`isFracBounded M_β Δ ... = true`). -/
theorem zamirWalk_type1_isFracBounded {M_β Δ : ℕ} {G : AdjGraph} {I_mask : List Bool}
    {st : WalkState} (ht1 : isWalkType1 M_β Δ G I_mask st.1.1 = true) :
    isFracBounded M_β Δ (walkInducedInstance G st).G = true := by
  rw [isWalkType1, decide_eq_true_eq] at ht1
  rw [isFracBounded_eq_true_iff]
  set U := (List.range G.n).filter fun u => st.1.1.getD u false
  have hUn : U.length ≤ G.n := (List.length_filter_le _ _).trans (by simp)
  have hbw : bitWeight (lowInIMask G I_mask st.1.1 Δ) =
      (Finset.univ.filter fun v : Fin G.n =>
        I_mask.getD v.val false = true ∧ st.1.1.getD v.val false = true ∧
          degInMask G st.1.1 v.val ≤ Δ).card := by
    rw [bitWeight_eq_card_setOfBits (n := G.n) (by simp [lowInIMask])]
    congr 1; ext v
    rw [mem_setOfBits_iff]
    simp only [lowInIMask, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getD_eq_getElem _ false (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [hbw] at ht1
  have hmap_all : (U.map fun x => st.1.1.getD x false) = List.replicate U.length true :=
    List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
      rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      exact (List.mem_filter.mp hx).2⟩
  have hcard : (Finset.univ.filter fun v : Fin G.n =>
      I_mask.getD v.val false = true ∧ st.1.1.getD v.val false = true ∧
        degInMask G st.1.1 v.val ≤ Δ).card ≤
      (Finset.univ.filter fun i : Fin (walkInducedInstance G st).G.n =>
        (walkInducedInstance G st).G.toSimpleGraph.degree i ≤ Δ).card := by
    let S := Finset.univ.filter fun i : Fin (walkInducedInstance G st).G.n =>
      (walkInducedInstance G st).G.toSimpleGraph.degree i ≤ Δ
    let T := Finset.univ.filter fun v : Fin G.n =>
      I_mask.getD v.val false = true ∧ st.1.1.getD v.val false = true ∧
        degInMask G st.1.1 v.val ≤ Δ
    have himg : T ⊆ S.image fun i =>
        (⟨U.getD i.val 0, by
          have hi : i.val < U.length :=
            Nat.lt_of_lt_of_eq i.isLt
              (by dsimp only [walkInducedInstance]; rw [induceListColor_G, induceAdjGraph_n])
          rw [List.getD_eq_getElem _ 0 hi]
          exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1⟩ : Fin G.n) := by
      intro v hv
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hvU : v.val ∈ U := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hv.2.1⟩
      rcases List.mem_iff_getElem.mp hvU with ⟨i, hi, heq⟩
      have hi' : i < (walkInducedInstance G st).G.n := by
        rw [walkInducedInstance, induceListColor_G, induceAdjGraph_n]; exact hi
      refine Finset.mem_image.mpr ⟨⟨i, hi'⟩, ?_, Fin.ext (by
        dsimp only; rw [List.getD_eq_getElem _ 0 hi]; exact heq)⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdeg_eq : (walkInducedInstance G st).G.toSimpleGraph.degree ⟨i, hi'⟩ =
          degInMask G st.1.1 v.val := by
        rw [← degInMask_all_eq_degree (walkInducedInstance G st).G hi']
        have h2 := degInMask_induced_eq (G := G) (active := st.1.1) (mask := st.1.1)
          (fun _ _ h => h) i hi
        dsimp only at h2
        rw [hmap_all, List.getD_eq_getElem _ 0 hi, heq] at h2
        rw [walkInducedInstance, induceListColor_G, induceAdjGraph_n]
        exact h2
      rw [hdeg_eq]; exact hv.2.2
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have hle : (walkInducedInstance G st).G.n ≤ G.n := by
    rw [walkInducedInstance, induceListColor_G, induceAdjGraph_n]; exact hUn
  exact hle.trans (ht1.trans (Nat.mul_le_mul_left M_β hcard))

/-- `walkInducedInstance` is polynomial-time computable. -/
theorem computableInPolyTime_walkInducedInstance :
    ComputableInPolyTime (fun p : AdjGraph × WalkState => walkInducedInstance p.1 p.2)
      (encPair AdjGraph.encAdjGraph encWalkState) encListColorInstance := by
  let enc := encPair AdjGraph.encAdjGraph encWalkState
  have hG : ComputableInPolyTime (fun p : AdjGraph × WalkState => p.1) enc AdjGraph.encAdjGraph :=
    fst _ _
  have hA : ComputableInPolyTime (fun p : AdjGraph × WalkState => p.2.1.1) enc encBits :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hL : ComputableInPolyTime (fun p : AdjGraph × WalkState => p.2.1.2) enc (encList encBits) :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hU := filterWithInput (test :=
    fun (p : AdjGraph × WalkState) (u : ℕ) => p.2.1.1.getD u false)
    (unary_range' hn)
    ((bitsGetDWithInput (hA.comp (fst enc encUnary))
      (snd enc encUnary) false).of_enc_eq fun _ => rfl)
  have hinst : ComputableInPolyTime (fun p : AdjGraph × WalkState => (⟨p.1,
    p.2.1.2⟩ : ListColorInstance))
      enc encListColorInstance :=
    (hG.prod hL).of_enc_eq fun p => by rw [encListColorInstance_apply]
  exact (computableInPolyTime_induceListColor.comp (hinst.prod hU)).of_enc_eq fun _ => rfl

/-- `walkInducedICur` is polynomial-time computable. -/
theorem computableInPolyTime_walkInducedICur (Δ : ℕ) :
    ComputableInPolyTime
      (fun p : (AdjGraph × List Bool) × WalkState => walkInducedICur Δ p.1.1 p.1.2 p.2)
      (encPair (encPair AdjGraph.encAdjGraph encBits) encWalkState) encBits := by
  let enc := encPair (encPair AdjGraph.encAdjGraph encBits) encWalkState
  have hpar : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.1)
      enc (encPair AdjGraph.encAdjGraph encBits) := fst _ _
  have hG : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.1.1)
      enc AdjGraph.encAdjGraph := (fst _ _).comp hpar
  have hA : ComputableInPolyTime (fun p : (AdjGraph × List Bool) × WalkState => p.2.1.1)
      enc encBits := (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hU := filterWithInput
    (test := fun (p : (AdjGraph × List Bool) × WalkState) (u : ℕ) => p.2.1.1.getD u false)
    (unary_range' hn)
    ((bitsGetDWithInput (hA.comp (fst enc encUnary))
      (snd enc encUnary) false).of_enc_eq fun _ => rfl)
  have hic := (computableInPolyTime_curInIMask Δ).comp (hpar.prod hA)
  exact (mapToBitsWithInput hU
    ((bitsGetDWithInput (hic.comp (fst enc encUnary)) (snd enc encUnary) false).of_enc_eq
      fun _ => rfl)).of_enc_eq fun _ => rfl

/-! ### Semantic API lemmas for `Zamir` -/

/-- Upper bound `zamirMaxDepth M_β D n ≤ n / (M_β * D) + 1`. -/
theorem zamirMaxDepth_le {M_β D : ℕ} (hM : 1 ≤ M_β) (hD : 1 ≤ D) (n : ℕ) :
    zamirMaxDepth M_β D n ≤ n / (M_β * D) + 1 := by
  have hpos : 0 < M_β * D := Nat.mul_pos hM hD
  rw [zamirMaxDepth]
  have h1 : n + M_β * D - 1 < M_β * D * (n / (M_β * D) + 2) := by
    have hdm := Nat.div_add_mod n (M_β * D)
    have hlt := Nat.mod_lt n hpos
    have hmul : M_β * D * (n / (M_β * D) + 2) = M_β * D * (n / (M_β * D)) + 2 * (M_β * D) := by ring
    omega
  have h2 := Nat.div_lt_of_lt_mul h1
  omega

/-- Lower bound `n ≤ M_β * D * zamirMaxDepth M_β D n`. -/
theorem zamirMaxDepth_mul_ge {M_β D : ℕ} (hM : 1 ≤ M_β) (hD : 1 ≤ D) (n : ℕ) :
    n ≤ M_β * D * zamirMaxDepth M_β D n := by
  have hpos : 0 < M_β * D := Nat.mul_pos hM hD
  rw [zamirMaxDepth]
  have hdm := Nat.div_add_mod (n + M_β * D - 1) (M_β * D)
  have hlt := Nat.mod_lt (n + M_β * D - 1) hpos
  omega

/-- `isWalkType1` characterizes `G.n ≤ M_β * bitWeight (lowInIMask G I_mask active Δ)`. -/
theorem isWalkType1_eq_true_iff (M_β Δ : ℕ) (G : AdjGraph) (I_mask active : List Bool) :
    isWalkType1 M_β Δ G I_mask active = true ↔
      G.n ≤ M_β * bitWeight (lowInIMask G I_mask active Δ) := by
  change decide (G.n ≤ M_β * bitWeight (lowInIMask G I_mask active Δ)) = true ↔ _
  simp only [decide_eq_true_eq]

/-- Length of `lowInIMask` equals `G.n`. -/
@[simp] theorem lowInIMask_length (G : AdjGraph) (I_mask active : List Bool) (Δ : ℕ) :
    (lowInIMask G I_mask active Δ).length = G.n := by
  simp [lowInIMask]

/-- Entry evaluation of `lowInIMask` for `v < G.n`. -/
theorem lowInIMask_getD (G : AdjGraph) (I_mask active : List Bool) (Δ : ℕ) {v : ℕ} (hv : v < G.n) :
    (lowInIMask G I_mask active Δ).getD v false =
      (I_mask.getD v false && active.getD v false && decide (degInMask G active v ≤ Δ)) := by
  rw [lowInIMask, List.getD_eq_getElem _ false (by simp [hv]), List.getElem_map, List.getElem_range]

/-- Length of `curInIMask` equals `G.n`. -/
@[simp] theorem curInIMask_length (G : AdjGraph) (I_mask active : List Bool) (Δ : ℕ) :
    (curInIMask G I_mask active Δ).length = G.n := by
  simp [curInIMask]

/-- Entry evaluation of `curInIMask` for `v < G.n`. -/
theorem curInIMask_getD (G : AdjGraph) (I_mask active : List Bool) (Δ : ℕ) {v : ℕ} (hv : v < G.n) :
    (curInIMask G I_mask active Δ).getD v false =
      (I_mask.getD v false && active.getD v false && decide (degInMask G active v = Δ + 1)) := by
  rw [curInIMask, List.getD_eq_getElem _ false (by simp [hv]), List.getElem_map, List.getElem_range]

/-- `findHighBranchVertex` returns `G.n` iff every active non-`I_mask` vertex has `< D` neighbors
in `curInIMask`. -/
theorem findHighBranchVertex_eq_n_iff (Δ D : ℕ) (G : AdjGraph) (I_mask active : List Bool) :
    findHighBranchVertex Δ D G I_mask active = G.n ↔
      ∀ w < G.n, active.getD w false = true → I_mask.getD w false = false →
        degInMask G (curInIMask G I_mask active Δ) w < D := by
  set flt := (List.range G.n).filter fun w =>
    active.getD w false && !I_mask.getD w false &&
      decide (D ≤ degInMask G (curInIMask G I_mask active Δ) w)
  have hfind : findHighBranchVertex Δ D G I_mask active = flt.headD G.n := rfl
  rw [hfind]
  constructor
  · intro heq w hw hA hI
    by_contra hge; push Not at hge
    have hmem : w ∈ flt := List.mem_filter.mpr ⟨List.mem_range.mpr hw, by
      rw [hA, hI]; simp [hge]⟩
    cases hflt : flt with
    | nil => rw [hflt] at hmem; simp at hmem
    | cons x xs =>
      have hx_mem : x ∈ flt := hflt ▸ List.mem_cons_self
      have hx_lt : x < G.n := List.mem_range.mp (List.mem_filter.mp hx_mem).1
      rw [hflt] at heq; dsimp only [List.headD] at heq; omega
  · intro hall
    cases hflt : flt with
    | nil => rfl
    | cons x xs =>
      have hx_mem : x ∈ flt := hflt ▸ List.mem_cons_self
      obtain ⟨hx_rng, hcond⟩ := List.mem_filter.mp hx_mem
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      have hlt := hall x (List.mem_range.mp hx_rng) hcond.1.1 hcond.1.2
      omega

/-- When `findHighBranchVertex ≠ G.n`, it returns an active vertex outside `I_mask` with at least
`D` neighbors in `curInIMask`. -/
theorem findHighBranchVertex_spec {Δ D : ℕ} {G : AdjGraph} {I_mask active : List Bool}
    (hne : findHighBranchVertex Δ D G I_mask active ≠ G.n) :
    let w := findHighBranchVertex Δ D G I_mask active
    w < G.n ∧ active.getD w false = true ∧ I_mask.getD w false = false ∧
      D ≤ degInMask G (curInIMask G I_mask active Δ) w := by
  set flt := (List.range G.n).filter fun w =>
    active.getD w false && !I_mask.getD w false &&
      decide (D ≤ degInMask G (curInIMask G I_mask active Δ) w)
  have hfind : findHighBranchVertex Δ D G I_mask active = flt.headD G.n := rfl
  cases hflt : flt with
  | nil => exact absurd (by rw [hfind, hflt]; rfl) hne
  | cons x xs =>
    have hx_mem : x ∈ flt := hflt ▸ List.mem_cons_self
    have hxw : findHighBranchVertex Δ D G I_mask active = x := by rw [hfind, hflt]; rfl
    obtain ⟨hx_rng, hcond⟩ := List.mem_filter.mp hx_mem
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    exact ⟨hxw ▸ List.mem_range.mp hx_rng, hxw ▸ hcond.1.1, hxw ▸ hcond.1.2, hxw ▸ hcond.2⟩

/-- Unfolding `zamirWalkStep` on a state whose next step remains `ok = true`. -/
theorem zamirWalkStep_active_of_ok {k Δ M_β D b : ℕ} {G : AdjGraph} {I_mask : List Bool}
    {st : WalkState} (hok' : (zamirWalkStep k Δ M_β D b (G, I_mask) st).2.2 = true) :
    st.2.2 = true ∧
    (isWalkType1 M_β Δ G I_mask st.1.1 = true ∨
      findHighBranchVertex Δ D G I_mask st.1.1 = G.n →
      zamirWalkStep k Δ M_β D b (G, I_mask) st = st) ∧
    (isWalkType1 M_β Δ G I_mask st.1.1 = false →
      findHighBranchVertex Δ D G I_mask st.1.1 ≠ G.n →
      (zamirWalkStep k Δ M_β D b (G, I_mask) st).1.1 =
        setBit st.1.1 (findHighBranchVertex Δ D G I_mask st.1.1) false) := by
  dsimp only [zamirWalkStep] at hok' ⊢
  split_ifs at hok' with h1 h2 h3
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hfalse | ht1
    · rw [hfalse] at hok'; exact absurd hok' Bool.false_ne_true
    · refine ⟨hok', fun _ => ?_, fun hf _ => by rw [ht1] at hf; exact absurd hf (by decide)⟩
      simp [ht1]
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    push Not at h1
    have hok : st.2.2 = true := by cases h : st.2.2 <;> simp_all
    have hw : findHighBranchVertex Δ D G I_mask st.1.1 = G.n := of_decide_eq_true h2
    refine ⟨hok, fun _ => ?_, fun _ hne => absurd hw hne⟩
    have ht1 : isWalkType1 M_β Δ G I_mask st.1.1 = false := by
      cases h : isWalkType1 M_β Δ G I_mask st.1.1 <;> simp_all
    simp [hok, ht1, hw]
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    push Not at h1
    have hok : st.2.2 = true := by cases h : st.2.2 <;> simp_all
    have ht1 : isWalkType1 M_β Δ G I_mask st.1.1 = false := by
      cases h : isWalkType1 M_β Δ G I_mask st.1.1 <;> simp_all
    have hwn : findHighBranchVertex Δ D G I_mask st.1.1 ≠ G.n := fun h => h2 (decide_eq_true h)
    refine ⟨hok, fun hor => ?_, fun _ _ => ?_⟩
    · rcases hor with h | h
      · rw [ht1] at h; exact absurd h Bool.false_ne_true
      · exact absurd h hwn
    · simp only [hok, Bool.not_true, Bool.false_or, ht1, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, hwn, h3]

/-- Equation lemma exposing `zamirWalk` as an iteration of `zamirWalkStep`. -/
theorem zamirWalk_iterate (k Δ M_β D b : ℕ) (inst : ListColorInstance) (I_mask : List Bool)
    (idx : ℕ) :
    zamirWalk k Δ M_β D b inst I_mask idx =
      (zamirWalkStep k Δ M_β D b (inst.G, I_mask))^[zamirMaxDepth M_β D inst.G.n]
        ((List.replicate inst.G.n true, inst.lists), (Nat.bits idx, true)) := by rfl

/-- Shape and vertex-count guarantees of `walkInducedInstance`. -/
theorem walkInducedInstance_wf {k : ℕ} {G : AdjGraph} {st : WalkState}
    (hL : st.1.2.length = G.n) (hLw : ∀ l ∈ st.1.2, l.length ≤ k) :
    (walkInducedInstance G st).G.n ≤ G.n ∧
    (walkInducedInstance G st).lists.length = (walkInducedInstance G st).G.n ∧
    ∀ l ∈ (walkInducedInstance G st).lists, l.length ≤ k := by
  rw [walkInducedInstance]
  set U := (List.range G.n).filter fun u => st.1.1.getD u false
  refine ⟨by
      rw [induceListColor_G, induceAdjGraph_n]
      exact (List.length_filter_le _ _).trans (by simp),
    by simp [induceListColor_lists, induceListColor_G, induceAdjGraph_n], fun l hl => ?_⟩
  rw [induceListColor_lists, List.mem_map] at hl
  rcases hl with ⟨u, hu, rfl⟩
  have hult : u < G.n := List.mem_range.mp (List.mem_filter.mp hu).1
  rw [List.getD_eq_getElem _ [] (hL.symm ▸ hult)]
  exact hLw _ (List.getElem_mem (hL.symm ▸ hult))

/-- Projection of `walkInducedInstance` as `induceListColor`. -/
theorem walkInducedInstance_eq_induce (G : AdjGraph) (st : WalkState) :
    walkInducedInstance G st =
      induceListColor ⟨G, st.1.2⟩ ((List.range G.n).filter fun u => st.1.1.getD u false) := by rfl

/-- Projection of `walkInducedICur` as a mapped mask over the active vertex list. -/
theorem walkInducedICur_eq_map (Δ : ℕ) (G : AdjGraph) (I_mask : List Bool) (st : WalkState) :
    walkInducedICur Δ G I_mask st =
      ((List.range G.n).filter fun u => st.1.1.getD u false).map fun u =>
        (curInIMask G I_mask st.1.1 Δ).getD u false := by rfl

end Papers.arxiv_2607_27159

