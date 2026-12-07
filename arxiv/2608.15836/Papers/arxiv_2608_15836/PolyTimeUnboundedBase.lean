module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.PolyTimeEnc

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat Unbounded Binary Encoding & Turing-Machine PolyTime DP Solver (Section 5, Part 1)

Implements the flat list-based representation `FlatUnboundedRRRS` and layered-graph dynamic
programming solver `solveUnboundedRRRSFlat` for the unbounded-deviation RR-RS problem (`Δ_{ij} = ∞`,
Section 5 of `arXiv:2608.15836`), and proves `solveUnboundedRRRSFlat_computableInPolyTime`:
deterministic multi-tape Turing-machine polynomial time in the binary encoding length of
`FlatUnboundedRRRS` via a common-denominator invariant across all `n` layers of `G_u^\beta`.
-/

public section

namespace Papers.arxiv_2608_15836

open Turing.MultiTapeTM
section FlatUnboundedEncoding

/-- Binary-encodable flat unbounded item pair `(C_{ij}, cNom_{ij})`. -/
abbrev FlatUnboundedItem := ℚ × ℚ

/-- Binary-encodable flat unbounded item group. -/
abbrev FlatUnboundedGroup := List FlatUnboundedItem

/-- Binary-encodable flat rational unbounded RR-RS instance `((groups, r), Γ)`. -/
abbrev FlatUnboundedRRRS := (List FlatUnboundedGroup × ℕ) × ℚ

/-- Binary encoding of a `FlatUnboundedItem` using `encRat`. -/
abbrev encFlatUnboundedItem : FlatUnboundedItem ↪ List Bool :=
  encPair encRat encRat

/-- Binary encoding of a `FlatUnboundedGroup` using framed lists. -/
abbrev encFlatUnboundedGroup : FlatUnboundedGroup ↪ List Bool :=
  encList encFlatUnboundedItem

/-- Binary encoding of `FlatUnboundedRRRS`: all rationals in `encRat`, `r` in binary `encNat`. -/
abbrev encFlatUnboundedRRRS : FlatUnboundedRRRS ↪ List Bool :=
  encPair (encPair (encList encFlatUnboundedGroup) encNat) encRat

private theorem sum_length_encRat_le_encFlatUnboundedItem (it : FlatUnboundedItem) :
    (encRat it.1).length + (encRat it.2).length ≤ (encFlatUnboundedItem it).length := by
  simp only [encFlatUnboundedItem, length_encPair]
  omega

private theorem length_encFlatUnboundedGroup_cons_ge (it : FlatUnboundedItem)
    (g : FlatUnboundedGroup) :
    (encFlatUnboundedItem it).length + (encFlatUnboundedGroup g).length ≤
      (encFlatUnboundedGroup (it :: g)).length := by
  simp only [encFlatUnboundedGroup, encList_cons, List.length_append, length_frame]
  omega

private theorem length_encFlatUnboundedRRRS_ge (x : FlatUnboundedRRRS) :
    (encList encFlatUnboundedGroup x.1.1).length + (encRat x.2).length ≤
      (encFlatUnboundedRRRS x).length := by
  simp only [encFlatUnboundedRRRS, length_encPair]
  omega

/-- Canonical embedding of a rational `RRRSInstance ℚ` into `FlatUnboundedRRRS`. -/
def toFlatUnboundedRRRS (inst : RRRSInstance ℚ) : FlatUnboundedRRRS :=
  (((List.finRange inst.n).map fun i ↦
      (List.finRange (inst.m i)).map fun j ↦ (inst.C i j, inst.cNom i j),
    inst.r), inst.gamma)

/-- Length of `(toFlatUnboundedRRRS inst).1.1` equals `inst.n`. -/
theorem toFlatUnboundedRRRS_length (inst : RRRSInstance ℚ) :
    (toFlatUnboundedRRRS inst).1.1.length = inst.n := by
  simp [toFlatUnboundedRRRS]

/-- Second component `(toFlatUnboundedRRRS inst).1.2` equals `inst.r`. -/
theorem toFlatUnboundedRRRS_r (inst : RRRSInstance ℚ) :
    (toFlatUnboundedRRRS inst).1.2 = inst.r := by
  unfold toFlatUnboundedRRRS; rfl

/-- Budget component `(toFlatUnboundedRRRS inst).2` equals `inst.gamma`. -/
theorem toFlatUnboundedRRRS_gamma (inst : RRRSInstance ℚ) :
    (toFlatUnboundedRRRS inst).2 = inst.gamma := by
  unfold toFlatUnboundedRRRS; rfl

/-- Group-`i` entry of `(toFlatUnboundedRRRS inst).1.1`. -/
theorem toFlatUnboundedRRRS_getD (inst : RRRSInstance ℚ) (i : Fin inst.n) :
    (toFlatUnboundedRRRS inst).1.1.getD i.1 [] =
      (List.finRange (inst.m i)).map fun j ↦ (inst.C i j, inst.cNom i j) := by
  unfold toFlatUnboundedRRRS
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  have hcast : Fin.cast (List.length_finRange (n := inst.n)) ⟨i.1, by simp⟩ = i := Fin.ext rfl
  rw [hcast]

/-- Updating `r` in `RRRSInstance ℚ` updates only the `r` field of `toFlatUnboundedRRRS`. -/
theorem toFlatUnboundedRRRS_with_r (inst : RRRSInstance ℚ) (r' : ℕ) (hr' : r' ≤ inst.n) :
    toFlatUnboundedRRRS { inst with r := r', hr := hr' } =
      (((toFlatUnboundedRRRS inst).1.1, r'), (toFlatUnboundedRRRS inst).2) := by
  unfold toFlatUnboundedRRRS; rfl

end FlatUnboundedEncoding

section FlatUnboundedAlgorithm

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

/-- Minimum group size in a flat list of unbounded groups (`0` if empty). -/
def minGroupSizeFlat (groups : List FlatUnboundedGroup) : ℕ :=
  (groups.foldl (fun (acc : Option ℕ) g ↦
    acc.elim (some g.length) fun m ↦ some (min m g.length)) none).getD 0

/-- Unfolding `minGroupSizeFlat`. -/
theorem minGroupSizeFlat_eq (groups : List FlatUnboundedGroup) :
    minGroupSizeFlat groups =
      (groups.foldl (fun (acc : Option ℕ) g ↦
        acc.elim (some g.length) fun m ↦ some (min m g.length)) none).getD 0 := by
  unfold minGroupSizeFlat; rfl

private theorem minGroupSizeFlat_polyTime :
    ComputableInPolyTime minGroupSizeFlat (encList encFlatUnboundedGroup) encUnary := by
  unfold minGroupSizeFlat
  let encOpt := encOption encUnary
  let encIn := encPair (encList encFlatUnboundedGroup) (encPair encOpt encFlatUnboundedGroup)
  have hstep : ComputableInPolyTime
      (fun p : Option ℕ × FlatUnboundedGroup ↦
        p.1.elim (some p.2.length) fun m ↦ some (min m p.2.length))
      (encPair encOpt encFlatUnboundedGroup) encOpt := by
    refine ComputableInPolyTime.optionElimWithInput
      (ComputableInPolyTime.fst encOpt encFlatUnboundedGroup)
      ((ComputableInPolyTime.optionSome encUnary).comp
        ((ComputableInPolyTime.length_list encFlatUnboundedItem).comp
          (ComputableInPolyTime.snd encOpt encFlatUnboundedGroup))) ?_
    have hm := ComputableInPolyTime.snd (encPair encOpt encFlatUnboundedGroup) encUnary
    have hglen := (ComputableInPolyTime.length_list encFlatUnboundedItem).comp
      ((ComputableInPolyTime.snd encOpt encFlatUnboundedGroup).comp
        (ComputableInPolyTime.fst (encPair encOpt encFlatUnboundedGroup) encUnary))
    exact (ComputableInPolyTime.optionSome encUnary).comp
      (ComputableInPolyTime.unary_min.comp (hm.prod hglen))
  have hfold := ComputableInPolyTime.foldl_spec
    (encA := encFlatUnboundedGroup) (encB := encOpt) (encL := encList encFlatUnboundedGroup)
    (step := fun (acc : Option ℕ) (g : FlatUnboundedGroup) ↦
      acc.elim (some g.length) fun m ↦ some (min m g.length))
    ComputableInPolyTime.id' (ComputableInPolyTime.const (none : Option ℕ)) hstep
    (fun groups _ acc ↦ ∀ m, acc = some m → m ≤ (encList encFlatUnboundedGroup groups).length)
    (fun _ _ h ↦ by cases h)
    (fun groups consumed acc g hpref hacc m hm ↦ by
      have hg_le : g.length ≤ (encList encFlatUnboundedGroup groups).length :=
        (SizedListEncoding.length_le (encA := encFlatUnboundedItem)
          (encL := encFlatUnboundedGroup) g).trans
          (SizedListEncoding.length_elem_le (encA := encFlatUnboundedGroup)
            (encL := encList encFlatUnboundedGroup) groups g (hpref.subset (by simp)))
      cases acc with
      | none =>
        change some g.length = some m at hm
        cases hm
        exact hg_le
      | some a =>
        change some (min a g.length) = some m at hm
        cases hm
        exact (min_le_right a g.length).trans hg_le)
    (size := fun groups ↦ (encList encFlatUnboundedGroup groups).length + 1)
    (PolyBounded.self.add (PolyBounded.const 1))
    (fun groups _ acc _ hacc ↦ by
      refine encOption_length_le encUnary acc fun m hm ↦ ?_
      simpa [encUnary_apply] using hacc m hm)
  exact ComputableInPolyTime.optionGetDWithInput hfold.1 (ComputableInPolyTime.const 0)

/-- Numeric value `γ` of unbounded tag code `t ∈ {0, 1, 2}`:
`0 ↦ 0`, `1 ↦ β`, `2 ↦ 1 - ⌊β⁻¹⌋₊ β`. -/
def utagCodeVal (β : ℚ) (t : ℕ) : ℚ :=
  if t == 0 then 0
  else if t == 1 then β
  else 1 - ((β⁻¹.floor : ℤ) : ℚ) * β

@[simp] theorem utagCodeVal_zero (β : ℚ) : utagCodeVal β 0 = 0 := by
  unfold utagCodeVal; rfl

@[simp] theorem utagCodeVal_one (β : ℚ) : utagCodeVal β 1 = β := by
  unfold utagCodeVal; rfl

@[simp] theorem utagCodeVal_two (β : ℚ) :
    utagCodeVal β 2 = 1 - ((β⁻¹.floor : ℤ) : ℚ) * β := by
  unfold utagCodeVal; rfl

/-- `rem`-count increment of unbounded tag code `t`. -/
def utagCodeAInc (t : ℕ) : ℕ :=
  if t == 2 then 1 else 0

/-- `beta`-count increment of unbounded tag code `t`. -/
def utagCodeBInc (t : ℕ) : ℕ :=
  if t == 1 then 1 else 0

@[simp] theorem utagCodeAInc_zero : utagCodeAInc 0 = 0 := by unfold utagCodeAInc; rfl
@[simp] theorem utagCodeAInc_one : utagCodeAInc 1 = 0 := by unfold utagCodeAInc; rfl
@[simp] theorem utagCodeAInc_two : utagCodeAInc 2 = 1 := by unfold utagCodeAInc; rfl
@[simp] theorem utagCodeBInc_zero : utagCodeBInc 0 = 0 := by unfold utagCodeBInc; rfl
@[simp] theorem utagCodeBInc_one : utagCodeBInc 1 = 1 := by unfold utagCodeBInc; rfl
@[simp] theorem utagCodeBInc_two : utagCodeBInc 2 = 0 := by unfold utagCodeBInc; rfl

/-- Flat candidate set `B_u` of values for `β ∈ [1 / m_min, 1]`. -/
def uflatBetaCandidates (x : FlatUnboundedRRRS) : List ℚ :=
  let n := x.1.1.length
  let mMin := minGroupSizeFlat x.1.1
  let rQ : ℚ := (x.1.2 : ℚ)
  let mMinQ : ℚ := ((mMin : ℤ) : ℚ)
  let recips : List ℚ :=
    (List.range mMin).map fun k : ℕ ↦ (((k + 1 : ℕ) : ℤ) : ℚ)⁻¹
  let fracs : List ℚ :=
    (List.range (n + 1)).flatMap fun l₂ : ℕ ↦
      ((List.range (n * (mMin + 1) + 1)).map fun t : ℕ ↦
        let d : ℤ := (t : ℤ) - ((n * mMin : ℕ) : ℤ)
        if decide (d = 0) then (0 : ℚ)
        else (rQ - ((l₂ : ℤ) : ℚ)) / (d : ℚ)).filter
          fun q ↦ !(mMin == 0) && decide (mMinQ⁻¹ ≤ q) && decide (q ≤ 1)
  recips ++ fracs

/-- Membership characterization for `uflatBetaCandidates`. -/
theorem mem_uflatBetaCandidates_iff (x : FlatUnboundedRRRS) (β : ℚ) :
    let n := x.1.1.length
    let mMin := minGroupSizeFlat x.1.1
    β ∈ uflatBetaCandidates x ↔
      (∃ k < mMin, β = ((k + 1 : ℕ) : ℚ)⁻¹) ∨
      ∃ l₂ < n + 1, ∃ t < n * (mMin + 1) + 1,
        let d : ℤ := (t : ℤ) - ((n * mMin : ℕ) : ℤ)
        β = (if d = 0 then (0 : ℚ) else ((x.1.2 : ℚ) - (l₂ : ℚ)) / (d : ℚ)) ∧
        0 < mMin ∧ (mMin : ℚ)⁻¹ ≤ β ∧ β ≤ 1 := by
  unfold uflatBetaCandidates
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, Int.cast_natCast,
    Nat.pos_iff_ne_zero]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨l₂, hl₂, ⟨t, ht, rfl⟩, ⟨hne, hlow⟩, h1⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨l₂, hl₂, t, ht, rfl, hne, hlow, h1⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨l₂, hl₂, t, ht, rfl, hne, hlow, h1⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨l₂, hl₂, ⟨t, ht, rfl⟩, ⟨hne, hlow⟩, h1⟩

private theorem uflatBetaCandidates_polyTime :
    ComputableInPolyTime uflatBetaCandidates encFlatUnboundedRRRS (encList encRat) := by
  unfold uflatBetaCandidates
  have hgroups : ComputableInPolyTime (fun x : FlatUnboundedRRRS ↦ x.1.1)
      encFlatUnboundedRRRS (encList encFlatUnboundedGroup) :=
    (ComputableInPolyTime.fst (encList encFlatUnboundedGroup) encNat).comp
      (ComputableInPolyTime.fst (encPair (encList encFlatUnboundedGroup) encNat) encRat)
  have hn : ComputableInPolyTime (fun x : FlatUnboundedRRRS ↦ x.1.1.length)
      encFlatUnboundedRRRS encUnary :=
    (ComputableInPolyTime.length_list encFlatUnboundedGroup).comp hgroups
  have hm : ComputableInPolyTime (fun x : FlatUnboundedRRRS ↦ minGroupSizeFlat x.1.1)
      encFlatUnboundedRRRS encUnary :=
    minGroupSizeFlat_polyTime.comp hgroups
  have hrQ : ComputableInPolyTime (fun x : FlatUnboundedRRRS ↦ (x.1.2 : ℚ))
      encFlatUnboundedRRRS encRat :=
    ComputableInPolyTime.rat_natCast.comp
      ((ComputableInPolyTime.snd (encList encFlatUnboundedGroup) encNat).comp
        (ComputableInPolyTime.fst (encPair (encList encFlatUnboundedGroup) encNat) encRat))
  have hrecips : ComputableInPolyTime
      (fun x : FlatUnboundedRRRS ↦
        (List.range (minGroupSizeFlat x.1.1)).map fun k : ℕ ↦ (((k + 1 : ℕ) : ℤ) : ℚ)⁻¹)
      encFlatUnboundedRRRS (encList encRat) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary) (ComputableInPolyTime.range.comp hm)
      (ComputableInPolyTime.rat_inv'
        (ComputableInPolyTime.rat_intCast.comp
          (ComputableInPolyTime.intBin_natCast_unary.comp
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.snd encFlatUnboundedRRRS encUnary)
              (ComputableInPolyTime.const 1)))))
  have hfracs : ComputableInPolyTime
      (fun x : FlatUnboundedRRRS ↦
        (List.range (x.1.1.length + 1)).flatMap fun l₂ : ℕ ↦
          ((List.range (x.1.1.length * (minGroupSizeFlat x.1.1 + 1) + 1)).map fun t : ℕ ↦
            let d : ℤ := (t : ℤ) - ((x.1.1.length * minGroupSizeFlat x.1.1 : ℕ) : ℤ)
            if decide (d = 0) then (0 : ℚ)
            else ((x.1.2 : ℚ) - ((l₂ : ℤ) : ℚ)) / (d : ℚ)).filter
              fun q ↦ !(minGroupSizeFlat x.1.1 == 0) &&
                decide (((((minGroupSizeFlat x.1.1 : ℤ) : ℚ))⁻¹ ≤ q)) &&
                decide (q ≤ 1))
      encFlatUnboundedRRRS (encList encRat) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))) ?_
    let encXL := encPair encFlatUnboundedRRRS encUnary
    have hfstXL := ComputableInPolyTime.fst encFlatUnboundedRRRS encUnary
    have hsndXL := ComputableInPolyTime.snd encFlatUnboundedRRRS encUnary
    refine ComputableInPolyTime.filterWithInput (encA := encRat) ?_ ?_
    · refine ComputableInPolyTime.mapWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (hn.comp hfstXL)
              (ComputableInPolyTime.unary_add' (hm.comp hfstXL) (ComputableInPolyTime.const 1)))
            (ComputableInPolyTime.const 1))) ?_
      let encXLT := encPair encXL encUnary
      have hxlt_x : ComputableInPolyTime (fun q : (FlatUnboundedRRRS × ℕ) × ℕ ↦ q.1.1)
          encXLT encFlatUnboundedRRRS :=
        hfstXL.comp (ComputableInPolyTime.fst encXL encUnary)
      have hxlt_l2 : ComputableInPolyTime (fun q : (FlatUnboundedRRRS × ℕ) × ℕ ↦ q.1.2)
          encXLT encUnary :=
        hsndXL.comp (ComputableInPolyTime.fst encXL encUnary)
      have hxlt_t : ComputableInPolyTime (fun q : (FlatUnboundedRRRS × ℕ) × ℕ ↦ q.2)
          encXLT encUnary :=
        ComputableInPolyTime.snd encXL encUnary
      have hd : ComputableInPolyTime
          (fun q : (FlatUnboundedRRRS × ℕ) × ℕ ↦
            (q.2 : ℤ) - ((q.1.1.1.1.length * minGroupSizeFlat q.1.1.1.1 : ℕ) : ℤ))
          encXLT encIntBin :=
        ComputableInPolyTime.intBin_sub'
          (ComputableInPolyTime.intBin_natCast_unary.comp hxlt_t)
          (ComputableInPolyTime.intBin_natCast_unary.comp
            (ComputableInPolyTime.unary_mul' (hn.comp hxlt_x) (hm.comp hxlt_x)))
      have hl2Q : ComputableInPolyTime (fun q : (FlatUnboundedRRRS × ℕ) × ℕ ↦ ((q.1.2 : ℤ) : ℚ))
          encXLT encRat :=
        ComputableInPolyTime.rat_intCast.comp
          (ComputableInPolyTime.intBin_natCast_unary.comp hxlt_l2)
      exact ComputableInPolyTime.ite
        (ComputableInPolyTime.intBin_isZero.comp hd)
        (ComputableInPolyTime.const (0 : ℚ))
        (ComputableInPolyTime.rat_div'
          (ComputableInPolyTime.rat_sub' (hrQ.comp hxlt_x) hl2Q)
          (ComputableInPolyTime.rat_intCast.comp hd))
    · have hq := ComputableInPolyTime.snd encXL encRat
      have hmXL := hm.comp (hfstXL.comp (ComputableInPolyTime.fst encXL encRat))
      have hmPos := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_beq hmXL (ComputableInPolyTime.const 0))
      have hmInv := ComputableInPolyTime.rat_inv'
        (ComputableInPolyTime.rat_intCast.comp
          (ComputableInPolyTime.intBin_natCast_unary.comp hmXL))
      have hlow := ComputableInPolyTime.rat_le' hmInv hq
      have h1 := ComputableInPolyTime.rat_le' hq (ComputableInPolyTime.const (1 : ℚ))
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hmPos.prod hlow)).prod h1)
  exact (ComputableInPolyTime.listAppend encRat).comp (hrecips.prod hfracs)

/-- Flat cost of selecting item `(it, pIdx)` in group `g` for `(β, γ)` in the unbounded model. -/
def uflatItemCost (g : FlatUnboundedGroup) (β γ : ℚ) (it : FlatUnboundedItem) (pIdx : ℕ) : ℚ :=
  let other : List (ℚ × ℚ) :=
    (g.zipIdx.filter fun q ↦ q.2 != pIdx).map fun q ↦ (q.1.2, β)
  let sorted := sortFlatPieces other
  it.1 + it.2 * γ + flatGreedyCost sorted (1 - γ)

/-- Unfolding equation for `uflatItemCost`. -/
theorem uflatItemCost_eq (g : FlatUnboundedGroup) (β γ : ℚ) (it : FlatUnboundedItem)
    (pIdx : ℕ) :
    uflatItemCost g β γ it pIdx =
      let other : List (ℚ × ℚ) :=
        (g.zipIdx.filter fun q ↦ q.2 != pIdx).map fun q ↦ (q.1.2, β)
      it.1 + it.2 * γ + flatGreedyCost (sortFlatPieces other) (1 - γ) := by
  unfold uflatItemCost; rfl

private theorem uflatItemCost_polyTime :
    ComputableInPolyTime
      (fun q : ((FlatUnboundedGroup × ℚ) × ℚ) × (FlatUnboundedItem × ℕ) ↦
        uflatItemCost q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encFlatUnboundedGroup encRat) encRat)
        (encPair encFlatUnboundedItem encUnary))
      encRat := by
  unfold uflatItemCost
  let encA := encPair encFlatUnboundedGroup encRat
  let encB := encPair encA encRat
  let encC := encPair encFlatUnboundedItem encUnary
  let encQ := encPair encB encC
  let encP := encPair encRat encRat
  have hqB := ComputableInPolyTime.fst encB encC
  have hqC := ComputableInPolyTime.snd encB encC
  have hqA := (ComputableInPolyTime.fst encA encRat).comp hqB
  have hg := (ComputableInPolyTime.fst encFlatUnboundedGroup encRat).comp hqA
  have hβ := (ComputableInPolyTime.snd encFlatUnboundedGroup encRat).comp hqA
  have hγ := (ComputableInPolyTime.snd encA encRat).comp hqB
  have hit := (ComputableInPolyTime.fst encFlatUnboundedItem encUnary).comp hqC
  have hpIdx := (ComputableInPolyTime.snd encFlatUnboundedItem encUnary).comp hqC
  have hC := (ComputableInPolyTime.fst encRat encRat).comp hit
  have hcNom := (ComputableInPolyTime.snd encRat encRat).comp hit
  have hfilt : ComputableInPolyTime
      (fun q : ((FlatUnboundedGroup × ℚ) × ℚ) × (FlatUnboundedItem × ℕ) ↦
        q.1.1.1.zipIdx.filter fun r ↦ r.2 != q.2.2)
      encQ (encList encC) := by
    refine ComputableInPolyTime.filterWithInput (encA := encC)
      ((ComputableInPolyTime.zipIdx encFlatUnboundedItem).comp hg) ?_
    have hrIdx := (ComputableInPolyTime.snd encFlatUnboundedItem encUnary).comp
      (ComputableInPolyTime.snd encQ encC)
    have hqIdx := hpIdx.comp (ComputableInPolyTime.fst encQ encC)
    exact (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_beq hrIdx hqIdx)).of_enc_eq fun _ ↦ by simp [bne]
  have hother : ComputableInPolyTime
      (fun q : ((FlatUnboundedGroup × ℚ) × ℚ) × (FlatUnboundedItem × ℕ) ↦
        (q.1.1.1.zipIdx.filter fun r ↦ r.2 != q.2.2).map fun r ↦ (r.1.2, q.1.1.2))
      encQ (encList encP) := by
    refine ComputableInPolyTime.mapWithInput (encA := encC) hfilt ?_
    have hrit := (ComputableInPolyTime.fst encFlatUnboundedItem encUnary).comp
      (ComputableInPolyTime.snd encQ encC)
    have hc1 := (ComputableInPolyTime.snd encRat encRat).comp hrit
    have hβ1 := hβ.comp (ComputableInPolyTime.fst encQ encC)
    exact hc1.prod hβ1
  have hgreed := flatGreedyCost_polyTime.comp
    ((sortFlatPieces_polyTime.comp hother).prod
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ)) hγ))
  exact ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_add' hC (ComputableInPolyTime.rat_mul' hcNom hγ))
    hgreed

/-- Flat per-group optimal arc entry `(f_i^\gamma, j_i^\gamma)` in the unbounded model, returning
`none` when `γ` is invalid for `(g, β)` or `g` is empty. -/
def uflatGroupArcEntry (g : FlatUnboundedGroup) (β γ : ℚ) : Option (ℚ × ℕ) :=
  if decide (0 ≤ γ) && decide (γ ≤ β) &&
      decide (1 - γ ≤ (((g.length - 1 : ℕ) : ℤ) : ℚ) * β) then
    (g.zipIdx.map fun p ↦ some (uflatItemCost g β γ p.1 p.2, p.2)).foldl flatOptMin none
  else
    none

/-- Unfolding equation for `uflatGroupArcEntry`. -/
theorem uflatGroupArcEntry_eq (g : FlatUnboundedGroup) (β γ : ℚ) :
    uflatGroupArcEntry g β γ =
      if decide (0 ≤ γ) && decide (γ ≤ β) &&
          decide (1 - γ ≤ (((g.length - 1 : ℕ) : ℤ) : ℚ) * β) then
        (g.zipIdx.map fun p ↦ some (uflatItemCost g β γ p.1 p.2, p.2)).foldl flatOptMin none
      else none := by
  unfold uflatGroupArcEntry; rfl

private theorem uflatGroupArcEntry_polyTime :
    ComputableInPolyTime (fun q : (FlatUnboundedGroup × ℚ) × ℚ ↦
        uflatGroupArcEntry q.1.1 q.1.2 q.2)
      (encPair (encPair encFlatUnboundedGroup encRat) encRat)
      (encOption (encPair encRat encUnary)) := by
  unfold uflatGroupArcEntry
  let encA := encPair encFlatUnboundedGroup encRat
  let encQ := encPair encA encRat
  let encC := encPair encFlatUnboundedItem encUnary
  have hg := (ComputableInPolyTime.fst encFlatUnboundedGroup encRat).comp
    (ComputableInPolyTime.fst encA encRat)
  have hβ := (ComputableInPolyTime.snd encFlatUnboundedGroup encRat).comp
    (ComputableInPolyTime.fst encA encRat)
  have hγ := ComputableInPolyTime.snd encA encRat
  have h1 := ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hγ
  have h2 := ComputableInPolyTime.rat_le' hγ hβ
  have hgm1 := ComputableInPolyTime.rat_intCast.comp
    (ComputableInPolyTime.intBin_natCast_unary.comp
      (ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.length_list encFlatUnboundedItem).comp hg)
        (ComputableInPolyTime.const 1)))
  have h3 := ComputableInPolyTime.rat_le'
    (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ)) hγ)
    (ComputableInPolyTime.rat_mul' hgm1 hβ)
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  have hlist : ComputableInPolyTime
      (fun q : (FlatUnboundedGroup × ℚ) × ℚ ↦
        q.1.1.zipIdx.map fun p ↦ some (uflatItemCost q.1.1 q.1.2 q.2 p.1 p.2, p.2))
      encQ (encList (encOption (encPair encRat encUnary))) :=
    ComputableInPolyTime.mapWithInput (encA := encC)
      ((ComputableInPolyTime.zipIdx encFlatUnboundedItem).comp hg)
      ((ComputableInPolyTime.optionSome (encPair encRat encUnary)).comp
        (uflatItemCost_polyTime.prod
          ((ComputableInPolyTime.snd encFlatUnboundedItem encUnary).comp
            (ComputableInPolyTime.snd encQ encC))))
  exact ComputableInPolyTime.ite hcond (foldl_flatOptMin_polyTime hlist)
    (ComputableInPolyTime.const none)

/-- Three-entry unbounded flat arc-cost table for one group across `t ∈ {0, 1, 2}`. -/
def uflatGroupTable (β : ℚ) (g : FlatUnboundedGroup) : List (Option (ℚ × ℕ)) :=
  (List.range 3).map fun t ↦ uflatGroupArcEntry g β (utagCodeVal β t)

/-- All `n` unbounded group arc-cost tables for `(x, β)`. -/
def uflatAllTables (x : FlatUnboundedRRRS) (β : ℚ) : List (List (Option (ℚ × ℕ))) :=
  x.1.1.map fun g ↦ uflatGroupTable β g

/-- Indexed lookup into `uflatAllTables` for valid group `i` and tag code `t < 3`. -/
theorem uflatAllTables_getD (x : FlatUnboundedRRRS) (β : ℚ) {i t : ℕ}
    (hi : i < x.1.1.length) (ht : t < 3) :
    ((uflatAllTables x β).getD i []).getD t none =
      uflatGroupArcEntry (x.1.1.getD i []) β (utagCodeVal β t) := by
  unfold uflatAllTables uflatGroupTable
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [ht]), Option.map_some,
    Option.getD_some, List.getElem_range]
  rfl

private theorem utagCodeVal_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ utagCodeVal p.1 p.2)
      (encPair encRat encUnary) encRat := by
  unfold utagCodeVal
  have hβ := ComputableInPolyTime.fst encRat encUnary
  have ht := ComputableInPolyTime.snd encRat encUnary
  have h0 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)
  have h1 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 1)
  have hrem := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ))
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_intCast.comp
        (ComputableInPolyTime.rat_floor' (ComputableInPolyTime.rat_inv' hβ)))
      hβ)
  exact ComputableInPolyTime.ite h0 (ComputableInPolyTime.const (0 : ℚ))
    (ComputableInPolyTime.ite h1 hβ hrem)

private theorem uflatGroupTable_polyTime :
    ComputableInPolyTime (fun q : ℚ × FlatUnboundedGroup ↦ uflatGroupTable q.1 q.2)
      (encPair encRat encFlatUnboundedGroup) (encList (encOption (encPair encRat encUnary))) := by
  let encQ := encPair encRat encFlatUnboundedGroup
  have hrng : ComputableInPolyTime (fun _ : ℚ × FlatUnboundedGroup ↦ List.range 3)
      encQ (encList encUnary) :=
    ComputableInPolyTime.const (List.range 3)
  have hβ : ComputableInPolyTime (fun q : (ℚ × FlatUnboundedGroup) × ℕ ↦ q.1.1)
      (encPair encQ encUnary) encRat :=
    (ComputableInPolyTime.fst encRat encFlatUnboundedGroup).comp
      (ComputableInPolyTime.fst encQ encUnary)
  have hg : ComputableInPolyTime (fun q : (ℚ × FlatUnboundedGroup) × ℕ ↦ q.1.2)
      (encPair encQ encUnary) encFlatUnboundedGroup :=
    (ComputableInPolyTime.snd encRat encFlatUnboundedGroup).comp
      (ComputableInPolyTime.fst encQ encUnary)
  have ht : ComputableInPolyTime (fun q : (ℚ × FlatUnboundedGroup) × ℕ ↦ q.2)
      (encPair encQ encUnary) encUnary :=
    ComputableInPolyTime.snd encQ encUnary
  have htag : ComputableInPolyTime (fun q : (ℚ × FlatUnboundedGroup) × ℕ ↦ utagCodeVal q.1.1 q.2)
      (encPair encQ encUnary) encRat :=
    (utagCodeVal_polyTime.comp (hβ.prod ht)).of_enc_eq fun _ ↦ rfl
  have hbody : ComputableInPolyTime
      (fun q : (ℚ × FlatUnboundedGroup) × ℕ ↦
        uflatGroupArcEntry q.1.2 q.1.1 (utagCodeVal q.1.1 q.2))
      (encPair encQ encUnary) (encOption (encPair encRat encUnary)) :=
    (uflatGroupArcEntry_polyTime.comp ((hg.prod hβ).prod htag)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrng).of_enc_eq fun _ ↦ rfl

private theorem flatUnboundedRRRS_groups_polyTime :
    ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦ p.1.1.1)
      (encPair encFlatUnboundedRRRS encRat) (encList encFlatUnboundedGroup) :=
  (ComputableInPolyTime.fst (encList encFlatUnboundedGroup) encNat).comp
    ((ComputableInPolyTime.fst (encPair (encList encFlatUnboundedGroup) encNat) encRat).comp
      (ComputableInPolyTime.fst encFlatUnboundedRRRS encRat))

private theorem uflatAllTables_polyTime :
    ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦ uflatAllTables p.1 p.2)
      (encPair encFlatUnboundedRRRS encRat)
      (encList (encList (encOption (encPair encRat encUnary)))) := by
  let encIn := encPair encFlatUnboundedRRRS encRat
  have hgroups := flatUnboundedRRRS_groups_polyTime
  have hβ : ComputableInPolyTime (fun q : (FlatUnboundedRRRS × ℚ) × FlatUnboundedGroup ↦ q.1.2)
      (encPair encIn encFlatUnboundedGroup) encRat :=
    (ComputableInPolyTime.snd encFlatUnboundedRRRS encRat).comp
      (ComputableInPolyTime.fst encIn encFlatUnboundedGroup)
  have hg : ComputableInPolyTime (fun q : (FlatUnboundedRRRS × ℚ) × FlatUnboundedGroup ↦ q.2)
      (encPair encIn encFlatUnboundedGroup) encFlatUnboundedGroup :=
    ComputableInPolyTime.snd encIn encFlatUnboundedGroup
  have hbody : ComputableInPolyTime
      (fun q : (FlatUnboundedRRRS × ℚ) × FlatUnboundedGroup ↦ uflatGroupTable q.1.2 q.2)
      (encPair encIn encFlatUnboundedGroup) (encList (encOption (encPair encRat encUnary))) :=
    (uflatGroupTable_polyTime.comp (hβ.prod hg)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hgroups).of_enc_eq fun _ ↦ rfl

/-- DP layer type for the unbounded solver. -/
abbrev UFlatDPLayer := List (Option (ℚ × List ℕ))

/-- Encoding of `UFlatDPLayer`. -/
abbrev encUFlatDPLayer : UFlatDPLayer ↪ List Bool :=
  encList (encOption encFlatOut)

/-- Base DP layer at `k = n` of `G_u^\beta` (`(n + 1) * (n + 1)` entries). -/
def uflatDPBaseLayer (x : FlatUnboundedRRRS) (β : ℚ) : UFlatDPLayer :=
  let n := x.1.1.length
  let rQ : ℚ := (x.1.2 : ℚ)
  let remVal := utagCodeVal β 2
  (List.range (n + 1)).flatMap fun (a : ℕ) ↦
    (List.range (n + 1)).map fun (b : ℕ) ↦
      let lab : ℚ := ((a : ℤ) : ℚ) * remVal + ((b : ℤ) : ℚ) * β
      if decide (rQ ≤ lab) then some (0, []) else none

/-- Length of `uflatDPBaseLayer`. -/
theorem uflatDPBaseLayer_length (x : FlatUnboundedRRRS) (β : ℚ) :
    (uflatDPBaseLayer x β).length = (x.1.1.length + 1) * (x.1.1.length + 1) := by
  unfold uflatDPBaseLayer
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem uflatMap_range_getD_aux {α : Type} (R W : ℕ) (f : ℕ → ℕ → α) (d : α)
    {a b : ℕ} (ha : a < R) (hb : b < W) :
    ((List.range R).flatMap fun i ↦ (List.range W).map fun j ↦ f i j).getD (a * W + b) d =
      f a b := by
  induction R with
  | zero => omega
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen_pre : ((List.range r).flatMap fun i ↦ (List.range W).map fun j ↦ f i j).length =
        r * W := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]
    by_cases hlt : a < r
    · have hidx : a * W + b < r * W := by nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using ih hlt
    · have har : a = r := by omega
      subst har
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_pre,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [hb]), Option.getD_some,
        List.getElem_map, List.getElem_range]

/-- Indexed lookup into `uflatDPBaseLayer`. -/
theorem uflatDPBaseLayer_getD (x : FlatUnboundedRRRS) (β : ℚ) {a b : ℕ}
    (ha : a < x.1.1.length + 1) (hb : b < x.1.1.length + 1) :
    (uflatDPBaseLayer x β).getD (a * (x.1.1.length + 1) + b) none =
      if decide ((x.1.2 : ℚ) ≤ (a : ℚ) * utagCodeVal β 2 + (b : ℚ) * β)
      then some (0, []) else none := by
  unfold uflatDPBaseLayer
  dsimp only
  rw [uflatMap_range_getD_aux _ _ _ none ha hb]
  simp

private theorem uflatDPBaseLayer_polyTime :
    ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦ uflatDPBaseLayer p.1 p.2)
      (encPair encFlatUnboundedRRRS encRat) encUFlatDPLayer := by
  unfold uflatDPBaseLayer
  let encIn := encPair encFlatUnboundedRRRS encRat
  let encInA := encPair encIn encUnary
  let encInAB := encPair encInA encUnary
  have hgroups := flatUnboundedRRRS_groups_polyTime
  have hn := (ComputableInPolyTime.length_list encFlatUnboundedGroup).comp hgroups
  have hrQ : ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦ (p.1.1.2 : ℚ)) encIn encRat :=
    ComputableInPolyTime.rat_natCast.comp
      ((ComputableInPolyTime.snd (encList encFlatUnboundedGroup) encNat).comp
        ((ComputableInPolyTime.fst (encPair (encList encFlatUnboundedGroup) encNat) encRat).comp
          (ComputableInPolyTime.fst encFlatUnboundedRRRS encRat)))
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))) ?_
  have hfstA := ComputableInPolyTime.fst encIn encUnary
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' (hn.comp hfstA) (ComputableInPolyTime.const 1))) ?_
  have hInAB := hfstA.comp (ComputableInPolyTime.fst encInA encUnary)
  have ha := (ComputableInPolyTime.snd encIn encUnary).comp
    (ComputableInPolyTime.fst encInA encUnary)
  have hb := ComputableInPolyTime.snd encInA encUnary
  have haQ := ComputableInPolyTime.rat_intCast.comp
    (ComputableInPolyTime.intBin_natCast_unary.comp ha)
  have hbQ := ComputableInPolyTime.rat_intCast.comp
    (ComputableInPolyTime.intBin_natCast_unary.comp hb)
  have hβ := (ComputableInPolyTime.snd encFlatUnboundedRRRS encRat).comp hInAB
  have hrem := (utagCodeVal_polyTime.comp (hβ.prod (ComputableInPolyTime.const 2))).of_enc_eq
    fun _ ↦ rfl
  have hlab := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_mul' haQ hrem) (ComputableInPolyTime.rat_mul' hbQ hβ)
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.rat_le' (hrQ.comp hInAB) hlab)
    (ComputableInPolyTime.const (some ((0 : ℚ), ([] : List ℕ))))
    (ComputableInPolyTime.const none)

/-- One candidate transition from `(k, a, b)` in `G_u^\beta` along tag code `t ∈ {0, 1, 2}`. -/
def uflatRelaxOneTag (k a b : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : UFlatDPLayer) (t : ℕ) : Option (ℚ × List ℕ) :=
  let a' := a + utagCodeAInc t
  let b' := b + utagCodeBInc t
  let nextIdx := a' * (k + 2) + b'
  (tab.getD t none).elim none fun fp ↦
    (nextLayer.getD nextIdx none).elim none fun np ↦
      some (fp.1 + np.1, fp.2 :: np.2)

/-- Unfolding equation for `uflatRelaxOneTag`. -/
theorem uflatRelaxOneTag_eq (k a b : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : UFlatDPLayer) (t : ℕ) :
    uflatRelaxOneTag k a b tab nextLayer t =
      (tab.getD t none).elim none fun fp ↦
        (nextLayer.getD ((a + utagCodeAInc t) * (k + 2) + (b + utagCodeBInc t))
          none).elim none fun np ↦
          some (fp.1 + np.1, fp.2 :: np.2) := by
  unfold uflatRelaxOneTag; rfl

/-- Relax all 3 tag codes `{0, 1, 2}` from state `(k, a, b)` in `G_u^\beta`. -/
def uflatRelaxTags (k a b : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : UFlatDPLayer) : Option (ℚ × List ℕ) :=
  ((List.range 3).map fun t ↦ uflatRelaxOneTag k a b tab nextLayer t).foldl flatOptMin none

/-- Unfolding equation for `uflatRelaxTags`. -/
theorem uflatRelaxTags_eq (k a b : ℕ) (tab : List (Option (ℚ × ℕ)))
    (nextLayer : UFlatDPLayer) :
    uflatRelaxTags k a b tab nextLayer =
      ((List.range 3).map fun t ↦ uflatRelaxOneTag k a b tab nextLayer t).foldl
        flatOptMin none := by
  unfold uflatRelaxTags; rfl

/-- One backward DP step on `G_u^\beta`: given `(n, tables)` and `(d, nextLayer)`, computes
`(d + 1, curLayer)` at layer `k = n - (d + 1)`. -/
def uflatDPStep (par : ℕ × List (List (Option (ℚ × ℕ))))
    (st : ℕ × UFlatDPLayer) : ℕ × UFlatDPLayer :=
  let n := par.1
  let k := n - (st.1 + 1)
  let tab := par.2.getD k []
  let curLayer : UFlatDPLayer :=
    (List.range (k + 1)).flatMap fun a ↦
      (List.range (k + 1)).map fun b ↦
        uflatRelaxTags k a b tab st.2
  (st.1 + 1, curLayer)

/-- Step counter increment of `uflatDPStep`. -/
theorem uflatDPStep_fst (par : ℕ × List (List (Option (ℚ × ℕ)))) (st : ℕ × UFlatDPLayer) :
    (uflatDPStep par st).1 = st.1 + 1 := by
  unfold uflatDPStep; rfl

/-- Layer length of `uflatDPStep`. -/
theorem uflatDPStep_snd_length (par : ℕ × List (List (Option (ℚ × ℕ))))
    (st : ℕ × UFlatDPLayer) :
    let k := par.1 - (st.1 + 1)
    (uflatDPStep par st).2.length = (k + 1) * (k + 1) := by
  unfold uflatDPStep
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-- Indexed lookup into `(uflatDPStep par st).2`. -/
theorem uflatDPStep_snd_getD (par : ℕ × List (List (Option (ℚ × ℕ))))
    (st : ℕ × UFlatDPLayer) {a b : ℕ}
    (ha : a < par.1 - (st.1 + 1) + 1) (hb : b < par.1 - (st.1 + 1) + 1) :
    let k := par.1 - (st.1 + 1)
    (uflatDPStep par st).2.getD (a * (k + 1) + b) none =
      uflatRelaxTags k a b (par.2.getD k []) st.2 := by
  unfold uflatDPStep
  exact uflatMap_range_getD_aux _ _ _ none ha hb

private theorem uflatDPStep_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List (List (Option (ℚ × ℕ)))) × (ℕ × UFlatDPLayer) ↦ uflatDPStep q.1 q.2)
      (encPair (encPair encUnary (encList (encList (encOption (encPair encRat encUnary)))))
        (encPair encUnary encUFlatDPLayer))
      (encPair encUnary encUFlatDPLayer) := by
  unfold uflatDPStep
  let encEntry := encOption (encPair encRat encUnary)
  let encTab := encList encEntry
  let encPar := encPair encUnary (encList encTab)
  let encSt := encPair encUnary encUFlatDPLayer
  let encQ := encPair encPar encSt
  have hPar := ComputableInPolyTime.fst encPar encSt
  have hSt := ComputableInPolyTime.snd encPar encSt
  have hn := (ComputableInPolyTime.fst encUnary (encList encTab)).comp hPar
  have htabs := (ComputableInPolyTime.snd encUnary (encList encTab)).comp hPar
  have hd := (ComputableInPolyTime.fst encUnary encUFlatDPLayer).comp hSt
  have hnext := (ComputableInPolyTime.snd encUnary encUFlatDPLayer).comp hSt
  have hk := ComputableInPolyTime.unary_sub' hn
    (ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1))
  have hcur : ComputableInPolyTime
      (fun q : (ℕ × List (List (Option (ℚ × ℕ)))) × (ℕ × UFlatDPLayer) ↦
        (List.range (q.1.1 - (q.2.1 + 1) + 1)).flatMap fun a ↦
          (List.range (q.1.1 - (q.2.1 + 1) + 1)).map fun b ↦
            uflatRelaxTags (q.1.1 - (q.2.1 + 1)) a b (q.1.2.getD (q.1.1 - (q.2.1 + 1)) []) q.2.2)
      encQ encUFlatDPLayer := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1))) ?_
    let encQA := encPair encQ encUnary
    have hQA_Q := ComputableInPolyTime.fst encQ encUnary
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' (hk.comp hQA_Q) (ComputableInPolyTime.const 1))) ?_
    unfold uflatRelaxTags
    refine foldl_flatOptMin_polyTime ?_
    let encQAB := encPair encQA encUnary
    have hQAB_QA := ComputableInPolyTime.fst encQA encUnary
    have hQAB_Q := hQA_Q.comp hQAB_QA
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.const (List.range 3)) ?_
    unfold uflatRelaxOneTag utagCodeAInc utagCodeBInc
    let encInner := encPair encQAB encUnary
    have hIn_QAB := ComputableInPolyTime.fst encQAB encUnary
    have hIn_Q := hQAB_Q.comp hIn_QAB
    have haI := (ComputableInPolyTime.snd encQ encUnary).comp (hQAB_QA.comp hIn_QAB)
    have hbI := (ComputableInPolyTime.snd encQA encUnary).comp hIn_QAB
    have htI := ComputableInPolyTime.snd encQAB encUnary
    have hkI := hk.comp hIn_Q
    have hfp := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (htabs.comp hIn_Q) hkI []) htI none
    have ht1 := ComputableInPolyTime.unary_beq htI (ComputableInPolyTime.const 1)
    have ht2 := ComputableInPolyTime.unary_beq htI (ComputableInPolyTime.const 2)
    have haInc := ComputableInPolyTime.ite ht2
      (ComputableInPolyTime.const (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hbInc := ComputableInPolyTime.ite ht1
      (ComputableInPolyTime.const (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hnextIdx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' haI haInc)
        (ComputableInPolyTime.unary_add' hkI (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.unary_add' hbI hbInc)
    refine ComputableInPolyTime.optionElimWithInput hfp (ComputableInPolyTime.const none) ?_
    let encInFP := encPair encInner (encPair encRat encUnary)
    have hfp_In := ComputableInPolyTime.fst encInner (encPair encRat encUnary)
    have hnp := ComputableInPolyTime.listGetDWithInput
      ((hnext.comp hIn_Q).comp hfp_In) (hnextIdx.comp hfp_In) none
    refine ComputableInPolyTime.optionElimWithInput hnp (ComputableInPolyTime.const none) ?_
    have hFP := (ComputableInPolyTime.snd encInner (encPair encRat encUnary)).comp
      (ComputableInPolyTime.fst encInFP encFlatOut)
    have hNP := ComputableInPolyTime.snd encInFP encFlatOut
    refine (ComputableInPolyTime.optionSome encFlatOut).comp ?_
    exact (ComputableInPolyTime.rat_add'
        ((ComputableInPolyTime.fst encRat encUnary).comp hFP)
        ((ComputableInPolyTime.fst encRat (encList encUnary)).comp hNP)).prod
      ((ComputableInPolyTime.cons encUnary).comp
        (((ComputableInPolyTime.snd encRat encUnary).comp hFP).prod
          ((ComputableInPolyTime.snd encRat (encList encUnary)).comp hNP)))
  exact (ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 1)).prod hcur

/-- Solve one candidate `β ∈ (0, 1]` on `G_u^\beta` in flat binary-encodable form. -/
def uflatSolveForBeta (x : FlatUnboundedRRRS) (β : ℚ) : Option (ℚ × List ℕ) :=
  if decide (0 < β) && decide (β ≤ 1) then
    let n := x.1.1.length
    let tables := uflatAllTables x β
    let finalState := (uflatDPStep (n, tables))^[n] (0, uflatDPBaseLayer x β)
    (finalState.2.getD 0 none).map fun p ↦ (p.1 + β * x.2, p.2)
  else
    none

/-- Unfolding equation for `uflatSolveForBeta` when `0 < β ≤ 1`. -/
theorem uflatSolveForBeta_eq (x : FlatUnboundedRRRS) {β : ℚ} (hβ : 0 < β ∧ β ≤ 1) :
    uflatSolveForBeta x β =
      let n := x.1.1.length
      let finalState := (uflatDPStep (n, uflatAllTables x β))^[n] (0, uflatDPBaseLayer x β)
      (finalState.2.getD 0 none).map fun p ↦ (p.1 + β * x.2, p.2) := by
  unfold uflatSolveForBeta
  simp [hβ.1, hβ.2]

private def uflatAllRats (x : FlatUnboundedRRRS) : List ℚ :=
  x.2 :: x.1.1.flatMap fun g ↦ g.flatMap fun it ↦ [it.1, it.2]

private theorem uflatAllRats_sum_len_le (x : FlatUnboundedRRRS) :
    ((uflatAllRats x).map fun q ↦ (encRat q).length).sum ≤
      (encFlatUnboundedRRRS x).length := by
  have h1 : ∀ g : FlatUnboundedGroup,
      ((g.flatMap fun it ↦ [it.1, it.2]).map fun q ↦ (encRat q).length).sum ≤
        (encFlatUnboundedGroup g).length := by
    intro g
    induction g with
    | nil => simp
    | cons it g ih =>
      have hit := sum_length_encRat_le_encFlatUnboundedItem it
      have hcons := length_encFlatUnboundedGroup_cons_ge it g
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at ih ⊢
      omega
  have h2 : ((x.1.1.flatMap fun g ↦ g.flatMap fun it ↦ [it.1, it.2]).map
      fun q ↦ (encRat q).length).sum ≤ (encList encFlatUnboundedGroup x.1.1).length := by
    induction x.1.1 with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, encList_cons,
        List.length_append, length_frame]
      have hg := h1 g
      omega
  have hx := length_encFlatUnboundedRRRS_ge x
  simp only [uflatAllRats, List.map_cons, List.sum_cons]
  omega

private theorem mem_of_getD_eq_some {α : Type*} (l : List (Option α)) (i : ℕ) (x : α)
    (h : l.getD i none = some x) : some x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hge : l[i]? with
  | none => rw [hge] at h; cases h
  | some w => rw [hge, Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? hge

private theorem getD_mem_of_getD_mem {α : Type*} (ll : List (List α)) (k : ℕ) (x : α)
    (h : x ∈ ll.getD k []) : ll.getD k [] ∈ ll := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases hge : ll[k]? with
  | none => rw [hge] at h; rw [Option.getD_none] at h; cases h
  | some v => rw [Option.getD_some]; exact List.mem_of_getElem? hge

private lemma add_mul_add_abs_le {a b γ gc : ℚ} {L2 : ℕ} {B : ℚ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hγ : |γ| ≤ 1) (hgc : |gc| ≤ (L2 : ℚ) * B)
    (hB : 0 ≤ B) :
    |a + b * γ + gc| ≤ ((L2 + 2 : ℕ) : ℚ) * B := by
  have h1 : |b * γ| ≤ B := by
    rw [abs_mul]
    calc |b| * |γ| ≤ B * 1 := mul_le_mul hb hγ (abs_nonneg _) hB
      _ = B := mul_one _
  have h2 : |a + b * γ + gc| ≤ |a + b * γ| + |gc| := abs_add_le _ _
  have h3 : |a + b * γ| ≤ |a| + |b * γ| := abs_add_le _ _
  have h4 : B + B + (L2 : ℚ) * B = ((L2 + 2 : ℕ) : ℚ) * B := by push_cast; ring
  linarith

private theorem uflatAllTables_entry_bound (x : FlatUnboundedRRRS) (β : ℚ) (hβ : 0 < β ∧ β ≤ 1) :
    let L := (encPair encFlatUnboundedRRRS encRat (x, β)).length
    let Din := ((uflatAllRats x).map (·.den)).prod
    ∀ tab ∈ uflatAllTables x β, ∀ entry ∈ tab, ∀ c idx, entry = some (c, idx) →
      c.den ∣ Din * β.den ∧ |c| ≤ ((L + 2 : ℕ) : ℚ) * (2 ^ L : ℚ) ∧ idx ≤ L := by
  dsimp only
  generalize hL_eq : (encPair encFlatUnboundedRRRS encRat (x, β)).length = L
  generalize hDin_eq : ((uflatAllRats x).map (·.den)).prod = Din
  intro tab htab entry hentry c idx hEq
  have hDin_pos : 0 < Din := hDin_eq ▸ list_prod_den_pos (uflatAllRats x)
  have hD_pos : 0 < Din * β.den := Nat.mul_pos hDin_pos β.den_pos
  have hLx : (encFlatUnboundedRRRS x).length ≤ L :=
    hL_eq ▸ length_le_encPair_left encFlatUnboundedRRRS encRat (x, β)
  have hmem_rat : ∀ q ∈ uflatAllRats x, q.den ∣ Din ∧ |q| ≤ (2 ^ L : ℚ) := by
    intro q hq
    refine ⟨hDin_eq ▸ List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩),
      (rat_abs_le_two_pow_enc q).trans ?_⟩
    have hq_le : (encRat q).length ≤ L := by
      have h1 : (encRat q).length ≤ ((uflatAllRats x).map fun r ↦ (encRat r).length).sum :=
        List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (h1.trans (uflatAllRats_sum_len_le x)).trans hLx
    exact_mod_cast Nat.pow_le_pow_right (by omega) hq_le
  simp only [uflatAllTables, List.mem_map] at htab
  obtain ⟨g, hg_mem, rfl⟩ := htab
  have hg_len_le_L : g.length ≤ L :=
    (SizedListEncoding.length_le (encA := encFlatUnboundedItem)
      (encL := encFlatUnboundedGroup) g).trans
      ((SizedListEncoding.length_elem_le (encA := encFlatUnboundedGroup)
        (encL := encList encFlatUnboundedGroup) x.1.1 g hg_mem).trans
        ((length_le_encPair_left (encList encFlatUnboundedGroup) encNat x.1).trans
          ((length_le_encPair_left _ encRat x).trans hLx)))
  simp only [uflatGroupTable, List.mem_map, List.mem_range] at hentry
  obtain ⟨t, _, hentry_eq⟩ := hentry
  rw [← hentry_eq] at hEq
  unfold uflatGroupArcEntry at hEq
  split_ifs at hEq with hcond
  · set γ := utagCodeVal β t
    have hγ01 : 0 ≤ γ ∧ γ ≤ 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hcond.1.1, hcond.1.2.trans hβ.2⟩
    have hγ_den : γ.den ∣ β.den := by
      dsimp only [γ, utagCodeVal]
      split_ifs
      · simp
      · exact dvd_refl _
      · have hm1 : (((β⁻¹.floor : ℤ) : ℚ) * β).den ∣ 1 * β.den :=
          den_dvd_mul Nat.one_pos β.den_pos (by simp) (dvd_refl _)
        rw [one_mul] at hm1
        exact den_dvd_sub β.den_pos (by simp) hm1
    have hfold_mem : ∀ (l : List (Option (ℚ × ℕ))) (acc : Option (ℚ × ℕ)),
        l.foldl flatOptMin acc = some (c, idx) →
        acc = some (c, idx) ∨ some (c, idx) ∈ l := by
      intro l
      induction l with
      | nil => intro acc h; exact Or.inl h
      | cons a l ih =>
        intro acc h
        rcases ih _ h with h1 | h2
        · rcases flatOptMin_eq_some_or h1 with hacc | ha
          · exact Or.inl hacc
          · exact Or.inr (List.mem_cons.mpr (Or.inl ha.symm))
        · exact Or.inr (List.mem_cons_of_mem a h2)
    rcases hfold_mem _ none hEq with hnone | hmem
    · cases hnone
    · simp only [List.mem_map] at hmem
      obtain ⟨⟨it, pIdx⟩, hp_mem, hp_eq⟩ := hmem
      simp only [Option.some.injEq, Prod.mk.injEq] at hp_eq
      obtain ⟨rfl, rfl⟩ := hp_eq
      have hp_lt : pIdx < g.length := by have := List.mem_zipIdx hp_mem; omega
      have hit_mem : it ∈ g := by
        have h := List.mem_zipIdx hp_mem; rw [h.2.2]; exact List.getElem_mem (by omega)
      have hitem_rats : ∀ it' ∈ g,
          it'.1.den ∣ Din ∧ |it'.1| ≤ (2 ^ L : ℚ) ∧
          it'.2.den ∣ Din ∧ |it'.2| ≤ (2 ^ L : ℚ) := by
        intro it' hit'
        have hm1 : it'.1 ∈ uflatAllRats x :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg_mem,
            List.mem_flatMap.mpr ⟨it', hit', by simp⟩⟩)
        have hm2 : it'.2 ∈ uflatAllRats x :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg_mem,
            List.mem_flatMap.mpr ⟨it', hit', by simp⟩⟩)
        exact ⟨(hmem_rat _ hm1).1, (hmem_rat _ hm1).2, (hmem_rat _ hm2).1, (hmem_rat _ hm2).2⟩
      have hit_bd := hitem_rats it hit_mem
      rw [uflatItemCost_eq]
      dsimp only
      set other : List (ℚ × ℚ) :=
        (g.zipIdx.filter fun q ↦ q.2 != pIdx).map fun q ↦ (q.1.2, β)
      set sorted := sortFlatPieces other
      have hsorted_len : sorted.length ≤ L := by
        rw [(sortFlatPieces_perm other).length_eq]
        have hfl : other.length ≤ g.length := by
          dsimp only [other]
          rw [List.length_map]
          have h1 := List.length_filter_le (fun q : FlatUnboundedItem × ℕ ↦ q.2 != pIdx) g.zipIdx
          rwa [List.length_zipIdx] at h1
        exact hfl.trans hg_len_le_L
      have hpiece_bd : ∀ p ∈ sorted,
          p.1.den ∣ Din ∧ |p.1| ≤ (2 ^ L : ℚ) ∧ p.2.den ∣ β.den ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
        intro p hp
        have hp' := (sortFlatPieces_perm other).subset hp
        simp only [other, List.mem_map, List.mem_filter] at hp'
        obtain ⟨⟨it', idx'⟩, ⟨hzip, _⟩, rfl⟩ := hp'
        have hit' : it' ∈ g := by
          have hz := List.mem_zipIdx hzip; rw [hz.2.2]; exact List.getElem_mem (by omega)
        have hbd := hitem_rats it' hit'
        exact ⟨hbd.2.2.1, hbd.2.2.2, dvd_refl _, hβ.1.le, hβ.2⟩
      have hgreed_inv : ∀ (l : List (ℚ × ℚ)) (st : ℚ × ℚ),
          (∀ p ∈ l, p.1.den ∣ Din ∧ |p.1| ≤ (2 ^ L : ℚ) ∧
            p.2.den ∣ β.den ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
          st.1.den ∣ β.den → 0 ≤ st.1 → st.1 ≤ 1 → st.2.den ∣ Din * β.den →
          (l.foldl flatGreedyStep st).2.den ∣ Din * β.den ∧
          |(l.foldl flatGreedyStep st).2| ≤ |st.2| + (l.length : ℚ) * (2 ^ L : ℚ) := by
        intro l
        induction l with
        | nil => intro st _ _ _ _ hden; simp [hden]
        | cons p l ih =>
          intro st hpl hr_den hr0 hr1 ha_den
          have hp := hpl p List.mem_cons_self
          let a := if decide (st.1 ≤ p.2) then st.1 else p.2
          have ha0 : 0 ≤ a := by dsimp only [a]; split_ifs <;> linarith [hp.2.2.2.1]
          have ha1 : a ≤ 1 := by dsimp only [a]; split_ifs <;> linarith [hp.2.2.2.2]
          have ha_le_r : a ≤ st.1 := by
            dsimp only [a]; split_ifs with h
            · exact le_rfl
            · exact le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h))
          have ha_d : a.den ∣ β.den := by
            dsimp only [a]; split_ifs
            · exact hr_den
            · exact hp.2.2.1
          have hres := ih (flatGreedyStep st p) (fun q hq ↦ hpl q (List.mem_cons_of_mem p hq))
            (by rw [flatGreedyStep_eq]; dsimp only; exact den_dvd_sub β.den_pos hr_den ha_d)
            (by rw [flatGreedyStep_eq]; dsimp only; linarith)
            (by rw [flatGreedyStep_eq]; dsimp only; linarith)
            (by
              rw [flatGreedyStep_eq]; dsimp only
              exact den_dvd_add hD_pos ha_den (den_dvd_mul hDin_pos β.den_pos hp.1 ha_d))
          simp only [List.foldl_cons]
          refine ⟨hres.1, hres.2.trans ?_⟩
          have habs_step : |st.2 + p.1 * a| ≤ |st.2| + (2 ^ L : ℚ) := by
            have hpa : |p.1 * a| ≤ (2 ^ L : ℚ) := by
              rw [abs_mul, abs_of_nonneg ha0]
              calc |p.1| * a ≤ (2 ^ L : ℚ) * 1 := mul_le_mul hp.2.1 ha1 ha0 (by positivity)
                _ = (2 ^ L : ℚ) := mul_one _
            exact (abs_add_le st.2 (p.1 * a)).trans (by linarith [hpa])
          have hstep2 : (flatGreedyStep st p).2 = st.2 + p.1 * a := by rw [flatGreedyStep_eq]
          rw [hstep2]
          simp only [List.length_cons]
          push_cast; linarith
      have hgreed_bd := hgreed_inv sorted (1 - γ, 0) hpiece_bd
        (den_dvd_sub β.den_pos (by simp) hγ_den) (by linarith [hγ01.2]) (by linarith [hγ01.1])
        (by simp)
      rw [← flatGreedyCost_eq] at hgreed_bd
      have hγ_abs : |γ| ≤ 1 := by rw [abs_of_nonneg hγ01.1]; exact hγ01.2
      refine ⟨?_, ?_, le_of_lt (lt_of_lt_of_le hp_lt hg_len_le_L)⟩
      · exact den_dvd_add hD_pos
          (den_dvd_add hD_pos (dvd_mul_of_dvd_left hit_bd.1 _)
            (den_dvd_mul hDin_pos β.den_pos hit_bd.2.2.1 hγ_den))
          hgreed_bd.1
      · have h3 : |flatGreedyCost sorted (1 - γ)| ≤ (L : ℚ) * (2 ^ L : ℚ) := by
          have hg4 := hgreed_bd.2
          simp only [abs_zero, zero_add] at hg4
          have hlen_q : (sorted.length : ℚ) ≤ (L : ℚ) := by exact_mod_cast hsorted_len
          exact hg4.trans (mul_le_mul_of_nonneg_right hlen_q (by positivity))
        exact add_mul_add_abs_le hit_bd.2.1 hit_bd.2.2.2 hγ_abs h3 (by positivity)

private theorem uflatSolveForBeta_polyTime :
    ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦ uflatSolveForBeta p.1 p.2)
      (encPair encFlatUnboundedRRRS encRat) (encOption encFlatOut) := by
  let encIn := encPair encFlatUnboundedRRRS encRat
  let encTab := encList (encOption (encPair encRat encUnary))
  let encPar := encPair encUnary (encList encTab)
  let encSt := encPair encUnary encUFlatDPLayer
  have hgroups := flatUnboundedRRRS_groups_polyTime
  have hn := (ComputableInPolyTime.length_list encFlatUnboundedGroup).comp hgroups
  have hβ := ComputableInPolyTime.snd encFlatUnboundedRRRS encRat
  have hgamma : ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦ p.1.2) encIn encRat :=
    (ComputableInPolyTime.snd (encPair (encList encFlatUnboundedGroup) encNat) encRat).comp
      (ComputableInPolyTime.fst encFlatUnboundedRRRS encRat)
  have hcond : ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦
      decide (0 < p.2) && decide (p.2 ≤ 1)) encIn encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const (0 : ℚ)) hβ).prod
        (ComputableInPolyTime.rat_le' hβ (ComputableInPolyTime.const (1 : ℚ))))
  let par : FlatUnboundedRRRS × ℚ → ℕ × List (List (Option (ℚ × ℕ))) := fun p ↦
    (p.1.1.1.length,
      if decide (0 < p.2) && decide (p.2 ≤ 1) then uflatAllTables p.1 p.2 else [])
  have hpar : ComputableInPolyTime par encIn encPar :=
    hn.prod
      (ComputableInPolyTime.ite hcond uflatAllTables_polyTime
        (ComputableInPolyTime.const (encOut := encList encTab) ([] : List (List (Option (ℚ × ℕ))))))
  have hinit : ComputableInPolyTime (fun p : FlatUnboundedRRRS × ℚ ↦ (0, uflatDPBaseLayer p.1 p.2))
      encIn encSt :=
    (ComputableInPolyTime.const 0).prod uflatDPBaseLayer_polyTime
  let L : FlatUnboundedRRRS × ℚ → ℕ := fun p ↦ (encIn p).length
  let Din : FlatUnboundedRRRS × ℚ → ℕ := fun p ↦ ((uflatAllRats p.1).map (·.den)).prod
  have hiter := ComputableInPolyTime.iterateWith_spec (encIn := encIn) (encState := encSt)
    (encPar := encPar) (par := par) (count := fun p ↦ p.1.1.1.length)
    (init := fun p ↦ (0, uflatDPBaseLayer p.1 p.2)) (step := uflatDPStep)
    hpar hn hinit uflatDPStep_polyTime
    (fun p d st ↦
      st.1 = d ∧
      st.2.length ≤ (L p + 1) * (L p + 1) ∧
      ∀ c ch, some (c, ch) ∈ st.2 →
        c.den ∣ Din p * p.2.den ∧
        |c| ≤ ((d * (L p + 2) : ℕ) : ℚ) * (2 ^ L p : ℚ) ∧
        ch.length = d ∧
        ∀ j ∈ ch, j ≤ L p)
    (fun p ↦ by
      have hnL : p.1.1.1.length ≤ L p :=
        (SizedListEncoding.length_le (encA := encFlatUnboundedGroup)
          (encL := encList encFlatUnboundedGroup) p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatUnboundedRRRS encRat p)))
      refine ⟨rfl, ?_, fun c ch hmem ↦ ?_⟩
      · rw [uflatDPBaseLayer_length]
        exact Nat.mul_le_mul (Nat.add_le_add_right hnL 1) (Nat.add_le_add_right hnL 1)
      · unfold uflatDPBaseLayer at hmem
        simp only [List.mem_flatMap, List.mem_map] at hmem
        obtain ⟨_, _, _, _, hite⟩ := hmem
        split_ifs at hite with hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hite
        obtain ⟨rfl, rfl⟩ := hite
        simp)
    (fun p d st hd hinv ↦ by
      obtain ⟨hd_eq, _, hst_mem⟩ := hinv
      have hDin_pos : 0 < Din p := list_prod_den_pos (uflatAllRats p.1)
      have hD_pos : 0 < Din p * p.2.den := Nat.mul_pos hDin_pos p.2.den_pos
      have hnL : p.1.1.1.length ≤ L p :=
        (SizedListEncoding.length_le (encA := encFlatUnboundedGroup)
          (encL := encList encFlatUnboundedGroup) p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatUnboundedRRRS encRat p)))
      refine ⟨by rw [uflatDPStep_fst, hd_eq], ?_, fun c ch hmem ↦ ?_⟩
      · rw [uflatDPStep_snd_length]
        have hkL : (par p).1 - (st.1 + 1) ≤ L p := (Nat.sub_le _ _).trans hnL
        exact Nat.mul_le_mul (Nat.add_le_add_right hkL 1) (Nat.add_le_add_right hkL 1)
      · unfold uflatDPStep at hmem
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
        obtain ⟨a, _, b, _, hrel⟩ := hmem
        have hfold_mem : ∀ (l : List (Option (ℚ × List ℕ))) (acc : Option (ℚ × List ℕ)),
            l.foldl flatOptMin acc = some (c, ch) →
            acc = some (c, ch) ∨ some (c, ch) ∈ l := by
          intro l
          induction l with
          | nil => intro acc h; exact Or.inl h
          | cons u l ih =>
            intro acc h
            rcases ih _ h with h1 | h2
            · rcases flatOptMin_eq_some_or h1 with hacc | hu
              · exact Or.inl hacc
              · exact Or.inr (List.mem_cons.mpr (Or.inl hu.symm))
            · exact Or.inr (List.mem_cons_of_mem u h2)
        rcases hfold_mem _ none hrel with hnone | hmem_t
        · cases hnone
        · simp only [List.mem_map, List.mem_range] at hmem_t
          obtain ⟨t, _, ht_eq⟩ := hmem_t
          unfold uflatRelaxOneTag at ht_eq
          let k := (par p).1 - (st.1 + 1)
          cases hfp : ((par p).2.getD k []).getD t none with
          | none => rw [hfp] at ht_eq; cases ht_eq
          | some fp =>
            rw [hfp] at ht_eq
            simp only [Option.elim_some] at ht_eq
            cases hnp : st.2.getD _ none with
            | none => rw [hnp] at ht_eq; cases ht_eq
            | some np =>
              rw [hnp] at ht_eq
              simp only [Option.elim_some, Option.some.injEq, Prod.mk.injEq] at ht_eq
              obtain ⟨rfl, rfl⟩ := ht_eq
              have hnp_mem : some np ∈ st.2 := mem_of_getD_eq_some st.2 _ np hnp
              have hnp_bd := hst_mem np.1 np.2 hnp_mem
              have htab_mem : some fp ∈ (par p).2.getD k [] :=
                mem_of_getD_eq_some ((par p).2.getD k []) t fp hfp
              have hpar_mem : (par p).2.getD k [] ∈ (par p).2 :=
                getD_mem_of_getD_mem (par p).2 k (some fp) htab_mem
              have hpar2_eq : (par p).2 =
                  if decide (0 < p.2) && decide (p.2 ≤ 1) then
                    uflatAllTables p.1 p.2 else [] := rfl
              rw [hpar2_eq] at hpar_mem htab_mem
              split_ifs at hpar_mem htab_mem with hβcond
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hβcond
                have hfp_bd := uflatAllTables_entry_bound p.1 p.2 hβcond _ hpar_mem _
                  htab_mem fp.1 fp.2 rfl
                refine ⟨den_dvd_add hD_pos hfp_bd.1 hnp_bd.1, ?_,
                  by simp [hnp_bd.2.2.1], fun j hj ↦ ?_⟩
                · calc |fp.1 + np.1| ≤ |fp.1| + |np.1| := abs_add_le _ _
                    _ ≤ ((L p + 2 : ℕ) : ℚ) * (2 ^ L p : ℚ) +
                        ((d * (L p + 2) : ℕ) : ℚ) * (2 ^ L p : ℚ) :=
                      add_le_add hfp_bd.2.1 hnp_bd.2.1
                    _ = (((d + 1) * (L p + 2) : ℕ) : ℚ) * (2 ^ L p : ℚ) := by
                      push_cast; ring
                · rcases List.mem_cons.mp hj with rfl | hj'
                  · exact hfp_bd.2.2
                  · exact hnp_bd.2.2.2 j hj'
              · cases hpar_mem)
    (size := fun p ↦
      2 * L p + 2 +
        ((L p + 1) * (L p + 1)) *
          (2 * (2 * (2 * (L p * (L p + 2)) + 8 * L p + 9) + 2 + L p * (2 * L p + 1)) + 1))
    (by
      have hL : PolyBounded (fun p : FlatUnboundedRRRS × ℚ ↦ (encIn p).length) L := PolyBounded.self
      have h1 := hL.add (PolyBounded.const 1)
      have h3 := hL.add (PolyBounded.const 2)
      have h4 := (((PolyBounded.const 2).mul (hL.mul h3)).add
        ((PolyBounded.const 8).mul hL)).add (PolyBounded.const 9)
      have h5 := hL.mul (((PolyBounded.const 2).mul hL).add (PolyBounded.const 1))
      have h6 := (((PolyBounded.const 2).mul h4).add (PolyBounded.const 2)).add h5
      have h7 := ((PolyBounded.const 2).mul h6).add (PolyBounded.const 1)
      exact (((PolyBounded.const 2).mul hL).add (PolyBounded.const 2)).add ((h1.mul h1).mul h7))
    (fun p d st hd hinv ↦ by
      obtain ⟨hd_eq, hlen, hmem⟩ := hinv
      have hDin_pos : 0 < Din p := list_prod_den_pos (uflatAllRats p.1)
      have hD_pos : 0 < Din p * p.2.den := Nat.mul_pos hDin_pos p.2.den_pos
      have hnL : p.1.1.1.length ≤ L p :=
        (SizedListEncoding.length_le (encA := encFlatUnboundedGroup)
          (encL := encList encFlatUnboundedGroup) p.1.1.1).trans
          ((length_le_encPair_left _ encNat p.1.1).trans
            ((length_le_encPair_left _ encRat p.1).trans
              (length_le_encPair_left encFlatUnboundedRRRS encRat p)))
      have hdL : d ≤ L p := hd.trans hnL
      have hD_le : Din p * p.2.den ≤ 2 ^ (2 * L p) := by
        have h1 : Din p ≤ 2 ^ L p :=
          (list_prod_den_le_two_pow (uflatAllRats p.1)).trans
            (Nat.pow_le_pow_right (by omega)
              ((uflatAllRats_sum_len_le p.1).trans
                (length_le_encPair_left encFlatUnboundedRRRS encRat p)))
        have h2 : p.2.den ≤ 2 ^ L p :=
          (den_lt_two_pow_length_encRat p.2).le.trans
            (Nat.pow_le_pow_right (by omega)
              (length_le_encPair_right encFlatUnboundedRRRS encRat p))
        rw [two_mul, pow_add]; exact Nat.mul_le_mul h1 h2
      have helem : ∀ o ∈ st.2, (encOption encFlatOut o).length ≤
          2 * (2 * (L p * (L p + 2)) + 8 * L p + 9) + 2 + L p * (2 * L p + 1) := by
        intro o ho
        refine (encOption_length_le encFlatOut o (b :=
            2 * (2 * (L p * (L p + 2)) + 8 * L p + 9) + 1 + L p * (2 * L p + 1)) ?_).trans
          (by omega)
        rintro ⟨c, ch⟩ rfl
        obtain ⟨hc_den, hc_abs, hch_len, hch_bd⟩ := hmem c ch ho
        have hc_abs' : |c| ≤ ((L p * (L p + 2) : ℕ) : ℚ) * (2 ^ L p : ℚ) :=
          hc_abs.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_right _ hdL) (by positivity))
        have hrat := length_encRat_le_of_den_dvd hD_pos hc_den hD_le hc_abs'
        have hch_enc : (encList encUnary ch).length ≤ L p * (2 * L p + 1) := by
          refine (length_encList_le encUnary ch (b := L p) fun j hj ↦ ?_).trans ?_
          · simp only [encUnary_apply, List.length_replicate]
            exact hch_bd j hj
          · exact Nat.mul_le_mul_right _ (hch_len ▸ hdL)
        rw [length_encFlatOut]
        omega
      have hlist_enc : (encUFlatDPLayer st.2).length ≤
          ((L p + 1) * (L p + 1)) *
            (2 * (2 * (2 * (L p * (L p + 2)) + 8 * L p + 9) + 2 + L p * (2 * L p + 1)) + 1) :=
        (length_encList_le (encOption encFlatOut) st.2 helem).trans
          (Nat.mul_le_mul_right _ hlen)
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, hd_eq]
      omega)
  have hbranch : ComputableInPolyTime
      (fun p : FlatUnboundedRRRS × ℚ ↦
        (((uflatDPStep (par p))^[p.1.1.1.length] (0, uflatDPBaseLayer p.1 p.2)).2.getD 0 none).map
          fun q ↦ (q.1 + p.2 * p.1.2, q.2))
      encIn (encOption encFlatOut) := by
    refine ComputableInPolyTime.optionMapWithInput
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd encUnary encUFlatDPLayer).comp hiter.1)
        (ComputableInPolyTime.const 0) none) ?_
    have hP := ComputableInPolyTime.fst encIn encFlatOut
    have hQ := ComputableInPolyTime.snd encIn encFlatOut
    exact (ComputableInPolyTime.rat_add'
        ((ComputableInPolyTime.fst encRat (encList encUnary)).comp hQ)
        (ComputableInPolyTime.rat_mul' (hβ.comp hP) (hgamma.comp hP))).prod
      ((ComputableInPolyTime.snd encRat (encList encUnary)).comp hQ)
  have hfinal := ComputableInPolyTime.ite hcond hbranch (ComputableInPolyTime.const none)
  refine hfinal.of_enc_eq fun p ↦ ?_
  unfold uflatSolveForBeta
  by_cases hc : (decide (0 < p.2) && decide (p.2 ≤ 1)) = true
  · have hβ01 : 0 < p.2 ∧ p.2 ≤ 1 := by simpa using hc
    simp [hβ01, par]
  · simp [hc]

/-- Complete flat binary-encodable exact solver for unbounded RR-RS (`Δ_{ij} = ∞`). -/
def solveUnboundedRRRSFlat (x : FlatUnboundedRRRS) : ℚ × List ℕ :=
  let cands := (uflatBetaCandidates x).map fun β ↦ uflatSolveForBeta x β
  (cands.foldl flatOptMin none).getD (0, [])

/-- Unfolding equation for `solveUnboundedRRRSFlat`. -/
theorem solveUnboundedRRRSFlat_eq (x : FlatUnboundedRRRS) :
    solveUnboundedRRRSFlat x =
      (((uflatBetaCandidates x).map fun β ↦ uflatSolveForBeta x β).foldl flatOptMin none).getD
        (0, []) := by
  unfold solveUnboundedRRRSFlat; rfl

/-- **Section 5 binary Turing-machine polynomial-time complexity**: `solveUnboundedRRRSFlat` runs
in deterministic polynomial time on a multi-tape Turing machine in the binary encoding length of
`FlatUnboundedRRRS`. -/
theorem solveUnboundedRRRSFlat_computableInPolyTime :
    ComputableInPolyTime solveUnboundedRRRSFlat encFlatUnboundedRRRS encFlatOut := by
  have hcands : ComputableInPolyTime
      (fun x : FlatUnboundedRRRS ↦ (uflatBetaCandidates x).map fun β ↦ uflatSolveForBeta x β)
      encFlatUnboundedRRRS (encList (encOption encFlatOut)) :=
    ComputableInPolyTime.mapWithInput (encA := encRat)
      uflatBetaCandidates_polyTime uflatSolveForBeta_polyTime
  exact ComputableInPolyTime.optionGetDWithInput (foldl_flatOptMin_polyTime hcands)
    (ComputableInPolyTime.const ((0 : ℚ), ([] : List ℕ)))

end FlatUnboundedAlgorithm

end Papers.arxiv_2608_15836
