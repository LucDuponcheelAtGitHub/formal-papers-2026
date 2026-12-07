module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.WordRAM.CountingType1

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Counting: Full Certified Weighted Triangle Counting (`CountingNWT`)

Provides the register layout, Word-RAM subroutines, algebraic counting bridge, and width/time
**Section 4: Counting Weighted Triangles** (`main.tex:501-525`):

1. Parses `encodeNWT n G wt`, shifts signed integer weights `wt : Fin n → ℤ` to nonnegative
   `wt' = shiftedWeight wt B` via `ShiftWeights.code` (`O(n)`), and sorts/groups vertices via
   `SortAndGroup.code` (`O(n log n)`).
2. **Type-1 Triangles** (`rAcc1`): loops `rIdx = 0 .. d - 1` invoking `CountingType1.code mm`
   with target `3 * B`, accumulating `3 * (zeroTriType1 G wt).card` in `≤ 4 * mm.time n +
   820 * n^2`.
3. **Type-2 Triangles** (`rAcc2`): loops `i = 0 .. d - 1`, looking up `targetZ = 3 * B - 2 * w_i`
   in `uniqW` (for `w_i ≠ B`, `2 * w_i ≤ 3 * B`) and invoking `CountWeightFix.code mm` (`mode = 0`),
   accumulating `2 * (zeroTriType2 G wt).card` in `≤ 2 * mm.time n + 400 * n^2`.
4. **Type-3 Triangles** (`rAcc3`): looks up `B` in `uniqW` and invokes `CountWeightFix.code mm`
   (`mode = 0`), accumulating `6 * (zeroTriType3 G wt).card` in `≤ mm.time n + 160 * n^2 + 44`.
5. **Exact Output** (`rOut`): computes `rAcc1 / 3 + rAcc2 / 2 + rAcc3 / 6 = zeroTriangleCount G wt`.

## Main results

* `theorem_counting_wordRAM`: certified `O(MM(n))` (`≤ 2000 * mm.time n`) Word-RAM execution of
  `CountingNWT.program mm` returning `zeroTriangleCount G wt`.
* `theorem_counting_naive_witness`: concrete unconditional witness on `K₇` with weights
  `![0,0,0,1,1,-1,-2]`
  with all three triangle types present simultaneously, executed by `naiveSquareIntMMCallee`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace CountingNWT

/-! ### 1. Register Layout & Disjoint Banks -/

/-- Number of caller registers (`0..35`). -/
abbrev callerRegs : ℕ := 36

/-- Total register count `callerRegs + CountingType1.totalRegs r`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + CountingType1.totalRegs r

/-- Reg. -/ abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rEnc {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rPerm {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rD {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rUniqW {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rFreq {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rStart {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rYBuf {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZBuf {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rB {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Reg `13`. -/
abbrev rThreeB {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rTwo {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rThree {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rSix {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rAcc1 {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rAcc2 {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rAcc3 {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩
/-- Output register `22`: holds `zeroTriangleCount G wt` upon completion. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨23, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rJ {r : ℕ} : Fin (totalRegs r) := ⟨24, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rWVal {r : ℕ} : Fin (totalRegs r) := ⟨25, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rTwoW {r : ℕ} : Fin (totalRegs r) := ⟨26, by unfold totalRegs callerRegs; omega⟩
/-- Register `27`: target `Z`-class weight. -/
abbrev rTargetZ {r : ℕ} : Fin (totalRegs r) := ⟨27, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rFound {r : ℕ} : Fin (totalRegs r) := ⟨28, by unfold totalRegs callerRegs; omega⟩
/-- Register `29`: matched `Z`-class index. -/
abbrev rFoundIdx {r : ℕ} : Fin (totalRegs r) := ⟨29, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rFVal {r : ℕ} : Fin (totalRegs r) := ⟨30, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rXBase {r : ℕ} : Fin (totalRegs r) := ⟨31, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZLen {r : ℕ} : Fin (totalRegs r) := ⟨32, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rZBase {r : ℕ} : Fin (totalRegs r) := ⟨33, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨34, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨35, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `ShiftWeights.code`. -/
abbrev swBank {r : ℕ} (k : Fin 10) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    unfold totalRegs callerRegs; rw [CountingType1.totalRegs_eq, CountingType1.callerRegs_eq]
    have := k.isLt; omega⟩

/-- Disjoint register bank for `SortAndGroup.code`. -/
abbrev sgBank {r : ℕ} (k : Fin 22) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    unfold totalRegs callerRegs; rw [CountingType1.totalRegs_eq, CountingType1.callerRegs_eq]
    have := k.isLt; omega⟩

/-- Disjoint register bank for `CountingType1.code mm`. -/
abbrev ct1Bank {r : ℕ} (k : Fin (CountingType1.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

/-- Disjoint register bank for `CountWeightFix.code mm`. -/
abbrev cwfBank {r : ℕ} (k : Fin (CountWeightFix.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    unfold totalRegs callerRegs; rw [CountingType1.totalRegs_eq, CountingType1.callerRegs_eq]
    have := k.isLt; omega⟩

theorem swBank_injective {r : ℕ} : Function.Injective (swBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [swBank] at hv; exact Fin.ext (by omega)

theorem sgBank_injective {r : ℕ} : Function.Injective (sgBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [sgBank] at hv; exact Fin.ext (by omega)

theorem ct1Bank_injective {r : ℕ} : Function.Injective (ct1Bank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [ct1Bank] at hv; exact Fin.ext (by omega)

theorem cwfBank_injective {r : ℕ} : Function.Injective (cwfBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [cwfBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_swBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin 10) : swBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [swBank] at hv; omega

theorem caller_ne_sgBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin 22) : sgBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [sgBank] at hv; omega

theorem caller_ne_ct1Bank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (CountingType1.totalRegs r)) : ct1Bank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [ct1Bank] at hv; omega

theorem caller_ne_cwfBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (CountWeightFix.totalRegs r)) : cwfBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cwfBank] at hv; omega

theorem ct1Bank_eq_iff {r : ℕ} (a b : Fin (CountingType1.totalRegs r)) :
    ct1Bank a = ct1Bank b ↔ a.val = b.val :=
  ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [ct1Bank] at hv; omega,
   fun h => Fin.ext (by dsimp only [ct1Bank]; omega)⟩

/-! ### 2. Structured Word-RAM Code -/

/-- Parses input and prepares `ShiftWeights` bank. -/
@[expose] def parseAndPrepSW {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3; rSix ← #6;
  rN ← *rOne; rEnc ← #2; rAdj ← rEnc + rN; rTmp ← rN * rN; rWt ← rAdj + rTmp; rPerm ← rWt + rN;
  ⟪.op (.copy (swBank ShiftWeights.rN) rN)⟫; ⟪.op (.copy (swBank ShiftWeights.rEnc) rEnc)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rWt) rWt)⟫ ]

/-- Prepares `SortAndGroup` arguments. -/
@[expose] def prepSG {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rB (swBank ShiftWeights.rB))⟫; rThreeB ← rB + rB; rThreeB ← rThreeB + rB;
  ⟪.op (.copy (sgBank SortAndGroup.rN) rN)⟫; ⟪.op (.copy (sgBank SortAndGroup.rWt) rWt)⟫;
  ⟪.op (.copy (sgBank SortAndGroup.rWork) rPerm)⟫ ]

/-- Unpacks `SortAndGroup` pointers and clears accumulators. -/
@[expose] def postSG {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rD (sgBank SortAndGroup.rD))⟫;
  rUniqW ← rPerm + rN; rUniqW ← rUniqW + rN; rFreq ← rUniqW + rN; rStart ← rFreq + rN;
  rYBuf ← rStart + rN; rZBuf ← rYBuf + rN; rMat ← rZBuf + rN;
  rAcc1 ← #0; rAcc2 ← #0; rAcc3 ← #0; rI ← #0 ]

/-- Preprocessing prefix shifting weights and grouping classes. -/
@[expose] def prefixCode {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪parseAndPrepSW⟫; ⟪ShiftWeights.code.rename swBank⟫; ⟪prepSG⟫;
  ⟪SortAndGroup.code.rename sgBank⟫; ⟪postSG⟫ ]

/-- Prepares `CountingType1` arguments. -/
@[expose] def prepCT1 {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (ct1Bank CountingType1.rN) rN)⟫; ⟪.op (.copy (ct1Bank CountingType1.rAdj) rAdj)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rWt) rWt)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rTarget) rThreeB)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rD) rD)⟫; ⟪.op (.copy (ct1Bank CountingType1.rPerm) rPerm)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rUniqW) rUniqW)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rFreq) rFreq)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rStart) rStart)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rYBuf) rYBuf)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rZBuf) rZBuf)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rMat) rMat)⟫; ⟪.op (.copy (ct1Bank CountingType1.rR) rI)⟫;
  ⟪.op (.copy (ct1Bank CountingType1.rAcc) rAcc1)⟫ ]

/-- Type-1 loop body calling `CountingType1.code mm`. -/
@[expose] def t1Body {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepCT1⟫; ⟪(CountingType1.code mm).rename ct1Bank⟫;
  ⟪.op (.copy rAcc1 (ct1Bank CountingType1.rAcc))⟫; rI ← rI + rOne ]

/-- Scans one entry of `uniqW` for `rTargetZ`. -/
@[expose] def scanBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rUniqW + rJ; rTmp ← *rAddr;
  if rTmp = rTargetZ then [ rFound ← rOne; rFoundIdx ← rJ ] else [ rAddr ← rAddr ];
  rJ ← rJ + rOne ]

/-- Searches `uniqW` for `rTargetZ`. -/
@[expose] def scanUniqW {r : ℕ} : Code .standard (totalRegs r) := ram[
  rJ ← #0; rFound ← #0; rFoundIdx ← #0; while rJ < rD do [ ⟪scanBody⟫ ] ]

/-- Prepares `CountWeightFix` for Type-2 pairs. -/
@[expose] def t2PrepCWF {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rFreq + rI; rFVal ← *rAddr;
  rAddr ← rStart + rI; rTmp ← *rAddr; rXBase ← rPerm + rTmp;
  rAddr ← rFreq + rFoundIdx; rZLen ← *rAddr;
  rAddr ← rStart + rFoundIdx; rTmp ← *rAddr; rZBase ← rPerm + rTmp;
  ⟪.op (.copy (cwfBank CountWeightFix.rN) rN)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rAdj) rAdj)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rWt) rWt)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rW) rWVal)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rTarget) rThreeB)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rS) rFVal)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rX) rXBase)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rYBase) rXBase)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rYLen) rFVal)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rZBase) rZBase)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rZLen) rZLen)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rMat) rMat)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rMode) rZero)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rAcc) rAcc2)⟫ ]

/-- Calls `CountWeightFix` for Type-2 class `rI`. -/
@[expose] def t2CallCWF {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪t2PrepCWF⟫; ⟪(CountWeightFix.code mm).rename cwfBank⟫;
  ⟪.op (.copy rAcc2 (cwfBank CountWeightFix.rAcc))⟫ ]

/-- Scans for matching Type-2 `Z`-class and counts triples. -/
@[expose] def t2ScanAndCount {r : ℕ} (mm : SquareIntMMCallee r) :
    Code .standard (totalRegs r) := ram[
  rTargetZ ← rThreeB - rTwoW; ⟪scanUniqW⟫;
  if rZero < rFound then [ ⟪t2CallCWF mm⟫ ] else [ rAddr ← rAddr ] ]

/-- Checks `2 * wVal ≤ 3 * B` before scanning for Type-2 `Z`-class. -/
@[expose] def t2CheckTwoW {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  rTwoW ← rWVal + rWVal;
  if rThreeB < rTwoW then [ rAddr ← rAddr ] else [ ⟪t2ScanAndCount mm⟫ ] ]

/-- Type-2 outer loop body for class `rI`. -/
@[expose] def t2Body {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  rAddr ← rUniqW + rI; rWVal ← *rAddr;
  if rWVal = rB then [ rAddr ← rAddr ] else [ ⟪t2CheckTwoW mm⟫ ]; rI ← rI + rOne ]

/-- Prepares `CountWeightFix` for Type-3 triples. -/
@[expose] def t3PrepCWF {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rFreq + rFoundIdx; rFVal ← *rAddr;
  rAddr ← rStart + rFoundIdx; rTmp ← *rAddr; rXBase ← rPerm + rTmp;
  ⟪.op (.copy (cwfBank CountWeightFix.rN) rN)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rAdj) rAdj)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rWt) rWt)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rW) rB)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rTarget) rThreeB)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rS) rFVal)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rX) rXBase)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rYBase) rXBase)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rYLen) rFVal)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rZBase) rXBase)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rZLen) rFVal)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rMat) rMat)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rMode) rZero)⟫;
  ⟪.op (.copy (cwfBank CountWeightFix.rAcc) rAcc3)⟫ ]

/-- Calls `CountWeightFix` for Type-3 class `B`. -/
@[expose] def t3CallCWF {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪t3PrepCWF⟫; ⟪(CountWeightFix.code mm).rename cwfBank⟫;
  ⟪.op (.copy rAcc3 (cwfBank CountWeightFix.rAcc))⟫ ]

/-- Executes Type-3 counting stage when zero-weight class exists. -/
@[expose] def t3Stage {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  rTargetZ ← rB; ⟪scanUniqW⟫;
  if rZero < rFound then [ ⟪t3CallCWF mm⟫ ] else [ rAddr ← rAddr ] ]

/-- Divides accumulated counts by symmetries and sums into `rOut`. -/
@[expose] def finOut {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAcc1 ← rAcc1 / rThree; rAcc2 ← rAcc2 / rTwo; rAcc3 ← rAcc3 / rSix;
  rOut ← rAcc1 + rAcc2; rOut ← rOut + rAcc3 ]

theorem callerRegs_eq : callerRegs = 36 := rfl

theorem parseAndPrepSW_eq {r : ℕ} : parseAndPrepSW (r := r) = ram[
    rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3; rSix ← #6;
    rN ← *rOne; rEnc ← #2; rAdj ← rEnc + rN; rTmp ← rN * rN; rWt ← rAdj + rTmp; rPerm ← rWt + rN;
    ⟪.op (.copy (swBank ShiftWeights.rN) rN)⟫; ⟪.op (.copy (swBank ShiftWeights.rEnc) rEnc)⟫;
    ⟪.op (.copy (swBank ShiftWeights.rWt) rWt)⟫ ] := rfl

theorem prepSG_eq {r : ℕ} : prepSG (r := r) = ram[
    ⟪.op (.copy rB (swBank ShiftWeights.rB))⟫; rThreeB ← rB + rB; rThreeB ← rThreeB + rB;
    ⟪.op (.copy (sgBank SortAndGroup.rN) rN)⟫; ⟪.op (.copy (sgBank SortAndGroup.rWt) rWt)⟫;
    ⟪.op (.copy (sgBank SortAndGroup.rWork) rPerm)⟫ ] := rfl

theorem postSG_eq {r : ℕ} : postSG (r := r) = ram[
    ⟪.op (.copy rD (sgBank SortAndGroup.rD))⟫;
    rUniqW ← rPerm + rN; rUniqW ← rUniqW + rN; rFreq ← rUniqW + rN; rStart ← rFreq + rN;
    rYBuf ← rStart + rN; rZBuf ← rYBuf + rN; rMat ← rZBuf + rN;
    rAcc1 ← #0; rAcc2 ← #0; rAcc3 ← #0; rI ← #0 ] := rfl

theorem prefixCode_eq {r : ℕ} : prefixCode (r := r) = ram[
    ⟪parseAndPrepSW⟫; ⟪ShiftWeights.code.rename swBank⟫; ⟪prepSG⟫;
    ⟪SortAndGroup.code.rename sgBank⟫; ⟪postSG⟫ ] := rfl

theorem prepCT1_eq {r : ℕ} : prepCT1 (r := r) = ram[
    ⟪.op (.copy (ct1Bank CountingType1.rN) rN)⟫; ⟪.op (.copy (ct1Bank CountingType1.rAdj) rAdj)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rWt) rWt)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rTarget) rThreeB)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rD) rD)⟫; ⟪.op (.copy (ct1Bank CountingType1.rPerm) rPerm)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rUniqW) rUniqW)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rFreq) rFreq)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rStart) rStart)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rYBuf) rYBuf)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rZBuf) rZBuf)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rMat) rMat)⟫; ⟪.op (.copy (ct1Bank CountingType1.rR) rI)⟫;
    ⟪.op (.copy (ct1Bank CountingType1.rAcc) rAcc1)⟫ ] := rfl

theorem t1Body_eq {r : ℕ} (mm : SquareIntMMCallee r) : t1Body mm = ram[
    ⟪prepCT1⟫; ⟪(CountingType1.code mm).rename ct1Bank⟫;
    ⟪.op (.copy rAcc1 (ct1Bank CountingType1.rAcc))⟫; rI ← rI + rOne ] := rfl

theorem scanBody_eq {r : ℕ} : scanBody (r := r) = ram[
    rAddr ← rUniqW + rJ; rTmp ← *rAddr;
    if rTmp = rTargetZ then [ rFound ← rOne; rFoundIdx ← rJ ] else [ rAddr ← rAddr ];
    rJ ← rJ + rOne ] := rfl

theorem t2PrepCWF_eq {r : ℕ} : t2PrepCWF (r := r) = ram[
    rAddr ← rFreq + rI; rFVal ← *rAddr;
    rAddr ← rStart + rI; rTmp ← *rAddr; rXBase ← rPerm + rTmp;
    rAddr ← rFreq + rFoundIdx; rZLen ← *rAddr;
    rAddr ← rStart + rFoundIdx; rTmp ← *rAddr; rZBase ← rPerm + rTmp;
    ⟪.op (.copy (cwfBank CountWeightFix.rN) rN)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rAdj) rAdj)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rWt) rWt)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rW) rWVal)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rTarget) rThreeB)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rS) rFVal)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rX) rXBase)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rYBase) rXBase)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rYLen) rFVal)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rZBase) rZBase)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rZLen) rZLen)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rMat) rMat)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rMode) rZero)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rAcc) rAcc2)⟫ ] := rfl

theorem t2CallCWF_eq {r : ℕ} (mm : SquareIntMMCallee r) : t2CallCWF mm = ram[
    ⟪t2PrepCWF⟫; ⟪(CountWeightFix.code mm).rename cwfBank⟫;
    ⟪.op (.copy rAcc2 (cwfBank CountWeightFix.rAcc))⟫ ] := rfl

theorem t2ScanAndCount_eq {r : ℕ} (mm : SquareIntMMCallee r) : t2ScanAndCount mm = ram[
    rTargetZ ← rThreeB - rTwoW; ⟪scanUniqW⟫;
    if rZero < rFound then [ ⟪t2CallCWF mm⟫ ] else [ rAddr ← rAddr ] ] := rfl

theorem t2CheckTwoW_eq {r : ℕ} (mm : SquareIntMMCallee r) : t2CheckTwoW mm = ram[
    rTwoW ← rWVal + rWVal;
    if rThreeB < rTwoW then [ rAddr ← rAddr ] else [ ⟪t2ScanAndCount mm⟫ ] ] := rfl

theorem t2Body_eq {r : ℕ} (mm : SquareIntMMCallee r) : t2Body mm = ram[
    rAddr ← rUniqW + rI; rWVal ← *rAddr;
    if rWVal = rB then [ rAddr ← rAddr ] else [ ⟪t2CheckTwoW mm⟫ ]; rI ← rI + rOne ] := rfl

theorem t3PrepCWF_eq {r : ℕ} : t3PrepCWF (r := r) = ram[
    rAddr ← rFreq + rFoundIdx; rFVal ← *rAddr;
    rAddr ← rStart + rFoundIdx; rTmp ← *rAddr; rXBase ← rPerm + rTmp;
    ⟪.op (.copy (cwfBank CountWeightFix.rN) rN)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rAdj) rAdj)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rWt) rWt)⟫; ⟪.op (.copy (cwfBank CountWeightFix.rW) rB)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rTarget) rThreeB)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rS) rFVal)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rX) rXBase)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rYBase) rXBase)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rYLen) rFVal)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rZBase) rXBase)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rZLen) rFVal)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rMat) rMat)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rMode) rZero)⟫;
    ⟪.op (.copy (cwfBank CountWeightFix.rAcc) rAcc3)⟫ ] := rfl

theorem t3CallCWF_eq {r : ℕ} (mm : SquareIntMMCallee r) : t3CallCWF mm = ram[
    ⟪t3PrepCWF⟫; ⟪(CountWeightFix.code mm).rename cwfBank⟫;
    ⟪.op (.copy rAcc3 (cwfBank CountWeightFix.rAcc))⟫ ] := rfl

theorem t3Stage_eq {r : ℕ} (mm : SquareIntMMCallee r) : t3Stage mm = ram[
    rTargetZ ← rB; ⟪scanUniqW⟫;
    if rZero < rFound then [ ⟪t3CallCWF mm⟫ ] else [ rAddr ← rAddr ] ] := rfl

theorem finOut_eq {r : ℕ} : finOut (r := r) = ram[
    rAcc1 ← rAcc1 / rThree; rAcc2 ← rAcc2 / rTwo; rAcc3 ← rAcc3 / rSix;
    rOut ← rAcc1 + rAcc2; rOut ← rOut + rAcc3 ] := rfl

/-! ### 3. Mathematical Bridge to `Counting.lean` -/

theorem shiftedWeight_sum_eq_iff {n : ℕ} (wt : Fin n → ℤ) {B : ℕ}
    (hB : ∀ v, |wt v| ≤ B) (x y z : Fin n) :
    shiftedWeight wt B x + shiftedWeight wt B y + shiftedWeight wt B z = 3 * B ↔
      wt x + wt y + wt z = 0 := by
  have := shiftedWeight_eq_cast hB x; have := shiftedWeight_eq_cast hB y
  have := shiftedWeight_eq_cast hB z; omega

theorem shiftedWeight_eq_iff {n : ℕ} (wt : Fin n → ℤ) {B : ℕ}
    (hB : ∀ v, |wt v| ≤ B) (x y : Fin n) :
    shiftedWeight wt B x = shiftedWeight wt B y ↔ wt x = wt y := by
  have := shiftedWeight_eq_cast hB x; have := shiftedWeight_eq_cast hB y; omega

theorem freqLt_shiftedWeight_iff {n : ℕ} (wt : Fin n → ℤ) {B : ℕ}
    (hB : ∀ v, |wt v| ≤ B) (x y : Fin n) :
    freqLt (shiftedWeight wt B) (shiftedWeight wt B x) (shiftedWeight wt B y) ↔
      freqLt wt (wt x) (wt y) := by
  have hfreq : ∀ v : Fin n,
      weightFreq (shiftedWeight wt B) (shiftedWeight wt B v) = weightFreq wt (wt v) := fun v => by
    change (Finset.univ.filter fun u : Fin n =>
      shiftedWeight wt B u = shiftedWeight wt B v).card =
      (Finset.univ.filter fun u : Fin n => wt u = wt v).card
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact shiftedWeight_eq_iff wt hB u v
  have hlt : shiftedWeight wt B x < shiftedWeight wt B y ↔ wt x < wt y := by
    have := shiftedWeight_eq_cast hB x; have := shiftedWeight_eq_cast hB y; omega
  rw [freqLt_iff, freqLt_iff, hfreq x, hfreq y, hlt]

theorem uniqW_inj {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt' : Fin n → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) {i j : ℕ} (hi : i < d) (hj : j < d)
    (heq : wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) =
      wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)) : i = j := by
  have hnd := List.pairwise_iff_getElem.mp wg.uniqW_strict
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hnd i j (by rw [wg.uniqW_len]; exact hi) (by rw [wg.uniqW_len]; exact hj) hlt; omega
  · have := hnd j i (by rw [wg.uniqW_len]; exact hj) (by rw [wg.uniqW_len]; exact hi) hgt; omega

theorem uniqW_choose_eq {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt' : Fin n → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) {target : ℕ}
    (h : ∃ j : ℕ, ∃ hj : j < d, wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = target)
    {j : ℕ} (hj : j < d) (hjw : wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = target) :
    Classical.choose h = j :=
  uniqW_inj wg (Classical.choose_spec h).1 hj ((Classical.choose_spec h).2.trans hjw.symm)

theorem t1Sum_le_cube {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (S : ℕ)
    (wg : WeightGroups n d wt' pb ub fb sb mem) (k : ℕ) (hk : k ≤ d) :
    (Finset.range k).sum (fun rIdx =>
      if hr : rIdx < d then CountingType1.t1Count G wt' S wg rIdx 0 d hr else 0) ≤
      n * n * n := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) fun rIdx =>
      if hr : rIdx < d then CountingType1.batchT1Triples G wt' S wg rIdx 0 d hr else ∅ := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have ha' : a < d := by omega
    have hb' : b < d := by omega
    simp only [ha', hb', ↓reduceDIte, Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [CountingType1.batchT1Triples_eq, Finset.mem_filter] at hp1 hp2
    exact hab (uniqW_inj wg ha' hb' (hp1.2.2.2.2.1.symm.trans hp2.2.2.2.2.1))
  have hcard_eq : (Finset.range k).sum (fun rIdx =>
      if hr : rIdx < d then CountingType1.t1Count G wt' S wg rIdx 0 d hr else 0) =
      ((Finset.range k).biUnion fun rIdx =>
        if hr : rIdx < d then CountingType1.batchT1Triples G wt' S wg rIdx 0 d hr else ∅).card := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i hi => by
      have hid : i < d := by rw [Finset.mem_range] at hi; omega
      simp only [hid, ↓reduceDIte, CountingType1.t1Count_eq]
  rw [hcard_eq]
  calc _ ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := Finset.card_le_univ _
    _ = n * n * n := by simp [Fintype.card_prod, Nat.mul_assoc]

theorem t1Sum_eq_three_mul {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ} (hB : ∀ v, |wt v| ≤ B)
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) :
    (Finset.range d).sum (fun rIdx =>
      if hr : rIdx < d then
        CountingType1.t1Count G (shiftedWeight wt B) (3 * B) wg rIdx 0 d hr
      else 0) = 3 * (zeroTriType1 G wt).card := by
  classical
  let T1 : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n × Fin n =>
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2 ∧
      wt p.1 + wt p.2.1 + wt p.2.2 = 0 ∧
      freqLt wt (wt p.2.1) (wt p.1) ∧ wt p.2.1 ≠ wt p.2.2 ∧ wt p.2.2 ≠ wt p.1
  have hsum_T1 : (Finset.range d).sum (fun rIdx =>
      if hr : rIdx < d then
        CountingType1.t1Count G (shiftedWeight wt B) (3 * B) wg rIdx 0 d hr
      else 0) = T1.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ) fun rIdx =>
        if hr : rIdx < d then
          CountingType1.batchT1Triples G (shiftedWeight wt B) (3 * B) wg rIdx 0 d hr
        else ∅ := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      simp only [hi, hj, ↓reduceDIte, Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [CountingType1.batchT1Triples_eq, Finset.mem_filter] at hp1 hp2
      exact hij (uniqW_inj wg hi hj (hp1.2.2.2.2.1.symm.trans hp2.2.2.2.2.1))
    have hcard_eq : (Finset.range d).sum (fun rIdx =>
        if hr : rIdx < d then
          CountingType1.t1Count G (shiftedWeight wt B) (3 * B) wg rIdx 0 d hr
        else 0) =
        ((Finset.range d).biUnion fun rIdx =>
          if hr : rIdx < d then
            CountingType1.batchT1Triples G (shiftedWeight wt B) (3 * B) wg rIdx 0 d hr
          else ∅).card := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun i hi => by
        have hid := Finset.mem_range.mp hi; simp only [hid, ↓reduceDIte, CountingType1.t1Count_eq]
    rw [hcard_eq]; congr 1; ext p
    dsimp only [T1]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rIdx, hr, hmem⟩
      simp only [hr, ↓reduceDIte, CountingType1.batchT1Triples_eq, Finset.mem_filter] at hmem
      obtain ⟨_, hxy, hyz, hxz, hwx, ⟨i', _, _, hcl, hi'd, hwy⟩, hsum, hne1, hne2⟩ := hmem
      refine ⟨hxy, hyz, hxz, (shiftedWeight_sum_eq_iff wt hB p.1 p.2.1 p.2.2).mp hsum, ?_,
        fun h => hne1 ((shiftedWeight_eq_iff wt hB p.2.1 p.2.2).mpr h),
        fun h => hne2 ((shiftedWeight_eq_iff wt hB p.2.2 p.1).mpr h)⟩
      have hflt := (CountingType1.classLt_iff_freqLt wg hr hi'd).mp hcl
      rw [← hwy, ← hwx] at hflt; exact (freqLt_shiftedWeight_iff wt hB p.2.1 p.1).mp hflt
    · rintro ⟨hxy, hyz, hxz, hsum, hflt, hne1, hne2⟩
      obtain ⟨rIdx, hr, _, _, _, hwx⟩ := wg.exists_pos_of_vertex p.1
      obtain ⟨i', hi'd, _, _, _, hwy⟩ := wg.exists_pos_of_vertex p.2.1
      refine ⟨rIdx, hr, ?_⟩
      simp only [hr, ↓reduceDIte, CountingType1.batchT1Triples_eq, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hxy, hyz, hxz, hwx, ⟨i', Nat.zero_le _, hi'd, ?_, hi'd, hwy⟩,
        (shiftedWeight_sum_eq_iff wt hB p.1 p.2.1 p.2.2).mpr hsum,
        fun h => hne1 ((shiftedWeight_eq_iff wt hB p.2.1 p.2.2).mp h),
        fun h => hne2 ((shiftedWeight_eq_iff wt hB p.2.2 p.1).mp h)⟩
      rw [CountingType1.classLt_iff_freqLt wg hr hi'd, ← hwx, ← hwy]
      exact (freqLt_shiftedWeight_iff wt hB p.2.1 p.1).mpr hflt
  rw [hsum_T1]
  have hflt_irrefl : ∀ a : ℤ, ¬freqLt wt a a := fun _ => by
    rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have hflt_trans : ∀ {a b c : ℤ}, freqLt wt a b → freqLt wt b c → freqLt wt a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩
  have hflt_tri : ∀ a b : ℤ, freqLt wt a b ∨ a = b ∨ freqLt wt b a := by
    intro a b
    rcases lt_trichotomy (weightFreq wt a) (weightFreq wt b) with h | he | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy a b with h' | rfl | h'
      · exact Or.inl (Or.inr ⟨he, h'⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨he.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  have hfib : ∀ s ∈ zeroTriType1 G wt,
      (T1.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = s).card = 3 := by
    intro s hs
    obtain ⟨hs0, hcard3⟩ := Finset.mem_filter.mp hs
    obtain ⟨hcl, hsum⟩ := mem_zeroTriangleFinset.mp hs0
    rw [SimpleGraph.isNClique_iff] at hcl
    have hmem_s : s.card = 3 := hcl.2
    obtain ⟨a0, b0, c0, hab_ne, hac_ne, hbc_ne, hs_eq⟩ := Finset.card_eq_three.mp hmem_s
    subst hs_eq
    have hcl1 := hcl.1
    have hab0 : G.Adj a0 b0 := hcl1 (by simp) (by simp) hab_ne
    have hbc0 : G.Adj b0 c0 := hcl1 (by simp) (by simp) hbc_ne
    have hac0 : G.Adj a0 c0 := hcl1 (by simp) (by simp) hac_ne
    have hsum0 : wt a0 + wt b0 + wt c0 = 0 := by
      have : ∑ v ∈ ({a0, b0, c0} : Finset (Fin n)), wt v = wt a0 + wt b0 + wt c0 := by
        rw [Finset.sum_insert (by simp [hab_ne, hac_ne]),
          Finset.sum_insert (by simp [hbc_ne]), Finset.sum_singleton]; ring
      omega
    have hw_ne : wt a0 ≠ wt b0 ∧ wt a0 ≠ wt c0 ∧ wt b0 ≠ wt c0 := by
      by_contra h
      have hle : (({a0, b0, c0} : Finset (Fin n)).image wt).card ≤ 2 := by
        simp only [Finset.image_insert, Finset.image_singleton]
        rcases not_and_or.mp h with hab | h2
        · have : wt a0 = wt b0 := by tauto
          rw [this, Finset.insert_idem]; exact (Finset.card_insert_le _ _).trans (by simp)
        · rcases not_and_or.mp h2 with hac | hbc
          · have : wt a0 = wt c0 := by tauto
            rw [this, Finset.insert_eq_of_mem (by simp)]
            exact (Finset.card_insert_le _ _).trans (by simp)
          · have : wt b0 = wt c0 := by tauto
            rw [this]
            have hsub : ({wt a0, wt c0, wt c0} : Finset ℤ) = {wt a0, wt c0} := by ext; simp
            rw [hsub]
            exact (Finset.card_insert_le _ _).trans (by simp)
      omega
    have hlt_ab : freqLt wt (wt a0) (wt b0) ∨ freqLt wt (wt b0) (wt a0) := by
      rcases hflt_tri (wt a0) (wt b0) with h | h | h
      · exact Or.inl h
      · exact absurd h hw_ne.1
      · exact Or.inr h
    have hlt_ac : freqLt wt (wt a0) (wt c0) ∨ freqLt wt (wt c0) (wt a0) := by
      rcases hflt_tri (wt a0) (wt c0) with h | h | h
      · exact Or.inl h
      · exact absurd h hw_ne.2.1
      · exact Or.inr h
    have hlt_bc : freqLt wt (wt b0) (wt c0) ∨ freqLt wt (wt c0) (wt b0) := by
      rcases hflt_tri (wt b0) (wt c0) with h | h | h
      · exact Or.inl h
      · exact absurd h hw_ne.2.2
      · exact Or.inr h
    have hsort : ∃ u v z : Fin n, ({a0, b0, c0} : Finset (Fin n)) = {u, v, z} ∧
        G.Adj u v ∧ G.Adj v z ∧ G.Adj u z ∧ freqLt wt (wt u) (wt v) ∧
        freqLt wt (wt v) (wt z) ∧ wt u + wt v + wt z = 0 := by
      rcases hlt_ab with hab | hba <;> rcases hlt_bc with hbc | hcb <;>
        rcases hlt_ac with hac | hca
      · exact ⟨a0, b0, c0, rfl, hab0, hbc0, hac0, hab, hbc, hsum0⟩
      · exact absurd (hflt_trans hab hbc) (fun h => hflt_irrefl _ (hflt_trans h hca))
      · exact ⟨a0, c0, b0, by ext x; simp; tauto, hac0, hbc0.symm, hab0, hac, hcb, by omega⟩
      · exact ⟨c0, a0, b0, by ext x; simp; tauto, hac0.symm, hab0, hbc0.symm, hca, hab, by omega⟩
      · exact ⟨b0, a0, c0, by ext x; simp; tauto, hab0.symm, hac0, hbc0, hba, hac, by omega⟩
      · exact ⟨b0, c0, a0, by ext x; simp; tauto, hbc0, hac0.symm, hab0.symm, hbc, hca, by omega⟩
      · exact absurd (hflt_trans hcb hba) (fun h => hflt_irrefl _ (hflt_trans h hac))
      · exact ⟨c0, b0, a0, by ext x; simp; tauto, hbc0.symm, hab0.symm, hac0.symm, hcb, hba,
          by omega⟩
    obtain ⟨u, v, z, hsetEq, huv, hvz, huz, hlt_uv, hlt_vz, hsum_uvz⟩ := hsort
    have hlt_uz := hflt_trans hlt_uv hlt_vz
    have hwuv : wt u ≠ wt v := fun h => hflt_irrefl _ (h ▸ hlt_uv)
    have hwvz : wt v ≠ wt z := fun h => hflt_irrefl _ (h ▸ hlt_vz)
    have hwuz : wt u ≠ wt z := fun h => hflt_irrefl _ (h ▸ hlt_uz)
    rw [hsetEq]
    have hfilt_eq :
        (T1.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {u, v, z}) =
          {(z, u, v), (z, v, u), (v, u, z)} := by
      ext ⟨x, y, w'⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]; constructor
      · rintro ⟨hT1, hEq⟩
        obtain ⟨_, hxy, hyw, hxw, _, hlt_yx, _, _⟩ := Finset.mem_filter.mp hT1
        have hx : x ∈ ({u, v, z} : Finset (Fin n)) := hEq ▸ (by simp)
        have hy : y ∈ ({u, v, z} : Finset (Fin n)) := hEq ▸ (by simp)
        have hw' : w' ∈ ({u, v, z} : Finset (Fin n)) := hEq ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hw'
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hw' with rfl | rfl | rfl
        all_goals try exact (hxy.ne rfl).elim
        all_goals try exact (hyw.ne rfl).elim
        all_goals try exact (hxw.ne rfl).elim
        · exact (hflt_irrefl _ (hflt_trans hlt_uv hlt_yx)).elim
        · exact (hflt_irrefl _ (hflt_trans hlt_uz hlt_yx)).elim
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact (hflt_irrefl _ (hflt_trans hlt_vz hlt_yx)).elim
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz.symm, huv, hvz.symm,
            by dsimp only; omega, hlt_uz, hwuv, hwvz⟩, by
            ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz.symm, huv.symm, huz.symm,
            by dsimp only; omega, hlt_vz, hwuv.symm, hwuz⟩, by
            ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, huz, hvz,
            by dsimp only; omega, hlt_uv, hwuz, hwvz.symm⟩, by
            ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
    rw [hfilt_eq]
    have hne1 : (z, u, v) ≠ (z, v, u) := fun h => huv.ne (congrArg (fun p => p.2.1) h)
    have hne2 : (z, u, v) ≠ (v, u, z) := fun h => hvz.ne.symm (congrArg Prod.fst h)
    have hne3 : (z, v, u) ≠ (v, u, z) := fun h => hvz.ne.symm (congrArg Prod.fst h)
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
      Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  have hmaps : ∀ p ∈ T1, ({p.1, p.2.1, p.2.2} : Finset (Fin n)) ∈ zeroTriType1 G wt := by
    intro ⟨x, y, z⟩ hp
    obtain ⟨_, hxy, hyz, hxz, hsum, hlt_yx, hyz_ne, hzw_ne⟩ := Finset.mem_filter.mp hp
    have hwx_ne : wt x ≠ wt y := fun h => hflt_irrefl _ (h ▸ hlt_yx)
    refine Finset.mem_filter.mpr ⟨mem_zeroTriangleFinset.mpr ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
        | exact absurd rfl hab | exact hxy | exact hxz | exact hxy.symm | exact hyz
        | exact hxz.symm | exact hyz.symm
    · rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxz.ne]),
        Finset.card_insert_of_notMem (by simp [hyz.ne]), Finset.card_singleton]
    · rw [Finset.sum_insert (by simp [hxy.ne, hxz.ne]),
        Finset.sum_insert (by simp [hyz.ne]), Finset.sum_singleton]; omega
    · simp only [Finset.image_insert, Finset.image_singleton]
      rw [Finset.card_insert_of_notMem (by simp [hwx_ne, hzw_ne.symm]),
        Finset.card_insert_of_notMem (by simp [hyz_ne]), Finset.card_singleton]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Slice map. -/ noncomputable def wgSlice {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt' : Fin n → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (i : ℕ) (hi : i < d) :
    Fin (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) → Fin n :=
  fun k => ⟨wg.perm[wg.start[i]'(by rw [wg.start_len]; exact hi) + k.val]'(by
    have hlen : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
    have hle := wg.start_add_le i hi; have hk := k.isLt; omega), (wg.slice_wt i hi k.val k.isLt).1⟩

theorem wgSlice_injective {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt' : Fin n → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (i : ℕ) (hi : i < d) :
    Function.Injective (wgSlice wg i hi) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  have hinj := List.pairwise_iff_getElem.mp (wg.perm_perm.nodup_iff.mpr (@List.nodup_range n))
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact absurd hv (hinj _ _ _ _ (by omega))
  · exact absurd hv.symm (hinj _ _ _ _ (by omega))

theorem wgSlice_mem_iff {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt' : Fin n → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (i : ℕ) (hi : i < d) (v : Fin n) :
    (∃ k, wgSlice wg i hi k = v) ↔ wt' v = wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) := by
  constructor
  · rintro ⟨k, rfl⟩; exact (wg.slice_wt i hi k.val k.isLt).2
  · intro hwv
    obtain ⟨j, hj, off, hoff, hmem, hwj⟩ := wg.exists_pos_of_vertex v
    have hji : j = i := uniqW_inj wg hj hi (hwj.symm.trans hwv)
    subst hji; refine ⟨⟨off, hoff⟩, Fin.ext ?_⟩
    have hlen : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
    have hle := wg.start_add_le j hj
    have hget := wg.perm_holds.get (wg.start[j]'(by rw [wg.start_len]; exact hj) + off)
      (by rw [hlen]; omega)
    dsimp only [wgSlice]; rw [← hget]; exact hmem

theorem wgSlice_mem {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt' : Fin n → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (i : ℕ) (hi : i < d)
    (k : Fin (wg.freq[i]'(by rw [wg.freq_len]; exact hi))) :
    mem (pb + wg.start[i]'(by rw [wg.start_len]; exact hi) + k.val) =
      (wgSlice wg i hi k).val := by
  have hlen : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hle := wg.start_add_le i hi; have hk := k.isLt; rw [Nat.add_assoc]
  exact wg.perm_holds.get (wg.start[i]'(by rw [wg.start_len]; exact hi) + k.val)
    (by rw [hlen]; omega)

theorem sliceTriCount_eq_inducedTripartite {n s yLen zLen : ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ} (hB : ∀ v, |wt v| ≤ B)
    (wX wY wZ : ℕ) (hsum_w : wX + wY + wZ = 3 * B)
    (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hX_inj : Function.Injective X) (hX_mem : ∀ v, (∃ a, X a = v) ↔ shiftedWeight wt B v = wX)
    (hY_inj : Function.Injective Y) (hY_mem : ∀ v, (∃ b, Y b = v) ↔ shiftedWeight wt B v = wY)
    (hZ_inj : Function.Injective Z) (hZ_mem : ∀ v, (∃ c, Z c = v) ↔ shiftedWeight wt B v = wZ) :
    sliceTriCount G (shiftedWeight wt B) wX (3 * B) 0 X Y Z =
      (inducedTripartite G (partX wt ((wX : ℤ) - B)) (partX wt ((wY : ℤ) - B))
        (partX wt ((wZ : ℤ) - B))).triangleCount := by
  classical
  rw [sliceTriCount_eq, TripartiteGraph.triangleCount_eq_card]
  refine Finset.card_bij (fun p _ =>
    (⟨X p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (hX_mem (X p.1)).mp ⟨p.1, rfl⟩; have := shiftedWeight_eq_cast hB (X p.1); omega⟩⟩,
     ⟨Y p.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (hY_mem (Y p.2.1)).mp ⟨p.2.1, rfl⟩
      have := shiftedWeight_eq_cast hB (Y p.2.1); omega⟩⟩,
     ⟨Z p.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (hZ_mem (Z p.2.2)).mp ⟨p.2.2, rfl⟩
      have := shiftedWeight_eq_cast hB (Z p.2.2); omega⟩⟩)) ?_ ?_ ?_
  · intro p hp; obtain ⟨_, hxy, hyz, hxz, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz, hxz⟩
  · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hX_inj (congrArg Subtype.val heq.1))
      (Prod.ext (hY_inj (congrArg Subtype.val heq.2.1))
        (hZ_inj (congrArg Subtype.val heq.2.2)))
  · intro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ hmem
    obtain ⟨_, hxy, hyz, hxz⟩ := Finset.mem_filter.mp hmem
    have hwx : shiftedWeight wt B x = wX := by
      have := (Finset.mem_filter.mp hx).2; have := shiftedWeight_eq_cast hB x; omega
    have hwy : shiftedWeight wt B y = wY := by
      have := (Finset.mem_filter.mp hy).2; have := shiftedWeight_eq_cast hB y; omega
    have hwz : shiftedWeight wt B z = wZ := by
      have := (Finset.mem_filter.mp hz).2; have := shiftedWeight_eq_cast hB z; omega
    obtain ⟨a, ha⟩ := (hX_mem x).mpr hwx
    obtain ⟨b, hb⟩ := (hY_mem y).mpr hwy
    obtain ⟨c, hc⟩ := (hZ_mem z).mpr hwz
    refine ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, Or.inl rfl⟩
      · change G.Adj (X a) (Y b); rw [ha, hb]; exact hxy
      · change G.Adj (Y b) (Z c); rw [hb, hc]; exact hyz
      · change G.Adj (X a) (Z c); rw [ha, hc]; exact hxz
      · rw [hb, hc, hwy, hwz]; exact hsum_w
    · simp only [Prod.mk.injEq]; exact ⟨Subtype.ext ha, Subtype.ext hb, Subtype.ext hc⟩

/-- T2 len. -/ noncomputable def t2ZLen {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt : Fin n → ℤ} {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) (B' i : ℕ) : ℕ :=
  if hi : i < d then
    let wVal := wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)
    if _ : wVal ≠ B' ∧ 2 * wVal ≤ 3 * B' then
      if hj : ∃ j : ℕ, ∃ hj' : j < d,
          wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') = 3 * B' - 2 * wVal then
        wg.freq[Classical.choose hj]'(by rw [wg.freq_len]; exact (Classical.choose_spec hj).1)
      else 0
    else 0
  else 0

theorem t2ZLen_sum_le {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt : Fin n → ℤ} {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) (B' : ℕ) :
    (Finset.range d).sum (t2ZLen wg B') ≤ n := by
  classical
  let S := (Finset.range d).filter fun i => t2ZLen wg B' i ≠ 0
  let targetJ (i : ℕ) : ℕ :=
    if hi : i < d then
      let wVal := wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)
      if _ : wVal ≠ B' ∧ 2 * wVal ≤ 3 * B' then
        if hj : ∃ j : ℕ, ∃ hj' : j < d,
            wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') = 3 * B' - 2 * wVal then
          Classical.choose hj
        else 0
      else 0
    else 0
  have hinj : Set.InjOn targetJ (S : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range, t2ZLen] at ha hb
    rcases ha with ⟨ha_d, ha_ne⟩; rcases hb with ⟨hb_d, hb_ne⟩
    simp only [ha_d, hb_d, ↓reduceDIte] at ha_ne hb_ne
    split_ifs at ha_ne with hwa hja <;> try contradiction
    split_ifs at hb_ne with hwb hjb <;> try contradiction
    dsimp only [targetJ] at hab
    simp only [ha_d, hb_d, hwa.1, hwa.2, hja, hwb.1, hwb.2, hjb,
      ne_eq, not_false_eq_true, and_self, ↓reduceDIte] at hab
    have hja_d := (Classical.choose_spec hja).1; have hjb_d := (Classical.choose_spec hjb).1
    have ha_w := (Classical.choose_spec hja).2; have hb_w := (Classical.choose_spec hjb).2
    have hweq : wg.uniqW[Classical.choose hja]'(by rw [wg.uniqW_len]; exact hja_d) =
        wg.uniqW[Classical.choose hjb]'(by rw [wg.uniqW_len]; exact hjb_d) := by simp only [hab]
    exact uniqW_inj wg ha_d hb_d (by omega)
  have hS_eq : (Finset.range d).sum (t2ZLen wg B') = S.sum (t2ZLen wg B') := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : t2ZLen wg B' i = 0 <;> simp [h]
  have hmap : S.sum (t2ZLen wg B') = (S.image targetJ).sum (fun j =>
      if hj : j < d then wg.freq[j]'(by rw [wg.freq_len]; exact hj) else 0) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi; rcases hi with ⟨hi_d, hi_ne⟩
    dsimp only [t2ZLen, targetJ] at hi_ne ⊢
    simp only [hi_d, ↓reduceDIte] at hi_ne ⊢
    split_ifs at hi_ne with hw hjj <;> try contradiction
    simp only [hw.1, hw.2, hjj, (Classical.choose_spec hjj).1,
      ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
  have hsub : S.image targetJ ⊆ Finset.range d := by
    intro j hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi; rcases hi with ⟨hi_d, hi_ne⟩
    dsimp only [t2ZLen, targetJ] at hi_ne ⊢
    simp only [hi_d, ↓reduceDIte] at hi_ne ⊢
    split_ifs at hi_ne with hw hjj <;> try contradiction
    simp only [hw.1, hw.2, hjj, ne_eq, not_false_eq_true, and_self, ↓reduceDIte, Finset.mem_range]
    exact (Classical.choose_spec hjj).1
  rw [hS_eq, hmap]
  exact (Finset.sum_le_sum_of_subset hsub).trans_eq wg.sum_freq

/-- Type-2 term count. -/ noncomputable def t2Term {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) (i : ℕ) : ℕ :=
  if hi : i < d then
    let wVal := wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)
    if _ : wVal ≠ B ∧ 2 * wVal ≤ 3 * B then
      if hj : ∃ j : ℕ, ∃ hj' : j < d,
          wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') = 3 * B - 2 * wVal then
        sliceTriCount G (shiftedWeight wt B) wVal (3 * B) 0
          (wgSlice wg i hi) (wgSlice wg i hi)
          (wgSlice wg (Classical.choose hj) (Classical.choose_spec hj).1)
      else 0
    else 0
  else 0

theorem t2Sum_le_cube {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) (k : ℕ) (hk : k ≤ d) :
    (Finset.range k).sum (t2Term G wt wg) ≤ n * (n * n) := by
  calc _ ≤ (Finset.range d).sum (t2Term G wt wg) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    _ ≤ (Finset.range d).sum (fun i =>
          if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) * (n * n) else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hid := Finset.mem_range.mp hi; simp only [t2Term, hid, ↓reduceDIte]
        split_ifs with hwB hj
        · have hle := sliceTriCount_le G (shiftedWeight wt B)
            (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hid)) (3 * B) 0
            (wgSlice wg i hid) (wgSlice wg i hid)
            (wgSlice wg (Classical.choose hj) (Classical.choose_spec hj).1)
          have hfl := wg.start_add_le i hid
          have hzl := wg.start_add_le (Classical.choose hj) (Classical.choose_spec hj).1
          exact hle.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
        · exact Nat.zero_le _
        · exact Nat.zero_le _
    _ = ((Finset.range d).sum fun i =>
          if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) * (n * n) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by
          have hid := Finset.mem_range.mp hi; simp [hid]
    _ = n * (n * n) := by rw [wg.sum_freq]

theorem t2Sum_eq_two_mul {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ} (hB : ∀ v, |wt v| ≤ B)
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) :
    (Finset.range d).sum (t2Term G wt wg) = 2 * (zeroTriType2 G wt).card := by
  classical
  rw [← countType2Alg_eq_two_mul G wt]
  have hequiv' : ∀ i, (hi : i < d) →
      t2Term G wt wg i =
        let w : ℤ := (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) : ℤ) - B
        if w = 0 then 0
        else (inducedTripartite G (partX wt w) (partX wt w)
          (partX wt (-(w + w)))).triangleCount := by
    intro i hi; dsimp only [t2Term]; simp only [hi, ↓reduceDIte]
    set wVal := wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)
    by_cases hwB : wVal = B
    · simp only [wVal, hwB, ne_eq, not_true_eq_false, false_and, ↓reduceDIte, Int.sub_self,
        ↓reduceIte]
    · have hne0 : (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) : ℤ) - B ≠ 0 := by
        dsimp only [wVal] at hwB; omega
      simp only [hne0, ↓reduceIte]
      by_cases h2w : 2 * wVal ≤ 3 * B
      · split_ifs with h1 hj
        · let j := Classical.choose hj; have hj' := (Classical.choose_spec hj).1
          have hjw := (Classical.choose_spec hj).2
          have hcast : ((3 * B - 2 * wVal : ℕ) : ℤ) - B =
              -(((wVal : ℤ) - B) + ((wVal : ℤ) - B)) := by omega
          rw [sliceTriCount_eq_inducedTripartite G wt hB wVal wVal (3 * B - 2 * wVal) (by omega)
            (wgSlice wg i hi) (wgSlice wg i hi) (wgSlice wg j hj')
            (wgSlice_injective wg i hi) (wgSlice_mem_iff wg i hi)
            (wgSlice_injective wg i hi) (wgSlice_mem_iff wg i hi)
            (wgSlice_injective wg j hj')
            (fun v => (wgSlice_mem_iff wg j hj' v).trans (by rw [hjw])),
            hcast]
        · symm
          rw [TripartiteGraph.triangleCount_eq_card, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro ⟨_, _, ⟨z, hz⟩⟩ _ _
          have := (Finset.mem_filter.mp hz).2; have := shiftedWeight_eq_cast hB z
          obtain ⟨k, hk, _, _, _, _⟩ := wg.exists_pos_of_vertex z; exact hj ⟨k, hk, by omega⟩
        · exact absurd ⟨hwB, h2w⟩ h1
      · by_cases h1 : wVal ≠ B ∧ 2 * wVal ≤ 3 * B
        · exact absurd h1.2 h2w
        · simp only [wVal, h1, ↓reduceDIte]
          symm
          rw [TripartiteGraph.triangleCount_eq_card, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro ⟨_, _, ⟨z, hz⟩⟩ _ _
          have := (Finset.mem_filter.mp hz).2; have := neg_le_of_abs_le (hB z); omega
  have hinj : Set.InjOn (fun i : ℕ =>
      if hi : i < d then (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) : ℤ) - B else 0)
      (Finset.range d : Set ℕ) := by
    intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only [ha, hb, ↓reduceDIte] at hab; exact uniqW_inj wg ha hb (by omega)
  have himg : ((Finset.range d).image fun i =>
      if hi : i < d then (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) : ℤ) - B else 0) =
      weightSet wt := by
    ext w; simp only [Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨i, hi, rfl⟩; simp only [hi, ↓reduceDIte]
      obtain ⟨hv, hwt⟩ := wg.slice_wt i hi 0 (wg.freq_pos i hi)
      refine (mem_weightSet wt).mpr ⟨⟨wg.perm[_]'_, hv⟩, ?_⟩
      have hs := shiftedWeight_eq_cast hB ⟨wg.perm[_]'_, hv⟩; rw [hwt] at hs; omega
    · intro hw; obtain ⟨v, rfl⟩ := (mem_weightSet wt).mp hw
      obtain ⟨i, hi, _, _, _, hwt⟩ := wg.exists_pos_of_vertex v
      exact ⟨i, hi, by simp only [hi, ↓reduceDIte]; have := shiftedWeight_eq_cast hB v; omega⟩
  have hsum_w := Finset.sum_image (f := fun w : ℤ => if w = 0 then 0 else
    (inducedTripartite G (partX wt w) (partX wt w) (partX wt (-(w + w)))).triangleCount) hinj
  rw [himg] at hsum_w; rw [countType2Alg_eq]
  calc (Finset.range d).sum (t2Term G wt wg)
      = (Finset.range d).sum (fun i =>
          if (if hi' : i < d then (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi') : ℤ) - B
              else 0) = 0 then 0
          else (inducedTripartite G
            (partX wt (if hi' : i < d then
              (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi') : ℤ) - B else 0))
            (partX wt (if hi' : i < d then
              (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi') : ℤ) - B else 0))
            (partX wt (-((if hi' : i < d then
              (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi') : ℤ) - B else 0) +
              (if hi' : i < d then
              (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi') : ℤ) - B else 0))))
            ).triangleCount) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid := Finset.mem_range.mp hi
        have h_ite : (if hi' : i < d then (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi') : ℤ) - B
            else 0) = (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hid) : ℤ) - B := by simp [hid]
        rw [hequiv' i hid, h_ite]
    _ = (weightSet wt).sum (fun w : ℤ => if w = 0 then 0 else
          (inducedTripartite G (partX wt w) (partX wt w) (partX wt (-(w + w)))).triangleCount) :=
        hsum_w.symm
    _ = _ := by
        by_cases h0m : (0 : ℤ) ∈ weightSet wt
        · rw [← Finset.add_sum_erase (weightSet wt) _ h0m]; simp only [↓reduceIte, Nat.zero_add]
          exact Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
        · rw [Finset.erase_eq_of_notMem h0m]
          exact Finset.sum_congr rfl fun w hw => by
            have hne : w ≠ 0 := fun h => h0m (h ▸ hw)
            simp [hne]

theorem t3Val_eq_six_mul {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ} (hB : ∀ v, |wt v| ≤ B)
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) :
    (if h : ∃ j : ℕ, ∃ hj : j < d, wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = B then
      let j := Classical.choose h; let hj : j < d := (Classical.choose_spec h).1
      sliceTriCount G (shiftedWeight wt B) B (3 * B) 0
        (wgSlice wg j hj) (wgSlice wg j hj) (wgSlice wg j hj)
    else 0) = 6 * (zeroTriType3 G wt).card := by
  classical
  rw [← countType3Alg_eq_six_mul G wt, countType3Alg_eq]
  by_cases hj : ∃ j : ℕ, ∃ hj' : j < d, wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') = B
  · simp only [hj, ↓reduceDIte]
    let j := Classical.choose hj; have hj' := (Classical.choose_spec hj).1
    have hjw := (Classical.choose_spec hj).2
    have heq := sliceTriCount_eq_inducedTripartite G wt hB B B B (by omega)
      (wgSlice wg j hj') (wgSlice wg j hj') (wgSlice wg j hj')
      (wgSlice_injective wg j hj') (fun v => (wgSlice_mem_iff wg j hj' v).trans (by rw [hjw]))
      (wgSlice_injective wg j hj') (fun v => (wgSlice_mem_iff wg j hj' v).trans (by rw [hjw]))
      (wgSlice_injective wg j hj') (fun v => (wgSlice_mem_iff wg j hj' v).trans (by rw [hjw]))
    rw [Int.sub_self] at heq
    exact heq
  · simp only [hj, ↓reduceDIte]; symm
    rw [TripartiteGraph.triangleCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨⟨x, hx⟩, _, _⟩ _ _
    have hx0 : wt x = 0 := (Finset.mem_filter.mp hx).2; have := shiftedWeight_eq_cast hB x
    obtain ⟨k, hk, _, _, _, _⟩ := wg.exists_pos_of_vertex x; exact hj ⟨k, hk, by omega⟩

/-! ### 4. Algebraic Width and Time Helpers -/

theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Nat.clog_of_two_le (by omega) (by omega)]
      have h1 : (n + 1 + 1 + 2 - 1) / 2 < n + 2 := by omega
      have h2 := ih _ h1; omega

theorem width_fits_all {w n W : ℕ} (widthCoeff : ℕ) (hn : 1 ≤ n)
    (hw : max 2 widthCoeff * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) ≤ w) :
    Fits w (4 * (n * n) + 12 * n + 6 * W + 12) ∧
    Fits w (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ∧
    Fits w (3 * (2 * W) + 1) ∧ Fits w (3 * (n * n * n) + 1) ∧
    widthCoeff * Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ≤ w := by
  have hw2 : 2 * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) ≤ w :=
    (Nat.mul_le_mul_right _ (le_max_left 2 widthCoeff)).trans hw
  let m := 4 * (n * n) + 12 * n + 6 * W + 12
  have hm_sq : 3 * (n * n * n) + 1 < m * m := by
    have h1 : 4 * (n * n) ≤ m := by omega
    have h2 : n * n * n ≤ n * n * (n * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left n hn)
    nlinarith
  have hfit_big : Fits w m := fits_of_two_mul_clog_le hw2 (by dsimp only [m]; nlinarith)
  refine ⟨hfit_big, hfit_big.of_le (by omega), hfit_big.of_le (by omega),
    fits_of_two_mul_clog_le hw2 hm_sq, ?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega :
    2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2 ≤ m))).trans
    ((Nat.mul_le_mul_right _ (le_max_right 2 widthCoeff)).trans hw)

theorem sum_range_mm_monotone {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem)
    {MM : ℕ → ℕ} (hMM : IsMMMonotone MM) (hn : 1 ≤ n) :
    (Finset.range d).sum (fun i =>
      if hi : i < d then (n / wg.freq[i]'(by rw [wg.freq_len]; exact hi)) *
        MM (wg.freq[i]'(by rw [wg.freq_len]; exact hi))
      else 0) ≤ MM n := by
  have hmul :
      ((Finset.range d).sum fun i =>
        if hi : i < d then (n / wg.freq[i]'(by rw [wg.freq_len]; exact hi)) *
          MM (wg.freq[i]'(by rw [wg.freq_len]; exact hi))
        else 0) * n ≤ n * MM n := by
    rw [Finset.sum_mul]
    calc _ ≤ (Finset.range d).sum (fun i =>
            (if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) * MM n) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid := Finset.mem_range.mp hi; simp only [hid, ↓reduceDIte]
          have hfn : wg.freq[i]'(by rw [wg.freq_len]; exact hid) ≤ n := by
            have := wg.start_add_le i hid; omega
          exact hMM.natDiv_mul_le (wg.freq_pos i hid) hfn
      _ = n * MM n := by rw [← Finset.sum_mul, wg.sum_freq]
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hmul) (by omega)

theorem sum_range_sq_le {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) :
    (Finset.range d).sum (fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi); f * f
      else 0) ≤ n * n := by
  calc _ ≤ (Finset.range d).sum (fun i =>
          n * (if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hid := Finset.mem_range.mp hi; simp only [hid, ↓reduceDIte]
        have hfn : wg.freq[i]'(by rw [wg.freq_len]; exact hid) ≤ n := by
          have := wg.start_add_le i hid; omega
        exact Nat.mul_le_mul_right _ hfn
    _ = n * n := by rw [← Finset.mul_sum, wg.sum_freq]

theorem sum_range_mm_le {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem)
    {MM : ℕ → ℕ} (hMM : IsMMMonotone MM) (hn : 1 ≤ n) :
    (Finset.range d).sum (fun i =>
      if hi : i < d then MM (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0) ≤ MM n := by
  have hnat := isMMMonotone_iff_nat.mp hMM
  have hmul :
      ((Finset.range d).sum fun i =>
        if hi : i < d then MM (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0) * (n * n) ≤
      (n * n) * MM n := by
    rw [Finset.sum_mul]
    calc _ ≤ (Finset.range d).sum (fun i =>
            (if hi : i < d then
              let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi); f * f
            else 0) * MM n) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid := Finset.mem_range.mp hi; simp only [hid, ↓reduceDIte]
          have hfn : wg.freq[i]'(by rw [wg.freq_len]; exact hid) ≤ n := by
            have := wg.start_add_le i hid; omega
          simpa only [sq, Nat.mul_comm (MM n)] using hnat (wg.freq_pos i hid) hfn
      _ = ((Finset.range d).sum fun i =>
            if hi : i < d then
              let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi); f * f
            else 0) * MM n := by rw [Finset.sum_mul]
      _ ≤ (n * n) * MM n := Nat.mul_le_mul_right _ (sum_range_sq_le wg)
  exact Nat.le_of_mul_le_mul_right (hmul.trans_eq (Nat.mul_comm _ _)) (by nlinarith)

theorem sum_disjoint_div_mm_le {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem)
    {MM : ℕ → ℕ} (hMM : IsMMMonotone MM) (hn : 1 ≤ n)
    (zOf : ℕ → ℕ) (hz_sum : (Finset.range d).sum zOf ≤ n) :
    (Finset.range d).sum (fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi); (zOf i / f) * MM f
      else 0) ≤ MM n := by
  have hnat := isMMMonotone_iff_nat.mp hMM
  have hmul :
      ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi); (zOf i / f) * MM f
        else 0) * (n * n) ≤ (n * n) * MM n := by
    rw [Finset.sum_mul]
    calc _ ≤ (Finset.range d).sum (fun i => zOf i * (n * MM n)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid := Finset.mem_range.mp hi; simp only [hid, ↓reduceDIte]
          set f := wg.freq[i]'(by rw [wg.freq_len]; exact hid)
          have hfn : f ≤ n := by have := wg.start_add_le i hid; omega
          have h1 := hnat (wg.freq_pos i hid) hfn
          have hdiv := Nat.div_mul_le_self (zOf i) f
          calc ((zOf i / f) * MM f) * (n * n) = (zOf i / f) * (MM f * n ^ 2) := by ring
            _ ≤ (zOf i / f) * (MM n * f ^ 2) := Nat.mul_le_mul_left _ h1
            _ = ((zOf i / f) * f) * (f * MM n) := by ring
            _ ≤ zOf i * (f * MM n) := Nat.mul_le_mul_right _ hdiv
            _ ≤ zOf i * (n * MM n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfn)
      _ = (Finset.range d).sum zOf * (n * MM n) := by rw [Finset.sum_mul]
      _ ≤ (n * n) * MM n := by
        calc _ ≤ n * (n * MM n) := Nat.mul_le_mul_right _ hz_sum
          _ = (n * n) * MM n := by ring
  exact Nat.le_of_mul_le_mul_right (hmul.trans_eq (Nat.mul_comm _ _)) (by nlinarith)

theorem t2ZLen_eq_pos {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ} {wt : Fin n → ℤ} {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) {B' i : ℕ}
    (hi : i < d) (hw : wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≠ B' ∧
      2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≤ 3 * B')
    (hj : ∃ j : ℕ, ∃ hj' : j < d,
      wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') =
        3 * B' - 2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)) :
    t2ZLen wg B' i =
      wg.freq[Classical.choose hj]'(by rw [wg.freq_len]; exact (Classical.choose_spec hj).1) := by
  dsimp only [t2ZLen]
  simp only [hi, ↓reduceDIte]
  split_ifs <;> try contradiction
  exact (rfl :
    wg.freq[Classical.choose hj]'(by rw [wg.freq_len]; exact (Classical.choose_spec hj).1) = _)

theorem t2Term_eq_pos {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) {i : ℕ}
    (hi : i < d) (hw : wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≠ B ∧
      2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≤ 3 * B)
    (hj : ∃ j : ℕ, ∃ hj' : j < d,
      wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') =
        3 * B - 2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)) :
    t2Term G wt wg i = sliceTriCount G (shiftedWeight wt B)
      (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)) (3 * B) 0
      (wgSlice wg i hi) (wgSlice wg i hi)
      (wgSlice wg (Classical.choose hj) (Classical.choose_spec hj).1) := by
  dsimp only [t2Term]
  simp only [hi, ↓reduceDIte]
  split_ifs <;> try contradiction
  exact (rfl : sliceTriCount G (shiftedWeight wt B) _ (3 * B) 0 (wgSlice wg i hi) _ _ = _)

theorem t2Term_eq_zero_of_eqB {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) {i : ℕ}
    (hi : i < d) (hw : wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) = B) :
    t2Term G wt wg i = 0 := by
  have hne : ¬(wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≠ B ∧
      2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≤ 3 * B) := fun h => h.1 hw
  dsimp only [t2Term]
  simp only [hi, ↓reduceDIte, hne]

theorem t2Term_eq_zero_of_gt {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) {i : ℕ}
    (hi : i < d) (hw : 3 * B < 2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)) :
    t2Term G wt wg i = 0 := by
  dsimp only [t2Term]
  simp only [hi, ↓reduceDIte,
    show ¬(2 * (wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)) ≤ 3 * B) by omega,
    and_false, ↓reduceDIte]

theorem t2Term_eq_zero_of_no_j {n d pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) {B : ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) pb ub fb sb mem) {i : ℕ}
    (hi : i < d) (hw : wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≠ B ∧
      2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) ≤ 3 * B)
    (hj : ¬∃ j : ℕ, ∃ hj' : j < d,
      wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') =
        3 * B - 2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi)) :
    t2Term G wt wg i = 0 := by
  dsimp only [t2Term]
  simp only [hi, ↓reduceDIte, hw.1, hw.2, ne_eq, not_false_eq_true, and_self,
    show ¬∃ j : ℕ, ∃ hj' : j < d, wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') =
      3 * B - 2 * wg.uniqW[i]'(by rw [wg.uniqW_len]; exact hi) from hj, ↓reduceDIte]

theorem execWithin_seq5 {B : Basis} {r w t1 t2 : ℕ}
    {c1 c2 c3 c4 c5 c6 : Code B r} {x y z : Data r}
    (h1 : ExecWithin w (ram[⟪c1⟫; ⟪c2⟫; ⟪c3⟫; ⟪c4⟫; ⟪c5⟫]) x y t1)
    (h2 : ExecWithin w c6 y z t2) :
    ExecWithin w (ram[⟪c1⟫; ⟪c2⟫; ⟪c3⟫; ⟪c4⟫; ⟪c5⟫; ⟪c6⟫]) x z (t1 + t2) := by
  obtain ⟨k1, hk1, he1⟩ := h1; obtain ⟨k2, hk2, he2⟩ := h2
  cases he1 with | seq h1a he1b =>
  cases he1b with | seq h2a he1c =>
  cases he1c with | seq h3a he1d =>
  cases he1d with | seq h4a h5a =>
  exact ⟨_, by omega, .seq h1a (.seq h2a (.seq h3a (.seq h4a (.seq h5a he2))))⟩

theorem exec_t2PrepCWF {r w : ℕ} (q0c : Data (totalRegs r))
    {frBase stBase permBase iVal jVal nVal adjVal wtVal wVal threeBVal matVal zeroVal acc2Val
      fVal sIVal zLen sJVal : ℕ}
    (hFr : q0c.regs rFreq = frBase) (hSt : q0c.regs rStart = stBase)
    (hPerm : q0c.regs rPerm = permBase) (hI : q0c.regs rI = iVal)
    (hJ : q0c.regs rFoundIdx = jVal) (hN : q0c.regs rN = nVal)
    (hAdj : q0c.regs rAdj = adjVal) (hWt : q0c.regs rWt = wtVal)
    (hW : q0c.regs rWVal = wVal) (h3B : q0c.regs rThreeB = threeBVal)
    (hMat : q0c.regs rMat = matVal) (h0 : q0c.regs rZero = zeroVal)
    (hA2 : q0c.regs rAcc2 = acc2Val)
    (hmFI : q0c.mem (frBase + iVal) = fVal) (hmSI : q0c.mem (stBase + iVal) = sIVal)
    (hmFJ : q0c.mem (frBase + jVal) = zLen) (hmSJ : q0c.mem (stBase + jVal) = sJVal)
    (hfFI : Fits w (frBase + iVal)) (hfSI : Fits w (stBase + iVal))
    (hfPI : Fits w (permBase + sIVal)) (hfFJ : Fits w (frBase + jVal))
    (hfSJ : Fits w (stBase + jVal)) (hfPJ : Fits w (permBase + sJVal)) :
    ∃ p, ExecWithin w t2PrepCWF q0c p 24 ∧
      (∀ k : Fin (totalRegs r), k.val < 30 → p.regs k = q0c.regs k) ∧
      p.regs (cwfBank CountWeightFix.rN) = nVal ∧ p.regs (cwfBank CountWeightFix.rAdj) = adjVal ∧
      p.regs (cwfBank CountWeightFix.rWt) = wtVal ∧ p.regs (cwfBank CountWeightFix.rW) = wVal ∧
      p.regs (cwfBank CountWeightFix.rTarget) = threeBVal ∧
      p.regs (cwfBank CountWeightFix.rS) = fVal ∧
      p.regs (cwfBank CountWeightFix.rX) = permBase + sIVal ∧
      p.regs (cwfBank CountWeightFix.rYBase) = permBase + sIVal ∧
      p.regs (cwfBank CountWeightFix.rYLen) = fVal ∧
      p.regs (cwfBank CountWeightFix.rZBase) = permBase + sJVal ∧
      p.regs (cwfBank CountWeightFix.rZLen) = zLen ∧
      p.regs (cwfBank CountWeightFix.rMat) = matVal ∧
      p.regs (cwfBank CountWeightFix.rMode) = zeroVal ∧
      p.regs (cwfBank CountWeightFix.rAcc) = acc2Val ∧ p.mem = q0c.mem := by
  have h1 : ∃ p1, ExecWithin w
      (ram[ rAddr ← rFreq + rI; rFVal ← *rAddr;
        rAddr ← rStart + rI; rTmp ← *rAddr; rXBase ← rPerm + rTmp ] :
        Code .standard (totalRegs r)) q0c p1 5 ∧
      (∀ k : Fin (totalRegs r), k.val < 30 → p1.regs k = q0c.regs k) ∧
      p1.regs rFVal = fVal ∧ p1.regs rXBase = permBase + sIVal ∧ p1.mem = q0c.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hFr, hSt, hPerm, hI, hmFI, hmSI, hfFI, hfSI, hfPI]
    exact ⟨fun k hk => by wram_simp [(by intro h; subst h; simp at hk : k ≠ rAddr),
        (by intro h; subst h; simp at hk : k ≠ rFVal),
        (by intro h; subst h; simp at hk : k ≠ rTmp),
        (by intro h; subst h; simp at hk : k ≠ rXBase)],
      by wram_simp [hFr, hI, hmFI], by wram_simp [hPerm, hSt, hI, hmSI], rfl⟩
  obtain ⟨p1, ep1, hp1Reg, hp1F, hp1X, hp1Mem⟩ := h1
  have h1Fr : p1.regs rFreq = frBase := (hp1Reg _ (by simp)).trans hFr
  have h1St : p1.regs rStart = stBase := (hp1Reg _ (by simp)).trans hSt
  have h1Perm : p1.regs rPerm = permBase := (hp1Reg _ (by simp)).trans hPerm
  have h1J : p1.regs rFoundIdx = jVal := (hp1Reg _ (by simp)).trans hJ
  have hm1FJ : p1.mem (frBase + jVal) = zLen := by rw [hp1Mem]; exact hmFJ
  have hm1SJ : p1.mem (stBase + jVal) = sJVal := by rw [hp1Mem]; exact hmSJ
  have h2 : ∃ p2, ExecWithin w
      (ram[ rAddr ← rFreq + rFoundIdx; rZLen ← *rAddr;
        rAddr ← rStart + rFoundIdx; rTmp ← *rAddr; rZBase ← rPerm + rTmp ] :
        Code .standard (totalRegs r)) p1 p2 5 ∧
      (∀ k : Fin (totalRegs r), k.val < 30 → p2.regs k = p1.regs k) ∧
      p2.regs rFVal = fVal ∧ p2.regs rXBase = permBase + sIVal ∧
      p2.regs rZLen = zLen ∧ p2.regs rZBase = permBase + sJVal ∧ p2.mem = p1.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [h1Fr, h1St, h1Perm, h1J, hm1FJ, hm1SJ, hfFJ, hfSJ, hfPJ]
    exact ⟨fun k hk => by wram_simp [(by intro h; subst h; simp at hk : k ≠ rAddr),
        (by intro h; subst h; simp at hk : k ≠ rTmp),
        (by intro h; subst h; simp at hk : k ≠ rZLen),
        (by intro h; subst h; simp at hk : k ≠ rZBase)],
      by wram_simp [hp1F], by wram_simp [hp1X],
      by wram_simp [h1Fr, h1J, hm1FJ], by wram_simp [h1Perm, h1St, h1J, hm1SJ], rfl⟩
  obtain ⟨p2, ep2, hp2Reg, hp2F, hp2X, hp2ZL, hp2ZB, hp2Mem⟩ := h2
  let CwfRegs (p : Data (totalRegs r)) : Prop :=
    p.regs (cwfBank CountWeightFix.rN) = nVal ∧ p.regs (cwfBank CountWeightFix.rAdj) = adjVal ∧
    p.regs (cwfBank CountWeightFix.rWt) = wtVal ∧ p.regs (cwfBank CountWeightFix.rW) = wVal ∧
    p.regs (cwfBank CountWeightFix.rTarget) = threeBVal ∧
    p.regs (cwfBank CountWeightFix.rS) = fVal ∧
    p.regs (cwfBank CountWeightFix.rX) = permBase + sIVal ∧
    p.regs (cwfBank CountWeightFix.rYBase) = permBase + sIVal ∧
    p.regs (cwfBank CountWeightFix.rYLen) = fVal ∧
    p.regs (cwfBank CountWeightFix.rZBase) = permBase + sJVal ∧
    p.regs (cwfBank CountWeightFix.rZLen) = zLen ∧
    p.regs (cwfBank CountWeightFix.rMat) = matVal ∧
    p.regs (cwfBank CountWeightFix.rMode) = zeroVal ∧
    p.regs (cwfBank CountWeightFix.rAcc) = acc2Val
  have h3 : ∃ p, ExecWithin w
      (ram[
        ⟪.op (.copy (cwfBank CountWeightFix.rN) rN)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rAdj) rAdj)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rWt) rWt)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rW) rWVal)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rTarget) rThreeB)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rS) rFVal)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rX) rXBase)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rYBase) rXBase)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rYLen) rFVal)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rZBase) rZBase)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rZLen) rZLen)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rMat) rMat)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rMode) rZero)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rAcc) rAcc2)⟫ ] :
        Code .standard (totalRegs r)) p2 p 14 ∧
      (∀ k : Fin (totalRegs r), k.val < 30 → p.regs k = p2.regs k) ∧
      CwfRegs p ∧ p.mem = p2.mem := by
    refine WP.exists_execWithin ?_; wram_exec []
    have hne : ∀ (a : Fin (CountWeightFix.totalRegs r)) (k : Fin (totalRegs r)),
        k.val < 30 → k ≠ cwfBank a := fun a k hk =>
      (caller_ne_cwfBank k (by unfold callerRegs; omega) a).symm
    have hcwf_iff : ∀ a b : Fin (CountWeightFix.totalRegs r),
        cwfBank a = cwfBank b ↔ a.val = b.val := fun a b =>
      ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [cwfBank] at hv; omega,
       fun h => Fin.ext (by dsimp only [cwfBank]; omega)⟩
    have hset_cwf : ∀ (s : Data (totalRegs r)) (a b : Fin (CountWeightFix.totalRegs r)) (v : ℕ),
        (s.set (cwfBank a) v).regs (cwfBank b) =
          if b.val = a.val then v else s.regs (cwfBank b) := fun s a b v => by
      simp only [Data.set_regs, Function.update_apply, hcwf_iff]
    have hp2k : ∀ k : Fin (totalRegs r), k.val < 30 → p2.regs k = q0c.regs k :=
      fun k hk => (hp2Reg k hk).trans (hp1Reg k hk)
    refine ⟨fun k hk => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · simp only [Data.set_regs, Function.update_of_ne (hne _ k hk)]
    all_goals simp only [hset_cwf]
    all_goals norm_num
    · exact (hp2k _ (by simp)).trans hN
    · exact (hp2k _ (by simp)).trans hAdj
    · exact (hp2k _ (by simp)).trans hWt
    · exact (hp2k _ (by simp)).trans hW
    · exact (hp2k _ (by simp)).trans h3B
    · exact hp2F
    · exact hp2X
    · exact hp2X
    · exact hp2F
    · exact hp2ZB
    · exact hp2ZL
    · exact (hp2k _ (by simp)).trans hMat
    · exact (hp2k _ (by simp)).trans h0
    · exact (hp2k _ (by simp)).trans hA2
  obtain ⟨p, ep3, hpReg, hCwf, hpMem⟩ := h3
  refine ⟨p, ?_, fun k hk => (hpReg k hk).trans ((hp2Reg k hk).trans (hp1Reg k hk)),
    hCwf.1, hCwf.2.1, hCwf.2.2.1, hCwf.2.2.2.1, hCwf.2.2.2.2.1, hCwf.2.2.2.2.2.1,
    hCwf.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.1,
    hCwf.2.2.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.2.2.2.1,
    hCwf.2.2.2.2.2.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hpMem.trans (hp2Mem.trans hp1Mem)⟩
  rw [t2PrepCWF_eq]; exact (execWithin_seq5 ep1 (execWithin_seq5 ep2 ep3)).mono (by omega)

theorem exec_t3PrepCWF {r w : ℕ} (q1 : Data (totalRegs r))
    {frBase stBase permBase jVal nVal adjVal wtVal bVal threeBVal matVal zeroVal a3Val
      fVal sJVal : ℕ}
    (hFr : q1.regs rFreq = frBase) (hSt : q1.regs rStart = stBase)
    (hPerm : q1.regs rPerm = permBase) (hJ : q1.regs rFoundIdx = jVal)
    (hN : q1.regs rN = nVal) (hAdj : q1.regs rAdj = adjVal) (hWt : q1.regs rWt = wtVal)
    (hB : q1.regs rB = bVal) (h3B : q1.regs rThreeB = threeBVal)
    (hMat : q1.regs rMat = matVal) (h0 : q1.regs rZero = zeroVal) (hA3 : q1.regs rAcc3 = a3Val)
    (hmF : q1.mem (frBase + jVal) = fVal) (hmS : q1.mem (stBase + jVal) = sJVal)
    (hfF : Fits w (frBase + jVal)) (hfS : Fits w (stBase + jVal))
    (hfP : Fits w (permBase + sJVal)) :
    ∃ p, ExecWithin w t3PrepCWF q1 p 19 ∧
      (∀ k : Fin (totalRegs r), k.val < 30 → p.regs k = q1.regs k) ∧
      p.regs (cwfBank CountWeightFix.rN) = nVal ∧
      p.regs (cwfBank CountWeightFix.rAdj) = adjVal ∧
      p.regs (cwfBank CountWeightFix.rWt) = wtVal ∧ p.regs (cwfBank CountWeightFix.rW) = bVal ∧
      p.regs (cwfBank CountWeightFix.rTarget) = threeBVal ∧
      p.regs (cwfBank CountWeightFix.rS) = fVal ∧
      p.regs (cwfBank CountWeightFix.rX) = permBase + sJVal ∧
      p.regs (cwfBank CountWeightFix.rYBase) = permBase + sJVal ∧
      p.regs (cwfBank CountWeightFix.rYLen) = fVal ∧
      p.regs (cwfBank CountWeightFix.rZBase) = permBase + sJVal ∧
      p.regs (cwfBank CountWeightFix.rZLen) = fVal ∧
      p.regs (cwfBank CountWeightFix.rMat) = matVal ∧
      p.regs (cwfBank CountWeightFix.rMode) = zeroVal ∧
      p.regs (cwfBank CountWeightFix.rAcc) = a3Val ∧ p.mem = q1.mem := by
  have h1 : ∃ p1, ExecWithin w
      (ram[ rAddr ← rFreq + rFoundIdx; rFVal ← *rAddr;
        rAddr ← rStart + rFoundIdx; rTmp ← *rAddr; rXBase ← rPerm + rTmp ] :
        Code .standard (totalRegs r)) q1 p1 5 ∧
      (∀ k : Fin (totalRegs r), k.val < 30 → p1.regs k = q1.regs k) ∧
      p1.regs rFVal = fVal ∧ p1.regs rXBase = permBase + sJVal ∧ p1.mem = q1.mem := by
    refine WP.exists_execWithin ?_; wram_exec [hFr, hSt, hPerm, hJ, hmF, hmS, hfF, hfS, hfP]
    exact ⟨fun k hk => by wram_simp [(by intro h; subst h; simp at hk : k ≠ rAddr),
        (by intro h; subst h; simp at hk : k ≠ rFVal),
        (by intro h; subst h; simp at hk : k ≠ rTmp),
        (by intro h; subst h; simp at hk : k ≠ rXBase)],
      by wram_simp [hFr, hJ, hmF], by wram_simp [hPerm, hSt, hJ, hmS], rfl⟩
  obtain ⟨p1, ep1, hp1Reg, hp1F, hp1X, hp1Mem⟩ := h1
  let CwfRegs (p : Data (totalRegs r)) : Prop :=
    p.regs (cwfBank CountWeightFix.rN) = nVal ∧ p.regs (cwfBank CountWeightFix.rAdj) = adjVal ∧
    p.regs (cwfBank CountWeightFix.rWt) = wtVal ∧ p.regs (cwfBank CountWeightFix.rW) = bVal ∧
    p.regs (cwfBank CountWeightFix.rTarget) = threeBVal ∧
    p.regs (cwfBank CountWeightFix.rS) = fVal ∧
    p.regs (cwfBank CountWeightFix.rX) = permBase + sJVal ∧
    p.regs (cwfBank CountWeightFix.rYBase) = permBase + sJVal ∧
    p.regs (cwfBank CountWeightFix.rYLen) = fVal ∧
    p.regs (cwfBank CountWeightFix.rZBase) = permBase + sJVal ∧
    p.regs (cwfBank CountWeightFix.rZLen) = fVal ∧
    p.regs (cwfBank CountWeightFix.rMat) = matVal ∧
    p.regs (cwfBank CountWeightFix.rMode) = zeroVal ∧
    p.regs (cwfBank CountWeightFix.rAcc) = a3Val
  have h2 : ∃ p, ExecWithin w
      (ram[
        ⟪.op (.copy (cwfBank CountWeightFix.rN) rN)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rAdj) rAdj)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rWt) rWt)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rW) rB)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rTarget) rThreeB)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rS) rFVal)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rX) rXBase)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rYBase) rXBase)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rYLen) rFVal)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rZBase) rXBase)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rZLen) rFVal)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rMat) rMat)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rMode) rZero)⟫;
        ⟪.op (.copy (cwfBank CountWeightFix.rAcc) rAcc3)⟫ ] :
        Code .standard (totalRegs r)) p1 p 14 ∧
      (∀ k : Fin (totalRegs r), k.val < 30 → p.regs k = p1.regs k) ∧
      CwfRegs p ∧ p.mem = p1.mem := by
    refine WP.exists_execWithin ?_; wram_exec []
    have hne : ∀ (a : Fin (CountWeightFix.totalRegs r)) (k : Fin (totalRegs r)),
        k.val < 30 → k ≠ cwfBank a := fun a k hk =>
      (caller_ne_cwfBank k (by unfold callerRegs; omega) a).symm
    have hcwf_iff : ∀ a b : Fin (CountWeightFix.totalRegs r),
        cwfBank a = cwfBank b ↔ a.val = b.val := fun a b =>
      ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [cwfBank] at hv; omega,
       fun h => Fin.ext (by dsimp only [cwfBank]; omega)⟩
    have hset_cwf : ∀ (s : Data (totalRegs r)) (a b : Fin (CountWeightFix.totalRegs r)) (v : ℕ),
        (s.set (cwfBank a) v).regs (cwfBank b) =
          if b.val = a.val then v else s.regs (cwfBank b) := fun s a b v => by
      simp only [Data.set_regs, Function.update_apply, hcwf_iff]
    refine ⟨fun k hk => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · simp only [Data.set_regs, Function.update_of_ne (hne _ k hk)]
    all_goals
      simp only [hset_cwf]
      norm_num
      first
      | exact hp1F | exact hp1X
      | exact (hp1Reg _ (by simp)).trans hN | exact (hp1Reg _ (by simp)).trans hAdj
      | exact (hp1Reg _ (by simp)).trans hWt | exact (hp1Reg _ (by simp)).trans hB
      | exact (hp1Reg _ (by simp)).trans h3B | exact (hp1Reg _ (by simp)).trans hMat
      | exact (hp1Reg _ (by simp)).trans h0 | exact (hp1Reg _ (by simp)).trans hA3
  obtain ⟨p, ep2, hpReg, hCwf, hpMem⟩ := h2
  refine ⟨p, ?_, fun k hk => (hpReg k hk).trans (hp1Reg k hk),
    hCwf.1, hCwf.2.1, hCwf.2.2.1, hCwf.2.2.2.1, hCwf.2.2.2.2.1, hCwf.2.2.2.2.2.1,
    hCwf.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.1,
    hCwf.2.2.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.2.2.2.1,
    hCwf.2.2.2.2.2.2.2.2.2.2.2.2.1, hCwf.2.2.2.2.2.2.2.2.2.2.2.2.2, hpMem.trans hp1Mem⟩
  rw [t3PrepCWF_eq]; exact (execWithin_seq5 ep1 ep2).mono (by omega)

private theorem six_mul_triCard_le {n : ℕ} (T : Finset (Finset (Fin n)))
    (hT : ∀ s ∈ T, s.card = 3) : 6 * T.card ≤ n * n * n := by
  have hsub : T ⊆ Finset.powersetCard 3 Finset.univ := fun s hs =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hT s hs⟩
  have hcard : T.card ≤ Nat.choose n 3 := by simpa using Finset.card_le_card hsub
  have h1 : 6 * Nat.choose n 3 = n.descFactorial 3 := by
    simpa [show Nat.factorial 3 = 6 by decide] using
      (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
  have h2 : n.descFactorial 3 ≤ n * n * n := by
    simpa [show n ^ 3 = n * n * n by ring] using Nat.descFactorial_le_pow n 3
  omega

theorem exec_finOut {r w n : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hfit_cube : Fits w (3 * (n * n * n) + 1)) (u0 : Data (totalRegs r))
    (h03 : u0.regs rThree = 3) (h02 : u0.regs rTwo = 2) (h06 : u0.regs rSix = 6)
    (h0A1 : u0.regs rAcc1 = 3 * (zeroTriType1 G wt).card)
    (h0A2 : u0.regs rAcc2 = 2 * (zeroTriType2 G wt).card)
    (h0A3 : u0.regs rAcc3 = 6 * (zeroTriType3 G wt).card) :
    ∃ y, ExecWithin w finOut u0 y 5 ∧ y.regs rOut = zeroTriangleCount G wt := by
  have hcard_eq : ∀ s ∈ zeroTriangleFinset G wt, s.card = 3 := fun s hs =>
    (mem_zeroTriangleFinset.mp hs).1.card_eq
  have hc1 : 6 * (zeroTriType1 G wt).card ≤ n * n * n :=
    six_mul_triCard_le _ fun s hs => hcard_eq s (Finset.mem_filter.mp hs).1
  have hc2 : 6 * (zeroTriType2 G wt).card ≤ n * n * n :=
    six_mul_triCard_le _ fun s hs => hcard_eq s (Finset.mem_filter.mp hs).1
  have hc3 : 6 * (zeroTriType3 G wt).card ≤ n * n * n :=
    six_mul_triCard_le _ fun s hs => hcard_eq s (Finset.mem_filter.mp hs).1
  have hpart := zeroTriangleCount_partition G wt
  refine WP.exists_execWithin ?_; rw [finOut_eq]
  wram_exec [h03, h02, h06, h0A1, h0A2, h0A3,
    hfit_cube.of_le (by omega : (3 * (zeroTriType1 G wt).card) / 3 ≤ _),
    hfit_cube.of_le (by omega : (2 * (zeroTriType2 G wt).card) / 2 ≤ _),
    hfit_cube.of_le (by omega : (6 * (zeroTriType3 G wt).card) / 6 ≤ _),
    hfit_cube.of_le (by omega : (3 * (zeroTriType1 G wt).card) / 3 +
      (2 * (zeroTriType2 G wt).card) / 2 ≤ _),
    hfit_cube.of_le (by omega : (3 * (zeroTriType1 G wt).card) / 3 +
      (2 * (zeroTriType2 G wt).card) / 2 + (6 * (zeroTriType3 G wt).card) / 6 ≤ _)]
  wram_simp [h03, h02, h06, h0A1, h0A2, h0A3]; omega

end CountingNWT

end Papers.arxiv_2605_08588
