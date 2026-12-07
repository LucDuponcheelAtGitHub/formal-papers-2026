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

public import Papers.arxiv_2605_08588.WordRAM.OneWeightFix
public import Papers.arxiv_2605_08588.WordRAM.Preprocess

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Per-Weight Subroutines (`ProcessWeightSub`)

Defines the register layout, code blocks, and certified subroutine execution theorems
(`exec_copySlice`, `exec_callOWF`, `exec_decJLoop`, `exec_matchZ`) used by
`Papers.arxiv_2605_08588.WordRAM.ProcessWeight` for the streaming two-pointer greedy-partition
loop of **Theorem 1** (`thm:exact`, `main.tex:445-478`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-- A target-`S` triangle anchored at a vertex of weight `w` whose two other vertices have weight
frequencies at most `f`. -/
@[expose] def HasTargetAtWeight {n : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (S w f : ℕ) : Prop :=
  ∃ x y z : Fin n,
    G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    wt' x = w ∧ weightFreq wt' (wt' y) ≤ f ∧ weightFreq wt' (wt' z) ≤ f ∧
    wt' x + wt' y + wt' z = S

/-- Cumulative vertex count before class `k` in `WeightGroups`: `wg.start[k]` for `k < d`, and `n`
for `d ≤ k`. -/
@[expose] def posAt {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (k : ℕ) : ℕ :=
  if hk : k < d then wg.start[k]'(by rw [wg.start_len]; exact hk) else n

theorem posAt_zero {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) : posAt wg 0 = 0 := by
  have hd : 0 < d := wg.d_pos
  unfold posAt
  simp only [hd, ↓reduceDIte]
  exact wg.start_zero

theorem posAt_d {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) : posAt wg d = n :=
  (dite_eq_right (lt_irrefl d) :
    (if hk : d < d then wg.start[d]'(by rw [wg.start_len]; exact hk) else n) = n)

theorem posAt_succ {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) {k : ℕ} (hk : k < d) :
    posAt wg (k + 1) = posAt wg k + wg.freq[k]'(by rw [wg.freq_len]; exact hk) := by
  unfold posAt
  simp only [hk, ↓reduceDIte]
  by_cases hlt : k + 1 < d
  · simp only [hlt, ↓reduceDIte]
    exact wg.start_step k hlt
  · simp only [hlt, ↓reduceDIte]
    have hkeq : k = d - 1 := by omega
    subst hkeq
    exact wg.end_eq.symm

theorem posAt_le_succ {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (k : ℕ) :
    posAt wg k ≤ posAt wg (k + 1) := by
  by_cases hk : k < d
  · rw [posAt_succ wg hk]; omega
  · unfold posAt
    have hk1 : ¬(k + 1 < d) := by omega
    simp only [hk, hk1, ↓reduceDIte, le_rfl]

theorem posAt_le_n {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) (k : ℕ) :
    posAt wg k ≤ n := by
  unfold posAt
  split_ifs with hk
  · have := wg.start_add_le k hk; omega
  · exact le_rfl

/-- Sum of all frequencies `freq[0..d)` in `WeightGroups` equals `n`. -/
theorem WeightGroups.sum_freq {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) :
    (Finset.range d).sum
      (fun i => if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) = n := by
  have h : ∀ k ≤ d,
      (Finset.range k).sum
          (fun i => if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) =
        posAt wg k := by
    intro k hk
    induction k with
    | zero => simp [posAt_zero]
    | succ k' ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hlt : k' < d := by omega
      simp only [hlt, ↓reduceDIte]
      exact (posAt_succ wg hlt).symm
  rw [h d le_rfl, posAt_d]

theorem posAt_congr {n d : ℕ} {wt' : Fin n → ℕ} {pB uB fB sB : ℕ} {m1 m2 : ℕ → ℕ}
    (w1 : WeightGroups n d wt' pB uB fB sB m1) (w2 : WeightGroups n d wt' pB uB fB sB m2)
    (hstart : w1.start = w2.start) (j : ℕ) : posAt w1 j = posAt w2 j := by
  unfold posAt
  simp [hstart]

namespace ProcessWeight

/-- Number of caller registers (protocol `0..15`: inputs `0..12`, output `rOut = 13`,
witness `rWitX = 14`, `rWitZ = 15`, plus scratch `16..33`). -/
abbrev callerRegs : ℕ := 34
/-- Total register count `callerRegs + OneWeightFix.totalRegs r`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + OneWeightFix.totalRegs r

theorem callerRegs_eq : callerRegs = 34 := by rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + OneWeightFix.totalRegs r := by rfl

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `3`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `4`: number of distinct weight classes `d`. -/
abbrev rD {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `5`: base address of sorted permutation `perm`. -/
abbrev rPerm {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `6`: base address of distinct weights `uniqW`. -/
abbrev rUniqW {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `7`: base address of frequencies `freq`. -/
abbrev rFreq {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `8`: base address of slice offsets `start`. -/
abbrev rStart {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `9`: base address of scratch buffer `yBuf`. -/
abbrev rYBuf {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `10`: base address of scratch buffer `zBuf`. -/
abbrev rZBuf {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `11`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `12`: weight-class index `rIdx < d`. -/
abbrev rR {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `13`: sticky Boolean output flag `rOut`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `14`: candidate `x` witness endpoint. -/
abbrev rWitX {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `15`: candidate `z` witness endpoint. -/
abbrev rWitZ {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩

/-- Constant register `16`: holds `0`. -/
abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
/-- Constant register `17`: holds `1`. -/
abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
/-- Cached weight value `w = uniqW[rIdx]`. -/
abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
/-- Cached frequency `f = freq[rIdx]`. -/
abbrev rF {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩
/-- Cached greedy-pack capacity `2 * f`. -/
abbrev rTwoF {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩
/-- Cached `X` slice base `permBase + start[rIdx]`. -/
abbrev rXBase {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩
/-- Outer scan index `i` over `0..d`. -/
abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs callerRegs; omega⟩
/-- Decreasing two-pointer index `j + 1` over `d..0`. -/
abbrev rJP1 {r : ℕ} : Fin (totalRegs r) := ⟨23, by unfold totalRegs callerRegs; omega⟩
/-- Current accumulated length of `yBuf`. -/
abbrev rYLen {r : ℕ} : Fin (totalRegs r) := ⟨24, by unfold totalRegs callerRegs; omega⟩
/-- Current accumulated length of `zBuf`. -/
abbrev rZLen {r : ℕ} : Fin (totalRegs r) := ⟨25, by unfold totalRegs callerRegs; omega⟩
/-- Scratch memory address register. -/
abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨26, by unfold totalRegs callerRegs; omega⟩
/-- Scratch value register. -/
abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨27, by unfold totalRegs callerRegs; omega⟩
/-- Scratch temporary arithmetic register. -/
abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨28, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy source base address. -/
abbrev rSrc {r : ℕ} : Fin (totalRegs r) := ⟨29, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy destination base address. -/
abbrev rDst {r : ℕ} : Fin (totalRegs r) := ⟨30, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy length / current class frequency `freq[i]`. -/
abbrev rCnt {r : ℕ} : Fin (totalRegs r) := ⟨31, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy / loop counter register. -/
abbrev rK {r : ℕ} : Fin (totalRegs r) := ⟨32, by unfold totalRegs callerRegs; omega⟩
/-- Scratch sum `w + uniqW[i]` for two-pointer `Z`-matching. -/
abbrev rWi {r : ℕ} : Fin (totalRegs r) := ⟨33, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `OneWeightFix.code mm`. -/
abbrev owfBank {r : ℕ} (k : Fin (OneWeightFix.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem owfBank_injective {r : ℕ} : Function.Injective (owfBank (r := r)) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [owfBank] at hv
  exact Fin.ext (by omega)

theorem caller_ne_owfBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (OneWeightFix.totalRegs r)) : owfBank k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [owfBank] at hv
  omega

private def copyBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rSrc + rK;
  rVal ← *rAddr;
  rAddr ← rDst + rK;
  *rAddr ← rVal;
  rK ← rK + rOne ]

/-- Copies `rCnt` words from `[rSrc, rSrc + rCnt)` to `[rDst, rDst + rCnt)`. -/
def copySlice {r : ℕ} : Code .standard (totalRegs r) := ram[
  rK ← #0;
  while rK < rCnt do [ ⟪copyBody⟫ ] ]

private def prepOWF {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (owfBank OneWeightFix.rN) rN)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rAdj) rAdj)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rWt) rWt)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rW) rW)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rTarget) rTarget)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rS) rF)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rX) rXBase)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rYBase) rYBuf)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rYLen) rYLen)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rZBase) rZBuf)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rZLen) rZLen)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rMat) rMat)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rOut) rOut)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rWitX) rWitX)⟫;
  ⟪.op (.copy (owfBank OneWeightFix.rWitZ) rWitZ)⟫ ]

/-- Prepares arguments and invokes `OneWeightFix.code mm` on `(X, yBuf, zBuf)`. -/
def callOWF {r : ℕ} (mm : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepOWF⟫;
  ⟪(OneWeightFix.code mm).rename owfBank⟫;
  ⟪.op (.copy rOut (owfBank OneWeightFix.rOut))⟫;
  ⟪.op (.copy rWitX (owfBank OneWeightFix.rWitX))⟫;
  ⟪.op (.copy rWitZ (owfBank OneWeightFix.rWitZ))⟫ ]

private def decJBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  if rZero < rJP1 then [
    rTmp ← rJP1 - rOne;
    rAddr ← rUniqW + rTmp;
    rVal ← *rAddr;
    rVal ← rWi + rVal;
    if rTarget < rVal then [
      rJP1 ← rTmp
    ] else [
      rK ← #0
    ]
  ] else [
    rK ← #0
  ] ]

/-- Decrements two-pointer `rJP1` while `rWi + uniqW[rJP1 - 1] > S`. -/
def decJLoop {r : ℕ} : Code .standard (totalRegs r) := ram[
  rK ← #1;
  while rZero < rK do [ ⟪decJBody⟫ ] ]

private def matchZPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rStart + rTmp;
  rVal ← *rAddr;
  rSrc ← rPerm + rVal;
  rDst ← rZBuf + rZLen;
  rAddr ← rFreq + rTmp;
  rCnt ← *rAddr ]

private def matchZFin {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZLen ← rZLen + rCnt;
  rJP1 ← rTmp ]

private def matchZCopy {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪matchZPrep⟫;
  ⟪copySlice⟫;
  ⟪matchZFin⟫ ]

private def matchZCheck {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rJP1 - rOne;
  rAddr ← rUniqW + rTmp;
  rVal ← *rAddr;
  rVal ← rWi + rVal ]

/-- Appends the matching `Z`-class at `rJP1 - 1` into `zBuf` if `rWi + uniqW[rJP1 - 1] = S`. -/
def matchZ {r : ℕ} : Code .standard (totalRegs r) := ram[
  if rZero < rJP1 then [
    ⟪matchZCheck⟫;
    if rVal = rTarget then [ ⟪matchZCopy⟫ ] else [ rAddr ← rAddr ]
  ] else [ rAddr ← rAddr ] ]

/-- Resets `rYLen` and `rZLen` to `0` after flushing a packed greedy part. -/
def flushReset {r : ℕ} : Code .standard (totalRegs r) := ram[
  rYLen ← #0;
  rZLen ← #0 ]

theorem flushReset_eq {r : ℕ} :
    flushReset (r := r) = ram[ rYLen ← #0; rZLen ← #0 ] := by rfl

/-- Flushes `(yBuf, zBuf)` via `callOWF mm` and resets lengths if `rYLen + rCnt > 2 * f`. -/
def flushIfFull {r : ℕ} (mm : FilteredBlockCallee r) :
    Code .standard (totalRegs r) := ram[
  rTmp ← rYLen + rCnt;
  if rTwoF < rTmp then [
    ⟪callOWF mm⟫;
    ⟪flushReset⟫
  ] else [ rAddr ← rAddr ] ]

theorem flushIfFull_eq {r : ℕ} (mm : FilteredBlockCallee r) :
    flushIfFull mm = ram[
      rTmp ← rYLen + rCnt;
      if rTwoF < rTmp then [ ⟪callOWF mm⟫; ⟪flushReset⟫ ] else [ rAddr ← rAddr ] ] := by rfl

/-- Prepares source and destination pointers to append weight class `i` into `yBuf`. -/
def copyYPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rStart + rI;
  rVal ← *rAddr;
  rSrc ← rPerm + rVal;
  rDst ← rYBuf + rYLen ]

theorem copyYPrep_eq {r : ℕ} :
    copyYPrep (r := r) = ram[
      rAddr ← rStart + rI; rVal ← *rAddr; rSrc ← rPerm + rVal; rDst ← rYBuf + rYLen ] := by rfl

/-- Advances `rYLen` by `rCnt` and computes `rWi = w + uniqW[i]`. -/
def copyYAndWi {r : ℕ} : Code .standard (totalRegs r) := ram[
  rYLen ← rYLen + rCnt;
  rAddr ← rUniqW + rI;
  rVal ← *rAddr;
  rWi ← rW + rVal ]

theorem copyYAndWi_eq {r : ℕ} :
    copyYAndWi (r := r) = ram[
      rYLen ← rYLen + rCnt; rAddr ← rUniqW + rI; rVal ← *rAddr; rWi ← rW + rVal ] := by rfl

/-- Packs class `i` into `yBuf` (flushing first if full) and appends its matched `Z`-class. -/
def packAndMatch {r : ℕ} (mm : FilteredBlockCallee r) :
    Code .standard (totalRegs r) := ram[
  ⟪flushIfFull mm⟫;
  ⟪copyYPrep⟫;
  ⟪copySlice⟫;
  ⟪copyYAndWi⟫;
  ⟪decJLoop⟫;
  ⟪matchZ⟫ ]

theorem packAndMatch_eq {r : ℕ} (mm : FilteredBlockCallee r) :
    packAndMatch mm = ram[
      ⟪flushIfFull mm⟫; ⟪copyYPrep⟫; ⟪copySlice⟫; ⟪copyYAndWi⟫; ⟪decJLoop⟫; ⟪matchZ⟫ ] := by rfl

/-- Loads `rCnt = freq[rI]`. -/
def loadCnt {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rFreq + rI;
  rCnt ← *rAddr ]

theorem loadCnt_eq {r : ℕ} :
    loadCnt (r := r) = ram[ rAddr ← rFreq + rI; rCnt ← *rAddr ] := by rfl

/-- Body of the outer scan loop `i = 0 .. d - 1`: skips heavy classes `freq[i] > f`. -/
def iBody {r : ℕ} (mm : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪loadCnt⟫;
  if rF < rCnt then [ rAddr ← rAddr ] else [ ⟪packAndMatch mm⟫ ];
  rI ← rI + rOne ]

theorem iBody_eq {r : ℕ} (mm : FilteredBlockCallee r) :
    iBody mm = ram[
      ⟪loadCnt⟫;
      if rF < rCnt then [ rAddr ← rAddr ] else [ ⟪packAndMatch mm⟫ ];
      rI ← rI + rOne ] := by rfl

/-- Initializes constants, weight `w`, frequency `f`, `2 * f`, `xBase`, and two-pointer cursors. -/
def setup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0;
  rOne ← #1;
  rAddr ← rUniqW + rR;
  rW ← *rAddr;
  rAddr ← rFreq + rR;
  rF ← *rAddr;
  rTwoF ← rF + rF;
  rAddr ← rStart + rR;
  rVal ← *rAddr;
  rXBase ← rPerm + rVal;
  rI ← #0;
  rJP1 ← rD;
  rYLen ← #0;
  rZLen ← #0 ]

theorem setup_eq {r : ℕ} :
    setup (r := r) = ram[
      rZero ← #0; rOne ← #1; rAddr ← rUniqW + rR; rW ← *rAddr;
      rAddr ← rFreq + rR; rF ← *rAddr; rTwoF ← rF + rF;
      rAddr ← rStart + rR; rVal ← *rAddr; rXBase ← rPerm + rVal;
      rI ← #0; rJP1 ← rD; rYLen ← #0; rZLen ← #0 ] := by rfl

/-- Flushes the final non-empty packed part `(yBuf, zBuf)` after the `i`-loop finishes. -/
def finalFlush {r : ℕ} (mm : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  if rZero < rYLen then [ ⟪callOWF mm⟫ ] else [ rAddr ← rAddr ] ]

theorem finalFlush_eq {r : ℕ} (mm : FilteredBlockCallee r) :
    finalFlush mm = ram[
      if rZero < rYLen then [ ⟪callOWF mm⟫ ] else [ rAddr ← rAddr ] ] := by rfl

/-- Full per-weight streaming two-pointer greedy-partition Word-RAM routine calling `mm`. -/
def code {r : ℕ} (mm : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪setup⟫;
  while rI < rD do [ ⟪iBody mm⟫ ];
  ⟪finalFlush mm⟫ ]

theorem code_eq {r : ℕ} (mm : FilteredBlockCallee r) :
    code mm = ram[ ⟪setup⟫; while rI < rD do [ ⟪iBody mm⟫ ]; ⟪finalFlush mm⟫ ] := by rfl

/-- Read-only protocol registers preserved throughout `ProcessWeight.code`. -/
structure FixedRegs {r : ℕ}
    (n adjBase wtBase S d permBase uniqWBase freqBase startBase yBufBase zBufBase matBase
      rIdx wVal fVal xBase : ℕ)
    (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = adjBase
  hrWt : u.regs rWt = wtBase
  hrT : u.regs rTarget = S
  hrD : u.regs rD = d
  hrPerm : u.regs rPerm = permBase
  hrUW : u.regs rUniqW = uniqWBase
  hrFr : u.regs rFreq = freqBase
  hrSt : u.regs rStart = startBase
  hrYB : u.regs rYBuf = yBufBase
  hrZB : u.regs rZBuf = zBufBase
  hrMat : u.regs rMat = matBase
  hrR : u.regs rR = rIdx
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hrW : u.regs rW = wVal
  hrF : u.regs rF = fVal
  hr2F : u.regs rTwoF = fVal + fVal
  hrX : u.regs rXBase = xBase

theorem FixedRegs.of_agree {r n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase : ℕ} {u v : Data (totalRegs r)}
    (h : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (hag : ∀ k : Fin (totalRegs r),
      (k.val ≤ 12 ∨ (16 ≤ k.val ∧ k.val ≤ 21)) → v.regs k = u.regs k) :
    FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase v where
  hrN := by rw [hag _ (by simp)]; exact h.hrN
  hrAdj := by rw [hag _ (by simp)]; exact h.hrAdj
  hrWt := by rw [hag _ (by simp)]; exact h.hrWt
  hrT := by rw [hag _ (by simp)]; exact h.hrT
  hrD := by rw [hag _ (by simp)]; exact h.hrD
  hrPerm := by rw [hag _ (by simp)]; exact h.hrPerm
  hrUW := by rw [hag _ (by simp)]; exact h.hrUW
  hrFr := by rw [hag _ (by simp)]; exact h.hrFr
  hrSt := by rw [hag _ (by simp)]; exact h.hrSt
  hrYB := by rw [hag _ (by simp)]; exact h.hrYB
  hrZB := by rw [hag _ (by simp)]; exact h.hrZB
  hrMat := by rw [hag _ (by simp)]; exact h.hrMat
  hrR := by rw [hag _ (by simp)]; exact h.hrR
  hr0 := by rw [hag _ (by simp)]; exact h.hr0
  hr1 := by rw [hag _ (by simp)]; exact h.hr1
  hrW := by rw [hag _ (by simp)]; exact h.hrW
  hrF := by rw [hag _ (by simp)]; exact h.hrF
  hr2F := by rw [hag _ (by simp)]; exact h.hr2F
  hrX := by rw [hag _ (by simp)]; exact h.hrX

/-- Helper 1: `copySlice` copies `cnt` words from `[src, src + cnt)` to `[dst, dst + cnt)` in
`7 * cnt + 3` instructions, modifying ONLY `[dst, dst + cnt)` and preserving all registers except
`rAddr`, `rVal`, `rK`. -/
theorem exec_copySlice {r w src dst cnt : ℕ} (u : Data (totalRegs r))
    (hdisj : src + cnt ≤ dst)
    (hfit : Fits w (dst + cnt + 1))
    (hr1 : u.regs rOne = 1) (hrSrc : u.regs rSrc = src)
    (hrDst : u.regs rDst = dst) (hrCnt : u.regs rCnt = cnt) :
    ∃ v : Data (totalRegs r),
      ExecWithin w copySlice u v (7 * cnt + 3) ∧
      (∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rVal → k ≠ rK → v.regs k = u.regs k) ∧
      (∀ t < cnt, v.mem (dst + t) = u.mem (src + t)) ∧
      Modifies (Block.mk dst cnt).footprint u.mem v.mem := by
  let Inv (k : ℕ) (p : Data (totalRegs r)) : Prop :=
    (∀ j : Fin (totalRegs r), j ≠ rAddr → j ≠ rVal → j ≠ rK → p.regs j = u.regs j) ∧
    (∀ t < k, p.mem (dst + t) = u.mem (src + t)) ∧
    Modifies (Block.mk dst cnt).footprint u.mem p.mem
  have hstep : ∀ p, Inv (p.regs rK) p → p.regs rK < cnt →
      ∃ q, ExecWithin w copyBody p q 5 ∧ Inv (p.regs rK + 1) q ∧ q.regs rK = p.regs rK + 1 := by
    intro p ⟨hreg, hcopied, hmod⟩ hk_lt
    set kVal := p.regs rK
    have hpK : p.regs rK = kVal := by rfl
    have hp1 : p.regs rOne = 1 := by
      rw [hreg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr1]
    have hpSrc : p.regs rSrc = src := by
      rw [hreg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrSrc]
    have hpDst : p.regs rDst = dst := by
      rw [hreg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrDst]
    have hfSrc : Fits w (src + kVal) := hfit.of_le (by omega)
    have hfDst : Fits w (dst + kVal) := hfit.of_le (by omega)
    have hfK1 : Fits w (kVal + 1) := hfit.of_le (by omega)
    have hread : p.mem (src + kVal) = u.mem (src + kVal) :=
      Modifies.block_iff.mp hmod (src + kVal) (by dsimp only; omega)
    refine WP.exists_execWithin ?_
    unfold copyBody
    wram_exec [hpSrc, hpDst, hp1, hpK, hread, hfSrc, hfDst, hfK1]
    refine ⟨⟨?_, ?_, ?_⟩, by wram_simp⟩
    · intro j hj1 hj2 hj3
      simp only [Data.set_regs, Data.write_regs, Function.update_of_ne hj1,
        Function.update_of_ne hj2, Function.update_of_ne hj3]
      exact hreg j hj1 hj2 hj3
    · intro t ht
      by_cases hteq : t = kVal
      · subst hteq; wram_simp [Data.write_mem, Function.update_self]
      · wram_simp [Data.write_mem, Function.update_of_ne (by omega : dst + t ≠ dst + kVal)]
        exact hcopied t (by omega)
    · rw [Modifies.block_iff]
      intro a ha; dsimp only at ha
      wram_simp [Data.write_mem, Function.update_of_ne (by omega : a ≠ dst + kVal)]
      exact Modifies.block_iff.mp hmod a (by dsimp only; omega)
  have hinit : ∃ p0, ExecWithin w (ram[ rK ← #0 ] : Code .standard (totalRegs r)) u p0 1 ∧
      Inv 0 p0 ∧ p0.regs rK = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec []
    exact ⟨⟨fun j _ _ hj3 => by simp [Data.set_regs, hj3],
      fun _ h => absurd h (Nat.not_lt_zero _), Modifies.refl _ _⟩, by wram_simp⟩
  obtain ⟨p0, ep0, hp0, hp0K⟩ := hinit
  obtain ⟨v, ev, hv, _⟩ := ExecWithin.loop_count Inv
    (fun p hp => by
      rw [hp.1 rCnt (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrCnt])
    hstep (by omega) (hp0K ▸ hp0)
  unfold copySlice
  exact ⟨v, (ep0.seq ev).mono (by rw [hp0K]; simp only [Nat.sub_zero]; omega), hv⟩

/-- Helper 2: `callOWF mm` runs `OneWeightFix.code mm` on the current batch `(yBuf, zBuf)` and
updates `rOut` (plus `rWitX, rWitZ` when `mm.providesWitness = true`) in
`≤ 2 * ceilDiv zLen fVal * (mm.time fVal + 26 * (fVal * fVal)) + 47` steps, preserving ALL memory
`< matBase` and ALL caller registers `< callerRegs` except `rOut, rWitX, rWitZ`. -/
theorem exec_callOWF {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase yLen zLen maxW : ℕ}
    (mm : FilteredBlockCallee r) (u : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin fVal → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hf : 0 < fVal) (hy_cap : yLen ≤ 2 * fVal)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + fVal ≤ matBase) (hy_lt : yBufBase + yLen ≤ matBase)
    (hz_lt : zBufBase + zLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hwX : mm.providesWitness = true → ∀ i : Fin fVal, wt' (X i) = wVal)
    (hfit_mat : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hFix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (huYL : u.regs rYLen = yLen) (huZL : u.regs rZLen = zLen) (huOut : u.regs rOut ≤ 1)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin fVal, u.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin yLen, u.mem (yBufBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin zLen, u.mem (zBufBase + k.val) = (Z k).val) :
    ∃ v : Data (totalRegs r),
      ExecWithin w (callOWF mm) u v
        (2 * ceilDiv zLen fVal * (mm.time fVal + 26 * (fVal * fVal)) + 47) ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs →
        k ≠ rOut → k ≠ rWitX → k ≠ rWitZ → v.regs k = u.regs k) ∧
      v.regs rOut ≤ 1 ∧
      (v.regs rOut = 1 ↔ u.regs rOut = 1 ∨
        ∃ (i : Fin fVal) (j : Fin yLen) (k : Fin zLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      (mm.providesWitness = true → v.regs rOut = 1 →
        (u.regs rOut = 1 ∧ v.regs rWitX = u.regs rWitX ∧ v.regs rWitZ = u.regs rWitZ) ∨
        IsValidTargetXZ G wt' S (v.regs rWitX) (v.regs rWitZ)) ∧
      ∀ a < matBase, v.mem a = u.mem a := by
  have hne : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ k : Fin (OneWeightFix.totalRegs r), a ≠ owfBank k := fun a ha k h =>
    caller_ne_owfBank a ha k h.symm
  have hne1 : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ), Function.update f (owfBank 1) v a = f a :=
    fun a ha v f => Function.update_of_ne (hne a ha 1) v f
  have h1_ne : ∀ k : Fin (OneWeightFix.totalRegs r), 2 ≤ k.val →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ),
        Function.update f (owfBank k) v (owfBank 1) = f (owfBank 1) := fun k hk v f =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val (owfBank_injective h)
      have hlt : 1 < OneWeightFix.totalRegs r := by
        rw [OneWeightFix.totalRegs_eq, OneWeightFix.callerRegs_eq]; omega
      simp only [Fin.val_one', Nat.mod_eq_of_lt hlt] at hv; omega) v f
  have h01 : owfBank (r := r) 0 ≠ owfBank 1 := fun h => by
    have hv := congrArg Fin.val (owfBank_injective h)
    have hlt : 1 < OneWeightFix.totalRegs r := by
      rw [OneWeightFix.totalRegs_eq, OneWeightFix.callerRegs_eq]; omega
    simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hlt] at hv
    omega
  have hr0 : u.regs 0 = n := hFix.hrN
  have hr1 : u.regs 1 = adjBase := hFix.hrAdj
  have hprep : ∃ q, ExecWithin w prepOWF u q 15 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k) ∧
      q.regs (owfBank OneWeightFix.rN) = n ∧
      q.regs (owfBank OneWeightFix.rAdj) = adjBase ∧
      q.regs (owfBank OneWeightFix.rWt) = wtBase ∧
      q.regs (owfBank OneWeightFix.rW) = wVal ∧
      q.regs (owfBank OneWeightFix.rTarget) = S ∧
      q.regs (owfBank OneWeightFix.rS) = fVal ∧
      q.regs (owfBank OneWeightFix.rX) = xBase ∧
      q.regs (owfBank OneWeightFix.rYBase) = yBufBase ∧
      q.regs (owfBank OneWeightFix.rYLen) = yLen ∧
      q.regs (owfBank OneWeightFix.rZBase) = zBufBase ∧
      q.regs (owfBank OneWeightFix.rZLen) = zLen ∧
      q.regs (owfBank OneWeightFix.rMat) = matBase ∧
      q.regs (owfBank OneWeightFix.rOut) = u.regs rOut ∧
      q.regs (owfBank OneWeightFix.rWitX) = u.regs rWitX ∧
      q.regs (owfBank OneWeightFix.rWitZ) = u.regs rWitZ ∧
      q.mem = u.mem := by
    refine WP.exists_execWithin ?_
    unfold prepOWF
    wram_exec []
    refine ⟨fun k hk => by simp only [Data.set_regs, Function.update_of_ne (hne k hk _)],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals
      simp [callerRegs, hne1, h1_ne, h01, hr0, hr1,
        hFix.hrWt, hFix.hrW, hFix.hrT, hFix.hrF, hFix.hrX,
        hFix.hrYB, huYL, hFix.hrZB, huZL, hFix.hrMat]
  obtain ⟨q, eq, hqFrame, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      hqMem⟩ := hprep
  obtain ⟨q2, eq2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq2OutLe, hq2OutIff, hq2Wit, hq2Mem⟩,
      hq2Frame⟩ :=
    ExecWithin.rename_post owfBank_injective
      (OneWeightFix.exec mm (q.comap owfBank) G wt' X Y Z hf hadj_lt hwt_lt hx_lt hy_lt hz_lt
        hwt_le hwVal_le hwX hfit_mat hfit_wt hw_mm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        (by change q.regs (owfBank OneWeightFix.rOut) ≤ 1; rw [h12]; exact huOut)
        (fun a b => by change q.mem _ = _; rw [hqMem]; exact hmAdj a b)
        (fun v => by change q.mem _ = _; rw [hqMem]; exact hmWt v)
        (fun i => by change q.mem _ = _; rw [hqMem]; exact hmX i)
        (fun j => by change q.mem _ = _; rw [hqMem]; exact hmY j)
        (fun k => by change q.mem _ = _; rw [hqMem]; exact hmZ k))
  have hcopy : ∃ v, ExecWithin w
      (ram[ ⟪.op (.copy rOut (owfBank OneWeightFix.rOut))⟫;
            ⟪.op (.copy rWitX (owfBank OneWeightFix.rWitX))⟫;
            ⟪.op (.copy rWitZ (owfBank OneWeightFix.rWitZ))⟫ ] : Code .standard (totalRegs r))
      q2 v 3 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs →
        k ≠ rOut → k ≠ rWitX → k ≠ rWitZ → v.regs k = u.regs k) ∧
      v.regs rOut ≤ 1 ∧
      (v.regs rOut = 1 ↔ u.regs rOut = 1 ∨
        ∃ (i : Fin fVal) (j : Fin yLen) (k : Fin zLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      (mm.providesWitness = true → v.regs rOut = 1 →
        (u.regs rOut = 1 ∧ v.regs rWitX = u.regs rWitX ∧ v.regs rWitZ = u.regs rWitZ) ∨
        IsValidTargetXZ G wt' S (v.regs rWitX) (v.regs rWitZ)) ∧
      ∀ a < matBase, v.mem a = u.mem a := by
    refine WP.exists_execWithin ?_
    wram_exec []
    refine ⟨fun k hk hneOut hneWX hneWZ => ?_, by wram_simp; exact hq2OutLe, ?_, ?_,
      fun a ha => ?_⟩
    · simp only [Data.set_regs, Function.update_of_ne hneOut, Function.update_of_ne hneWX,
        Function.update_of_ne hneWZ]
      rw [hq2Frame k (caller_ne_owfBank k hk), hqFrame k hk]
    · wram_simp
      change (q2.comap owfBank).regs OneWeightFix.rOut = 1 ↔ _
      rw [hq2OutIff]
      change q.regs (owfBank OneWeightFix.rOut) = 1 ∨ _ ↔ _
      rw [h12]
    · wram_simp
      intro hprov h12'
      change (q2.comap owfBank).regs OneWeightFix.rOut = 1 at h12'
      have hres := hq2Wit hprov h12'
      change (q.regs (owfBank OneWeightFix.rOut) = 1 ∧
          q2.regs (owfBank OneWeightFix.rWitX) = q.regs (owfBank OneWeightFix.rWitX) ∧
          q2.regs (owfBank OneWeightFix.rWitZ) = q.regs (owfBank OneWeightFix.rWitZ)) ∨
        IsValidTargetXZ G wt' S (q2.regs (owfBank OneWeightFix.rWitX))
          (q2.regs (owfBank OneWeightFix.rWitZ)) at hres
      rw [h12, h13, h14] at hres
      exact hres
    · change q2.mem a = u.mem a
      have hmem : q2.mem a = q.mem a := hq2Mem a ha
      rw [hmem, hqMem]
  obtain ⟨v, ev, hvFrame, hvOutLe, hvOutIff, hvWit, hvMem⟩ := hcopy
  have hceilY : ceilDiv yLen fVal ≤ 2 := ceilDiv_le_two_of_le_two_mul hf hy_cap
  have htime : 15 +
      (ceilDiv yLen fVal * ceilDiv zLen fVal * (mm.time fVal + 26 * (fVal * fVal)) +
        12 * ceilDiv yLen fVal + 5) + 3 ≤
      2 * ceilDiv zLen fVal * (mm.time fVal + 26 * (fVal * fVal)) + 47 := by
    have hmul : ceilDiv yLen fVal * ceilDiv zLen fVal ≤ 2 * ceilDiv zLen fVal :=
      Nat.mul_le_mul_right _ hceilY
    have hmul2 := Nat.mul_le_mul_right (mm.time fVal + 26 * (fVal * fVal)) hmul
    omega
  unfold callOWF
  exact ⟨v, (eq.seq (eq2.seq ev)).mono htime, hvFrame, hvOutLe, hvOutIff, hvWit, hvMem⟩

/-- Helper 3: `decJLoop` decrements `rJP1` while `0 < rJP1` and
`S < wiVal + uniqW[jP1 - 1]` in `≤ 10 * (jP1_old - jP1_new) + 13` steps, leaving memory and all
registers outside `{rJP1, rTmp, rAddr, rVal, rK}` untouched. -/
theorem exec_decJLoop {r w d uniqWBase S wiVal maxW : ℕ}
    (u : Data (totalRegs r)) (uniqW : List ℕ)
    (hUW_len : uniqW.length = d)
    (hUW_holds : Block.HoldsList uniqWBase uniqW u.mem)
    (hUW_le : ∀ j (hj : j < d), uniqW[j]'(by rw [hUW_len]; exact hj) ≤ maxW)
    (hwi_le : wiVal ≤ 2 * maxW)
    (hfit_addr : Fits w (uniqWBase + d + 1)) (hfit_wt : Fits w (3 * maxW + 1))
    (hr0 : u.regs rZero = 0) (hr1 : u.regs rOne = 1) (hrUW : u.regs rUniqW = uniqWBase)
    (hrT : u.regs rTarget = S) (hrWi : u.regs rWi = wiVal)
    (hjP1_le : u.regs rJP1 ≤ d) :
    ∃ (v : Data (totalRegs r)) (jNew : ℕ) (_ : jNew ≤ u.regs rJP1),
      ExecWithin w decJLoop u v (10 * (u.regs rJP1 - jNew) + 13) ∧
      v.regs rJP1 = jNew ∧ v.mem = u.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
        v.regs k = u.regs k) ∧
      (∀ j (hj : j < d), jNew ≤ j → j < u.regs rJP1 →
        S < wiVal + uniqW[j]'(by rw [hUW_len]; exact hj)) ∧
      (∀ hj : 0 < jNew, wiVal + uniqW[jNew - 1]'(by rw [hUW_len]; omega) ≤ S) := by
  have hfit1 : Fits w 1 := hfit_addr.of_le (by omega)
  have hinit : ∃ u0, ExecWithin w (ram[ rK ← #1 ] : Code .standard (totalRegs r)) u u0 1 ∧
      u0.regs rK = 1 ∧ u0.regs rJP1 = u.regs rJP1 ∧ u0.mem = u.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rK → u0.regs k = u.regs k) := by
    refine WP.exists_execWithin ?_
    wram_exec [hfit1]
    exact ⟨by wram_simp, by wram_simp, rfl, fun k hk => by simp [Data.set_regs, hk]⟩
  obtain ⟨u0, eu0, hu0K, hu0JP, hu0Mem, hu0Reg⟩ := hinit
  have hloop : ∀ (jStart : ℕ) (p : Data (totalRegs r)),
      (_ : jStart ≤ d) → p.regs rJP1 = jStart → p.regs rK = 1 → p.mem = u.mem →
      (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
        p.regs k = u.regs k) →
      ∃ (v : Data (totalRegs r)) (jNew : ℕ) (_ : jNew ≤ jStart),
        ExecWithin w (.loop (.lt rZero rK) decJBody) p v (10 * (jStart - jNew) + 12) ∧
        v.regs rJP1 = jNew ∧ v.mem = u.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
          v.regs k = u.regs k) ∧
        (∀ j (hj : j < d), jNew ≤ j → j < jStart →
          S < wiVal + uniqW[j]'(by rw [hUW_len]; exact hj)) ∧
        (∀ hj : 0 < jNew, wiVal + uniqW[jNew - 1]'(by rw [hUW_len]; omega) ≤ S) := by
    intro jStart
    induction jStart with
    | zero =>
      intro p _ hpJP hpK hpMem hpReg
      have hp0 : p.regs rZero = 0 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hcond1 : (Cond.lt rZero rK).Holds p := by simp [Cond.holds_lt, hp0, hpK]
      have hbody : ∃ q, ExecWithin w decJBody p q 8 ∧ q.regs rK = 0 ∧ q.regs rJP1 = 0 ∧
          q.mem = u.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
            q.regs k = u.regs k) := by
        refine WP.exists_execWithin ?_
        unfold decJBody
        wram_exec [hp0, hpJP]
        exact ⟨by wram_simp, by wram_simp [hpJP], hpMem, fun k h1 h2 h3 h4 h5 => by
          simp only [Data.set_regs, Function.update_of_ne h5]; exact hpReg k h1 h2 h3 h4 h5⟩
      obtain ⟨q, eq, hqK, hqJP, hqMem, hqReg⟩ := hbody
      have hq0 : q.regs rZero = 0 := by
        rw [hqReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hcond2 : ¬(Cond.lt rZero rK).Holds q := by simp [Cond.holds_lt, hq0, hqK]
      exact ⟨q, 0, le_rfl, (ExecWithin.loop_iter hcond1 eq (ExecWithin.loop_exit hcond2)).mono
        (by omega), hqJP, hqMem, hqReg, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
        fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ j' ih =>
      intro p hjle hpJP hpK hpMem hpReg
      have hp0 : p.regs rZero = 0 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hp1 : p.regs rOne = 1 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr1]
      have hpUW : p.regs rUniqW = uniqWBase := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrUW]
      have hpT : p.regs rTarget = S := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrT]
      have hpWi : p.regs rWi = wiVal := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrWi]
      have hcond1 : (Cond.lt rZero rK).Holds p := by simp [Cond.holds_lt, hp0, hpK]
      have hfJ' : Fits w j' := hfit_addr.of_le (by omega)
      have hfAddr : Fits w (uniqWBase + j') := hfit_addr.of_le (by omega)
      have hread : p.mem (uniqWBase + j') = uniqW[j']'(by omega) := by
        rw [hpMem]; exact hUW_holds.get j' (by omega)
      have hfSum : Fits w (wiVal + uniqW[j']'(by omega)) :=
        hfit_wt.of_le (by have := hUW_le j' (by omega); omega)
      by_cases hgt : S < wiVal + uniqW[j']'(by omega)
      · have hbody : ∃ q, ExecWithin w decJBody p q 8 ∧ q.regs rK = 1 ∧ q.regs rJP1 = j' ∧
            q.mem = u.mem ∧
            (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
              q.regs k = u.regs k) := by
          refine WP.exists_execWithin ?_
          unfold decJBody
          wram_exec [hp0, hp1, hpJP, hpUW, hpWi, hpT, hread, hgt, hfJ', hfAddr, hfSum]
          exact ⟨by wram_simp [hpK], by wram_simp, hpMem, fun k h1 h2 h3 h4 h5 => by
            simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
              Function.update_of_ne h3, Function.update_of_ne h4]
            exact hpReg k h1 h2 h3 h4 h5⟩
        obtain ⟨q, eq, hqK, hqJP, hqMem, hqReg⟩ := hbody
        obtain ⟨v, jNew, hjNew_le, ev, hvJP, hvMem, hvReg, hvGt, hvStop⟩ :=
          ih q (by omega) hqJP hqK hqMem hqReg
        refine ⟨v, jNew, by omega, (ExecWithin.loop_iter hcond1 eq ev).mono (by omega),
          hvJP, hvMem, hvReg, fun j hj hlo hhi => ?_, hvStop⟩
        by_cases hjeq : j = j'
        · subst hjeq; exact hgt
        · exact hvGt j hj hlo (by omega)
      · have hbody : ∃ q, ExecWithin w decJBody p q 8 ∧ q.regs rK = 0 ∧ q.regs rJP1 = j' + 1 ∧
            q.mem = u.mem ∧
            (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rVal → k ≠ rK →
              q.regs k = u.regs k) := by
          refine WP.exists_execWithin ?_
          unfold decJBody
          wram_exec [hp0, hp1, hpJP, hpUW, hpWi, hpT, hread, hgt, hfJ', hfAddr, hfSum]
          exact ⟨by wram_simp, by wram_simp [hpJP], hpMem, fun k h1 h2 h3 h4 h5 => by
            simp only [Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h3,
              Function.update_of_ne h4, Function.update_of_ne h5]
            exact hpReg k h1 h2 h3 h4 h5⟩
        obtain ⟨q, eq, hqK, hqJP, hqMem, hqReg⟩ := hbody
        have hq0 : q.regs rZero = 0 := by
          rw [hqReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
        have hcond2 : ¬(Cond.lt rZero rK).Holds q := by simp [Cond.holds_lt, hq0, hqK]
        exact ⟨q, j' + 1, le_rfl,
          (ExecWithin.loop_iter hcond1 eq (ExecWithin.loop_exit hcond2)).mono (by omega), hqJP,
            hqMem, hqReg, fun _ _ hlo hhi => by omega,
          fun _ => by simpa only [Nat.add_sub_cancel] using Nat.le_of_not_lt hgt⟩
  obtain ⟨v, jNew, hjle, ev, hvJP, hvMem, hvReg, hvGt, hvStop⟩ :=
    hloop (u.regs rJP1) u0 hjP1_le hu0JP hu0K hu0Mem
      (fun k _ _ _ _ h5 => hu0Reg k h5)
  unfold decJLoop
  exact ⟨v, jNew, hjle, (eu0.seq ev).mono (by omega), hvJP, hvMem, hvReg, hvGt, hvStop⟩

/-- Helper 4: `matchZ` checks if `0 < rJP1` and `rWi + uniqW[rJP1 - 1] = S`, and if so copies
class `j = rJP1 - 1` into `zBuf[zLen .. zLen + freq[j])` and decrements `rJP1 ← j`. -/
theorem exec_matchZ {r w n d adjBase wtBase S permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase jP1 zLen wiVal maxW : ℕ}
    (u : Data (totalRegs r)) (wt' : Fin n → ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase u.mem)
    (hperm_lt : permBase + n ≤ zBufBase)
    (hUW_lt : uniqWBase + d ≤ zBufBase) (hFr_lt : freqBase + d ≤ zBufBase)
    (hSt_lt : startBase + d ≤ zBufBase)
    (hUW_le : ∀ j (hj : j < d), wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≤ maxW)
    (hwi_le : wiVal ≤ 2 * maxW)
    (hjP1_le : jP1 ≤ d)
    (hz_bound : zLen + posAt wg jP1 ≤ n)
    (hfit_addr : Fits w (zBufBase + n + 1))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hFix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (huJP : u.regs rJP1 = jP1) (huZL : u.regs rZLen = zLen) (huWi : u.regs rWi = wiVal) :
    ∃ (v : Data (totalRegs r)) (jNew addedZ : ℕ),
      jNew ≤ jP1 ∧ addedZ + posAt wg jNew ≤ posAt wg jP1 ∧
      ExecWithin w matchZ u v (7 * addedZ + 18) ∧
      v.regs rJP1 = jNew ∧ v.regs rZLen = zLen + addedZ ∧
      (∀ k : Fin (totalRegs r), k.val ≤ 22 ∨ k = rYLen → v.regs k = u.regs k) ∧
      Modifies (Block.mk (zBufBase + zLen) addedZ).footprint u.mem v.mem ∧
      (∀ t < addedZ, v.mem (zBufBase + zLen + t) < n) ∧
      (∀ (j : ℕ) (hj : j < d), j < jP1 → wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = S →
        (∀ hj0 : 0 < jP1, wiVal + wg.uniqW[jP1 - 1]'(by rw [wg.uniqW_len]; omega) ≤ S) →
        j = jP1 - 1 ∧ jNew = j ∧
        addedZ = wg.freq[j]'(by rw [wg.freq_len]; exact hj) ∧
        ∀ (off : ℕ), off < wg.freq[j]'(by rw [wg.freq_len]; exact hj) →
          v.mem (zBufBase + zLen + off) =
            u.mem (permBase + (wg.start[j]'(by rw [wg.start_len]; exact hj) + off))) ∧
      (∀ (j : ℕ) (hj : j < d), jNew ≤ j → j < jP1 →
        S ≤ wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)) := by
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  have huniq_match : ∀ (j : ℕ) (hj : j < d), j < jP1 →
      wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = S →
      (∀ hj0 : 0 < jP1, wiVal + wg.uniqW[jP1 - 1]'(by rw [wg.uniqW_len]; omega) ≤ S) →
      j = jP1 - 1 := by
    intro j hj hjlt hEq hStop
    by_contra hne
    have hlt : j < jP1 - 1 := by omega
    have hst := List.pairwise_iff_getElem.mp wg.uniqW_strict j (jP1 - 1)
      (by rw [wg.uniqW_len]; exact hj) (by rw [wg.uniqW_len]; omega) hlt
    have hle := hStop (by omega)
    omega
  by_cases hjpos : 0 < jP1
  · let j := jP1 - 1
    have hj_d : j < d := by omega
    have hfJ : Fits w j := hfit_addr.of_le (by omega)
    have hfUW : Fits w (uniqWBase + j) := hfit_addr.of_le (by
      have := wg.uniqW_len; omega)
    have hreadW : u.mem (uniqWBase + j) = wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d) :=
      wg.uniqW_holds.get j (by rw [wg.uniqW_len]; exact hj_d)
    have hfSum : Fits w (wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d)) :=
      hfit_wt.of_le (by have := hUW_le j hj_d; omega)
    have hchk : ∃ u1, ExecWithin w matchZCheck u u1 4 ∧
        u1.regs rTmp = j ∧ u1.regs rVal = wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d) ∧
        u1.mem = u.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rTmp → k ≠ rAddr → k ≠ rVal → u1.regs k = u.regs k) := by
      refine WP.exists_execWithin ?_
      unfold matchZCheck
      wram_exec [huJP, hFix.hr1, hFix.hrUW, huWi, hreadW, hfJ, hfUW, hfSum]
      exact ⟨by wram_simp [j], by wram_simp [j, hreadW], rfl, fun k h1 h2 h3 => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]⟩
    obtain ⟨u1, eu1, h1Tmp, h1Val, h1Mem, h1Reg⟩ := hchk
    have hcond0 : (Cond.lt rZero rJP1).Holds u := by simp [Cond.holds_lt, hFix.hr0, huJP, hjpos]
    by_cases hEq : wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj_d) = S
    · let fj := wg.freq[j]'(by rw [wg.freq_len]; exact hj_d)
      let stj := wg.start[j]'(by rw [wg.start_len]; exact hj_d)
      have hpos_step : posAt wg jP1 = stj + fj := by
        have hjp : jP1 = j + 1 := by omega
        rw [hjp, posAt_succ wg hj_d]
        unfold posAt; simp only [hj_d, ↓reduceDIte]; rfl
      have hpos_j : posAt wg j = stj := by unfold posAt; simp only [hj_d, ↓reduceDIte]; rfl
      have hst_fj_le : stj + fj ≤ n := wg.start_add_le j hj_d
      have h1St : u1.regs rStart = startBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrSt]
      have h1Perm : u1.regs rPerm = permBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrPerm]
      have h1ZB : u1.regs rZBuf = zBufBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrZB]
      have h1Fr : u1.regs rFreq = freqBase := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrFr]
      have h1ZL : u1.regs rZLen = zLen := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huZL]
      have h1One : u1.regs rOne = 1 := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hr1]
      have h1T : u1.regs rTarget = S := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrT]
      have hreadSt : u1.mem (startBase + j) = stj := by
        rw [h1Mem]; exact wg.start_holds.get j (by rw [wg.start_len]; exact hj_d)
      have hreadFr : u1.mem (freqBase + j) = fj := by
        rw [h1Mem]; exact wg.freq_holds.get j (by rw [wg.freq_len]; exact hj_d)
      have hfSt : Fits w (startBase + j) := hfit_addr.of_le (by omega)
      have hfSrc : Fits w (permBase + stj) := hfit_addr.of_le (by omega)
      have hfDst : Fits w (zBufBase + zLen) := hfit_addr.of_le (by omega)
      have hfFr : Fits w (freqBase + j) := hfit_addr.of_le (by omega)
      have hprep : ∃ u2, ExecWithin w matchZPrep u1 u2 6 ∧
          u2.regs rSrc = permBase + stj ∧ u2.regs rDst = zBufBase + zLen ∧
          u2.regs rCnt = fj ∧ u2.mem = u.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rVal → k ≠ rSrc → k ≠ rDst → k ≠ rCnt →
            u2.regs k = u1.regs k) := by
        refine WP.exists_execWithin ?_
        unfold matchZPrep
        wram_exec [h1St, h1Tmp, h1Perm, h1ZB, h1ZL, h1Fr, hreadSt, hreadFr,
          hfSt, hfSrc, hfDst, hfFr]
        exact ⟨by wram_simp, by wram_simp, by wram_simp, h1Mem, fun k h1 h2 h3 h4 h5 => by
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5]⟩
      obtain ⟨u2, eu2, h2Src, h2Dst, h2Cnt, h2Mem, h2Reg⟩ := hprep
      have h2One : u2.regs rOne = 1 := by
        rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1One]
      obtain ⟨u3, eu3, h3Reg, h3Copied, h3Mod⟩ := exec_copySlice u2 (by omega)
        (hfit_addr.of_le (by omega)) h2One h2Src h2Dst h2Cnt
      have h3ZL : u3.regs rZLen = zLen := by
        rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1ZL]
      have h3Cnt : u3.regs rCnt = fj := by
        rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Cnt]
      have h3Tmp : u3.regs rTmp = j := by
        rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1Tmp]
      have hfZL' : Fits w (zLen + fj) := hfit_addr.of_le (by omega)
      have hfin : ∃ v, ExecWithin w matchZFin u3 v 2 ∧
          v.regs rZLen = zLen + fj ∧ v.regs rJP1 = j ∧ v.mem = u3.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rZLen → k ≠ rJP1 → v.regs k = u3.regs k) := by
        refine WP.exists_execWithin ?_
        unfold matchZFin
        wram_exec [h3ZL, h3Cnt, h3Tmp, hfZL']
        exact ⟨by wram_simp, by wram_simp, rfl, fun k h1 h2 => by
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
      obtain ⟨v, ev, hvZL, hvJP, hvMem, hvReg⟩ := hfin
      have hcondEq : (Cond.eq rVal rTarget).Holds u1 := by simp [Cond.holds_eq, h1Val, h1T, hEq]
      have hcopy_exec : ExecWithin w matchZCopy u1 v (7 * fj + 11) := by
        unfold matchZCopy
        exact (eu2.seq (eu3.seq ev)).mono (by omega)
      have hbr2 : ExecWithin w
          (.branch (.eq rVal rTarget) matchZCopy (.op (.copy rAddr rAddr))) u1 v (7 * fj + 12) :=
        (ExecWithin.branch_pos hcondEq hcopy_exec).mono (by omega)
      have hbr1 : ExecWithin w matchZ u v (7 * fj + 18) := by
        unfold matchZ
        exact (ExecWithin.branch_pos hcond0 (eu1.seq hbr2)).mono (by omega)
      refine ⟨v, j, fj, by omega, by omega, hbr1, hvJP, hvZL, fun k hk => ?_,
        by rw [hvMem, ← h2Mem]; exact h3Mod, fun t ht => ?_, fun j' hj' hj'lt hEq' hStop => ?_,
        fun j' hj' hlo hhi => ?_⟩
      · have hneZL : k ≠ rZLen := by intro h; subst h; simp at hk
        have hneJP : k ≠ rJP1 := by intro h; subst h; simp at hk
        have hneA : k ≠ rAddr := by intro h; subst h; simp at hk
        have hneV : k ≠ rVal := by intro h; subst h; simp at hk
        have hneK : k ≠ rK := by intro h; subst h; simp at hk
        have hneSrc : k ≠ rSrc := by intro h; subst h; simp at hk
        have hneDst : k ≠ rDst := by intro h; subst h; simp at hk
        have hneCnt : k ≠ rCnt := by intro h; subst h; simp at hk
        have hneTmp : k ≠ rTmp := by intro h; subst h; simp at hk
        rw [hvReg k hneZL hneJP, h3Reg k hneA hneV hneK,
          h2Reg k hneA hneV hneSrc hneDst hneCnt, h1Reg k hneTmp hneA hneV]
      · rw [hvMem, h3Copied t ht, h2Mem, Nat.add_assoc]
        have hget := wg.perm_holds.get (stj + t) (by omega)
        rw [hget]
        exact hperm_bound _ (List.getElem_mem _)
      · have hj'eq : j' = j := huniq_match j' hj' hj'lt hEq' hStop
        subst hj'eq
        refine ⟨rfl, rfl, rfl, fun off hoff => ?_⟩
        rw [hvMem, h3Copied off hoff, h2Mem, Nat.add_assoc]
      · have hj'eq : j' = j := by omega
        subst hj'eq; omega
    · have h1T : u1.regs rTarget = S := by
        rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hFix.hrT]
      have hcondNe : ¬(Cond.eq rVal rTarget).Holds u1 := by simp [Cond.holds_eq, h1Val, h1T, hEq]
      have hnop : ∃ v,
          ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) u1 v 1 ∧
          v.mem = u.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rAddr → v.regs k = u1.regs k) := by
        refine WP.exists_execWithin ?_
        wram_exec []
        exact ⟨h1Mem, fun k hk => by simp [Data.set_regs, hk]⟩
      obtain ⟨v, ev, hvMem, hvReg⟩ := hnop
      have hbr2 : ExecWithin w
          (.branch (.eq rVal rTarget) matchZCopy (.op (.copy rAddr rAddr))) u1 v 3 :=
        (ExecWithin.branch_neg hcondNe ev).mono (by omega)
      have hbr1 : ExecWithin w matchZ u v 18 := by
        unfold matchZ
        exact (ExecWithin.branch_pos hcond0 (eu1.seq hbr2)).mono (by omega)
      refine ⟨v, jP1, 0, le_rfl, by omega, hbr1,
        by rw [hvReg _ (by simp [Fin.ext_iff]),
          h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huJP],
        by rw [hvReg _ (by simp [Fin.ext_iff]),
          h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huZL,
          Nat.add_zero],
        fun k hk => ?_, hvMem ▸ Modifies.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
        fun j' hj' hj'lt hEq' hStop => ?_, fun _ _ hlo hhi => by omega⟩
      · have hneA : k ≠ rAddr := by intro h; subst h; simp at hk
        have hneTmp : k ≠ rTmp := by intro h; subst h; simp at hk
        have hneV : k ≠ rVal := by intro h; subst h; simp at hk
        rw [hvReg k hneA, h1Reg k hneTmp hneA hneV]
      · have hj'eq : j' = j := huniq_match j' hj' hj'lt hEq' hStop
        subst hj'eq; exact absurd hEq' hEq
  · have hjp0 : jP1 = 0 := by omega
    have hcond0 : ¬(Cond.lt rZero rJP1).Holds u := by simp [Cond.holds_lt, hFix.hr0, huJP, hjp0]
    have hnop : ∃ v,
        ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) u v 1 ∧
        v.mem = u.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rAddr → v.regs k = u.regs k) := by
      refine WP.exists_execWithin ?_
      wram_exec []
      exact ⟨rfl, fun k hk => by simp [Data.set_regs, hk]⟩
    obtain ⟨v, ev, hvMem, hvReg⟩ := hnop
    have hbr1 : ExecWithin w matchZ u v 18 := by
      unfold matchZ
      exact (ExecWithin.branch_neg hcond0 ev).mono (by omega)
    refine ⟨v, 0, 0, by omega, by simp [hjp0, posAt_zero], hbr1,
      by rw [hvReg _ (by simp [Fin.ext_iff]), huJP, hjp0], by rw [hvReg _ (by simp [Fin.ext_iff]),
        huZL, Nat.add_zero],
      fun k hk => hvReg k (by intro h; subst h; simp at hk),
      hvMem ▸ Modifies.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ hlt => by omega, fun _ _ _ hhi => by omega⟩

end ProcessWeight

end Papers.arxiv_2605_08588
