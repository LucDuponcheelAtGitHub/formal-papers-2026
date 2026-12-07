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

public import Papers.arxiv_2605_08588.WordRAM.RealBlock
public import Papers.arxiv_2605_08588.WordRAM.RealGroup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Per-Weight Subroutines (`RealProcessSub`)

Defines `HasZeroAtWeight`, `realPosAt`, and the `Algebraic.real` register layout, code blocks,
and certified subroutine execution theorems (`exec_copySlice`, `exec_callOWF`, `exec_decJLoop`,
`exec_matchZ`) used by `Papers.arxiv_2605_08588.WordRAM.RealProcess` for **Section 4 — Real
Weights** (`main.tex:495-499`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM

/-- A zero-sum triangle anchored at a vertex of weight `wVal` whose two other vertices have weight
frequencies at most `fVal`. -/
@[expose] def HasZeroAtWeight {n : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (wVal : ℝ) (fVal : ℕ) : Prop :=
  ∃ x y z : Fin n,
    G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
    wt x = wVal ∧ weightFreq wt (wt y) ≤ fVal ∧ weightFreq wt (wt z) ≤ fVal ∧
    wt x + wt y + wt z = 0

/-- Cumulative vertex count before class `k` in `RealWeightGroups`: `wg.start[k]` for `k < d`,
and `n` for `d ≤ k`. -/
@[expose] def realPosAt {n d : ℕ} {wt : Fin n → ℝ} {pb ub fb sb : ℕ}
    {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) (k : ℕ) : ℕ :=
  if hk : k < d then wg.start[k]'(by rw [wg.start_len]; exact hk) else n

theorem realPosAt_zero {n d : ℕ} {wt : Fin n → ℝ} {pb ub fb sb : ℕ}
    {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) : realPosAt wg 0 = 0 := by
  unfold realPosAt
  simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one wg.hd_pos, ↓reduceDIte]
  exact wg.start_zero

theorem realPosAt_d {n d : ℕ} {wt : Fin n → ℝ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) : realPosAt wg d = n :=
  (dite_eq_right (lt_irrefl d) :
    (if hk : d < d then wg.start[d]'(by rw [wg.start_len]; exact hk) else n) = n)

theorem realPosAt_succ {n d : ℕ} {wt : Fin n → ℝ} {pb ub fb sb : ℕ}
    {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) {k : ℕ} (hk : k < d) :
    realPosAt wg (k + 1) =
      realPosAt wg k + wg.freq[k]'(by rw [wg.freq_len]; exact hk) := by
  unfold realPosAt
  simp only [hk, ↓reduceDIte]
  by_cases hk1 : k + 1 < d
  · simp only [hk1, ↓reduceDIte]
    exact wg.start_step k hk1
  · have hkd : k = d - 1 := by omega
    simp only [hk1, ↓reduceDIte]
    subst hkd
    exact wg.end_eq.symm

theorem realPosAt_le_succ {n d : ℕ} {wt : Fin n → ℝ} {pb ub fb sb : ℕ}
    {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) (k : ℕ) :
    realPosAt wg k ≤ realPosAt wg (k + 1) := by
  by_cases hk : k < d
  · rw [realPosAt_succ wg hk]; omega
  · unfold realPosAt
    have hk1 : ¬(k + 1 < d) := by omega
    simp only [hk, hk1, ↓reduceDIte, le_refl]

theorem realPosAt_le_n {n d : ℕ} {wt : Fin n → ℝ} {pb ub fb sb : ℕ}
    {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) (k : ℕ) :
    realPosAt wg k ≤ n := by
  unfold realPosAt
  split_ifs with hk
  · have := wg.start_add_le k hk; omega
  · exact le_rfl

/-- Sum of all frequencies `freq[0..d)` in `RealWeightGroups` equals `n`. -/
theorem RealWeightGroups.sum_freq {n d : ℕ} {wt : Fin n → ℝ} {pb ub fb sb : ℕ}
    {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) :
    (Finset.range d).sum
      (fun i => if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) = n := by
  have hpart : ∀ k ≤ d,
      (Finset.range k).sum
        (fun i => if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) =
        realPosAt wg k := by
    intro k
    induction k with
    | zero => intro _; simp [realPosAt_zero]
    | succ k' ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega), realPosAt_succ wg (by omega)]
      simp only [show k' < d by omega, ↓reduceDIte]
  simpa only [realPosAt_d] using hpart d le_rfl

theorem realPosAt_congr {n d : ℕ} {wt : Fin n → ℝ} {pB uB fB sB : ℕ}
    {m1 m2 : ℕ → ℕ ⊕ ℝ}
    (w1 : RealWeightGroups n d wt pB uB fB sB m1)
    (w2 : RealWeightGroups n d wt pB uB fB sB m2)
    (hstart : w1.start = w2.start) (j : ℕ) : realPosAt w1 j = realPosAt w2 j := by
  unfold realPosAt; split_ifs <;> simp [hstart]

/-- Existence of a zero-weight triangle in `(G, wt)` is equivalent to existence of a weight class
`r < d` in `RealWeightGroups` with `HasZeroAtWeight G wt (uniqW[r]) (freq[r])`. -/
theorem hasZeroTriangle_iff_exists_hasZeroAtWeight {n d : ℕ} (G : SimpleGraph (Fin n))
    (wt : Fin n → ℝ) {pb ub fb sb : ℕ} {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) :
    HasZeroTriangle G wt ↔
      ∃ (r : ℕ) (hr : r < d),
        HasZeroAtWeight G wt
          (wg.uniqW[r]'(by rw [wg.uniqW_len]; exact hr))
          (wg.freq[r]'(by rw [wg.freq_len]; exact hr)) := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, hsum⟩
    have hmax :
        ∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
          wt a + wt b + wt c = 0 ∧
          weightFreq wt (wt b) ≤ weightFreq wt (wt a) ∧
          weightFreq wt (wt c) ≤ weightFreq wt (wt a) := by
      rcases le_total (weightFreq wt (wt x)) (weightFreq wt (wt y)) with hxyf | hyxf
      · rcases le_total (weightFreq wt (wt y)) (weightFreq wt (wt z)) with hyzf | hzyf
        · exact ⟨z, x, y, hxz.symm, hxy, hyz.symm, by linarith, hxyf.trans hyzf, hyzf⟩
        · exact ⟨y, x, z, hxy.symm, hxz, hyz, by linarith, hxyf, hzyf⟩
      · rcases le_total (weightFreq wt (wt x)) (weightFreq wt (wt z)) with hxzf | hzxf
        · exact ⟨z, x, y, hxz.symm, hxy, hyz.symm, by linarith, hxzf, hyxf.trans hxzf⟩
        · exact ⟨x, y, z, hxy, hyz, hxz, hsum, hyxf, hzxf⟩
    rcases hmax with ⟨a, b, c, hab, hbc, hac, hsum', hfb, hfc⟩
    obtain ⟨r, hr, _, _, _, hrw⟩ := wg.exists_pos_of_vertex a
    refine ⟨r, hr, a, b, c, hab, hbc, hac, hrw, ?_, ?_, hsum'⟩
    · rw [wg.freq_eq_weightFreq r hr, ← hrw]; exact hfb
    · rw [wg.freq_eq_weightFreq r hr, ← hrw]; exact hfc
  · rintro ⟨_, _, x, y, z, hxy, hyz, hxz, _, _, _, hsum⟩
    exact ⟨x, y, z, hxy, hyz, hxz, hsum⟩

namespace RealProcess

/-- Number of caller registers (`0..33`); `owfBank` occupies `34..`. -/
abbrev callerRegs : ℕ := 34
/-- Total register count `callerRegs + RealOneWeightFix.totalRegs r`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + RealOneWeightFix.totalRegs r

theorem callerRegs_eq : callerRegs = 34 := rfl
theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + RealOneWeightFix.totalRegs r := rfl

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `3`: number of distinct weight classes `d`. -/
abbrev rD {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `4`: base address of sorted permutation `perm`. -/
abbrev rPerm {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `5`: base address of distinct weights `uniqW`. -/
abbrev rUniqW {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `6`: base address of frequencies `freq`. -/
abbrev rFreq {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `7`: base address of slice offsets `start`. -/
abbrev rStart {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `8`: base address of scratch buffer `yBuf`. -/
abbrev rYBuf {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `9`: base address of scratch buffer `zBuf`. -/
abbrev rZBuf {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `10`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `11`: weight-class index `rIdx < d`. -/
abbrev rR {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `12`: sticky Boolean output flag `rOut`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩

/-- Constant register `13`: word `0`. -/
abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
/-- Constant register `14`: word `1`. -/
abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
/-- Constant register `15`: real `0`. -/
abbrev rZeroR {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
/-- Cached weight value `.inr wVal` (`uniqW[rIdx]`). -/
abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
/-- Cached frequency `fVal = freq[rIdx]`. -/
abbrev rF {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
/-- Cached greedy-pack capacity `2 * fVal`. -/
abbrev rTwoF {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
/-- Cached `X` slice base `permBase + start[rIdx]`. -/
abbrev rXBase {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩

/-- Outer scan index `i` over `0..d`. -/
abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩
/-- Decreasing two-pointer index `j + 1` over `d..0`. -/
abbrev rJP1 {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩
/-- Current accumulated length of `yBuf`. -/
abbrev rYLen {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs callerRegs; omega⟩
/-- Current accumulated length of `zBuf`. -/
abbrev rZLen {r : ℕ} : Fin (totalRegs r) := ⟨23, by unfold totalRegs callerRegs; omega⟩
/-- Scratch memory address register. -/
abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨24, by unfold totalRegs callerRegs; omega⟩
/-- Scratch word value register. -/
abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨25, by unfold totalRegs callerRegs; omega⟩
/-- Scratch temporary word register. -/
abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨26, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy source base address. -/
abbrev rSrc {r : ℕ} : Fin (totalRegs r) := ⟨27, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy destination base address. -/
abbrev rDst {r : ℕ} : Fin (totalRegs r) := ⟨28, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy length / current class frequency `freq[i]`. -/
abbrev rCnt {r : ℕ} : Fin (totalRegs r) := ⟨29, by unfold totalRegs callerRegs; omega⟩
/-- Scratch copy / loop counter register. -/
abbrev rK {r : ℕ} : Fin (totalRegs r) := ⟨30, by unfold totalRegs callerRegs; omega⟩
/-- Scratch real sum `.inr (wVal + uniqW[i])`. -/
abbrev rWi {r : ℕ} : Fin (totalRegs r) := ⟨31, by unfold totalRegs callerRegs; omega⟩
/-- Scratch real value `.inr (uniqW[j])`. -/
abbrev rWj {r : ℕ} : Fin (totalRegs r) := ⟨32, by unfold totalRegs callerRegs; omega⟩
/-- Scratch real sum `.inr (wVal + uniqW[i] + uniqW[j])`. -/
abbrev rSum {r : ℕ} : Fin (totalRegs r) := ⟨33, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `RealOneWeightFix.code mm`. -/
abbrev owfBank {r : ℕ} (k : Fin (RealOneWeightFix.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem owfBank_injective {r : ℕ} : Function.Injective (owfBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [owfBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_owfBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (RealOneWeightFix.totalRegs r)) : owfBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [owfBank] at hv; omega

/-- Loop body copying one word from `rSrc + rK` to `rDst + rK`. -/
@[expose] def copyBody {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wAdd rAddr rSrc rK))
  (.seq (.op (.load rVal rAddr))
  (.seq (.op (RealOp.wAdd rAddr rDst rK))
  (.seq (.op (.store rAddr rVal))
        (.op (RealOp.wAdd rK rK rOne)))))

/-- Copies `rCnt` words from `[rSrc, rSrc + rCnt)` to `[rDst, rDst + rCnt)`. -/
@[expose] def copySlice {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wConst rK 0))
       (.loop (RealCond.wLt rK rCnt) copyBody)

/-- Copies caller arguments into the disjoint `owfBank` register bank. -/
@[expose] def prepOWF {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (.copy (owfBank RealOneWeightFix.rN) rN))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rAdj) rAdj))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rWt) rWt))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rW) rW))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rS) rF))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rX) rXBase))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rYBase) rYBuf))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rYLen) rYLen))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rZBase) rZBuf))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rZLen) rZLen))
  (.seq (.op (.copy (owfBank RealOneWeightFix.rMat) rMat))
        (.op (.copy (owfBank RealOneWeightFix.rOut) rOut))))))))))))

/-- Prepares arguments and invokes `RealOneWeightFix.code mm` on `(X, yBuf, zBuf)`. -/
@[expose] def callOWF {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq prepOWF
  (.seq ((RealOneWeightFix.code mm).rename owfBank)
        (.op (.copy rOut (owfBank RealOneWeightFix.rOut))))

/-- One step of the two-pointer decrement loop for `rJP1`. -/
@[expose] def decJBody {r : ℕ} : RealCode (totalRegs r) :=
  .branch (RealCond.wLt rZero rJP1)
    (.seq (.op (RealOp.wSub rTmp rJP1 rOne))
    (.seq (.op (RealOp.wAdd rAddr rUniqW rTmp))
    (.seq (.op (.load rWj rAddr))
    (.seq (.op (RealOp.rAdd rSum rWi rWj))
    (.branch (RealCond.rLt rZeroR rSum)
      (.op (.copy rJP1 rTmp))
      (.op (RealOp.wConst rK 0)))))))
    (.op (RealOp.wConst rK 0))

/-- Decrements two-pointer `rJP1` while `0 < rJP1` and `0 < rWi + uniqW[rJP1 - 1]`. -/
@[expose] def decJLoop {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wConst rK 1))
       (.loop (RealCond.wLt rZero rK) decJBody)

/-- Sets source, destination, and length to copy matching `Z`-class `rTmp`. -/
@[expose] def matchZPrep {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wAdd rAddr rStart rTmp))
  (.seq (.op (.load rVal rAddr))
  (.seq (.op (RealOp.wAdd rSrc rPerm rVal))
  (.seq (.op (RealOp.wAdd rDst rZBuf rZLen))
  (.seq (.op (RealOp.wAdd rAddr rFreq rTmp))
        (.op (.load rCnt rAddr))))))

/-- Advances `rZLen` and updates `rJP1` after copying a matching `Z`-class. -/
@[expose] def matchZFin {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wAdd rZLen rZLen rCnt))
       (.op (.copy rJP1 rTmp))

/-- Copies matching `Z`-class `rTmp` into `zBuf` and updates `rZLen` and `rJP1`. -/
@[expose] def matchZCopy {r : ℕ} : RealCode (totalRegs r) :=
  .seq matchZPrep
  (.seq copySlice
        matchZFin)

/-- Loads `uniqW[rJP1 - 1]` and computes `rSum = rWi + uniqW[rJP1 - 1]`. -/
@[expose] def matchZCheck {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wSub rTmp rJP1 rOne))
  (.seq (.op (RealOp.wAdd rAddr rUniqW rTmp))
  (.seq (.op (.load rWj rAddr))
        (.op (RealOp.rAdd rSum rWi rWj))))

/-- Appends the matching `Z`-class at `rJP1 - 1` into `zBuf` if `rWi + uniqW[rJP1 - 1] = 0`. -/
@[expose] def matchZ {r : ℕ} : RealCode (totalRegs r) :=
  .branch (RealCond.wLt rZero rJP1)
    (.seq matchZCheck
      (.branch (RealCond.rEq rSum rZeroR)
        matchZCopy
        (.op (.copy rZero rZero))))
    (.op (.copy rZero rZero))

/-- Resets `rYLen` and `rZLen` to `0` after flushing a packed greedy part. -/
@[expose] def flushReset {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wConst rYLen 0))
       (.op (RealOp.wConst rZLen 0))

/-- Flushes `(yBuf, zBuf)` via `callOWF mm` and resets lengths if `rYLen + rCnt > 2 * f`. -/
@[expose] def flushIfFull {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wAdd rTmp rYLen rCnt))
  (.branch (RealCond.wLt rTwoF rTmp)
    (.seq (callOWF mm) flushReset)
    (.op (.copy rZero rZero)))

/-- Prepares source and destination pointers to append weight class `i` into `yBuf`. -/
@[expose] def copyYPrep {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wAdd rAddr rStart rI))
  (.seq (.op (.load rVal rAddr))
  (.seq (.op (RealOp.wAdd rSrc rPerm rVal))
        (.op (RealOp.wAdd rDst rYBuf rYLen))))

/-- Advances `rYLen` by `rCnt` and computes `rWi = w + uniqW[i]`. -/
@[expose] def copyYAndWi {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wAdd rYLen rYLen rCnt))
  (.seq (.op (RealOp.wAdd rAddr rUniqW rI))
  (.seq (.op (.load rWj rAddr))
        (.op (RealOp.rAdd rWi rW rWj))))

/-- Packs class `i` into `yBuf` (flushing first if full) and appends its matched `Z`-class. -/
@[expose] def packAndMatch {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq (flushIfFull mm)
  (.seq copyYPrep
  (.seq copySlice
  (.seq copyYAndWi
  (.seq decJLoop
        matchZ))))

/-- Loads `rCnt = freq[rI]`. -/
@[expose] def loadCnt {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wAdd rAddr rFreq rI))
       (.op (.load rCnt rAddr))

/-- Body of the outer scan loop `i = 0 .. d - 1`: skips heavy classes `freq[i] > f`. -/
@[expose] def iBody {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq loadCnt
  (.seq (.branch (RealCond.wLt rF rCnt)
          (.op (.copy rZero rZero))
          (packAndMatch mm))
        (.op (RealOp.wAdd rI rI rOne)))

/-- Initializes constants, weight `w`, frequency `f`, `2 * f`, `xBase`, and cursors. -/
@[expose] def setup {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wConst rZero 0))
  (.seq (.op (RealOp.wConst rOne 1))
  (.seq (.op (RealOp.rZeroConst rZeroR))
  (.seq (.op (RealOp.wAdd rAddr rUniqW rR))
  (.seq (.op (.load rW rAddr))
  (.seq (.op (RealOp.wAdd rAddr rFreq rR))
  (.seq (.op (.load rF rAddr))
  (.seq (.op (RealOp.wAdd rTwoF rF rF))
  (.seq (.op (RealOp.wAdd rAddr rStart rR))
  (.seq (.op (.load rVal rAddr))
  (.seq (.op (RealOp.wAdd rXBase rPerm rVal))
  (.seq (.op (RealOp.wConst rI 0))
  (.seq (.op (.copy rJP1 rD))
  (.seq (.op (RealOp.wConst rYLen 0))
        (.op (RealOp.wConst rZLen 0)))))))))))))))

/-- Flushes the final non-empty packed part `(yBuf, zBuf)` after the `i`-loop finishes. -/
@[expose] def finalFlush {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .branch (RealCond.wLt rZero rYLen)
    (callOWF mm)
    (.op (.copy rZero rZero))

/-- Full `Algebraic.real` per-weight streaming two-pointer greedy-partition routine calling `mm`. -/
@[expose] def code {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq setup
  (.seq (.loop (RealCond.wLt rI rD) (iBody mm))
        (finalFlush mm))

theorem code_size {r : ℕ} (mm : RealMMCallee r) :
    (code mm).size = 414 + 2 * mm.code.size := by
  simp only [code, setup, finalFlush, iBody, loadCnt, packAndMatch, flushIfFull, flushReset,
    copyYPrep, copySlice, copyBody, copyYAndWi, decJLoop, decJBody, matchZ, matchZPrep,
    matchZCheck, matchZCopy, matchZFin, callOWF, prepOWF, RealOneWeightFix.code_size,
    RealCode.size_op, RealCode.size_seq, RealCode.size_branch, RealCode.size_loop,
    RealCode.size_rename]
  omega

theorem flushIfFull_eq {r : ℕ} (mm : RealMMCallee r) :
    flushIfFull mm =
      .seq (.op (RealOp.wAdd rTmp rYLen rCnt))
      (.branch (RealCond.wLt rTwoF rTmp)
        (.seq (callOWF mm) flushReset)
        (.op (.copy rZero rZero))) := rfl

theorem packAndMatch_eq {r : ℕ} (mm : RealMMCallee r) :
    packAndMatch mm =
      .seq (flushIfFull mm)
      (.seq copyYPrep
      (.seq copySlice
      (.seq copyYAndWi
      (.seq decJLoop
            matchZ)))) := rfl

theorem iBody_eq {r : ℕ} (mm : RealMMCallee r) :
    iBody mm =
      .seq loadCnt
      (.seq (.branch (RealCond.wLt rF rCnt)
              (.op (.copy rZero rZero))
              (packAndMatch mm))
            (.op (RealOp.wAdd rI rI rOne))) := rfl

theorem setup_eq {r : ℕ} :
    (setup : RealCode (totalRegs r)) =
      .seq (.op (RealOp.wConst rZero 0))
      (.seq (.op (RealOp.wConst rOne 1))
      (.seq (.op (RealOp.rZeroConst rZeroR))
      (.seq (.op (RealOp.wAdd rAddr rUniqW rR))
      (.seq (.op (.load rW rAddr))
      (.seq (.op (RealOp.wAdd rAddr rFreq rR))
      (.seq (.op (.load rF rAddr))
      (.seq (.op (RealOp.wAdd rTwoF rF rF))
      (.seq (.op (RealOp.wAdd rAddr rStart rR))
      (.seq (.op (.load rVal rAddr))
      (.seq (.op (RealOp.wAdd rXBase rPerm rVal))
      (.seq (.op (RealOp.wConst rI 0))
      (.seq (.op (.copy rJP1 rD))
      (.seq (.op (RealOp.wConst rYLen 0))
            (.op (RealOp.wConst rZLen 0))))))))))))))) := rfl

theorem finalFlush_eq {r : ℕ} (mm : RealMMCallee r) :
    finalFlush mm =
      .branch (RealCond.wLt rZero rYLen)
        (callOWF mm)
        (.op (.copy rZero rZero)) := rfl

theorem code_eq {r : ℕ} (mm : RealMMCallee r) :
    code mm =
      .seq setup
      (.seq (.loop (RealCond.wLt rI rD) (iBody mm))
            (finalFlush mm)) := rfl

/-- Read-only protocol registers preserved throughout `RealProcess.code`. -/
structure FixedRegs {r : ℕ}
    (n adjBase wtBase d permBase uniqWBase freqBase startBase yBufBase zBufBase matBase
      rIdx : ℕ) (wVal : ℝ) (fVal xBase : ℕ)
    (u : RealData (totalRegs r)) : Prop where
  hrN : u.regs rN = .inl n
  hrAdj : u.regs rAdj = .inl adjBase
  hrWt : u.regs rWt = .inl wtBase
  hrD : u.regs rD = .inl d
  hrPerm : u.regs rPerm = .inl permBase
  hrUW : u.regs rUniqW = .inl uniqWBase
  hrFr : u.regs rFreq = .inl freqBase
  hrSt : u.regs rStart = .inl startBase
  hrYB : u.regs rYBuf = .inl yBufBase
  hrZB : u.regs rZBuf = .inl zBufBase
  hrMat : u.regs rMat = .inl matBase
  hrR : u.regs rR = .inl rIdx
  hr0 : u.regs rZero = .inl 0
  hr1 : u.regs rOne = .inl 1
  hr0R : u.regs rZeroR = .inr 0
  hrW : u.regs rW = .inr wVal
  hrF : u.regs rF = .inl fVal
  hr2F : u.regs rTwoF = .inl (fVal + fVal)
  hrX : u.regs rXBase = .inl xBase

theorem FixedRegs.of_agree {r n adjBase wtBase d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx : ℕ} {wVal : ℝ} {fVal xBase : ℕ}
    {u v : RealData (totalRegs r)}
    (h : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (hag : ∀ k : Fin (totalRegs r),
      (k.val ≤ 11 ∨ (13 ≤ k.val ∧ k.val ≤ 19)) → v.regs k = u.regs k) :
    FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase v where
  hrN := by rw [hag _ (by simp)]; exact h.hrN
  hrAdj := by rw [hag _ (by simp)]; exact h.hrAdj
  hrWt := by rw [hag _ (by simp)]; exact h.hrWt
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
  hr0R := by rw [hag _ (by simp)]; exact h.hr0R
  hrW := by rw [hag _ (by simp)]; exact h.hrW
  hrF := by rw [hag _ (by simp)]; exact h.hrF
  hr2F := by rw [hag _ (by simp)]; exact h.hr2F
  hrX := by rw [hag _ (by simp)]; exact h.hrX

/-- Helper 1: `copySlice` copies `cnt` word entries from `[src, src + cnt)` to `[dst, dst + cnt)`
in `7 * cnt + 3` steps, modifying ONLY `[dst, dst + cnt)` and preserving all registers except
`rAddr`, `rVal`, `rK`. -/
theorem exec_copySlice {r w src dst cnt : ℕ} (u : RealData (totalRegs r))
    (hdisj : src + cnt ≤ dst)
    (hfit : dst + cnt + 1 < 2 ^ w)
    (hsrc_adm : ∀ t < cnt, ∃ v : ℕ, u.mem (src + t) = .inl v ∧ v < 2 ^ w)
    (hr1 : u.regs rOne = .inl 1) (hrSrc : u.regs rSrc = .inl src)
    (hrDst : u.regs rDst = .inl dst) (hrCnt : u.regs rCnt = .inl cnt) :
    ∃ v : RealData (totalRegs r),
      RealExecWithin w copySlice u v (7 * cnt + 3) ∧
      (∀ k : Fin (totalRegs r),
        k ≠ rAddr → k ≠ rVal → k ≠ rK → v.regs k = u.regs k) ∧
      (∀ t < cnt, v.mem (dst + t) = u.mem (src + t)) ∧
      (∀ a, a < dst ∨ dst + cnt ≤ a → v.mem a = u.mem a) := by
  have h1f : 1 < 2 ^ w := by omega
  have hcntf : cnt < 2 ^ w := by omega
  have hsrcf : src < 2 ^ w := by omega
  have hdstf : dst < 2 ^ w := by omega
  let Inv (kVal : ℕ) (p : RealData (totalRegs r)) : Prop :=
    p.regs rK = .inl kVal ∧ kVal < 2 ^ w ∧
    (∀ j : Fin (totalRegs r), j ≠ rAddr → j ≠ rVal → j ≠ rK → p.regs j = u.regs j) ∧
    (∀ t < kVal, p.mem (dst + t) = u.mem (src + t)) ∧
    (∀ a, a < dst ∨ dst + cnt ≤ a → p.mem a = u.mem a)
  have hstep : ∀ (kVal : ℕ) (p : RealData (totalRegs r)), Inv kVal p → kVal < cnt →
      ∃ q, RealExecWithin w copyBody p q 5 ∧ Inv (kVal + 1) q := by
    intro kVal p ⟨hpK, _, hreg, hcopied, hpres⟩ hk_lt
    have hk_f : kVal < 2 ^ w := by omega
    have hsk_f : src + kVal < 2 ^ w := by omega
    have hdk_f : dst + kVal < 2 ^ w := by omega
    have hk1_f : kVal + 1 < 2 ^ w := by omega
    have hp1 : p.regs rOne = .inl 1 := by
      rw [hreg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr1]
    have hpSrc : p.regs rSrc = .inl src := by
      rw [hreg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrSrc]
    have hpDst : p.regs rDst = .inl dst := by
      rw [hreg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrDst]
    obtain ⟨val, hval_eq, hval_f⟩ := hsrc_adm kVal hk_lt
    have hread : p.mem (src + kVal) = .inl val := by
      rw [hpres _ (Or.inl (by omega)), hval_eq]
    have s1 := RealExecWithin.wAdd (w := w) p rAddr rSrc rK hpSrc hpK hsrcf hk_f hsk_f
    let p1 := p.set rAddr (.inl (src + kVal))
    have s2 := RealExecWithin.load (w := w) p1 rVal rAddr
      (by dsimp only [p1]; rw [real_set_eq]) hsk_f
      (by change Algebraic.admissible w (p.mem (src + kVal)) = true
          rw [hread]; simp [Algebraic.admissible, hval_f])
    let p2 := p1.set rVal (.inl val)
    have hm1 : p1.mem (src + kVal) = .inl val := hread
    have s2' : RealExecWithin w (.op (.load rVal rAddr)) p1 p2 1 := by
      simpa only [p2, hm1] using s2
    have h2Dst : p2.regs rDst = .inl dst := by
      dsimp only [p2, p1]; rw [real_set_ne, real_set_ne, hpDst]
    have h2K : p2.regs rK = .inl kVal := by
      dsimp only [p2, p1]; rw [real_set_ne, real_set_ne, hpK]
    have s3 := RealExecWithin.wAdd (w := w) p2 rAddr rDst rK h2Dst h2K hdstf hk_f hdk_f
    let p3 := p2.set rAddr (.inl (dst + kVal))
    have h3Val : p3.regs rVal = .inl val := by
      dsimp only [p3, p2]; rw [real_set_ne, real_set_eq]
    have s4 := RealExecWithin.store (w := w) p3 rAddr rVal
      (by dsimp only [p3]; rw [real_set_eq]) hdk_f
      (by rw [h3Val]; simp [Algebraic.admissible, hval_f])
    let p4 := p3.write (dst + kVal) (.inl val)
    have h4K : p4.regs rK = .inl kVal := by
      change p3.regs rK = _; dsimp only [p3, p2, p1]
      rw [real_set_ne, real_set_ne, real_set_ne, hpK]
    have h4One : p4.regs rOne = .inl 1 := by
      change p3.regs rOne = _; dsimp only [p3, p2, p1]
      rw [real_set_ne, real_set_ne, real_set_ne, hp1]
    have s5 := RealExecWithin.wAdd (w := w) p4 rK rK rOne h4K h4One hk_f h1f hk1_f
    let q := p4.set rK (.inl (kVal + 1))
    have s4' : RealExecWithin w (.op (.store rAddr rVal)) p3 p4 1 := by
      simpa only [p4, h3Val] using s4
    refine ⟨q, s1.seq (s2'.seq (s3.seq (s4'.seq s5))),
      ⟨by dsimp only [q]; rw [real_set_eq], hk1_f, ?_, ?_, ?_⟩⟩
    · intro j hj1 hj2 hj3
      dsimp only [q]; rw [real_set_ne _ _ hj3]
      change p3.regs j = u.regs j
      dsimp only [p3, p2, p1]
      rw [real_set_ne _ _ hj1, real_set_ne _ _ hj2, real_set_ne _ _ hj1]
      exact hreg j hj1 hj2 hj3
    · intro t ht
      change p4.mem (dst + t) = _
      dsimp only [p4, GenericRAM.Data.write, p3, p2, p1]
      by_cases hteq : t = kVal
      · subst hteq; rw [Function.update_self, hval_eq]
      · have hne : dst + t ≠ dst + kVal := by omega
        rw [Function.update_of_ne hne]; exact hcopied t (by omega)
    · intro a ha
      change p4.mem a = _
      dsimp only [p4, GenericRAM.Data.write, p3, p2, p1]
      have hne : a ≠ dst + kVal := by rcases ha with h1 | h2 <;> omega
      rw [Function.update_of_ne hne]; exact hpres a ha
  have s0 := RealExecWithin.wConst (w := w) (k := 0) u rK (by omega)
  let p0 := u.set rK (.inl 0)
  have hp0 : Inv 0 p0 :=
    ⟨by dsimp only [p0]; rw [real_set_eq], by omega,
     fun j _ _ hj3 => by dsimp only [p0]; rw [real_set_ne _ _ hj3],
     fun _ ht => absurd ht (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨v, ev, kEnd, hvInv, hk_ge⟩ := realExecWithin_while_step Inv (by omega) hcntf
    (fun k p h => ⟨h.1, h.2.1⟩)
    (fun k p h => by
      rw [h.2.2.1 rCnt (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        hrCnt])
    hstep hp0
  rw [Nat.sub_zero, ceilDiv_one] at ev
  exact ⟨v, (s0.seq ev).mono (by omega), hvInv.2.2.1,
    fun t ht => hvInv.2.2.2.1 t (Nat.lt_of_lt_of_le ht hk_ge), hvInv.2.2.2.2⟩

private theorem exec_prepOWF {r w n adjBase wtBase d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx : ℕ} {wVal : ℝ} {fVal xBase yLen zLen : ℕ}
    (u : RealData (totalRegs r))
    (hf : fVal < 2 ^ w) (hnf : n < 2 ^ w) (haf : adjBase < 2 ^ w) (hwf : wtBase < 2 ^ w)
    (hxf : xBase < 2 ^ w) (hyf : yBufBase < 2 ^ w) (hylf : yLen < 2 ^ w)
    (hzf : zBufBase < 2 ^ w) (hzlf : zLen < 2 ^ w) (hmf : matBase < 2 ^ w) (hw_pos : w ≠ 0)
    (hFix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (huYL : u.regs rYLen = .inl yLen) (huZL : u.regs rZLen = .inl zLen)
    (huOut : u.regs rOut = .inl 0 ∨ u.regs rOut = .inl 1) :
    ∃ q : RealData (totalRegs r),
      RealExecWithin w prepOWF u q 12 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k) ∧
      q.regs (owfBank RealOneWeightFix.rN) = .inl n ∧
      q.regs (owfBank RealOneWeightFix.rAdj) = .inl adjBase ∧
      q.regs (owfBank RealOneWeightFix.rWt) = .inl wtBase ∧
      q.regs (owfBank RealOneWeightFix.rW) = .inr wVal ∧
      q.regs (owfBank RealOneWeightFix.rS) = .inl fVal ∧
      q.regs (owfBank RealOneWeightFix.rX) = .inl xBase ∧
      q.regs (owfBank RealOneWeightFix.rYBase) = .inl yBufBase ∧
      q.regs (owfBank RealOneWeightFix.rYLen) = .inl yLen ∧
      q.regs (owfBank RealOneWeightFix.rZBase) = .inl zBufBase ∧
      q.regs (owfBank RealOneWeightFix.rZLen) = .inl zLen ∧
      q.regs (owfBank RealOneWeightFix.rMat) = .inl matBase ∧
      q.regs (owfBank RealOneWeightFix.rOut) = u.regs rOut ∧
      q.mem = u.mem := by
  have hfout : Algebraic.admissible w (u.regs rOut) = true := by
    rcases huOut with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp [Algebraic.admissible, hw_pos]
  have hcr : callerRegs = 34 := callerRegs_eq
  have stepCopy : ∀ (p : RealData (totalRegs r)) (dst : Fin (RealOneWeightFix.totalRegs r))
      (src : Fin (totalRegs r)) (hadm : Algebraic.admissible w (p.regs src) = true),
      RealExecWithin w (.op (.copy (owfBank dst) src)) p (p.set (owfBank dst) (p.regs src)) 1 :=
    fun p dst src hadm => RealExecWithin.copy p (owfBank dst) src hadm
  have p1 := stepCopy u RealOneWeightFix.rN rN
    (by rw [hFix.hrN]; simp [Algebraic.admissible, hnf])
  let q1 := u.set (owfBank RealOneWeightFix.rN) (u.regs rN)
  have hq1_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q1.regs k = u.regs k :=
    fun k hk => by dsimp only [q1]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm]
  have p2 := stepCopy q1 RealOneWeightFix.rAdj rAdj
    (by rw [hq1_c rAdj (by simp [hcr]), hFix.hrAdj]; simp [Algebraic.admissible, haf])
  let q2 := q1.set (owfBank RealOneWeightFix.rAdj) (q1.regs rAdj)
  have hq2_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q2.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q2]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq1_c k hk]
  have p3 := stepCopy q2 RealOneWeightFix.rWt rWt
    (by rw [hq2_c rWt (by simp [hcr]), hFix.hrWt]; simp [Algebraic.admissible, hwf])
  let q3 := q2.set (owfBank RealOneWeightFix.rWt) (q2.regs rWt)
  have hq3_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q3.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q3]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq2_c k hk]
  have p4 := stepCopy q3 RealOneWeightFix.rW rW
    (by rw [hq3_c rW (by simp [hcr]), hFix.hrW]; simp [Algebraic.admissible])
  let q4 := q3.set (owfBank RealOneWeightFix.rW) (q3.regs rW)
  have hq4_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q4.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q4]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq3_c k hk]
  have p5 := stepCopy q4 RealOneWeightFix.rS rF
    (by rw [hq4_c rF (by simp [hcr]), hFix.hrF]; simp [Algebraic.admissible, hf])
  let q5 := q4.set (owfBank RealOneWeightFix.rS) (q4.regs rF)
  have hq5_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q5.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q5]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq4_c k hk]
  have p6 := stepCopy q5 RealOneWeightFix.rX rXBase
    (by rw [hq5_c rXBase (by simp [hcr]), hFix.hrX]; simp [Algebraic.admissible, hxf])
  let q6 := q5.set (owfBank RealOneWeightFix.rX) (q5.regs rXBase)
  have hq6_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q6.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q6]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq5_c k hk]
  have p7 := stepCopy q6 RealOneWeightFix.rYBase rYBuf
    (by rw [hq6_c rYBuf (by simp [hcr]), hFix.hrYB]; simp [Algebraic.admissible, hyf])
  let q7 := q6.set (owfBank RealOneWeightFix.rYBase) (q6.regs rYBuf)
  have hq7_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q7.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q7]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq6_c k hk]
  have p8 := stepCopy q7 RealOneWeightFix.rYLen rYLen
    (by rw [hq7_c rYLen (by simp [hcr]), huYL]; simp [Algebraic.admissible, hylf])
  let q8 := q7.set (owfBank RealOneWeightFix.rYLen) (q7.regs rYLen)
  have hq8_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q8.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q8]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq7_c k hk]
  have p9 := stepCopy q8 RealOneWeightFix.rZBase rZBuf
    (by rw [hq8_c rZBuf (by simp [hcr]), hFix.hrZB]; simp [Algebraic.admissible, hzf])
  let q9 := q8.set (owfBank RealOneWeightFix.rZBase) (q8.regs rZBuf)
  have hq9_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q9.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q9]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq8_c k hk]
  have p10 := stepCopy q9 RealOneWeightFix.rZLen rZLen
    (by rw [hq9_c rZLen (by simp [hcr]), huZL]; simp [Algebraic.admissible, hzlf])
  let q10 := q9.set (owfBank RealOneWeightFix.rZLen) (q9.regs rZLen)
  have hq10_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q10.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q10]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq9_c k hk]
  have p11 := stepCopy q10 RealOneWeightFix.rMat rMat
    (by rw [hq10_c rMat (by simp [hcr]), hFix.hrMat]; simp [Algebraic.admissible, hmf])
  let q11 := q10.set (owfBank RealOneWeightFix.rMat) (q10.regs rMat)
  have hq11_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q11.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q11]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq10_c k hk]
  have p12 := stepCopy q11 RealOneWeightFix.rOut rOut
    (by rw [hq11_c rOut (by simp [hcr])]; exact hfout)
  let q := q11.set (owfBank RealOneWeightFix.rOut) (q11.regs rOut)
  have hq_c : ∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k :=
    fun k hk => by
      dsimp only [q]; rw [real_set_ne _ _ (caller_ne_owfBank k hk _).symm, hq11_c k hk]
  have howf_ne : ∀ {a b : Fin (RealOneWeightFix.totalRegs r)},
      a.val ≠ b.val → owfBank a ≠ owfBank b := fun h heq =>
    h (congrArg Fin.val (owfBank_injective heq))
  have hset_ne : ∀ (p : RealData (totalRegs r)) {a b : Fin (RealOneWeightFix.totalRegs r)}
      (v : ℕ ⊕ ℝ), a.val ≠ b.val →
      (p.set (owfBank a) v).regs (owfBank b) = p.regs (owfBank b) := fun p {a b} v h =>
    real_set_ne p v (howf_ne h).symm
  refine ⟨q,
    p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq (p8.seq (p9.seq (p10.seq
      (p11.seq p12)))))))))),
    hq_c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact hFix.hrN
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq1_c rAdj (by simp [hcr])).trans hFix.hrAdj
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq2_c rWt (by simp [hcr])).trans hFix.hrWt
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq3_c rW (by simp [hcr])).trans hFix.hrW
  · dsimp only [q, q11, q10, q9, q8, q7, q6, q5]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq4_c rF (by simp [hcr])).trans hFix.hrF
  · dsimp only [q, q11, q10, q9, q8, q7, q6]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq5_c rXBase (by simp [hcr])).trans hFix.hrX
  · dsimp only [q, q11, q10, q9, q8, q7]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq6_c rYBuf (by simp [hcr])).trans hFix.hrYB
  · dsimp only [q, q11, q10, q9, q8]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq7_c rYLen (by simp [hcr])).trans huYL
  · dsimp only [q, q11, q10, q9]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq8_c rZBuf (by simp [hcr])).trans hFix.hrZB
  · dsimp only [q, q11, q10]
    repeat (rw [hset_ne] <;> [skip; (simp; done)])
    rw [real_set_eq]; exact (hq9_c rZLen (by simp [hcr])).trans huZL
  · dsimp only [q, q11]
    rw [hset_ne _ _ (by simp), real_set_eq]
    exact (hq10_c rMat (by simp [hcr])).trans hFix.hrMat
  · dsimp only [q]; rw [real_set_eq]; exact hq11_c rOut (by simp [hcr])

/-- Helper 2: `callOWF mm` runs `RealOneWeightFix.code mm` on the current batch `(yBuf, zBuf)`
and updates `rOut` in `≤ 2 * ceilDiv zLen fVal * (mm.time fVal + 175 * (fVal * fVal)) + 39` steps,
preserving ALL memory `< matBase` and ALL caller registers `< callerRegs` except `rOut`. -/
theorem exec_callOWF {r w n adjBase wtBase d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx : ℕ} {wVal : ℝ} {fVal xBase yLen zLen : ℕ}
    (mm : RealMMCallee r) (u : RealData (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (X : Fin fVal → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hf : 0 < fVal) (hy_cap : yLen ≤ 2 * fVal)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + fVal ≤ matBase) (hy_lt : yBufBase + yLen ≤ matBase)
    (hz_lt : zBufBase + zLen ≤ matBase)
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hfit_mat : matBase + 3 * (fVal * fVal) + fVal + 2 < 2 ^ w)
    (hFix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (huYL : u.regs rYLen = .inl yLen) (huZL : u.regs rZLen = .inl zLen)
    (huOut : u.regs rOut = .inl 0 ∨ u.regs rOut = .inl 1)
    (hmAdj : ∀ a b : Fin n, u.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmWt : ∀ v : Fin n, u.mem (wtBase + v.val) = .inr (wt v))
    (hmX : ∀ i : Fin fVal, u.mem (xBase + i.val) = .inl (X i).val)
    (hmY : ∀ j : Fin yLen, u.mem (yBufBase + j.val) = .inl (Y j).val)
    (hmZ : ∀ k : Fin zLen, u.mem (zBufBase + k.val) = .inl (Z k).val) :
    ∃ v : RealData (totalRegs r),
      RealExecWithin w (callOWF mm) u v
        (2 * ceilDiv zLen fVal * (mm.time fVal + 175 * (fVal * fVal)) + 39) ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rOut → v.regs k = u.regs k) ∧
      (v.regs rOut = .inl 0 ∨ v.regs rOut = .inl 1) ∧
      (v.regs rOut = .inl 1 ↔ u.regs rOut = .inl 1 ∨
        ∃ (i : Fin fVal) (j : Fin yLen) (k : Fin zLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt (Y j) + wt (Z k) = 0) ∧
      ∀ a < matBase, v.mem a = u.mem a := by
  have hfn : n < 2 ^ w := by
    have : n ≤ n * n := Nat.le_mul_self n; omega
  have hfa : adjBase < 2 ^ w := by omega
  have hfw : wtBase < 2 ^ w := by omega
  have hff : fVal < 2 ^ w := by omega
  have hfx : xBase < 2 ^ w := by omega
  have hfy : yBufBase < 2 ^ w := by omega
  have hfyl : yLen < 2 ^ w := by omega
  have hfz : zBufBase < 2 ^ w := by omega
  have hfzl : zLen < 2 ^ w := by omega
  have hfm : matBase < 2 ^ w := by omega
  have h1f : 1 < 2 ^ w := by omega
  have hw_pos : w ≠ 0 := by intro hw0; subst hw0; simp at h1f
  obtain ⟨q, eq, hq_c, hqN, hqAdj, hqWt, hqW, hqS, hqX, hqYB, hqYL, hqZB, hqZL, hqMat,
      hqOut, hmem_q⟩ :=
    exec_prepOWF u hff hfn hfa hfw hfx hfy hfyl hfz hfzl hfm hw_pos hFix huYL huZL huOut
  have howf := RealExecWithin.rename_post owfBank_injective
    (RealOneWeightFix.exec mm ⟨q.regs ∘ owfBank, q.mem⟩ G wt X Y Z hf
      hadj_lt hwt_lt hx_lt hy_lt hz_lt hw_mm hfit_mat
      hqN hqAdj hqWt hqW hqS hqX hqYB hqYL hqZB hqZL hqMat
      (by change q.regs (owfBank RealOneWeightFix.rOut) = .inl 0 ∨
            q.regs (owfBank RealOneWeightFix.rOut) = .inl 1
          rw [hqOut]; exact huOut)
      (by simpa [hmem_q] using hmAdj) (by simpa [hmem_q] using hmWt)
      (by simpa [hmem_q] using hmX) (by simpa [hmem_q] using hmY)
      (by simpa [hmem_q] using hmZ))
  rcases howf with
    ⟨y, ey, ⟨_, _, _, _, _, _, _, _, _, _, _, hyOut_b, hyOut_iff, hyMem⟩, hyRegOut⟩
  have hyOut_b' : y.regs (owfBank RealOneWeightFix.rOut) = .inl 0 ∨
      y.regs (owfBank RealOneWeightFix.rOut) = .inl 1 := hyOut_b
  have hyOut_adm : Algebraic.admissible w (y.regs (owfBank RealOneWeightFix.rOut)) = true := by
    rcases hyOut_b' with h0 | h1
    · rw [h0]; simp [Algebraic.admissible]
    · rw [h1]; simp [Algebraic.admissible, h1f]
  have epost := RealExecWithin.copy (w := w) y rOut (owfBank RealOneWeightFix.rOut) hyOut_adm
  let v := y.set rOut (y.regs (owfBank RealOneWeightFix.rOut))
  have hv_c :
      ∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rOut → v.regs k = u.regs k := by
    intro k hk hne
    dsimp only [v]; rw [real_set_ne _ _ hne]
    rw [hyRegOut k (by rintro ⟨j, hj⟩; exact caller_ne_owfBank k hk j hj), hq_c k hk]
  have hv_out : v.regs rOut = y.regs (owfBank RealOneWeightFix.rOut) := by
    dsimp only [v]; rw [real_set_eq]
  have hcy : ceilDiv yLen fVal ≤ 2 := by
    rw [ceilDiv_eq]; have : (yLen + fVal - 1) / fVal ≤ (2 * fVal + fVal - 1) / fVal :=
      Nat.div_le_div_right (by omega)
    have hq2' : (2 * fVal + fVal - 1) / fVal = 2 := by
      have : 2 * fVal + fVal - 1 = fVal * 2 + (fVal - 1) := by omega
      rw [this, Nat.mul_add_div hf, Nat.div_eq_of_lt (by omega)]
    omega
  have htime_le :
      12 + (ceilDiv yLen fVal * ceilDiv zLen fVal * (mm.time fVal + 175 * (fVal * fVal)) +
        11 * ceilDiv yLen fVal + 4 + 1) ≤
      2 * ceilDiv zLen fVal * (mm.time fVal + 175 * (fVal * fVal)) + 39 := by
    have hmul : ceilDiv yLen fVal * ceilDiv zLen fVal ≤ 2 * ceilDiv zLen fVal :=
      Nat.mul_le_mul_right _ hcy
    have hmul2 : ceilDiv yLen fVal * ceilDiv zLen fVal * (mm.time fVal + 175 * (fVal * fVal)) ≤
        2 * ceilDiv zLen fVal * (mm.time fVal + 175 * (fVal * fVal)) :=
      Nat.mul_le_mul_right _ hmul
    omega
  have hyOut_iff' : y.regs (owfBank RealOneWeightFix.rOut) = .inl 1 ↔
      q.regs (owfBank RealOneWeightFix.rOut) = .inl 1 ∨
        ∃ (i : Fin fVal) (j : Fin yLen) (k : Fin zLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt (Y j) + wt (Z k) = 0 := hyOut_iff
  refine ⟨v, by unfold callOWF; exact (eq.seq (ey.seq epost)).mono htime_le, hv_c, ?_, ?_,
    fun a ha => (hyMem a ha).trans (congrFun hmem_q a)⟩
  · rw [hv_out]; exact hyOut_b'
  · rw [hv_out, hyOut_iff', hqOut]

/-- Helper 3: `decJLoop` decrements `rJP1` while `0 < rJP1` and `0 < wiVal + uniqW[rJP1 - 1]`
in `≤ 11 * (jP1_old - jP1_new) + 13` steps, leaving memory and all registers outside
`{rJP1, rTmp, rAddr, rWj, rSum, rK}` untouched. -/
theorem exec_decJLoop {r w d uniqWBase : ℕ} {wiVal : ℝ}
    (u : RealData (totalRegs r)) (uniqW : List ℝ)
    (hUW_len : uniqW.length = d)
    (hUW_mem : ∀ j (hj : j < d), u.mem (uniqWBase + j) = .inr (uniqW[j]'(hUW_len ▸ hj)))
    (hfit_addr : uniqWBase + d + 1 < 2 ^ w)
    (hr0 : u.regs rZero = .inl 0) (hr1 : u.regs rOne = .inl 1)
    (hr0R : u.regs rZeroR = .inr 0) (hrUW : u.regs rUniqW = .inl uniqWBase)
    (hrWi : u.regs rWi = .inr wiVal)
    {jP1 : ℕ} (huJP : u.regs rJP1 = .inl jP1) (hjP1_le : jP1 ≤ d) :
    ∃ (v : RealData (totalRegs r)) (jNew : ℕ) (_ : jNew ≤ jP1),
      RealExecWithin w decJLoop u v (11 * (jP1 - jNew) + 13) ∧
      v.regs rJP1 = .inl jNew ∧ v.mem = u.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rWj →
        k ≠ rSum → k ≠ rK → v.regs k = u.regs k) ∧
      (∀ j (hj : j < d), jNew ≤ j → j < jP1 →
        0 < wiVal + uniqW[j]'(by rw [hUW_len]; exact hj)) ∧
      (∀ hj : 0 < jNew, wiVal + uniqW[jNew - 1]'(by rw [hUW_len]; omega) ≤ 0) := by
  have h0f : 0 < 2 ^ w := by omega
  have h1f : 1 < 2 ^ w := by omega
  have huwf : uniqWBase < 2 ^ w := by omega
  have s0 := RealExecWithin.wConst (w := w) (k := 1) u rK h1f
  let u0 := u.set rK (.inl 1)
  have hloop : ∀ (jStart : ℕ) (p : RealData (totalRegs r)),
      (_ : jStart ≤ d) → p.regs rJP1 = .inl jStart → p.regs rK = .inl 1 → p.mem = u.mem →
      (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rWj →
        k ≠ rSum → k ≠ rK → p.regs k = u.regs k) →
      ∃ (v : RealData (totalRegs r)) (jNew : ℕ) (_ : jNew ≤ jStart),
        RealExecWithin w (.loop (RealCond.wLt rZero rK) decJBody) p v
          (11 * (jStart - jNew) + 12) ∧
        v.regs rJP1 = .inl jNew ∧ v.mem = u.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr → k ≠ rWj →
          k ≠ rSum → k ≠ rK → v.regs k = u.regs k) ∧
        (∀ j (hj : j < d), jNew ≤ j → j < jStart →
          0 < wiVal + uniqW[j]'(by rw [hUW_len]; exact hj)) ∧
        (∀ hj : 0 < jNew, wiVal + uniqW[jNew - 1]'(by rw [hUW_len]; omega) ≤ 0) := by
    intro jStart
    induction jStart with
    | zero =>
      intro p _ hpJP hpK hpMem hpReg
      have hp0 : p.regs rZero = .inl 0 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hcond1 : (RealCond.wLt rZero rK).eval w p = some true := by
        rw [RealCond.wLt_eval p rZero rK hp0 hpK h0f h1f]; simp
      have hne0 : (RealCond.wLt rZero rJP1).eval w p = some false := by
        rw [RealCond.wLt_eval p rZero rJP1 hp0 hpJP h0f h0f]; simp
      have sb : RealExecWithin w decJBody p (p.set rK (.inl 0)) 3 := by
        unfold decJBody
        exact RealExecWithin.branch_neg hne0 (RealExecWithin.wConst (w := w) (k := 0) p rK h0f)
      let q := p.set rK (.inl 0)
      have hq0 : q.regs rZero = .inl 0 := by dsimp only [q]; rw [real_set_ne, hp0]
      have hqK : q.regs rK = .inl 0 := by dsimp only [q]; rw [real_set_eq]
      have hcond2 : (RealCond.wLt rZero rK).eval w q = some false := by
        rw [RealCond.wLt_eval q rZero rK hq0 hqK h0f h0f]; simp
      refine ⟨q, 0, le_rfl,
        (RealExecWithin.loop_iter hcond1 sb (RealExecWithin.loop_exit hcond2)).mono (by omega),
        by dsimp only [q]; rw [real_set_ne, hpJP], hpMem,
        fun k h1 h2 h3 h4 h5 h6 => by
          dsimp only [q]; rw [real_set_ne _ _ h6]; exact hpReg k h1 h2 h3 h4 h5 h6,
        fun _ _ _ h => absurd h (Nat.not_lt_zero _),
        fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ j' ih =>
      intro p hjle hpJP hpK hpMem hpReg
      have hj'1f : j' + 1 < 2 ^ w := by omega
      have hj'f : j' < 2 ^ w := by omega
      have haddrf : uniqWBase + j' < 2 ^ w := by omega
      have hp0 : p.regs rZero = .inl 0 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
      have hp1 : p.regs rOne = .inl 1 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr1]
      have hp0R : p.regs rZeroR = .inr 0 := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0R]
      have hpUW : p.regs rUniqW = .inl uniqWBase := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrUW]
      have hpWi : p.regs rWi = .inr wiVal := by
        rw [hpReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hrWi]
      have hcond1 : (RealCond.wLt rZero rK).eval w p = some true := by
        rw [RealCond.wLt_eval p rZero rK hp0 hpK h0f h1f]; simp
      have hposJP : (RealCond.wLt rZero rJP1).eval w p = some true := by
        rw [RealCond.wLt_eval p rZero rJP1 hp0 hpJP h0f hj'1f]; simp
      have s1 := RealExecWithin.wSub (w := w) p rTmp rJP1 rOne hpJP hp1 hj'1f h1f (by omega)
      let p1 := p.set rTmp (.inl j')
      have h1UW : p1.regs rUniqW = .inl uniqWBase := by dsimp only [p1]; rw [real_set_ne, hpUW]
      have h1Tmp : p1.regs rTmp = .inl j' := by dsimp only [p1]; rw [real_set_eq]
      have s2 := RealExecWithin.wAdd (w := w) p1 rAddr rUniqW rTmp h1UW h1Tmp huwf hj'f haddrf
      let p2 := p1.set rAddr (.inl (uniqWBase + j'))
      have hread : p2.mem (uniqWBase + j') = .inr (uniqW[j']'(by omega)) := by
        change p.mem (uniqWBase + j') = _; rw [hpMem]; exact hUW_mem j' (by omega)
      have s3 := RealExecWithin.load (w := w) p2 rWj rAddr
        (by dsimp only [p2]; rw [real_set_eq]) haddrf
        (by rw [hread]; simp [Algebraic.admissible])
      let p3 := p2.set rWj (.inr (uniqW[j']'(by omega)))
      have s3' : RealExecWithin w (.op (.load rWj rAddr)) p2 p3 1 := by
        simpa only [p3, hread] using s3
      have h3Wi : p3.regs rWi = .inr wiVal := by
        dsimp only [p3, p2, p1]; rw [real_set_ne, real_set_ne, real_set_ne, hpWi]
      have h3Wj : p3.regs rWj = .inr (uniqW[j']'(by omega)) := by
        dsimp only [p3]; rw [real_set_eq]
      have s4 := RealExecWithin.rAdd (w := w) p3 rSum rWi rWj h3Wi h3Wj
      let p4 := p3.set rSum (.inr (wiVal + uniqW[j']'(by omega)))
      have h40R : p4.regs rZeroR = .inr 0 := by
        dsimp only [p4, p3, p2, p1]; rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hp0R]
      have h4Sum : p4.regs rSum = .inr (wiVal + uniqW[j']'(by omega)) := by
        dsimp only [p4]; rw [real_set_eq]
      have hev : (RealCond.rLt rZeroR rSum).eval w p4 =
          some (decide (0 < wiVal + uniqW[j']'(by omega))) :=
        RealCond.rLt_eval p4 rZeroR rSum h40R h4Sum
      by_cases hgt : 0 < wiVal + uniqW[j']'(by omega)
      · have hev_t : (RealCond.rLt rZeroR rSum).eval w p4 = some true := by simpa [hgt] using hev
        have h4Tmp : p4.regs rTmp = .inl j' := by
          dsimp only [p4, p3, p2, p1]; rw [real_set_ne, real_set_ne, real_set_ne, real_set_eq]
        have s5 := RealExecWithin.copy (w := w) p4 rJP1 rTmp
          (by rw [h4Tmp]; simp [Algebraic.admissible, hj'f])
        let q := p4.set rJP1 (p4.regs rTmp)
        have eq_body : RealExecWithin w decJBody p q 9 :=
          (RealExecWithin.branch_pos hposJP
            (s1.seq (s2.seq (s3'.seq (s4.seq
              (RealExecWithin.branch_pos hev_t s5)))))).mono (by omega)
        have hqJP : q.regs rJP1 = .inl j' := by dsimp only [q]; rw [real_set_eq, h4Tmp]
        have hqK : q.regs rK = .inl 1 := by
          dsimp only [q, p4, p3, p2, p1]
          rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hpK]
        have hqReg : ∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr →
            k ≠ rWj → k ≠ rSum → k ≠ rK → q.regs k = u.regs k :=
          fun k h1 h2 h3 h4 h5 h6 => by
            dsimp only [q, p4, p3, p2, p1]
            rw [real_set_ne _ _ h1, real_set_ne _ _ h5, real_set_ne _ _ h4,
              real_set_ne _ _ h3, real_set_ne _ _ h2]
            exact hpReg k h1 h2 h3 h4 h5 h6
        obtain ⟨v, jNew, hjNew_le, ev, hvJP, hvMem, hvReg, hvGt, hvStop⟩ :=
          ih q (by omega) hqJP hqK hpMem hqReg
        refine ⟨v, jNew, by omega, (RealExecWithin.loop_iter hcond1 eq_body ev).mono (by omega),
          hvJP, hvMem, hvReg, fun j hj hlo hhi => ?_, hvStop⟩
        by_cases hjeq : j = j'
        · subst hjeq; exact hgt
        · exact hvGt j hj hlo (by omega)
      · have hev_f : (RealCond.rLt rZeroR rSum).eval w p4 = some false := by simpa [hgt] using hev
        have s5 := RealExecWithin.wConst (w := w) (k := 0) p4 rK h0f
        let q := p4.set rK (.inl 0)
        have eq_body : RealExecWithin w decJBody p q 8 :=
          (RealExecWithin.branch_pos hposJP
            (s1.seq (s2.seq (s3'.seq (s4.seq
              (RealExecWithin.branch_neg hev_f s5)))))).mono (by omega)
        have hqJP : q.regs rJP1 = .inl (j' + 1) := by
          dsimp only [q, p4, p3, p2, p1]
          rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hpJP]
        have hqK : q.regs rK = .inl 0 := by dsimp only [q]; rw [real_set_eq]
        have hqReg : ∀ k : Fin (totalRegs r), k ≠ rJP1 → k ≠ rTmp → k ≠ rAddr →
            k ≠ rWj → k ≠ rSum → k ≠ rK → q.regs k = u.regs k :=
          fun k h1 h2 h3 h4 h5 h6 => by
            dsimp only [q, p4, p3, p2, p1]
            rw [real_set_ne _ _ h6, real_set_ne _ _ h5, real_set_ne _ _ h4,
              real_set_ne _ _ h3, real_set_ne _ _ h2]
            exact hpReg k h1 h2 h3 h4 h5 h6
        have hq0 : q.regs rZero = .inl 0 := by
          rw [hqReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hr0]
        have hcond2 : (RealCond.wLt rZero rK).eval w q = some false := by
          rw [RealCond.wLt_eval q rZero rK hq0 hqK h0f h0f]; simp
        exact ⟨q, j' + 1, le_rfl,
          (RealExecWithin.loop_iter hcond1 eq_body
            (RealExecWithin.loop_exit hcond2)).mono (by omega),
          hqJP, hpMem, hqReg, fun _ _ hlo hhi => by omega,
          fun _ => by simpa only [Nat.add_sub_cancel] using le_of_not_gt hgt⟩
  obtain ⟨v, jNew, hjle, ev, hvJP, hvMem, hvReg, hvGt, hvStop⟩ :=
    hloop jP1 u0 hjP1_le (by dsimp only [u0]; rw [real_set_ne, huJP])
      (by dsimp only [u0]; rw [real_set_eq]) rfl
      (fun k _ _ _ _ _ h6 => by dsimp only [u0]; rw [real_set_ne _ _ h6])
  exact ⟨v, jNew, hjle, (s0.seq ev).mono (by omega), hvJP, hvMem, hvReg, hvGt, hvStop⟩

/-- Helper 4: `matchZ` checks if `0 < rJP1` and `rWi + uniqW[rJP1 - 1] = 0`, and if so copies
class `j = rJP1 - 1` into `zBuf[zLen .. zLen + freq[j])` and decrements `rJP1 ← j`. -/
theorem exec_matchZ {r w n d adjBase wtBase permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx : ℕ} {wVal : ℝ} {fVal xBase jP1 zLen : ℕ} {wiVal : ℝ}
    (u : RealData (totalRegs r)) (wt : Fin n → ℝ)
    (wg : RealWeightGroups n d wt permBase uniqWBase freqBase startBase u.mem)
    (hperm_lt : permBase + n ≤ zBufBase)
    (hUW_lt : uniqWBase + d ≤ zBufBase) (hFr_lt : freqBase + d ≤ zBufBase)
    (hSt_lt : startBase + d ≤ zBufBase)
    (hjP1_le : jP1 ≤ d)
    (hz_bound : zLen + realPosAt wg jP1 ≤ n)
    (hfit_addr : zBufBase + n + 1 < 2 ^ w)
    (hFix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u)
    (huJP : u.regs rJP1 = .inl jP1) (huZL : u.regs rZLen = .inl zLen)
    (huWi : u.regs rWi = .inr wiVal) :
    ∃ (v : RealData (totalRegs r)) (jNew addedZ : ℕ),
      jNew ≤ jP1 ∧ addedZ + realPosAt wg jNew ≤ realPosAt wg jP1 ∧
      RealExecWithin w matchZ u v (7 * addedZ + 22) ∧
      v.regs rJP1 = .inl jNew ∧ v.regs rZLen = .inl (zLen + addedZ) ∧
      (∀ k : Fin (totalRegs r), k.val ≤ 20 ∨ k = rYLen → v.regs k = u.regs k) ∧
      (∀ a, a < zBufBase + zLen ∨ zBufBase + zLen + addedZ ≤ a → v.mem a = u.mem a) ∧
      (∀ t < addedZ,
        ∃ idxVal : ℕ, v.mem (zBufBase + zLen + t) = .inl idxVal ∧ idxVal < n) ∧
      (∀ (j : ℕ) (hj : j < d), j < jP1 →
        wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = 0 →
        (∀ hj0 : 0 < jP1, wiVal + wg.uniqW[jP1 - 1]'(by rw [wg.uniqW_len]; omega) ≤ 0) →
        j = jP1 - 1 ∧ jNew = j ∧
        addedZ = wg.freq[j]'(by rw [wg.freq_len]; exact hj) ∧
        ∀ (off : ℕ), off < wg.freq[j]'(by rw [wg.freq_len]; exact hj) →
          v.mem (zBufBase + zLen + off) =
            u.mem (permBase + (wg.start[j]'(by rw [wg.start_len]; exact hj) + off))) ∧
      (∀ (j : ℕ) (hj : j < d), jNew ≤ j → j < jP1 →
        wiVal + wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = 0) := by
  have h0f : 0 < 2 ^ w := by omega
  have h1f : 1 < 2 ^ w := by omega
  have hw_pos : w ≠ 0 := by intro hw0; subst hw0; simp at h1f
  have hjf : jP1 < 2 ^ w := by omega
  have hn_f : n < 2 ^ w := by omega
  have huwf : uniqWBase < 2 ^ w := by omega
  have hfrf : freqBase < 2 ^ w := by omega
  have hstf : startBase < 2 ^ w := by omega
  have hpf : permBase < 2 ^ w := by omega
  have hzf : zBufBase < 2 ^ w := by omega
  have hzlf : zLen < 2 ^ w := by omega
  by_cases hj0 : 0 < jP1
  · have hj_lt : jP1 - 1 < d := by omega
    have huw_lt : jP1 - 1 < wg.uniqW.length := by rw [wg.uniqW_len]; exact hj_lt
    have hj_sub_f : jP1 - 1 < 2 ^ w := by omega
    have hcnd1 : (RealCond.wLt rZero rJP1).eval w u = some true := by
      rw [RealCond.wLt_eval u rZero rJP1 hFix.hr0 huJP h0f hjf]; simp [hj0]
    have huaddrf : uniqWBase + (jP1 - 1) < 2 ^ w := by omega
    have hw_read : u.mem (uniqWBase + (jP1 - 1)) = .inr (wg.uniqW[jP1 - 1]'huw_lt) :=
      wg.uniqW_mem (jP1 - 1) hj_lt
    have s1 := RealExecWithin.wSub (w := w) u rTmp rJP1 rOne huJP hFix.hr1 hjf h1f (by omega)
    let c1 := u.set rTmp (.inl (jP1 - 1))
    have hc1UW : c1.regs rUniqW = .inl uniqWBase := by dsimp only [c1]; rw [real_set_ne, hFix.hrUW]
    have hc1Tmp : c1.regs rTmp = .inl (jP1 - 1) := by dsimp only [c1]; rw [real_set_eq]
    have s2 := RealExecWithin.wAdd (w := w) c1 rAddr rUniqW rTmp hc1UW hc1Tmp huwf hj_sub_f huaddrf
    let c2 := c1.set rAddr (.inl (uniqWBase + (jP1 - 1)))
    have s3 := RealExecWithin.load (w := w) c2 rWj rAddr
      (by dsimp only [c2]; rw [real_set_eq]) huaddrf
      (by change Algebraic.admissible w (u.mem (uniqWBase + (jP1 - 1))) = true
          rw [hw_read]; simp [Algebraic.admissible])
    let c3 := c2.set rWj (.inr (wg.uniqW[jP1 - 1]'huw_lt))
    have hm2 : c2.mem (uniqWBase + (jP1 - 1)) = .inr (wg.uniqW[jP1 - 1]'huw_lt) := hw_read
    have s3' : RealExecWithin w (.op (.load rWj rAddr)) c2 c3 1 := by
      simpa only [c3, hm2] using s3
    have hc3Wi : c3.regs rWi = .inr wiVal := by
      dsimp only [c3, c2, c1]; rw [real_set_ne, real_set_ne, real_set_ne, huWi]
    have hc3Wj : c3.regs rWj = .inr (wg.uniqW[jP1 - 1]'huw_lt) := by
      dsimp only [c3]; rw [real_set_eq]
    have s4 := RealExecWithin.rAdd (w := w) c3 rSum rWi rWj hc3Wi hc3Wj
    let c := c3.set rSum (.inr (wiVal + wg.uniqW[jP1 - 1]'huw_lt))
    have ec : RealExecWithin w matchZCheck u c 4 := s1.seq (s2.seq (s3'.seq s4))
    have hc_agree : ∀ k : Fin (totalRegs r), k.val ≤ 23 ∨ k = rWi → c.regs k = u.regs k :=
      fun k hk => by
        dsimp only [c, c3, c2, c1]
        rw [real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
          real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
          real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
          real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h)]
    have hc0R : c.regs rZeroR = .inr 0 := by rw [hc_agree rZeroR (by simp), hFix.hr0R]
    have hcSum : c.regs rSum = .inr (wiVal + wg.uniqW[jP1 - 1]'huw_lt) := by
      dsimp only [c]; rw [real_set_eq]
    have hcnd2 : (RealCond.rEq rSum rZeroR).eval w c =
        some (decide (wiVal + wg.uniqW[jP1 - 1]'huw_lt = 0)) :=
      RealCond.rEq_eval c rSum rZeroR hcSum hc0R
    by_cases hmatch : wiVal + wg.uniqW[jP1 - 1]'huw_lt = 0
    · have hcnd2_t : (RealCond.rEq rSum rZeroR).eval w c = some true := by
        simpa [hmatch] using hcnd2
      let j := jP1 - 1
      let st := wg.start[j]'(by rw [wg.start_len]; exact hj_lt)
      let fr := wg.freq[j]'(by rw [wg.freq_len]; exact hj_lt)
      have hst_add_le : st + fr ≤ n := wg.start_add_le j hj_lt
      have hfr_pos : 1 ≤ fr := wg.freq_pos j hj_lt
      have hpos_step : realPosAt wg jP1 = st + fr := by
        have hsucc : j + 1 = jP1 := by omega
        rw [← hsucc, realPosAt_succ wg hj_lt]
        unfold realPosAt; simp only [hj_lt, ↓reduceDIte]; rfl
      have hz_sum_le : zLen + fr ≤ n := by omega
      have hst_f : st < 2 ^ w := by omega
      have hfr_f : fr < 2 ^ w := by omega
      have hst_addr_f : startBase + j < 2 ^ w := by omega
      have hfr_addr_f : freqBase + j < 2 ^ w := by omega
      have hperm_st_f : permBase + st < 2 ^ w := by omega
      have hz_addr_f : zBufBase + zLen < 2 ^ w := by omega
      have hst_read : c.mem (startBase + j) = .inl st := wg.start_mem j hj_lt
      have hfr_read : c.mem (freqBase + j) = .inl fr := wg.freq_mem j hj_lt
      have hcSt : c.regs rStart = .inl startBase := by rw [hc_agree rStart (by simp), hFix.hrSt]
      have hcTmp : c.regs rTmp = .inl j := by
        dsimp only [c, c3, c2, c1]; rw [real_set_ne, real_set_ne, real_set_ne, real_set_eq]
      have hcPerm : c.regs rPerm = .inl permBase := by rw [hc_agree rPerm (by simp), hFix.hrPerm]
      have hcZB : c.regs rZBuf = .inl zBufBase := by rw [hc_agree rZBuf (by simp), hFix.hrZB]
      have hcZL : c.regs rZLen = .inl zLen := by rw [hc_agree rZLen (by simp), huZL]
      have hcFr : c.regs rFreq = .inl freqBase := by rw [hc_agree rFreq (by simp), hFix.hrFr]
      have q1 := RealExecWithin.wAdd
        (w := w) c rAddr rStart rTmp hcSt hcTmp hstf hj_sub_f hst_addr_f
      let m1 := c.set rAddr (.inl (startBase + j))
      have q2 := RealExecWithin.load (w := w) m1 rVal rAddr
        (by dsimp only [m1]; rw [real_set_eq]) hst_addr_f
        (by change Algebraic.admissible w (c.mem (startBase + j)) = true
            rw [hst_read]; simp [Algebraic.admissible, hst_f])
      let m2 := m1.set rVal (.inl st)
      have hm1 : m1.mem (startBase + j) = .inl st := hst_read
      have q2' : RealExecWithin w (.op (.load rVal rAddr)) m1 m2 1 := by
        simpa only [m2, hm1] using q2
      have hm2Perm : m2.regs rPerm = .inl permBase := by
        dsimp only [m2, m1]; rw [real_set_ne, real_set_ne, hcPerm]
      have hm2Val : m2.regs rVal = .inl st := by dsimp only [m2]; rw [real_set_eq]
      have q3 := RealExecWithin.wAdd (w := w) m2 rSrc rPerm rVal hm2Perm hm2Val hpf hst_f hperm_st_f
      let m3 := m2.set rSrc (.inl (permBase + st))
      have hm3ZB : m3.regs rZBuf = .inl zBufBase := by
        dsimp only [m3, m2, m1]; rw [real_set_ne, real_set_ne, real_set_ne, hcZB]
      have hm3ZL : m3.regs rZLen = .inl zLen := by
        dsimp only [m3, m2, m1]; rw [real_set_ne, real_set_ne, real_set_ne, hcZL]
      have q4 := RealExecWithin.wAdd (w := w) m3 rDst rZBuf rZLen hm3ZB hm3ZL hzf hzlf hz_addr_f
      let m4 := m3.set rDst (.inl (zBufBase + zLen))
      have hm4Fr : m4.regs rFreq = .inl freqBase := by
        dsimp only [m4, m3, m2, m1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hcFr]
      have hm4Tmp : m4.regs rTmp = .inl j := by
        dsimp only [m4, m3, m2, m1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, hcTmp]
      have q5 := RealExecWithin.wAdd
        (w := w) m4 rAddr rFreq rTmp hm4Fr hm4Tmp hfrf hj_sub_f hfr_addr_f
      let m5 := m4.set rAddr (.inl (freqBase + j))
      have q6 := RealExecWithin.load (w := w) m5 rCnt rAddr
        (by dsimp only [m5]; rw [real_set_eq]) hfr_addr_f
        (by change Algebraic.admissible w (c.mem (freqBase + j)) = true
            rw [hfr_read]; simp [Algebraic.admissible, hfr_f])
      let m := m5.set rCnt (.inl fr)
      have hm5 : m5.mem (freqBase + j) = .inl fr := hfr_read
      have q6' : RealExecWithin w (.op (.load rCnt rAddr)) m5 m 1 := by
        simpa only [m, hm5] using q6
      have em : RealExecWithin w matchZPrep c m 6 := q1.seq (q2'.seq (q3.seq (q4.seq (q5.seq q6'))))
      have hm_agree :
          ∀ k : Fin (totalRegs r), k.val ≤ 23 ∨ k = rTmp → m.regs k = c.regs k :=
        fun k hk => by
          dsimp only [m, m5, m4, m3, m2, m1]
          rw [real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
            real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
            real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
            real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
            real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
            real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h)]
      have hm1_reg : m.regs rOne = .inl 1 := by
        rw [hm_agree rOne (by simp), hc_agree rOne (by simp), hFix.hr1]
      have hmSrc : m.regs rSrc = .inl (permBase + st) := by
        dsimp only [m, m5, m4]; rw [real_set_ne, real_set_ne, real_set_ne, real_set_eq]
      have hmDst : m.regs rDst = .inl (zBufBase + zLen) := by
        dsimp only [m, m5]; rw [real_set_ne, real_set_ne, real_set_eq]
      have hmCnt : m.regs rCnt = .inl fr := by dsimp only [m]; rw [real_set_eq]
      have hplen : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
      have hsrc_adm : ∀ t < fr,
          ∃ idxVal : ℕ, m.mem (permBase + st + t) = .inl idxVal ∧ idxVal < 2 ^ w := by
        intro t ht
        have hlt : st + t < n := by omega
        have hmem := wg.perm_mem (st + t) hlt
        have hval_lt : wg.perm[st + t]'(by omega) < n :=
          List.mem_range.mp (wg.perm_perm.subset (List.getElem_mem _))
        refine ⟨wg.perm[st + t]'(by omega), ?_, by omega⟩
        change u.mem (permBase + st + t) = _
        rw [Nat.add_assoc, hmem]
      obtain ⟨y, ey, hyReg, hyCop, hyPres⟩ := exec_copySlice m (by omega)
        (by omega : zBufBase + zLen + fr + 1 < 2 ^ w) hsrc_adm hm1_reg hmSrc hmDst hmCnt
      have hyZL : y.regs rZLen = .inl zLen := by
        rw [hyReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hm_agree rZLen (by simp), hcZL]
      have hyCnt : y.regs rCnt = .inl fr := by
        rw [hyReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hmCnt]
      have hyTmp : y.regs rTmp = .inl j := by
        rw [hyReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hm_agree rTmp (by simp), hcTmp]
      have r1 := RealExecWithin.wAdd (w := w) y rZLen rZLen rCnt hyZL hyCnt hzlf hfr_f (by omega)
      let y1 := y.set rZLen (.inl (zLen + fr))
      have hrTmp_y1 : y1.regs rTmp = .inl j := by
        dsimp only [y1]; rw [real_set_ne, hyTmp]
      have r2 := RealExecWithin.copy (w := w) y1 rJP1 rTmp
        (by rw [hrTmp_y1]; simpa [Algebraic.admissible] using hj_sub_f)
      let v := y1.set rJP1 (y1.regs rTmp)
      have efin : RealExecWithin w matchZFin y v 2 := r1.seq r2
      have efull : RealExecWithin w matchZ u v (7 * fr + 22) := by
        unfold matchZ matchZCopy
        exact (RealExecWithin.branch_pos hcnd1
          (ec.seq (RealExecWithin.branch_pos hcnd2_t (em.seq (ey.seq efin))))).mono
          (by dsimp only [fr]; omega)
      refine ⟨v, j, fr, by omega,
        by rw [hpos_step]; dsimp only [j, st, fr]; unfold realPosAt
           simp only [hj_lt, ↓reduceDIte]; omega,
        efull, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [v, y1]; rw [real_set_eq, real_set_ne, hyTmp]
      · dsimp only [v, y1]; rw [real_set_ne, real_set_eq]
      · intro k hk
        dsimp only [v, y1]
        rw [real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h),
          real_set_ne _ _ (by intro h; subst h; rcases hk with h | h <;> simp at h)]
        rw [hyReg k (by intro h; subst h; rcases hk with h | h <;> simp at h)
          (by intro h; subst h; rcases hk with h | h <;> simp at h)
          (by intro h; subst h; rcases hk with h | h <;> simp at h)]
        rw [hm_agree k (by rcases hk with h | h <;>
              [exact Or.inl (by omega); exact Or.inl (by subst h; simp)]),
          hc_agree k (by rcases hk with h | h <;>
              [exact Or.inl (by omega); exact Or.inl (by subst h; simp)])]
      · intro a ha
        have hpres := hyPres a (by rcases ha with h1 | h2 <;> omega)
        exact hpres
      · intro t ht
        have hc_eq := hyCop t ht
        have hv_eq : v.mem (zBufBase + zLen + t) = y.mem (zBufBase + zLen + t) := rfl
        rw [hv_eq, hc_eq]
        have hlt : st + t < n := by omega
        have hmem := wg.perm_mem (st + t) hlt
        have hval_lt : wg.perm[st + t]'(by omega) < n :=
          List.mem_range.mp (wg.perm_perm.subset (List.getElem_mem _))
        refine ⟨wg.perm[st + t]'(by omega), ?_, hval_lt⟩
        change u.mem (permBase + st + t) = _
        rw [Nat.add_assoc, hmem]
      · intro j' hj' hjp _ _
        have hjj : j' = j := by
          by_contra hne
          have hlt_j : j' < j := by omega
          have hst_lt_w := List.pairwise_iff_getElem.mp wg.uniqW_strict j' j
            (by rw [wg.uniqW_len]; exact hj') (by rw [wg.uniqW_len]; exact hj_lt) hlt_j
          linarith
        subst hjj
        refine ⟨rfl, rfl, rfl, fun off hoff => ?_⟩
        change y.mem (zBufBase + zLen + off) = _
        rw [hyCop off hoff]
        change u.mem (permBase + st + off) = _
        rw [Nat.add_assoc]
      · intro j' hj' hlo hhi
        have hjeq : j' = j := by omega
        subst hjeq; exact hmatch
    · have hcnd2_f : (RealCond.rEq rSum rZeroR).eval w c = some false := by
        simpa [hmatch] using hcnd2
      have hc0_adm : Algebraic.admissible w (c.regs rZero) = true := by
        rw [hc_agree rZero (by simp), hFix.hr0]; simp [Algebraic.admissible]
      have ecopy := RealExecWithin.copy (w := w) c rZero rZero hc0_adm
      let v := c.set rZero (c.regs rZero)
      have efull : RealExecWithin w matchZ u v 22 :=
        (RealExecWithin.branch_pos hcnd1
          (ec.seq (RealExecWithin.branch_neg hcnd2_f ecopy))).mono (by omega)
      refine ⟨v, jP1, 0, le_rfl, by omega, efull, ?_, ?_, ?_, fun _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), ?_, fun _ _ hlo hhi => absurd hlo (by omega)⟩
      · dsimp only [v]; rw [real_set_ne, hc_agree rJP1 (by simp), huJP]
      · dsimp only [v]; rw [real_set_ne, hc_agree rZLen (by simp), huZL]; simp
      · intro k hk
        have hv_c : v.regs k = c.regs k := by
          dsimp only [v]
          by_cases hk0 : k = rZero
          · subst hk0; rw [real_set_eq]
          · rw [real_set_ne _ _ hk0]
        rw [hv_c, hc_agree k (by
          rcases hk with h | h
          · exact Or.inl (by omega)
          · exact Or.inl (by subst h; simp))]
      · intro j' hj' hjp hsum_eq hstop
        have hle := hstop hj0
        have hne : j' ≠ jP1 - 1 := by intro heq; subst heq; exact hmatch hsum_eq
        have hlt_j : j' < jP1 - 1 := by omega
        have hlt_w := List.pairwise_iff_getElem.mp wg.uniqW_strict j' (jP1 - 1)
          (by rw [wg.uniqW_len]; exact hj') (by rw [wg.uniqW_len]; exact hj_lt) hlt_j
        linarith
  · have hjP1_0 : jP1 = 0 := by omega
    have hcnd1_f : (RealCond.wLt rZero rJP1).eval w u = some false := by
      rw [RealCond.wLt_eval u rZero rJP1 hFix.hr0 huJP h0f hjf]; simp [hjP1_0]
    have hu0_adm : Algebraic.admissible w (u.regs rZero) = true := by
      rw [hFix.hr0]; simp [Algebraic.admissible]
    have ecopy := RealExecWithin.copy (w := w) u rZero rZero hu0_adm
    let v := u.set rZero (u.regs rZero)
    have hv_reg : ∀ k : Fin (totalRegs r), v.regs k = u.regs k := fun k => by
      dsimp only [v]
      by_cases hk0 : k = rZero
      · subst hk0; rw [real_set_eq]
      · rw [real_set_ne _ _ hk0]
    refine ⟨v, 0, 0, by omega, by rw [realPosAt_zero]; omega,
      (RealExecWithin.branch_neg hcnd1_f ecopy).mono (by omega),
      by rw [hv_reg, huJP, hjP1_0], by rw [hv_reg, huZL]; simp, fun k _ => hv_reg k,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => by omega, fun _ _ _ h => by omega⟩

end RealProcess

end Papers.arxiv_2605_08588
