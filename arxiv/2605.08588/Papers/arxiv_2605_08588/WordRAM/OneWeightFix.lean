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

public import Papers.arxiv_2605_08588.WordRAM.BlockCallee

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Lemma 1 (`lem:one-weight-fix`): Full Blocked Uniform-Weight Detection

Implements **Lemma 1** (`lem:one-weight-fix`, `main.tex:405-412`, `466-468`) on the standard
Word RAM by partitioning arbitrary `Y` (`yLen` vertices) and `Z` (`zLen` vertices) into
`ceilDiv yLen s * ceilDiv zLen s` square blocks of side `s = |X|` and invoking `OneBlock.code mm`
on each pair of blocks.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace OneWeightFix

/-- Caller protocol registers (`0..14`: inputs `0..11`, output `rOut = 12`, witness `rWitX = 13`,
`rWitZ = 14`) and loop scratch registers (`15..22`), with the `FilteredBlockCallee r` bank
placed disjointly at `23 .. 23 + r + 14`. -/
abbrev callerRegs : ℕ := 23

/-- Total register count `callerRegs + (r + 15)` including the `FilteredBlockCallee r` bank. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + (r + 15)

theorem callerRegs_eq : callerRegs = 23 := rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + (r + 15) := rfl

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `3`: fixed uniform weight `wVal` of `X`. -/
abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `4`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `5`: size `s = |X|`. -/
abbrev rS {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `6`: base address of slice `X`. -/
abbrev rX {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `7`: base address of slice `Y`. -/
abbrev rYBase {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `8`: length `yLen` of slice `Y`. -/
abbrev rYLen {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `9`: base address of slice `Z`. -/
abbrev rZBase {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `10`: length `zLen` of slice `Z`. -/
abbrev rZLen {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `11`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `12`: sticky Boolean output flag `rOut`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `13`: candidate `x` witness endpoint. -/
abbrev rWitX {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `14`: candidate `z` witness endpoint. -/
abbrev rWitZ {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩

private abbrev rYOff {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
private abbrev rZOff {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
private abbrev rYRem {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
private abbrev rZRem {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
private abbrev rBLen {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩
private abbrev rCLen {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩
private abbrev rYCur {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩
private abbrev rZCur {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `blk.code`. -/
abbrev blockBank {r : ℕ} (k : Fin (r + 15)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem blockBank_injective {r : ℕ} : Function.Injective (blockBank (r := r)) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [blockBank] at hv
  exact Fin.ext (by omega)

theorem caller_ne_blockBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (r + 15)) : blockBank k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [blockBank] at hv
  omega

private def prepZLen {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZRem ← rZLen - rZOff;
  if rZRem < rS then [ rCLen ← rZRem ] else [ rCLen ← rS ];
  rZCur ← rZBase + rZOff ]

private def prepZCopy {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (blockBank (blkArg 0)) rN)⟫;
  ⟪.op (.copy (blockBank (blkArg 1)) rAdj)⟫;
  ⟪.op (.copy (blockBank (blkArg 2)) rWt)⟫;
  ⟪.op (.copy (blockBank (blkArg 3)) rW)⟫;
  ⟪.op (.copy (blockBank (blkArg 4)) rTarget)⟫;
  ⟪.op (.copy (blockBank (blkArg 5)) rS)⟫;
  ⟪.op (.copy (blockBank (blkArg 6)) rX)⟫;
  ⟪.op (.copy (blockBank (blkArg 7)) rYCur)⟫;
  ⟪.op (.copy (blockBank (blkArg 8)) rBLen)⟫;
  ⟪.op (.copy (blockBank (blkArg 9)) rZCur)⟫;
  ⟪.op (.copy (blockBank (blkArg 10)) rCLen)⟫;
  ⟪.op (.copy (blockBank (blkArg 11)) rMat)⟫;
  ⟪.op (.copy (blockBank (blkArg 12)) rOut)⟫;
  ⟪.op (.copy (blockBank (blkArg 13)) rWitX)⟫;
  ⟪.op (.copy (blockBank (blkArg 14)) rWitZ)⟫ ]

private def finZ {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rOut (blockBank (blkArg 12)))⟫;
  ⟪.op (.copy rWitX (blockBank (blkArg 13)))⟫;
  ⟪.op (.copy rWitZ (blockBank (blkArg 14)))⟫;
  rZOff ← rZOff + rS ]

private def zBody {r : ℕ} (blk : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepZLen⟫;
  ⟪prepZCopy⟫;
  ⟪blk.code.rename blockBank⟫;
  ⟪finZ⟫ ]

private def prepY {r : ℕ} : Code .standard (totalRegs r) := ram[
  rYRem ← rYLen - rYOff;
  if rYRem < rS then [ rBLen ← rYRem ] else [ rBLen ← rS ];
  rYCur ← rYBase + rYOff;
  rZOff ← #0 ]

private def yBody {r : ℕ} (blk : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepY⟫;
  while rZOff < rZLen do [ ⟪zBody blk⟫ ];
  rYOff ← rYOff + rS ]

/-- Full blocked Lemma 1 Word-RAM subroutine calling any `blk : FilteredBlockCallee r`.
Splits `Y` (`yLen` vertices) and `Z` (`zLen` vertices) into `ceilDiv yLen s * ceilDiv zLen s`
square blocks of side `s = |X|`. -/
def code {r : ℕ} (blk : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  rYOff ← #0;
  while rYOff < rYLen do [ ⟪yBody blk⟫ ] ]

private theorem time_bound_arith (s qY qZ tBlk : ℕ) (hs : 1 ≤ s) :
    1 + (qY * (6 + (qZ * (5 + (15 + (tBlk + 4)) + 2) + 2) + 1 + 2) + 2) ≤
      qY * qZ * (tBlk + 26 * (s * s)) + 12 * qY + 5 := by
  have hs1 : 1 ≤ s * s := by nlinarith
  have hle : tBlk + 26 ≤ tBlk + 26 * (s * s) := by omega
  have h1 : qY * qZ * (tBlk + 26) ≤ qY * qZ * (tBlk + 26 * (s * s)) :=
    Nat.mul_le_mul_left (qY * qZ) hle
  have hexp :
      1 + (qY * (6 + (qZ * (5 + (15 + (tBlk + 4)) + 2) + 2) + 1 + 2) + 2) =
      qY * qZ * (tBlk + 26) + 11 * qY + 3 := by ring
  omega

private structure RegsOK {r : ℕ}
    (n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase : ℕ)
    (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = adjBase
  hrWt : u.regs rWt = wtBase
  hrW : u.regs rW = wVal
  hrT : u.regs rTarget = S
  hrS : u.regs rS = s
  hrX : u.regs rX = xBase
  hrYB : u.regs rYBase = yBase
  hrYL : u.regs rYLen = yLen
  hrZB : u.regs rZBase = zBase
  hrZL : u.regs rZLen = zLen
  hrMat : u.regs rMat = matBase

private theorem RegsOK.of_agree
    {r n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase : ℕ}
    {u v : Data (totalRegs r)}
    (h : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase u)
    (hag : ∀ k : Fin (totalRegs r), k.val ≤ 11 → v.regs k = u.regs k) :
    RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase v where
  hrN := by rw [hag _ (by simp)]; exact h.hrN
  hrAdj := by rw [hag _ (by simp)]; exact h.hrAdj
  hrWt := by rw [hag _ (by simp)]; exact h.hrWt
  hrW := by rw [hag _ (by simp)]; exact h.hrW
  hrT := by rw [hag _ (by simp)]; exact h.hrT
  hrS := by rw [hag _ (by simp)]; exact h.hrS
  hrX := by rw [hag _ (by simp)]; exact h.hrX
  hrYB := by rw [hag _ (by simp)]; exact h.hrYB
  hrYL := by rw [hag _ (by simp)]; exact h.hrYL
  hrZB := by rw [hag _ (by simp)]; exact h.hrZB
  hrZL := by rw [hag _ (by simp)]; exact h.hrZL
  hrMat := by rw [hag _ (by simp)]; exact h.hrMat

private theorem exec_prepZLen
    {r w n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase yOff zOff bLen : ℕ}
    (p : Data (totalRegs r))
    (hReg : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase p)
    (hpYO : p.regs rYOff = yOff) (hpZO : p.regs rZOff = zOff)
    (hpBL : p.regs rBLen = bLen) (hpYC : p.regs rYCur = yBase + yOff)
    (hfZRem : Fits w (zLen - zOff)) (hfZCur : Fits w (zBase + zOff)) :
    ∃ q0 : Data (totalRegs r),
      ExecWithin w prepZLen p q0 5 ∧
      RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase q0 ∧
      q0.regs rYOff = yOff ∧ q0.regs rZOff = zOff ∧ q0.regs rBLen = bLen ∧
      q0.regs rYCur = yBase + yOff ∧ q0.regs rOut = p.regs rOut ∧
      q0.regs rWitX = p.regs rWitX ∧ q0.regs rWitZ = p.regs rWitZ ∧
      q0.regs rCLen = min (zLen - zOff) s ∧ q0.regs rZCur = zBase + zOff ∧
      q0.mem = p.mem := by
  have hne_sc : ∀ (k a : Fin (totalRegs r)), k.val ≤ 11 → 12 ≤ a.val → k ≠ a :=
    fun k a hk ha h => by subst h; omega
  by_cases hlt : zLen - zOff < s
  · have hc_eq : min (zLen - zOff) s = zLen - zOff := Nat.min_eq_left (by omega)
    refine WP.exists_execWithin ?_
    unfold prepZLen
    wram_exec [hReg.hrZL, hpZO, hReg.hrS, hReg.hrZB, hlt, hfZRem, hfZCur]
    refine ⟨hReg.of_agree fun k hk => by
        simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZCur hk (by simp)),
          Function.update_of_ne (hne_sc k rCLen hk (by simp)),
          Function.update_of_ne (hne_sc k rZRem hk (by simp))],
      by wram_simp [hpYO], by wram_simp [hpZO], by wram_simp [hpBL], by wram_simp [hpYC],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc_eq], by wram_simp, rfl⟩
  · have hc_eq : min (zLen - zOff) s = s := Nat.min_eq_right (by omega)
    refine WP.exists_execWithin ?_
    unfold prepZLen
    wram_exec [hReg.hrZL, hpZO, hReg.hrS, hReg.hrZB, hlt, hfZRem, hfZCur]
    refine ⟨hReg.of_agree fun k hk => by
        simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZCur hk (by simp)),
          Function.update_of_ne (hne_sc k rCLen hk (by simp)),
          Function.update_of_ne (hne_sc k rZRem hk (by simp))],
      by wram_simp [hpYO], by wram_simp [hpZO], by wram_simp [hpBL], by wram_simp [hpYC],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc_eq], by wram_simp, rfl⟩

private theorem exec_prepZCopy
    {r w n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase yOff zOff bLen cLen : ℕ}
    (q0 : Data (totalRegs r))
    (hReg : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase q0)
    (hYC : q0.regs rYCur = yBase + yOff) (hBL : q0.regs rBLen = bLen)
    (hZC : q0.regs rZCur = zBase + zOff) (hCL : q0.regs rCLen = cLen) :
    ∃ q : Data (totalRegs r),
      ExecWithin w prepZCopy q0 q 15 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = q0.regs k) ∧
      q.regs (blockBank (blkArg 0)) = n ∧
      q.regs (blockBank (blkArg 1)) = adjBase ∧
      q.regs (blockBank (blkArg 2)) = wtBase ∧
      q.regs (blockBank (blkArg 3)) = wVal ∧
      q.regs (blockBank (blkArg 4)) = S ∧
      q.regs (blockBank (blkArg 5)) = s ∧
      q.regs (blockBank (blkArg 6)) = xBase ∧
      q.regs (blockBank (blkArg 7)) = yBase + yOff ∧
      q.regs (blockBank (blkArg 8)) = bLen ∧
      q.regs (blockBank (blkArg 9)) = zBase + zOff ∧
      q.regs (blockBank (blkArg 10)) = cLen ∧
      q.regs (blockBank (blkArg 11)) = matBase ∧
      q.regs (blockBank (blkArg 12)) = q0.regs rOut ∧
      q.regs (blockBank (blkArg 13)) = q0.regs rWitX ∧
      q.regs (blockBank (blkArg 14)) = q0.regs rWitZ ∧
      q.mem = q0.mem := by
  have hne : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ k : Fin (r + 15), a ≠ blockBank k := fun a ha k h =>
    caller_ne_blockBank a ha k h.symm
  have hblk_ne : ∀ a b : Fin 15, a ≠ b →
      blockBank (r := r) (blkArg a) ≠ blockBank (blkArg b) := fun a b hab h =>
    hab (Fin.ext (by
      have hv := congrArg Fin.val (blockBank_injective h)
      simpa [blkArg_val] using hv))
  have h01 : blockBank (r := r) (blkArg 0) ≠ blockBank (blkArg 1) := hblk_ne 0 1 (by decide)
  have hr0 : q0.regs 0 = n := hReg.hrN
  have hr1 : q0.regs 1 = adjBase := hReg.hrAdj
  refine WP.exists_execWithin ?_
  unfold prepZCopy
  wram_exec []
  refine ⟨fun k hk => by simp only [Data.set_regs, Function.update_of_ne (hne k hk _)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    simp [callerRegs, h01, hblk_ne, hr0, hr1,
      hReg.hrWt, hReg.hrW, hReg.hrT, hReg.hrS, hReg.hrX,
      hYC, hBL, hZC, hCL, hReg.hrMat]

/-- Certified execution of `OneWeightFix.code blk`: solves Lemma 1 on arbitrary slices `X, Y, Z`
in `≤ ceilDiv yLen s * ceilDiv zLen s * (blk.time s + 26 * (s * s)) + 12 * ceilDiv yLen s + 5`
charged instructions, preserving all caller memory `< matBase` and all input protocol registers
(and threading witness endpoints `rWitX, rWitZ` when `blk.providesWitness = true`). -/
theorem exec {r w n s yLen zLen adjBase wtBase xBase yBase zBase matBase wVal S maxW : ℕ}
    (blk : FilteredBlockCallee r) (x : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin yLen → Fin n) (Z : Fin zLen → Fin n)
    (hs : 0 < s)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + s ≤ matBase) (hy_lt : yBase + yLen ≤ matBase)
    (hz_lt : zBase + zLen ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hwX : blk.providesWitness = true → ∀ i : Fin s, wt' (X i) = wVal)
    (hfit_mat : Fits w (matBase + 3 * (s * s) + s + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_blk : blk.widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrW : x.regs rW = wVal) (hrTarget : x.regs rTarget = S) (hrS : x.regs rS = s)
    (hrX : x.regs rX = xBase) (hrYBase : x.regs rYBase = yBase) (hrYLen : x.regs rYLen = yLen)
    (hrZBase : x.regs rZBase = zBase) (hrZLen : x.regs rZLen = zLen)
    (hrMat : x.regs rMat = matBase) (hrOut : x.regs rOut ≤ 1)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin s, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin yLen, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin zLen, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (code blk) x y
        (ceilDiv yLen s * ceilDiv zLen s * (blk.time s + 26 * (s * s)) +
          12 * ceilDiv yLen s + 5) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rW = wVal ∧ y.regs rTarget = S ∧ y.regs rS = s ∧
      y.regs rX = xBase ∧ y.regs rYBase = yBase ∧ y.regs rYLen = yLen ∧
      y.regs rZBase = zBase ∧ y.regs rZLen = zLen ∧ y.regs rMat = matBase ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ x.regs rOut = 1 ∨
        ∃ (i : Fin s) (j : Fin yLen) (k : Fin zLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      (blk.providesWitness = true → y.regs rOut = 1 →
        (x.regs rOut = 1 ∧ y.regs rWitX = x.regs rWitX ∧ y.regs rWitZ = x.regs rWitZ) ∨
        IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) ∧
      ∀ a < matBase, y.mem a = x.mem a := by
  let hasYBefore (yLim : ℕ) : Prop :=
    ∃ (i : Fin s) (j : Fin yLen) (k : Fin zLen), j.val < yLim ∧
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S
  let hasYSliceZBefore (yLo yHi zLim : ℕ) : Prop :=
    ∃ (i : Fin s) (j : Fin yLen) (k : Fin zLen), yLo ≤ j.val ∧ j.val < yHi ∧ k.val < zLim ∧
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S
  let witInv (u : Data (totalRegs r)) : Prop :=
    blk.providesWitness = true → u.regs rOut = 1 →
      (x.regs rOut = 1 ∧ u.regs rWitX = x.regs rWitX ∧ u.regs rWitZ = x.regs rWitZ) ∨
      IsValidTargetXZ G wt' S (u.regs rWitX) (u.regs rWitZ)
  let YInv (yOff : ℕ) (u : Data (totalRegs r)) : Prop :=
    RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase u ∧
    (∀ a < matBase, u.mem a = x.mem a) ∧
    u.regs rOut ≤ 1 ∧ (u.regs rOut = 1 ↔ x.regs rOut = 1 ∨ hasYBefore yOff) ∧ witInv u
  have hne_sc : ∀ (k a : Fin (totalRegs r)), k.val ≤ 11 → 12 ≤ a.val → k ≠ a :=
    fun k a hk ha h => by subst h; omega
  have hY_step : ∀ u, YInv (u.regs rYOff) u → u.regs rYOff < yLen →
      ∃ v, ExecWithin w (yBody blk) u v
          (6 + (ceilDiv zLen s * (5 + (15 + (blk.time s + 4)) + 2) + 2) + 1) ∧
        YInv (u.regs rYOff + s) v ∧ v.regs rYOff = u.regs rYOff + s := by
    intro u ⟨hReg, huMem, huOutLe, huOutIff, huWit⟩ hyOff_lt
    set yOff := u.regs rYOff
    have huYO : u.regs rYOff = yOff := rfl
    let bLen := min (yLen - yOff) s
    have hbLen_le : bLen ≤ s := Nat.min_le_right _ _
    have hbLen_y : yOff + bLen ≤ yLen := by
      have := Nat.min_le_left (yLen - yOff) s; omega
    have hfYRem : Fits w (yLen - yOff) := hfit_mat.of_le (by omega)
    have hfYCur : Fits w (yBase + yOff) := hfit_mat.of_le (by omega)
    let ZInv (zOff : ℕ) (p : Data (totalRegs r)) : Prop :=
      RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase p ∧
      p.regs rYOff = yOff ∧ p.regs rBLen = bLen ∧ p.regs rYCur = yBase + yOff ∧
      (∀ a < matBase, p.mem a = x.mem a) ∧ p.regs rOut ≤ 1 ∧
      (p.regs rOut = 1 ↔ x.regs rOut = 1 ∨ hasYBefore yOff ∨
        hasYSliceZBefore yOff (yOff + bLen) zOff) ∧ witInv p
    have hZ_init : ∃ p0, ExecWithin w prepY u p0 6 ∧ ZInv 0 p0 ∧ p0.regs rZOff = 0 := by
      by_cases hlt : yLen - yOff < s
      · have hb_eq : bLen = yLen - yOff := Nat.min_eq_left (by omega)
        refine WP.exists_execWithin ?_
        unfold prepY
        wram_exec [hReg.hrYL, huYO, hReg.hrS, hReg.hrYB, hlt, hfYRem, hfYCur]
        refine ⟨⟨hReg.of_agree fun k hk => by
            simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZOff hk (by simp)),
              Function.update_of_ne (hne_sc k rYCur hk (by simp)),
              Function.update_of_ne (hne_sc k rBLen hk (by simp)),
              Function.update_of_ne (hne_sc k rYRem hk (by simp))],
          by wram_simp [huYO], by wram_simp [hb_eq], by wram_simp, huMem,
          by wram_simp [huOutLe], ?_, ?_⟩, by wram_simp⟩
        · wram_simp [huOutIff, hasYSliceZBefore]; simp
        · dsimp only [witInv]; wram_simp; exact huWit
      · have hb_eq : bLen = s := Nat.min_eq_right (by omega)
        refine WP.exists_execWithin ?_
        unfold prepY
        wram_exec [hReg.hrYL, huYO, hReg.hrS, hReg.hrYB, hlt, hfYRem, hfYCur]
        refine ⟨⟨hReg.of_agree fun k hk => by
            simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZOff hk (by simp)),
              Function.update_of_ne (hne_sc k rYCur hk (by simp)),
              Function.update_of_ne (hne_sc k rBLen hk (by simp)),
              Function.update_of_ne (hne_sc k rYRem hk (by simp))],
          by wram_simp [huYO], by wram_simp [hb_eq], by wram_simp, huMem,
          by wram_simp [huOutLe], ?_, ?_⟩, by wram_simp⟩
        · wram_simp [huOutIff, hasYSliceZBefore]; simp
        · dsimp only [witInv]; wram_simp; exact huWit
    have hZ_step : ∀ p, ZInv (p.regs rZOff) p → p.regs rZOff < zLen →
        ∃ p', ExecWithin w (zBody blk) p p' (5 + (15 + (blk.time s + 4))) ∧
          ZInv (p.regs rZOff + s) p' ∧ p'.regs rZOff = p.regs rZOff + s := by
      intro p ⟨hpReg, hpYO, hpBL, hpYC, hpMem, hpOutLe, hpOutIff, hpWit⟩ hzOff_lt
      set zOff := p.regs rZOff
      have hpZO : p.regs rZOff = zOff := rfl
      let cLen := min (zLen - zOff) s
      have hcLen_le : cLen ≤ s := Nat.min_le_right _ _
      have hcLen_z : zOff + cLen ≤ zLen := by
        have := Nat.min_le_left (zLen - zOff) s; omega
      obtain ⟨q0, eq0, hq0Reg, hq0YO, hq0ZO, hq0BL, hq0YC, hq0Out, hq0WX, hq0WZ, hq0CL, hq0ZC,
          hq0Mem⟩ := exec_prepZLen p hpReg hpYO hpZO hpBL hpYC (hfit_mat.of_le (by omega))
            (hfit_mat.of_le (by omega))
      obtain ⟨q, eq, hqFrame, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12,
          hq13, hq14, hqMem⟩ := exec_prepZCopy q0 hq0Reg hq0YC hq0BL hq0ZC hq0CL
      let Ysub : Fin bLen → Fin n := fun j => Y ⟨yOff + j.val, by omega⟩
      let Zsub : Fin cLen → Fin n := fun k => Z ⟨zOff + k.val, by omega⟩
      have hq12' : (q.comap blockBank).regs (blkArg 12) = p.regs rOut := hq12.trans hq0Out
      have hq13' : (q.comap blockBank).regs (blkArg 13) = p.regs rWitX := hq13.trans hq0WX
      have hq14' : (q.comap blockBank).regs (blkArg 14) = p.regs rWitZ := hq14.trans hq0WZ
      obtain ⟨q2, eq2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq2OutLe, hq2OutIff, hq2Wit,
          hq2Mem⟩, hq2Frame⟩ :=
        ExecWithin.rename_post blockBank_injective
          (blk.exec w n adjBase wtBase wVal S s xBase (yBase + yOff) bLen (zBase + zOff) cLen
            matBase maxW (q.comap blockBank) G wt' X Ysub Zsub hs hbLen_le hcLen_le
            hadj_lt hwt_lt hx_lt (by omega) (by omega) hwt_le hwVal_le hwX hfit_mat hfit_wt hw_blk
            hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq10 hq11 (hq12' ▸ hpOutLe)
            (fun u v => by
              change q.mem _ = _
              have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              rw [hqMem, hq0Mem, hpMem _ (by have := v.isLt; omega)]
              exact hmAdj u v)
            (fun v => by
              change q.mem _ = _; rw [hqMem, hq0Mem, hpMem _ (by have := v.isLt; omega)]
              exact hmWt v)
            (fun i => by
              change q.mem _ = _; rw [hqMem, hq0Mem, hpMem _ (by have := i.isLt; omega)]
              exact hmX i)
            (fun j => by
              change q.mem _ = _
              rw [hqMem, hq0Mem, hpMem _ (by have := j.isLt; omega), Nat.add_assoc]
              exact hmY ⟨yOff + j.val, by omega⟩)
            (fun k => by
              change q.mem _ = _
              rw [hqMem, hq0Mem, hpMem _ (by have := k.isLt; omega), Nat.add_assoc]
              exact hmZ ⟨zOff + k.val, by omega⟩))
      have hq2Eq : ∀ k : Fin (totalRegs r), k.val < callerRegs → q2.regs k = q0.regs k :=
        fun k hk => by rw [hq2Frame k (caller_ne_blockBank k hk), hqFrame k hk]
      have hq2Reg : RegsOK n adjBase wtBase wVal S s xBase yBase yLen zBase zLen matBase q2 :=
        hq0Reg.of_agree fun k hk => hq2Eq k (by unfold callerRegs; omega)
      have hq2YO : q2.regs rYOff = yOff := by rw [hq2Eq _ (by simp [callerRegs]), hq0YO]
      have hq2ZO : q2.regs rZOff = zOff := by rw [hq2Eq _ (by simp [callerRegs]), hq0ZO]
      have hq2BL : q2.regs rBLen = bLen := by rw [hq2Eq _ (by simp [callerRegs]), hq0BL]
      have hq2YC : q2.regs rYCur = yBase + yOff := by rw [hq2Eq _ (by simp [callerRegs]), hq0YC]
      have hq2Mem' : ∀ a < matBase, q2.mem a = x.mem a := fun a ha => by
        have h1 : q2.mem a = q.mem a := hq2Mem a ha
        rw [h1, hqMem, hq0Mem]; exact hpMem a ha
      have hfZO' : Fits w (zOff + s) := hfit_mat.of_le (by omega)
      have hfinZ : ∃ p', ExecWithin w finZ q2 p' 4 ∧
          ZInv (zOff + s) p' ∧ p'.regs rZOff = zOff + s := by
        refine WP.exists_execWithin ?_
        unfold finZ
        wram_exec [hq2ZO, hq2Reg.hrS, hfZO']
        refine ⟨⟨hq2Reg.of_agree fun k hk => by
            simp only [Data.set_regs, Function.update_of_ne (hne_sc k rZOff hk (by simp)),
              Function.update_of_ne (hne_sc k rWitZ hk (by simp)),
              Function.update_of_ne (hne_sc k rWitX hk (by simp)),
              Function.update_of_ne (hne_sc k rOut hk (by simp))],
          by wram_simp [hq2YO], by wram_simp [hq2BL], by wram_simp [hq2YC],
          hq2Mem', by wram_simp; exact hq2OutLe, ?_, ?_⟩, by wram_simp⟩
        · wram_simp
          rw [hq12'] at hq2OutIff
          change (q2.comap blockBank).regs (blkArg 12) = 1 ↔ _
          rw [hq2OutIff, hpOutIff]
          constructor
          · rintro ((h | h | ⟨i, j, k, hj1, hj2, hk, h1, h2, h3, h4⟩) | ⟨i, j, k, h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨i, j, k, hj1, hj2, by omega, h1, h2, h3, h4⟩)
            · exact Or.inr (Or.inr ⟨i, ⟨yOff + j.val, by omega⟩, ⟨zOff + k.val, by omega⟩,
                by simp, by dsimp; omega, by dsimp; have := k.isLt; omega, h1, h2, h3, h4⟩)
          · rintro (h | h | ⟨i, j, k, hj1, hj2, hk, h1, h2, h3, h4⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · by_cases hklo : k.val < zOff
              · exact Or.inl (Or.inr (Or.inr ⟨i, j, k, hj1, hj2, hklo, h1, h2, h3, h4⟩))
              · have hk_sub : k.val - zOff < cLen :=
                  Nat.lt_min.mpr ⟨by have := k.isLt; omega, by omega⟩
                refine Or.inr ⟨i, ⟨j.val - yOff, by omega⟩, ⟨k.val - zOff, hk_sub⟩, ?_, ?_, ?_, ?_⟩
                all_goals
                  have hjEq : (⟨yOff + (j.val - yOff), by omega⟩ : Fin yLen) = j :=
                    Fin.ext (by dsimp; omega)
                  have hkEq : (⟨zOff + (k.val - zOff), by omega⟩ : Fin zLen) = k :=
                    Fin.ext (by dsimp; omega)
                  simpa [Ysub, Zsub, hjEq, hkEq]
        · dsimp only [witInv]; wram_simp
          intro hprov h12
          rcases hq2Wit hprov h12 with ⟨hOut, hWX, hWZ⟩ | hxz
          · rw [hq12'] at hOut
            rw [hq13'] at hWX
            rw [hq14'] at hWZ
            dsimp only [Data.comap_regs] at hWX hWZ
            rcases hpWit hprov hOut with ⟨h0, h1, h2⟩ | hxz'
            · exact Or.inl ⟨h0, hWX.trans h1, hWZ.trans h2⟩
            · rw [hWX, hWZ]; exact Or.inr hxz'
          · exact Or.inr hxz
      obtain ⟨p', ep', hp', hp'ZO⟩ := hfinZ
      unfold zBody
      exact ⟨p', eq0.seq (eq.seq (eq2.seq ep')), hp', hp'ZO⟩
    obtain ⟨p0, ep0, hp0, hp0ZO⟩ := hZ_init
    obtain ⟨p1, ep1, hp1, hp1Lim⟩ := execWithin_while_step ZInv hs (fun _ h => h.1.hrZL)
      hZ_step (hp0ZO ▸ hp0)
    obtain ⟨h1Reg, h1YO, _, _, h1Mem, h1OutLe, h1OutIff, h1Wit⟩ := hp1
    have hfYO' : Fits w (yOff + s) := hfit_mat.of_le (by omega)
    have hfinY : ∃ v, ExecWithin w
        (ram[ rYOff ← rYOff + rS ] : Code .standard (totalRegs r)) p1 v 1 ∧
        YInv (yOff + s) v ∧ v.regs rYOff = yOff + s := by
      refine WP.exists_execWithin ?_
      wram_exec [h1YO, h1Reg.hrS, hfYO']
      refine ⟨⟨h1Reg.of_agree fun k hk => by
          simp only [Data.set_regs, Function.update_of_ne (hne_sc k rYOff hk (by simp))],
        h1Mem, by wram_simp [h1OutLe], ?_, ?_⟩, by wram_simp⟩
      · wram_simp [h1OutIff]
        constructor
        · rintro (h | ⟨i, j, k, hj, h1, h2, h3, h4⟩ | ⟨i, j, k, _, hj2, _, h1, h2, h3, h4⟩)
          · exact Or.inl h
          · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
          · exact Or.inr ⟨i, j, k, by omega, h1, h2, h3, h4⟩
        · rintro (h | ⟨i, j, k, hj, h1, h2, h3, h4⟩)
          · exact Or.inl h
          · by_cases hjlo : j.val < yOff
            · exact Or.inr (Or.inl ⟨i, j, k, hjlo, h1, h2, h3, h4⟩)
            · have hj_sub : j.val - yOff < bLen :=
                Nat.lt_min.mpr ⟨by have := j.isLt; omega, by omega⟩
              exact Or.inr (Or.inr ⟨i, j, k, by omega, by omega, by have := k.isLt; omega,
                h1, h2, h3, h4⟩)
      · dsimp only [witInv]; wram_simp; exact h1Wit
    obtain ⟨v, ev, hv, hvYO⟩ := hfinY
    unfold yBody
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0ZO]; simp only [Nat.sub_zero]; omega),
      hv, hvYO⟩
  have hY_init : ∃ u0, ExecWithin w
      (ram[ rYOff ← #0 ] : Code .standard (totalRegs r)) x u0 1 ∧
      YInv 0 u0 ∧ u0.regs rYOff = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec []
    refine ⟨⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrW],
      by wram_simp [hrTarget], by wram_simp [hrS], by wram_simp [hrX], by wram_simp [hrYBase],
      by wram_simp [hrYLen], by wram_simp [hrZBase], by wram_simp [hrZLen], by wram_simp [hrMat]⟩,
      fun _ _ => rfl, by wram_simp [hrOut], ?_, ?_⟩, by wram_simp⟩
    · wram_simp [hasYBefore]; simp
    · dsimp only [witInv]; wram_simp; intro _ h; exact Or.inl h
  obtain ⟨u0, eu0, hu0, hu0YO⟩ := hY_init
  obtain ⟨y, ey, hy, hyLim⟩ := execWithin_while_step YInv hs (fun _ h => h.1.hrYL)
    hY_step (hu0YO ▸ hu0)
  obtain ⟨yReg, hyMem, hyOutLe, hyOutIff, hyWit⟩ := hy
  have hy_iff : hasYBefore (y.regs rYOff) ↔
      ∃ (i : Fin s) (j : Fin yLen) (k : Fin zLen),
        G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
        wVal + wt' (Y j) + wt' (Z k) = S := by
    constructor
    · rintro ⟨i, j, k, _, h1, h2, h3, h4⟩; exact ⟨i, j, k, h1, h2, h3, h4⟩
    · rintro ⟨i, j, k, h1, h2, h3, h4⟩; exact ⟨i, j, k, by have := j.isLt; omega, h1, h2, h3, h4⟩
  unfold code
  refine ⟨y, (eu0.seq ey).mono ?_, yReg.hrN, yReg.hrAdj, yReg.hrWt, yReg.hrW, yReg.hrT, yReg.hrS,
    yReg.hrX, yReg.hrYB, yReg.hrYL, yReg.hrZB, yReg.hrZL, yReg.hrMat,
    hyOutLe, hyOutIff.trans (or_congr_right hy_iff), hyWit, hyMem⟩
  rw [hu0YO]
  simp only [Nat.sub_zero]
  exact time_bound_arith s (ceilDiv yLen s) (ceilDiv zLen s) (blk.time s) hs

end OneWeightFix

end Papers.arxiv_2605_08588
