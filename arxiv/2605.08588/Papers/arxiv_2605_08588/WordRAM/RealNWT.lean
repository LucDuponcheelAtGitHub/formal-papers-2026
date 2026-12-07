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

public import Papers.arxiv_2605_08588.WordRAM.RealProcess

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Real-RAM End-to-End Algorithm (`RealNWT`)

Assembles the full executable deterministic `Cslib.GenericRAM.Algebraic.real` algorithm for
**Section 4 — Real Weights** (`main.tex:495-499`):

1. **`RealNWT.code mm`** and **`RealNWT.program mm`**: parses `realDataInit (encodeRealNWT n G wt)`,
   sorts and groups exact real vertex weights via `RealSortAndGroup.code` (`RealCond.rLt` /
   `RealCond.rEq`), and loops over all `rIdx < d` invoking `RealProcess.code mm` (`RealMMCallee`).
2. **`theorem_real_weights_program`**: under Assumption 2 (`IsMMMonotone mm.time`) and `1 ≤ n` at
   logarithmic word width `w ≥ max 2 mm.widthCoeff * ⌈log₂ (4 n² + 10 n + |code| + 10)⌉`,
   `RealNWT.program mm` halts cleanly via `GenericRAM.Executes` in at most `980 * mm.time n`
   unit-time instructions with `.inl b` (`b ≤ 1`, `b = 1 ↔ HasZeroTriangle G wt`).
3. **`theorem_real_weights_unconditional_program`**: Footnote 1 unconditional bound without
   monotonicity, running in `≤ (ns.map mm.time).sum + 980 * n ^ 2` instructions for a list `ns`
   of square matrix sizes satisfying `(ns.map (· ^ 2)).sum ≤ 4 * n ^ 2`.
4. **`theorem_real_weights_naive_witness`**: concrete unconditional non-vacuity witness on `K₃`
   with irrational real vertex weights `(-√2, 2√2, -√2)` using `naiveRealMMCallee`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM

/-! ### 1. Summation Helpers over `RealWeightGroups` -/

theorem RealWeightGroups.sum_range_mm_monotone {n d : ℕ} {wt : Fin n → ℝ}
    {pb ub fb sb : ℕ} {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem)
    {MM : ℕ → ℕ} (hMM : IsMMMonotone MM) (hn : 1 ≤ n) :
    (Finset.range d).sum (fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * MM f
        else 0) ≤ MM n := by
  have hmul :
      ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * MM f
        else 0) * n ≤ n * MM n := by
    rw [Finset.sum_mul]
    calc (Finset.range d).sum (fun i =>
            (if hi : i < d then
              let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
              (n / f) * MM f
            else 0) * n)
      _ ≤ (Finset.range d).sum (fun i =>
            (if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) * MM n) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i < d := Finset.mem_range.mp hi
          simp only [hid, ↓reduceDIte]
          have hf1 : 1 ≤ wg.freq[i]'(by rw [wg.freq_len]; exact hid) := wg.freq_pos i hid
          have hfn : wg.freq[i]'(by rw [wg.freq_len]; exact hid) ≤ n := by
            have := wg.start_add_le i hid; omega
          exact hMM.natDiv_mul_le hf1 hfn
      _ = ((Finset.range d).sum fun i =>
            if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) * MM n := by
          rw [Finset.sum_mul]
      _ = n * MM n := by rw [wg.sum_freq]
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hmul) (by omega)

theorem RealWeightGroups.sum_range_div_mul_sq_le {n d : ℕ} {wt : Fin n → ℝ}
    {pb ub fb sb : ℕ} {mem : ℕ → ℕ ⊕ ℝ}
    (wg : RealWeightGroups n d wt pb ub fb sb mem) :
    (Finset.range d).sum (fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
        (n / f) * (f * f)
      else 0) ≤ n * n := by
  calc (Finset.range d).sum (fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * (f * f)
        else 0)
    _ ≤ (Finset.range d).sum (fun i =>
          n * (if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hid : i < d := Finset.mem_range.mp hi
        simp only [hid, ↓reduceDIte]
        have hdiv := Nat.div_mul_le_self n (wg.freq[i]'(by rw [wg.freq_len]; exact hid))
        calc (n / wg.freq[i]'(by rw [wg.freq_len]; exact hid)) *
              (wg.freq[i]'(by rw [wg.freq_len]; exact hid) *
                wg.freq[i]'(by rw [wg.freq_len]; exact hid))
          _ = (n / wg.freq[i]'(by rw [wg.freq_len]; exact hid) *
                wg.freq[i]'(by rw [wg.freq_len]; exact hid)) *
                wg.freq[i]'(by rw [wg.freq_len]; exact hid) := by ring
          _ ≤ n * wg.freq[i]'(by rw [wg.freq_len]; exact hid) :=
              Nat.mul_le_mul_right _ hdiv
    _ = n * ((Finset.range d).sum fun i =>
          if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) := by
        rw [Finset.mul_sum]
    _ = n * n := by rw [wg.sum_freq]

/-! ### 2. `RealNWT` Register Layout & Program Construction -/

namespace RealNWT

/-- Number of caller registers (`0..14`). -/
abbrev callerRegs : ℕ := 15
/-- Total register count `callerRegs + RealProcess.totalRegs r`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + RealProcess.totalRegs r

theorem callerRegs_eq : callerRegs = 15 := rfl
theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + RealProcess.totalRegs r := rfl

private abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
private abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
private abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
private abbrev rWork {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
private abbrev rD {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
private abbrev rUniqW {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
private abbrev rFreq {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
private abbrev rStart {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
private abbrev rYBuf {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
private abbrev rZBuf {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
private abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
private abbrev rR {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Output register `12`: holds `.inl 1` iff `(G, wt)` has a zero-weight triangle, else `.inl 0`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
private abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
private abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `RealSortAndGroup.code` (`Fin 16`). -/
abbrev sgBank {r : ℕ} (k : Fin 16) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    rw [totalRegs_eq, callerRegs_eq, RealProcess.totalRegs_eq, RealProcess.callerRegs_eq]
    have := k.isLt; omega⟩

/-- Disjoint register bank for `RealProcess.code mm`. -/
abbrev rpBank {r : ℕ} (k : Fin (RealProcess.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem sgBank_injective {r : ℕ} : Function.Injective (sgBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [sgBank] at hv; exact Fin.ext (by omega)

theorem rpBank_injective {r : ℕ} : Function.Injective (rpBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [rpBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_sgBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin 16) : sgBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [sgBank] at hv; omega

theorem caller_ne_rpBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (RealProcess.totalRegs r)) : rpBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [rpBank] at hv; omega

private def parseCode {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (RealOp.wConst rTmp 1))
  (.seq (.op (.load rN rTmp))
  (.seq (.op (RealOp.wConst rWt 2))
  (.seq (.op (RealOp.wAdd rAdj rWt rN))
  (.seq (.op (RealOp.wMul rTmp rN rN))
  (.seq (.op (RealOp.wAdd rWork rAdj rTmp))
  (.seq (.op (RealOp.wConst rOne 1))
  (.seq (.op (RealOp.wConst rOut 0))
  (.seq (.op (RealOp.wConst rR 0))
  (.seq (.op (.copy (sgBank RealSortAndGroup.rN) rN))
  (.seq (.op (.copy (sgBank RealSortAndGroup.rWt) rWt))
        (.op (.copy (sgBank RealSortAndGroup.rWork) rWork))))))))))))

private def postSG {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (.copy rD (sgBank RealSortAndGroup.rD)))
  (.seq (.op (RealOp.wAdd rUniqW rWork rN))
  (.seq (.op (RealOp.wAdd rFreq rUniqW rN))
  (.seq (.op (RealOp.wAdd rStart rFreq rN))
  (.seq (.op (RealOp.wAdd rYBuf rStart rN))
  (.seq (.op (RealOp.wAdd rZBuf rYBuf rN))
        (.op (RealOp.wAdd rMat rZBuf rN)))))))

private def sgPrefix {r : ℕ} : RealCode (totalRegs r) :=
  .seq parseCode
  (.seq (RealSortAndGroup.code.rename sgBank)
        postSG)

private def prepRP {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (.copy (rpBank RealProcess.rN) rN))
  (.seq (.op (.copy (rpBank RealProcess.rAdj) rAdj))
  (.seq (.op (.copy (rpBank RealProcess.rWt) rWt))
  (.seq (.op (.copy (rpBank RealProcess.rD) rD))
  (.seq (.op (.copy (rpBank RealProcess.rPerm) rWork))
  (.seq (.op (.copy (rpBank RealProcess.rUniqW) rUniqW))
  (.seq (.op (.copy (rpBank RealProcess.rFreq) rFreq))
  (.seq (.op (.copy (rpBank RealProcess.rStart) rStart))
  (.seq (.op (.copy (rpBank RealProcess.rYBuf) rYBuf))
  (.seq (.op (.copy (rpBank RealProcess.rZBuf) rZBuf))
  (.seq (.op (.copy (rpBank RealProcess.rMat) rMat))
  (.seq (.op (.copy (rpBank RealProcess.rR) rR))
        (.op (.copy (rpBank RealProcess.rOut) rOut)))))))))))))

private def finRP {r : ℕ} : RealCode (totalRegs r) :=
  .seq (.op (.copy rOut (rpBank RealProcess.rOut)))
       (.op (RealOp.wAdd rR rR rOne))

private def rBody {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq prepRP
  (.seq ((RealProcess.code mm).rename rpBank)
        finRP)

/-- Structured `Cslib.GenericRAM.Algebraic.real` algorithm for **Section 4 — Real Weights**
(`main.tex:495-499`). -/
def code {r : ℕ} (mm : RealMMCallee r) : RealCode (totalRegs r) :=
  .seq sgPrefix
       (.loop (RealCond.wLt rR rD) (rBody mm))

/-- Compiled flat `Algebraic.real` program for **Section 4 — Real Weights**. -/
def program {r : ℕ} (mm : RealMMCallee r) : RealProgram (totalRegs r) :=
  (code mm).program rOut

/-! ### 3. Width Helpers and Stage Execution Lemmas -/

private theorem width_fits_all {r w n : ℕ} (mm : RealMMCallee r) (hn : 1 ≤ n)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + (code mm).size + 10) ≤ w) :
    4 * (n * n) + 8 * n + 4 < 2 ^ w ∧
    mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 8 * n + 4) ≤ w ∧
    (code mm).size < 2 ^ w := by
  let M := 4 * (n * n) + 10 * n + (code mm).size + 10
  have hM2 : 2 ≤ M := by omega
  have h1 : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by decide) hM2
  have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by decide) M
  have hc_le : Nat.clog 2 M ≤ w := by
    have hcoeff : 1 ≤ max 2 mm.widthCoeff := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
    exact le_trans (Nat.le_mul_of_pos_left _ hcoeff) hw
  have hpow : 2 ^ Nat.clog 2 M ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hc_le
  have hM_pow : M ≤ 2 ^ w := hM_le.trans hpow
  have hmm_clog : mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 8 * n + 4) ≤ w := by
    have hmono : Nat.clog 2 (4 * (n * n) + 8 * n + 4) ≤ Nat.clog 2 M :=
      Nat.clog_mono_right 2 (by omega)
    calc mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 8 * n + 4)
      _ ≤ mm.widthCoeff * Nat.clog 2 M := Nat.mul_le_mul_left _ hmono
      _ ≤ max 2 mm.widthCoeff * Nat.clog 2 M := Nat.mul_le_mul_right _ (le_max_right _ _)
      _ ≤ w := hw
  refine ⟨by omega, hmm_clog, by omega⟩

private abbrev weightGroups_reframe {n d workBase : ℕ} {wt : Fin n → ℝ}
    {m0 m1 : ℕ → ℕ ⊕ ℝ}
    (wg0 : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
      (workBase + 3 * n) m0)
    (hEq : ∀ a < workBase + 4 * n, m1 a = m0 a) :
    RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
      (workBase + 3 * n) m1 :=
  { wg0 with
    perm_mem := fun i hi => by
      rw [hEq (workBase + i) (by omega), wg0.perm_mem i hi]
    uniqW_mem := fun i hi => by
      have hd := wg0.hd_le
      rw [hEq (workBase + n + i) (by omega), wg0.uniqW_mem i hi]
    freq_mem := fun i hi => by
      have hd := wg0.hd_le
      rw [hEq (workBase + 2 * n + i) (by omega), wg0.freq_mem i hi]
    start_mem := fun i hi => by
      have hd := wg0.hd_le
      rw [hEq (workBase + 3 * n + i) (by omega), wg0.start_mem i hi] }

private theorem exec_sgPrefix {r w n : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (hn : 1 ≤ n) (hfit : 4 * (n * n) + 8 * n + 4 < 2 ^ w) :
    let x0 : RealData (totalRegs r) := realDataInit (encodeRealNWT n G wt)
    let workBase := 2 + n + n * n
    ∃ (u : RealData (totalRegs r)) (d : ℕ)
      (_wg0 : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
        (workBase + 3 * n) u.mem),
      RealExecWithin w sgPrefix x0 u (15 * (n * n) + 35 * n + 44) ∧
      u.regs rN = .inl n ∧ u.regs rAdj = .inl (2 + n) ∧ u.regs rWt = .inl 2 ∧
      u.regs rWork = .inl workBase ∧ u.regs rD = .inl d ∧
      u.regs rUniqW = .inl (workBase + n) ∧ u.regs rFreq = .inl (workBase + 2 * n) ∧
      u.regs rStart = .inl (workBase + 3 * n) ∧ u.regs rYBuf = .inl (workBase + 4 * n) ∧
      u.regs rZBuf = .inl (workBase + 5 * n) ∧ u.regs rMat = .inl (workBase + 6 * n) ∧
      u.regs rR = .inl 0 ∧ u.regs rOne = .inl 1 ∧ u.regs rOut = .inl 0 ∧
      1 ≤ d ∧ d ≤ n ∧
      (∀ a b : Fin n, u.mem (2 + n + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0)) ∧
      (∀ v : Fin n, u.mem (2 + n * 0 + v.val) = .inr (wt v)) := by
  classical
  let x0 : RealData (totalRegs r) := realDataInit (encodeRealNWT n G wt)
  let workBase := 2 + n + n * n
  have hinit := init_encodeRealNWT (r := totalRegs r) n G wt
  have hnf : n < 2 ^ w := by have : n ≤ n * n := Nat.le_mul_self n; omega
  have h0f : 0 < 2 ^ w := by omega
  have h1f : 1 < 2 ^ w := by omega
  have h2f : 2 < 2 ^ w := by omega
  have hnnf : n * n < 2 ^ w := by omega
  have hadjf : 2 + n < 2 ^ w := by omega
  have hwbf : workBase < 2 ^ w := by dsimp only [workBase]; omega
  -- Phase 1: `parseCode` (12 steps)
  have p1 := RealExecWithin.wConst (w := w) (k := 1) x0 rTmp h1f
  let x1 := x0.set rTmp (.inl 1)
  have p2 := RealExecWithin.load (w := w) x1 rN rTmp (by dsimp only [x1]; rw [real_set_eq]) h1f
    (by change Algebraic.admissible w (x0.mem 1) = true
        rw [hinit.2.1]; simp [Algebraic.admissible, hnf])
  let x2 := x1.set rN (x1.mem 1)
  have hx2N : x2.regs rN = .inl n := by dsimp only [x2, x1]; rw [real_set_eq]; exact hinit.2.1
  have p3 := RealExecWithin.wConst (w := w) (k := 2) x2 rWt h2f
  let x3 := x2.set rWt (.inl 2)
  have p4 := RealExecWithin.wAdd (w := w) x3 rAdj rWt rN
    (by dsimp only [x3]; rw [real_set_eq])
    (by dsimp only [x3]; rw [real_set_ne, hx2N])
    h2f hnf hadjf
  let x4 := x3.set rAdj (.inl (2 + n))
  have hx4N : x4.regs rN = .inl n := by dsimp only [x4, x3]; rw [real_set_ne, real_set_ne, hx2N]
  have p5 := RealExecWithin.wMul (w := w) x4 rTmp rN rN hx4N hx4N hnf hnf hnnf
  let x5 := x4.set rTmp (.inl (n * n))
  have p6 := RealExecWithin.wAdd (w := w) x5 rWork rAdj rTmp
    (by dsimp only [x5]; rw [real_set_ne]; dsimp only [x4]; rw [real_set_eq])
    (by dsimp only [x5]; rw [real_set_eq])
    hadjf hnnf hwbf
  let x6 := x5.set rWork (.inl workBase)
  have p7 := RealExecWithin.wConst (w := w) (k := 1) x6 rOne h1f
  let x7 := x6.set rOne (.inl 1)
  have p8 := RealExecWithin.wConst (w := w) (k := 0) x7 rOut h0f
  let x8 := x7.set rOut (.inl 0)
  have p9 := RealExecWithin.wConst (w := w) (k := 0) x8 rR h0f
  let x9 := x8.set rR (.inl 0)
  have hx9N : x9.regs rN = .inl n := by
    dsimp only [x9, x8, x7, x6, x5]; rw [real_set_ne, real_set_ne, real_set_ne,
      real_set_ne, real_set_ne, hx4N]
  have hx9Wt : x9.regs rWt = .inl 2 := by
    dsimp only [x9, x8, x7, x6, x5, x4, x3]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
      real_set_ne _ _ (by
        intro h; have hv := congrArg Fin.val h; dsimp only [rWt, rAdj] at hv
        exact absurd hv (by decide)), real_set_eq]
  have hx9Work : x9.regs rWork = .inl workBase := by
    dsimp only [x9, x8, x7, x6]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_eq]
  have p10 := RealExecWithin.copy (w := w) x9 (sgBank RealSortAndGroup.rN) rN
    (by rw [hx9N]; simp [Algebraic.admissible, hnf])
  let x10 := x9.set (sgBank RealSortAndGroup.rN) (x9.regs rN)
  have hx10Wt : x10.regs rWt = .inl 2 := by
    dsimp only [x10]
    rw [real_set_ne _ _ (caller_ne_sgBank rWt (by simp [callerRegs]) _).symm, hx9Wt]
  have p11 := RealExecWithin.copy (w := w) x10 (sgBank RealSortAndGroup.rWt) rWt
    (by rw [hx10Wt]; simp [Algebraic.admissible, h2f])
  let x11 := x10.set (sgBank RealSortAndGroup.rWt) (x10.regs rWt)
  have hx11Work : x11.regs rWork = .inl workBase := by
    dsimp only [x11, x10]
    rw [real_set_ne _ _ (caller_ne_sgBank rWork (by simp [callerRegs]) _).symm,
      real_set_ne _ _ (caller_ne_sgBank rWork (by simp [callerRegs]) _).symm, hx9Work]
  have p12 := RealExecWithin.copy (w := w) x11 (sgBank RealSortAndGroup.rWork) rWork
    (by rw [hx11Work]; simp [Algebraic.admissible, hwbf])
  let x12 := x11.set (sgBank RealSortAndGroup.rWork) (x11.regs rWork)
  have eParse : RealExecWithin w parseCode x0 x12 12 := by
    unfold parseCode
    exact p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq
      (p7.seq (p8.seq (p9.seq (p10.seq (p11.seq p12))))))))))
  have hx12Mem : x12.mem = x0.mem := rfl
  have hx12_keep : ∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rTmp →
      x12.regs k = x9.regs k := fun k hk htmp => by
    dsimp only [x12, x11, x10]
    rw [real_set_ne _ _ (caller_ne_sgBank k hk _).symm,
      real_set_ne _ _ (caller_ne_sgBank k hk _).symm,
      real_set_ne _ _ (caller_ne_sgBank k hk _).symm]
  have hx12N : x12.regs rN = .inl n := by rw [hx12_keep _ (by simp [callerRegs]) (by simp), hx9N]
  have hx12Adj : x12.regs rAdj = .inl (2 + n) := by
    rw [hx12_keep _ (by simp [callerRegs]) (by simp)]
    dsimp only [x9, x8, x7, x6, x5, x4]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_eq]
  have hx12Wt : x12.regs rWt = .inl 2 := by rw [hx12_keep _ (by simp [callerRegs]) (by simp), hx9Wt]
  have hx12Work : x12.regs rWork = .inl workBase := by
    rw [hx12_keep _ (by simp [callerRegs]) (by simp), hx9Work]
  have hx12R : x12.regs rR = .inl 0 := by
    rw [hx12_keep _ (by simp [callerRegs]) (by simp)]; dsimp only [x9]; rw [real_set_eq]
  have hx121 : x12.regs rOne = .inl 1 := by
    rw [hx12_keep _ (by simp [callerRegs]) (by simp)]
    dsimp only [x9, x8, x7]; rw [real_set_ne, real_set_ne, real_set_eq]
  have hx12Out : x12.regs rOut = .inl 0 := by
    rw [hx12_keep _ (by simp [callerRegs]) (by simp)]
    dsimp only [x9, x8]; rw [real_set_ne, real_set_eq]
  -- Phase 2: `RealSortAndGroup.code`
  have hdisj : 2 + n ≤ workBase := by dsimp only [workBase]; omega
  have hfit_sg : workBase + 4 * n + 2 < 2 ^ w := by dsimp only [workBase]; omega
  have hsgn : (⟨x12.regs ∘ sgBank, x12.mem⟩ : RealData 16).regs RealSortAndGroup.rN = .inl n := by
    change x12.regs (sgBank RealSortAndGroup.rN) = .inl n
    dsimp only [x12, x11, x10]
    rw [real_set_ne _ _ (by intro h; exact absurd (sgBank_injective h) (by decide)),
      real_set_ne _ _ (by intro h; exact absurd (sgBank_injective h) (by decide)),
      real_set_eq, hx9N]
  have hsgwt : (⟨x12.regs ∘ sgBank, x12.mem⟩ : RealData 16).regs RealSortAndGroup.rWt = .inl 2 := by
    change x12.regs (sgBank RealSortAndGroup.rWt) = .inl 2
    dsimp only [x12, x11]
    rw [real_set_ne _ _ (by intro h; exact absurd (sgBank_injective h) (by decide)),
      real_set_eq, hx10Wt]
  have hsgwk :
      (⟨x12.regs ∘ sgBank, x12.mem⟩ : RealData 16).regs RealSortAndGroup.rWork = .inl workBase := by
    change x12.regs (sgBank RealSortAndGroup.rWork) = .inl workBase
    dsimp only [x12]; rw [real_set_eq, hx11Work]
  obtain ⟨u1, eu1, hu1_pair, hu1_frame⟩ :=
    RealExecWithin.rename_post (P := fun y =>
      ∃ (d : ℕ) (wg : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
        (workBase + 3 * n) y.mem),
        RealExecWithin w RealSortAndGroup.code ⟨x12.regs ∘ sgBank, x12.mem⟩ y
          (15 * (n * n) + 35 * n + 25) ∧
        y.regs RealSortAndGroup.rD = .inl d ∧ 1 ≤ d ∧ d ≤ n ∧
        ∀ a < workBase, y.mem a = x12.mem a)
      sgBank_injective
      (by obtain ⟨y, d, wg, ey, _, _, _, hyD, hd1, hdn, hyMem⟩ :=
            RealSortAndGroup.exec ⟨x12.regs ∘ sgBank, x12.mem⟩ wt hn hdisj hfit_sg
              hsgn hsgwt hsgwk (fun v => by rw [hx12Mem]; exact hinit.2.2.1 v)
          exact ⟨y, ey, d, wg, ey, hyD, hd1, hdn, hyMem⟩)
  obtain ⟨d, wg, _, hu1D, hd1, hdn, hu1Mem⟩ := hu1_pair
  have hu1_keep : ∀ k : Fin (totalRegs r), k.val < callerRegs → u1.regs k = x12.regs k :=
    fun k hk => hu1_frame k (by rintro ⟨j, hj⟩; exact caller_ne_sgBank k hk j hj)
  -- Phase 3: `postSG` (7 steps)
  have huwf : workBase + n < 2 ^ w := by dsimp only [workBase]; omega
  have hn2f : workBase + n + n < 2 ^ w := by dsimp only [workBase]; omega
  have hn3f : workBase + n + n + n < 2 ^ w := by dsimp only [workBase]; omega
  have hn4f : workBase + n + n + n + n < 2 ^ w := by dsimp only [workBase]; omega
  have hn5f : workBase + n + n + n + n + n < 2 ^ w := by dsimp only [workBase]; omega
  have hn6f : workBase + n + n + n + n + n + n < 2 ^ w := by dsimp only [workBase]; omega
  have hdf : d < 2 ^ w := by have : d ≤ n := hdn; omega
  have hu1_sgD : u1.regs (sgBank RealSortAndGroup.rD) = .inl d := hu1D
  have q1 := RealExecWithin.copy (w := w) u1 rD (sgBank RealSortAndGroup.rD)
    (by rw [hu1_sgD]; simp [Algebraic.admissible, hdf])
  let y1 := u1.set rD (u1.regs (sgBank RealSortAndGroup.rD))
  have q2 := RealExecWithin.wAdd (w := w) y1 rUniqW rWork rN
    (by dsimp only [y1]; rw [real_set_ne, hu1_keep _ (by simp [callerRegs]), hx12Work])
    (by dsimp only [y1]; rw [real_set_ne, hu1_keep _ (by simp [callerRegs]), hx12N])
    hwbf hnf huwf
  let y2 := y1.set rUniqW (.inl (workBase + n))
  have q3 := RealExecWithin.wAdd (w := w) y2 rFreq rUniqW rN
    (by dsimp only [y2]; rw [real_set_eq])
    (by
      dsimp only [y2, y1]
      rw [real_set_ne, real_set_ne, hu1_keep _ (by simp [callerRegs]), hx12N])
    huwf hnf hn2f
  let y3 := y2.set rFreq (.inl (workBase + n + n))
  have q4 := RealExecWithin.wAdd (w := w) y3 rStart rFreq rN
    (by dsimp only [y3]; rw [real_set_eq])
    (by dsimp only [y3, y2, y1]
        rw [real_set_ne, real_set_ne, real_set_ne, hu1_keep _ (by simp [callerRegs]), hx12N])
    hn2f hnf hn3f
  let y4 := y3.set rStart (.inl (workBase + n + n + n))
  have q5 := RealExecWithin.wAdd (w := w) y4 rYBuf rStart rN
    (by dsimp only [y4]; rw [real_set_eq])
    (by dsimp only [y4, y3, y2, y1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          hu1_keep _ (by simp [callerRegs]), hx12N])
    hn3f hnf hn4f
  let y5 := y4.set rYBuf (.inl (workBase + n + n + n + n))
  have q6 := RealExecWithin.wAdd (w := w) y5 rZBuf rYBuf rN
    (by dsimp only [y5]; rw [real_set_eq])
    (by dsimp only [y5, y4, y3, y2, y1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          hu1_keep _ (by simp [callerRegs]), hx12N])
    hn4f hnf hn5f
  let y6 := y5.set rZBuf (.inl (workBase + n + n + n + n + n))
  have q7 := RealExecWithin.wAdd (w := w) y6 rMat rZBuf rN
    (by dsimp only [y6]; rw [real_set_eq])
    (by dsimp only [y6, y5, y4, y3, y2, y1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          hu1_keep _ (by simp [callerRegs]), hx12N])
    hn5f hnf hn6f
  let u := y6.set rMat (.inl (workBase + n + n + n + n + n + n))
  have ePost : RealExecWithin w postSG u1 u 7 := by
    unfold postSG
    exact q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7)))))
  have hu_mem : u.mem = u1.mem := rfl
  have hu_keep : ∀ k : Fin (totalRegs r), k ≠ rD → k ≠ rUniqW → k ≠ rFreq → k ≠ rStart →
      k ≠ rYBuf → k ≠ rZBuf → k ≠ rMat → u.regs k = u1.regs k :=
    fun k h1 h2 h3 h4 h5 h6 h7 => by
      dsimp only [u, y6, y5, y4, y3, y2, y1]
      rw [real_set_ne _ _ h7, real_set_ne _ _ h6, real_set_ne _ _ h5, real_set_ne _ _ h4,
        real_set_ne _ _ h3, real_set_ne _ _ h2, real_set_ne _ _ h1]
  have efull : RealExecWithin w sgPrefix x0 u (15 * (n * n) + 35 * n + 44) := by
    unfold sgPrefix
    exact (eParse.seq (eu1.seq ePost)).mono (by omega)
  have hu_wg : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
      (workBase + 3 * n) u.mem :=
    weightGroups_reframe wg (fun _ _ => rfl)
  refine ⟨u, d, hu_wg, efull,
    by rw [hu_keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hu1_keep _ (by simp [callerRegs]), hx12N],
    by rw [hu_keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hu1_keep _ (by simp [callerRegs]), hx12Adj],
    by rw [hu_keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hu1_keep _ (by simp [callerRegs]), hx12Wt],
    by rw [hu_keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hu1_keep _ (by simp [callerRegs]), hx12Work],
    by dsimp only [u, y6, y5, y4, y3, y2, y1]
       rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
         real_set_eq, hu1_sgD],
    by dsimp only [u, y6, y5, y4, y3, y2]
       rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_eq],
    by dsimp only [u, y6, y5, y4, y3]
       rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_eq]
       congr 1; dsimp only [workBase]; ring,
    by dsimp only [u, y6, y5, y4]
       rw [real_set_ne, real_set_ne, real_set_ne, real_set_eq]
       congr 1; dsimp only [workBase]; ring,
    by dsimp only [u, y6, y5]
       rw [real_set_ne, real_set_ne, real_set_eq]; congr 1; dsimp only [workBase]; ring,
    by dsimp only [u, y6]
       rw [real_set_ne, real_set_eq]; congr 1; dsimp only [workBase]; ring,
    by dsimp only [u]
       rw [real_set_eq]; congr 1; dsimp only [workBase]; ring,
    by rw [hu_keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hu1_keep _ (by simp [callerRegs]), hx12R],
    by rw [hu_keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hu1_keep _ (by simp [callerRegs]), hx121],
    by rw [hu_keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hu1_keep _ (by simp [callerRegs]), hx12Out],
    hd1, hdn, fun a b => ?_, fun v => ?_⟩
  · have hlt_wb : 2 + n + a.val * n + b.val < workBase := by
      have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := b.isLt; dsimp only [workBase]; omega
    rw [hu_mem, hu1Mem _ hlt_wb, hx12Mem]; exact hinit.2.2.2 a b
  · have hlt_wb : 2 + n * 0 + v.val < workBase := by
      have := v.isLt; dsimp only [workBase]; omega
    rw [hu_mem, hu1Mem _ hlt_wb, hx12Mem]
    simpa only [Nat.mul_zero, Nat.add_zero] using hinit.2.2.1 v

private theorem exec_prepRP {r w n d workBase rIdx outVal : ℕ}
    (u : RealData (totalRegs r)) (hn1 : 1 ≤ n) (hwb2 : 2 + n ≤ workBase)
    (hfit : workBase + 6 * n < 2 ^ w)
    (hd : d ≤ n) (hr : rIdx ≤ d) (hout : outVal ≤ 1)
    (huN : u.regs rN = .inl n) (huAdj : u.regs rAdj = .inl (2 + n))
    (huWt : u.regs rWt = .inl 2) (huWork : u.regs rWork = .inl workBase)
    (huD : u.regs rD = .inl d) (huUW : u.regs rUniqW = .inl (workBase + n))
    (huFr : u.regs rFreq = .inl (workBase + 2 * n))
    (huSt : u.regs rStart = .inl (workBase + 3 * n))
    (huYB : u.regs rYBuf = .inl (workBase + 4 * n))
    (huZB : u.regs rZBuf = .inl (workBase + 5 * n))
    (huMat : u.regs rMat = .inl (workBase + 6 * n))
    (huR : u.regs rR = .inl rIdx) (huOut : u.regs rOut = .inl outVal) :
    ∃ q : RealData (totalRegs r), RealExecWithin w prepRP u q 13 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k) ∧
      q.regs (rpBank RealProcess.rN) = .inl n ∧
      q.regs (rpBank RealProcess.rAdj) = .inl (2 + n) ∧
      q.regs (rpBank RealProcess.rWt) = .inl 2 ∧
      q.regs (rpBank RealProcess.rD) = .inl d ∧
      q.regs (rpBank RealProcess.rPerm) = .inl workBase ∧
      q.regs (rpBank RealProcess.rUniqW) = .inl (workBase + n) ∧
      q.regs (rpBank RealProcess.rFreq) = .inl (workBase + 2 * n) ∧
      q.regs (rpBank RealProcess.rStart) = .inl (workBase + 3 * n) ∧
      q.regs (rpBank RealProcess.rYBuf) = .inl (workBase + 4 * n) ∧
      q.regs (rpBank RealProcess.rZBuf) = .inl (workBase + 5 * n) ∧
      q.regs (rpBank RealProcess.rMat) = .inl (workBase + 6 * n) ∧
      q.regs (rpBank RealProcess.rR) = .inl rIdx ∧
      q.regs (rpBank RealProcess.rOut) = .inl outVal ∧
      q.mem = u.mem := by
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hn : n < 2 ^ w := by omega
  have hadj : 2 + n < 2 ^ w := by omega
  have hwb : workBase < 2 ^ w := by omega
  have hd_f : d < 2 ^ w := by omega
  have huw : workBase + n < 2 ^ w := by omega
  have hfr : workBase + 2 * n < 2 ^ w := by omega
  have hst : workBase + 3 * n < 2 ^ w := by omega
  have hyb : workBase + 4 * n < 2 ^ w := by omega
  have hzb : workBase + 5 * n < 2 ^ w := by omega
  have hr_f : rIdx < 2 ^ w := by omega
  have hout_f : outVal < 2 ^ w := by omega
  have c0 := RealExecWithin.copy (w := w) u (rpBank RealProcess.rN) rN
    (by rw [huN]; simp [Algebraic.admissible, hn])
  let s1 := u.set (rpBank RealProcess.rN) (u.regs rN)
  have c1 := RealExecWithin.copy (w := w) s1 (rpBank RealProcess.rAdj) rAdj
    (by dsimp only [s1]
        rw [real_set_ne _ _ (caller_ne_rpBank rAdj (by simp [callerRegs]) _).symm, huAdj]
        simp [Algebraic.admissible, hadj])
  have hne : ∀ (a : Fin (RealProcess.totalRegs r)) (b : Fin (totalRegs r)),
      b.val < callerRegs → b ≠ rpBank a := fun a b hb => (caller_ne_rpBank b hb a).symm
  have c1' : RealExecWithin w (.op (.copy (rpBank RealProcess.rAdj) rAdj)) s1
      (s1.set (rpBank RealProcess.rAdj) (s1.regs rAdj)) 1 := c1
  let q1 := s1.set (rpBank RealProcess.rAdj) (s1.regs rAdj)
  have c2 := RealExecWithin.copy (w := w) q1 (rpBank RealProcess.rWt) rWt
    (by dsimp only [q1, s1]
        rw [real_set_ne _ _ (hne _ rWt (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rWt (by simp [callerRegs])), huWt]
        simp [Algebraic.admissible, h2])
  let q2 := q1.set (rpBank RealProcess.rWt) (q1.regs rWt)
  have c3 := RealExecWithin.copy (w := w) q2 (rpBank RealProcess.rD) rD
    (by dsimp only [q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rD (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rD (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rD (by simp [callerRegs])), huD]
        simp [Algebraic.admissible, hd_f])
  let q3 := q2.set (rpBank RealProcess.rD) (q2.regs rD)
  have c4 := RealExecWithin.copy (w := w) q3 (rpBank RealProcess.rPerm) rWork
    (by dsimp only [q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rWork (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rWork (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rWork (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rWork (by simp [callerRegs])), huWork]
        simp [Algebraic.admissible, hwb])
  let q4 := q3.set (rpBank RealProcess.rPerm) (q3.regs rWork)
  have c5 := RealExecWithin.copy (w := w) q4 (rpBank RealProcess.rUniqW) rUniqW
    (by dsimp only [q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rUniqW (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rUniqW (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rUniqW (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rUniqW (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rUniqW (by simp [callerRegs])), huUW]
        simp [Algebraic.admissible, huw])
  let q5 := q4.set (rpBank RealProcess.rUniqW) (q4.regs rUniqW)
  have c6 := RealExecWithin.copy (w := w) q5 (rpBank RealProcess.rFreq) rFreq
    (by dsimp only [q5, q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rFreq (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rFreq (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rFreq (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rFreq (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rFreq (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rFreq (by simp [callerRegs])), huFr]
        simp [Algebraic.admissible, hfr])
  let q6 := q5.set (rpBank RealProcess.rFreq) (q5.regs rFreq)
  have c7 := RealExecWithin.copy (w := w) q6 (rpBank RealProcess.rStart) rStart
    (by dsimp only [q6, q5, q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rStart (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rStart (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rStart (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rStart (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rStart (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rStart (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rStart (by simp [callerRegs])), huSt]
        simp [Algebraic.admissible, hst])
  let q7 := q6.set (rpBank RealProcess.rStart) (q6.regs rStart)
  have c8 := RealExecWithin.copy (w := w) q7 (rpBank RealProcess.rYBuf) rYBuf
    (by dsimp only [q7, q6, q5, q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rYBuf (by simp [callerRegs])), huYB]
        simp [Algebraic.admissible, hyb])
  let q8 := q7.set (rpBank RealProcess.rYBuf) (q7.regs rYBuf)
  have c9 := RealExecWithin.copy (w := w) q8 (rpBank RealProcess.rZBuf) rZBuf
    (by dsimp only [q8, q7, q6, q5, q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rZBuf (by simp [callerRegs])), huZB]
        simp [Algebraic.admissible, hzb])
  let q9 := q8.set (rpBank RealProcess.rZBuf) (q8.regs rZBuf)
  have c10 := RealExecWithin.copy (w := w) q9 (rpBank RealProcess.rMat) rMat
    (by dsimp only [q9, q8, q7, q6, q5, q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rMat (by simp [callerRegs])), huMat]
        simp [Algebraic.admissible, hfit])
  let q10 := q9.set (rpBank RealProcess.rMat) (q9.regs rMat)
  have c11 := RealExecWithin.copy (w := w) q10 (rpBank RealProcess.rR) rR
    (by dsimp only [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rR (by simp [callerRegs])), huR]
        simp [Algebraic.admissible, hr_f])
  let q11 := q10.set (rpBank RealProcess.rR) (q10.regs rR)
  have c12 := RealExecWithin.copy (w := w) q11 (rpBank RealProcess.rOut) rOut
    (by dsimp only [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, s1]
        rw [real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])),
          real_set_ne _ _ (hne _ rOut (by simp [callerRegs])), huOut]
        simp [Algebraic.admissible, hout_f])
  let q := q11.set (rpBank RealProcess.rOut) (q11.regs rOut)
  have eprep : RealExecWithin w prepRP u q 13 := by
    unfold prepRP
    exact c0.seq (c1'.seq (c2.seq (c3.seq (c4.seq (c5.seq
      (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq c12)))))))))))
  have hset_caller : ∀ (s : RealData (totalRegs r)) (a : Fin (RealProcess.totalRegs r))
      (k : Fin (totalRegs r)), k.val < callerRegs →
      ∀ v : ℕ ⊕ ℝ, (s.set (rpBank a) v).regs k = s.regs k := fun s a k hk v =>
    real_set_ne s v (hne a k hk)
  have hq_keep : ∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k := fun k hk => by
    dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, s1]
    simp only [hset_caller _ _ k hk]
  have hset_rp : ∀ (s : RealData (totalRegs r)) (a b : Fin (RealProcess.totalRegs r))
      (v : ℕ ⊕ ℝ), (s.set (rpBank a) v).regs (rpBank b) =
        if b.val = a.val then v else s.regs (rpBank b) := by
    intro s a b v
    by_cases h : b.val = a.val
    · have hba : rpBank b = rpBank a := congrArg rpBank (Fin.ext h)
      rw [hba, real_set_eq]; simp [h]
    · rw [real_set_ne _ _ (fun hab => h (congrArg Fin.val (rpBank_injective hab)))]; simp [h]
  refine ⟨q, eprep, hq_keep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    dsimp only [q, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, s1]
    simp only [hset_rp]
  · norm_num; exact huN
  · simp only [hset_caller _ _ rAdj (by simp [callerRegs])]; norm_num; exact huAdj
  · simp only [hset_caller _ _ rWt (by simp [callerRegs])]; norm_num; exact huWt
  · simp only [hset_caller _ _ rD (by simp [callerRegs])]; norm_num; exact huD
  · simp only [hset_caller _ _ rWork (by simp [callerRegs])]; norm_num; exact huWork
  · simp only [hset_caller _ _ rUniqW (by simp [callerRegs])]; norm_num; exact huUW
  · simp only [hset_caller _ _ rFreq (by simp [callerRegs])]; norm_num; exact huFr
  · simp only [hset_caller _ _ rStart (by simp [callerRegs])]; norm_num; exact huSt
  · simp only [hset_caller _ _ rYBuf (by simp [callerRegs])]; norm_num; exact huYB
  · simp only [hset_caller _ _ rZBuf (by simp [callerRegs])]; norm_num; exact huZB
  · simp only [hset_caller _ _ rMat (by simp [callerRegs])]; norm_num; exact huMat
  · simp only [hset_caller _ _ rR (by simp [callerRegs])]; norm_num; exact huR
  · simp only [hset_caller _ _ rOut (by simp [callerRegs])]; norm_num; exact huOut

theorem exec_unconditional {r w n : ℕ} (mm : RealMMCallee r)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ) (hn : 1 ≤ n)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + (code mm).size + 10) ≤ w) :
    let workBase := 2 + n + n * n
    ∃ (y : RealData (totalRegs r)) (d : ℕ)
      (wg : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
        (workBase + 3 * n) y.mem)
      (b : ℕ),
      RealExecWithin w (code mm) (realDataInit (encodeRealNWT n G wt)) y
        (4 * ((Finset.range d).sum fun i =>
          if hi : i < d then
            let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
            (n / f) * mm.time f
          else 0) + 970 * (n * n)) ∧
      y.regs rOut = .inl b ∧ b ≤ 1 ∧ (b = 1 ↔ HasZeroTriangle G wt) := by
  classical
  let workBase := 2 + n + n * n
  obtain ⟨hfit_mat, hw_mm_fit, _⟩ := width_fits_all mm hn hw
  have hfit_mat' : workBase + 6 * n + 3 * (n * n) + n + 2 < 2 ^ w := by
    dsimp only [workBase]; omega
  have hw_mm' : mm.widthCoeff * Nat.clog 2 (workBase + 6 * n + 3 * (n * n) + n + 2) ≤ w := by
    dsimp only [workBase]
    exact (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))).trans hw_mm_fit
  obtain ⟨u3, d, wg0, ePre, huN, huAdj, huWt, huWork, huD, huUW, huFr, huSt, huYB, huZB,
    huMat, huR, hu1, huOut, hd1, hdn, hmAdj, hmWt⟩ :=
    exec_sgPrefix (r := r) G wt hn hfit_mat
  let RInv (rIdx : ℕ) (u : RealData (totalRegs r)) : Prop :=
    u.regs rN = .inl n ∧ u.regs rAdj = .inl (2 + n) ∧ u.regs rWt = .inl 2 ∧
    u.regs rWork = .inl workBase ∧ u.regs rD = .inl d ∧
    u.regs rUniqW = .inl (workBase + n) ∧ u.regs rFreq = .inl (workBase + 2 * n) ∧
    u.regs rStart = .inl (workBase + 3 * n) ∧ u.regs rYBuf = .inl (workBase + 4 * n) ∧
    u.regs rZBuf = .inl (workBase + 5 * n) ∧ u.regs rMat = .inl (workBase + 6 * n) ∧
    u.regs rR = .inl rIdx ∧ u.regs rOne = .inl 1 ∧
    (∃ b : ℕ, b ≤ 1 ∧ u.regs rOut = .inl b ∧
      (b = 1 → HasZeroTriangle G wt) ∧
      (∀ (k : ℕ) (hk : k < d), k < rIdx →
        HasZeroAtWeight G wt (wg0.uniqW[k]'(by rw [wg0.uniqW_len]; exact hk))
          (wg0.freq[k]'(by rw [wg0.freq_len]; exact hk)) → b = 1)) ∧
    ∀ a < workBase + 4 * n, u.mem a = u3.mem a
  let rCost (k : ℕ) : ℕ :=
    if hk : k < d then
      let f := wg0.freq[k]'(by rw [wg0.freq_len]; exact hk)
      4 * (n / f) * mm.time f + 700 * n * f + 150 * n + 15
    else 0
  have hstep : ∀ (rIdx : ℕ) (hr : rIdx < d) (u : RealData (totalRegs r)), RInv rIdx u →
      ∃ v, RealExecWithin w (rBody mm) u v (rCost rIdx) ∧ RInv (rIdx + 1) v := by
    intro rIdx hr u ⟨hN, hAdj, hWt, hWork, hD, hUW, hFr, hSt, hYB, hZB, hMat, hR, hOne,
      ⟨b, hb_le, hOut, hSound, hComp⟩, hMem⟩
    have hfit_yb : workBase + 6 * n < 2 ^ w := by dsimp only [workBase]; omega
    obtain ⟨q, eq, hq_keep, qN, qAdj, qWt, qD, qPerm, qUW, qFr, qSt, qYB, qZB, qMat, qR, qOut,
      hqMem⟩ :=
      exec_prepRP u hn (by dsimp only [workBase]; omega) hfit_yb hdn (le_of_lt hr) hb_le hN hAdj
        hWt hWork hD hUW hFr hSt hYB hZB hMat hR hOut
    let q' : RealData (RealProcess.totalRegs r) := ⟨q.regs ∘ rpBank, q.mem⟩
    let hwg_q : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
        (workBase + 3 * n) q'.mem :=
      weightGroups_reframe wg0 (fun a ha => by change q.mem a = u3.mem a; rw [hqMem, hMem a ha])
    have hadj_lt : 2 + n + n * n ≤ workBase + 4 * n := by dsimp only [workBase]; omega
    have hwt_lt : 2 + n ≤ workBase + 4 * n := by dsimp only [workBase]; omega
    have hperm_lt : workBase + n ≤ workBase + 4 * n := by omega
    have hUW_lt : workBase + n + d ≤ workBase + 4 * n := by omega
    have hFr_lt : workBase + 2 * n + d ≤ workBase + 4 * n := by omega
    have hSt_lt : workBase + 3 * n + d ≤ workBase + 4 * n := by omega
    have hyz : workBase + 4 * n + n ≤ workBase + 5 * n := by omega
    have hzm : workBase + 5 * n + n ≤ workBase + 6 * n := by omega
    have hqOut_v : q'.regs RealProcess.rOut = .inl 0 ∨ q'.regs RealProcess.rOut = .inl 1 := by
      change q.regs (rpBank RealProcess.rOut) = .inl 0 ∨ q.regs (rpBank RealProcess.rOut) = .inl 1
      rw [qOut]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb_le with rfl | rfl <;> simp
    have hqAdj : ∀ a b : Fin n, q'.mem (2 + n + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0) := by
      intro a b
      have hlt : 2 + n + a.val * n + b.val < workBase + 4 * n := by
        have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := b.isLt; dsimp only [workBase]; omega
      change q.mem _ = _; rw [hqMem, hMem _ hlt]; exact hmAdj a b
    have hqWt : ∀ v : Fin n, q'.mem (2 + v.val) = .inr (wt v) := by
      intro v
      have hlt : 2 + v.val < workBase + 4 * n := by
        have := v.isLt; dsimp only [workBase]; omega
      change q.mem _ = _; rw [hqMem, hMem _ hlt]
      simpa only [Nat.mul_zero, Nat.add_zero] using hmWt v
    obtain ⟨q2, eq2, hq2_post, hq2_frame⟩ :=
      RealExecWithin.rename_post (P := fun y =>
        (y.regs RealProcess.rOut = .inl 0 ∨ y.regs RealProcess.rOut = .inl 1) ∧
        (q'.regs RealProcess.rOut = .inl 1 → y.regs RealProcess.rOut = .inl 1) ∧
        (y.regs RealProcess.rOut = .inl 1 →
          q'.regs RealProcess.rOut = .inl 1 ∨ HasZeroTriangle G wt) ∧
        (HasZeroAtWeight G wt (hwg_q.uniqW[rIdx]'(by rw [hwg_q.uniqW_len]; exact hr))
          (hwg_q.freq[rIdx]'(by rw [hwg_q.freq_len]; exact hr)) →
            y.regs RealProcess.rOut = .inl 1) ∧
        ∀ a < workBase + 4 * n, y.mem a = q'.mem a)
        rpBank_injective
        (by obtain ⟨y, ey, _, _, _, _, _, _, _, _, _, _, _, _, hyV, hyMono, hySound, hyComp, hyM⟩ :=
              RealProcess.exec mm q' G wt hwg_q hr hadj_lt hwt_lt hperm_lt hUW_lt hFr_lt hSt_lt
                hyz hzm hfit_mat' hw_mm' qN qAdj qWt qD qPerm qUW qFr qSt qYB qZB qMat qR
                hqOut_v hqAdj hqWt
            exact ⟨y, ey, hyV, hyMono, hySound, hyComp, hyM⟩)
    rcases hq2_post with ⟨hq2V, hq2Mono, hq2Sound, hq2Comp, hq2Mem⟩
    have hq2_keep : ∀ k : Fin (totalRegs r), k.val < callerRegs → q2.regs k = u.regs k :=
      fun k hk => by
        rw [hq2_frame k (by rintro ⟨j, hj⟩; exact caller_ne_rpBank k hk j hj), hq_keep k hk]
    have hq2_rOut_adm : Algebraic.admissible w (q2.regs (rpBank RealProcess.rOut)) = true := by
      rcases hq2V with h0 | h1
      · change q2.regs (rpBank RealProcess.rOut) = .inl 0 at h0
        rw [h0]; simp [Algebraic.admissible, (by omega : 0 < 2 ^ w)]
      · change q2.regs (rpBank RealProcess.rOut) = .inl 1 at h1
        rw [h1]; simp [Algebraic.admissible, (by omega : 1 < 2 ^ w)]
    have hq2R : q2.regs rR = .inl rIdx := by rw [hq2_keep _ (by simp [callerRegs]), hR]
    have hq2One : q2.regs rOne = .inl 1 := by rw [hq2_keep _ (by simp [callerRegs]), hOne]
    have hr_f : rIdx < 2 ^ w := by have : rIdx < d := hr; have : d ≤ n := hdn; omega
    have hr1_f : rIdx + 1 < 2 ^ w := by have : rIdx < d := hr; have : d ≤ n := hdn; omega
    have h1_f : 1 < 2 ^ w := by omega
    have eFin1 := RealExecWithin.copy (w := w) q2 rOut (rpBank RealProcess.rOut) hq2_rOut_adm
    let v1 := q2.set rOut (q2.regs (rpBank RealProcess.rOut))
    have hv1R : v1.regs rR = .inl rIdx := by dsimp only [v1]; rw [real_set_ne, hq2R]
    have hv1One : v1.regs rOne = .inl 1 := by dsimp only [v1]; rw [real_set_ne, hq2One]
    have eFin2 := RealExecWithin.wAdd (w := w) v1 rR rR rOne hv1R hv1One hr_f h1_f hr1_f
    let v := v1.set rR (.inl (rIdx + 1))
    have eFin : RealExecWithin w finRP q2 v 2 := by unfold finRP; exact eFin1.seq eFin2
    have hv_keep : ∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rOut → k ≠ rR →
        v.regs k = u.regs k := fun k hk hno hnr => by
      dsimp only [v, v1]; rw [real_set_ne _ _ hnr, real_set_ne _ _ hno, hq2_keep k hk]
    have ht_step : 13 + (4 * (n / wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr)) *
        mm.time (wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr)) +
        700 * n * wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr) + 150 * n) + 2 ≤
        rCost rIdx := by
      dsimp only [rCost]
      simp only [hr, ↓reduceDIte]
      have hf_eq : (hwg_q.freq[rIdx]'(by rw [hwg_q.freq_len]; exact hr)) =
          wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr) := rfl
      omega
    have hvOut : v.regs rOut = q2.regs (rpBank RealProcess.rOut) := by
      dsimp only [v, v1]; rw [real_set_ne, real_set_eq]
    have hvR : v.regs rR = .inl (rIdx + 1) := by dsimp only [v]; rw [real_set_eq]
    have hv_b : ∃ b' : ℕ, b' ≤ 1 ∧ v.regs rOut = .inl b' ∧
        (b' = 1 → HasZeroTriangle G wt) ∧
        (∀ (k : ℕ) (hk : k < d), k < rIdx + 1 →
          HasZeroAtWeight G wt (wg0.uniqW[k]'(by rw [wg0.uniqW_len]; exact hk))
            (wg0.freq[k]'(by rw [wg0.freq_len]; exact hk)) → b' = 1) := by
      rcases hq2V with h0 | h1
      · refine ⟨0, by decide, by rw [hvOut]; exact h0, fun h => absurd h (by decide),
          fun k hk hlt hzero => ?_⟩
        by_cases hkr : k < rIdx
        · have hb1 := hComp k hk hkr hzero
          have hq1 : q'.regs RealProcess.rOut = .inl 1 := by
            change q.regs (rpBank RealProcess.rOut) = .inl 1
            rw [qOut, hb1]
          have hcontra := hq2Mono hq1
          rw [h0] at hcontra; cases hcontra
        · have hkeq : k = rIdx := by omega
          subst hkeq
          have hcontra := hq2Comp hzero
          rw [h0] at hcontra; cases hcontra
      · refine ⟨1, le_rfl, by rw [hvOut]; exact h1, fun _ => ?_, fun _ _ _ _ => rfl⟩
        rcases hq2Sound h1 with hprev | htri
        · have hqb : b = 1 := by
            change q.regs (rpBank RealProcess.rOut) = .inl 1 at hprev
            rw [qOut] at hprev; exact Sum.inl.inj hprev
          exact hSound hqb
        · exact htri
    have hv_mem : ∀ a < workBase + 4 * n, v.mem a = u3.mem a := fun a ha => by
      change q2.mem a = u3.mem a
      rw [hq2Mem a ha]
      change q.mem a = u3.mem a
      rw [hqMem, hMem a ha]
    refine ⟨v, (eq.seq (eq2.seq eFin)).mono ?_,
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hN],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hAdj],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hWt],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hWork],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hD],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hUW],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hFr],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hSt],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hYB],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hZB],
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hMat],
      hvR,
      by rw [hv_keep _ (by simp [callerRegs]) (by simp) (by simp), hOne],
      hv_b, hv_mem⟩
    exact ht_step
  have hloop : ∀ (rem rIdx : ℕ) (u : RealData (totalRegs r)),
      d - rIdx = rem → rIdx ≤ d → RInv rIdx u →
      ∃ y, RealExecWithin w (.loop (RealCond.wLt rR rD) (rBody mm)) u y
          ((Finset.Ico rIdx d).sum (fun k => rCost k + 2) + 2) ∧ RInv d y := by
    intro rem
    induction rem with
    | zero =>
      intro rIdx u hrem hr_le hInv
      have hr_eq : rIdx = d := by omega
      have hdf : d < 2 ^ w := by omega
      rcases hr_eq with rfl
      have hcond : (RealCond.wLt rR rD).eval w u = some false := by
        rw [RealCond.wLt_eval u rR rD hInv.2.2.2.2.2.2.2.2.2.2.2.1 hInv.2.2.2.2.1 hdf hdf]
        simp
      rw [Finset.Ico_self, Finset.sum_empty, Nat.zero_add]
      exact ⟨u, RealExecWithin.loop_exit hcond, hInv⟩
    | succ rem' ih =>
      intro rIdx u hrem hr_le hInv
      have hr_lt : rIdx < d := by omega
      have hrf : rIdx < 2 ^ w := by omega
      have hdf : d < 2 ^ w := by omega
      have hcond : (RealCond.wLt rR rD).eval w u = some true := by
        rw [RealCond.wLt_eval u rR rD hInv.2.2.2.2.2.2.2.2.2.2.2.1 hInv.2.2.2.2.1 hrf hdf]
        simp [hr_lt]
      obtain ⟨v, ev, hvInv⟩ := hstep rIdx hr_lt u hInv
      obtain ⟨y, ey, hyInv⟩ := ih (rIdx + 1) v (by omega) hr_lt hvInv
      have hsum_step : rCost rIdx +
          ((Finset.Ico (rIdx + 1) d).sum (fun k => rCost k + 2) + 2) + 2 =
          (Finset.Ico rIdx d).sum (fun k => rCost k + 2) + 2 := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hr_lt (fun k => rCost k + 2)]
        ring
      exact ⟨y, (RealExecWithin.loop_iter hcond ev ey).mono (by rw [← hsum_step]), hyInv⟩
  have hInv0 : RInv 0 u3 :=
    ⟨huN, huAdj, huWt, huWork, huD, huUW, huFr, huSt, huYB, huZB, huMat, huR, hu1,
      ⟨0, by decide, huOut, fun h => absurd h (by decide),
        fun k _ hlt => absurd hlt (Nat.not_lt_zero _)⟩,
      fun _ _ => rfl⟩
  obtain ⟨y, ey, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨b, hb_le, hyOut, hySound, hyComp⟩,
    hyMem⟩ := hloop d 0 u3 (Nat.sub_zero d) (Nat.zero_le d) hInv0
  rw [Nat.Ico_zero_eq_range] at ey
  let wg_y : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
      (workBase + 3 * n) y.mem :=
    weightGroups_reframe wg0 hyMem
  have hsum_split : (Finset.range d).sum (fun k => rCost k + 2) =
      4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg_y.freq[i]'(by rw [wg_y.freq_len]; exact hi)
          (n / f) * mm.time f
        else 0) +
      700 * n * ((Finset.range d).sum fun i =>
        if hi : i < d then wg_y.freq[i]'(by rw [wg_y.freq_len]; exact hi) else 0) +
      (150 * n + 17) * d := by
    have hpt : ∀ k ∈ Finset.range d, rCost k + 2 =
        4 * (if hk : k < d then
          (n / wg_y.freq[k]'(by rw [wg_y.freq_len]; exact hk)) *
            mm.time (wg_y.freq[k]'(by rw [wg_y.freq_len]; exact hk)) else 0) +
        700 * n * (if hk : k < d then wg_y.freq[k]'(by rw [wg_y.freq_len]; exact hk) else 0) +
        (150 * n + 17) := fun k hk => by
      have hkd : k < d := Finset.mem_range.mp hk
      dsimp only [rCost]
      simp only [hkd, ↓reduceDIte]
      have hfeq : wg_y.freq[k]'(by rw [wg_y.freq_len]; exact hkd) =
          wg0.freq[k]'(by rw [wg0.freq_len]; exact hkd) := rfl
      rw [hfeq]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hfreq_n : (Finset.range d).sum (fun i =>
      if hi : i < d then wg_y.freq[i]'(by rw [wg_y.freq_len]; exact hi) else 0) = n :=
    wg_y.sum_freq
  have hbound : 15 * (n * n) + 35 * n + 44 +
      ((Finset.range d).sum (fun k => rCost k + 2) + 2) ≤
      4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg_y.freq[i]'(by rw [wg_y.freq_len]; exact hi)
          (n / f) * mm.time f
        else 0) + 970 * (n * n) := by
    rw [hsum_split, hfreq_n]
    have h1n : n ≤ n * n := Nat.le_mul_self n
    have h1sq : 1 ≤ n * n := Nat.mul_le_mul hn hn
    have hdn_mul : (150 * n + 17) * d ≤ (150 * n + 17) * n := Nat.mul_le_mul_left _ hdn
    nlinarith only [h1n, h1sq, hdn_mul]
  refine ⟨y, d, wg_y, b, ?_, hyOut, hb_le, ⟨hySound, fun htri => ?_⟩⟩
  · unfold code
    exact (ePre.seq ey).mono hbound
  · obtain ⟨k, hk, hz⟩ := (hasZeroTriangle_iff_exists_hasZeroAtWeight G wt wg0).mp htri
    exact hyComp k hk hk hz

end RealNWT

/-- **Section 4 — Real Weights (`main.tex:495-499`) on `Algebraic.real`**:
Given any real-RAM square Boolean matrix-multiplication subroutine `mm : RealMMCallee r` satisfying
Assumption 2 (`IsMMMonotone mm.time`), the compiled flat `Algebraic.real` program
`RealNWT.program mm` decides **Node-Weighted Triangle (`HasZeroTriangle G wt`)** on every
`n`-vertex graph (`1 ≤ n`) with arbitrary exact real vertex weights `wt : Fin n → ℝ` at
logarithmic word width `w ≥ max 2 mm.widthCoeff * ⌈log₂ (4 n² + 10 n + |code| + 10)⌉` in
at most `980 * mm.time n` unit-time instructions, halting via `GenericRAM.Executes` with `.inl b`
(`b ≤ 1`, `b = 1 ↔ HasZeroTriangle G wt`). -/
theorem theorem_real_weights_program {r : ℕ} (mm : RealMMCallee r) (hMM : IsMMMonotone mm.time)
    {n w : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (hw : max 2 mm.widthCoeff *
      Nat.clog 2 (4 * (n * n) + 10 * n + (RealNWT.code mm).size + 10) ≤ w) :
    ∃ (b t : ℕ), t ≤ 980 * mm.time n ∧
      GenericRAM.Executes w (RealNWT.program mm) ⟨0, realDataInit (encodeRealNWT n G wt)⟩
        (.inl b) t ∧
      b ≤ 1 ∧ (b = 1 ↔ HasZeroTriangle G wt) := by
  classical
  obtain ⟨_, _, hcode_lt⟩ := RealNWT.width_fits_all mm hn hw
  obtain ⟨y, d, wg, b, ⟨t0, ht0, he⟩, hyOut, hb_le, hb_iff⟩ :=
    RealNWT.exec_unconditional mm G wt hn hw
  have hvalid : Algebraic.real.validMove w (y.regs RealNWT.rOut) = true := by
    have h2 : 2 ≤ 2 ^ w := by
      have hm := RealNWT.width_fits_all mm hn hw
      have h1sq : 1 ≤ n * n := Nat.mul_le_mul hn hn
      omega
    rw [hyOut]
    change Algebraic.admissible (K := ℝ) w (.inl b) = true
    simp [Algebraic.admissible, show b < 2 ^ w by omega]
  have hex := RealExec.executes he hcode_lt hvalid
  rw [hyOut] at hex
  have hsum : (Finset.range d).sum (fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
        (n / f) * mm.time f
      else 0) ≤ mm.time n :=
    wg.sum_range_mm_monotone hMM hn
  have hsq : n * n ≤ mm.time n := by simpa only [sq] using mm.sq_le_time hMM hn
  have h1sq : 1 ≤ n * n := Nat.mul_le_mul hn hn
  refine ⟨b, t0 + 1, ?_, hex, hb_le, hb_iff⟩
  linarith only [ht0, hsum, hsq, h1sq]

/-- **Section 4 — Real Weights Unconditional Footnote 1 Bound (`main.tex:387, 495-499`)**:
Without assuming `IsMMMonotone mm.time`, `RealNWT.program mm` decides `HasZeroTriangle G wt`
on the `Algebraic.real` RAM for arbitrary real weights `wt : Fin n → ℝ` in
`≤ (ns.map mm.time).sum + 980 * n ^ 2` instructions for a list `ns` of square matrix sizes
satisfying `(ns.map (· ^ 2)).sum ≤ 4 * n ^ 2`. -/
theorem theorem_real_weights_unconditional_program {r : ℕ} (mm : RealMMCallee r)
    {n w : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (hw : max 2 mm.widthCoeff *
      Nat.clog 2 (4 * (n * n) + 10 * n + (RealNWT.code mm).size + 10) ≤ w) :
    ∃ (ns : List ℕ) (b t : ℕ),
      (ns.map (· ^ 2)).sum ≤ 4 * n ^ 2 ∧
      t ≤ (ns.map mm.time).sum + 980 * n ^ 2 ∧
      GenericRAM.Executes w (RealNWT.program mm) ⟨0, realDataInit (encodeRealNWT n G wt)⟩
        (.inl b) t ∧
      b ≤ 1 ∧ (b = 1 ↔ HasZeroTriangle G wt) := by
  classical
  obtain ⟨_, _, hcode_lt⟩ := RealNWT.width_fits_all mm hn hw
  obtain ⟨y, d, wg, b, ⟨t0, ht0, he⟩, hyOut, hb_le, hb_iff⟩ :=
    RealNWT.exec_unconditional mm G wt hn hw
  have hvalid : Algebraic.real.validMove w (y.regs RealNWT.rOut) = true := by
    have h2 : 2 ≤ 2 ^ w := by
      have hm := RealNWT.width_fits_all mm hn hw
      have h1sq : 1 ≤ n * n := Nat.mul_le_mul hn hn
      omega
    rw [hyOut]
    change Algebraic.admissible (K := ℝ) w (.inl b) = true
    simp [Algebraic.admissible, show b < 2 ^ w by omega]
  have hex := RealExec.executes he hcode_lt hvalid
  rw [hyOut] at hex
  let ns : List ℕ := (List.range d).flatMap fun i =>
    if hi : i < d then
      let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
      List.replicate (4 * (n / f)) f
    else []
  have hmap_sum : ∀ (g : ℕ → ℕ),
      (ns.map g).sum = (Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          4 * (n / f) * g f
        else 0 := by
    intro g
    have hgen : ∀ (L : List ℕ) (F : ℕ → List ℕ),
        ((L.flatMap F).map g).sum = (L.map fun i => ((F i).map g).sum).sum := by
      intro L F
      induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    have hrange_sum : ∀ (m : ℕ) (f : ℕ → ℕ),
        ((List.range m).map f).sum = (Finset.range m).sum f := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
        simp
    rw [hgen, hrange_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    simp only [hid, ↓reduceDIte, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hsq_ns : (ns.map (· ^ 2)).sum ≤ 4 * n ^ 2 := by
    rw [hmap_sum]
    calc (Finset.range d).sum (fun i =>
            if hi : i < d then
              let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
              4 * (n / f) * f ^ 2
            else 0)
      _ ≤ (Finset.range d).sum (fun i =>
            4 * n * (if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i < d := Finset.mem_range.mp hi
          simp only [hid, ↓reduceDIte]
          have hdiv := Nat.div_mul_le_self n (wg.freq[i]'(by rw [wg.freq_len]; exact hid))
          calc 4 * (n / wg.freq[i]'(by rw [wg.freq_len]; exact hid)) *
                (wg.freq[i]'(by rw [wg.freq_len]; exact hid)) ^ 2
            _ = 4 * ((n / wg.freq[i]'(by rw [wg.freq_len]; exact hid)) *
                wg.freq[i]'(by rw [wg.freq_len]; exact hid)) *
                wg.freq[i]'(by rw [wg.freq_len]; exact hid) := by ring
            _ ≤ 4 * n * wg.freq[i]'(by rw [wg.freq_len]; exact hid) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hdiv)
      _ = 4 * n * ((Finset.range d).sum fun i =>
            if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) := by
          rw [Finset.mul_sum]
      _ = 4 * n ^ 2 := by rw [wg.sum_freq]; ring
  have htime_ns : (ns.map mm.time).sum =
      4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * mm.time f
        else 0) := by
    rw [hmap_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    simp only [hid, ↓reduceDIte]; ring
  have h1sq : 1 ≤ n * n := Nat.mul_le_mul hn hn
  refine ⟨ns, b, t0 + 1, hsq_ns, ?_, hex, hb_le, hb_iff⟩
  rw [htime_ns, sq]
  linarith only [ht0, h1sq]

/-- Concrete unconditional non-vacuity witness for **Section 4 — Real Weights**
(`theorem_real_weights_program`), instantiating `RealNWT.program naiveRealMMCallee` on `K₃` with
irrational real vertex weights `(-√2, 2√2, -√2)`. -/
theorem theorem_real_weights_naive_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let wt : Fin 3 → ℝ := fun i => if i.val = 1 then 2 * Real.sqrt 2 else -Real.sqrt 2
    HasZeroTriangle G wt ∧
    ∃ t : ℕ, t ≤ 980 * naiveRealMMCallee.time 3 ∧
      GenericRAM.Executes (30 : ℕ) (RealNWT.program naiveRealMMCallee)
        ⟨0, realDataInit (encodeRealNWT 3 G wt)⟩ (.inl 1) t := by
  have htri : HasZeroTriangle (⊤ : SimpleGraph (Fin 3))
      (fun i => if i.val = 1 then 2 * Real.sqrt 2 else -Real.sqrt 2) :=
    ⟨0, 1, 2, by decide, by decide, by decide, by simp; ring⟩
  have hcode_le : (RealNWT.code naiveRealMMCallee).size ≤ 1000 := by
    simp only [RealNWT.code, RealNWT.sgPrefix, RealNWT.parseCode, RealNWT.postSG,
      RealNWT.rBody, RealNWT.prepRP, RealNWT.finRP, RealSortAndGroup.code_size,
      RealProcess.code_size, naiveRealMMCallee_code_size,
      RealCode.size_op, RealCode.size_seq, RealCode.size_loop, RealCode.size_rename]
    decide
  have hw : max 2 naiveRealMMCallee.widthCoeff *
      Nat.clog 2 (4 * (3 * 3) + 10 * 3 + (RealNWT.code naiveRealMMCallee).size + 10) ≤ 30 := by
    rw [naiveRealMMCallee_widthCoeff]
    calc max 2 2 * Nat.clog 2 (4 * (3 * 3) + 10 * 3 + (RealNWT.code naiveRealMMCallee).size + 10)
      _ ≤ 2 * Nat.clog 2 (4 * (3 * 3) + 10 * 3 + 1000 + 10) :=
          Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))
      _ ≤ 30 := by decide
  obtain ⟨b, t, ht, hex, _, hiff⟩ :=
    theorem_real_weights_program naiveRealMMCallee naiveRealMMCallee_time_mono
      (n := 3) (w := 30) (by decide) (⊤ : SimpleGraph (Fin 3))
      (fun i => if i.val = 1 then 2 * Real.sqrt 2 else -Real.sqrt 2) hw
  have hb1 : b = 1 := hiff.mpr htri
  exact ⟨htri, t, ht, hb1 ▸ hex⟩

end Papers.arxiv_2605_08588

