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

public import Papers.arxiv_2605_08588.WordRAM.ProcessWeight
public import CslibFrontier.Computability.WordRAM.Compile

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Theorem 1 (`thm:exact`): Exact Node-Weighted Triangles in `O(MM(n))` Time

Assembles the full deterministic standard Word-RAM algorithm for **Theorem 1** (`thm:exact`,
`main.tex:334-337`, proof `main.tex:416-478`) and Footnote 1 (`main.tex:387`):

1. **`UnsignedNWT.code mm`**: Given an `n`-vertex graph `G`, unsigned shifted weights
   `wt' : Fin n → ℕ` (`wt' v ≤ maxW`), and a target sum `S : ℕ`, sorts and groups the vertex weights
   via `SortAndGroup.code` (`O(n log n)`) and loops over all `r < d` invoking
   `ProcessWeight.code mm`, deciding `HasTargetTriangle G wt' S` in:
   - `≤ 854 * mm.time n` charged instructions under Assumption 2 (`IsMMMonotone mm.time`), and
   - `≤ (ns.map mm.time).sum + 850 * (n * n)` charged instructions unconditionally for a list `ns`
     with `(ns.map (· ^ 2)).sum ≤ 4 * n ^ 2` (Footnote 1).
   All caller memory strictly below `workBase` is preserved verbatim.
2. **`nwtProgram mm`**: Full flat Word-RAM program starting from `Data.init (encodeNWT n G wt)`,
   converting signed `ℤ` weights via `ShiftWeights.code` and invoking `UnsignedNWT.code mm` with
   target `S = 3 * B`.
3. **`theorem_exact_wordRAM`**, **`theorem_exact_unconditional_wordRAM`**, and concrete
   non-vacuity witness **`theorem_exact_naive_witness`** using `naiveSquareMMCallee`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · exact Nat.clog_le_iff_le_pow (by decide) |>.mpr
        (Nat.le_of_lt (Nat.lt_two_pow_self (n := k + 1)))

theorem hasTargetTriangle_iff_exists_hasTargetAtWeight {n d : ℕ} (G : SimpleGraph (Fin n))
    (wt' : Fin n → ℕ) (S : ℕ) {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) :
    HasTargetTriangle G wt' S ↔
      ∃ (r : ℕ) (hr : r < d),
        HasTargetAtWeight G wt' S
          (wg.uniqW[r]'(by rw [wg.uniqW_len]; exact hr))
          (wg.freq[r]'(by rw [wg.freq_len]; exact hr)) := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, hsum⟩
    have htri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → G.Adj a c →
        wt' a + wt' b + wt' c = S →
        weightFreq wt' (wt' b) ≤ weightFreq wt' (wt' a) →
        weightFreq wt' (wt' c) ≤ weightFreq wt' (wt' a) →
        ∃ (r : ℕ) (hr : r < d),
          HasTargetAtWeight G wt' S
            (wg.uniqW[r]'(by rw [wg.uniqW_len]; exact hr))
            (wg.freq[r]'(by rw [wg.freq_len]; exact hr)) := by
      intro a b c hab hbc hac hs hba hca
      obtain ⟨r, hr, _, _, _, hwta⟩ := wg.exists_pos_of_vertex a
      refine ⟨r, hr, a, b, c, hab, hbc, hac, hwta, ?_, ?_, hs⟩
      · rw [wg.freq_eq_weightFreq r hr, ← hwta]; exact hba
      · rw [wg.freq_eq_weightFreq r hr, ← hwta]; exact hca
    by_cases h1 : weightFreq wt' (wt' y) ≤ weightFreq wt' (wt' x) ∧
        weightFreq wt' (wt' z) ≤ weightFreq wt' (wt' x)
    · exact htri x y z hxy hyz hxz hsum h1.1 h1.2
    · by_cases h2 : weightFreq wt' (wt' z) ≤ weightFreq wt' (wt' y)
      · exact htri y x z hxy.symm hxz hyz (by omega) (by omega) h2
      · exact htri z x y hxz.symm hxy hyz.symm (by omega) (by omega) (by omega)
  · rintro ⟨_, _, x, y, z, hxy, hyz, hxz, _, _, _, hsum⟩
    exact ⟨x, y, z, hxy, hyz, hxz, hsum⟩

/-! ### 1. Unsigned Target-Sum Word-RAM Routine (`UnsignedNWT`) -/

namespace UnsignedNWT

/-- Number of caller registers (protocol `0..7`: inputs `0..4`, output `rOut = 5`,
witness `rWitX = 6`, `rWitZ = 7`, plus scratch `8..17`). -/
abbrev callerRegs : ℕ := 18
/-- Total register count `callerRegs + ProcessWeight.totalRegs r`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + ProcessWeight.totalRegs r

theorem callerRegs_eq : callerRegs = 18 := rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + ProcessWeight.totalRegs r := rfl

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `3`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `4`: workspace base address `workBase`. -/
abbrev rWork {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `5`: Boolean output flag `rOut`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `6`: witness endpoint `x` when `blk.providesWitness = true`. -/
abbrev rWitX {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Protocol register `7`: witness endpoint `z` when `blk.providesWitness = true`. -/
abbrev rWitZ {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩

private abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
private abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
private abbrev rD {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
private abbrev rUniqW {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
private abbrev rFreq {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
private abbrev rStart {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
private abbrev rYBuf {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
private abbrev rZBuf {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
private abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
private abbrev rR {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `SortAndGroup.code` (`Fin 22`). -/
abbrev sgBank {r : ℕ} (k : Fin 22) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    unfold totalRegs callerRegs
    rw [ProcessWeight.totalRegs_eq, ProcessWeight.callerRegs_eq]
    have := k.isLt; omega⟩

/-- Disjoint register bank for `ProcessWeight.code mm`. -/
abbrev pwBank {r : ℕ} (k : Fin (ProcessWeight.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem sgBank_injective {r : ℕ} : Function.Injective (sgBank (r := r)) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [sgBank] at hv
  exact Fin.ext (by omega)

theorem pwBank_injective {r : ℕ} : Function.Injective (pwBank (r := r)) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [pwBank] at hv
  exact Fin.ext (by omega)

theorem caller_ne_sgBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin 22) : sgBank k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [sgBank] at hv
  omega

theorem caller_ne_pwBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (ProcessWeight.totalRegs r)) : pwBank k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [pwBank] at hv
  omega

private def initZero {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0;
  rOut ← #0 ]

private def prepSG {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (sgBank SortAndGroup.rN) rN)⟫;
  ⟪.op (.copy (sgBank SortAndGroup.rWt) rWt)⟫;
  ⟪.op (.copy (sgBank SortAndGroup.rWork) rWork)⟫ ]

private def postSG {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rD (sgBank SortAndGroup.rD))⟫;
  rOne ← #1;
  rUniqW ← rWork + rN;
  rUniqW ← rUniqW + rN;
  rFreq ← rUniqW + rN;
  rStart ← rFreq + rN;
  rYBuf ← rStart + rN;
  rZBuf ← rYBuf + rN;
  rMat ← rZBuf + rN;
  rR ← #0 ]

private def prepPW {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (pwBank ProcessWeight.rN) rN)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rAdj) rAdj)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rWt) rWt)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rTarget) rTarget)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rD) rD)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rPerm) rWork)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rUniqW) rUniqW)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rFreq) rFreq)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rStart) rStart)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rYBuf) rYBuf)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rZBuf) rZBuf)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rMat) rMat)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rR) rR)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rOut) rOut)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rWitX) rWitX)⟫;
  ⟪.op (.copy (pwBank ProcessWeight.rWitZ) rWitZ)⟫ ]

private def finPW {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rOut (pwBank ProcessWeight.rOut))⟫;
  ⟪.op (.copy rWitX (pwBank ProcessWeight.rWitX))⟫;
  ⟪.op (.copy rWitZ (pwBank ProcessWeight.rWitZ))⟫;
  rR ← rR + rOne ]

private def rBody {r : ℕ} (blk : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepPW⟫;
  ⟪(ProcessWeight.code blk).rename pwBank⟫;
  ⟪finPW⟫ ]

private def sgPrefix {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪prepSG⟫;
  ⟪SortAndGroup.code.rename sgBank⟫;
  ⟪postSG⟫ ]

private def posBranch {r : ℕ} (blk : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪sgPrefix⟫;
  while rR < rD do [ ⟪rBody blk⟫ ] ]

/-- Generic unsigned target-`S` NWT Word-RAM subroutine parameterized by any
`blk : FilteredBlockCallee r` (handles all `n : ℕ`, including `n = 0`). -/
def codeBlock {r : ℕ} (blk : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪initZero⟫;
  if rZero < rN then [ ⟪posBranch blk⟫ ] else [ rOut ← #0 ] ]

/-- Unsigned target-`S` NWT Word-RAM subroutine calling `mm : SquareMMCallee r`. -/
def code {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs (r + 16)) :=
  codeBlock (OneBlock.toFilteredBlockCallee mm)

theorem sum_range_mm_monotone {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem)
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

theorem sum_range_div_mul_sq_le {n d : ℕ} {wt' : Fin n → ℕ} {pb ub fb sb : ℕ} {mem : ℕ → ℕ}
    (wg : WeightGroups n d wt' pb ub fb sb mem) :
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

private theorem exec_prepPW {r w n adjBase wtBase S d workBase rIdx : ℕ}
    (u : Data (totalRegs r))
    (huN : u.regs rN = n) (huAdj : u.regs rAdj = adjBase) (huWt : u.regs rWt = wtBase)
    (huT : u.regs rTarget = S) (huD : u.regs rD = d) (huWork : u.regs rWork = workBase)
    (huUW : u.regs rUniqW = workBase + 2 * n) (huFr : u.regs rFreq = workBase + 3 * n)
    (huSt : u.regs rStart = workBase + 4 * n) (huYB : u.regs rYBuf = workBase + 5 * n)
    (huZB : u.regs rZBuf = workBase + 6 * n) (huMat : u.regs rMat = workBase + 7 * n)
    (huR : u.regs rR = rIdx) :
    ∃ q, ExecWithin w prepPW u q 16 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k) ∧
      q.regs (pwBank ProcessWeight.rN) = n ∧ q.regs (pwBank ProcessWeight.rAdj) = adjBase ∧
      q.regs (pwBank ProcessWeight.rWt) = wtBase ∧ q.regs (pwBank ProcessWeight.rTarget) = S ∧
      q.regs (pwBank ProcessWeight.rD) = d ∧ q.regs (pwBank ProcessWeight.rPerm) = workBase ∧
      q.regs (pwBank ProcessWeight.rUniqW) = workBase + 2 * n ∧
      q.regs (pwBank ProcessWeight.rFreq) = workBase + 3 * n ∧
      q.regs (pwBank ProcessWeight.rStart) = workBase + 4 * n ∧
      q.regs (pwBank ProcessWeight.rYBuf) = workBase + 5 * n ∧
      q.regs (pwBank ProcessWeight.rZBuf) = workBase + 6 * n ∧
      q.regs (pwBank ProcessWeight.rMat) = workBase + 7 * n ∧
      q.regs (pwBank ProcessWeight.rR) = rIdx ∧
      q.regs (pwBank ProcessWeight.rOut) = u.regs rOut ∧
      q.regs (pwBank ProcessWeight.rWitX) = u.regs rWitX ∧
      q.regs (pwBank ProcessWeight.rWitZ) = u.regs rWitZ ∧ q.mem = u.mem := by
  have hne : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ k : Fin (ProcessWeight.totalRegs r), a ≠ pwBank k :=
    fun a ha k h => caller_ne_pwBank a ha k h.symm
  have hpw_ne1 : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ), Function.update f (pwBank 1) v a = f a :=
    fun a ha v f => Function.update_of_ne (hne a ha 1) v f
  have hpw1_ne : ∀ k : Fin (ProcessWeight.totalRegs r), 2 ≤ k.val →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ),
        Function.update f (pwBank k) v (pwBank 1) = f (pwBank 1) := fun k hk v f =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val (pwBank_injective h)
      have hlt : 1 < ProcessWeight.totalRegs r := by
        rw [ProcessWeight.totalRegs_eq, ProcessWeight.callerRegs_eq]; omega
      simp only [Fin.val_one', Nat.mod_eq_of_lt hlt] at hv; omega) v f
  have hpw01 : pwBank (r := r) 0 ≠ pwBank 1 := fun h => by
    have hv := congrArg Fin.val (pwBank_injective h)
    have hlt : 1 < ProcessWeight.totalRegs r := by
      rw [ProcessWeight.totalRegs_eq, ProcessWeight.callerRegs_eq]; omega
    simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hlt] at hv; omega
  have huN' : u.regs 0 = n := huN
  have huAdj' : u.regs 1 = adjBase := huAdj
  refine WP.exists_execWithin ?_
  unfold prepPW
  wram_exec []
  refine ⟨fun k hk => by simp only [Data.set_regs, Function.update_of_ne (hne k hk _)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [callerRegs, hpw_ne1, hpw01, huN']
  · simp [callerRegs, hpw_ne1, hpw1_ne, huAdj']
  · simp [callerRegs, hpw_ne1, huWt]
  · simp [callerRegs, hpw_ne1, huT]
  · simp [callerRegs, hpw_ne1, huD]
  · simp [callerRegs, hpw_ne1, huWork]
  · simp [callerRegs, hpw_ne1, huUW]
  · simp [callerRegs, hpw_ne1, huFr]
  · simp [callerRegs, hpw_ne1, huSt]
  · simp [callerRegs, hpw_ne1, huYB]
  · simp [callerRegs, hpw_ne1, huZB]
  · simp [callerRegs, hpw_ne1, huMat]
  · simp [callerRegs, hpw_ne1, huR]
  · simp [callerRegs, hpw_ne1]
  · simp [callerRegs, hpw_ne1]
  · simp [callerRegs, hpw_ne1]

private abbrev weightGroups_reframe {n d workBase : ℕ} {wt' : Fin n → ℕ} {m0 m1 : ℕ → ℕ}
    (wg0 : WeightGroups n d wt' workBase (workBase + 2 * n) (workBase + 3 * n) (workBase + 4 * n)
      m0) (hEq : ∀ a < workBase + 5 * n, m1 a = m0 a) :
    WeightGroups n d wt' workBase (workBase + 2 * n) (workBase + 3 * n) (workBase + 4 * n) m1 :=
  { wg0 with
    perm_holds := wg0.perm_holds.frame fun a _ ha2 => by
      have hplen : wg0.perm.length = n := by simpa using wg0.perm_perm.length_eq
      exact hEq a (by omega)
    uniqW_holds := wg0.uniqW_holds.frame fun a _ ha2 => by
      have hd := wg0.d_le; rw [wg0.uniqW_len] at ha2; exact hEq a (by omega)
    freq_holds := wg0.freq_holds.frame fun a _ ha2 => by
      have hd := wg0.d_le; rw [wg0.freq_len] at ha2; exact hEq a (by omega)
    start_holds := wg0.start_holds.frame fun a _ ha2 => by
      have hd := wg0.d_le; rw [wg0.start_len] at ha2; exact hEq a (by omega) }

private theorem exec_sgPrefix {r w n adjBase wtBase S workBase : ℕ}
    (u0 : Data (totalRegs r)) (wt' : Fin n → ℕ)
    (hn : 1 ≤ n) (hwt_lt : wtBase + n ≤ workBase)
    (hfit_mem : Fits w (workBase + 7 * n + 3 * (n * n) + n + 2))
    (h0N : u0.regs rN = n) (h0Adj : u0.regs rAdj = adjBase) (h0Wt : u0.regs rWt = wtBase)
    (h0T : u0.regs rTarget = S) (h0Work : u0.regs rWork = workBase) (h0Out : u0.regs rOut = 0)
    (hmWt : ∀ v : Fin n, u0.mem (wtBase + v.val) = wt' v) :
    ∃ (u3 : Data (totalRegs r)) (d : ℕ)
      (_wg0 : WeightGroups n d wt' workBase (workBase + 2 * n) (workBase + 3 * n)
        (workBase + 4 * n) u3.mem),
      ExecWithin w sgPrefix u0 u3 (3 + ((52 * n * Nat.clog 2 n + 24 * n + 26) + 10)) ∧
      u3.regs rN = n ∧ u3.regs rAdj = adjBase ∧ u3.regs rWt = wtBase ∧
      u3.regs rTarget = S ∧ u3.regs rWork = workBase ∧ u3.regs rOut = 0 ∧
      u3.regs rOne = 1 ∧ u3.regs rD = d ∧
      u3.regs rUniqW = workBase + 2 * n ∧ u3.regs rFreq = workBase + 3 * n ∧
      u3.regs rStart = workBase + 4 * n ∧ u3.regs rYBuf = workBase + 5 * n ∧
      u3.regs rZBuf = workBase + 6 * n ∧ u3.regs rMat = workBase + 7 * n ∧
      u3.regs rR = 0 ∧ ∀ a < workBase, u3.mem a = u0.mem a := by
  have hfit1 : Fits w 1 := hfit_mem.of_le (by omega)
  have hne_sg : ∀ (a : Fin (totalRegs r)), a.val < callerRegs → ∀ k : Fin 22, a ≠ sgBank k :=
    fun a ha k h => caller_ne_sgBank a ha k h.symm
  have hsg01 : sgBank (r := r) 0 ≠ sgBank 1 := fun h => by
    have hv := congrArg Fin.val (sgBank_injective h); simp at hv
  have h0N' : u0.regs 0 = n := h0N
  have hprepSG : ∃ u1, ExecWithin w prepSG u0 u1 3 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → u1.regs k = u0.regs k) ∧
      u1.regs (sgBank SortAndGroup.rN) = n ∧ u1.regs (sgBank SortAndGroup.rWt) = wtBase ∧
      u1.regs (sgBank SortAndGroup.rWork) = workBase ∧ u1.mem = u0.mem := by
    refine WP.exists_execWithin ?_
    unfold prepSG
    wram_exec []
    refine ⟨fun k hk => by simp only [Data.set_regs, Function.update_of_ne (hne_sg k hk _)],
      ?_, ?_, ?_, rfl⟩
    all_goals
      simp [callerRegs, hsg01, h0N', h0Wt, h0Work]
  obtain ⟨u1, eu1, h1Frame, h1SGN, h1SGWt, h1SGWork, h1Mem⟩ := hprepSG
  obtain ⟨ySG, d, wg0, eySG, _, _, _, hSGD, hSGMod⟩ :=
    SortAndGroup.exec (u1.comap sgBank) wt' hn hwt_lt (hfit_mem.of_le (by omega))
      h1SGN h1SGWt h1SGWork (fun v => by change u1.mem _ = _; rw [h1Mem]; exact hmWt v)
  obtain ⟨u2, eu2, hu2_comap, hu2_frame⟩ :=
    ExecWithin.rename_post (Q := fun b => b = ySG) sgBank_injective ⟨ySG, eySG, rfl⟩
  have h2Mem_eq : u2.mem = ySG.mem := congrArg Data.mem hu2_comap
  have h2Reg : ∀ k : Fin (totalRegs r), k.val < callerRegs → u2.regs k = u0.regs k := fun k hk => by
    rw [hu2_frame k (caller_ne_sgBank k hk), h1Frame k hk]
  have h2SGD : u2.regs (sgBank SortAndGroup.rD) = d := by
    have := congrArg (fun b => b.regs SortAndGroup.rD) hu2_comap
    simpa [hSGD] using this
  have h2MemPres : ∀ a < workBase, u2.mem a = u0.mem a := fun a ha => by
    rw [h2Mem_eq, ← h1Mem]
    exact Modifies.block_iff.mp hSGMod a (by dsimp only; omega)
  have hpostSG : ∃ u3, ExecWithin w postSG u2 u3 10 ∧
      u3.regs rN = n ∧ u3.regs rAdj = adjBase ∧ u3.regs rWt = wtBase ∧
      u3.regs rTarget = S ∧ u3.regs rWork = workBase ∧ u3.regs rOut = 0 ∧
      u3.regs rOne = 1 ∧ u3.regs rD = d ∧
      u3.regs rUniqW = workBase + 2 * n ∧ u3.regs rFreq = workBase + 3 * n ∧
      u3.regs rStart = workBase + 4 * n ∧ u3.regs rYBuf = workBase + 5 * n ∧
      u3.regs rZBuf = workBase + 6 * n ∧ u3.regs rMat = workBase + 7 * n ∧
      u3.regs rR = 0 ∧ u3.mem = u2.mem := by
    refine WP.exists_execWithin ?_
    unfold postSG
    have h2N : u2.regs rN = n := by rw [h2Reg _ (by simp [callerRegs]), h0N]
    have h2Adj : u2.regs rAdj = adjBase := by rw [h2Reg _ (by simp [callerRegs]), h0Adj]
    have h2Wt : u2.regs rWt = wtBase := by rw [h2Reg _ (by simp [callerRegs]), h0Wt]
    have h2T : u2.regs rTarget = S := by rw [h2Reg _ (by simp [callerRegs]), h0T]
    have h2Work : u2.regs rWork = workBase := by rw [h2Reg _ (by simp [callerRegs]), h0Work]
    have h2Out : u2.regs rOut = 0 := by rw [h2Reg _ (by simp [callerRegs]), h0Out]
    wram_exec [h2SGD, h2Work, h2N, hfit1,
      hfit_mem.of_le (by omega : workBase + n ≤ workBase + 7 * n + 3 * (n * n) + n + 2),
      hfit_mem.of_le (by omega : workBase + n + n ≤ workBase + 7 * n + 3 * (n * n) + n + 2),
      hfit_mem.of_le (by omega : workBase + n + n + n ≤ workBase + 7 * n + 3 * (n * n) + n + 2),
      hfit_mem.of_le (by omega : workBase + n + n + n + n ≤ workBase + 7 * n + 3 * (n * n) + n + 2),
      hfit_mem.of_le (by omega : workBase + n + n + n + n + n ≤
        workBase + 7 * n + 3 * (n * n) + n + 2),
      hfit_mem.of_le (by omega : workBase + n + n + n + n + n + n ≤
        workBase + 7 * n + 3 * (n * n) + n + 2),
      hfit_mem.of_le (by omega : workBase + n + n + n + n + n + n + n ≤
        workBase + 7 * n + 3 * (n * n) + n + 2)]
    exact ⟨by wram_simp [h2N], by wram_simp [h2Adj], by wram_simp [h2Wt], by wram_simp [h2T],
      by wram_simp [h2Work], by wram_simp [h2Out], by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; omega, by wram_simp; omega, by wram_simp, rfl⟩
  obtain ⟨u3, eu3, h3N, h3Adj, h3Wt, h3T, h3Work, h3Out, h3One, h3D, h3UW, h3Fr, h3St, h3YB,
    h3ZB, h3Mat, h3R, h3Mem⟩ := hpostSG
  let wg3 := weightGroups_reframe (m1 := u3.mem) wg0 (fun a _ => by rw [h3Mem, h2Mem_eq])
  exact ⟨u3, d, wg3, by unfold sgPrefix; exact eu1.seq (eu2.seq eu3),
    h3N, h3Adj, h3Wt, h3T, h3Work, h3Out, h3One, h3D, h3UW, h3Fr, h3St, h3YB, h3ZB, h3Mat, h3R,
    fun a ha => by rw [h3Mem]; exact h2MemPres a ha⟩

/-- Generic unconditional execution theorem for `UnsignedNWT.codeBlock blk` (`1 ≤ n`). -/
theorem exec_unconditional_block {r w n adjBase wtBase S workBase maxW : ℕ}
    (blk : FilteredBlockCallee r) (x : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (hn : 1 ≤ n)
    (hadj_lt : adjBase + n * n ≤ workBase) (hwt_lt : wtBase + n ≤ workBase)
    (hwt_le : ∀ v, wt' v ≤ maxW)
    (hfit_mem : Fits w (workBase + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_blk : blk.widthCoeff * Nat.clog 2 (workBase + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrT : x.regs rTarget = S) (hrWork : x.regs rWork = workBase)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v) :
    ∃ (y : Data (totalRegs r)) (d : ℕ)
      (wg : WeightGroups n d wt' workBase (workBase + 2 * n) (workBase + 3 * n) (workBase + 4 * n)
        y.mem),
      ExecWithin w (codeBlock blk) x y
        (4 * ((Finset.range d).sum fun i =>
          if hi : i < d then
            let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
            (n / f) * blk.time f
          else 0) + 400 * (n * n)) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rTarget = S ∧ y.regs rWork = workBase ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ HasTargetTriangle G wt' S) ∧
      (blk.providesWitness = true → y.regs rOut = 1 →
        IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) ∧
      ∀ a < workBase, y.mem a = x.mem a := by
  have hinit : ∃ u0, ExecWithin w initZero x u0 2 ∧
      u0.regs rN = n ∧ u0.regs rAdj = adjBase ∧ u0.regs rWt = wtBase ∧
      u0.regs rTarget = S ∧ u0.regs rWork = workBase ∧
      u0.regs rZero = 0 ∧ u0.regs rOut = 0 ∧ u0.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold initZero
    wram_exec []
    exact ⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrT],
      by wram_simp [hrWork], by wram_simp, by wram_simp, rfl⟩
  obtain ⟨u0, eu0, h0N, h0Adj, h0Wt, h0T, h0Work, h0Z, h0Out, h0Mem⟩ := hinit
  have hcond_pos : (Cond.lt rZero rN).Holds u0 := by rw [Cond.holds_lt, h0Z, h0N]; omega
  obtain ⟨u3, d, wg0, eSG, h3N, h3Adj, h3Wt, h3T, h3Work, h3Out, h3One, h3D, h3UW, h3Fr, h3St,
    h3YB, h3ZB, h3Mat, h3R, h3MemPres⟩ :=
    exec_sgPrefix u0 wt' hn hwt_lt hfit_mem h0N h0Adj h0Wt h0T h0Work h0Out
      (fun v => by rw [h0Mem]; exact hmWt v)
  have h3MemPres_x : ∀ a < workBase, u3.mem a = x.mem a := fun a ha => by
    rw [h3MemPres a ha, h0Mem]
  -- Loop over `rIdx = 0 .. d - 1`
  let RInv (rIdx : ℕ) (u : Data (totalRegs r)) : Prop :=
    u.regs rN = n ∧ u.regs rAdj = adjBase ∧ u.regs rWt = wtBase ∧
    u.regs rTarget = S ∧ u.regs rWork = workBase ∧ u.regs rOne = 1 ∧ u.regs rD = d ∧
    u.regs rUniqW = workBase + 2 * n ∧ u.regs rFreq = workBase + 3 * n ∧
    u.regs rStart = workBase + 4 * n ∧ u.regs rYBuf = workBase + 5 * n ∧
    u.regs rZBuf = workBase + 6 * n ∧ u.regs rMat = workBase + 7 * n ∧
    u.regs rR = rIdx ∧ u.regs rOut ≤ 1 ∧
    (u.regs rOut = 1 → HasTargetTriangle G wt' S) ∧
    (∀ (k : ℕ) (hk : k < d), k < rIdx →
      HasTargetAtWeight G wt' S (wg0.uniqW[k]'(by rw [wg0.uniqW_len]; exact hk))
        (wg0.freq[k]'(by rw [wg0.freq_len]; exact hk)) → u.regs rOut = 1) ∧
    (blk.providesWitness = true → u.regs rOut = 1 →
      IsValidTargetXZ G wt' S (u.regs rWitX) (u.regs rWitZ)) ∧
    (∀ a < workBase + 5 * n, u.mem a = u3.mem a)
  let rCost (k : ℕ) : ℕ :=
    if hk : k < d then
      let f := wg0.freq[k]'(by rw [wg0.freq_len]; exact hk)
      4 * (n / f) * blk.time f + 104 * n * f + 145 * n + 22
    else 0
  have hpw_b1 : adjBase + n * n ≤ workBase + 5 * n := by linarith
  have hpw_b2 : wtBase + n ≤ workBase + 5 * n := by linarith
  have hpw_b3 : workBase + n ≤ workBase + 5 * n := by linarith
  have hpw_b4 : workBase + 2 * n + d ≤ workBase + 5 * n := by have := wg0.d_le; linarith
  have hpw_b5 : workBase + 3 * n + d ≤ workBase + 5 * n := by have := wg0.d_le; linarith
  have hpw_b6 : workBase + 4 * n + d ≤ workBase + 5 * n := by have := wg0.d_le; linarith
  have hpw_b7 : workBase + 5 * n + n ≤ workBase + 6 * n := by linarith
  have hpw_b8 : workBase + 6 * n + n ≤ workBase + 7 * n := by linarith
  have hstep : ∀ (rIdx : ℕ) (hr : rIdx < d) (u : Data (totalRegs r)), RInv rIdx u →
      ∃ v, ExecWithin w (rBody blk) u v (rCost rIdx) ∧ RInv (rIdx + 1) v := by
    intro rIdx hr u ⟨huN, huAdj, huWt, huT, huWork, hu1, huD, huUW, huFr, huSt, huYB, huZB,
      huMat, huR, huOutLe, huOutS, huOutC, huWit, huMem⟩
    have hfR1 : Fits w (rIdx + 1) := hfit_mem.of_le (by
      have := wg0.d_le; linarith [Nat.zero_le workBase, Nat.zero_le (n * n)])
    obtain ⟨q, eq, hqFrame, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        hqMem⟩ := exec_prepPW u huN huAdj huWt huT huD huWork huUW huFr huSt huYB huZB huMat huR
    have hq_eq_u3 : ∀ a < workBase + 5 * n, (q.comap pwBank).mem a = u3.mem a := fun a ha => by
      change q.mem a = u3.mem a; rw [hqMem, huMem a ha]
    let hwg_q := weightGroups_reframe wg0 hq_eq_u3
    have hqAdj : ∀ a b : Fin n, (q.comap pwBank).mem (adjBase + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0 := by
      intro a b
      have hlt_work : adjBase + a.val * n + b.val < workBase := by
        have h1' : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1'
        have := b.isLt; linarith
      change q.mem _ = _
      rw [hqMem, huMem _ (Nat.lt_of_lt_of_le hlt_work (Nat.le_add_right _ _)),
        h3MemPres_x _ hlt_work]
      exact hmAdj a b
    have hqWt : ∀ v : Fin n, (q.comap pwBank).mem (wtBase + v.val) = wt' v := by
      intro v
      have hlt_work : wtBase + v.val < workBase :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.isLt _) hwt_lt
      change q.mem _ = _
      rw [hqMem, huMem _ (Nat.lt_of_lt_of_le hlt_work (Nat.le_add_right _ _)),
        h3MemPres_x _ hlt_work]
      exact hmWt v
    obtain ⟨q2, eq2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hq2OutLe, hq2Mono, hq2Sound, hq2Comp,
        hq2Wit, hq2Mem⟩, hq2Frame⟩ :=
      ExecWithin.rename_post pwBank_injective
        (ProcessWeight.exec blk (q.comap pwBank) G wt' hwg_q hr
          hpw_b1 hpw_b2 hpw_b3 hpw_b4 hpw_b5 hpw_b6 hpw_b7 hpw_b8
          hwt_le hfit_mem hfit_wt hw_blk
          h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
          (by change q.regs (pwBank ProcessWeight.rOut) ≤ 1; rw [h13]; exact huOutLe)
          hqAdj hqWt)
    have hq2Eq : ∀ k : Fin (totalRegs r), k.val < callerRegs → q2.regs k = u.regs k :=
      fun k hk => by
      rw [hq2Frame k (caller_ne_pwBank k hk), hqFrame k hk]
    have hfin : ∃ v, ExecWithin w finPW q2 v 4 ∧
        v.regs rOut = q2.regs (pwBank ProcessWeight.rOut) ∧
        v.regs rWitX = q2.regs (pwBank ProcessWeight.rWitX) ∧
        v.regs rWitZ = q2.regs (pwBank ProcessWeight.rWitZ) ∧
        v.regs rR = rIdx + 1 ∧ v.mem = q2.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rOut → k ≠ rWitX → k ≠ rWitZ → k ≠ rR →
          v.regs k = q2.regs k) := by
      refine WP.exists_execWithin ?_
      unfold finPW
      have hq2R : q2.regs rR = rIdx := by rw [hq2Eq _ (by simp [callerRegs]), huR]
      have hq2One : q2.regs rOne = 1 := by rw [hq2Eq _ (by simp [callerRegs]), hu1]
      wram_exec [hq2R, hq2One, hfR1]
      exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl,
        fun k h1 h2 h3 h4 => by
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, Function.update_of_ne h4]⟩
    obtain ⟨v, ev, hvOut, hvWX, hvWZ, hvR, hvMem, hvReg⟩ := hfin
    have hvEq : ∀ k : Fin (totalRegs r), k.val < callerRegs →
        k ≠ rOut → k ≠ rWitX → k ≠ rWitZ → k ≠ rR → v.regs k = u.regs k :=
      fun k hk h1 h2 h3 h4 => by rw [hvReg k h1 h2 h3 h4, hq2Eq k hk]
    have ht_step : 16 + ((4 * (n / wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr)) *
        blk.time (wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr)) +
        104 * n * wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr) + 145 * n) + 4) ≤ rCost rIdx := by
      dsimp only [rCost]
      simp only [hr, ↓reduceDIte]
      have h := Nat.add_comm (4 * (n / wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr)) *
        blk.time (wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr)) +
        104 * n * wg0.freq[rIdx]'(by rw [wg0.freq_len]; exact hr) + 145 * n) 22
      linarith
    unfold rBody
    refine ⟨v, (eq.seq (eq2.seq ev)).mono
        (by dsimp only [hwg_q, weightGroups_reframe]; exact ht_step),
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huN],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huAdj],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huWt],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huT],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huWork],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hu1],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huD],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huUW],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huFr],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huSt],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huYB],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huZB],
      by rw [hvEq _ (by simp [callerRegs]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huMat],
      hvR, hvOut ▸ hq2OutLe, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hvOut] at h
      rcases hq2Sound h with h1 | h2
      · exact huOutS (h13 ▸ h1)
      · exact h2
    · intro k hk hlt hHas
      rw [hvOut]
      by_cases hkeq : k = rIdx
      · subst hkeq; exact hq2Comp hHas
      · exact hq2Mono (by
          change q.regs (pwBank ProcessWeight.rOut) = 1
          rw [h13]
          exact huOutC k hk (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hkeq) hHas)
    · intro hprov h
      rw [hvOut] at h; rw [hvWX, hvWZ]
      rcases hq2Wit hprov h with ⟨h0', h1', h2'⟩ | hxz
      · have hx : q2.regs (pwBank ProcessWeight.rWitX) = u.regs rWitX := h1'.trans h14
        have hz : q2.regs (pwBank ProcessWeight.rWitZ) = u.regs rWitZ := h2'.trans h15
        rw [hx, hz]; exact huWit hprov (h13 ▸ h0')
      · exact hxz
    · intro a ha
      rw [hvMem]
      have h1 : q2.mem a = q.mem a := hq2Mem a ha
      rw [h1, hqMem]; exact huMem a ha
  -- Sum induction over `rIdx = 0 .. d`
  have hloop : ∀ k ≤ d, ∀ u, RInv (d - k) u →
      ∃ y, ExecWithin w (.loop (.lt rR rD) (rBody blk)) u y
          ((Finset.range k).sum (fun j => rCost (d - k + j) + 2) + 2) ∧
        RInv d y := by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      have hcond : ¬(Cond.lt rR rD).Holds u := by
        simp [Cond.holds_lt, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨u, (ExecWithin.loop_exit hcond).mono (by simp), by simpa using hu⟩
    | succ k' ih =>
      intro hkle u hu
      have hr_lt : d - (k' + 1) < d := by omega
      have hcond : (Cond.lt rR rD).Holds u := by
        simp [Cond.holds_lt, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr_lt]
      obtain ⟨v, ev, hv⟩ := hstep (d - (k' + 1)) hr_lt u hu
      have hsub : d - (k' + 1) + 1 = d - k' := by omega
      obtain ⟨y, ey, hy⟩ := ih (by omega) v (hsub ▸ hv)
      refine ⟨y, (ExecWithin.loop_iter hcond ev ey).mono ?_, hy⟩
      have hsum_shift : (Finset.range (k' + 1)).sum (fun j => rCost (d - (k' + 1) + j) + 2) =
          (rCost (d - (k' + 1)) + 2) + (Finset.range k').sum (fun j => rCost (d - k' + j) + 2) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hidx : d - (k' + 1) + (j + 1) = d - k' + j := by omega
        rw [hidx]
      rw [hsum_shift]
      omega
  have hu3_inv : RInv (d - d) u3 := by
    rw [Nat.sub_self]
    exact ⟨h3N, h3Adj, h3Wt, h3T, h3Work, h3One, h3D, h3UW, h3Fr, h3St, h3YB, h3ZB, h3Mat,
      h3R, by omega, fun h => by omega, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => by omega, fun _ _ => rfl⟩
  obtain ⟨y, ey, hy⟩ := hloop d le_rfl u3 hu3_inv
  obtain ⟨hyN, hyAdj, hyWt, hyT, hyWork, _, _, _, _, _, _, _, _, _, hyOutLe, hyOutS, hyOutC,
    hyWit, hyMem⟩ := hy
  let hwg_y := weightGroups_reframe (m1 := y.mem) wg0 (fun a ha => hyMem a ha)
  have hsum_bound :
      (Finset.range d).sum (fun j => rCost (d - d + j) + 2) ≤
        4 * ((Finset.range d).sum fun i =>
          if hi : i < d then
            let f := wg0.freq[i]'(by rw [wg0.freq_len]; exact hi)
            (n / f) * blk.time f
          else 0) + 273 * (n * n) := by
    simp only [Nat.sub_self, Nat.zero_add]
    have hsplit : (Finset.range d).sum (fun i => rCost i + 2) =
        4 * ((Finset.range d).sum fun i =>
          if hi : i < d then (n / wg0.freq[i]'(by rw [wg0.freq_len]; exact hi)) *
            blk.time (wg0.freq[i]'(by rw [wg0.freq_len]; exact hi)) else 0) +
        104 * n * ((Finset.range d).sum fun i =>
          if hi : i < d then wg0.freq[i]'(by rw [wg0.freq_len]; exact hi) else 0) +
        (Finset.range d).sum (fun _ => 145 * n + 24) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      simp only [rCost, hid, ↓reduceDIte]
      ring
    rw [hsplit, wg0.sum_freq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hd_le : d ≤ n := wg0.d_le
    have h1 : d * (145 * n + 24) ≤ n * (145 * n + 24) := Nat.mul_le_mul_right _ hd_le
    have h2 : n * 24 ≤ 24 * (n * n) := by
      calc n * 24 = 24 * n := by ring
        _ ≤ 24 * (n * n) := Nat.mul_le_mul_left 24 (Nat.le_mul_self n)
    have h3 : n * (145 * n + 24) = 145 * (n * n) + n * 24 := by ring
    have h4 : 104 * n * n = 104 * (n * n) := by ring
    linarith
  have hclog : 52 * n * Nat.clog 2 n ≤ 52 * (n * n) := by
    calc 52 * n * Nat.clog 2 n = 52 * (n * Nat.clog 2 n) := by ring
      _ ≤ 52 * (n * n) := Nat.mul_le_mul_left 52 (Nat.mul_le_mul_left n (clog_two_le_self n))
  have htot :
      2 + (3 + ((52 * n * Nat.clog 2 n + 24 * n + 26) + 10) +
        ((Finset.range d).sum (fun j => rCost (d - d + j) + 2) + 2) + 1) ≤
      4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg0.freq[i]'(by rw [wg0.freq_len]; exact hi)
          (n / f) * blk.time f
        else 0) + 400 * (n * n) := by
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have h2 : 1 ≤ n * n := Nat.mul_le_mul hn hn
    linarith
  have hpos_exec : ExecWithin w (posBranch blk) u0 y
      (3 + ((52 * n * Nat.clog 2 n + 24 * n + 26) + 10) +
        ((Finset.range d).sum (fun j => rCost (d - d + j) + 2) + 2)) := by
    unfold posBranch
    exact eSG.seq ey
  have hfull_exec : ExecWithin w (codeBlock blk) x y
      (4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg0.freq[i]'(by rw [wg0.freq_len]; exact hi)
          (n / f) * blk.time f
        else 0) + 400 * (n * n)) := by
    unfold codeBlock
    exact (eu0.seq (ExecWithin.branch_pos hcond_pos hpos_exec)).mono htot
  refine ⟨y, d, hwg_y, hfull_exec, hyN, hyAdj, hyWt, hyT, hyWork, hyOutLe, ?_, hyWit,
    fun a ha => by
      rw [hyMem a (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))]
      exact h3MemPres_x a ha⟩
  constructor
  · exact hyOutS
  · intro hTri
    obtain ⟨rIdx, hrIdx, hHas⟩ :=
      (hasTargetTriangle_iff_exists_hasTargetAtWeight G wt' S wg0).mp hTri
    exact hyOutC rIdx hrIdx hrIdx hHas

/-- Unconditional (Footnote 1) execution theorem for `UnsignedNWT.code mm` (`1 ≤ n`). -/
theorem exec_unconditional {r w n adjBase wtBase S workBase maxW : ℕ}
    (mm : SquareMMCallee r) (x : Data (totalRegs (r + 16)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (hn : 1 ≤ n)
    (hadj_lt : adjBase + n * n ≤ workBase) (hwt_lt : wtBase + n ≤ workBase)
    (hwt_le : ∀ v, wt' v ≤ maxW)
    (hfit_mem : Fits w (workBase + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (workBase + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrT : x.regs rTarget = S) (hrWork : x.regs rWork = workBase)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v) :
    ∃ (y : Data (totalRegs (r + 16))) (d : ℕ)
      (wg : WeightGroups n d wt' workBase (workBase + 2 * n) (workBase + 3 * n) (workBase + 4 * n)
        y.mem),
      ExecWithin w (code mm) x y
        (4 * ((Finset.range d).sum fun i =>
          if hi : i < d then
            let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
            (n / f) * mm.time f
          else 0) + 850 * (n * n)) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rTarget = S ∧ y.regs rWork = workBase ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ HasTargetTriangle G wt' S) ∧
      (y.regs rOut = 1 → IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) ∧
      ∀ a < workBase, y.mem a = x.mem a := by
  obtain ⟨y, d, wg, ey, hyN, hyAdj, hyWt, hyT, hyWork, hyOutLe, hyOutIff, hyWit, hyMem⟩ :=
    exec_unconditional_block (OneBlock.toFilteredBlockCallee mm)
      x G wt' hn hadj_lt hwt_lt hwt_le hfit_mem hfit_wt
      (by rw [OneBlock.toFilteredBlockCallee_widthCoeff]; exact hw_mm)
      hrN hrAdj hrWt hrT hrWork hmAdj hmWt
  have hsplit : (Finset.range d).sum (fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
        (n / f) * (OneBlock.toFilteredBlockCallee mm).time f
      else 0) =
      ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * mm.time f
        else 0) +
      100 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * (f * f)
        else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    simp only [hid, ↓reduceDIte, OneBlock.toFilteredBlockCallee_time]; ring
  have hsq_sum := sum_range_div_mul_sq_le wg
  unfold code
  exact ⟨y, d, wg, ey.mono (by rw [hsplit]; dsimp only at hsq_sum ⊢; omega),
    hyN, hyAdj, hyWt, hyT, hyWork, hyOutLe, hyOutIff,
    hyWit (OneBlock.toFilteredBlockCallee_providesWitness mm), hyMem⟩

/-- Execution theorem for `UnsignedNWT.code mm` under Assumption 2 (`IsMMMonotone mm.time`):
decides `HasTargetTriangle G wt' S` in `≤ 854 * mm.time n` charged instructions (for `1 ≤ n`),
or `≤ 8` instructions for `n = 0`, preserving all memory `< workBase` and producing valid witness
endpoints `rWitX, rWitZ` whenever `rOut = 1`. -/
theorem exec {r w n adjBase wtBase S workBase maxW : ℕ}
    (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time) (x : Data (totalRegs (r + 16)))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (hadj_lt : adjBase + n * n ≤ workBase) (hwt_lt : wtBase + n ≤ workBase)
    (hwt_le : ∀ v, wt' v ≤ maxW)
    (hfit_mem : Fits w (workBase + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (workBase + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrT : x.regs rTarget = S) (hrWork : x.regs rWork = workBase)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v) :
    ∃ y : Data (totalRegs (r + 16)),
      ExecWithin w (code mm) x y (if n = 0 then 8 else 854 * mm.time n) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rTarget = S ∧ y.regs rWork = workBase ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ HasTargetTriangle G wt' S) ∧
      (y.regs rOut = 1 → IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) ∧
      ∀ a < workBase, y.mem a = x.mem a := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte]
    refine WP.exists_execWithin ?_
    unfold code codeBlock initZero
    wram_exec [hrN]
    refine ⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrT],
      by wram_simp [hrWork], by wram_simp, ?_, fun h => by wram_simp at h, fun _ _ => rfl⟩
    wram_simp
    exact ⟨False.elim, fun ⟨v, _⟩ => Fin.elim0 v⟩
  · simp only [hn0, ↓reduceIte]
    have hn1 : 1 ≤ n := by omega
    obtain ⟨y, d, wg, ey, hyN, hyAdj, hyWt, hyT, hyWork, hyOutLe, hyOutIff, hyWit, hyMem⟩ :=
      exec_unconditional mm x G wt' hn1 hadj_lt hwt_lt hwt_le hfit_mem hfit_wt hw_mm
        hrN hrAdj hrWt hrT hrWork hmAdj hmWt
    have hsum_le : (Finset.range d).sum (fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * mm.time f
        else 0) ≤ mm.time n := sum_range_mm_monotone wg hMM hn1
    have hsq_le : n * n ≤ mm.time n := by
      simpa only [sq] using mm.sq_le_time hMM hn1
    exact ⟨y, ey.mono (by omega), hyN, hyAdj, hyWt, hyT, hyWork, hyOutLe, hyOutIff, hyWit, hyMem⟩

end UnsignedNWT

/-! ### 2. Full End-to-End Signed Word-RAM Program for Theorem 1 (`thm:exact`) -/

namespace ExactNWT

/-- Number of caller registers for the top-level signed `NWT` program. -/
abbrev callerRegs : ℕ := 10
/-- Total register count `callerRegs + UnsignedNWT.totalRegs r`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + UnsignedNWT.totalRegs r

private abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
private abbrev rEnc {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
private abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
private abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
private abbrev rWork {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
private abbrev rB {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
private abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Output register `7`: holds `1` iff `(G, wt)` has a zero-weight triangle. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
private abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `ShiftWeights.code`. -/
abbrev swBank {r : ℕ} (k : Fin 10) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    unfold totalRegs callerRegs UnsignedNWT.totalRegs UnsignedNWT.callerRegs
    have := k.isLt; omega⟩

/-- Disjoint register bank for `UnsignedNWT.codeBlock`. -/
abbrev unwtBank {r : ℕ} (k : Fin (UnsignedNWT.totalRegs r)) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem swBank_injective {r : ℕ} : Function.Injective (swBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [swBank] at hv; exact Fin.ext (by omega)

theorem unwtBank_injective {r : ℕ} : Function.Injective (unwtBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [unwtBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_swBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs) (k : Fin 10) :
    swBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [swBank] at hv; omega

theorem caller_ne_unwtBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (UnsignedNWT.totalRegs r)) : unwtBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [unwtBank] at hv; omega

private def parseAndPrepSW {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← #1;
  rN ← *rTmp;
  rEnc ← #2;
  rAdj ← rEnc + rN;
  rTmp ← rN * rN;
  rWt ← rAdj + rTmp;
  rWork ← rWt + rN;
  ⟪.op (.copy (swBank ShiftWeights.rN) rN)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rEnc) rEnc)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rWt) rWt)⟫ ]

private def prepUNWT {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rB (swBank ShiftWeights.rB))⟫;
  rTarget ← rB + rB;
  rTarget ← rTarget + rB;
  ⟪.op (.copy (unwtBank UnsignedNWT.rN) rN)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rAdj) rAdj)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWt) rWt)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rTarget) rTarget)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWork) rWork)⟫ ]

private def prefixCode {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪parseAndPrepSW⟫;
  ⟪ShiftWeights.code.rename swBank⟫;
  ⟪prepUNWT⟫ ]

/-- Generic structured standard Word-RAM algorithm for **Theorem 1** parameterized by any
`blk : FilteredBlockCallee r`. -/
def codeBlock {r : ℕ} (blk : FilteredBlockCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prefixCode⟫;
  ⟪(UnsignedNWT.codeBlock blk).rename unwtBank⟫;
  ⟪.op (.copy rOut (unwtBank UnsignedNWT.rOut))⟫ ]

/-- Generic compiled flat Word-RAM program parameterized by any `blk : FilteredBlockCallee r`. -/
def programBlock {r : ℕ} (blk : FilteredBlockCallee r) : Program .standard (totalRegs r) :=
  (codeBlock blk).program rOut

/-- Structured standard Word-RAM algorithm for **Theorem 1** (`thm:exact`, `main.tex:334-337`):
parses `encodeNWT n G wt`, shifts signed `ℤ` weights via `ShiftWeights.code`, and invokes
`UnsignedNWT.code mm` with target `3 * B`. -/
def code {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs (r + 16)) :=
  codeBlock (OneBlock.toFilteredBlockCallee mm)

/-- Compiled flat Word-RAM program for **Theorem 1** (`thm:exact`). -/
def program {r : ℕ} (mm : SquareMMCallee r) : Program .standard (totalRegs (r + 16)) :=
  programBlock (OneBlock.toFilteredBlockCallee mm)

private theorem hasTargetTriangle_shifted_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (wt : Fin n → ℤ) {B : ℕ} (hB : ∀ v, |wt v| ≤ B) :
    HasTargetTriangle G (shiftedWeight wt B) (3 * B) ↔ HasZeroTriangle G wt := by
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, hsum⟩
    refine ⟨x, y, z, h1, h2, h3, ?_⟩
    have hx := shiftedWeight_eq_cast hB x
    have hy := shiftedWeight_eq_cast hB y
    have hz := shiftedWeight_eq_cast hB z
    have hsumZ : ((shiftedWeight wt B x : ℤ) + shiftedWeight wt B y + shiftedWeight wt B z) =
        (3 * B : ℕ) := by exact_mod_cast hsum
    omega
  · rintro ⟨x, y, z, h1, h2, h3, hsum⟩
    refine ⟨x, y, z, h1, h2, h3, ?_⟩
    have hx := shiftedWeight_eq_cast hB x
    have hy := shiftedWeight_eq_cast hB y
    have hz := shiftedWeight_eq_cast hB z
    have hsumZ : ((shiftedWeight wt B x + shiftedWeight wt B y + shiftedWeight wt B z : ℕ) : ℤ) =
        ((3 * B : ℕ) : ℤ) := by push_cast; omega
    exact Int.ofNat.inj hsumZ

private theorem width_fits_all {w n W : ℕ} (widthCoeff : ℕ)
    (hw : max 2 widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) ≤ w) :
    Fits w (2 + 2 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ∧
    Fits w (6 * W + 1) ∧
    widthCoeff * Nat.clog 2 (2 + 2 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w := by
  have hw2 : 2 * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) ≤ w :=
    (Nat.mul_le_mul_right _ (le_max_left 2 widthCoeff)).trans hw
  have hfit_big : Fits w (4 * (n * n) + 10 * n + 6 * W + 10) :=
    fits_of_two_mul_clog_le hw2 (by nlinarith)
  refine ⟨hfit_big.of_le (by omega), hfit_big.of_le (by omega), ?_⟩
  have h1 : widthCoeff * Nat.clog 2 (2 + 2 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤
      widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))
  exact h1.trans ((Nat.mul_le_mul_right _ (le_max_right 2 widthCoeff)).trans hw)

private theorem exec_parseAndPrepSW {r w n : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hfit : Fits w (2 + n + n * n + n)) :
    let x : Data (totalRegs r) := Data.init (encodeNWT n G wt)
    ∃ x1, ExecWithin w parseAndPrepSW x x1 10 ∧
      x1.regs rN = n ∧ x1.regs rEnc = 2 ∧
      x1.regs rAdj = 2 + n ∧ x1.regs rWt = 2 + n + n * n ∧
      x1.regs rWork = 2 + n + n * n + n ∧
      x1.regs (swBank ShiftWeights.rN) = n ∧
      x1.regs (swBank ShiftWeights.rEnc) = 2 ∧
      x1.regs (swBank ShiftWeights.rWt) = 2 + n + n * n ∧
      x1.mem = x.mem := by
  intro x
  have hinit := init_encodeNWT (r := totalRegs r) n G wt
  have hx1 : x.mem 1 = n := hinit.2.1
  refine WP.exists_execWithin ?_
  unfold parseAndPrepSW
  wram_exec [hx1, hfit.of_le (by omega : 1 ≤ _), hfit.of_le (by omega : 2 ≤ _),
    hfit.of_le (by omega : 2 + n ≤ _), hfit.of_le (by omega : n * n ≤ _),
    hfit.of_le (by omega : 2 + n + n * n ≤ _),
    hfit.of_le (by omega : 2 + n + n * n + n ≤ _)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp

private theorem exec_prepUNWT {r w n B : ℕ} (x2 : Data (totalRegs r))
    (h2B : x2.regs (swBank ShiftWeights.rB) = B)
    (h2N : x2.regs rN = n) (h2Adj : x2.regs rAdj = 2 + n)
    (h2Wt : x2.regs rWt = 2 + n + n * n) (h2Work : x2.regs rWork = 2 + n + n * n + n)
    (hfit3B : Fits w (3 * B)) :
    ∃ x3, ExecWithin w prepUNWT x2 x3 8 ∧
      x3.regs (unwtBank UnsignedNWT.rN) = n ∧
      x3.regs (unwtBank UnsignedNWT.rAdj) = 2 + n ∧
      x3.regs (unwtBank UnsignedNWT.rWt) = 2 + n + n * n ∧
      x3.regs (unwtBank UnsignedNWT.rTarget) = 3 * B ∧
      x3.regs (unwtBank UnsignedNWT.rWork) = 2 + n + n * n + n ∧
      x3.mem = x2.mem := by
  have hne : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ k : Fin (UnsignedNWT.totalRegs r), a ≠ unwtBank k :=
    fun a ha k h => caller_ne_unwtBank a ha k h.symm
  have hne1 : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ), Function.update f (unwtBank 1) v a = f a :=
    fun a ha v f => Function.update_of_ne (hne a ha 1) v f
  have h1_ne : ∀ k : Fin (UnsignedNWT.totalRegs r), 2 ≤ k.val →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ),
        Function.update f (unwtBank k) v (unwtBank 1) = f (unwtBank 1) := fun k hk v f =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val (unwtBank_injective h)
      have hlt : 1 < UnsignedNWT.totalRegs r := by
        unfold UnsignedNWT.totalRegs UnsignedNWT.callerRegs; omega
      simp only [Fin.val_one', Nat.mod_eq_of_lt hlt] at hv; omega) v f
  have h01 : unwtBank (r := r) 0 ≠ unwtBank 1 := fun h => by
    have hv := congrArg Fin.val (unwtBank_injective h)
    have hlt : 1 < UnsignedNWT.totalRegs r := by
      unfold UnsignedNWT.totalRegs UnsignedNWT.callerRegs; omega
    simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hlt] at hv; omega
  have h2N' : x2.regs 0 = n := h2N
  refine WP.exists_execWithin ?_
  unfold prepUNWT
  wram_exec [h2B, hfit3B.of_le (by omega : B + B ≤ _), hfit3B.of_le (by omega : B + B + B ≤ _)]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [callerRegs, hne1, h01, h2N']
  · simp [callerRegs, hne1, h1_ne, h2Adj]
  · simp [callerRegs, hne1, h2Wt]
  · simp [callerRegs, hne1]; omega
  · simp [callerRegs, hne1, h2Work]

private theorem exec_prefix {r w n W : ℕ} (widthCoeff : ℕ)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) ≤ w) :
    ∃ (x3 : Data (totalRegs r)) (B : ℕ),
      ExecWithin w prefixCode (Data.init (encodeNWT n G wt)) x3 (10 + (21 * n + 10 + 8)) ∧
      B ≤ W ∧ (∀ v, |wt v| ≤ B) ∧
      Fits w (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ∧
      Fits w (3 * (2 * W) + 1) ∧
      widthCoeff * Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ≤ w ∧
      x3.regs (unwtBank UnsignedNWT.rN) = n ∧
      x3.regs (unwtBank UnsignedNWT.rAdj) = 2 + n ∧
      x3.regs (unwtBank UnsignedNWT.rWt) = 2 + n + n * n ∧
      x3.regs (unwtBank UnsignedNWT.rTarget) = 3 * B ∧
      x3.regs (unwtBank UnsignedNWT.rWork) = 2 + n + n * n + n ∧
      (∀ a b : Fin n, x3.mem (2 + n + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0) ∧
      (∀ v : Fin n, x3.mem (2 + n + n * n + v.val) = shiftedWeight wt B v) := by
  obtain ⟨hfit_mem, hfit_6W, hw_mm⟩ := width_fits_all widthCoeff hw
  have hfit_parse : Fits w (2 + n + n * n + n) := hfit_mem.of_le (by omega)
  have hfit_sw_mem : Fits w (2 + n + n * n + n + 1) := hfit_mem.of_le (by omega)
  have hfit_sw_wt : Fits w (2 * W + 1) := hfit_6W.of_le (by omega)
  have hfit_mem' : Fits w (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) :=
    hfit_mem.of_le (by omega)
  have hfit_3_2W : Fits w (3 * (2 * W) + 1) := hfit_6W.of_le (by omega)
  have hw_mm' : widthCoeff * Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))).trans hw_mm
  have hsw_disj : 2 + n ≤ 2 + n + n * n := Nat.le_add_right _ _
  have hinit := init_encodeNWT (r := totalRegs r) n G wt
  obtain ⟨_, _, hmemW, hmemAdj⟩ := hinit
  obtain ⟨x1, ex1, h1N, _, h1Adj, h1Wt, h1Work, h1SWN, h1SWEnc, h1SWWt, h1Mem⟩ :=
    exec_parseAndPrepSW (r := r) G wt hfit_parse
  obtain ⟨ySW, B, eySW, _, _, _, hSWB, hBW, hBall, hSWMem, hSWMod⟩ :=
    ShiftWeights.exec (x1.comap swBank) wt hW hsw_disj hfit_sw_mem hfit_sw_wt
      h1SWN h1SWEnc h1SWWt (fun v => by change x1.mem _ = _; rw [h1Mem]; exact hmemW v)
  have hfit_3B : Fits w (3 * B) := hfit_6W.of_le (by linarith)
  obtain ⟨x2, ex2, hx2_comap, hx2_frame⟩ :=
    ExecWithin.rename_post (Q := fun b => b = ySW) swBank_injective ⟨ySW, eySW, rfl⟩
  have h2Mem_eq : x2.mem = ySW.mem := congrArg Data.mem hx2_comap
  have h2B : x2.regs (swBank ShiftWeights.rB) = B := by
    have := congrArg (fun b => b.regs ShiftWeights.rB) hx2_comap; simpa [hSWB] using this
  have h2N : x2.regs rN = n := by
    rw [hx2_frame _ (caller_ne_swBank _ (by simp [callerRegs])), h1N]
  have h2Adj : x2.regs rAdj = 2 + n := by
    rw [hx2_frame _ (caller_ne_swBank _ (by simp [callerRegs])), h1Adj]
  have h2Wt : x2.regs rWt = 2 + n + n * n := by
    rw [hx2_frame _ (caller_ne_swBank _ (by simp [callerRegs])), h1Wt]
  have h2Work : x2.regs rWork = 2 + n + n * n + n := by
    rw [hx2_frame _ (caller_ne_swBank _ (by simp [callerRegs])), h1Work]
  obtain ⟨x3, ex3, h3N, h3Adj, h3Wt, h3T, h3Work, h3Mem⟩ :=
    exec_prepUNWT x2 h2B h2N h2Adj h2Wt h2Work hfit_3B
  refine ⟨x3, B, ?_, hBW, hBall, hfit_mem', hfit_3_2W, hw_mm', h3N, h3Adj, h3Wt, h3T, h3Work, ?_,
    ?_⟩
  · unfold prefixCode
    exact ex1.seq (ex2.seq ex3)
  · intro a b
    rw [h3Mem, h2Mem_eq]
    have h1' : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have hlt : 2 + n + a.val * n + b.val < 2 + n + n * n := by
      have hb := b.isLt; linarith
    have hpres := Modifies.block_iff.mp hSWMod (2 + n + a.val * n + b.val) (Or.inl hlt)
    rw [hpres]; change x1.mem _ = _; rw [h1Mem]; exact hmemAdj a b
  · intro v
    rw [h3Mem, h2Mem_eq]
    exact hSWMem v

/-- Generic unconditional end-to-end Word-RAM theorem for `ExactNWT.programBlock blk`. -/
theorem exec_block_unconditional {r : ℕ} (blk : FilteredBlockCallee r)
    {n W w : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 blk.widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) ≤ w) :
    ∃ (B d : ℕ) (mem : ℕ → ℕ)
      (wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
        (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n) (2 + n + n * n + n + 4 * n) mem),
      Program.Answers (programBlock blk) w (encodeNWT n G wt) (HasZeroTriangle G wt)
        (4 * ((Finset.range d).sum fun i =>
          if hi : i < d then
            let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
            (n / f) * blk.time f
          else 0) + 460 * (n * n)) := by
  classical
  have hadj_le : 2 + n + n * n ≤ 2 + n + n * n + n := Nat.le_add_right _ _
  have hwt_le_work : 2 + n + n * n + n ≤ 2 + n + n * n + n := le_rfl
  obtain ⟨x3, B, ex123, hBW, hBall, hfit_mem', hfit_3_2W, hw_blk', h3N, h3Adj, h3Wt, h3T, h3Work,
    h3AdjMem, h3WtMem⟩ := exec_prefix (r := r) blk.widthCoeff G wt hW hw
  obtain ⟨yU, d, wg, eyU, _, _, _, _, _, hyUOutLe, hyUOutIff, _, _⟩ :=
    UnsignedNWT.exec_unconditional_block blk (x3.comap unwtBank) G (shiftedWeight wt B) hn
      hadj_le hwt_le_work
      (fun v => (shiftedWeight_le hBall v).trans (Nat.mul_le_mul_left 2 hBW))
      hfit_mem' hfit_3_2W hw_blk' h3N h3Adj h3Wt h3T h3Work h3AdjMem h3WtMem
  obtain ⟨x4, ex4, hx4_comap, _⟩ :=
    ExecWithin.rename_post (Q := fun b => b = yU) unwtBank_injective ⟨yU, eyU, rfl⟩
  have hcopy : ∃ y, ExecWithin w
      (.op (.copy rOut (unwtBank UnsignedNWT.rOut)) : Code .standard (totalRegs r)) x4 y 1 ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ HasZeroTriangle G wt) := by
    refine WP.exists_execWithin ?_
    wram_exec []
    have h4Eq : x4.regs (unwtBank UnsignedNWT.rOut) = yU.regs UnsignedNWT.rOut :=
      congrArg (fun b => b.regs UnsignedNWT.rOut) hx4_comap
    refine ⟨by wram_simp [h4Eq, hyUOutLe], ?_⟩
    wram_simp [h4Eq]
    exact hyUOutIff.trans (hasTargetTriangle_shifted_iff G wt hBall)
  obtain ⟨y, ey, hyOutLe, hyOutIff⟩ := hcopy
  have h1sq : 1 ≤ n * n := Nat.mul_le_mul hn hn
  have h1tot : 1 ≤ 4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * blk.time f
        else 0) + 460 * (n * n) := by omega
  have hcode : ExecWithin w (codeBlock blk) (Data.init (encodeNWT n G wt)) y
      ((4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * blk.time f
        else 0) + 460 * (n * n)) - 1) := by
    unfold codeBlock
    refine (ex123.seq (ex4.seq ey)).mono (Nat.le_sub_of_add_le ?_)
    have h1 : n ≤ n * n := Nat.le_mul_self n
    dsimp only
    linarith
  have hans : (codeBlock blk).Answers rOut w (encodeNWT n G wt) (HasZeroTriangle G wt)
      ((4 * ((Finset.range d).sum fun i =>
        if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (n / f) * blk.time f
        else 0) + 460 * (n * n)) - 1) := ⟨y, hcode, hyOutLe, hyOutIff⟩
  refine ⟨B, d, yU.mem, wg, ?_⟩
  unfold programBlock
  exact hans.program.mono (Nat.le_of_eq (Nat.sub_add_cancel h1tot))

end ExactNWT

/-- **Theorem 1 (`thm:exact`, `main.tex:334-337`) on the Standard Word RAM**:
Given any square Boolean matrix-multiplication Word-RAM subroutine `mm : SquareMMCallee r`
satisfying Assumption 2 (`IsMMMonotone mm.time`), the compiled deterministic Word-RAM program
`ExactNWT.program mm` decides **Node-Weighted Triangle (`HasZeroTriangle G wt`)** on every
`n`-vertex graph (`1 ≤ n`) with integer weights `|wt v| ≤ W` at logarithmic word width
`w ≥ max 2 mm.widthCoeff * ⌈log₂ (4 n² + 10 n + 6 W + 10)⌉` in at most `910 * mm.time n`
charged Word-RAM instructions. -/
theorem theorem_exact_wordRAM {r : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    {n W w : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) ≤ w) :
    Program.Answers (ExactNWT.program mm) w (encodeNWT n G wt) (HasZeroTriangle G wt)
      (910 * mm.time n) := by
  classical
  have hadj_le : 2 + n + n * n ≤ 2 + n + n * n + n := Nat.le_add_right _ _
  have hwt_le_work : 2 + n + n * n + n ≤ 2 + n + n * n + n := le_rfl
  obtain ⟨x3, B, ex123, hBW, hBall, hfit_mem', hfit_3_2W, hw_mm', h3N, h3Adj, h3Wt, h3T, h3Work,
    h3AdjMem, h3WtMem⟩ := ExactNWT.exec_prefix (r := r + 16) mm.widthCoeff G wt hW hw
  obtain ⟨x4, ex4, ⟨_, _, _, _, _, h4OutLe, h4OutIff, _, _⟩, _⟩ :=
    ExecWithin.rename_post ExactNWT.unwtBank_injective
      (UnsignedNWT.exec mm hMM (x3.comap ExactNWT.unwtBank) G (shiftedWeight wt B)
        hadj_le hwt_le_work
        (fun v => (shiftedWeight_le hBall v).trans (Nat.mul_le_mul_left 2 hBW))
        hfit_mem' hfit_3_2W hw_mm' h3N h3Adj h3Wt h3T h3Work h3AdjMem h3WtMem)
  have hcopy : ∃ y, ExecWithin w
      (.op (.copy ExactNWT.rOut (ExactNWT.unwtBank UnsignedNWT.rOut)) :
        Code .standard (ExactNWT.totalRegs (r + 16))) x4 y 1 ∧
      y.regs ExactNWT.rOut ≤ 1 ∧ (y.regs ExactNWT.rOut = 1 ↔ HasZeroTriangle G wt) := by
    refine WP.exists_execWithin ?_
    wram_exec []
    refine ⟨by wram_simp; exact h4OutLe, ?_⟩
    wram_simp
    change (x4.comap ExactNWT.unwtBank).regs UnsignedNWT.rOut = 1 ↔ HasZeroTriangle G wt
    exact h4OutIff.trans (ExactNWT.hasTargetTriangle_shifted_iff G wt hBall)
  obtain ⟨y, ey, hyOutLe, hyOutIff⟩ := hcopy
  have hsq : n * n ≤ mm.time n := by simpa only [sq] using mm.sq_le_time hMM hn
  have h1t : 1 ≤ mm.time n := mm.one_le_time hn
  have htime : 10 + (21 * n + 10 + 8) + ((if n = 0 then 8 else 854 * mm.time n) + 1) ≤
      910 * mm.time n - 1 := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    simp only [hn0, ↓reduceIte]
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have h2 : 1 ≤ n * n := Nat.mul_le_mul hn hn
    exact Nat.le_sub_of_add_le (by linarith)
  have hcode : ExecWithin w (ExactNWT.code mm) (Data.init (encodeNWT n G wt)) y
      (910 * mm.time n - 1) := by
    unfold ExactNWT.code ExactNWT.codeBlock
    exact (ex123.seq (ex4.seq ey)).mono htime
  have hans : (ExactNWT.code mm).Answers ExactNWT.rOut w (encodeNWT n G wt)
      (HasZeroTriangle G wt) (910 * mm.time n - 1) :=
    ⟨y, hcode, hyOutLe, hyOutIff⟩
  unfold ExactNWT.program ExactNWT.programBlock
  exact hans.program.mono (Nat.le_of_eq (Nat.sub_add_cancel (by linarith)))

/-- **Footnote 1 Unconditional Bound (`main.tex:387`) on the Standard Word RAM**:
Without assuming `IsMMMonotone mm.time`, the exact same compiled Word-RAM program
`ExactNWT.program mm` decides `HasZeroTriangle G wt` in time
`≤ (ns.map mm.time).sum + 910 * n ^ 2` for a multiset `ns` of square matrix sizes satisfying
`(ns.map (· ^ 2)).sum ≤ 4 * n ^ 2`. -/
theorem theorem_exact_unconditional_wordRAM {r : ℕ} (mm : SquareMMCallee r)
    {n W w : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 10 * n + 6 * W + 10) ≤ w) :
    ∃ ns : List ℕ,
      (ns.map (· ^ 2)).sum ≤ 4 * n ^ 2 ∧
      Program.Answers (ExactNWT.program mm) w (encodeNWT n G wt) (HasZeroTriangle G wt)
        ((ns.map mm.time).sum + 910 * n ^ 2) := by
  classical
  have hadj_le : 2 + n + n * n ≤ 2 + n + n * n + n := Nat.le_add_right _ _
  have hwt_le_work : 2 + n + n * n + n ≤ 2 + n + n * n + n := le_rfl
  obtain ⟨x3, B, ex123, hBW, hBall, hfit_mem', hfit_3_2W, hw_mm', h3N, h3Adj, h3Wt, h3T, h3Work,
    h3AdjMem, h3WtMem⟩ := ExactNWT.exec_prefix (r := r + 16) mm.widthCoeff G wt hW hw
  obtain ⟨yU, d, wg, eyU, _, _, _, _, _, hyUOutLe, hyUOutIff, _, _⟩ :=
    UnsignedNWT.exec_unconditional mm (x3.comap ExactNWT.unwtBank) G (shiftedWeight wt B) hn
      hadj_le hwt_le_work
      (fun v => (shiftedWeight_le hBall v).trans (Nat.mul_le_mul_left 2 hBW))
      hfit_mem' hfit_3_2W hw_mm' h3N h3Adj h3Wt h3T h3Work h3AdjMem h3WtMem
  obtain ⟨x4, ex4, hx4_comap, _⟩ :=
    ExecWithin.rename_post (Q := fun b => b = yU) ExactNWT.unwtBank_injective ⟨yU, eyU, rfl⟩
  have hcopy : ∃ y, ExecWithin w
      (.op (.copy ExactNWT.rOut (ExactNWT.unwtBank UnsignedNWT.rOut)) :
        Code .standard (ExactNWT.totalRegs (r + 16))) x4 y 1 ∧
      y.regs ExactNWT.rOut ≤ 1 ∧ (y.regs ExactNWT.rOut = 1 ↔ HasZeroTriangle G wt) := by
    refine WP.exists_execWithin ?_
    wram_exec []
    have h4Eq : x4.regs (ExactNWT.unwtBank UnsignedNWT.rOut) = yU.regs UnsignedNWT.rOut :=
      congrArg (fun b => b.regs UnsignedNWT.rOut) hx4_comap
    refine ⟨by wram_simp [h4Eq, hyUOutLe], ?_⟩
    wram_simp [h4Eq]
    exact hyUOutIff.trans (ExactNWT.hasTargetTriangle_shifted_iff G wt hBall)
  obtain ⟨y, ey, hyOutLe, hyOutIff⟩ := hcopy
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
  have h1sq : 1 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn hn
  have h1tot : 1 ≤ (ns.map mm.time).sum + 910 * n ^ 2 :=
    Nat.le_trans h1sq (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_left _ _))
  have hcode : ExecWithin w (ExactNWT.code mm) (Data.init (encodeNWT n G wt)) y
      ((ns.map mm.time).sum + 910 * n ^ 2 - 1) := by
    unfold ExactNWT.code ExactNWT.codeBlock
    refine (ex123.seq (ex4.seq ey)).mono (Nat.le_sub_of_add_le ?_)
    rw [htime_ns]
    have hsq : n ^ 2 = n * n := sq n
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have h2 : 1 ≤ n * n := Nat.mul_le_mul hn hn
    dsimp only
    linarith
  have hans : (ExactNWT.code mm).Answers ExactNWT.rOut w (encodeNWT n G wt)
      (HasZeroTriangle G wt) ((ns.map mm.time).sum + 910 * n ^ 2 - 1) :=
    ⟨y, hcode, hyOutLe, hyOutIff⟩
  refine ⟨ns, hsq_ns, ?_⟩
  unfold ExactNWT.program ExactNWT.programBlock
  exact hans.program.mono (Nat.le_of_eq (Nat.sub_add_cancel h1tot))

/-- Concrete non-vacuity witness for **Theorem 1** (`theorem_exact_wordRAM`), instantiated
unconditionally with `naiveSquareMMCallee` on a concrete 3-vertex triangle graph `K₃` with
zero-sum node weights `(-1, 2, -1)`. -/
theorem theorem_exact_naive_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let wt : Fin 3 → ℤ := fun i => if i.val = 1 then 2 else -1
    HasZeroTriangle G wt ∧
    Program.Answers (ExactNWT.program naiveSquareMMCallee) 20 (encodeNWT 3 G wt)
      (HasZeroTriangle G wt) (910 * naiveSquareMMCallee.time 3) := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide, by decide⟩, ?_⟩
  refine theorem_exact_wordRAM naiveSquareMMCallee naiveSquareMMCallee_isMMMonotone
    (n := 3) (W := 2) (w := 20) (by decide) ⊤ (fun i => if i.val = 1 then 2 else -1) ?_ ?_
  · intro v; fin_cases v <;> decide
  · rw [naiveSquareMMCallee_widthCoeff]; decide

end Papers.arxiv_2605_08588
