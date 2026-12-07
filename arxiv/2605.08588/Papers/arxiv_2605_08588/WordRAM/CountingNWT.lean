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

public import Papers.arxiv_2605_08588.WordRAM.CountingSub
public import CslibFrontier.Computability.WordRAM.Compile

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Counting: Full Certified Weighted Triangle Counting (`CountingNWT`)

Assembles the full executable deterministic standard Word-RAM program `CountingNWT.program mm` for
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


/-- Full structured Word-RAM algorithm for **Section 4 — Counting Weighted Triangles**
(`main.tex:501-525`): parses `encodeNWT`, shifts weights, sorts and groups, runs Type-1, Type-2,
and Type-3 counting stages, and combines `rAcc1 / 3 + rAcc2 / 2 + rAcc3 / 6` into `rOut`. -/
def code {r : ℕ} (mm : SquareIntMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prefixCode⟫;
  while rI < rD do [ ⟪t1Body mm⟫ ];
  rI ← #0;
  while rI < rD do [ ⟪t2Body mm⟫ ];
  ⟪t3Stage mm⟫;
  ⟪finOut⟫ ]

/-- Compiled flat Word-RAM program for **Section 4 — Counting Weighted Triangles**. -/
def program {r : ℕ} (mm : SquareIntMMCallee r) : Program .standard (totalRegs r) :=
  (code mm).program rOut

/-! ### 5. Certified Stage Execution Lemmas -/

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

private theorem sliceTriCount_wg_congr {n d B : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    {permB uB fB sB : ℕ} {m : ℕ → ℕ}
    (wg : WeightGroups n d (shiftedWeight wt B) permB uB fB sB m)
    {i1 j1 k1 i2 j2 k2 : ℕ} (hi1 : i1 < d) (hj1 : j1 < d) (hk1 : k1 < d)
    (hi2 : i2 < d) (hj2 : j2 < d) (hk2 : k2 < d)
    (hei : i1 = i2) (hej : j1 = j2) (hek : k1 = k2) (wVal target mode : ℕ) :
    sliceTriCount G (shiftedWeight wt B) wVal target mode
      (wgSlice wg i1 hi1) (wgSlice wg j1 hj1) (wgSlice wg k1 hk1) =
    sliceTriCount G (shiftedWeight wt B) wVal target mode
      (wgSlice wg i2 hi2) (wgSlice wg j2 hj2) (wgSlice wg k2 hk2) := by
  subst hei hej hek; rfl

private structure CoreState {r : ℕ} (n W B d : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (xMem : ℕ → ℕ) (wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
      (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
      (2 + n + n * n + n + 4 * n) xMem)
    (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = 2 + n
  hrWt : u.regs rWt = 2 + n + n * n
  hrPerm : u.regs rPerm = 2 + n + n * n + n
  hrD : u.regs rD = d
  hrUW : u.regs rUniqW = 2 + n + n * n + n + 2 * n
  hrFr : u.regs rFreq = 2 + n + n * n + n + 3 * n
  hrSt : u.regs rStart = 2 + n + n * n + n + 4 * n
  hrYB : u.regs rYBuf = 2 + n + n * n + n + 5 * n
  hrZB : u.regs rZBuf = 2 + n + n * n + n + 6 * n
  hrMat : u.regs rMat = 2 + n + n * n + n + 7 * n
  hrB : u.regs rB = B
  hr3B : u.regs rThreeB = 3 * B
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hr2 : u.regs rTwo = 2
  hr3 : u.regs rThree = 3
  hr6 : u.regs rSix = 6
  hmAdj : ∀ a b : Fin n, u.mem (2 + n + a.val * n + b.val) =
    let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0
  hmWt : ∀ v : Fin n, u.mem (2 + n + n * n + v.val) = shiftedWeight wt B v

private theorem CoreState.of_agree {r n W B d : ℕ} {G : SimpleGraph (Fin n)} {wt : Fin n → ℤ}
    {xMem : ℕ → ℕ} {wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
      (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
      (2 + n + n * n + n + 4 * n) xMem}
    {u v : Data (totalRegs r)} (h : CoreState n W B d G wt xMem wg u)
    (hreg : ∀ k : Fin (totalRegs r), k.val ≤ 18 → v.regs k = u.regs k)
    (hmem : ∀ a < 2 + n + n * n + n + 5 * n, v.mem a = u.mem a) :
    CoreState n W B d G wt xMem wg v where
  hrN := (hreg _ (by simp)).trans h.hrN; hrAdj := (hreg _ (by simp)).trans h.hrAdj
  hrWt := (hreg _ (by simp)).trans h.hrWt; hrPerm := (hreg _ (by simp)).trans h.hrPerm
  hrD := (hreg _ (by simp)).trans h.hrD; hrUW := (hreg _ (by simp)).trans h.hrUW
  hrFr := (hreg _ (by simp)).trans h.hrFr; hrSt := (hreg _ (by simp)).trans h.hrSt
  hrYB := (hreg _ (by simp)).trans h.hrYB; hrZB := (hreg _ (by simp)).trans h.hrZB
  hrMat := (hreg _ (by simp)).trans h.hrMat; hrB := (hreg _ (by simp)).trans h.hrB
  hr3B := (hreg _ (by simp)).trans h.hr3B; hr0 := (hreg _ (by simp)).trans h.hr0
  hr1 := (hreg _ (by simp)).trans h.hr1; hr2 := (hreg _ (by simp)).trans h.hr2
  hr3 := (hreg _ (by simp)).trans h.hr3; hr6 := (hreg _ (by simp)).trans h.hr6
  hmAdj a b := by
    have ha := a.isLt; have hb := b.isLt
    have hlt : 2 + n + a.val * n + b.val < 2 + n + n * n + n + 5 * n := by
      have : a.val * n + b.val < n * n := by nlinarith
      omega
    rw [hmem _ hlt, h.hmAdj a b]
  hmWt v0 := by have hv := v0.isLt; rw [hmem _ (by omega), h.hmWt v0]

private theorem exec_parseAndPrepSW {r w n W : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hfit_big : Fits w (4 * (n * n) + 12 * n + 6 * W + 12)) :
    let x : Data (totalRegs r) := Data.init (encodeNWT n G wt)
    ∃ x1, ExecWithin w parseAndPrepSW x x1 14 ∧
      x1.regs rZero = 0 ∧ x1.regs rOne = 1 ∧ x1.regs rTwo = 2 ∧
      x1.regs rThree = 3 ∧ x1.regs rSix = 6 ∧ x1.regs rN = n ∧ x1.regs rEnc = 2 ∧
      x1.regs rAdj = 2 + n ∧ x1.regs rWt = 2 + n + n * n ∧ x1.regs rPerm = 2 + n + n * n + n ∧
      x1.regs (swBank ShiftWeights.rN) = n ∧ x1.regs (swBank ShiftWeights.rEnc) = 2 ∧
      x1.regs (swBank ShiftWeights.rWt) = 2 + n + n * n ∧ x1.mem = x.mem := by
  intro x
  obtain ⟨_, hx1, _, _⟩ := init_encodeNWT (r := totalRegs r) n G wt
  have hx1' : x.mem 1 = n := hx1
  refine WP.exists_execWithin ?_; rw [parseAndPrepSW_eq]
  wram_exec [hx1', hfit_big.of_le (by omega : 6 ≤ _),
    hfit_big.of_le (by omega : 2 + n ≤ _), hfit_big.of_le (by omega : n * n ≤ _),
    hfit_big.of_le (by omega : 2 + n + n * n ≤ _),
    hfit_big.of_le (by omega : 2 + n + n * n + n ≤ _)]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [hx1'], by wram_simp, by wram_simp [hx1'], by wram_simp [hx1'],
    by wram_simp [hx1'], by wram_simp [hx1'], by wram_simp, by wram_simp [hx1'], rfl⟩

private theorem exec_prepSG {r w n W B : ℕ} (x2 : Data (totalRegs r))
    (hBW : B ≤ W) (hfit_big : Fits w (4 * (n * n) + 12 * n + 6 * W + 12))
    (h2B : x2.regs (swBank ShiftWeights.rB) = B) (h2N : x2.regs rN = n)
    (h2Wt : x2.regs rWt = 2 + n + n * n) (h2Perm : x2.regs rPerm = 2 + n + n * n + n) :
    ∃ x3, ExecWithin w prepSG x2 x3 6 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rB → k ≠ rThreeB →
        x3.regs k = x2.regs k) ∧
      x3.regs rB = B ∧ x3.regs rThreeB = 3 * B ∧
      x3.regs (sgBank SortAndGroup.rN) = n ∧ x3.regs (sgBank SortAndGroup.rWt) = 2 + n + n * n ∧
      x3.regs (sgBank SortAndGroup.rWork) = 2 + n + n * n + n ∧ x3.mem = x2.mem := by
  have h2B_6W : B + B ≤ 6 * W := by omega
  have h3B_6W : B + B + B ≤ 6 * W := by omega
  have h6W_big : 6 * W ≤ 4 * (n * n) + 12 * n + 6 * W + 12 := by
    rw [Nat.add_assoc, Nat.add_comm (6 * W) 12, ← Nat.add_assoc]
    exact Nat.le_add_left _ _
  have hf2B : Fits w (B + B) := hfit_big.of_le (h2B_6W.trans h6W_big)
  have hf3B : Fits w (B + B + B) := hfit_big.of_le (h3B_6W.trans h6W_big)
  refine WP.exists_execWithin ?_; rw [prepSG_eq]
  wram_exec [h2B, hf2B, hf3B]
  refine ⟨fun k hk hb h3b => by
    simp only [Data.set_regs]
    rw [Function.update_of_ne (caller_ne_sgBank k hk _).symm,
      Function.update_of_ne (caller_ne_sgBank k hk _).symm,
      Function.update_of_ne (caller_ne_sgBank k hk _).symm,
      Function.update_of_ne h3b, Function.update_of_ne h3b, Function.update_of_ne hb],
    by wram_simp [h2B], by wram_simp [h2B]; omega, by wram_simp [h2N],
    by wram_simp [h2Wt], by wram_simp [h2Perm], rfl⟩

private theorem exec_postSG {r w n d W : ℕ} (x4 : Data (totalRegs r))
    (hfit_big : Fits w (4 * (n * n) + 12 * n + 6 * W + 12))
    (h4D : x4.regs (sgBank SortAndGroup.rD) = d)
    (h4Perm : x4.regs rPerm = 2 + n + n * n + n) (h4N : x4.regs rN = n) :
    ∃ u, ExecWithin w postSG x4 u 12 ∧
      (∀ k : Fin (totalRegs r), k.val ≤ 4 ∨ (12 ≤ k.val ∧ k.val ≤ 18) →
        u.regs k = x4.regs k) ∧
      u.regs rD = d ∧ u.regs rUniqW = 2 + n + n * n + n + 2 * n ∧
      u.regs rFreq = 2 + n + n * n + n + 3 * n ∧ u.regs rStart = 2 + n + n * n + n + 4 * n ∧
      u.regs rYBuf = 2 + n + n * n + n + 5 * n ∧ u.regs rZBuf = 2 + n + n * n + n + 6 * n ∧
      u.regs rMat = 2 + n + n * n + n + 7 * n ∧ u.regs rAcc1 = 0 ∧ u.regs rAcc2 = 0 ∧
      u.regs rAcc3 = 0 ∧ u.regs rI = 0 ∧ u.mem = x4.mem := by
  have hfMatB : Fits w (2 + n + n * n + n + 7 * n) := hfit_big.of_le (by omega)
  refine WP.exists_execWithin ?_; rw [postSG_eq]
  wram_exec [h4D, h4Perm, h4N, hfMatB]
  refine ⟨fun k hk => by
    simp only [Data.set_regs]
    repeat rw [Function.update_of_ne (by intro h; subst h; simp at hk)],
    by wram_simp, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
    by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, rfl⟩

private theorem exec_prefix_sw {r w n W : ℕ}
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (hW : ∀ v, |wt v| ≤ W)
    (hfit_big : Fits w (4 * (n * n) + 12 * n + 6 * W + 12)) :
    let x : Data (totalRegs r) := Data.init (encodeNWT n G wt)
    ∃ (x3 : Data (totalRegs r)) (B : ℕ),
      ExecWithin w (ram[ ⟪parseAndPrepSW⟫; ⟪ShiftWeights.code.rename swBank⟫; ⟪prepSG⟫ ])
        x x3 (21 * n + 30) ∧
      B ≤ W ∧ (∀ v, |wt v| ≤ B) ∧
      x3.regs rZero = 0 ∧ x3.regs rOne = 1 ∧ x3.regs rTwo = 2 ∧
      x3.regs rThree = 3 ∧ x3.regs rSix = 6 ∧ x3.regs rN = n ∧ x3.regs rAdj = 2 + n ∧
      x3.regs rWt = 2 + n + n * n ∧ x3.regs rPerm = 2 + n + n * n + n ∧
      x3.regs rB = B ∧ x3.regs rThreeB = 3 * B ∧
      x3.regs (sgBank SortAndGroup.rN) = n ∧
      x3.regs (sgBank SortAndGroup.rWt) = 2 + n + n * n ∧
      x3.regs (sgBank SortAndGroup.rWork) = 2 + n + n * n + n ∧
      (∀ k : Fin (totalRegs r), k.val ≤ 4 ∨ (14 ≤ k.val ∧ k.val ≤ 18) →
        x3.regs k = x3.regs k) ∧
      (∀ a b : Fin n, x3.mem (2 + n + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0) ∧
      (∀ v : Fin n, x3.mem (2 + n + n * n + v.val) = shiftedWeight wt B v) := by
  intro x
  obtain ⟨_, _, hxWt, hxAdj⟩ := init_encodeNWT (r := totalRegs r) n G wt
  obtain ⟨x1, ex1, h1Zero, h1One, h1Two, h1Three, h1Six, h1N, h1Enc, h1Adj, h1Wt, h1Perm,
    h1SWN, h1SWEnc, h1SWWt, h1Mem⟩ := exec_parseAndPrepSW (W := W) G wt hfit_big
  obtain ⟨ySW, B, eySW, _, _, _, hySWB, hBW, hBall, hySWMem, hSWMod⟩ :=
    ShiftWeights.exec (x1.comap swBank) wt hW (by omega : 2 + n ≤ 2 + n + n * n)
      (hfit_big.of_le (by omega)) (hfit_big.of_le (by omega)) h1SWN h1SWEnc h1SWWt
      (fun v => by change x1.mem _ = _; rw [h1Mem]; exact hxWt v)
  obtain ⟨x2, ex2, hx2_comap, hx2_frame⟩ :=
    ExecWithin.rename_post (Q := fun b => b = ySW) swBank_injective ⟨ySW, eySW, rfl⟩
  have h2Reg : ∀ k : Fin (totalRegs r), k.val < callerRegs → x2.regs k = x1.regs k := fun k hk =>
    hx2_frame k (caller_ne_swBank k hk)
  have h2Mem_eq : x2.mem = ySW.mem := congrArg Data.mem hx2_comap
  have h2B : x2.regs (swBank ShiftWeights.rB) = B := by
    simpa [hySWB] using congrArg (fun b => b.regs ShiftWeights.rB) hx2_comap
  have h2AdjMem : ∀ a b : Fin n, x2.mem (2 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0 := fun a b => by
    have ha := a.isLt; have hb := b.isLt
    have hlt : 2 + n + a.val * n + b.val < 2 + n + n * n := by
      have : a.val * n + b.val < n * n := by
        calc a.val * n + b.val < a.val * n + n := by omega
          _ = (a.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n ha
      omega
    rw [h2Mem_eq, Modifies.block_iff.mp hSWMod _ (Or.inl hlt)]
    change x1.mem _ = _; rw [h1Mem]; exact hxAdj a b
  have h2WtMem : ∀ v : Fin n, x2.mem (2 + n + n * n + v.val) = shiftedWeight wt B v := fun v => by
    rw [h2Mem_eq]; exact hySWMem v
  have h2N : x2.regs rN = n := by rw [h2Reg _ (by rw [callerRegs_eq]; simp), h1N]
  have h2Wt : x2.regs rWt = 2 + n + n * n := by rw [h2Reg _ (by rw [callerRegs_eq]; simp), h1Wt]
  have h2Perm : x2.regs rPerm = 2 + n + n * n + n := by
    rw [h2Reg _ (by rw [callerRegs_eq]; simp), h1Perm]
  obtain ⟨x3, ex3, h3Reg, h3B, h33B, h3SGN, h3SGWt, h3SGWork, h3Mem⟩ :=
    exec_prepSG x2 hBW hfit_big h2B h2N h2Wt h2Perm
  have h3keep : ∀ k : Fin (totalRegs r), k.val ≤ 4 ∨ (14 ≤ k.val ∧ k.val ≤ 18) →
      x3.regs k = x1.regs k := fun k hk => by
    have hk36 : k.val < callerRegs := by rw [callerRegs_eq]; omega
    rw [h3Reg k hk36 (fun h => by subst h; simp at hk) (fun h => by subst h; simp at hk),
      h2Reg k hk36]
  refine ⟨x3, B, (ex1.seq (ex2.seq ex3)).mono (by omega), hBW, hBall,
    by rw [h3keep _ (Or.inr ⟨by simp, by simp⟩), h1Zero],
    by rw [h3keep _ (Or.inr ⟨by simp, by simp⟩), h1One],
    by rw [h3keep _ (Or.inr ⟨by simp, by simp⟩), h1Two],
    by rw [h3keep _ (Or.inr ⟨by simp, by simp⟩), h1Three],
    by rw [h3keep _ (Or.inr ⟨by simp, by simp⟩), h1Six],
    by rw [h3keep _ (Or.inl (by simp)), h1N],
    by rw [h3keep _ (Or.inl (by simp)), h1Adj],
    by rw [h3keep _ (Or.inl (by simp)), h1Wt],
    by rw [h3keep _ (Or.inl (by simp)), h1Perm],
    h3B, h33B, h3SGN, h3SGWt, h3SGWork, fun _ _ => rfl,
    fun a b => by rw [h3Mem]; exact h2AdjMem a b,
    fun v => by rw [h3Mem]; exact h2WtMem v⟩

private theorem exec_prefix {r w n W : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (hW : ∀ v, |wt v| ≤ W)
    (hfit_big : Fits w (4 * (n * n) + 12 * n + 6 * W + 12)) :
    ∃ (u : Data (totalRegs r)) (B d : ℕ)
      (wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
        (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
        (2 + n + n * n + n + 4 * n) u.mem),
      ExecWithin w prefixCode (Data.init (encodeNWT n G wt)) u
        (52 * n * Nat.clog 2 n + 45 * n + 69) ∧
      B ≤ W ∧ (∀ v, |wt v| ≤ B) ∧ CoreState n W B d G wt u.mem wg u ∧
      u.regs rAcc1 = 0 ∧ u.regs rAcc2 = 0 ∧ u.regs rAcc3 = 0 ∧ u.regs rI = 0 := by
  obtain ⟨x3, B, ex123, hBW, hBall, h3Zero, h3One, h3Two, h3Three, h3Six, h3N, h3Adj,
    h3Wt, h3Perm, h3B, h33B, h3SGN, h3SGWt, h3SGWork, _, h3AdjMem, h3WtMem⟩ :=
    exec_prefix_sw G wt hW hfit_big
  obtain ⟨ySG, d, wg0, eySG, _, _, _, hSGD, hSGMod⟩ :=
    SortAndGroup.exec (x3.comap sgBank) (shiftedWeight wt B) hn (le_rfl)
      (hfit_big.of_le (by omega)) h3SGN h3SGWt h3SGWork
      (fun v => by change x3.mem _ = _; exact h3WtMem v)
  obtain ⟨x4, ex4, hx4_comap, hx4_frame⟩ :=
    ExecWithin.rename_post (Q := fun b => b = ySG) sgBank_injective ⟨ySG, eySG, rfl⟩
  have h4Reg : ∀ k : Fin (totalRegs r), k.val < callerRegs → x4.regs k = x3.regs k := fun k hk =>
    hx4_frame k (caller_ne_sgBank k hk)
  have h4Mem_eq : x4.mem = ySG.mem := congrArg Data.mem hx4_comap
  have h4D : x4.regs (sgBank SortAndGroup.rD) = d := by
    simpa [hSGD] using congrArg (fun b => b.regs SortAndGroup.rD) hx4_comap
  have h4MemPres : ∀ a < 2 + n + n * n + n, x4.mem a = x3.mem a := fun a ha => by
    rw [h4Mem_eq]; exact Modifies.block_iff.mp hSGMod a (Or.inl ha)
  have h4N : x4.regs rN = n := by rw [h4Reg _ (by rw [callerRegs_eq]; simp), h3N]
  have h4Perm : x4.regs rPerm = 2 + n + n * n + n := by
    rw [h4Reg _ (by rw [callerRegs_eq]; simp), h3Perm]
  obtain ⟨u, eu, h5Reg, h5D, h5UW, h5Fr, h5St, h5YB, h5ZB, h5Mat, h5A1, h5A2, h5A3, h5I, h5Mem⟩ :=
    exec_postSG x4 hfit_big h4D h4Perm h4N
  have hkeep : ∀ k : Fin (totalRegs r), k.val ≤ 4 ∨ (12 ≤ k.val ∧ k.val ≤ 18) →
      u.regs k = x3.regs k := fun k hk => by
    have hk36 : k.val < callerRegs := by rw [callerRegs_eq]; omega
    rw [h5Reg k hk, h4Reg k hk36]
  let wg' := weightGroups_reframe (m1 := u.mem) wg0 (fun a _ => by rw [h5Mem, h4Mem_eq])
  have hcs : CoreState n W B d G wt u.mem wg' u :=
    { hrN := by rw [hkeep _ (Or.inl (by simp)), h3N]
      hrAdj := by rw [hkeep _ (Or.inl (by simp)), h3Adj]
      hrWt := by rw [hkeep _ (Or.inl (by simp)), h3Wt]
      hrPerm := by rw [hkeep _ (Or.inl (by simp)), h3Perm]
      hrD := h5D, hrUW := h5UW, hrFr := h5Fr, hrSt := h5St, hrYB := h5YB, hrZB := h5ZB,
      hrMat := h5Mat,
      hrB := by rw [hkeep _ (Or.inr ⟨by simp, by simp⟩), h3B]
      hr3B := by rw [hkeep _ (Or.inr ⟨by simp, by simp⟩), h33B]
      hr0 := by rw [hkeep _ (Or.inr ⟨by simp, by simp⟩), h3Zero]
      hr1 := by rw [hkeep _ (Or.inr ⟨by simp, by simp⟩), h3One]
      hr2 := by rw [hkeep _ (Or.inr ⟨by simp, by simp⟩), h3Two]
      hr3 := by rw [hkeep _ (Or.inr ⟨by simp, by simp⟩), h3Three]
      hr6 := by rw [hkeep _ (Or.inr ⟨by simp, by simp⟩), h3Six]
      hmAdj := fun a b => by
        have ha := a.isLt; have hb := b.isLt
        have hmul : a.val * n + b.val < n * n :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (a.val * n))
            ((Nat.succ_mul a.val n).symm ▸ Nat.mul_le_mul_right n ha)
        have hlt : 2 + n + a.val * n + b.val < 2 + n + n * n + n := by
          rw [Nat.add_assoc (2 + n) (a.val * n) b.val]
          exact Nat.lt_trans (Nat.add_lt_add_left hmul (2 + n)) (Nat.lt_add_of_pos_right hn)
        rw [h5Mem, h4MemPres _ hlt]; exact h3AdjMem a b
      hmWt := fun v0 => by
        have hv := v0.isLt
        rw [h5Mem, h4MemPres _ (Nat.add_lt_add_left hv (2 + n + n * n))]; exact h3WtMem v0 }
  refine ⟨u, B, d, wg', ?_, hBW, hBall, hcs, h5A1, h5A2, h5A3, h5I⟩
  rw [prefixCode_eq]
  obtain ⟨t1, ht1, he123⟩ := ex123
  cases he123 with
  | seq hA hBC =>
    cases hBC with
    | seq hB hC =>
      obtain ⟨t2, ht2, h45⟩ := ex4.seq eu
      refine ⟨_, ?_, .seq hA (.seq hB (.seq hC h45))⟩
      rw [← Nat.add_assoc _ _ t2, ← Nat.add_assoc _ _ t2]
      have hsum := Nat.add_le_add ht1 ht2
      linarith only [hsum]

private theorem exec_prepCT1 {r w n W B d : ℕ} {G : SimpleGraph (Fin n)} {wt : Fin n → ℤ}
    {xMem : ℕ → ℕ} {wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
      (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
      (2 + n + n * n + n + 4 * n) xMem}
    (u : Data (totalRegs r)) (hcs : CoreState n W B d G wt xMem wg u) :
    ∃ q, ExecWithin w prepCT1 u q 14 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → q.regs k = u.regs k) ∧
      q.regs (ct1Bank CountingType1.rN) = n ∧ q.regs (ct1Bank CountingType1.rAdj) = 2 + n ∧
      q.regs (ct1Bank CountingType1.rWt) = 2 + n + n * n ∧
      q.regs (ct1Bank CountingType1.rTarget) = 3 * B ∧ q.regs (ct1Bank CountingType1.rD) = d ∧
      q.regs (ct1Bank CountingType1.rPerm) = 2 + n + n * n + n ∧
      q.regs (ct1Bank CountingType1.rUniqW) = 2 + n + n * n + n + 2 * n ∧
      q.regs (ct1Bank CountingType1.rFreq) = 2 + n + n * n + n + 3 * n ∧
      q.regs (ct1Bank CountingType1.rStart) = 2 + n + n * n + n + 4 * n ∧
      q.regs (ct1Bank CountingType1.rYBuf) = 2 + n + n * n + n + 5 * n ∧
      q.regs (ct1Bank CountingType1.rZBuf) = 2 + n + n * n + n + 6 * n ∧
      q.regs (ct1Bank CountingType1.rMat) = 2 + n + n * n + n + 7 * n ∧
      q.regs (ct1Bank CountingType1.rR) = u.regs rI ∧
      q.regs (ct1Bank CountingType1.rAcc) = u.regs rAcc1 ∧ q.mem = u.mem := by
  refine WP.exists_execWithin ?_; rw [prepCT1_eq]; wram_exec []
  have hne : ∀ (a : Fin (CountingType1.totalRegs r)) (k : Fin (totalRegs r)),
      k.val < callerRegs → k ≠ ct1Bank a := fun a k hk =>
    (caller_ne_ct1Bank k hk a).symm
  have hset_ct1 : ∀ (s : Data (totalRegs r)) (a b : Fin (CountingType1.totalRegs r)) (v : ℕ),
      (s.set (ct1Bank a) v).regs (ct1Bank b) =
        if b.val = a.val then v else s.regs (ct1Bank b) := fun s a b v => by
    simp only [Data.set_regs, Function.update_apply, ct1Bank_eq_iff]
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [Data.set_regs, Function.update_of_ne (hne _ k hk)]
  all_goals simp only [hset_ct1]
  all_goals norm_num
  · exact hcs.hrN
  · exact hcs.hrAdj
  · exact hcs.hrWt
  · exact hcs.hr3B
  · exact hcs.hrD
  · exact hcs.hrPerm
  · exact hcs.hrUW
  · exact hcs.hrFr
  · exact hcs.hrSt
  · exact hcs.hrYB
  · exact hcs.hrZB
  · exact hcs.hrMat
  · rw [Function.update_of_ne (hne _ _ (by rw [callerRegs_eq]; simp)),
      Function.update_of_ne (hne _ _ (by rw [callerRegs_eq]; simp))]
  · rw [Function.update_of_ne (hne _ _ (by rw [callerRegs_eq]; simp)),
      Function.update_of_ne (hne _ _ (by rw [callerRegs_eq]; simp))]

private theorem exec_t1Stage {r w n W B d : ℕ} (mm : SquareIntMMCallee r)
    (hMM : IsMMMonotone mm.time) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B)
    (hfit_mat : Fits w (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (3 * (2 * W) + 1)) (hfit_cube : Fits w (3 * (n * n * n) + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (xMem : ℕ → ℕ) (wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
      (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
      (2 + n + n * n + n + 4 * n) xMem)
    (u0 : Data (totalRegs r)) (hcs0 : CoreState n W B d G wt xMem wg u0)
    (h0A1 : u0.regs rAcc1 = 0) (h0A2 : u0.regs rAcc2 = 0) (h0A3 : u0.regs rAcc3 = 0)
    (h0I : u0.regs rI = 0) (h0Mem : ∀ a < 2 + n + n * n + n + 5 * n, u0.mem a = xMem a) :
    ∃ u1, ExecWithin w (.loop (.lt rI rD) (t1Body mm)) u0 u1
        (4 * mm.time n + 820 * (n * n) + 4) ∧
      CoreState n W B d G wt xMem wg u1 ∧ u1.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
      u1.regs rAcc2 = 0 ∧ u1.regs rAcc3 = 0 ∧
      ∀ a < 2 + n + n * n + n + 5 * n, u1.mem a = xMem a := by
  let wt' := shiftedWeight wt B
  let stepCost (i : ℕ) : ℕ :=
    if hi : i < d then
      let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
      4 * (n / f) * mm.time f + 600 * n * f + 190 * n + 18
    else 0
  have hloop : ∀ (rem : ℕ) (u : Data (totalRegs r)),
      d - u.regs rI = rem → u.regs rI ≤ d → CoreState n W B d G wt xMem wg u →
      u.regs rAcc1 = (Finset.range (u.regs rI)).sum (fun j =>
        if hj : j < d then CountingType1.t1Count G wt' (3 * B) wg j 0 d hj else 0) →
      u.regs rAcc2 = 0 → u.regs rAcc3 = 0 →
      (∀ a < 2 + n + n * n + n + 5 * n, u.mem a = xMem a) →
      ∃ uEnd, ExecWithin w (.loop (.lt rI rD) (t1Body mm)) u uEnd
          ((Finset.Ico (u.regs rI) d).sum stepCost + 2) ∧
        CoreState n W B d G wt xMem wg uEnd ∧
        uEnd.regs rAcc1 = (Finset.range d).sum (fun j =>
          if hj : j < d then CountingType1.t1Count G wt' (3 * B) wg j 0 d hj else 0) ∧
        uEnd.regs rAcc2 = 0 ∧ uEnd.regs rAcc3 = 0 ∧
        ∀ a < 2 + n + n * n + n + 5 * n, uEnd.mem a = xMem a := by
    intro rem; induction rem with
    | zero =>
      intro u hrem hle hcs hA1 hA2 hA3 hMem
      have hi_eq : u.regs rI = d := by omega
      have hcond : ¬(Cond.lt rI rD).Holds u := by simp [Cond.holds_lt, hcs.hrD, hi_eq]
      rw [hi_eq, Finset.Ico_self, Finset.sum_empty, Nat.zero_add]
      exact ⟨u, (Exec.loop_exit hcond).within, hcs, by rw [hA1, hi_eq], hA2, hA3, hMem⟩
    | succ rem' ih =>
      intro u hrem hle hcs hA1 hA2 hA3 hMem
      have hi_lt : u.regs rI < d := by omega
      have hcond : (Cond.lt rI rD).Holds u := by simp [Cond.holds_lt, hcs.hrD, hi_lt]
      let iVal := u.regs rI
      obtain ⟨q, eq, hqFrame, hqN, hqAdj, hqWt, hqT, hqD, hqPerm, hqUW, hqFr, hqSt, hqYB, hqZB,
        hqMat, hqR, hqAcc, hqMem⟩ := exec_prepCT1 u hcs
      let wg_q := weightGroups_reframe (m1 := q.mem) wg (fun a ha => by rw [hqMem]; exact hMem a ha)
      have hacc_le : q.regs (ct1Bank CountingType1.rAcc) ≤ n * n * n := by
        rw [hqAcc, hA1]; exact t1Sum_le_cube G wt' (3 * B) wg iVal (le_of_lt hi_lt)
      have hfit_acc_ct1 :
          Fits w ((q.comap ct1Bank).regs CountingType1.rAcc + 2 * (n * n * n) + 1) :=
        hfit_cube.of_le
          (by change q.regs (ct1Bank CountingType1.rAcc) + 2 * (n * n * n) + 1 ≤ _; omega)
      have hadj_lt : (2 + n) + n * n ≤ 2 + n + n * n + n + 5 * n := by omega
      have hwt_lt : (2 + n + n * n) + n ≤ 2 + n + n * n + n + 5 * n := by omega
      have hperm_lt : (2 + n + n * n + n) + n ≤ 2 + n + n * n + n + 5 * n := by omega
      have hUW_lt : (2 + n + n * n + n + 2 * n) + d ≤ 2 + n + n * n + n + 5 * n := by
        have := wg.d_le; omega
      have hFr_lt : (2 + n + n * n + n + 3 * n) + d ≤ 2 + n + n * n + n + 5 * n := by
        have := wg.d_le; omega
      have hSt_lt : (2 + n + n * n + n + 4 * n) + d ≤ 2 + n + n * n + n + 5 * n := by
        have := wg.d_le; omega
      have hyz : (2 + n + n * n + n + 5 * n) + n ≤ 2 + n + n * n + n + 6 * n := by omega
      have hzm : (2 + n + n * n + n + 6 * n) + n ≤ 2 + n + n * n + n + 7 * n := by omega
      let fVal := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
      obtain ⟨yC, eyC, _, _, _, _, _, _, _, _, _, _, _, _, _, hyAcc, hyMem⟩ :=
        CountingType1.exec mm (q.comap ct1Bank) G wt' wg_q hi_lt
          hadj_lt hwt_lt hperm_lt hUW_lt hFr_lt hSt_lt hyz hzm
          (fun v => (shiftedWeight_le hBall v).trans (Nat.mul_le_mul_left 2 hBW))
          hfit_mat hfit_wt hfit_acc_ct1 hw_mm hqN hqAdj hqWt hqT hqD hqPerm hqUW
          hqFr hqSt hqYB hqZB hqMat hqR
          (fun a b => by change q.mem _ = _; rw [hqMem]; exact hcs.hmAdj a b)
          (fun v => by change q.mem _ = _; rw [hqMem]; exact hcs.hmWt v)
      obtain ⟨q2, eq2, hq2_comap, hq2_frame⟩ :=
        ExecWithin.rename_post (Q := fun b => b = yC) ct1Bank_injective ⟨yC, eyC, rfl⟩
      have hq2Acc : q2.regs (ct1Bank CountingType1.rAcc) =
          u.regs rAcc1 + CountingType1.t1Count G wt' (3 * B) wg iVal 0 d hi_lt := by
        have h1 : q2.regs (ct1Bank CountingType1.rAcc) = yC.regs CountingType1.rAcc :=
          congrArg (fun b => b.regs CountingType1.rAcc) hq2_comap
        have hqAcc' : (q.comap ct1Bank).regs CountingType1.rAcc = u.regs rAcc1 := hqAcc
        rw [h1, hyAcc, hqAcc']; dsimp only [wg_q, iVal]; rfl
      have hq2Mem : ∀ a < 2 + n + n * n + n + 5 * n, q2.mem a = xMem a := fun a ha => by
        have h1 : q2.mem a = yC.mem a := congrArg (fun b => b.mem a) hq2_comap
        rw [h1, hyMem a ha]; change q.mem a = xMem a; rw [hqMem]; exact hMem a ha
      have hq2_keep : ∀ k : Fin (totalRegs r), k.val < callerRegs → q2.regs k = u.regs k :=
        fun k hk => by rw [hq2_frame k (caller_ne_ct1Bank k hk), hqFrame k hk]
      have hpost : ∃ v, ExecWithin w
          (ram[ ⟪.op (.copy rAcc1 (ct1Bank CountingType1.rAcc))⟫; rI ← rI + rOne ] :
            Code .standard (totalRegs r)) q2 v 2 ∧
          (∀ k : Fin (totalRegs r), k.val ≤ 18 → v.regs k = q2.regs k) ∧
          v.regs rAcc1 = u.regs rAcc1 + CountingType1.t1Count G wt' (3 * B) wg iVal 0 d hi_lt ∧
          v.regs rAcc2 = 0 ∧ v.regs rAcc3 = 0 ∧ v.regs rI = iVal + 1 ∧ v.mem = q2.mem := by
        have hq2A2 : q2.regs rAcc2 = 0 := by rw [hq2_keep _ (by rw [callerRegs_eq]; simp), hA2]
        have hq2A3 : q2.regs rAcc3 = 0 := by rw [hq2_keep _ (by rw [callerRegs_eq]; simp), hA3]
        have hq2I : q2.regs rI = iVal := hq2_keep _ (by rw [callerRegs_eq]; simp)
        have hq2One : q2.regs rOne = 1 := by
          rw [hq2_keep _ (by rw [callerRegs_eq]; simp), hcs.hr1]
        have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by have := wg.d_le; omega)
        refine WP.exists_execWithin ?_
        wram_exec [hq2I, hq2A2, hq2A3, hfI1]
        refine ⟨fun k hk => by
          simp only [Data.set_regs]
          rw [Function.update_of_ne (by intro h; subst h; simp at hk),
            Function.update_of_ne (by intro h; subst h; simp at hk)],
          by wram_simp [hq2Acc], by wram_simp [hq2A2], by wram_simp [hq2A3],
          by wram_simp [hq2I, hq2One], rfl⟩
      obtain ⟨v, ev, hvReg, hvA1, hvA2, hvA3, hvI, hvMem⟩ := hpost
      have hv_cs : CoreState n W B d G wt xMem wg v :=
        hcs.of_agree (fun k hk => by rw [hvReg k hk, hq2_keep k (by rw [callerRegs_eq]; omega)])
          (fun a ha => by rw [hvMem, hq2Mem a ha, hMem a ha])
      have hvA1' : v.regs rAcc1 = (Finset.range (v.regs rI)).sum (fun j =>
          if hj : j < d then CountingType1.t1Count G wt' (3 * B) wg j 0 d hj else 0) := by
        rw [hvI, Finset.sum_range_succ, hvA1, hA1]
        dsimp only [iVal]
        simp only [hi_lt, ↓reduceDIte]
      obtain ⟨uEnd, hExEnd, huEnd_cs, huEnd_A1, huEnd_A2, huEnd_A3, huEnd_Mem⟩ :=
        ih v (by rw [hvI]; omega) (by rw [hvI]; omega) hv_cs hvA1' hvA2 hvA3
          (fun a ha => by rw [hvMem]; exact hq2Mem a ha)
      have hbody : ExecWithin w (t1Body mm) u v (stepCost iVal - 2) := by
        rw [t1Body_eq]; refine (eq.seq (eq2.seq ev)).mono ?_
        dsimp only [stepCost, iVal]
        simp only [hi_lt, ↓reduceDIte]
        have hfw : wg.freq[u.regs rI]'(by rw [wg.freq_len]; exact hi_lt) = fVal := rfl
        rw [hfw]; omega
      have hsum_step : (stepCost iVal - 2) + ((Finset.Ico (v.regs rI) d).sum stepCost + 2) + 2 =
          (Finset.Ico (u.regs rI) d).sum stepCost + 2 := by
        have h18 : 18 ≤ stepCost (u.regs rI) := by
          change 18 ≤ stepCost iVal
          dsimp only [stepCost, iVal]; simp only [hi_lt, ↓reduceDIte]; omega
        have hs_ico : (Finset.Ico (u.regs rI) d).sum stepCost =
            stepCost (u.regs rI) + (Finset.Ico (u.regs rI + 1) d).sum stepCost :=
          Finset.sum_eq_sum_Ico_succ_bot hi_lt stepCost
        rw [hvI, hs_ico]; dsimp only [iVal]; omega
      exact ⟨uEnd, (ExecWithin.loop_iter hcond hbody hExEnd).mono (by rw [← hsum_step]),
        huEnd_cs, huEnd_A1, huEnd_A2, huEnd_A3, huEnd_Mem⟩
  obtain ⟨u1, hu1_ex, hu1_cs, hu1_A1, hu1_A2, hu1_A3, hu1_Mem⟩ :=
    hloop d u0 (by rw [h0I]; omega) (by rw [h0I]; exact Nat.zero_le d) hcs0
      (by rw [h0I, h0A1]; simp) h0A2 h0A3 h0Mem
  rw [h0I, Nat.Ico_zero_eq_range] at hu1_ex
  have hsum_bound : (Finset.range d).sum stepCost ≤ 4 * mm.time n + 820 * (n * n) := by
    have hsplit : (Finset.range d).sum stepCost =
        4 * ((Finset.range d).sum fun i =>
          if hi : i < d then (n / wg.freq[i]'(by rw [wg.freq_len]; exact hi)) *
            mm.time (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0) +
        600 * n * ((Finset.range d).sum fun i =>
          if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) +
        190 * n * d + 18 * d := by
      have hmul : ∀ i ∈ Finset.range d, stepCost i =
          4 * (if hi : i < d then (n / wg.freq[i]'(by rw [wg.freq_len]; exact hi)) *
            mm.time (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0) +
          600 * n * (if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) +
          (190 * n + 18) := fun i hi => by
        have hid := Finset.mem_range.mp hi; simp only [stepCost, hid, ↓reduceDIte]; ring
      rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    rw [hsplit, wg.sum_freq]
    have h1 := sum_range_mm_monotone wg hMM hn
    have h2 : d ≤ n := wg.d_le
    have h3 : d ≤ n * n := h2.trans (Nat.le_mul_self n)
    have h4 : n * d ≤ n * n := Nat.mul_le_mul_left n h2
    nlinarith only [h1, h2, h3, h4, hn]
  rw [t1Sum_eq_three_mul G wt hBall wg] at hu1_A1
  exact ⟨u1, hu1_ex.mono (by omega), hu1_cs, hu1_A1, hu1_A2, hu1_A3, hu1_Mem⟩

private theorem exec_scanUniqW {r w n W B d : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hfit_ub : Fits w (2 + n + n * n + n + 3 * n)) (xMem : ℕ → ℕ)
    (wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
      (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
      (2 + n + n * n + n + 4 * n) xMem)
    (u0 : Data (totalRegs r)) (hcs : CoreState n W B d G wt xMem wg u0)
    (hMem : ∀ a < 2 + n + n * n + n + 5 * n, u0.mem a = xMem a)
    (targetZ : ℕ) (htZ : u0.regs rTargetZ = targetZ) :
    ∃ u1, ExecWithin w scanUniqW u0 u1 (8 * d + 5) ∧
      (∀ k : Fin (totalRegs r), k ≠ rJ → k ≠ rFound → k ≠ rFoundIdx → k ≠ rAddr → k ≠ rTmp →
        u1.regs k = u0.regs k) ∧ u1.mem = u0.mem ∧ u1.regs rFound ≤ 1 ∧
      (u1.regs rFound = 1 ↔ ∃ j : ℕ, ∃ hj : j < d,
        wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = targetZ) ∧
      (u1.regs rFound = 1 → ∃ hj : u1.regs rFoundIdx < d,
        wg.uniqW[u1.regs rFoundIdx]'(by rw [wg.uniqW_len]; exact hj) = targetZ) := by
  have hprep : ∃ q0, ExecWithin w
      (ram[ rJ ← #0; rFound ← #0; rFoundIdx ← #0 ] : Code .standard (totalRegs r)) u0 q0 3 ∧
      q0.regs rJ = 0 ∧ q0.regs rFound = 0 ∧ q0.regs rFoundIdx = 0 ∧ q0.mem = u0.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rJ → k ≠ rFound → k ≠ rFoundIdx → q0.regs k = u0.regs k) := by
    refine WP.exists_execWithin ?_; wram_exec [hfit_ub.of_le (Nat.zero_le _)]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun k h1 h2 h3 => by
      simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3]⟩
  obtain ⟨q0, eq0, hqJ, hqF, hqFI, hqMem, hqReg⟩ := hprep
  let P (k : ℕ) (u : Data (totalRegs r)) : Prop :=
    u.regs rD = d ∧ u.regs rUniqW = 2 + n + n * n + n + 2 * n ∧ u.regs rOne = 1 ∧
    u.regs rTargetZ = targetZ ∧ u.mem = u0.mem ∧
    (∀ reg : Fin (totalRegs r), reg ≠ rJ → reg ≠ rFound → reg ≠ rFoundIdx → reg ≠ rAddr →
      reg ≠ rTmp → u.regs reg = u0.regs reg) ∧ u.regs rFound ≤ 1 ∧
    (u.regs rFound = 0 ↔ ∀ j < k, ∀ hj : j < d,
      wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≠ targetZ) ∧
    (u.regs rFound = 1 → ∃ j < k, u.regs rFoundIdx = j ∧ ∃ hj : j < d,
      wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = targetZ)
  have hP0 : P (q0.regs rJ) q0 := by
    have hqK : ∀ reg : Fin (totalRegs r), reg.val ≤ 27 → reg ≠ rJ → q0.regs reg = u0.regs reg :=
      fun reg hle hne => hqReg reg hne (by intro h; subst h; simp at hle)
        (by intro h; subst h; simp at hle)
    rw [hqJ]
    exact ⟨by rw [hqK _ (by simp) (by simp [Fin.ext_iff]), hcs.hrD],
      by rw [hqK _ (by simp) (by simp [Fin.ext_iff]), hcs.hrUW],
      by rw [hqK _ (by simp) (by simp [Fin.ext_iff]), hcs.hr1],
      by rw [hqK _ (by simp) (by simp [Fin.ext_iff]), htZ],
      hqMem, fun reg h1 h2 h3 _ _ => hqReg reg h1 h2 h3, by rw [hqF]; omega,
      by simp [hqF], fun h => by rw [hqF] at h; omega⟩
  have hbody : ∀ y, P (y.regs rJ) y → y.regs rJ < d →
      ∃ z, ExecWithin w scanBody y z 6 ∧ P (y.regs rJ + 1) z ∧ z.regs rJ = y.regs rJ + 1 := by
    intro y ⟨hyD, hyUW, hy1, hyT, hyMem, hyReg, hyFLe, hyF0, hyF1⟩ hyJ_lt
    let j := y.regs rJ
    have hread : y.mem (2 + n + n * n + n + 2 * n + j) =
        wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hyJ_lt) := by
      rw [hyMem, hMem _ (by have := wg.d_le; omega)]
      exact wg.uniqW_holds.get j (by rw [wg.uniqW_len]; exact hyJ_lt)
    have hfAddr : Fits w (2 + n + n * n + n + 2 * n + j) :=
      hfit_ub.of_le (by have := wg.d_le; omega)
    have hfJ1 : Fits w (j + 1) := hfit_ub.of_le (by have := wg.d_le; omega)
    refine WP.exists_execWithin ?_; rw [scanBody_eq]
    by_cases hhit : wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hyJ_lt) = targetZ
    · wram_exec [hyUW, hy1, hyT, hread, hhit, hfAddr, hfJ1]
      refine ⟨⟨by wram_simp [hyD], by wram_simp [hyUW], by wram_simp [hy1], by wram_simp [hyT],
        hyMem, fun reg h1 h2 h3 h4 h5 => by
          rw [← hyReg reg h1 h2 h3 h4 h5]; wram_simp [h1, h2, h3, h4, h5],
        by wram_simp, ⟨fun h => by exfalso; wram_simp [hy1] at h,
          fun h => absurd hhit (h j (Nat.lt_succ_self j) hyJ_lt)⟩,
        fun _ => ⟨j, Nat.lt_succ_self j, by wram_simp; rfl, hyJ_lt, hhit⟩⟩, by wram_simp [hy1]⟩
    · wram_exec [hyUW, hy1, hyT, hread, hhit, hfAddr, hfJ1]
      refine ⟨⟨by wram_simp [hyD], by wram_simp [hyUW], by wram_simp [hy1], by wram_simp [hyT],
        hyMem, fun reg h1 h2 h3 h4 h5 => by
          rw [← hyReg reg h1 h2 h3 h4 h5]; wram_simp [h1, h2, h3, h4, h5],
        by wram_simp [hyFLe], ?_, ?_⟩, by wram_simp [hy1]⟩
      · wram_simp; rw [hyF0]
        exact ⟨fun h j' hj' hj'd => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
          · exact h j' hlt hj'd
          · exact hhit, fun h j' hj' => h j' (Nat.lt_succ_of_lt hj')⟩
      · intro h; wram_simp at h; obtain ⟨j', hj'lt, hj'fi, hj'd, hj'w⟩ := hyF1 h
        exact ⟨j', Nat.lt_succ_of_lt hj'lt, by wram_simp [hj'fi], hj'd, hj'w⟩
  obtain ⟨u1, hu1_ex, ⟨_, _, _, _, hu1Mem, hu1Reg, hu1FLe, hu1F0, hu1F1⟩, _⟩ :=
    ExecWithin.loop_count P (fun y hy => hy.1) hbody (by rw [hqJ]; exact Nat.zero_le d) hP0
  rw [hqJ, Nat.sub_zero] at hu1_ex
  have hex_scan : ExecWithin w scanUniqW u0 u1 (8 * d + 5) := by
    obtain ⟨t0, ht0, heq0⟩ := eq0
    cases heq0 with
    | seq hA hBC =>
      cases hBC with
      | seq hB hC =>
        obtain ⟨t1, ht1, heq1⟩ := hu1_ex
        exact ⟨_, by omega, .seq hA (.seq hB (.seq hC heq1))⟩
  refine ⟨u1, hex_scan, hu1Reg, hu1Mem, hu1FLe, ?_, ?_⟩
  · constructor
    · intro h; obtain ⟨j, _, _, hj, hjw⟩ := hu1F1 h; exact ⟨j, hj, hjw⟩
    · rintro ⟨j, hj, hjw⟩; by_contra hne
      have h0 : u1.regs rFound = 0 := by omega
      exact (hu1F0.mp h0 j hj hj) hjw
  · intro h; obtain ⟨j, _, hfi, hj, hjw⟩ := hu1F1 h; rw [hfi]; exact ⟨hj, hjw⟩

private theorem exec_t2Stage {r w n W B d : ℕ} (mm : SquareIntMMCallee r)
    (hMM : IsMMMonotone mm.time) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B)
    (hfit_mat : Fits w (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (3 * (2 * W) + 1)) (hfit_cube : Fits w (3 * (n * n * n) + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (xMem : ℕ → ℕ) (wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
      (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
      (2 + n + n * n + n + 4 * n) xMem)
    (u0 : Data (totalRegs r)) (hcs0 : CoreState n W B d G wt xMem wg u0)
    (h0A1 : u0.regs rAcc1 = 3 * (zeroTriType1 G wt).card)
    (h0A2 : u0.regs rAcc2 = 0) (h0A3 : u0.regs rAcc3 = 0)
    (h0Mem : ∀ a < 2 + n + n * n + n + 5 * n, u0.mem a = xMem a) :
    ∃ u1, ExecWithin w (.seq (.op (.const rI 0)) (.loop (.lt rI rD) (t2Body mm))) u0 u1
        (2 * mm.time n + 410 * (n * n) + 5) ∧
      CoreState n W B d G wt xMem wg u1 ∧ u1.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
      u1.regs rAcc2 = 2 * (zeroTriType2 G wt).card ∧ u1.regs rAcc3 = 0 ∧
      ∀ a < 2 + n + n * n + n + 5 * n, u1.mem a = xMem a := by
  have hinitI : ∃ u0', ExecWithin w (.op (.const rI 0) : Code .standard (totalRegs r)) u0 u0' 1 ∧
      CoreState n W B d G wt xMem wg u0' ∧ u0'.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
      u0'.regs rAcc2 = 0 ∧ u0'.regs rAcc3 = 0 ∧ u0'.regs rI = 0 ∧
      ∀ a < 2 + n + n * n + n + 5 * n, u0'.mem a = xMem a := by
    refine WP.exists_execWithin ?_; wram_exec [hfit_mat.of_le (Nat.zero_le _)]
    refine ⟨hcs0.of_agree (fun k hk => by wram_simp [(by intro h; subst h; simp at hk : k ≠ rI)])
        (fun _ _ => rfl),
      by wram_simp [h0A1], by wram_simp [h0A2], by wram_simp [h0A3], by wram_simp, h0Mem⟩
  obtain ⟨u0', eu0', hcs0', h0'A1, h0'A2, h0'A3, h0'I, h0'Mem⟩ := hinitI
  let stepCost (i : ℕ) : ℕ :=
    if hi : i < d then
      let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
      let zL := t2ZLen wg B i
      (if zL = 0 then 0 else ceilDiv zL f * (mm.time f + 150 * (f * f)) + 17) + 8 * n + 44
    else 0
  have hloop : ∀ (rem : ℕ) (u : Data (totalRegs r)),
      d - u.regs rI = rem → u.regs rI ≤ d → CoreState n W B d G wt xMem wg u →
      u.regs rAcc1 = 3 * (zeroTriType1 G wt).card →
      u.regs rAcc2 = (Finset.range (u.regs rI)).sum (t2Term G wt wg) →
      u.regs rAcc3 = 0 → (∀ a < 2 + n + n * n + n + 5 * n, u.mem a = xMem a) →
      ∃ uEnd, ExecWithin w (.loop (.lt rI rD) (t2Body mm)) u uEnd
          ((Finset.Ico (u.regs rI) d).sum stepCost + 2) ∧
        CoreState n W B d G wt xMem wg uEnd ∧ uEnd.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
        uEnd.regs rAcc2 = (Finset.range d).sum (t2Term G wt wg) ∧ uEnd.regs rAcc3 = 0 ∧
        ∀ a < 2 + n + n * n + n + 5 * n, uEnd.mem a = xMem a := by
    intro rem; induction rem with
    | zero =>
      intro u hrem hle hcs hA1 hA2 hA3 hMem
      have hi_eq : u.regs rI = d := by omega
      have hcond : ¬(Cond.lt rI rD).Holds u := by simp [Cond.holds_lt, hcs.hrD, hi_eq]
      rw [hi_eq, Finset.Ico_self, Finset.sum_empty, Nat.zero_add]
      exact ⟨u, (Exec.loop_exit hcond).within, hcs, hA1, hi_eq ▸ hA2, hA3, hMem⟩
    | succ rem' ih =>
      intro u hrem hle hcs hA1 hA2 hA3 hMem
      have hi_lt : u.regs rI < d := by omega
      have hcond : (Cond.lt rI rD).Holds u := by simp [Cond.holds_lt, hcs.hrD, hi_lt]
      let iVal := u.regs rI
      let wVal := wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt)
      have hcost_lb : 8 * n + 44 ≤ stepCost iVal := by
        dsimp only [stepCost, iVal]; simp only [hi_lt, ↓reduceDIte]; omega
      have hreadW : u.mem (2 + n + n * n + n + 2 * n + iVal) = wVal := by
        rw [hMem _ (by have := wg.d_le; omega)]
        exact wg.uniqW_holds.get iVal (by rw [wg.uniqW_len]; exact hi_lt)
      have hpre : ∃ q0, ExecWithin w (ram[ rAddr ← rUniqW + rI; rWVal ← *rAddr ] :
          Code .standard (totalRegs r)) u q0 2 ∧
          q0.regs rWVal = wVal ∧ q0.mem = u.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rWVal → q0.regs k = u.regs k) := by
        have hreadW' : u.mem (2 + n + n * n + n + 2 * n + u.regs rI) = wVal := hreadW
        have hfitW' : Fits w (2 + n + n * n + n + 2 * n + u.regs rI) :=
          hfit_mat.of_le (by have := wg.d_le; omega)
        refine WP.exists_execWithin ?_
        wram_exec [hcs.hrUW, hreadW', hfitW']
        exact ⟨by wram_simp, rfl, fun k h1 h2 => by
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
      obtain ⟨q0, eq0, hq0W, hq0Mem, hq0Reg⟩ := hpre
      have hq0_cs : CoreState n W B d G wt xMem wg q0 :=
        hcs.of_agree (fun k hk => hq0Reg k (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk)) (fun _ _ => by rw [hq0Mem])
      have hq0I : q0.regs rI = iVal := hq0Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have hq0A1 : q0.regs rAcc1 = 3 * (zeroTriType1 G wt).card := by
        rw [hq0Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hA1]
      have hq0A2 : q0.regs rAcc2 = u.regs rAcc2 :=
        hq0Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have hq0A3 : q0.regs rAcc3 = 0 := by
        rw [hq0Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hA3]
      have hq0Mem' : ∀ a < 2 + n + n * n + n + 5 * n, q0.mem a = xMem a := fun a ha => by
        rw [hq0Mem]; exact hMem a ha
      have hw_le_2W : wVal ≤ 2 * W := by
        obtain ⟨hv, hwt⟩ := wg.slice_wt iVal hi_lt 0 (wg.freq_pos iVal hi_lt)
        dsimp only [wVal]; rw [← hwt]
        exact (shiftedWeight_le hBall _).trans (Nat.mul_le_mul_left 2 hBW)
      have hbr : ∃ qm, ExecWithin w (.branch (.eq rWVal rB) (.op (.copy rAddr rAddr))
          (t2CheckTwoW mm)) q0 qm (stepCost iVal - 5) ∧
          (∀ k : Fin (totalRegs r), k.val ≤ 18 → qm.regs k = q0.regs k) ∧
          qm.regs rI = iVal ∧ qm.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
          qm.regs rAcc2 = u.regs rAcc2 + t2Term G wt wg iVal ∧ qm.regs rAcc3 = 0 ∧
          ∀ a < 2 + n + n * n + n + 5 * n, qm.mem a = xMem a := by
        by_cases hwB : wVal = B
        · have ht2_0 : t2Term G wt wg iVal = 0 := t2Term_eq_zero_of_eqB G wt wg hi_lt hwB
          have hcond1 : (Cond.eq rWVal rB).Holds q0 := by
            simp [Cond.holds_eq, hq0W, hq0_cs.hrB, hwB]
          have hqm : ∃ qm, ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r))
              q0 qm 1 ∧ (∀ k : Fin (totalRegs r), k.val ≤ 18 → qm.regs k = q0.regs k) ∧
              qm.regs rI = iVal ∧ qm.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
              qm.regs rAcc2 = u.regs rAcc2 + t2Term G wt wg iVal ∧ qm.regs rAcc3 = 0 ∧
              ∀ a < 2 + n + n * n + n + 5 * n, qm.mem a = xMem a := by
            refine WP.exists_execWithin ?_; wram_exec []
            exact ⟨fun k hk => by wram_simp [(by intro h; subst h; simp at hk : k ≠ rAddr)],
              by wram_simp [hq0I], by wram_simp [hq0A1], by wram_simp [hq0A2, ht2_0],
              by wram_simp [hq0A3], hq0Mem'⟩
          obtain ⟨qm, eqm, hqm⟩ := hqm
          exact ⟨qm, (ExecWithin.branch_pos (neg := t2CheckTwoW mm) hcond1 eqm).mono
            (by omega), hqm⟩
        · have hcond1 : ¬(Cond.eq rWVal rB).Holds q0 := by
            simp [Cond.holds_eq, hq0W, hq0_cs.hrB, hwB]
          have htwoW : ∃ q0a, ExecWithin w (.op (.bin .add rTwoW rWVal rWVal) :
              Code .standard (totalRegs r)) q0 q0a 1 ∧
              q0a.regs rTwoW = 2 * wVal ∧ q0a.mem = q0.mem ∧
              (∀ k : Fin (totalRegs r), k ≠ rTwoW → q0a.regs k = q0.regs k) := by
            refine WP.exists_execWithin ?_
            wram_exec [hq0W, hfit_wt.of_le (by omega : wVal + wVal ≤ _)]
            exact ⟨by wram_simp [hq0W]; omega, rfl, fun k hk => by
              simp only [Data.set_regs, Function.update_of_ne hk]⟩
          obtain ⟨q0a, eq0a, hq0a2W, hq0aMem, hq0aReg⟩ := htwoW
          have hq0a_cs : CoreState n W B d G wt xMem wg q0a :=
            hq0_cs.of_agree (fun k hk => hq0aReg k (by intro h; subst h; simp at hk))
              (fun _ _ => by rw [hq0aMem])
          have hq0aI : q0a.regs rI = iVal := by rw [hq0aReg _ (by simp [Fin.ext_iff]), hq0I]
          have hq0aA1 : q0a.regs rAcc1 = 3 * (zeroTriType1 G wt).card := by
            rw [hq0aReg _ (by simp [Fin.ext_iff]), hq0A1]
          have hq0aA2 : q0a.regs rAcc2 = u.regs rAcc2 := by
            rw [hq0aReg _ (by simp [Fin.ext_iff]), hq0A2]
          have hq0aA3 : q0a.regs rAcc3 = 0 := by rw [hq0aReg _ (by simp [Fin.ext_iff]), hq0A3]
          by_cases h2w : 3 * B < 2 * wVal
          · have ht2_0 : t2Term G wt wg iVal = 0 :=
              t2Term_eq_zero_of_gt G wt wg hi_lt h2w
            have hcond2 : (Cond.lt rThreeB rTwoW).Holds q0a := by
              simp [Cond.holds_lt, hq0a_cs.hr3B, hq0a2W, h2w]
            have hqm : ∃ qm, ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r))
                q0a qm 1 ∧ (∀ k : Fin (totalRegs r), k.val ≤ 18 → qm.regs k = q0.regs k) ∧
                qm.regs rI = iVal ∧ qm.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
                qm.regs rAcc2 = u.regs rAcc2 + t2Term G wt wg iVal ∧ qm.regs rAcc3 = 0 ∧
                ∀ a < 2 + n + n * n + n + 5 * n, qm.mem a = xMem a := by
              refine WP.exists_execWithin ?_; wram_exec []
              exact ⟨fun k hk => by
                  have hne : k ≠ rAddr := by intro h; subst h; simp at hk
                  have hne2 : k ≠ rTwoW := by intro h; subst h; simp at hk
                  simp only [Data.set_regs, Function.update_of_ne hne]
                  exact hq0aReg k hne2,
                by simp only [Data.set_regs,
                     Function.update_of_ne
                       (by simp [Fin.ext_iff] : (rI : Fin (totalRegs r)) ≠ rAddr)]
                   exact hq0aI,
                by simp only [Data.set_regs,
                     Function.update_of_ne
                       (by simp [Fin.ext_iff] : (rAcc1 : Fin (totalRegs r)) ≠ rAddr)]
                   exact hq0aA1,
                by simp only [Data.set_regs,
                     Function.update_of_ne
                       (by simp [Fin.ext_iff] : (rAcc2 : Fin (totalRegs r)) ≠ rAddr)]
                   rw [hq0aA2, ht2_0, Nat.add_zero],
                by simp only [Data.set_regs,
                     Function.update_of_ne
                       (by simp [Fin.ext_iff] : (rAcc3 : Fin (totalRegs r)) ≠ rAddr)]
                   exact hq0aA3,
                fun a ha => by simp only [Data.set_mem, hq0aMem]; exact hq0Mem' a ha⟩
            obtain ⟨qm, eqm, hqm⟩ := hqm
            have hex_t2 : ExecWithin w (t2CheckTwoW mm) q0 qm 3 := by
              rw [t2CheckTwoW_eq]
              exact eq0a.seq (ExecWithin.branch_pos (neg := t2ScanAndCount mm) hcond2 eqm)
            exact ⟨qm, (ExecWithin.branch_neg hcond1 hex_t2).mono (by omega), hqm⟩
          · have h2w_le : 2 * wVal ≤ 3 * B := Nat.le_of_not_lt h2w
            have hcond2 : ¬(Cond.lt rThreeB rTwoW).Holds q0a := by
              simp [Cond.holds_lt, hq0a_cs.hr3B, hq0a2W, h2w]
            have hsub : ∃ q0b, ExecWithin w (.op (.bin .sub rTargetZ rThreeB rTwoW) :
                Code .standard (totalRegs r)) q0a q0b 1 ∧
                q0b.regs rTargetZ = 3 * B - 2 * wVal ∧ q0b.mem = q0a.mem ∧
                (∀ k : Fin (totalRegs r), k ≠ rTargetZ → q0b.regs k = q0a.regs k) := by
              refine WP.exists_execWithin ?_
              wram_exec [hq0a_cs.hr3B, hq0a2W, hfit_wt.of_le (by omega : 3 * B - 2 * wVal ≤ _)]
              exact ⟨by wram_simp [hq0a_cs.hr3B, hq0a2W], rfl, fun k hk => by
                simp only [Data.set_regs, Function.update_of_ne hk]⟩
            obtain ⟨q0b, eq0b, hq0bT, hq0bMem, hq0bReg⟩ := hsub
            have hq0b_cs : CoreState n W B d G wt xMem wg q0b :=
              hq0a_cs.of_agree (fun k hk => hq0bReg k (by intro h; subst h; simp at hk))
                (fun _ _ => by rw [hq0bMem])
            have hq0bMem' : ∀ a < 2 + n + n * n + n + 5 * n, q0b.mem a = xMem a := fun a ha => by
              rw [hq0bMem, hq0aMem]; exact hq0Mem' a ha
            obtain ⟨q0c, eq0c, hq0cReg, hq0cMem, _, hq0cIff, hq0cHit⟩ :=
              exec_scanUniqW G wt (hfit_mat.of_le (by omega)) xMem wg q0b hq0b_cs hq0bMem'
                (3 * B - 2 * wVal) hq0bT
            have hq0c_keep : ∀ k : Fin (totalRegs r), k.val ≤ 23 ∨ k = rWVal →
                q0c.regs k = q0.regs k := fun k hk => by
              rw [hq0cReg k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
                (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
                (by intro h; subst h; simp at hk),
                hq0bReg k (by intro h; subst h; simp at hk),
                hq0aReg k (by intro h; subst h; simp at hk)]
            have hq0cMem' : ∀ a < 2 + n + n * n + n + 5 * n, q0c.mem a = xMem a := fun a ha => by
              rw [hq0cMem]; exact hq0bMem' a ha
            have hq0c_cs : CoreState n W B d G wt xMem wg q0c :=
              hq0b_cs.of_agree (fun k hk => hq0cReg k (by intro h; subst h; simp at hk)
                (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
                (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk))
                (fun _ _ => by rw [hq0cMem])
            by_cases hj : ∃ j : ℕ, ∃ hj' : j < d,
                wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') = 3 * B - 2 * wVal
            · have hq0cF : q0c.regs rFound = 1 := hq0cIff.mpr hj
              have hcond3 : (Cond.lt rZero rFound).Holds q0c := by
                simp [Cond.holds_lt, hq0c_cs.hr0, hq0cF]
              obtain ⟨hj_d, hjw⟩ := hq0cHit hq0cF
              let jVal := q0c.regs rFoundIdx
              let fVal := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
              let zLen := wg.freq[jVal]'(by rw [wg.freq_len]; exact hj_d)
              have hj_eq : Classical.choose hj = jVal := uniqW_choose_eq wg hj hj_d hjw
              have hreadFI : q0c.mem (2 + n + n * n + n + 3 * n + iVal) = fVal := by
                rw [hq0cMem' _ (by have := wg.d_le; omega)]
                exact wg.freq_holds.get iVal (by rw [wg.freq_len]; exact hi_lt)
              have hreadSI : q0c.mem (2 + n + n * n + n + 4 * n + iVal) =
                  wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt) := by
                rw [hq0cMem' _ (by have := wg.d_le; omega)]
                exact wg.start_holds.get iVal (by rw [wg.start_len]; exact hi_lt)
              have hreadFJ : q0c.mem (2 + n + n * n + n + 3 * n + jVal) = zLen := by
                rw [hq0cMem' _ (by have := wg.d_le; omega)]
                exact wg.freq_holds.get jVal (by rw [wg.freq_len]; exact hj_d)
              have hreadSJ : q0c.mem (2 + n + n * n + n + 4 * n + jVal) =
                  wg.start[jVal]'(by rw [wg.start_len]; exact hj_d) := by
                rw [hq0cMem' _ (by have := wg.d_le; omega)]
                exact wg.start_holds.get jVal (by rw [wg.start_len]; exact hj_d)
              have hsi_le := wg.start_add_le iVal hi_lt
              have hsj_le := wg.start_add_le jVal hj_d
              have hfI : q0c.regs rI = iVal := (hq0c_keep _ (Or.inl (by simp))).trans hq0I
              have hq0cW : q0c.regs rWVal = wVal := (hq0c_keep _ (Or.inr rfl)).trans hq0W
              have hq0cA2 : q0c.regs rAcc2 = u.regs rAcc2 :=
                (hq0c_keep _ (Or.inl (by simp))).trans hq0A2
              have hfFI' : Fits w (2 + n + n * n + n + 3 * n + iVal) :=
                hfit_mat.of_le (by have := wg.d_le; omega)
              have hfSI' : Fits w (2 + n + n * n + n + 4 * n + iVal) :=
                hfit_mat.of_le (by have := wg.d_le; omega)
              have hfPI' : Fits w (2 + n + n * n + n +
                  wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt)) :=
                hfit_mat.of_le (by omega)
              have hfFJ' : Fits w (2 + n + n * n + n + 3 * n + jVal) :=
                hfit_mat.of_le (by have := wg.d_le; omega)
              have hfSJ' : Fits w (2 + n + n * n + n + 4 * n + jVal) :=
                hfit_mat.of_le (by have := wg.d_le; omega)
              have hfPJ' : Fits w (2 + n + n * n + n +
                  wg.start[jVal]'(by rw [wg.start_len]; exact hj_d)) :=
                hfit_mat.of_le (by omega)
              obtain ⟨p, ep, hpReg, hpN, hpAdj, hpWt, hpW, hpT, hpS, hpX, hpYB, hpYL, hpZB, hpZL,
                hpMat, hpMode, hpAcc, hpMem⟩ :=
                exec_t2PrepCWF q0c hq0c_cs.hrFr hq0c_cs.hrSt hq0c_cs.hrPerm hfI rfl hq0c_cs.hrN
                  hq0c_cs.hrAdj hq0c_cs.hrWt hq0cW hq0c_cs.hr3B hq0c_cs.hrMat hq0c_cs.hr0 hq0cA2
                  hreadFI hreadSI hreadFJ hreadSJ hfFI' hfSI' hfPI' hfFJ' hfSJ' hfPJ'
              have hacc2_le : p.regs (cwfBank CountWeightFix.rAcc) ≤ n * (n * n) := by
                rw [hpAcc, hA2]; exact t2Sum_le_cube G wt wg iVal (le_of_lt hi_lt)
              have hf_le_n : fVal ≤ n := by omega
              have hz_le_n : zLen ≤ n := by omega
              have hadj_cwf : (2 + n) + n * n ≤ 2 + n + n * n + n + 7 * n := by omega
              have hwt_cwf : (2 + n + n * n) + n ≤ 2 + n + n * n + n + 7 * n := by omega
              have hx_cwf : (2 + n + n * n + n +
                  wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt)) + fVal ≤
                  2 + n + n * n + n + 7 * n := by omega
              have hy_cwf : (2 + n + n * n + n +
                  wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt)) + fVal ≤
                  2 + n + n * n + n + 7 * n := by omega
              have hz_cwf : (2 + n + n * n + n +
                  wg.start[jVal]'(by rw [wg.start_len]; exact hj_d)) + zLen ≤
                  2 + n + n * n + n + 7 * n := by omega
              have hf2 : fVal * fVal ≤ n * n := Nat.mul_le_mul hf_le_n hf_le_n
              have hmat_cwf : 2 + n + n * n + n + 7 * n + 3 * (fVal * fVal) + fVal + 2 ≤
                  2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2 := by
                linarith only [hf2, hf_le_n]
              have hfit_cwf_mat :
                  Fits w (2 + n + n * n + n + 7 * n + 3 * (fVal * fVal) + fVal + 2) :=
                hfit_mat.of_le hmat_cwf
              have hclog_cwf : mm.widthCoeff *
                  Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (fVal * fVal) + fVal + 2) ≤ w :=
                (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hmat_cwf)).trans hw_mm
              have hfit_cwf_acc :
                  Fits w ((p.comap cwfBank).regs CountWeightFix.rAcc + fVal * (fVal * zLen)) :=
                hfit_cube.of_le (by
                  change p.regs (cwfBank CountWeightFix.rAcc) + fVal * (fVal * zLen) ≤ _
                  have hfz : fVal * (fVal * zLen) ≤ n * (n * n) :=
                    Nat.mul_le_mul hf_le_n (Nat.mul_le_mul hf_le_n hz_le_n)
                  linarith only [hacc2_le, hfz])
              have hwg_p := weightGroups_reframe (m1 := p.mem) wg (fun a ha => by
                rw [hpMem]; exact hq0cMem' a ha)
              obtain ⟨yC, eyC, _, _, _, _, _, _, _, _, _, _, _, _, _, hyAcc, hyMem⟩ :=
                CountWeightFix.exec mm (p.comap cwfBank) G (shiftedWeight wt B)
                  (wgSlice wg iVal hi_lt) (wgSlice wg iVal hi_lt) (wgSlice wg jVal hj_d)
                  (wg.freq_pos iVal hi_lt) hadj_cwf hwt_cwf hx_cwf hy_cwf hz_cwf
                  (fun v => (shiftedWeight_le hBall v).trans (Nat.mul_le_mul_left 2 hBW))
                  hw_le_2W hfit_cwf_mat hfit_wt hfit_cwf_acc hclog_cwf
                  hpN hpAdj hpWt hpW hpT hpS hpX hpYB hpYL hpZB hpZL hpMat hpMode
                  (fun a b => by
                    change p.mem _ = _; rw [hpMem]
                    have hlt : 2 + n + a.val * n + b.val < 2 + n + n * n + n + 5 * n := by
                      have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
                      rw [Nat.add_mul, Nat.one_mul] at h1
                      have := b.isLt; linarith only [h1, this]
                    rw [hq0cMem' _ hlt, ← hMem _ hlt]; exact hcs.hmAdj a b)
                  (fun v => by
                    change p.mem _ = _; rw [hpMem]
                    have hlt : 2 + n + n * n + v.val < 2 + n + n * n + n + 5 * n := by
                      have := v.isLt; omega
                    rw [hq0cMem' _ hlt, ← hMem _ hlt]; exact hcs.hmWt v)
                  (fun k => by
                    change p.mem _ = _; rw [hpMem]
                    rw [hq0cMem' _ (by have hk := k.isLt; omega)]
                    exact wgSlice_mem wg iVal hi_lt k)
                  (fun k => by
                    change p.mem _ = _; rw [hpMem]
                    rw [hq0cMem' _ (by have hk := k.isLt; omega)]
                    exact wgSlice_mem wg iVal hi_lt k)
                  (fun k => by
                    change p.mem _ = _; rw [hpMem]
                    rw [hq0cMem' _ (by have hk := k.isLt; omega)]
                    exact wgSlice_mem wg jVal hj_d k)
              obtain ⟨p2, ep2, hp2_comap, hp2_frame⟩ :=
                ExecWithin.rename_post (Q := fun b => b = yC) cwfBank_injective ⟨yC, eyC, rfl⟩
              have hp2Acc : p2.regs (cwfBank CountWeightFix.rAcc) =
                  u.regs rAcc2 + t2Term G wt wg iVal := by
                have h1 : p2.regs (cwfBank CountWeightFix.rAcc) = yC.regs CountWeightFix.rAcc :=
                  congrArg (fun b => b.regs CountWeightFix.rAcc) hp2_comap
                rw [h1, hyAcc]
                change p.regs (cwfBank CountWeightFix.rAcc) + _ = _
                dsimp only [wVal, iVal]
                rw [hpAcc, t2Term_eq_pos G wt wg hi_lt ⟨hwB, h2w_le⟩ hj,
                  sliceTriCount_wg_congr G wt wg hi_lt hi_lt hj_d hi_lt hi_lt
                    (Classical.choose_spec hj).1 rfl rfl hj_eq.symm
                    (wg.uniqW[u.regs rI]'(by rw [wg.uniqW_len]; exact hi_lt)) (3 * B) 0]
              have hqm_step : ∃ qm, ExecWithin w
                  (.op (.copy rAcc2 (cwfBank CountWeightFix.rAcc)) : Code .standard (totalRegs r))
                  p2 qm 1 ∧ (∀ k : Fin (totalRegs r), k.val ≤ 18 → qm.regs k = q0.regs k) ∧
                  qm.regs rI = iVal ∧ qm.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
                  qm.regs rAcc2 = u.regs rAcc2 + t2Term G wt wg iVal ∧ qm.regs rAcc3 = 0 ∧
                  ∀ a < 2 + n + n * n + n + 5 * n, qm.mem a = xMem a := by
                have hp2_keep : ∀ k : Fin (totalRegs r), k.val < 30 → p2.regs k = q0c.regs k :=
                  fun k hk => by
                    have hne : ∀ j, cwfBank j ≠ k :=
                      caller_ne_cwfBank k (by rw [callerRegs_eq]; omega)
                    rw [hp2_frame k hne, hpReg k hk]
                refine WP.exists_execWithin ?_; wram_exec []
                refine ⟨fun k hk => by
                    simp only [Data.set_regs]
                    rw [Function.update_of_ne (by intro h; subst h; simp at hk),
                      hp2_keep k (by omega)]; exact hq0c_keep k (Or.inl (by omega)),
                  by simp only [Data.set_regs, Function.update_of_ne
                      (by simp [Fin.ext_iff] : (rI : Fin (totalRegs r)) ≠ rAcc2)]
                     rw [hp2_keep _ (by simp), hfI],
                  by simp only [Data.set_regs, Function.update_of_ne
                      (by simp [Fin.ext_iff] : (rAcc1 : Fin (totalRegs r)) ≠ rAcc2)]
                     rw [hp2_keep _ (by simp), hq0c_keep _ (Or.inl (by simp)), hq0A1],
                  by simp only [Data.set_regs, Function.update_self, hp2Acc],
                  by simp only [Data.set_regs, Function.update_of_ne
                      (by simp [Fin.ext_iff] : (rAcc3 : Fin (totalRegs r)) ≠ rAcc2)]
                     rw [hp2_keep _ (by simp), hq0c_keep _ (Or.inl (by simp)), hq0A3],
                  fun a ha => by
                    have h1 : p2.mem a = yC.mem a := congrArg (fun b => b.mem a) hp2_comap
                    simp only [Data.set_mem]
                    rw [h1, hyMem a (by omega)]; change p.mem a = xMem a
                    rw [hpMem]; exact hq0cMem' a ha⟩
              obtain ⟨qm, eqm, hqm_props⟩ := hqm_step
              have hcwf_cost : ceilDiv fVal fVal * ceilDiv zLen fVal *
                  (mm.time fVal + 150 * (fVal * fVal)) + 12 * ceilDiv fVal fVal + 5 =
                  ceilDiv zLen fVal * (mm.time fVal + 150 * (fVal * fVal)) + 17 := by
                rw [ceilDiv_eq_one_of_le (wg.freq_pos iVal hi_lt) le_rfl]; ring
              have hzL_eq : t2ZLen wg B iVal = zLen := by
                rw [t2ZLen_eq_pos wg hi_lt ⟨hwB, h2w_le⟩ hj]; simp only [hj_eq]; rfl
              have hzL_ne : zLen ≠ 0 := by have := wg.freq_pos jVal hj_d; omega
              have hex_t2 : ExecWithin w (t2CheckTwoW mm) q0 qm (stepCost iVal - 7) := by
                rw [t2CheckTwoW_eq, t2ScanAndCount_eq, t2CallCWF_eq]
                refine (eq0a.seq (ExecWithin.branch_neg hcond2
                  (eq0b.seq (eq0c.seq
                    (ExecWithin.branch_pos hcond3 (ep.seq (ep2.seq eqm))))))).mono ?_
                have hsc : stepCost iVal =
                    (ceilDiv zLen fVal * (mm.time fVal + 150 * (fVal * fVal)) + 17) +
                      8 * n + 44 := by
                  dsimp only [stepCost, iVal, fVal] at hzL_eq ⊢
                  simp only [hi_lt, ↓reduceDIte, hzL_eq, hzL_ne, ↓reduceIte]
                dsimp only [fVal, zLen] at hcwf_cost hsc
                rw [hsc, ← hcwf_cost]; have := wg.d_le; omega
              exact ⟨qm, (ExecWithin.branch_neg hcond1 hex_t2).mono (by omega), hqm_props⟩
            · have hq0cF : q0c.regs rFound = 0 := by
                by_contra hne; have h1 : q0c.regs rFound = 1 := by omega
                exact hj (hq0cIff.mp h1)
              have hcond3 : ¬(Cond.lt rZero rFound).Holds q0c := by
                simp [Cond.holds_lt, hq0c_cs.hr0, hq0cF]
              have ht2_0 : t2Term G wt wg iVal = 0 :=
                t2Term_eq_zero_of_no_j G wt wg hi_lt ⟨hwB, h2w_le⟩ hj
              have hqm : ∃ qm, ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r))
                  q0c qm 1 ∧ (∀ k : Fin (totalRegs r), k.val ≤ 18 → qm.regs k = q0.regs k) ∧
                  qm.regs rI = iVal ∧ qm.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
                  qm.regs rAcc2 = u.regs rAcc2 + t2Term G wt wg iVal ∧ qm.regs rAcc3 = 0 ∧
                  ∀ a < 2 + n + n * n + n + 5 * n, qm.mem a = xMem a := by
                refine WP.exists_execWithin ?_; wram_exec []
                have hset_keep : ∀ k : Fin (totalRegs r), k.val ≤ 23 →
                    (q0c.set rAddr (q0c.regs rAddr)).regs k = q0.regs k := fun k hk => by
                  have hne : k ≠ rAddr := by intro h; subst h; simp at hk
                  rw [Data.set_regs, Function.update_of_ne hne]; exact hq0c_keep k (Or.inl hk)
                exact ⟨fun k hk => hset_keep k (by omega), (hset_keep _ (by simp)).trans hq0I,
                  (hset_keep _ (by simp)).trans hq0A1,
                  by rw [hset_keep _ (by simp), hq0A2, ht2_0, Nat.add_zero],
                  (hset_keep _ (by simp)).trans hq0A3, hq0cMem'⟩
              obtain ⟨qm, eqm, hqm⟩ := hqm
              have hex_t2 : ExecWithin w (t2CheckTwoW mm) q0 qm (8 * d + 12) := by
                rw [t2CheckTwoW_eq, t2ScanAndCount_eq]
                refine (eq0a.seq (ExecWithin.branch_neg hcond2 (eq0b.seq (eq0c.seq
                  (ExecWithin.branch_neg (pos := t2CallCWF mm) hcond3 eqm))))).mono (by omega)
              exact ⟨qm, (ExecWithin.branch_neg hcond1 hex_t2).mono (by
                have := wg.d_le; omega), hqm⟩
      obtain ⟨qm, eqm, hqmReg, hqmI, hqmA1, hqmA2, hqmA3, hqmMem⟩ := hbr
      have hqm_cs : CoreState n W B d G wt xMem wg qm :=
        hq0_cs.of_agree hqmReg (fun a ha => by rw [hqmMem a ha, hq0Mem, hMem a ha])
      have hv_step : ∃ v, ExecWithin w (.op (.bin .add rI rI rOne) : Code .standard (totalRegs r))
          qm v 1 ∧ CoreState n W B d G wt xMem wg v ∧ v.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
          v.regs rAcc2 = u.regs rAcc2 + t2Term G wt wg iVal ∧ v.regs rAcc3 = 0 ∧
          v.regs rI = iVal + 1 ∧ ∀ a < 2 + n + n * n + n + 5 * n, v.mem a = xMem a := by
        refine WP.exists_execWithin ?_
        wram_exec [hqmI, hqm_cs.hr1, hfit_mat.of_le (by have := wg.d_le; omega : iVal + 1 ≤ _)]
        refine ⟨hqm_cs.of_agree
          (fun k hk => by wram_simp [(by intro h; subst h; simp at hk : k ≠ rI)])
            (fun _ _ => rfl),
          by wram_simp [hqmA1], by wram_simp [hqmA2], by wram_simp [hqmA3],
          by wram_simp [hqmI, hqm_cs.hr1], hqmMem⟩
      obtain ⟨v, ev, hv_cs, hvA1, hvA2, hvA3, hvI, hvMem⟩ := hv_step
      have hvA2' : v.regs rAcc2 = (Finset.range (v.regs rI)).sum (t2Term G wt wg) := by
        rw [hvI, Finset.sum_range_succ, hvA2, hA2]
      obtain ⟨uEnd, hExEnd, huEnd_cs, huEnd_A1, huEnd_A2, huEnd_A3, huEnd_Mem⟩ :=
        ih v (by rw [hvI]; omega) (by rw [hvI]; omega) hv_cs hvA1 hvA2' hvA3 hvMem
      have hbody : ExecWithin w (t2Body mm) u v (stepCost iVal - 2) := by
        rw [t2Body_eq]
        refine (execWithin_seq_assoc (eq0.seq (eqm.seq ev))).mono ?_
        dsimp only [stepCost, iVal]; simp only [hi_lt, ↓reduceDIte]; omega
      have hsum_step : (stepCost iVal - 2) + ((Finset.Ico (v.regs rI) d).sum stepCost + 2) + 2 =
          (Finset.Ico iVal d).sum stepCost + 2 := by
        have h44 : 44 ≤ stepCost iVal := by
          dsimp only [stepCost, iVal]; simp only [hi_lt, ↓reduceDIte]; omega
        have hs_ico : (Finset.Ico iVal d).sum stepCost =
            stepCost iVal + (Finset.Ico (iVal + 1) d).sum stepCost :=
          Finset.sum_eq_sum_Ico_succ_bot hi_lt stepCost
        rw [hvI, hs_ico]; omega
      exact ⟨uEnd, (ExecWithin.loop_iter hcond hbody hExEnd).mono (by
          dsimp only [iVal] at hsum_step; rw [← hsum_step]),
        huEnd_cs, huEnd_A1, huEnd_A2, huEnd_A3, huEnd_Mem⟩
  obtain ⟨u1, hu1_ex, hu1_cs, hu1_A1, hu1_A2, hu1_A3, hu1_Mem⟩ :=
    hloop d u0' (by rw [h0'I]; omega) (by rw [h0'I]; exact Nat.zero_le d) hcs0'
      h0'A1 (by rw [h0'I, h0'A2]; simp) h0'A3 h0'Mem
  rw [h0'I, Nat.Ico_zero_eq_range] at hu1_ex
  have hsum_bound : (Finset.range d).sum stepCost ≤ 2 * mm.time n + 410 * (n * n) := by
    have hitem : ∀ i ∈ Finset.range d, stepCost i ≤
        (if hi : i < d then
          let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          (t2ZLen wg B i / f) * mm.time f + mm.time f +
            150 * (t2ZLen wg B i * n) + 150 * (f * f) + (8 * n + 61)
        else 0) := by
      intro i hi; have hid := Finset.mem_range.mp hi; simp only [stepCost, hid, ↓reduceDIte]
      set f := wg.freq[i]'(by rw [wg.freq_len]; exact hid)
      set zL := t2ZLen wg B i
      have hf1 := wg.freq_pos i hid
      have hfn : f ≤ n := by have := wg.start_add_le i hid; omega
      by_cases hz : zL = 0
      · simp only [hz, ↓reduceIte]; omega
      · simp only [hz, ↓reduceIte]
        have hc := ceilDiv_le_div_add_one (m := zL) hf1
        have hdiv := Nat.div_mul_le_self zL f
        calc ceilDiv zL f * (mm.time f + 150 * (f * f)) + 17 + 8 * n + 44
          _ ≤ (zL / f + 1) * (mm.time f + 150 * (f * f)) + (8 * n + 61) := by
              nlinarith
          _ = (zL / f) * mm.time f + mm.time f + 150 * ((zL / f) * f) * f + 150 * (f * f) +
                (8 * n + 61) := by ring
          _ ≤ (zL / f) * mm.time f + mm.time f + 150 * (zL * n) + 150 * (f * f) +
                (8 * n + 61) := by
              have : ((zL / f) * f) * f ≤ zL * n := Nat.mul_le_mul hdiv hfn
              nlinarith
    let S1 := (Finset.range d).sum fun i =>
      if hi : i < d then (t2ZLen wg B i / wg.freq[i]'(by rw [wg.freq_len]; exact hi)) *
        mm.time (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0
    let S2 := (Finset.range d).sum fun i =>
      if hi : i < d then mm.time (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0
    let S3 := (Finset.range d).sum fun i =>
      if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) *
        wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0
    have h1 : S1 ≤ mm.time n := sum_disjoint_div_mm_le wg hMM hn (t2ZLen wg B) (t2ZLen_sum_le wg B)
    have h2 : S2 ≤ mm.time n := sum_range_mm_le wg hMM hn
    have h3 : S3 ≤ n * n := sum_range_sq_le wg
    have h4 : (Finset.range d).sum (t2ZLen wg B) * n ≤ n * n :=
      Nat.mul_le_mul_right n (t2ZLen_sum_le wg B)
    have h5 : d ≤ n := wg.d_le
    have h6 : n * d ≤ n * n := Nat.mul_le_mul_left n h5
    have h7 : d ≤ n * n := h5.trans (Nat.le_mul_self n)
    have h8 : (8 * n + 61) * d ≤ 8 * (n * n) + 61 * (n * n) := by
      have hmul : (8 * n + 61) * d = 8 * (n * d) + 61 * d := by ring
      omega
    calc (Finset.range d).sum stepCost
      _ ≤ (Finset.range d).sum (fun i =>
            (if hi : i < d then (t2ZLen wg B i / wg.freq[i]'(by rw [wg.freq_len]; exact hi)) *
              mm.time (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0) +
            (if hi : i < d then mm.time (wg.freq[i]'(by rw [wg.freq_len]; exact hi)) else 0) +
            150 * (t2ZLen wg B i * n) +
            150 * (if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) *
              wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) + (8 * n + 61)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid := Finset.mem_range.mp hi
          exact (hitem i hi).trans_eq (by simp [hid])
      _ = S1 + S2 + 150 * ((Finset.range d).sum (t2ZLen wg B) * n) +
            150 * S3 + (8 * n + 61) * d := by
          dsimp only [S1, S2, S3]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      _ ≤ mm.time n + mm.time n + 150 * (n * n) + 150 * (n * n) +
            (8 * (n * n) + 61 * (n * n)) := by
          omega
      _ ≤ 2 * mm.time n + 410 * (n * n) := by omega
  rw [t2Sum_eq_two_mul G wt hBall wg] at hu1_A2
  exact ⟨u1, (eu0'.seq hu1_ex).mono (by omega), hu1_cs, hu1_A1, hu1_A2, hu1_A3, hu1_Mem⟩

private theorem exec_t3Stage {r w n W B d : ℕ} (mm : SquareIntMMCallee r)
    (hMM : IsMMMonotone mm.time) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B)
    (hfit_mat : Fits w (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (3 * (2 * W) + 1)) (hfit_cube : Fits w (3 * (n * n * n) + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (xMem : ℕ → ℕ) (wg : WeightGroups n d (shiftedWeight wt B) (2 + n + n * n + n)
      (2 + n + n * n + n + 2 * n) (2 + n + n * n + n + 3 * n)
      (2 + n + n * n + n + 4 * n) xMem)
    (u0 : Data (totalRegs r)) (hcs0 : CoreState n W B d G wt xMem wg u0)
    (h0A1 : u0.regs rAcc1 = 3 * (zeroTriType1 G wt).card)
    (h0A2 : u0.regs rAcc2 = 2 * (zeroTriType2 G wt).card) (h0A3 : u0.regs rAcc3 = 0)
    (h0Mem : ∀ a < 2 + n + n * n + n + 5 * n, u0.mem a = xMem a) :
    ∃ u1, ExecWithin w (t3Stage mm) u0 u1 (mm.time n + 160 * (n * n) + 45) ∧
      CoreState n W B d G wt xMem wg u1 ∧
      u1.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
      u1.regs rAcc2 = 2 * (zeroTriType2 G wt).card ∧
      u1.regs rAcc3 = 6 * (zeroTriType3 G wt).card := by
  have hsetT : ∃ q0, ExecWithin w (.op (.copy rTargetZ rB) : Code .standard (totalRegs r)) u0 q0 1 ∧
      q0.regs rTargetZ = B ∧ q0.mem = u0.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rTargetZ → q0.regs k = u0.regs k) := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨by wram_simp [hcs0.hrB], rfl, fun k hk => by
      simp only [Data.set_regs, Function.update_of_ne hk]⟩
  obtain ⟨q0, eq0, hq0T, hq0Mem, hq0Reg⟩ := hsetT
  have hq0_cs : CoreState n W B d G wt xMem wg q0 :=
    hcs0.of_agree (fun k hk => hq0Reg k (by intro h; subst h; simp at hk))
      (fun _ _ => by rw [hq0Mem])
  have hq0Mem' : ∀ a < 2 + n + n * n + n + 5 * n, q0.mem a = xMem a := fun a ha => by
    rw [hq0Mem]; exact h0Mem a ha
  obtain ⟨q1, eq1, hq1Reg, hq1Mem, _, hq1Iff, hq1Hit⟩ :=
    exec_scanUniqW G wt (hfit_mat.of_le (by omega)) xMem wg q0 hq0_cs hq0Mem' B hq0T
  have hq1_keep : ∀ k : Fin (totalRegs r), k.val ≤ 23 → q1.regs k = u0.regs k := fun k hk => by
    rw [hq1Reg k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
      (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
      (by intro h; subst h; simp at hk), hq0Reg k (by intro h; subst h; simp at hk)]
  have hq1_cs : CoreState n W B d G wt xMem wg q1 :=
    hq0_cs.of_agree (fun k hk => by
      rw [hq1_keep k (by omega), hq0Reg k (by intro h; subst h; simp at hk)])
      (fun _ _ => by rw [hq1Mem])
  have hq1Mem' : ∀ a < 2 + n + n * n + n + 5 * n, q1.mem a = xMem a := fun a ha => by
    rw [hq1Mem]; exact hq0Mem' a ha
  have hres : ∃ u1, ExecWithin w
      (.branch (.lt rZero rFound) (t3CallCWF mm) (.op (.copy rAddr rAddr))) q1 u1
        (mm.time n + 150 * (n * n) + 39) ∧
      CoreState n W B d G wt xMem wg u1 ∧
      u1.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
      u1.regs rAcc2 = 2 * (zeroTriType2 G wt).card ∧
      u1.regs rAcc3 = 6 * (zeroTriType3 G wt).card := by
    rw [← t3Val_eq_six_mul G wt hBall wg]
    by_cases hj : ∃ j : ℕ, ∃ hj' : j < d, wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj') = B
    · have hq1F : q1.regs rFound = 1 := hq1Iff.mpr hj
      have hcond : (Cond.lt rZero rFound).Holds q1 := by simp [Cond.holds_lt, hq1_cs.hr0, hq1F]
      obtain ⟨hj_d, hjw⟩ := hq1Hit hq1F
      let jVal := q1.regs rFoundIdx
      let fVal := wg.freq[jVal]'(by rw [wg.freq_len]; exact hj_d)
      have hj_eq : Classical.choose hj = jVal := uniqW_choose_eq wg hj hj_d hjw
      have hreadF : q1.mem (2 + n + n * n + n + 3 * n + jVal) = fVal := by
        rw [hq1Mem' _ (by have := wg.d_le; omega)]
        exact wg.freq_holds.get jVal (by rw [wg.freq_len]; exact hj_d)
      have hreadS : q1.mem (2 + n + n * n + n + 4 * n + jVal) =
          wg.start[jVal]'(by rw [wg.start_len]; exact hj_d) := by
        rw [hq1Mem' _ (by have := wg.d_le; omega)]
        exact wg.start_holds.get jVal (by rw [wg.start_len]; exact hj_d)
      have hsj_le := wg.start_add_le jVal hj_d
      have hq1A3 : q1.regs rAcc3 = 0 := by rw [hq1_keep _ (by simp), h0A3]
      have hfF' : Fits w (2 + n + n * n + n + 3 * n + jVal) :=
        hfit_mat.of_le (by have := wg.d_le; omega)
      have hfS' : Fits w (2 + n + n * n + n + 4 * n + jVal) :=
        hfit_mat.of_le (by have := wg.d_le; omega)
      have hfP' : Fits w (2 + n + n * n + n + wg.start[jVal]'(by rw [wg.start_len]; exact hj_d)) :=
        hfit_mat.of_le (by omega)
      obtain ⟨p, ep, hpReg, hpN, hpAdj, hpWt, hpW, hpT, hpS, hpX, hpYB, hpYL, hpZB, hpZL,
        hpMat, hpMode, hpAcc, hpMem⟩ :=
        exec_t3PrepCWF q1 hq1_cs.hrFr hq1_cs.hrSt hq1_cs.hrPerm rfl hq1_cs.hrN hq1_cs.hrAdj
          hq1_cs.hrWt hq1_cs.hrB hq1_cs.hr3B hq1_cs.hrMat hq1_cs.hr0 hq1A3 hreadF hreadS
          hfF' hfS' hfP'
      have hwg_p := weightGroups_reframe (m1 := p.mem) wg
        (fun a ha => by rw [hpMem]; exact hq1Mem' a ha)
      have hf_le_n : fVal ≤ n := by omega
      have hadj_cwf : (2 + n) + n * n ≤ 2 + n + n * n + n + 7 * n := by omega
      have hwt_cwf : (2 + n + n * n) + n ≤ 2 + n + n * n + n + 7 * n := by omega
      have hx_cwf : (2 + n + n * n + n +
          wg.start[jVal]'(by rw [wg.start_len]; exact hj_d)) + fVal ≤
          2 + n + n * n + n + 7 * n := by omega
      have hy_cwf : (2 + n + n * n + n +
          wg.start[jVal]'(by rw [wg.start_len]; exact hj_d)) + fVal ≤
          2 + n + n * n + n + 7 * n := by omega
      have hz_cwf : (2 + n + n * n + n +
          wg.start[jVal]'(by rw [wg.start_len]; exact hj_d)) + fVal ≤
          2 + n + n * n + n + 7 * n := by omega
      have hf2 : fVal * fVal ≤ n * n := Nat.mul_le_mul hf_le_n hf_le_n
      have hmat_cwf : 2 + n + n * n + n + 7 * n + 3 * (fVal * fVal) + fVal + 2 ≤
          2 + n + n * n + n + 7 * n + 3 * (n * n) + n + 2 := by omega
      have hfit_cwf_mat : Fits w (2 + n + n * n + n + 7 * n + 3 * (fVal * fVal) + fVal + 2) :=
        hfit_mat.of_le hmat_cwf
      have hclog_cwf : mm.widthCoeff *
          Nat.clog 2 (2 + n + n * n + n + 7 * n + 3 * (fVal * fVal) + fVal + 2) ≤ w :=
        (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hmat_cwf)).trans hw_mm
      have hf_cube : Fits w ((p.comap cwfBank).regs CountWeightFix.rAcc + fVal * (fVal * fVal)) :=
        hfit_cube.of_le (by
          change p.regs (cwfBank CountWeightFix.rAcc) + fVal * (fVal * fVal) ≤ _
          rw [hpAcc]
          have hfz : fVal * (fVal * fVal) ≤ n * (n * n) :=
            Nat.mul_le_mul hf_le_n (Nat.mul_le_mul hf_le_n hf_le_n)
          have hmul : n * (n * n) = n * n * n := by ring
          omega)
      obtain ⟨yC, eyC, _, _, _, _, _, _, _, _, _, _, _, _, _, hyAcc, hyMem⟩ :=
        CountWeightFix.exec mm (p.comap cwfBank) G (shiftedWeight wt B)
          (wgSlice wg jVal hj_d) (wgSlice wg jVal hj_d) (wgSlice wg jVal hj_d)
          (wg.freq_pos jVal hj_d) hadj_cwf hwt_cwf hx_cwf hy_cwf hz_cwf
          (fun v => (shiftedWeight_le hBall v).trans (Nat.mul_le_mul_left 2 hBW))
          (hBW.trans (Nat.le_mul_of_pos_left W (by decide)))
          hfit_cwf_mat hfit_wt hf_cube hclog_cwf
          hpN hpAdj hpWt hpW hpT hpS hpX hpYB hpYL hpZB hpZL hpMat hpMode
          (fun a b => by
            change p.mem _ = _; rw [hpMem]
            have hlt : 2 + n + a.val * n + b.val < 2 + n + n * n + n + 5 * n := by
              have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              have := b.isLt; linarith only [h1, this]
            rw [hq1Mem' _ hlt, ← h0Mem _ hlt]; exact hcs0.hmAdj a b)
          (fun v => by
            change p.mem _ = _; rw [hpMem]
            have hlt : 2 + n + n * n + v.val < 2 + n + n * n + n + 5 * n := by
              have := v.isLt; omega
            rw [hq1Mem' _ hlt, ← h0Mem _ hlt]; exact hcs0.hmWt v)
          (fun k => by
            change p.mem _ = _; rw [hpMem]
            rw [hq1Mem' _ (by have hk := k.isLt; omega)]
            exact wgSlice_mem wg jVal hj_d k)
          (fun k => by
            change p.mem _ = _; rw [hpMem]
            rw [hq1Mem' _ (by have hk := k.isLt; omega)]
            exact wgSlice_mem wg jVal hj_d k)
          (fun k => by
            change p.mem _ = _; rw [hpMem]
            rw [hq1Mem' _ (by have hk := k.isLt; omega)]
            exact wgSlice_mem wg jVal hj_d k)
      obtain ⟨p2, ep2, hp2_comap, hp2_frame⟩ :=
        ExecWithin.rename_post (Q := fun b => b = yC) cwfBank_injective ⟨yC, eyC, rfl⟩
      have hp2_keep : ∀ k : Fin (totalRegs r), k.val < 30 → p2.regs k = q1.regs k :=
        fun k hk => by
          rw [hp2_frame k (caller_ne_cwfBank k (by rw [callerRegs_eq]; omega)), hpReg k hk]
      have hp2Acc : p2.regs (cwfBank CountWeightFix.rAcc) =
          sliceTriCount G (shiftedWeight wt B) B (3 * B) 0
            (wgSlice wg jVal hj_d) (wgSlice wg jVal hj_d) (wgSlice wg jVal hj_d) := by
        have h1 : p2.regs (cwfBank CountWeightFix.rAcc) = yC.regs CountWeightFix.rAcc :=
          congrArg (fun b => b.regs CountWeightFix.rAcc) hp2_comap
        rw [h1, hyAcc]
        change p.regs (cwfBank CountWeightFix.rAcc) + _ = _
        rw [hpAcc, Nat.zero_add]
      have hu1_step : ∃ u1, ExecWithin w
          (.op (.copy rAcc3 (cwfBank CountWeightFix.rAcc)) : Code .standard (totalRegs r)) p2 u1 1 ∧
          CoreState n W B d G wt xMem wg u1 ∧
          u1.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
          u1.regs rAcc2 = 2 * (zeroTriType2 G wt).card ∧
          u1.regs rAcc3 = if h : ∃ j : ℕ, ∃ hj : j < d,
              wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = B then
            let j := Classical.choose h; let hj : j < d := (Classical.choose_spec h).1
            sliceTriCount G (shiftedWeight wt B) B (3 * B) 0
              (wgSlice wg j hj) (wgSlice wg j hj) (wgSlice wg j hj)
          else 0 := by
        refine WP.exists_execWithin ?_; wram_exec []
        refine ⟨hq1_cs.of_agree (fun k hk => by
            simp only [Data.set_regs]
            rw [Function.update_of_ne (by intro h; subst h; simp at hk), hp2_keep k (by omega)])
            (fun a ha => by
              have h1 : p2.mem a = yC.mem a := congrArg (fun b => b.mem a) hp2_comap
              simp only [Data.set_mem]
              rw [h1, hyMem a (by omega)]; change p.mem a = q1.mem a; rw [hpMem]),
          by
            simp only [Data.set_regs,
              Function.update_of_ne (by simp [Fin.ext_iff] : (rAcc1 : Fin (totalRegs r)) ≠ rAcc3)]
            exact (hp2_keep _ (by simp)).trans ((hq1_keep _ (by simp)).trans h0A1),
          by
            simp only [Data.set_regs,
              Function.update_of_ne (by simp [Fin.ext_iff] : (rAcc2 : Fin (totalRegs r)) ≠ rAcc3)]
            exact (hp2_keep _ (by simp)).trans ((hq1_keep _ (by simp)).trans h0A2),
          by
            simp only [Data.set_regs, Function.update_self, hp2Acc, hj, ↓reduceDIte]
            exact sliceTriCount_wg_congr G wt wg hj_d hj_d hj_d
              (Classical.choose_spec hj).1 (Classical.choose_spec hj).1
              (Classical.choose_spec hj).1 hj_eq.symm hj_eq.symm hj_eq.symm B (3 * B) 0⟩
      obtain ⟨u1, eu1, hu1_cs, hu1A1, hu1A2, hu1A3⟩ := hu1_step
      have hc1 : ceilDiv fVal fVal = 1 := ceilDiv_eq_one_of_le (wg.freq_pos jVal hj_d) le_rfl
      have hmm_le : mm.time fVal ≤ mm.time n := hMM.mono (wg.freq_pos jVal hj_d) hf_le_n
      have hf2_le : fVal * fVal ≤ n * n := Nat.mul_le_mul hf_le_n hf_le_n
      refine ⟨u1, (ExecWithin.branch_pos (neg := .op (.copy rAddr rAddr)) hcond
          (ep.seq (ep2.seq eu1))).mono ?_, hu1_cs, hu1A1, hu1A2, hu1A3⟩
      dsimp only [fVal] at hc1 hmm_le hf2_le
      rw [hc1]
      nlinarith only [hmm_le, hf2_le]
    · have hq1F : q1.regs rFound = 0 := by
        by_contra hne; have h1 : q1.regs rFound = 1 := by omega
        exact hj (hq1Iff.mp h1)
      have hcond : ¬(Cond.lt rZero rFound).Holds q1 := by simp [Cond.holds_lt, hq1_cs.hr0, hq1F]
      have hu1_step : ∃ u1, ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r))
          q1 u1 1 ∧ CoreState n W B d G wt xMem wg u1 ∧
          u1.regs rAcc1 = 3 * (zeroTriType1 G wt).card ∧
          u1.regs rAcc2 = 2 * (zeroTriType2 G wt).card ∧
          u1.regs rAcc3 = if h : ∃ j : ℕ, ∃ hj : j < d,
              wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) = B then
            let j := Classical.choose h; let hj : j < d := (Classical.choose_spec h).1
            sliceTriCount G (shiftedWeight wt B) B (3 * B) 0
              (wgSlice wg j hj) (wgSlice wg j hj) (wgSlice wg j hj)
          else 0 := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨hq1_cs.of_agree (fun k hk => by
            have hne : k ≠ rAddr := by intro h; subst h; simp at hk
            simp only [Data.set_regs, Function.update_of_ne hne])
            (fun _ _ => rfl),
          by wram_simp; exact (hq1_keep _ (by simp)).trans h0A1,
          by wram_simp; exact (hq1_keep _ (by simp)).trans h0A2,
          by wram_simp; simp only [hj, ↓reduceDIte]
             exact (hq1_keep _ (by simp)).trans h0A3⟩
      obtain ⟨u1, eu1, hu1_props⟩ := hu1_step
      exact ⟨u1, (ExecWithin.branch_neg (pos := t3CallCWF mm) hcond eu1).mono (by omega), hu1_props⟩
  obtain ⟨u1, eu1, hu1_cs, hu1A1, hu1A2, hu1A3⟩ := hres
  refine ⟨u1, ?_, hu1_cs, hu1A1, hu1A2, hu1A3⟩
  have hd_n : d ≤ n := wg.d_le
  have h1n : n ≤ n * n := Nat.le_mul_self n
  rw [t3Stage_eq]
  exact (eq0.seq (eq1.seq eu1)).mono (by linarith only [hd_n, h1n])

end CountingNWT

/-! ### 6. End-to-End Theorems (`theorem_counting_wordRAM`, `theorem_counting_naive_witness`) -/

/-- **Section 4 — Counting Weighted Triangles (`main.tex:501-525`) on the Standard Word RAM**:
Given any exact square 0-1 integer matrix-multiplication subroutine `mm : SquareIntMMCallee r`
satisfying Assumption 2 (`IsMMMonotone mm.time`), the compiled deterministic Word-RAM program
`CountingNWT.program mm` computes the exact unordered zero-weight triangle count
`zeroTriangleCount G wt` on every `n`-vertex graph (`1 ≤ n`) with integer weights `|wt v| ≤ W`
at logarithmic word width `w ≥ max 2 mm.widthCoeff * ⌈log₂ (4 n² + 12 n + 6 W + 12)⌉` in at
most `2000 * mm.time n` charged Word-RAM instructions. -/
theorem theorem_counting_wordRAM {r : ℕ} (mm : SquareIntMMCallee r)
    (hMM : IsMMMonotone mm.time) {n W w : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) ≤ w) :
    ∃ t : ℕ, t ≤ 2000 * mm.time n ∧
      Executes w (CountingNWT.program mm) (State.init (encodeNWT n G wt))
        (zeroTriangleCount G wt) t := by
  obtain ⟨hfit_big, hfit_mat, hfit_wt, hfit_cube, hw_mm⟩ :=
    CountingNWT.width_fits_all mm.widthCoeff hn hw
  obtain ⟨u0, B, d, wg, eu0, hBW, hBall, hcs0, h0A1, h0A2, h0A3, h0I⟩ :=
    CountingNWT.exec_prefix hn G wt hW hfit_big
  obtain ⟨u1, eu1, hcs1, h1A1, h1A2, h1A3, h1Mem⟩ :=
    CountingNWT.exec_t1Stage mm hMM hn G wt hBW hBall hfit_mat hfit_wt hfit_cube hw_mm u0.mem wg
      u0 hcs0 h0A1 h0A2 h0A3 h0I (fun _ _ => rfl)
  obtain ⟨u2, eu2, hcs2, h2A1, h2A2, h2A3, h2Mem⟩ :=
    CountingNWT.exec_t2Stage mm hMM hn G wt hBW hBall hfit_mat hfit_wt hfit_cube hw_mm u0.mem wg
      u1 hcs1 h1A1 h1A2 h1A3 h1Mem
  obtain ⟨u3, eu3, hcs3, h3A1, h3A2, h3A3⟩ :=
    CountingNWT.exec_t3Stage mm hMM hn G wt hBW hBall hfit_mat hfit_wt hfit_cube hw_mm u0.mem wg
      u2 hcs2 h2A1 h2A2 h2A3 h2Mem
  obtain ⟨y, ey, hyOut⟩ :=
    CountingNWT.exec_finOut G wt hfit_cube u3 hcs3.hr3 hcs3.hr2 hcs3.hr6 h3A1 h3A2 h3A3
  have hcode : ExecWithin w (CountingNWT.code mm) (Data.init (encodeNWT n G wt)) y
      ((52 * n * Nat.clog 2 n + 45 * n + 69) + (4 * mm.time n + 820 * (n * n) + 4) +
        (2 * mm.time n + 410 * (n * n) + 5) + (mm.time n + 160 * (n * n) + 45) + 5) := by
    unfold CountingNWT.code
    exact (eu0.seq (eu1.seq (execWithin_seq_assoc (eu2.seq (eu3.seq ey))))).mono (by omega)
  have hclog : Nat.clog 2 n ≤ n := CountingNWT.clog_two_le_self n
  have hsq : n * n ≤ mm.time n := by
    simpa only [sq] using mm.sq_le_time hMM hn
  have h1t : 1 ≤ mm.time n := mm.one_le_time hn
  have hle_nsq : n ≤ n * n := Nat.le_mul_self n
  have h1_nsq : 1 ≤ n * n := Nat.mul_le_mul hn hn
  have hnclog : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hclog
  obtain ⟨t, ht_le, hex⟩ := hcode
  have ht1 : t + 1 ≤ 2000 * mm.time n := by nlinarith
  refine ⟨t + 1, ht1, ?_⟩
  rw [← hyOut]
  exact hex.executes CountingNWT.rOut

/-- Concrete unconditional witness for **Section 4 — Counting Weighted Triangles**
(`theorem_counting_wordRAM`), instantiated with `naiveSquareIntMMCallee` on `K₇` with weights
`[0, 0, 0, 1, 1, -1, -2]` (simultaneously containing Type-1, Type-2, and Type-3 zero-weight
triangles). -/
theorem theorem_counting_naive_witness :
    let G : SimpleGraph (Fin 7) := ⊤
    let wt : Fin 7 → ℤ := ![0, 0, 0, 1, 1, -1, -2]
    0 < (zeroTriType1 G wt).card ∧
    0 < (zeroTriType2 G wt).card ∧
    0 < (zeroTriType3 G wt).card ∧
    ∃ t : ℕ, t ≤ 2000 * naiveSquareIntMMCallee.time 7 ∧
      Executes 24 (CountingNWT.program naiveSquareIntMMCallee) (State.init (encodeNWT 7 G wt))
        (zeroTriangleCount G wt) t := by
  intro G wt
  obtain ⟨h1, h2, h3, _⟩ := counting_nwt_witness
  refine ⟨h1, h2, h3, theorem_counting_wordRAM (W := 2) naiveSquareIntMMCallee
    naiveSquareIntMMCallee_isMMMonotone (by decide : 1 ≤ 7) G wt
    (fun v => by fin_cases v <;> decide) (by rw [naiveSquareIntMMCallee_widthCoeff]; decide)⟩

end Papers.arxiv_2605_08588
