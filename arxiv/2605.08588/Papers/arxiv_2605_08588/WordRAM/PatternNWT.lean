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

public import Papers.arxiv_2605_08588.WordRAM.PatternBuild
public import CslibFrontier.Computability.WordRAM.Compile

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Extension: Larger Subgraph Patterns (`PatternNWT`)

Assembles the full executable deterministic standard Word-RAM algorithm for **Section 4 — Larger
Subgraph Patterns** (`main.tex:527-532`) on top of `PatternBuild.lean`:

* **`PatternNWT.code mm`** and **`PatternNWT.program mm`**: iterates over all `n^{k % 3}`
  remainder tuples `fixed : Fin (k % 3) → Fin n`, filters valid `fixed` via `checkFixed`, builds
  the `3 m × 3 m` simple blowup graph (`m = n^{k / 3}`) and disjoint-interval weights
  `blowupWt` in `[0, workBlow)`, and invokes `(UnsignedNWT.code mm).rename unwtBank`.
* **`theorem_pattern_wordRAM`**: proves `Program.Answers (PatternNWT.program mm) w
  (encodePatternNWT n k G wt H) (HasZeroWeightSubgraph G wt H)
  (n ^ (k % 3) * (1200 * k * k * mm.time (n ^ (k / 3))))` under `IsMMMonotone mm.time` at
  logarithmic word width (`1 ≤ n`, `3 ≤ k`).
* **`theorem_pattern_naive_witness`**: unconditional non-vacuity witness using
  `naiveSquareMMCallee` at `k = 4, n = 4` (`K₄` positive and negative instances).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace PatternNWT

/-! ### 1. Blowup Execution & Top-Level Loop (`PatternNWT.code`, `PatternNWT.program`) -/

private def prepUNWT {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rThree * rM;
  ⟪.op (.copy (unwtBank UnsignedNWT.rN) rTmp)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rAdj) rAdjBlow)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWt) rWtBlow)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rTarget) rTarget)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWork) rWorkBlow)⟫ ]

private def updateOutFromUNWT {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rVal (unwtBank UnsignedNWT.rOut))⟫;
  if rZero < rVal then [ rOut ← rOne ] else [ rAddr ← rAddr ] ]

private def runBlowupUNWT {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪buildAllOkWt⟫;
  ⟪buildAdjBlow⟫;
  ⟪prepUNWT⟫;
  ⟪(UnsignedNWT.code mm).rename unwtBank⟫;
  ⟪updateOutFromUNWT⟫ ]

private def iterBody {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  rCur ← rFixIdx;
  ⟪decodeTup rFixBuf rRem⟫;
  ⟪checkFixed⟫;
  if rValid = rOne then [ ⟪runBlowupUNWT mm⟫ ] else [ rAddr ← rAddr ];
  rFixIdx ← rFixIdx + rOne ]

/-- Full structured Word-RAM solver for **Section 4 — Larger Subgraph Patterns**
(`main.tex:527-532`). -/
def code {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪parseAndShift⟫;
  rFixIdx ← #0;
  while rFixIdx < rNRem do [ ⟪iterBody mm⟫ ] ]

/-- Compiled flat Word-RAM program for **Section 4 — Larger Subgraph Patterns**. -/
def program {r : ℕ} (mm : SquareMMCallee r) : Program .standard (totalRegs r) :=
  (code mm).program rOut

/-! ### 2. Execution Certificates -/

private theorem exec_prepUNWT {r w n k B : ℕ} (s : Data (totalRegs r)) (hFix : FixedRegs n k B s)
    (hfit_m : Fits w (3 * n ^ (k / 3))) :
    let m := n ^ (k / 3); let okBase := 3 + 2 * n + n * n + k * k + 2 * k
    let adjBase := okBase + 3 * m; let wtBlowBase := adjBase + 9 * (m * m)
    let workBlowBase := wtBlowBase + 3 * m
    ∃ t : Data (totalRegs r), ExecWithin w prepUNWT s t 6 ∧
      (∀ j : Fin (totalRegs r), j.val < callerRegs → j ≠ rTmp → t.regs j = s.regs j) ∧
      t.regs (unwtBank UnsignedNWT.rN) = 3 * m ∧
      t.regs (unwtBank UnsignedNWT.rAdj) = adjBase ∧
      t.regs (unwtBank UnsignedNWT.rWt) = wtBlowBase ∧
      t.regs (unwtBank UnsignedNWT.rTarget) = k * B + 20 * (2 * k * B + 1) ∧
      t.regs (unwtBank UnsignedNWT.rWork) = workBlowBase ∧
      t.mem = s.mem := by
  refine WP.exists_execWithin ?_; unfold prepUNWT
  wram_exec [hFix.hr3, hFix.hrM, hFix.hrAdjBlow, hFix.hrWtBlow, hFix.hrTarget, hFix.hrWorkBlow,
    hfit_m]
  have hne : ∀ (a : Fin (UnsignedNWT.totalRegs (r + 16))) (j : Fin (totalRegs r)),
      j.val < callerRegs → j ≠ unwtBank a := fun a j hj => (caller_ne_unwtBank j hj a).symm
  have hne_u : ∀ a b : Fin (UnsignedNWT.totalRegs (r + 16)),
      unwtBank (r := r) a = unwtBank (r := r) b ↔ a.val = b.val :=
    fun _ _ => unwtBank_injective.eq_iff.trans Fin.ext_iff
  have htmp_ne : ∀ a : Fin (UnsignedNWT.totalRegs (r + 16)),
      (unwtBank (r := r) a = rTmp) ↔ False := fun a => iff_false_intro
    (caller_ne_unwtBank rTmp (by change (39 : ℕ) < callerRegs; rw [callerRegs_eq]; omega) a)
  simp only [Data.set_regs, Function.update_apply, hne_u, htmp_ne]
  refine ⟨fun j hj hjTmp => ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [hne _ j hj, hjTmp]
  · simp
  · simp [hFix.hrAdjBlow]
  · have hm1 := Nat.mod_le 1 (UnsignedNWT.totalRegs (r + 16))
    simp only [hFix.hrWtBlow, Nat.reduceEqDiff, ↓reduceIte, Fin.mk_one, Fin.mk.injEq,
      Fin.coe_ofNat_eq_mod, Fin.zero_eta, Nat.zero_mod, add_zero, OfNat.ofNat_eq_ofNat]
    rw [callerRegs_eq]; split_ifs <;> omega
  · have hm1 := Nat.mod_le 1 (UnsignedNWT.totalRegs (r + 16))
    simp only [hFix.hrTarget, Nat.reduceEqDiff, ↓reduceIte, Fin.mk.injEq, Nat.right_eq_add,
      OfNat.ofNat_ne_zero, Fin.mk_one, Fin.coe_ofNat_eq_mod, Fin.zero_eta, Nat.zero_mod,
      add_zero, OfNat.ofNat_eq_ofNat]
    rw [callerRegs_eq]; split_ifs <;> omega
  · simp only [hFix.hrWorkBlow, ↓reduceIte, Fin.mk.injEq, Nat.right_eq_add, OfNat.ofNat_ne_zero,
      Fin.mk_one, Fin.coe_ofNat_eq_mod, Fin.zero_eta, Nat.zero_mod, add_zero,
      OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff]
    rw [callerRegs_eq]; split_ifs <;> omega

private theorem exec_updateOutFromUNWT {r w n k B : ℕ} (s : Data (totalRegs r))
    (hFix : FixedRegs n k B s) (hOut : s.regs rOut ≤ 1)
    (hUnwtOut : s.regs (unwtBank UnsignedNWT.rOut) ≤ 1) :
    ∃ t : Data (totalRegs r), ExecWithin w updateOutFromUNWT s t 4 ∧
      FixedRegs n k B t ∧ t.regs rFixIdx = s.regs rFixIdx ∧ t.mem = s.mem ∧
      t.regs rOut ≤ 1 ∧
      (t.regs rOut = 1 ↔ s.regs rOut = 1 ∨ s.regs (unwtBank UnsignedNWT.rOut) = 1) := by
  unfold updateOutFromUNWT
  have hFixOut : rFixIdx (r := r) ≠ rOut := by intro h; apply_fun Fin.val at h; simp at h
  have hFixVal : rFixIdx (r := r) ≠ rVal := by intro h; apply_fun Fin.val at h; simp at h
  have hFixAddr : rFixIdx (r := r) ≠ rAddr := by intro h; apply_fun Fin.val at h; simp at h
  by_cases hu : s.regs (unwtBank UnsignedNWT.rOut) = 1
  · refine WP.exists_execWithin ?_
    wram_exec [hFix.hr0, hFix.hr1, hu]
    refine ⟨hFix.of_agree fun j hj => by
      simp only [Data.set_regs,
        Function.update_of_ne (by intro h; subst h; simp at hj : j ≠ rVal),
        Function.update_of_ne (by intro h; subst h; simp at hj : j ≠ rOut)], ?_, rfl, ?_, ?_⟩
    · simp only [Data.set_regs, Function.update_of_ne hFixOut, Function.update_of_ne hFixVal]
    · wram_simp [hFix.hr1]
    · wram_simp [hFix.hr1, hu]; simp
  · have hu0 : s.regs (unwtBank UnsignedNWT.rOut) = 0 := by omega
    refine WP.exists_execWithin ?_
    wram_exec [hFix.hr0, hFix.hr1, hu0]
    refine ⟨hFix.of_agree fun j hj => by
      simp only [Data.set_regs,
        Function.update_of_ne (by intro h; subst h; simp at hj : j ≠ rVal),
        Function.update_of_ne (by intro h; subst h; simp at hj : j ≠ rAddr)], ?_, rfl, ?_, ?_⟩
    · simp only [Data.set_regs, Function.update_of_ne hFixAddr, Function.update_of_ne hFixVal]
    · wram_simp [hOut]
    · wram_simp [hu0]; simp

private theorem exec_runBlowupUNWT {r w n k B W : ℕ} (mm : SquareMMCallee r)
    (hMM : IsMMMonotone mm.time) (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (H : SimpleGraph (Fin k))
    (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B) (fixed : Fin (k % 3) → Fin n)
    (u : Data (totalRegs r)) (hFix : FixedRegs n k B u) (huOut : u.regs rOut ≤ 1)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 30 * n ^ (k / 3) +
      36 * (n ^ (k / 3) * n ^ (k / 3)) + 5))
    (hfit_wt : Fits w (102 * k * W + 52))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (3 + 2 * n + n * n + k * k + 2 * k +
      30 * n ^ (k / 3) + 36 * (n ^ (k / 3) * n ^ (k / 3)) + 5) ≤ w)
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v)
    (hmFix : ∀ j : Fin (k % 3), u.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val) :
    let m := n ^ (k / 3)
    ∃ v : Data (totalRegs r),
      ExecWithin w (runBlowupUNWT mm) u v
        (92 * (k * k) * m + 42 * (k * k) * (m * m) + 36 * mm.time m + 7650 * (m * m) + 10) ∧
      FixedRegs n k B v ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      (∀ a < 3 + 2 * n + n * n + k * k + k, v.mem a = u.mem a) ∧
      v.regs rOut ≤ 1 ∧
      (v.regs rOut = 1 ↔ u.regs rOut = 1 ∨
        (patternBlowupTripartite G H fixed).HasZeroTriangle
          (fun fA => (∑ i : Fin (k / 3), wt (fA i)) + ∑ r : Fin (k % 3), wt (fixed r))
          (fun fB => ∑ i : Fin (k / 3), wt (fB i))
          (fun fC => ∑ i : Fin (k / 3), wt (fC i))) := by
  let m := n ^ (k / 3)
  let okBase := 3 + 2 * n + n * n + k * k + 2 * k
  let adjBase := okBase + 3 * m
  let wtBlowBase := adjBase + 9 * (m * m)
  let workBlowBase := wtBlowBase + 3 * m
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ hn
  have hfit_ok : Fits w (okBase + 6 * m + 9 * (m * m) + 2) :=
    hfit_mem.of_le (by dsimp only [okBase, m]; omega)
  obtain ⟨u1, e1, hFix1, hu1Out, hu1FI, hu1Mem, hm1Ok, hm1Wt⟩ :=
    exec_buildAllOkWt hn hk G wt H hBW hBall fixed u hFix hfit_ok hfit_wt hmAdjG hmAdjH hmWt hmFix
  have hu1AdjG : ∀ a b : Fin n, u1.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0 := fun a b => by
    rw [hu1Mem _ (by nlinarith only [a.isLt, b.isLt])]; exact hmAdjG a b
  have hu1AdjH : ∀ a b : Fin k, u1.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0 := fun a b => by
    rw [hu1Mem _ (by nlinarith only [a.isLt, b.isLt])]; exact hmAdjH a b
  obtain ⟨u2, e2, hFix2, hu2Out, hu2FI, hu2Mem, hm2Wt, hm2Adj⟩ :=
    exec_buildAdjBlow hn hk G H fixed u1 hFix1 hfit_ok hu1AdjG hu1AdjH hm1Ok
  have hfit_3m : Fits w (3 * m) := hfit_mem.of_le (by dsimp only [m]; omega)
  obtain ⟨u3, e3, hu3Reg, hu3N, hu3Adj, hu3Wt, hu3T, hu3Work, hu3Mem⟩ :=
    exec_prepUNWT u2 hFix2 hfit_3m
  have hFix3 : FixedRegs n k B u3 :=
    hFix2.of_agree fun j hj => hu3Reg j (by rw [callerRegs_eq]; omega)
      (by intro h; subst h; simp at hj)
  have hrOut_lt : (rOut (r := r)).val < callerRegs := by rw [callerRegs_eq]; simp
  have hrOut_ne : (rOut (r := r)) ≠ rTmp := by intro h; apply_fun Fin.val at h; simp at h
  have hrFI_lt : (rFixIdx (r := r)).val < callerRegs := by rw [callerRegs_eq]; simp
  have hrFI_ne : (rFixIdx (r := r)) ≠ rTmp := by intro h; apply_fun Fin.val at h; simp at h
  have hu3Out : u3.regs rOut = u.regs rOut := by
    rw [hu3Reg rOut hrOut_lt hrOut_ne, hu2Out, hu1Out]
  have hu3FI : u3.regs rFixIdx = u.regs rFixIdx := by
    rw [hu3Reg rFixIdx hrFI_lt hrFI_ne, hu2FI, hu1FI]
  have hm3Adj : ∀ a b : Fin (3 * m), u3.mem (adjBase + a.val * (3 * m) + b.val) =
      let _ := Classical.decRel (blowupSimpleGraph hn G H fixed).Adj
      if (blowupSimpleGraph hn G H fixed).Adj a b then 1 else 0 := fun a b => by
    rw [hu3Mem]; exact hm2Adj a b
  have hm3Wt : ∀ a : Fin (3 * m), u3.mem (wtBlowBase + a.val) =
      blowupWt hn (shiftedWeight wt B) B fixed a := fun a => by
    rw [hu3Mem, hm2Wt a]; exact hm1Wt a
  have h3m_sq : (3 * m) * (3 * m) = 9 * (m * m) := by ring
  have hadj_lt : adjBase + (3 * m) * (3 * m) ≤ workBlowBase := by
    rw [h3m_sq]; dsimp only [adjBase, wtBlowBase, workBlowBase]; omega
  have hwt_lt : wtBlowBase + 3 * m ≤ workBlowBase := by
    dsimp only [wtBlowBase, workBlowBase]; omega
  have hfit_unwt_mem :
      Fits w (workBlowBase + 7 * (3 * m) + 3 * ((3 * m) * (3 * m)) + (3 * m) + 2) :=
    hfit_mem.of_le (by
      rw [h3m_sq]; dsimp only [workBlowBase, wtBlowBase, adjBase, okBase, m]; omega)
  have hfit_unwt_wt : Fits w (3 * (17 * (2 * k * W + 1)) + 1) :=
    hfit_wt.of_le (by have h_eq : 3 * (17 * (2 * k * W + 1)) + 1 = 102 * k * W + 52 := by ring
                      rw [h_eq])
  have hw_unwt : mm.widthCoeff *
      Nat.clog 2 (workBlowBase + 7 * (3 * m) + 3 * ((3 * m) * (3 * m)) + (3 * m) + 2) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by
      rw [h3m_sq]; dsimp only [workBlowBase, wtBlowBase, adjBase, okBase, m]; omega))).trans hw_mm
  have hm3_pos : 1 ≤ 3 * m := by omega
  have hwt_bound : ∀ a : Fin (3 * m),
      blowupWt hn (shiftedWeight wt B) B fixed a ≤ 17 * (2 * k * W + 1) := fun a =>
    (blowupWt_le hn hk (shiftedWeight_le hBall) fixed a).trans (by gcongr)
  obtain ⟨yU, d, wg, eyU, _, _, _, _, _, hyUOutLe, hyUOutIff, _, hyUMem⟩ :=
    UnsignedNWT.exec_unconditional mm (u3.comap unwtBank) (blowupSimpleGraph hn G H fixed)
      (blowupWt hn (shiftedWeight wt B) B fixed) hm3_pos hadj_lt hwt_lt hwt_bound
      hfit_unwt_mem hfit_unwt_wt hw_unwt hu3N hu3Adj hu3Wt hu3T hu3Work hm3Adj hm3Wt
  obtain ⟨u4, e4, hu4_comap, hu4_frame⟩ :=
    ExecWithin.rename_post (Q := fun b => b = yU) unwtBank_injective ⟨yU, eyU, rfl⟩
  have hFix4 : FixedRegs n k B u4 :=
    hFix3.of_agree fun j hj => hu4_frame j (caller_ne_unwtBank j (by rw [callerRegs_eq]; omega))
  have hu4Out : u4.regs rOut = u.regs rOut := by
    rw [hu4_frame rOut (caller_ne_unwtBank rOut hrOut_lt), hu3Out]
  have hu4FI : u4.regs rFixIdx = u.regs rFixIdx := by
    rw [hu4_frame rFixIdx (caller_ne_unwtBank rFixIdx hrFI_lt), hu3FI]
  have hu4UOut : u4.regs (unwtBank UnsignedNWT.rOut) = yU.regs UnsignedNWT.rOut :=
    congrArg (fun b => b.regs UnsignedNWT.rOut) hu4_comap
  have hmem4 : ∀ a < 3 + 2 * n + n * n + k * k + k, u4.mem a = u.mem a := fun a ha => by
    have h1 : u4.mem a = yU.mem a := congrArg (fun b => b.mem a) hu4_comap
    have h2 : a < workBlowBase := by dsimp only [workBlowBase, wtBlowBase, adjBase, okBase]; omega
    rw [h1, hyUMem a h2]; change u3.mem a = _; rw [hu3Mem, hu2Mem a ha, hu1Mem a ha]
  have hfreq_le : ∀ i (hi : i < d), wg.freq[i]'(by rw [wg.freq_len]; exact hi) ≤ m := fun i hi => by
    rw [wg.freq_eq_weightFreq i hi]
    exact weightFreq_blowup_le hn hk (shiftedWeight_le hBall) fixed _
  have hsum_mm := sum_div_mm_blowup_le mm hMM hm_pos wg hfreq_le
  have htime_u4 : 4 * ((Finset.range d).sum fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
        ((3 * m) / f) * mm.time f
      else 0) + 850 * ((3 * m) * (3 * m)) ≤ 36 * mm.time m + 7650 * (m * m) := by
    rw [h3m_sq]; linarith only [hsum_mm]
  obtain ⟨u5, e5, hFix5, hu5FI, hu5Mem, hu5OutLe, hu5OutIff⟩ :=
    exec_updateOutFromUNWT u4 hFix4 (hu4Out ▸ huOut) (hu4UOut ▸ hyUOutLe)
  have hfull : ExecWithin w (runBlowupUNWT mm) u u5
      (92 * (k * k) * m + 42 * (k * k) * (m * m) + 36 * mm.time m + 7650 * (m * m) + 10) := by
    unfold runBlowupUNWT
    exact (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by dsimp only [m] at htime_u4 ⊢; omega)
  refine ⟨u5, hfull, hFix5, hu5FI.trans hu4FI, fun a ha => (hu5Mem ▸ hmem4 a ha), hu5OutLe, ?_⟩
  rw [hu5OutIff, hu4Out, hu4UOut, hyUOutIff, hasTargetTriangle_blowup_iff hn G wt B hBall H fixed]

private theorem exec_iterBody {r w n k B W : ℕ} (mm : SquareMMCallee r)
    (hMM : IsMMMonotone mm.time) (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (H : SimpleGraph (Fin k))
    (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B) (fixIdx : ℕ) (hfix_lt : fixIdx < n ^ (k % 3))
    (u : Data (totalRegs r)) (hFix : FixedRegs n k B u) (huFI : u.regs rFixIdx = fixIdx)
    (huOut : u.regs rOut ≤ 1)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 30 * n ^ (k / 3) +
      36 * (n ^ (k / 3) * n ^ (k / 3)) + 5))
    (hfit_nrem : Fits w (n ^ (k % 3) + 2))
    (hfit_wt : Fits w (102 * k * W + 52))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (3 + 2 * n + n * n + k * k + 2 * k +
      30 * n ^ (k / 3) + 36 * (n ^ (k / 3) * n ^ (k / 3)) + 5) ≤ w)
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v) :
    let m := n ^ (k / 3)
    let fixed := decodeTuple n (k % 3) hn fixIdx
    ∃ v : Data (totalRegs r),
      ExecWithin w (iterBody mm) u v
        (92 * (k * k) * m + 42 * (k * k) * (m * m) + 36 * mm.time m + 7650 * (m * m) + 70) ∧
      FixedRegs n k B v ∧ v.regs rFixIdx = fixIdx + 1 ∧
      (∀ a < 3 + 2 * n + n * n + k * k, v.mem a = u.mem a) ∧
      v.regs rOut ≤ 1 ∧
      (v.regs rOut = 1 ↔ u.regs rOut = 1 ∨
        (Function.Injective fixed ∧
         (∀ i j : Fin (k % 3), H.Adj (patternIdxR i) (patternIdxR j) →
           G.Adj (fixed i) (fixed j)) ∧
         (patternBlowupTripartite G H fixed).HasZeroTriangle
           (fun fA => (∑ i : Fin (k / 3), wt (fA i)) + ∑ r : Fin (k % 3), wt (fixed r))
           (fun fB => ∑ i : Fin (k / 3), wt (fB i))
           (fun fC => ∑ i : Fin (k / 3), wt (fC i)))) := by
  let fixed := decodeTuple n (k % 3) hn fixIdx
  have hcur : ∃ q0, ExecWithin w (.op (.copy rCur rFixIdx) : Code .standard (totalRegs r)) u q0 1 ∧
      FixedRegs n k B q0 ∧ q0.regs rCur = fixIdx ∧ q0.regs rFixIdx = fixIdx ∧
      q0.regs rOut = u.regs rOut ∧ q0.mem = u.mem := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨hFix.of_agree fun j hj => by wram_simp [(by intro h; subst h; simp at hj : j ≠ rCur)],
      by wram_simp [huFI], by wram_simp [huFI], by wram_simp, rfl⟩
  obtain ⟨q0, e0, hFix0, hq0Cur, hq0FI, hq0Out, hq0Mem⟩ := hcur
  have hfit_idx : Fits w (fixIdx + 1) := hfit_nrem.of_le (by omega)
  have hfit_fix : Fits w (3 + 2 * n + n * n + k * k + k % 3 + 1) :=
    hfit_mem.of_le (by omega)
  obtain ⟨q1, e1, hFix1, hq1Out, hq1FI, _, hq1MemPres, hm1Fix⟩ :=
    exec_decodeTup hn rFixBuf rRem q0
      (by change (13 : ℕ) ≤ 24; omega)
      (by change (6 : ℕ) ≤ 24; omega)
      hFix0.hrFixBuf hFix0.hrRem hq0Cur hFix0 hfit_idx hfit_fix
  have hq1AdjG : ∀ a b : Fin n, q1.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0 := fun a b => by
    rw [hq1MemPres _ (Or.inl (by nlinarith only [a.isLt, b.isLt])), hq0Mem]; exact hmAdjG a b
  have hq1AdjH : ∀ a b : Fin k, q1.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0 := fun a b => by
    rw [hq1MemPres _ (Or.inl (by nlinarith only [a.isLt, b.isLt])), hq0Mem]; exact hmAdjH a b
  have hq1Wt : ∀ v : Fin n, q1.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v :=
    fun v => by rw [hq1MemPres _ (Or.inl (by omega)), hq0Mem]; exact hmWt v
  obtain ⟨q2, e2, hFix2, hq2Out, hq2FI, hq2Mem, hq2ValLe, hq2ValIff⟩ :=
    exec_checkFixed G H fixed q1 hFix1 (hfit_mem.of_le (by omega)) hq1AdjG hq1AdjH hm1Fix
  have hq2AdjG : ∀ a b : Fin n, q2.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0 := fun a b => by
    rw [hq2Mem]; exact hq1AdjG a b
  have hq2AdjH : ∀ a b : Fin k, q2.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0 := fun a b => by
    rw [hq2Mem]; exact hq1AdjH a b
  have hq2Wt : ∀ v : Fin n, q2.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v :=
    fun v => by rw [hq2Mem]; exact hq1Wt v
  have hq2Fix : ∀ j : Fin (k % 3),
      q2.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val := fun j => by
    rw [hq2Mem]; exact hm1Fix j
  have hbr : ∃ q3 : Data (totalRegs r),
      ExecWithin w (.branch (.eq rValid rOne) (runBlowupUNWT mm) (.op (.copy rAddr rAddr))) q2 q3
        (92 * (k * k) * n ^ (k / 3) + 42 * (k * k) * (n ^ (k / 3) * n ^ (k / 3)) +
          36 * mm.time (n ^ (k / 3)) + 7650 * (n ^ (k / 3) * n ^ (k / 3)) + 12) ∧
      FixedRegs n k B q3 ∧ q3.regs rFixIdx = fixIdx ∧
      (∀ a < 3 + 2 * n + n * n + k * k, q3.mem a = u.mem a) ∧
      q3.regs rOut ≤ 1 ∧
      (q3.regs rOut = 1 ↔ u.regs rOut = 1 ∨
        (Function.Injective fixed ∧
         (∀ i j : Fin (k % 3), H.Adj (patternIdxR i) (patternIdxR j) →
           G.Adj (fixed i) (fixed j)) ∧
         (patternBlowupTripartite G H fixed).HasZeroTriangle
           (fun fA => (∑ i : Fin (k / 3), wt (fA i)) + ∑ r : Fin (k % 3), wt (fixed r))
           (fun fB => ∑ i : Fin (k / 3), wt (fB i))
           (fun fC => ∑ i : Fin (k / 3), wt (fC i)))) := by
    by_cases hv1 : q2.regs rValid = 1
    · have hcond : (Cond.eq rValid rOne).Holds q2 := by rw [Cond.holds_eq, hv1, hFix2.hr1]
      have hV_props := hq2ValIff.mp hv1
      obtain ⟨q3, e3, hFix3, hq3FI, hq3Mem, hq3OutLe, hq3OutIff⟩ :=
        exec_runBlowupUNWT mm hMM hn hk G wt H hBW hBall fixed q2 hFix2
          (hq2Out ▸ hq1Out ▸ hq0Out ▸ huOut) hfit_mem hfit_wt hw_mm hq2AdjG hq2AdjH hq2Wt hq2Fix
      refine ⟨q3, (ExecWithin.branch_pos (neg := .op (.copy rAddr rAddr)) hcond e3).mono (by omega),
        hFix3, hq3FI.trans (hq2FI.trans (hq1FI.trans hq0FI)), fun a ha => by
          rw [hq3Mem a (by omega), hq2Mem, hq1MemPres a (Or.inl ha), hq0Mem],
        hq3OutLe, ?_⟩
      rw [hq3OutIff, hq2Out, hq1Out, hq0Out]
      exact ⟨fun h => h.imp id fun hT => ⟨hV_props.1, hV_props.2, hT⟩,
        fun h => h.imp id fun hT => hT.2.2⟩
    · have hv0 : q2.regs rValid = 0 := by omega
      have hcond : ¬(Cond.eq rValid rOne).Holds q2 := by
        rw [Cond.holds_eq, hv0, hFix2.hr1]; decide
      have hno : ∃ q3, ExecWithin w
          (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) q2 q3 1 ∧
          FixedRegs n k B q3 ∧ q3.regs rFixIdx = fixIdx ∧ q3.mem = q2.mem ∧
          q3.regs rOut = u.regs rOut := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨hFix2.of_agree fun j hj => by
            wram_simp [(by intro h; subst h; simp at hj : j ≠ rAddr)],
          by wram_simp [hq2FI, hq1FI, hq0FI], rfl, by wram_simp [hq2Out, hq1Out, hq0Out]⟩
      obtain ⟨q3, e3, hFix3, hq3FI, hq3Mem, hq3Out⟩ := hno
      refine ⟨q3, (ExecWithin.branch_neg (pos := runBlowupUNWT mm) hcond e3).mono (by omega),
        hFix3, hq3FI, fun a ha => by
          rw [hq3Mem, hq2Mem, hq1MemPres a (Or.inl ha), hq0Mem],
        hq3Out ▸ huOut, ?_⟩
      rw [hq3Out]
      refine ⟨fun h => Or.inl h, fun h => ?_⟩
      rcases h with h | ⟨hinj, hadj, _⟩
      · exact h
      · exact absurd (hq2ValIff.mpr ⟨hinj, hadj⟩) hv1
  obtain ⟨q3, e3, hFix3, hq3FI, hq3Mem, hq3OutLe, hq3OutIff⟩ := hbr
  have hstep : ∃ v, ExecWithin w (.op (.bin .add rFixIdx rFixIdx rOne) :
      Code .standard (totalRegs r)) q3 v 1 ∧
      FixedRegs n k B v ∧ v.regs rFixIdx = fixIdx + 1 ∧
      v.regs rOut = q3.regs rOut ∧ v.mem = q3.mem := by
    refine WP.exists_execWithin ?_; wram_exec [hq3FI, hFix3.hr1, hfit_idx]
    exact ⟨hFix3.of_agree fun j hj => by
        wram_simp [(by intro h; subst h; simp at hj : j ≠ rFixIdx)],
      by wram_simp [hq3FI, hFix3.hr1], by wram_simp, rfl⟩
  obtain ⟨v, e4, hFix4, hvFI, hvOut, hvMem⟩ := hstep
  have hbody : ExecWithin w (iterBody mm) u v
      (92 * (k * k) * n ^ (k / 3) + 42 * (k * k) * (n ^ (k / 3) * n ^ (k / 3)) +
        36 * mm.time (n ^ (k / 3)) + 7650 * (n ^ (k / 3) * n ^ (k / 3)) + 70) := by
    unfold iterBody
    have hrem_le : 9 * (k % 3) + 3 ≤ 21 := by have : k % 3 < 3 := Nat.mod_lt k (by decide); omega
    exact (e0.seq (e1.seq (e2.seq (e3.seq e4)))).mono (by omega)
  exact ⟨v, hbody, hFix4, hvFI, fun a ha => by rw [hvMem, hq3Mem a ha],
    hvOut ▸ hq3OutLe, by rw [hvOut, hq3OutIff]⟩

end PatternNWT

/-! ### 3. Main Theorem (`theorem_pattern_wordRAM`) and Unconditional Witness -/

/-- **Section 4 — Larger Subgraph Patterns (`main.tex:527-532`) on the Standard Word RAM**:
Given any `k`-vertex pattern `H` (`3 ≤ k`) and any `n`-vertex host graph `(G, wt)` (`1 ≤ n`,
`|wt v| ≤ W`) together with a square Boolean matrix-multiplication subroutine
`mm : SquareMMCallee r` satisfying Assumption 2 (`IsMMMonotone mm.time`), the compiled
deterministic Word-RAM program `PatternNWT.program mm` decides `HasZeroWeightSubgraph G wt H` at
logarithmic word width `O(k log n + log W)` in
`n ^ (k % 3) * (1200 * k * k * mm.time (n ^ (k / 3)))` (`O(n^{k mod 3} · MM(n^{⌊k/3⌋}))`)
charged Word-RAM instructions. -/
theorem theorem_pattern_wordRAM {r : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    {n k W w : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (H : SimpleGraph (Fin k))
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 2 * (k * k) +
      40 * (n ^ (k / 3) * n ^ (k / 3)) + 36 * n ^ (k / 3) + n ^ (k % 3) +
      102 * k * W + 60) ≤ w) :
    Program.Answers (PatternNWT.program mm) w (encodePatternNWT n k G wt H)
      (HasZeroWeightSubgraph G wt H)
      (n ^ (k % 3) * (1200 * k * k * mm.time (n ^ (k / 3)))) := by
  let m := n ^ (k / 3)
  let nRem := n ^ (k % 3)
  let Bmax := 4 * (n * n) + 2 * (k * k) + 40 * (m * m) + 36 * m + nRem + 102 * k * W + 60
  have h2le : 2 * Nat.clog 2 Bmax ≤ w :=
    (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hw
  have hB2 : 2 ≤ Bmax := by dsimp only [Bmax]; omega
  have hfit_big : Fits w Bmax :=
    fits_of_two_mul_clog_le h2le (Nat.lt_mul_self_iff.mpr (by omega))
  have h2n : 2 * n ≤ 3 * (n * n) := by nlinarith only [hn]
  have h2k : 2 * k ≤ k * k := by nlinarith only [hk]
  have hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 30 * m + 36 * (m * m) + 5) :=
    hfit_big.of_le (by dsimp only [Bmax]; omega)
  have hfit_parse : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * m + 9 * (m * m) + 2) :=
    hfit_big.of_le (by dsimp only [Bmax]; omega)
  have hfit_nrem : Fits w (nRem + 2) := hfit_big.of_le (by dsimp only [Bmax]; omega)
  have hfit_wt : Fits w (102 * k * W + 52) := hfit_big.of_le (by dsimp only [Bmax]; omega)
  have hw_mm : mm.widthCoeff * Nat.clog 2 (3 + 2 * n + n * n + k * k + 2 * k +
      30 * m + 36 * (m * m) + 5) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by dsimp only [m]; omega))).trans
      ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hw)
  have h41_le : 41 * k * W + 25 ≤ 102 * k * W + 52 := by nlinarith only
  obtain ⟨y0, B, e0, hBW, hBall, hFix0, hy0Out, hmAdjG, hmAdjH, hmWt⟩ :=
    PatternNWT.exec_parseAndShift hn hk G wt H hW hfit_parse (hfit_wt.of_le h41_le)
  have hinit : ∃ y1 : Data (PatternNWT.totalRegs r),
      ExecWithin w (.op (.const PatternNWT.rFixIdx 0) :
        Code .standard (PatternNWT.totalRegs r)) y0 y1 1 ∧
      PatternNWT.FixedRegs n k B y1 ∧ y1.regs PatternNWT.rFixIdx = 0 ∧
      y1.regs PatternNWT.rOut = 0 ∧ y1.mem = y0.mem := by
    have hfit_0 : Fits w 0 := hfit_nrem.of_le (Nat.zero_le _)
    refine WP.exists_execWithin ?_; wram_exec [hfit_0]
    exact ⟨hFix0.of_agree fun j hj => by
      wram_simp [(by intro h; subst h; simp at hj : j ≠ PatternNWT.rFixIdx)],
      by wram_simp, by wram_simp [hy0Out], rfl⟩
  obtain ⟨y1, e1, hFix1, hy1FI, hy1Out, hy1Mem⟩ := hinit
  let stepT : ℕ := 92 * (k * k) * m + 42 * (k * k) * (m * m) + 36 * mm.time m +
    7650 * (m * m) + 70
  let P (_ : ℕ) (u : Data (PatternNWT.totalRegs r)) : Prop :=
    PatternNWT.FixedRegs n k B u ∧
    u.regs PatternNWT.rFixIdx ≤ nRem ∧
    (∀ a < 3 + 2 * n + n * n + k * k, u.mem a = y0.mem a) ∧
    u.regs PatternNWT.rOut ≤ 1 ∧
    (u.regs PatternNWT.rOut = 1 ↔
      ∃ (j : ℕ), j < u.regs PatternNWT.rFixIdx ∧
        let fixed := decodeTuple n (k % 3) hn j
        Function.Injective fixed ∧
        (∀ a b : Fin (k % 3), H.Adj (patternIdxR a) (patternIdxR b) →
          G.Adj (fixed a) (fixed b)) ∧
        (patternBlowupTripartite G H fixed).HasZeroTriangle
          (fun fA => (∑ i : Fin (k / 3), wt (fA i)) + ∑ r : Fin (k % 3), wt (fixed r))
          (fun fB => ∑ i : Fin (k / 3), wt (fB i))
          (fun fC => ∑ i : Fin (k / 3), wt (fC i)))
  have hP0 : P 0 y1 :=
    ⟨hFix1, by rw [hy1FI]; exact Nat.zero_le nRem, fun a _ => by rw [hy1Mem],
      by rw [hy1Out]; decide,
      ⟨fun h => by rw [hy1Out] at h; omega, fun ⟨j, hj, _⟩ => by rw [hy1FI] at hj; omega⟩⟩
  have hstep : ∀ u, P (u.regs PatternNWT.rFixIdx) u → u.regs PatternNWT.rFixIdx < nRem →
      ∃ v, ExecWithin w (PatternNWT.iterBody mm) u v stepT ∧
        P (u.regs PatternNWT.rFixIdx + 1) v ∧
        v.regs PatternNWT.rFixIdx = u.regs PatternNWT.rFixIdx + 1 := by
    intro u ⟨hFixU, hleU, hmPresU, huOutLe, huOutIff⟩ hltU
    have hmUAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0 := fun a b => by
      rw [hmPresU _ (by nlinarith only [a.isLt, b.isLt])]; exact hmAdjG a b
    have hmUAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
        let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0 := fun a b => by
      rw [hmPresU _ (by nlinarith only [a.isLt, b.isLt])]; exact hmAdjH a b
    have hmUWt : ∀ v : Fin n, u.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v :=
      fun v => by rw [hmPresU _ (by omega)]; exact hmWt v
    obtain ⟨v, ev, hFixV, hvFI, hvMem, hvOutLe, hvOutIff⟩ :=
      PatternNWT.exec_iterBody mm hMM hn hk G wt H hBW hBall (u.regs PatternNWT.rFixIdx) hltU
        u hFixU rfl huOutLe hfit_mem hfit_nrem hfit_wt hw_mm hmUAdjG hmUAdjH hmUWt
    refine ⟨v, ev, ⟨hFixV, by rw [hvFI]; exact hltU, fun a ha => (hvMem a ha).trans (hmPresU a ha),
      hvOutLe, ?_⟩, hvFI⟩
    rw [hvOutIff, huOutIff, hvFI]
    constructor
    · rintro (⟨j, hj, hJ⟩ | hCur)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hJ⟩
      · exact ⟨u.regs PatternNWT.rFixIdx, Nat.lt_succ_self _, hCur⟩
    · rintro ⟨j, hj, hJ⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
      · exact Or.inl ⟨j, hj_lt, hJ⟩
      · exact Or.inr hJ
  obtain ⟨yEnd, eLoop, ⟨_, _, _, hyEndOutLe, hyEndOutIff⟩, hyEndEq⟩ :=
    ExecWithin.loop_count P (fun _ h => h.1.hrNRem) hstep (by rw [hy1FI]; exact Nat.zero_le nRem)
      (by rw [hy1FI]; exact hP0)
  rw [hy1FI, Nat.sub_zero] at eLoop
  have hcode : ExecWithin w (PatternNWT.code mm) (Data.init (encodePatternNWT n k G wt H)) yEnd
      ((21 * n + 4 * k + 70) + (1 + (nRem * (stepT + 2) + 2))) := by
    unfold PatternNWT.code
    exact e0.seq (e1.seq eLoop)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ hn
  have hsq : m * m ≤ mm.time m := by simpa only [sq] using mm.sq_le_time hMM hm_pos
  have h1t : 1 ≤ mm.time m := mm.one_le_time hm_pos
  have hnrem_pos : 1 ≤ nRem := Nat.one_le_pow _ _ hn
  have hn_le_m : n ≤ m := Nat.le_self_pow (by omega : k / 3 ≠ 0) n
  have hk9 : 9 ≤ k * k := by nlinarith only [hk]
  have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
  have hstep_le : stepT + 2 ≤ 1000 * k * k * mm.time m := by
    dsimp only [stepT]
    have h92 : 92 * (k * k) * m ≤ 92 * k * k * mm.time m := by nlinarith only [hm_le_sq, hsq]
    have h42 : 42 * (k * k) * (m * m) ≤ 42 * k * k * mm.time m := by nlinarith only [hsq]
    have h36 : 36 * mm.time m ≤ 4 * k * k * mm.time m := by nlinarith only [hk9, h1t]
    have h7650 : 7650 * (m * m) ≤ 850 * k * k * mm.time m := by nlinarith only [hk9, hsq]
    have h72 : 72 ≤ 8 * k * k * mm.time m := by nlinarith only [hk9, h1t]
    nlinarith only [h92, h42, h36, h7650, h72]
  have hpre_le : (21 * n + 4 * k + 70) + 4 ≤ 200 * k * k * mm.time m := by
    have h1 : 21 * n ≤ 21 * m * m := by nlinarith only [hn_le_m, hm_le_sq]
    have h2 : m * m ≤ k * k * mm.time m := by nlinarith only [hk9, hsq]
    have h3 : 4 * k + 74 ≤ 16 * k * k * mm.time m := by nlinarith only [hk, hk9, h1t]
    nlinarith only [h1, h2, h3]
  obtain ⟨t, ht_le, hex⟩ := hcode
  have ht1 : t + 1 ≤ nRem * (1200 * k * k * mm.time m) := by
    have hmul : nRem * (stepT + 2) ≤ nRem * (1000 * k * k * mm.time m) :=
      Nat.mul_le_mul_left nRem hstep_le
    have h1pre : (21 * n + 4 * k + 70) + 4 ≤ nRem * (200 * k * k * mm.time m) :=
      hpre_le.trans (Nat.le_mul_of_pos_left _ hnrem_pos)
    nlinarith only [ht_le, hmul, h1pre]
  refine ⟨yEnd.regs PatternNWT.rOut, t + 1, hex.executes PatternNWT.rOut, ht1, hyEndOutLe, ?_⟩
  · rw [hyEndOutIff, hyEndEq, hasZeroWeightSubgraph_iff_blowup]
    constructor
    · rintro ⟨j, hj, hinj, hadj, htri⟩
      exact ⟨decodeTuple n (k % 3) hn j, hinj, hadj, htri⟩
    · rintro ⟨fixed, hinj, hadj, htri⟩
      let idx := (decodeTupleEquiv n (k % 3) hn).symm fixed
      have hidx : decodeTuple n (k % 3) hn idx.val = fixed :=
        (decodeTupleEquiv n (k % 3) hn).apply_symm_apply fixed
      refine ⟨idx.val, idx.isLt, ?_⟩
      simpa only [hidx] using ⟨hinj, hadj, htri⟩

/-- Concrete unconditional non-vacuity witness for **Section 4 — Larger Subgraph Patterns**
(`theorem_pattern_wordRAM`), instantiated with `naiveSquareMMCallee` at `k = 4, n = 4`:
both a positive `K₄` instance with weights `![1, -2, 3, -2]` (sum `0`) and a negative `K₄`
instance with weights `![1, 1, 1, 1]` (all `4`-vertex subsets have weight `4 ≠ 0`). -/
theorem theorem_pattern_naive_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    let H : SimpleGraph (Fin 4) := ⊤
    let wt1 : Fin 4 → ℤ := ![1, -2, 3, -2]
    let wt2 : Fin 4 → ℤ := ![1, 1, 1, 1]
    HasZeroWeightSubgraph G wt1 H ∧
    Program.Answers (PatternNWT.program naiveSquareMMCallee) 24
      (encodePatternNWT 4 4 G wt1 H) (HasZeroWeightSubgraph G wt1 H)
      (4 ^ (4 % 3) * (1200 * 4 * 4 * naiveSquareMMCallee.time (4 ^ (4 / 3)))) ∧
    ¬HasZeroWeightSubgraph G wt2 H ∧
    Program.Answers (PatternNWT.program naiveSquareMMCallee) 24
      (encodePatternNWT 4 4 G wt2 H) (HasZeroWeightSubgraph G wt2 H)
      (4 ^ (4 % 3) * (1200 * 4 * 4 * naiveSquareMMCallee.time (4 ^ (4 / 3)))) := by
  intro G H wt1 wt2
  have hpos : HasZeroWeightSubgraph G wt1 H := by
    refine ⟨Function.Embedding.refl _, fun _ _ h => h, ?_⟩
    simp [wt1, Fin.sum_univ_four]
  have hneg : ¬HasZeroWeightSubgraph G wt2 H := by
    rintro ⟨_, _, hsum⟩
    have h1 : ∀ v : Fin 4, wt2 v = 1 := fun v => by fin_cases v <;> rfl
    simp [h1] at hsum
  refine ⟨hpos,
    theorem_pattern_wordRAM (W := 3) naiveSquareMMCallee naiveSquareMMCallee_isMMMonotone
      (by decide : 1 ≤ 4) (by decide : 3 ≤ 4) G wt1 H
      (fun v => by fin_cases v <;> decide) (by rw [naiveSquareMMCallee_widthCoeff]; decide),
    hneg,
    theorem_pattern_wordRAM (W := 1) naiveSquareMMCallee naiveSquareMMCallee_isMMMonotone
      (by decide : 1 ≤ 4) (by decide : 3 ≤ 4) G wt2 H
      (fun v => by fin_cases v <;> decide) (by rw [naiveSquareMMCallee_widthCoeff]; decide)⟩

end Papers.arxiv_2605_08588
