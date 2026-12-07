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

public import Papers.arxiv_2605_08588.WordRAM.ProcessWeightSub

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Per-Weight Streaming Two-Pointer Greedy Partition (`ProcessWeight`)

Proves the charged Word-RAM execution theorem `ProcessWeight.exec` for the inner weight-class loop
of **Theorem 1** (`thm:exact`, `main.tex:445-478`), using the subroutines from `ProcessWeightSub`.

Total charged Word-RAM time for weight class `r < d` (`f = freq[r]`) is at most
`4 * (n / f) * mm.time f + 104 * n * f + 145 * n`, while preserving all memory `< yBufBase`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace ProcessWeight

/-- Loop invariant state for the `i = 0 .. d - 1` scan of `ProcessWeight`. -/
private structure LoopState {r : ℕ}
    (n adjBase wtBase S d permBase uniqWBase freqBase startBase yBufBase zBufBase matBase
      rIdx wVal fVal xBase : ℕ)
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (xMem : ℕ → ℕ) (xOut xWX xWZ : ℕ) (prov : Bool)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (i : ℕ) (u : Data (totalRegs r)) : Type where
  hFix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase u
  hMemPres : ∀ a < yBufBase, u.mem a = xMem a
  hOutLe : u.regs rOut ≤ 1
  hOutMono : xOut = 1 → u.regs rOut = 1
  hOutSound : u.regs rOut = 1 → xOut = 1 ∨ HasTargetTriangle G wt' S
  hWit : prov = true → u.regs rOut = 1 →
    (xOut = 1 ∧ u.regs rWitX = xWX ∧ u.regs rWitZ = xWZ) ∨
    IsValidTargetXZ G wt' S (u.regs rWitX) (u.regs rWitZ)
  hjP1_le : u.regs rJP1 ≤ d
  hPtr : ∀ (j : ℕ) (hj : j < d), u.regs rJP1 ≤ j →
    ∀ (i' : ℕ) (hi' : i' < d), i ≤ i' →
      S < wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') +
        wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)
  hyLen_cap : u.regs rYLen ≤ 2 * fVal
  hYValid : ∀ t < u.regs rYLen, u.mem (yBufBase + t) < n
  hZValid : ∀ t < u.regs rZLen, u.mem (zBufBase + t) < n
  batchStart : ℕ
  hBatchLe : batchStart ≤ i
  hFlushedComp : ∀ (i' : ℕ) (hi' : i' < d), i' < batchStart →
    wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
    (∃ x y z : Fin n, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      wt' x = wVal ∧ wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') ∧
      wt' x + wt' y + wt' z = S) →
    u.regs rOut = 1
  hBatchY : ∀ (i' : ℕ) (hi' : i' < d), batchStart ≤ i' → i' < i →
    wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
    ∀ y : Fin n, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') →
      ∃ t < u.regs rYLen, u.mem (yBufBase + t) = y.val
  hBatchZ : ∀ (i' : ℕ) (hi' : i' < d), batchStart ≤ i' → i' < i →
    wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
    ∀ z : Fin n, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S →
      ∃ t < u.regs rZLen, u.mem (zBufBase + t) = z.val
  flushedY : ℕ
  flushedZ : ℕ
  midFlushes : ℕ
  flushedZBlocks : ℕ
  hYTotal : flushedY + u.regs rYLen ≤ posAt wg i
  hZTotal : flushedZ + u.regs rZLen + posAt wg (u.regs rJP1) ≤ n
  hFlushY : midFlushes * fVal ≤ flushedY
  hFlushPair : midFlushes = 0 ∨ (midFlushes + 1) * fVal < flushedY + u.regs rYLen
  hZBlocks : flushedZBlocks ≤ flushedZ / fVal + midFlushes

private abbrev LoopState.castIdx {r n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase : ℕ}
    {G : SimpleGraph (Fin n)} {wt' : Fin n → ℕ} {xMem : ℕ → ℕ} {xOut xWX xWZ : ℕ} {prov : Bool}
    {wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem}
    {i j : ℕ} {u : Data (totalRegs r)} (h : i = j)
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' xMem xOut xWX xWZ prov wg i u) :
    LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' xMem xOut xWX xWZ prov wg j u :=
  { hs with
    hPtr := h ▸ hs.hPtr
    hBatchLe := h ▸ hs.hBatchLe
    hBatchY := h ▸ hs.hBatchY
    hBatchZ := h ▸ hs.hBatchZ
    hYTotal := h ▸ hs.hYTotal }

private theorem time_step_combine (t1 t2 a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f2 M : ℕ)
    (h1 : t1 ≤ 51 + 7 * a1 + 7 * b1 + 10 * c1 + 47 * d1 + 2 * e1 * M)
    (h2 : t2 ≤ 53 * f2 + 7 * a2 + 7 * b2 + 10 * c2 + 47 * d2 + 2 * e2 * M + 2) :
    t1 + t2 + 2 ≤
      53 * (f2 + 1) + 7 * (a1 + a2) + 7 * (b1 + b2) + 10 * (c1 + c2) +
        47 * (d1 + d2) + 2 * (e1 + e2) * M + 2 := by
  have hmul : 2 * e1 * M + 2 * e2 * M = 2 * (e1 + e2) * M := by ring
  omega

/-- Helper 5: one iteration `iBody mm` of the `i = 0 .. d - 1` loop with exact amortized step
bound. -/
private theorem exec_iBody {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase maxW : ℕ}
    (mm : FilteredBlockCallee r) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (xMem : ℕ → ℕ) (xOut xWX xWZ : ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (hr_lt : rIdx < d) (hwVal : wVal = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt))
    (hfVal : fVal = wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt))
    (hxBase : xBase = permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt))
    (hadj_lt : adjBase + n * n ≤ yBufBase) (hwt_lt : wtBase + n ≤ yBufBase)
    (hperm_lt : permBase + n ≤ yBufBase) (hUW_lt : uniqWBase + d ≤ yBufBase)
    (hFr_lt : freqBase + d ≤ yBufBase) (hSt_lt : startBase + d ≤ yBufBase)
    (hyz : yBufBase + n ≤ zBufBase) (hzm : zBufBase + n ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, xMem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, xMem (wtBase + v.val) = wt' v)
    (u : Data (totalRegs r))
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' xMem xOut xWX xWZ
      mm.providesWitness wg (u.regs rI) u)
    (hi_lt : u.regs rI < d) :
    ∃ (v : Data (totalRegs r)) (t : ℕ)
      (hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' xMem xOut xWX xWZ
        mm.providesWitness wg (u.regs rI + 1) v),
      Exec w (iBody mm) u v t ∧
      v.regs rI = u.regs rI + 1 ∧
      v.regs rJP1 ≤ u.regs rJP1 ∧
      hs.flushedY + u.regs rYLen ≤ hs'.flushedY + v.regs rYLen ∧
      hs.flushedZ + u.regs rZLen ≤ hs'.flushedZ + v.regs rZLen ∧
      hs.midFlushes ≤ hs'.midFlushes ∧
      hs.flushedZBlocks ≤ hs'.flushedZBlocks ∧
      t ≤ 51 + 7 * ((hs'.flushedY + v.regs rYLen) - (hs.flushedY + u.regs rYLen)) +
          7 * ((hs'.flushedZ + v.regs rZLen) - (hs.flushedZ + u.regs rZLen)) +
          10 * (u.regs rJP1 - v.regs rJP1) +
          47 * (hs'.midFlushes - hs.midFlushes) +
          2 * (hs'.flushedZBlocks - hs.flushedZBlocks) *
            (mm.time fVal + 26 * (fVal * fVal)) := by
  let iVal := u.regs rI
  have huI : u.regs rI = iVal := rfl
  have hf_pos : 0 < fVal := hfVal ▸ wg.freq_pos rIdx hr_lt
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  have hUW_le : ∀ j (hj : j < d), wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≤ maxW := by
    intro j hj
    obtain ⟨hv, hwt⟩ := wg.slice_wt j hj 0 (wg.freq_pos j hj)
    rw [← hwt]; exact hwt_le _
  have hwVal_le : wVal ≤ maxW := hwVal ▸ hUW_le rIdx hr_lt
  let fi := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
  let sti := wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt)
  have hfi_pos : 1 ≤ fi := wg.freq_pos iVal hi_lt
  have hsti_le : sti + fi ≤ n := wg.start_add_le iVal hi_lt
  have hfFrI : Fits w (freqBase + iVal) := hfit_mat.of_le (by omega)
  have hreadFi : u.mem (freqBase + iVal) = fi := by
    rw [hs.hMemPres _ (by omega)]; exact wg.freq_holds.get iVal (by rw [wg.freq_len]; exact hi_lt)
  have hload : ∃ u1, ExecWithin w loadCnt u u1 2 ∧
      u1.regs rCnt = fi ∧ u1.mem = u.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rCnt → u1.regs k = u.regs k) := by
    refine WP.exists_execWithin ?_
    rw [loadCnt_eq]
    wram_exec [hs.hFix.hrFr, huI, hreadFi, hfFrI]
    exact ⟨by wram_simp, rfl, fun k h1 h2 => by
      simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
  obtain ⟨u1, eu1, h1Cnt, h1Mem, h1Reg⟩ := hload
  have h1Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u1 :=
    hs.hFix.of_agree fun k hk => h1Reg k (by intro h; subst h; simp at hk)
      (by intro h; subst h; simp at hk)
  have h1I : u1.regs rI = iVal := by
    rw [h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), huI]
  have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
  by_cases hskip : fVal < fi
  · have hcond : (Cond.lt rF rCnt).Holds u1 := by simp [Cond.holds_lt, h1Fix.hrF, h1Cnt, hskip]
    have hnop : ∃ u2,
        ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) u1 u2 1 ∧
        u2.mem = u.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rAddr → u2.regs k = u1.regs k) := by
      refine WP.exists_execWithin ?_
      wram_exec []
      exact ⟨h1Mem, fun k hk => by simp [Data.set_regs, hk]⟩
    obtain ⟨u2, eu2, h2Mem, h2Reg⟩ := hnop
    have hinc : ∃ v, ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r)) u2 v 1 ∧
        v.regs rI = iVal + 1 ∧ v.mem = u.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rI → v.regs k = u2.regs k) := by
      refine WP.exists_execWithin ?_
      have h2I : u2.regs rI = iVal := by rw [h2Reg _ (by simp [Fin.ext_iff]), h1I]
      have h2One : u2.regs rOne = 1 := by rw [h2Reg _ (by simp [Fin.ext_iff]), h1Fix.hr1]
      wram_exec [h2I, h2One, hfI1]
      exact ⟨by wram_simp, h2Mem, fun k hk => by simp [Data.set_regs, hk]⟩
    obtain ⟨v, ev, hvI, hvMem, hvReg⟩ := hinc
    have hvEq : ∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rCnt → k ≠ rI → v.regs k = u.regs k :=
      fun k h1 h2 h3 => by rw [hvReg k h3, h2Reg k h1, h1Reg k h1 h2]
    have hvExec : ExecWithin w (iBody mm) u v 5 := by
      rw [iBody_eq]
      exact (eu1.seq ((ExecWithin.branch_pos hcond eu2).seq ev)).mono (by omega)
    obtain ⟨t, ht, hEx⟩ := hvExec
    have hvJP : v.regs rJP1 = u.regs rJP1 :=
      hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hvYL : v.regs rYLen = u.regs rYLen :=
      hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hvZL : v.regs rZLen = u.regs rZLen :=
      hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hvOut : v.regs rOut = u.regs rOut :=
      hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hvWX : v.regs rWitX = u.regs rWitX :=
      hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hvWZ : v.regs rWitZ = u.regs rWitZ :=
      hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hpos_le : posAt wg iVal ≤ posAt wg (iVal + 1) := posAt_le_succ wg iVal
    let hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' xMem xOut xWX xWZ
        mm.providesWitness wg (iVal + 1) v :=
      { hFix := hs.hFix.of_agree fun k hk => hvEq k (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
        hMemPres := fun a ha => by rw [hvMem]; exact hs.hMemPres a ha
        hOutLe := hvOut ▸ hs.hOutLe
        hOutMono := fun h => hvOut ▸ hs.hOutMono h
        hOutSound := fun h => hs.hOutSound (hvOut ▸ h)
        hWit := fun hprov h => by
          rw [hvOut] at h; rw [hvWX, hvWZ]; exact hs.hWit hprov h
        hjP1_le := hvJP ▸ hs.hjP1_le
        hPtr := fun j hj hlo i' hi' hge => hs.hPtr j hj (hvJP ▸ hlo) i' hi' (by omega)
        hyLen_cap := hvYL ▸ hs.hyLen_cap
        hYValid := fun t ht => by rw [hvMem]; exact hs.hYValid t (hvYL ▸ ht)
        hZValid := fun t ht => by rw [hvMem]; exact hs.hZValid t (hvZL ▸ ht)
        batchStart := hs.batchStart
        hBatchLe := by have := hs.hBatchLe; omega
        hFlushedComp := fun i' hi' hlt hfle hex => hvOut ▸ hs.hFlushedComp i' hi' hlt hfle hex
        hBatchY := fun i' hi' hlo hhi hfle y hy => by
          have hne : i' ≠ iVal := by intro heq; subst heq; exact absurd hfle (by omega)
          simpa only [hvMem, hvYL] using hs.hBatchY i' hi' hlo (by omega) hfle y hy
        hBatchZ := fun i' hi' hlo hhi hfle z hz => by
          have hne : i' ≠ iVal := by intro heq; subst heq; exact absurd hfle (by omega)
          simpa only [hvMem, hvZL] using hs.hBatchZ i' hi' hlo (by omega) hfle z hz
        flushedY := hs.flushedY
        flushedZ := hs.flushedZ
        midFlushes := hs.midFlushes
        flushedZBlocks := hs.flushedZBlocks
        hYTotal := by rw [hvYL]; exact hs.hYTotal.trans hpos_le
        hZTotal := by rw [hvZL, hvJP]; exact hs.hZTotal
        hFlushY := hs.hFlushY
        hFlushPair := by rw [hvYL]; exact hs.hFlushPair
        hZBlocks := hs.hZBlocks }
    refine ⟨v, t, hs', hEx, hvI, by omega,
      le_of_eq (by dsimp only [hs']; rw [hvYL]),
      le_of_eq (by dsimp only [hs']; rw [hvZL]),
      le_rfl, le_rfl, by dsimp only [hs']; rw [hvYL, hvZL, hvJP]; omega⟩
  · -- Active class `fi ≤ fVal`: run `packAndMatch mm`
    have hfi_le : fi ≤ fVal := Nat.le_of_not_lt hskip
    have hcond : ¬(Cond.lt rF rCnt).Holds u1 := by simp [Cond.holds_lt, h1Fix.hrF, h1Cnt, hskip]
    let Xvec : Fin fVal → Fin n := fun a =>
      ⟨xMem (xBase + a.val), by
        rw [hxBase, Nat.add_assoc]
        have hget := wg.perm_holds.get (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) +
          a.val) (by
          have := wg.start_add_le rIdx hr_lt; omega)
        rw [hget]; exact hperm_bound _ (List.getElem_mem _)⟩
    have hX_wt : ∀ a : Fin fVal, wt' (Xvec a) = wVal := by
      intro a
      obtain ⟨hv, hwt⟩ := wg.slice_wt rIdx hr_lt a.val (hfVal ▸ a.isLt)
      have hget := wg.perm_holds.get (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) +
        a.val) (by
        have := wg.start_add_le rIdx hr_lt; omega)
      have hEq : Xvec a = ⟨wg.perm[wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a.val]'(by
          have := wg.start_add_le rIdx hr_lt; omega), hv⟩ :=
        Fin.ext (by dsimp [Xvec]; rw [hxBase, Nat.add_assoc, hget])
      rw [hEq, hwt, hwVal]
    -- Substep A: `flushIfFull mm`
    have hyLen1 : u1.regs rYLen = u.regs rYLen :=
      h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hzLen1 : u1.regs rZLen = u.regs rZLen :=
      h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hjP1_1 : u1.regs rJP1 = u.regs rJP1 :=
      h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hOut1 : u1.regs rOut = u.regs rOut :=
      h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hWX1 : u1.regs rWitX = u.regs rWitX :=
      h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hWZ1 : u1.regs rWitZ = u.regs rWitZ :=
      h1Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hpos_i_le : posAt wg (u.regs rI) ≤ n := posAt_le_n wg _
    have hyl_le_n : u.regs rYLen ≤ n := by have := hs.hYTotal; omega
    have hzl_le_n : u.regs rZLen ≤ n := by have := hs.hZTotal; omega
    have hfTmp : Fits w (u.regs rYLen + fi) := hfit_mat.of_le (by omega)
    have hflush : ∃ (u2 : Data (totalRegs r)) (dFl dZB : ℕ)
        (bStart' flY' flZ' mFl' flZB' : ℕ),
        dFl ≤ 1 ∧ mFl' = hs.midFlushes + dFl ∧ flZB' = hs.flushedZBlocks + dZB ∧
        flY' + u2.regs rYLen = hs.flushedY + u.regs rYLen ∧
        flZ' + u2.regs rZLen = hs.flushedZ + u.regs rZLen ∧
        ExecWithin w (flushIfFull mm) u1 u2
          (4 + 47 * dFl + 2 * dZB * (mm.time fVal + 26 * (fVal * fVal))) ∧
        FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase u2 ∧
        u2.regs rI = iVal ∧ u2.regs rJP1 = u.regs rJP1 ∧ u2.regs rCnt = fi ∧
        u2.regs rYLen + fi ≤ 2 * fVal ∧
        (∀ a < yBufBase, u2.mem a = xMem a) ∧
        u2.regs rOut ≤ 1 ∧ (xOut = 1 → u2.regs rOut = 1) ∧
        (u2.regs rOut = 1 → xOut = 1 ∨ HasTargetTriangle G wt' S) ∧
        (mm.providesWitness = true → u2.regs rOut = 1 →
          (xOut = 1 ∧ u2.regs rWitX = xWX ∧ u2.regs rWitZ = xWZ) ∨
          IsValidTargetXZ G wt' S (u2.regs rWitX) (u2.regs rWitZ)) ∧
        (∀ t < u2.regs rYLen, u2.mem (yBufBase + t) < n) ∧
        (∀ t < u2.regs rZLen, u2.mem (zBufBase + t) < n) ∧
        bStart' ≤ iVal ∧
        (∀ (i' : ℕ) (hi' : i' < d), i' < bStart' →
          wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
          (∃ x y z : Fin n, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
            wt' x = wVal ∧ wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') ∧
            wt' x + wt' y + wt' z = S) →
          u2.regs rOut = 1) ∧
        (∀ (i' : ℕ) (hi' : i' < d), bStart' ≤ i' → i' < iVal →
          wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
          ∀ y : Fin n, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') →
            ∃ t < u2.regs rYLen, u2.mem (yBufBase + t) = y.val) ∧
        (∀ (i' : ℕ) (hi' : i' < d), bStart' ≤ i' → i' < iVal →
          wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
          ∀ z : Fin n, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S →
            ∃ t < u2.regs rZLen, u2.mem (zBufBase + t) = z.val) ∧
        mFl' * fVal ≤ flY' ∧
        (mFl' = 0 ∨ (mFl' + 1) * fVal < flY' + u2.regs rYLen + fi) ∧
        flZB' ≤ flZ' / fVal + mFl' := by
      have htmp : ∃ q0,
          ExecWithin w (ram[ rTmp ← rYLen + rCnt ] : Code .standard (totalRegs r)) u1 q0 1 ∧
          q0.regs rTmp = u.regs rYLen + fi ∧ q0.mem = u.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rTmp → q0.regs k = u1.regs k) := by
        refine WP.exists_execWithin ?_
        wram_exec [hyLen1, h1Cnt, hfTmp]
        exact ⟨by wram_simp, h1Mem, fun k hk => by simp [Data.set_regs, hk]⟩
      obtain ⟨q0, eq0, h0Tmp, h0Mem, h0Reg⟩ := htmp
      have h0Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase q0 :=
        h1Fix.of_agree fun k hk => h0Reg k (by intro h; subst h; simp at hk)
      by_cases hfull : fVal + fVal < u.regs rYLen + fi
      · have hcondF : (Cond.lt rTwoF rTmp).Holds q0 := by
          simp [Cond.holds_lt, h0Fix.hr2F, h0Tmp, hfull]
        let Yvec : Fin (u.regs rYLen) → Fin n := fun j =>
          ⟨u.mem (yBufBase + j.val), hs.hYValid j.val j.isLt⟩
        let Zvec : Fin (u.regs rZLen) → Fin n := fun k =>
          ⟨u.mem (zBufBase + k.val), hs.hZValid k.val k.isLt⟩
        obtain ⟨q1, eq1, h1Frame, h1OutLe, h1OutIff, h1Wit, h1MemPres⟩ :=
          exec_callOWF mm q0 G wt' Xvec Yvec Zvec hf_pos hs.hyLen_cap (by omega) (by omega)
            (by rw [hxBase]; have := wg.start_add_le rIdx hr_lt; omega) (by omega) (by omega)
            hwt_le hwVal_le (fun _ => hX_wt) hfit_mat hfit_wt hw_mm h0Fix
            (by rw [h0Reg _ (by simp [Fin.ext_iff]),
              hyLen1]) (by rw [h0Reg _ (by simp [Fin.ext_iff]), hzLen1])
            (by rw [h0Reg _ (by simp [Fin.ext_iff]), hOut1]; exact hs.hOutLe)
            (fun a b => by
              have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              rw [h0Mem, hs.hMemPres _ (by have := b.isLt; omega)]
              exact hmAdj a b)
            (fun v => by rw [h0Mem, hs.hMemPres _ (by have := v.isLt; omega)]; exact hmWt v)
            (fun a => by
              rw [h0Mem, hs.hMemPres _ (by
                rw [hxBase]; have := wg.start_add_le rIdx hr_lt; have := a.isLt; omega)])
            (fun j => by rw [h0Mem])
            (fun k => by rw [h0Mem])
        have hreset : ∃ u2, ExecWithin w flushReset q1 u2 2 ∧
            u2.regs rYLen = 0 ∧ u2.regs rZLen = 0 ∧ u2.mem = q1.mem ∧
            (∀ k : Fin (totalRegs r), k ≠ rYLen → k ≠ rZLen → u2.regs k = q1.regs k) := by
          refine WP.exists_execWithin ?_
          rw [flushReset_eq]
          wram_exec []
          exact ⟨by wram_simp, by wram_simp, rfl, fun k h1 h2 => by
            simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
        obtain ⟨u2, eu2, h2YL, h2ZL, h2Mem, h2Reg⟩ := hreset
        have hbr : ExecWithin w (flushIfFull mm) u1 u2
            (4 + 47 * 1 +
              2 * ceilDiv (u.regs rZLen) fVal * (mm.time fVal + 26 * (fVal * fVal))) := by
          rw [flushIfFull_eq]
          exact (eq0.seq (ExecWithin.branch_pos hcondF (eq1.seq eu2))).mono (by omega)
        have hq0Out : q0.regs rOut = u.regs rOut := by rw [h0Reg _ (by simp [Fin.ext_iff]), hOut1]
        have hq0WX : q0.regs rWitX = u.regs rWitX := by rw [h0Reg _ (by simp [Fin.ext_iff]), hWX1]
        have hq0WZ : q0.regs rWitZ = u.regs rWitZ := by rw [h0Reg _ (by simp [Fin.ext_iff]), hWZ1]
        have hu2Out : u2.regs rOut = q1.regs rOut :=
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hu2WX : u2.regs rWitX = q1.regs rWitX :=
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hu2WZ : u2.regs rWitZ = q1.regs rWitZ :=
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hzb_le : hs.flushedZBlocks + ceilDiv (u.regs rZLen) fVal ≤
            (hs.flushedZ + u.regs rZLen) / fVal + (hs.midFlushes + 1) := by
          have h1 := ceilDiv_le_div_add_one (m := u.regs rZLen) hf_pos
          have h2 : hs.flushedZ / fVal + u.regs rZLen / fVal ≤
              (hs.flushedZ + u.regs rZLen) / fVal := by
            rw [Nat.add_div hf_pos]; split_ifs <;> omega
          have h3 := hs.hZBlocks
          omega
        have hflY_ge : (hs.midFlushes + 1) * fVal ≤ hs.flushedY + u.regs rYLen := by
          rw [Nat.add_mul, Nat.one_mul]; have := hs.hFlushY; omega
        have hfl_pair :
            (hs.midFlushes + 1 + 1) * fVal < hs.flushedY + u.regs rYLen + 0 + fi := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
          have := hs.hFlushY; omega
        refine ⟨u2, 1, ceilDiv (u.regs rZLen) fVal, iVal,
          hs.flushedY + u.regs rYLen, hs.flushedZ + u.regs rZLen,
          hs.midFlushes + 1, hs.flushedZBlocks + ceilDiv (u.regs rZLen) fVal,
          le_rfl, rfl, rfl, by omega, by omega, hbr,
          h0Fix.of_agree fun k hk => by
            rw [h2Reg k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk),
              h1Frame k (by rw [callerRegs_eq]; omega) (by intro h; subst h; simp at hk)
                (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)],
          by rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            h1Frame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
              (by simp [Fin.ext_iff]), h0Reg _ (by simp [Fin.ext_iff]), h1I],
          by rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            h1Frame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
              (by simp [Fin.ext_iff]), h0Reg _ (by simp [Fin.ext_iff]), hjP1_1],
          by rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            h1Frame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
              (by simp [Fin.ext_iff]), h0Reg _ (by simp [Fin.ext_iff]), h1Cnt],
          by omega,
          fun a ha => by rw [h2Mem, h1MemPres a (by omega), h0Mem]; exact hs.hMemPres a ha,
          hu2Out ▸ h1OutLe,
          fun h => by rw [hu2Out, h1OutIff, hq0Out]; exact Or.inl (hs.hOutMono h),
          fun h => ?_,
          fun hprov h => ?_,
          fun t ht => by omega, fun t ht => by omega, le_rfl,
          fun i' hi' hlt hfle hex => ?_,
          fun _ _ hlo hhi => by omega, fun _ _ hlo hhi => by omega,
          hflY_ge, Or.inr (by rw [h2YL]; exact hfl_pair), hzb_le⟩
        · rw [hu2Out, h1OutIff, hq0Out] at h
          rcases h with h | ⟨a, b, c, h1, h2, h3, h4⟩
          · exact hs.hOutSound h
          · exact Or.inr ⟨Xvec a, Yvec b, Zvec c, h1, h2, h3, by rw [hX_wt a]; exact h4⟩
        · rw [hu2Out] at h; rw [hu2WX, hu2WZ]
          rcases h1Wit hprov h with ⟨h0, h1, h2⟩ | hxz
          · rw [hq0Out] at h0; rw [hq0WX] at h1; rw [hq0WZ] at h2
            rcases hs.hWit hprov h0 with ⟨ha, hb, hc⟩ | hxz'
            · exact Or.inl ⟨ha, h1.trans hb, h2.trans hc⟩
            · rw [h1, h2]; exact Or.inr hxz'
          · exact Or.inr hxz
        · by_cases hpre : i' < hs.batchStart
          · rw [hu2Out, h1OutIff, hq0Out]; exact Or.inl (hs.hFlushedComp i' hi' hpre hfle hex)
          · obtain ⟨x, y, z, h1, h2, h3, hwx, hwy, hsum⟩ := hex
            obtain ⟨rx, hrx, offx, hoffx, hmemx, hwtx⟩ := wg.exists_pos_of_vertex x
            have hrx_eq : rx = rIdx := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rx rIdx
                  (by rw [wg.uniqW_len]; exact hrx) (by rw [wg.uniqW_len]; exact hr_lt) hlt'; omega
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rIdx rx
                  (by rw [wg.uniqW_len]; exact hr_lt) (by rw [wg.uniqW_len]; exact hrx) hgt'; omega
            subst hrx_eq
            have hx_eq : Xvec ⟨offx, hfVal ▸ hoffx⟩ = x := by
              apply Fin.ext; dsimp [Xvec]; rw [hxBase, Nat.add_assoc]; exact hmemx
            obtain ⟨ty, hty, hmemy⟩ := hs.hBatchY i' hi' (by omega) hlt hfle y hwy
            have hy_eq : Yvec ⟨ty, hty⟩ = y := Fin.ext hmemy
            obtain ⟨tz, htz, hmemz⟩ :=
              hs.hBatchZ i' hi' (by omega) hlt hfle z (by rw [← hwx, ← hwy]; exact hsum)
            have hz_eq : Zvec ⟨tz, htz⟩ = z := Fin.ext hmemz
            rw [hu2Out, h1OutIff]
            refine Or.inr ⟨⟨offx, hfVal ▸ hoffx⟩, ⟨ty, hty⟩, ⟨tz, htz⟩, ?_, ?_, ?_, ?_⟩
            · rwa [hx_eq, hy_eq]
            · rwa [hy_eq, hz_eq]
            · rwa [hx_eq, hz_eq]
            · rw [hy_eq, hz_eq, ← hwx]; exact hsum
      · have hcondF : ¬(Cond.lt rTwoF rTmp).Holds q0 := by
          simp [Cond.holds_lt, h0Fix.hr2F, h0Tmp, hfull]
        have hnop : ∃ u2, ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r))
            q0 u2 1 ∧ u2.mem = u.mem ∧
            (∀ k : Fin (totalRegs r), k ≠ rAddr → u2.regs k = q0.regs k) := by
          refine WP.exists_execWithin ?_
          wram_exec []
          exact ⟨h0Mem, fun k hk => by simp [Data.set_regs, hk]⟩
        obtain ⟨u2, eu2, h2Mem, h2Reg⟩ := hnop
        have hbr : ExecWithin w (flushIfFull mm) u1 u2 4 := by
          rw [flushIfFull_eq]
          exact (eq0.seq (ExecWithin.branch_neg hcondF eu2)).mono (by omega)
        have h2Eq : ∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rTmp → u2.regs k = u1.regs k :=
          fun k h1 h2 => by rw [h2Reg k h1, h0Reg k h2]
        have h2YL : u2.regs rYLen = u.regs rYLen := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hyLen1]
        have h2ZL : u2.regs rZLen = u.regs rZLen := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hzLen1]
        have h2Out : u2.regs rOut = u.regs rOut := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hOut1]
        have h2WX : u2.regs rWitX = u.regs rWitX := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hWX1]
        have h2WZ : u2.regs rWitZ = u.regs rWitZ := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hWZ1]
        refine ⟨u2, 0, 0, hs.batchStart, hs.flushedY, hs.flushedZ, hs.midFlushes, hs.flushedZBlocks,
          Nat.zero_le 1, rfl, rfl, by omega, by omega, by simpa using hbr,
          h0Fix.of_agree fun k hk => h2Reg k (by intro h; subst h; simp at hk),
          by rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1I],
          by rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hjP1_1],
          by rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1Cnt],
          by omega,
          fun a ha => by rw [h2Mem]; exact hs.hMemPres a ha,
          h2Out ▸ hs.hOutLe, fun h => h2Out ▸ hs.hOutMono h, fun h => hs.hOutSound (h2Out ▸ h),
          fun hprov h => by rw [h2Out] at h; rw [h2WX, h2WZ]; exact hs.hWit hprov h,
          fun t ht => by rw [h2Mem]; exact hs.hYValid t (h2YL ▸ ht),
          fun t ht => by rw [h2Mem]; exact hs.hZValid t (h2ZL ▸ ht),
          hs.hBatchLe,
          fun i' hi' hlt hfle hex => h2Out ▸ hs.hFlushedComp i' hi' hlt hfle hex,
          fun i' hi' hlo hhi hfle y hy => by
            simpa only [h2Mem, h2YL] using hs.hBatchY i' hi' hlo hhi hfle y hy,
          fun i' hi' hlo hhi hfle z hz => by
            simpa only [h2Mem, h2ZL] using hs.hBatchZ i' hi' hlo hhi hfle z hz,
          hs.hFlushY,
          hs.hFlushPair.imp id (fun h => by omega), hs.hZBlocks⟩
    obtain ⟨u2, dFl, dZB, bStart', flY', flZ', mFl', flZB', hdFl, hmFl', hflZB',
      hflY_eq, hflZ_eq, eu2, h2Fix, h2I, h2JP, h2Cnt, h2YCap, h2MemPres, h2OutLe, h2OutMono,
      h2OutSound, h2Wit, h2YVal, h2ZVal, h2BLe, h2FlComp, h2BY, h2BZ, h2FlY, h2FlPair, h2ZBlk⟩ :=
      hflush
    -- Substep B: `copyYPrep` + `copySlice` + `copyYAndWi`
    set yLen2 := u2.regs rYLen
    set zLen2 := u2.regs rZLen
    have h2YL : u2.regs rYLen = yLen2 := rfl
    have h2ZL : u2.regs rZLen = zLen2 := rfl
    have hyLen2_fi_le_n : yLen2 + fi ≤ n := by
      have h1 : flY' + yLen2 = hs.flushedY + u.regs rYLen := hflY_eq
      have h2 : hs.flushedY + u.regs rYLen ≤ posAt wg iVal := hs.hYTotal
      have h3 : posAt wg iVal + fi = posAt wg (iVal + 1) := (posAt_succ wg hi_lt).symm
      have h4 : posAt wg (iVal + 1) ≤ n := posAt_le_n wg (iVal + 1)
      omega
    have hreadSti : u2.mem (startBase + iVal) = sti := by
      rw [h2MemPres _ (by omega)]; exact wg.start_holds.get iVal (by rw [wg.start_len]; exact hi_lt)
    have hfSti : Fits w (startBase + iVal) := hfit_mat.of_le (by omega)
    have hfSrcY : Fits w (permBase + sti) := hfit_mat.of_le (by omega)
    have hfDstY : Fits w (yBufBase + yLen2) := hfit_mat.of_le (by omega)
    have hcopyYPrep : ∃ u3, ExecWithin w copyYPrep u2 u3 4 ∧
        u3.regs rSrc = permBase + sti ∧ u3.regs rDst = yBufBase + yLen2 ∧ u3.mem = u2.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rVal → k ≠ rSrc → k ≠ rDst →
          u3.regs k = u2.regs k) := by
      refine WP.exists_execWithin ?_
      rw [copyYPrep_eq]
      wram_exec [h2Fix.hrSt, h2I, h2Fix.hrPerm, h2Fix.hrYB, h2YL, hreadSti, hfSti, hfSrcY, hfDstY]
      exact ⟨by wram_simp, by wram_simp, rfl, fun k h1 h2 h3 h4 => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3, Function.update_of_ne h4]⟩
    obtain ⟨u3, eu3, h3Src, h3Dst, h3Mem, h3Reg⟩ := hcopyYPrep
    have h3One : u3.regs rOne = 1 := by
      rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), h2Fix.hr1]
    have h3Cnt : u3.regs rCnt = fi := by
      rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), h2Cnt]
    obtain ⟨u4, eu4, h4Reg, h4Copied, h4Mod⟩ := exec_copySlice u3 (by omega)
      (hfit_mat.of_le (by omega)) h3One h3Src h3Dst h3Cnt
    have h4Eq2 : ∀ k : Fin (totalRegs r),
        k ≠ rAddr → k ≠ rVal → k ≠ rSrc → k ≠ rDst → k ≠ rK → u4.regs k = u2.regs k :=
      fun k h1 h2 h3 h4 h5 => by rw [h4Reg k h1 h2 h5, h3Reg k h1 h2 h3 h4]
    have h4MemPres : ∀ a < yBufBase, u4.mem a = xMem a := fun a ha => by
      rw [Modifies.block_iff.mp h4Mod a (by dsimp only; omega), h3Mem]
      exact h2MemPres a ha
    have h4ZMem : ∀ t < zLen2, u4.mem (zBufBase + t) = u2.mem (zBufBase + t) := fun t ht => by
      rw [Modifies.block_iff.mp h4Mod (zBufBase + t) (by dsimp only; omega), h3Mem]
    have h4YMemOld : ∀ t < yLen2, u4.mem (yBufBase + t) = u2.mem (yBufBase + t) := fun t ht => by
      rw [Modifies.block_iff.mp h4Mod (yBufBase + t) (by dsimp only; omega), h3Mem]
    have hreadWi : u4.mem (uniqWBase + iVal) =
      wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) := by
      rw [h4MemPres _ (by omega)]; exact wg.uniqW_holds.get iVal (by rw [wg.uniqW_len]; exact hi_lt)
    have hfUWI : Fits w (uniqWBase + iVal) := hfit_mat.of_le (by omega)
    have hfYL' : Fits w (yLen2 + fi) := hfit_mat.of_le (by omega)
    have hwi_val_le : wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) ≤ 2 * maxW := by
      have := hUW_le iVal hi_lt; omega
    have hfWi : Fits w (wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt)) :=
      hfit_wt.of_le (by omega)
    have hcyw : ∃ u5, ExecWithin w copyYAndWi u4 u5 4 ∧
        u5.regs rYLen = yLen2 + fi ∧
        u5.regs rWi = wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) ∧
        u5.mem = u4.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rYLen → k ≠ rAddr → k ≠ rVal → k ≠ rWi →
          u5.regs k = u4.regs k) := by
      refine WP.exists_execWithin ?_
      rw [copyYAndWi_eq]
      have h4YL : u4.regs rYLen = yLen2 := by
        rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2YL]
      have h4Cnt : u4.regs rCnt = fi := by
        rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Cnt]
      have h4UW : u4.regs rUniqW = uniqWBase := by
        rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Fix.hrUW]
      have h4I : u4.regs rI = iVal := by
        rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2I]
      have h4W : u4.regs rW = wVal := by
        rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Fix.hrW]
      wram_exec [h4YL, h4Cnt, h4UW, h4I, h4W, hreadWi, hfYL', hfUWI, hfWi]
      exact ⟨by wram_simp, by wram_simp, rfl, fun k h1 h2 h3 h4 => by
        simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3, Function.update_of_ne h4]⟩
    obtain ⟨u5, eu5, h5YL, h5Wi, h5Mem, h5Reg⟩ := hcyw
    have h5Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u5 :=
      h2Fix.of_agree fun k hk => by
        rw [h5Reg k (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk),
          h4Eq2 k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk)]
    have h5JP : u5.regs rJP1 = u.regs rJP1 := by
      rw [h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2JP]
    have h5ZL : u5.regs rZLen = zLen2 := by
      rw [h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2ZL]
    have h5MemPres : ∀ a < yBufBase, u5.mem a = xMem a := fun a ha => by
      rw [h5Mem]; exact h4MemPres a ha
    have h5UW : Block.HoldsList uniqWBase wg.uniqW u5.mem :=
      wg.uniqW_holds.frame fun a ha1 ha2 =>
        h5MemPres a (by rw [wg.uniqW_len] at ha2; omega)
    -- Substep C: `decJLoop`
    obtain ⟨u6, jMid, hjMid_le, eu6, h6JP, h6Mem, h6Reg, h6Gt, h6Stop⟩ :=
      exec_decJLoop u5 wg.uniqW wg.uniqW_len h5UW hUW_le hwi_val_le
        (hfit_mat.of_le (by omega)) hfit_wt h5Fix.hr0 h5Fix.hr1 h5Fix.hrUW h5Fix.hrT h5Wi
        (by rw [h5JP]; exact hs.hjP1_le)
    have h6Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u6 :=
      h5Fix.of_agree fun k hk => h6Reg k (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
    have h6MemPres : ∀ a < yBufBase, u6.mem a = xMem a := fun a ha => by
      rw [h6Mem]; exact h5MemPres a ha
    let hwg6 : WeightGroups n d wt' permBase uniqWBase freqBase startBase u6.mem :=
      { wg with
        perm_holds := wg.perm_holds.frame fun a ha1 ha2 =>
          h6MemPres a (by rw [hperm_len] at ha2; omega)
        uniqW_holds := wg.uniqW_holds.frame fun a ha1 ha2 =>
          h6MemPres a (by rw [wg.uniqW_len] at ha2; omega)
        freq_holds := wg.freq_holds.frame fun a ha1 ha2 =>
          h6MemPres a (by rw [wg.freq_len] at ha2; omega)
        start_holds := wg.start_holds.frame fun a ha1 ha2 =>
          h6MemPres a (by rw [wg.start_len] at ha2; omega) }
    have hpos_mono_j : posAt wg jMid ≤ posAt wg (u.regs rJP1) := by
      have hstep : ∀ a b, a ≤ b → posAt wg a ≤ posAt wg b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (posAt_le_succ wg _)
      exact hstep jMid (u.regs rJP1) (h5JP ▸ hjMid_le)
    have hz_bound6 : zLen2 + posAt hwg6 jMid ≤ n := by
      have hpos_eq : posAt hwg6 jMid = posAt wg jMid := posAt_congr hwg6 wg rfl jMid
      rw [hpos_eq]
      have := hs.hZTotal
      omega
    -- Substep D: `matchZ`
    obtain ⟨u7, jNew, addedZ, hjNew_le, hadd_pos, eu7, h7JP, h7ZL, h7Reg, h7Mod, h7Valid,
        h7Match, h7Ge⟩ :=
      exec_matchZ u6 wt' hwg6 (by omega) (by omega) (by omega) (by omega) hUW_le hwi_val_le
        (by have := hs.hjP1_le; omega) hz_bound6 (hfit_mat.of_le (by omega)) hfit_wt h6Fix
        h6JP (by
          rw [h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5ZL])
        (by rw [h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5Wi])
    have h7Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u7 :=
      h6Fix.of_agree fun k hk => h7Reg k (Or.inl (by omega))
    have h7I : u7.regs rI = iVal := by
      rw [h7Reg rI (Or.inl (by simp)),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2I]
    have hinc : ∃ v, ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r)) u7 v 1 ∧
        v.regs rI = iVal + 1 ∧ v.mem = u7.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rI → v.regs k = u7.regs k) := by
      refine WP.exists_execWithin ?_
      wram_exec [h7I, h7Fix.hr1, hfI1]
      exact ⟨by wram_simp, rfl, fun k hk => by simp [Data.set_regs, hk]⟩
    obtain ⟨v, ev, hvI, hvMem, hvReg⟩ := hinc
    have hpack_exec : ExecWithin w (packAndMatch mm) u1 u7
        (4 + 47 * dFl + 2 * dZB * (mm.time fVal + 26 * (fVal * fVal)) +
          (4 + ((7 * fi + 3) + (4 + ((10 * (u.regs rJP1 - jMid) + 13) +
            (7 * addedZ + 18)))))) := by
      rw [packAndMatch_eq]
      exact (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq eu7))))).mono (by rw [h5JP])
    have hiBody_exec : ExecWithin w (iBody mm) u v
        (51 + 7 * fi + 7 * addedZ + 10 * (u.regs rJP1 - jNew) + 47 * dFl +
          2 * dZB * (mm.time fVal + 26 * (fVal * fVal))) := by
      rw [iBody_eq]
      exact (eu1.seq ((ExecWithin.branch_neg hcond hpack_exec).seq ev)).mono (by omega)
    obtain ⟨t, ht, hEx⟩ := hiBody_exec
    have hvJP : v.regs rJP1 = jNew := by rw [hvReg _ (by simp [Fin.ext_iff]), h7JP]
    have hvYL : v.regs rYLen = yLen2 + fi := by
      rw [hvReg _ (by simp [Fin.ext_iff]), h7Reg _ (Or.inr rfl),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5YL]
    have hvZL : v.regs rZLen = zLen2 + addedZ := by rw [hvReg _ (by simp [Fin.ext_iff]), h7ZL]
    have hvOut : v.regs rOut = u2.regs rOut := by
      rw [hvReg _ (by simp [Fin.ext_iff]), h7Reg _ (Or.inl (by simp)),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    have hvWX : v.regs rWitX = u2.regs rWitX := by
      rw [hvReg _ (by simp [Fin.ext_iff]), h7Reg _ (Or.inl (by simp)),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    have hvWZ : v.regs rWitZ = u2.regs rWitZ := by
      rw [hvReg _ (by simp [Fin.ext_iff]), h7Reg _ (Or.inl (by simp)),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    have hvMemY : ∀ a < zBufBase, v.mem a = u4.mem a := fun a ha => by
      rw [hvMem, Modifies.block_iff.mp h7Mod a (by dsimp only; omega), h6Mem, h5Mem]
    have hvMemPres : ∀ a < yBufBase, v.mem a = xMem a := fun a ha => by
      rw [hvMemY a (by omega)]; exact h4MemPres a ha
    have hvPtr : ∀ (j : ℕ) (hj : j < d), jNew ≤ j →
        ∀ (i' : ℕ) (hi' : i' < d), iVal + 1 ≤ i' →
          S < wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') +
            wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) := by
      intro j hj hlo i' hi' hge
      have hwi_lt : wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) <
          wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') :=
        List.pairwise_iff_getElem.mp wg.uniqW_strict iVal i' (by rw [wg.uniqW_len]; exact hi_lt)
          (by rw [wg.uniqW_len]; exact hi') (by omega)
      by_cases hj1 : u.regs rJP1 ≤ j
      · exact hs.hPtr j hj hj1 i' hi' (by omega)
      · by_cases hj2 : jMid ≤ j
        · have hgt := h6Gt j hj hj2 (by omega)
          omega
        · have hge' := h7Ge j hj hlo (by omega)
          dsimp only [hwg6] at hge'
          omega
    let hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' xMem xOut xWX xWZ
        mm.providesWitness wg (iVal + 1) v :=
      { hFix := h7Fix.of_agree fun k hk => hvReg k (by intro h; subst h; simp at hk)
        hMemPres := hvMemPres
        hOutLe := hvOut ▸ h2OutLe
        hOutMono := fun h => hvOut ▸ h2OutMono h
        hOutSound := fun h => h2OutSound (hvOut ▸ h)
        hWit := fun hprov h => by
          rw [hvOut] at h; rw [hvWX, hvWZ]; exact h2Wit hprov h
        hjP1_le := by rw [hvJP]; have := hs.hjP1_le; omega
        hPtr := by rw [hvJP]; exact hvPtr
        hyLen_cap := by rw [hvYL]; exact h2YCap
        hYValid := fun t ht => by
          rw [hvYL] at ht
          rw [hvMemY _ (by omega)]
          by_cases htl : t < yLen2
          · rw [h4YMemOld t htl]; exact h2YVal t htl
          · have hsub : t - yLen2 < fi := by omega
            have haddr : yBufBase + t = yBufBase + yLen2 + (t - yLen2) := by omega
            rw [haddr, h4Copied (t - yLen2) hsub, h3Mem, Nat.add_assoc,
              h2MemPres _ (by omega)]
            rw [wg.perm_holds.get (sti + (t - yLen2)) (by omega)]
            exact hperm_bound _ (List.getElem_mem _)
        hZValid := fun t ht => by
          rw [hvZL] at ht
          by_cases htl : t < zLen2
          · rw [hvMem, Modifies.block_iff.mp h7Mod (zBufBase + t) (by dsimp only; omega),
              h6Mem, h5Mem, h4ZMem t htl]
            exact h2ZVal t htl
          · have hsub : t - zLen2 < addedZ := by omega
            have haddr : zBufBase + t = zBufBase + zLen2 + (t - zLen2) := by omega
            rw [hvMem, haddr]; exact h7Valid (t - zLen2) hsub
        batchStart := bStart'
        hBatchLe := by omega
        hFlushedComp := fun i' hi' hlt hfle hex => hvOut ▸ h2FlComp i' hi' hlt hfle hex
        hBatchY := fun i' hi' hlo hhi hfle y hy => by
          rw [hvYL]
          by_cases hieq : i' = iVal
          · subst hieq
            obtain ⟨jy, hjy, offy, hoffy, hmemy, hwty⟩ := wg.exists_pos_of_vertex y
            have hjyeq : jy = iVal := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict jy iVal
                  (by rw [wg.uniqW_len]; exact hjy) (by rw [wg.uniqW_len]; exact hi_lt) hlt'; omega
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict iVal jy
                  (by rw [wg.uniqW_len]; exact hi_lt) (by rw [wg.uniqW_len]; exact hjy) hgt'; omega
            subst hjyeq
            refine ⟨yLen2 + offy, by omega, ?_⟩
            rw [hvMemY _ (by omega), ← Nat.add_assoc, h4Copied offy hoffy, h3Mem,
              Nat.add_assoc, h2MemPres _ (by omega)]
            exact hmemy
          · obtain ⟨t, ht, hmemt⟩ := h2BY i' hi' hlo (by omega) hfle y hy
            refine ⟨t, by omega, ?_⟩
            rw [hvMemY _ (by omega), h4YMemOld t ht]; exact hmemt
        hBatchZ := fun i' hi' hlo hhi hfle z hz => by
          rw [hvZL]
          by_cases hieq : i' = iVal
          · subst hieq
            obtain ⟨jz, hjz, offz, hoffz, hmemz, hwtz⟩ := wg.exists_pos_of_vertex z
            have hsum_jz : wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
                wg.uniqW[jz]'(by rw [wg.uniqW_len]; exact hjz) = S := by rw [← hwtz]; exact hz
            have hjz_lt_mid : jz < jMid := by
              by_contra hge
              push Not at hge
              by_cases hj1 : u.regs rJP1 ≤ jz
              · have := hs.hPtr jz hjz hj1 iVal hi_lt le_rfl; omega
              · have := h6Gt jz hjz hge (by omega); omega
            obtain ⟨_, _, haddEq, hmemCopy⟩ := h7Match jz hjz hjz_lt_mid hsum_jz h6Stop
            refine ⟨zLen2 + offz, by dsimp only [hwg6] at haddEq; omega, ?_⟩
            rw [hvMem, ← Nat.add_assoc, hmemCopy offz hoffz, h6MemPres _ (by
              dsimp only [hwg6]; have := wg.start_add_le jz hjz; omega)]
            exact hmemz
          · obtain ⟨t, ht, hmemt⟩ := h2BZ i' hi' hlo (by omega) hfle z hz
            refine ⟨t, by omega, ?_⟩
            rw [hvMem, Modifies.block_iff.mp h7Mod (zBufBase + t) (by dsimp only; omega),
              h6Mem, h5Mem, h4ZMem t ht]; exact hmemt
        flushedY := flY'
        flushedZ := flZ'
        midFlushes := mFl'
        flushedZBlocks := flZB'
        hYTotal := by
          rw [hvYL, posAt_succ wg hi_lt]
          have hfi_eq : fi = wg.freq[u.regs rI]'(by rw [wg.freq_len]; exact hi_lt) := rfl
          have := hs.hYTotal; omega
        hZTotal := by
          rw [hvZL, hvJP]
          have hadd_le : addedZ + posAt wg jNew ≤ posAt wg jMid := hadd_pos
          have := hs.hZTotal
          omega
        hFlushY := h2FlY
        hFlushPair := by rw [hvYL, ← Nat.add_assoc]; exact h2FlPair
        hZBlocks := h2ZBlk }
    refine ⟨v, t, hs', hEx, hvI, by omega,
      by dsimp only [hs']; omega, by dsimp only [hs']; omega,
      by dsimp only [hs']; omega, by dsimp only [hs']; omega, ?_⟩
    dsimp only [hs']
    have hdy : flY' + (yLen2 + fi) - (hs.flushedY + u.regs rYLen) = fi := by omega
    have hdz : flZ' + (zLen2 + addedZ) - (hs.flushedZ + u.regs rZLen) = addedZ := by omega
    have hdfl : mFl' - hs.midFlushes = dFl := by omega
    have hdzb : flZB' - hs.flushedZBlocks = dZB := by omega
    rw [hvYL, hvZL, hvJP, hdy, hdz, hdfl, hdzb]
    exact ht

/-- Main certified execution theorem for `ProcessWeight.code mm`: processes weight class `rIdx < d`
(`wVal = uniqW[rIdx]`, `fVal = freq[rIdx]`) in
`≤ 4 * (n / fVal) * mm.time fVal + 104 * n * fVal + 145 * n` charged instructions, preserving all
memory `< yBufBase` and all protocol registers `rN .. rR` (and threading witness endpoints `rWitX,
rWitZ` when `mm.providesWitness = true`). -/
theorem exec {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx maxW : ℕ}
    (mm : FilteredBlockCallee r) (x : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase x.mem)
    (hr_lt : rIdx < d)
    (hadj_lt : adjBase + n * n ≤ yBufBase) (hwt_lt : wtBase + n ≤ yBufBase)
    (hperm_lt : permBase + n ≤ yBufBase) (hUW_lt : uniqWBase + d ≤ yBufBase)
    (hFr_lt : freqBase + d ≤ yBufBase) (hSt_lt : startBase + d ≤ yBufBase)
    (hyz : yBufBase + n ≤ zBufBase) (hzm : zBufBase + n ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (n * n) + n + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrT : x.regs rTarget = S) (hrD : x.regs rD = d) (hrPerm : x.regs rPerm = permBase)
    (hrUW : x.regs rUniqW = uniqWBase) (hrFr : x.regs rFreq = freqBase)
    (hrSt : x.regs rStart = startBase) (hrYB : x.regs rYBuf = yBufBase)
    (hrZB : x.regs rZBuf = zBufBase) (hrMat : x.regs rMat = matBase)
    (hrR : x.regs rR = rIdx) (hrOut : x.regs rOut ≤ 1)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v) :
    let wVal := wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt)
    let fVal := wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt)
    ∃ y : Data (totalRegs r),
      ExecWithin w (code mm) x y
        (4 * (n / fVal) * mm.time fVal + 104 * n * fVal + 145 * n) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rTarget = S ∧ y.regs rD = d ∧ y.regs rPerm = permBase ∧
      y.regs rUniqW = uniqWBase ∧ y.regs rFreq = freqBase ∧ y.regs rStart = startBase ∧
      y.regs rYBuf = yBufBase ∧ y.regs rZBuf = zBufBase ∧ y.regs rMat = matBase ∧
      y.regs rR = rIdx ∧ y.regs rOut ≤ 1 ∧
      (x.regs rOut = 1 → y.regs rOut = 1) ∧
      (y.regs rOut = 1 → x.regs rOut = 1 ∨ HasTargetTriangle G wt' S) ∧
      (HasTargetAtWeight G wt' S wVal fVal → y.regs rOut = 1) ∧
      (mm.providesWitness = true → y.regs rOut = 1 →
        (x.regs rOut = 1 ∧ y.regs rWitX = x.regs rWitX ∧ y.regs rWitZ = x.regs rWitZ) ∨
        IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) ∧
      ∀ a < yBufBase, y.mem a = x.mem a := by
  intro wVal fVal
  have hf_pos : 0 < fVal := wg.freq_pos rIdx hr_lt
  have hf_le_n : fVal ≤ n := by have := wg.start_add_le rIdx hr_lt; omega
  have hn_pos : 1 ≤ n := by omega
  have hf_sq_le : fVal * fVal ≤ n * n := Nat.mul_le_mul hf_le_n hf_le_n
  have hfit_f : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2) := hfit_mat.of_le (by omega)
  have hw_mm_f : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))).trans hw_mm
  let xBase := permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt)
  -- Phase 1: `setup`
  have hf1 : Fits w 1 := hfit_mat.of_le (by omega)
  have hfUWR : Fits w (uniqWBase + rIdx) := hfit_mat.of_le (by omega)
  have hfFrR : Fits w (freqBase + rIdx) := hfit_mat.of_le (by omega)
  have hfStR : Fits w (startBase + rIdx) := hfit_mat.of_le (by omega)
  have hf2F : Fits w (fVal + fVal) := hfit_mat.of_le (by omega)
  have hfXB : Fits w xBase := hfit_mat.of_le (by have := wg.start_add_le rIdx hr_lt; omega)
  have hreadW : x.mem (uniqWBase + rIdx) = wVal :=
    wg.uniqW_holds.get rIdx (by rw [wg.uniqW_len]; exact hr_lt)
  have hreadF : x.mem (freqBase + rIdx) = fVal :=
    wg.freq_holds.get rIdx (by rw [wg.freq_len]; exact hr_lt)
  have hreadSt : x.mem (startBase + rIdx) = wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) :=
    wg.start_holds.get rIdx (by rw [wg.start_len]; exact hr_lt)
  have hsetup : ∃ u0, ExecWithin w setup x u0 14 ∧
      FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u0 ∧
      u0.regs rOut = x.regs rOut ∧ u0.regs rWitX = x.regs rWitX ∧ u0.regs rWitZ = x.regs rWitZ ∧
      u0.mem = x.mem ∧
      u0.regs rI = 0 ∧ u0.regs rJP1 = d ∧ u0.regs rYLen = 0 ∧ u0.regs rZLen = 0 := by
    refine WP.exists_execWithin ?_
    rw [setup_eq]
    wram_exec [hrUW, hrR, hrFr, hrSt, hrPerm, hrD, hreadW, hreadF, hreadSt,
      hf1, hfUWR, hfFrR, hfStR, hf2F, hfXB]
    exact ⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt],
      by wram_simp [hrT], by wram_simp [hrD], by wram_simp [hrPerm], by wram_simp [hrUW],
      by wram_simp [hrFr], by wram_simp [hrSt], by wram_simp [hrYB], by wram_simp [hrZB],
      by wram_simp [hrMat], by wram_simp [hrR], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [xBase]⟩,
      by wram_simp, by wram_simp, by wram_simp, rfl, by wram_simp, by wram_simp [hrD],
      by wram_simp, by wram_simp⟩
  obtain ⟨u0, eu0, h0Fix, h0Out, h0WX, h0WZ, h0Mem, h0I, h0JP, h0YL, h0ZL⟩ := hsetup
  let hs0 : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' x.mem (x.regs rOut) (x.regs rWitX)
      (x.regs rWitZ) mm.providesWitness wg 0 u0 :=
    { hFix := h0Fix
      hMemPres := fun _ _ => congrFun h0Mem _
      hOutLe := h0Out ▸ hrOut
      hOutMono := fun h => h0Out.trans h
      hOutSound := fun h => Or.inl (h0Out.symm.trans h)
      hWit := fun _ h => Or.inl ⟨h0Out.symm.trans h, h0WX, h0WZ⟩
      hjP1_le := by rw [h0JP]
      hPtr := fun _ hj hlo => by rw [h0JP] at hlo; omega
      hyLen_cap := by rw [h0YL]; omega
      hYValid := fun _ h => by rw [h0YL] at h; exact absurd h (Nat.not_lt_zero _)
      hZValid := fun _ h => by rw [h0ZL] at h; exact absurd h (Nat.not_lt_zero _)
      batchStart := 0
      hBatchLe := le_rfl
      hFlushedComp := fun _ _ h => absurd h (Nat.not_lt_zero _)
      hBatchY := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      hBatchZ := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      flushedY := 0
      flushedZ := 0
      midFlushes := 0
      flushedZBlocks := 0
      hYTotal := by simp [h0YL, posAt_zero]
      hZTotal := by simp [h0ZL, h0JP, posAt_d]
      hFlushY := by simp
      hFlushPair := Or.inl rfl
      hZBlocks := by simp }
  -- Phase 2: amortized induction over `while rI < rD do [ iBody mm ]`
  have hloop : ∀ (rem : ℕ) (u : Data (totalRegs r)),
      d - u.regs rI = rem → u.regs rI ≤ d →
      (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' x.mem (x.regs rOut) (x.regs rWitX)
        (x.regs rWitZ) mm.providesWitness wg (u.regs rI) u) →
      ∃ (uEnd : Data (totalRegs r)) (t : ℕ)
        (hsEnd : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase G wt' x.mem (x.regs rOut) (x.regs rWitX)
          (x.regs rWitZ) mm.providesWitness wg d uEnd),
        Exec w (.loop (.lt rI rD) (iBody mm)) u uEnd t ∧
        uEnd.regs rI = d ∧
        uEnd.regs rJP1 ≤ u.regs rJP1 ∧
        hs.flushedY + u.regs rYLen ≤ hsEnd.flushedY + uEnd.regs rYLen ∧
        hs.flushedZ + u.regs rZLen ≤ hsEnd.flushedZ + uEnd.regs rZLen ∧
        hs.midFlushes ≤ hsEnd.midFlushes ∧
        hs.flushedZBlocks ≤ hsEnd.flushedZBlocks ∧
        t ≤ 53 * rem +
            7 * ((hsEnd.flushedY + uEnd.regs rYLen) - (hs.flushedY + u.regs rYLen)) +
            7 * ((hsEnd.flushedZ + uEnd.regs rZLen) - (hs.flushedZ + u.regs rZLen)) +
            10 * (u.regs rJP1 - uEnd.regs rJP1) +
            47 * (hsEnd.midFlushes - hs.midFlushes) +
            2 * (hsEnd.flushedZBlocks - hs.flushedZBlocks) *
              (mm.time fVal + 26 * (fVal * fVal)) + 2 := by
    intro rem
    induction rem with
    | zero =>
      intro u hrem hle hs
      have hi_eq : u.regs rI = d := by omega
      have hcond : ¬(Cond.lt rI rD).Holds u := by simp [Cond.holds_lt, hs.hFix.hrD, hi_eq]
      exact ⟨u, 2, hs.castIdx hi_eq, Exec.loop_exit hcond, hi_eq, le_rfl, le_rfl, le_rfl,
        le_rfl, le_rfl, by simp⟩
    | succ rem' ih =>
      intro u hrem hle hs
      have hi_lt : u.regs rI < d := by omega
      have hcond : (Cond.lt rI rD).Holds u := by simp [Cond.holds_lt, hs.hFix.hrD, hi_lt]
      obtain ⟨v, t1, hs1, hEx1, hvI, hvJP_le, hvY_le, hvZ_le, hvFl_le, hvZB_le, ht1⟩ :=
        exec_iBody mm G wt' x.mem (x.regs rOut) (x.regs rWitX) (x.regs rWitZ) wg hr_lt rfl rfl rfl
          hadj_lt hwt_lt hperm_lt hUW_lt hFr_lt hSt_lt hyz hzm hwt_le hfit_f hfit_wt hw_mm_f
          hmAdj hmWt u hs hi_lt
      obtain ⟨uEnd, t2, hsEnd, hEx2, hEndI, hEndJP, hEndY, hEndZ, hEndFl, hEndZB, ht2⟩ :=
        ih v (by omega) (by omega) (hs1.castIdx hvI.symm)
      dsimp only [LoopState.castIdx] at hEndY hEndZ hEndFl hEndZB ht2
      have ht_comb := time_step_combine t1 t2
        ((hs1.flushedY + v.regs rYLen) - (hs.flushedY + u.regs rYLen))
        ((hsEnd.flushedY + uEnd.regs rYLen) - (hs1.flushedY + v.regs rYLen))
        ((hs1.flushedZ + v.regs rZLen) - (hs.flushedZ + u.regs rZLen))
        ((hsEnd.flushedZ + uEnd.regs rZLen) - (hs1.flushedZ + v.regs rZLen))
        (u.regs rJP1 - v.regs rJP1) (v.regs rJP1 - uEnd.regs rJP1)
        (hs1.midFlushes - hs.midFlushes) (hsEnd.midFlushes - hs1.midFlushes)
        (hs1.flushedZBlocks - hs.flushedZBlocks) (hsEnd.flushedZBlocks - hs1.flushedZBlocks)
        rem' (mm.time fVal + 26 * (fVal * fVal)) ht1 ht2
      have hsub1 : ((hs1.flushedY + v.regs rYLen) - (hs.flushedY + u.regs rYLen)) +
          ((hsEnd.flushedY + uEnd.regs rYLen) - (hs1.flushedY + v.regs rYLen)) =
          (hsEnd.flushedY + uEnd.regs rYLen) - (hs.flushedY + u.regs rYLen) := by omega
      have hsub2 : ((hs1.flushedZ + v.regs rZLen) - (hs.flushedZ + u.regs rZLen)) +
          ((hsEnd.flushedZ + uEnd.regs rZLen) - (hs1.flushedZ + v.regs rZLen)) =
          (hsEnd.flushedZ + uEnd.regs rZLen) - (hs.flushedZ + u.regs rZLen) := by omega
      have hsub3 : (u.regs rJP1 - v.regs rJP1) + (v.regs rJP1 - uEnd.regs rJP1) =
          u.regs rJP1 - uEnd.regs rJP1 := by omega
      have hsub4 : (hs1.midFlushes - hs.midFlushes) + (hsEnd.midFlushes - hs1.midFlushes) =
          hsEnd.midFlushes - hs.midFlushes := by omega
      have hsub5 : (hs1.flushedZBlocks - hs.flushedZBlocks) +
          (hsEnd.flushedZBlocks - hs1.flushedZBlocks) =
          hsEnd.flushedZBlocks - hs.flushedZBlocks := by omega
      rw [hsub1, hsub2, hsub3, hsub4, hsub5] at ht_comb
      exact ⟨uEnd, t1 + t2 + 2, hsEnd, Exec.loop_iter hcond hEx1 hEx2, hEndI,
        hEndJP.trans hvJP_le, hvY_le.trans hEndY, hvZ_le.trans hEndZ,
        hvFl_le.trans hEndFl, hvZB_le.trans hEndZB, ht_comb⟩
  obtain ⟨uEnd, tLoop, hsEnd, hExLoop, _, _, _, _, _, _, htLoop⟩ :=
    hloop d u0 (by rw [h0I]; omega) (by omega) (hs0.castIdx h0I.symm)
  dsimp only [LoopState.castIdx, hs0] at htLoop
  -- Phase 3: `finalFlush mm`
  have hYEnd_le : hsEnd.flushedY + uEnd.regs rYLen ≤ n := by
    have := hsEnd.hYTotal; rw [posAt_d] at this; exact this
  have hZEnd_le : hsEnd.flushedZ + uEnd.regs rZLen ≤ n := by
    have := hsEnd.hZTotal; omega
  have hUW_le : ∀ j (hj : j < d), wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≤ maxW := by
    intro j hj
    obtain ⟨hv, hwt⟩ := wg.slice_wt j hj 0 (wg.freq_pos j hj)
    rw [← hwt]; exact hwt_le _
  have hwVal_le : wVal ≤ maxW := hUW_le rIdx hr_lt
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  have hfinal : ∃ (y : Data (totalRegs r)) (dFl dZB : ℕ),
      dFl ≤ 1 ∧ hsEnd.midFlushes + dFl ≤ n / fVal ∧
      hsEnd.flushedZBlocks + dZB ≤ 2 * (n / fVal) ∧
      ExecWithin w (finalFlush mm) uEnd y
        (3 + 45 * dFl + 2 * dZB * (mm.time fVal + 26 * (fVal * fVal))) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rTarget = S ∧ y.regs rD = d ∧ y.regs rPerm = permBase ∧
      y.regs rUniqW = uniqWBase ∧ y.regs rFreq = freqBase ∧ y.regs rStart = startBase ∧
      y.regs rYBuf = yBufBase ∧ y.regs rZBuf = zBufBase ∧ y.regs rMat = matBase ∧
      y.regs rR = rIdx ∧ y.regs rOut ≤ 1 ∧
      (x.regs rOut = 1 → y.regs rOut = 1) ∧
      (y.regs rOut = 1 → x.regs rOut = 1 ∨ HasTargetTriangle G wt' S) ∧
      (HasTargetAtWeight G wt' S wVal fVal → y.regs rOut = 1) ∧
      (mm.providesWitness = true → y.regs rOut = 1 →
        (x.regs rOut = 1 ∧ y.regs rWitX = x.regs rWitX ∧ y.regs rWitZ = x.regs rWitZ) ∨
        IsValidTargetXZ G wt' S (y.regs rWitX) (y.regs rWitZ)) ∧
      ∀ a < yBufBase, y.mem a = x.mem a := by
    by_cases hYpos : 0 < uEnd.regs rYLen
    · have hcond : (Cond.lt rZero rYLen).Holds uEnd := by
        simp [Cond.holds_lt, hsEnd.hFix.hr0, hYpos]
      let Xvec : Fin fVal → Fin n := fun a =>
        ⟨x.mem (xBase + a.val), by
          rw [show xBase =
            permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) from rfl, Nat.add_assoc]
          have hget := wg.perm_holds.get (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) +
            a.val) (by
            have := wg.start_add_le rIdx hr_lt; omega)
          rw [hget]; exact hperm_bound _ (List.getElem_mem _)⟩
      have hX_wt : ∀ a : Fin fVal, wt' (Xvec a) = wVal := by
        intro a
        obtain ⟨hv, hwt⟩ := wg.slice_wt rIdx hr_lt a.val a.isLt
        have hget := wg.perm_holds.get (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) +
          a.val) (by
          have := wg.start_add_le rIdx hr_lt; omega)
        have hEq : Xvec a = ⟨wg.perm[wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a.val]'(by
            have := wg.start_add_le rIdx hr_lt; omega), hv⟩ :=
          Fin.ext (by dsimp [Xvec, xBase]; rw [Nat.add_assoc, hget])
        rw [hEq, hwt]
      let Yvec : Fin (uEnd.regs rYLen) → Fin n := fun j =>
        ⟨uEnd.mem (yBufBase + j.val), hsEnd.hYValid j.val j.isLt⟩
      let Zvec : Fin (uEnd.regs rZLen) → Fin n := fun k =>
        ⟨uEnd.mem (zBufBase + k.val), hsEnd.hZValid k.val k.isLt⟩
      obtain ⟨y, ey, hyFrame, hyOutLe, hyOutIff, hyWit, hyMem⟩ :=
        exec_callOWF mm uEnd G wt' Xvec Yvec Zvec hf_pos hsEnd.hyLen_cap (by omega) (by omega)
          (by dsimp [xBase]; have := wg.start_add_le rIdx hr_lt; omega) (by omega) (by omega)
          hwt_le hwVal_le (fun _ => hX_wt) hfit_f hfit_wt hw_mm_f hsEnd.hFix rfl rfl hsEnd.hOutLe
          (fun a b => by
            have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            rw [hsEnd.hMemPres _ (by have := b.isLt; omega)]
            exact hmAdj a b)
          (fun v => by rw [hsEnd.hMemPres _ (by have := v.isLt; omega)]; exact hmWt v)
          (fun a => by
            rw [hsEnd.hMemPres _ (by
              dsimp [xBase]; have := wg.start_add_le rIdx hr_lt; have := a.isLt; omega)])
          (fun _ => rfl) (fun _ => rfl)
      have hmFl_bound : hsEnd.midFlushes + 1 ≤ n / fVal := by
        rcases hsEnd.hFlushPair with h0 | hgt
        · rw [h0, Nat.zero_add]
          exact (Nat.le_div_iff_mul_le hf_pos).mpr (by omega)
        · exact (Nat.le_div_iff_mul_le hf_pos).mpr (by omega)
      have hzb_bound :
          hsEnd.flushedZBlocks + ceilDiv (uEnd.regs rZLen) fVal ≤ 2 * (n / fVal) := by
        have h1 := ceilDiv_le_div_add_one (m := uEnd.regs rZLen) hf_pos
        have h2 : hsEnd.flushedZ / fVal + uEnd.regs rZLen / fVal ≤
            (hsEnd.flushedZ + uEnd.regs rZLen) / fVal := Nat.div_add_div_le_add_div
        have h3 : (hsEnd.flushedZ + uEnd.regs rZLen) / fVal ≤ n / fVal :=
          Nat.div_le_div_right hZEnd_le
        have h4 := hsEnd.hZBlocks
        omega
      have hbr : ExecWithin w (finalFlush mm) uEnd y
          (3 + 45 * 1 +
            2 * ceilDiv (uEnd.regs rZLen) fVal * (mm.time fVal + 26 * (fVal * fVal))) := by
        rw [finalFlush_eq]
        exact (ExecWithin.branch_pos hcond ey).mono (by omega)
      refine ⟨y, 1, ceilDiv (uEnd.regs rZLen) fVal, le_rfl, hmFl_bound, hzb_bound, hbr,
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrN],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrAdj],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrWt],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrT],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrD],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrPerm],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrUW],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrFr],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrSt],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrYB],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrZB],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrMat],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), hsEnd.hFix.hrR],
        hyOutLe,
        fun h => hyOutIff.mpr (Or.inl (hsEnd.hOutMono h)),
        fun h => ?_,
        fun hHas => ?_,
        fun hprov h => ?_,
        fun a ha => by rw [hyMem a (by omega)]; exact hsEnd.hMemPres a ha⟩
      · rcases hyOutIff.mp h with h1 | ⟨a, b, c, h1, h2, h3, h4⟩
        · exact hsEnd.hOutSound h1
        · exact Or.inr ⟨Xvec a, Yvec b, Zvec c, h1, h2, h3, by rw [hX_wt a]; exact h4⟩
      · obtain ⟨vx, vy, vz, h1, h2, h3, hwx, hfy, _, hsum⟩ := hHas
        obtain ⟨iy, hiy, _, _, _, hwty⟩ := wg.exists_pos_of_vertex vy
        have hfreq_iy : wg.freq[iy]'(by rw [wg.freq_len]; exact hiy) ≤ fVal := by
          rw [wg.freq_eq_weightFreq iy hiy, ← hwty]; exact hfy
        by_cases hpre : iy < hsEnd.batchStart
        · exact hyOutIff.mpr (Or.inl (hsEnd.hFlushedComp iy hiy hpre hfreq_iy
            ⟨vx, vy, vz, h1, h2, h3, hwx, hwty, hsum⟩))
        · obtain ⟨rx, hrx, offx, hoffx, hmemx, hwtx⟩ := wg.exists_pos_of_vertex vx
          have hrx_eq : rx = rIdx := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rx rIdx
                (by rw [wg.uniqW_len]; exact hrx) (by rw [wg.uniqW_len]; exact hr_lt) hlt'; omega
            · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rIdx rx
                (by rw [wg.uniqW_len]; exact hr_lt) (by rw [wg.uniqW_len]; exact hrx) hgt'; omega
          subst hrx_eq
          have hx_eq : Xvec ⟨offx, hoffx⟩ = vx := by
            apply Fin.ext; dsimp [Xvec, xBase]; rw [Nat.add_assoc]; exact hmemx
          obtain ⟨ty, hty, hmemy⟩ := hsEnd.hBatchY iy hiy (by omega) hiy hfreq_iy vy hwty
          have hy_eq : Yvec ⟨ty, hty⟩ = vy := Fin.ext hmemy
          obtain ⟨tz, htz, hmemz⟩ :=
            hsEnd.hBatchZ iy hiy (by omega) hiy hfreq_iy vz (by rw [← hwx, ← hwty]; exact hsum)
          have hz_eq : Zvec ⟨tz, htz⟩ = vz := Fin.ext hmemz
          refine hyOutIff.mpr (Or.inr ⟨⟨offx, hoffx⟩, ⟨ty, hty⟩, ⟨tz, htz⟩, ?_, ?_, ?_, ?_⟩)
          · rwa [hx_eq, hy_eq]
          · rwa [hy_eq, hz_eq]
          · rwa [hx_eq, hz_eq]
          · rw [hy_eq, hz_eq, ← hwx]; exact hsum
      · rcases hyWit hprov h with ⟨h1, h2, h3⟩ | hxz
        · rcases hsEnd.hWit hprov h1 with ⟨ha, hb, hc⟩ | hxz'
          · exact Or.inl ⟨ha, h2.trans hb, h3.trans hc⟩
          · rw [h2, h3]; exact Or.inr hxz'
        · exact Or.inr hxz
    · have hY0 : uEnd.regs rYLen = 0 := by omega
      have hcond : ¬(Cond.lt rZero rYLen).Holds uEnd := by
        simp [Cond.holds_lt, hsEnd.hFix.hr0, hY0]
      have hnop : ∃ y,
          ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) uEnd y 1 ∧
          y.mem = uEnd.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rAddr → y.regs k = uEnd.regs k) := by
        refine WP.exists_execWithin ?_
        wram_exec []
        exact ⟨rfl, fun k hk => by simp [Data.set_regs, hk]⟩
      obtain ⟨y, ey, hyMem, hyReg⟩ := hnop
      have hmFl_bound : hsEnd.midFlushes + 0 ≤ n / fVal := by
        rw [Nat.add_zero]
        exact (Nat.le_div_iff_mul_le hf_pos).mpr (by have := hsEnd.hFlushY; omega)
      have hzb_bound : hsEnd.flushedZBlocks + 0 ≤ 2 * (n / fVal) := by
        have h1 : hsEnd.flushedZ / fVal ≤ n / fVal := Nat.div_le_div_right (by omega)
        have h2 := hsEnd.hZBlocks
        omega
      have hbr : ExecWithin w (finalFlush mm) uEnd y 3 := by
        rw [finalFlush_eq]
        exact (ExecWithin.branch_neg hcond ey).mono (by omega)
      refine ⟨y, 0, 0, Nat.zero_le 1, hmFl_bound, hzb_bound, by simpa using hbr,
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrN],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrAdj],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrWt],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrT],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrD],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrPerm],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrUW],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrFr],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrSt],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrYB],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrZB],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrMat],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrR],
        by rw [hyReg _ (by simp [Fin.ext_iff])]; exact hsEnd.hOutLe,
        fun h => by rw [hyReg _ (by simp [Fin.ext_iff])]; exact hsEnd.hOutMono h,
        fun h => hsEnd.hOutSound (by rw [← hyReg rOut (by simp [Fin.ext_iff])]; exact h),
        fun hHas => ?_,
        fun hprov h => by
          rw [hyReg _ (by simp [Fin.ext_iff]), hyReg _ (by simp [Fin.ext_iff])]
          exact hsEnd.hWit hprov (by rw [← hyReg rOut (by simp [Fin.ext_iff])]; exact h),
        fun a ha => by rw [hyMem]; exact hsEnd.hMemPres a ha⟩
      · obtain ⟨vx, vy, vz, h1, h2, h3, hwx, hfy, _, hsum⟩ := hHas
        obtain ⟨iy, hiy, _, _, _, hwty⟩ := wg.exists_pos_of_vertex vy
        have hfreq_iy : wg.freq[iy]'(by rw [wg.freq_len]; exact hiy) ≤ fVal := by
          rw [wg.freq_eq_weightFreq iy hiy, ← hwty]; exact hfy
        by_cases hpre : iy < hsEnd.batchStart
        · rw [hyReg _ (by simp [Fin.ext_iff])]
          exact hsEnd.hFlushedComp iy hiy hpre hfreq_iy ⟨vx, vy, vz, h1, h2, h3, hwx, hwty, hsum⟩
        · obtain ⟨t, ht, _⟩ := hsEnd.hBatchY iy hiy (by omega) hiy hfreq_iy vy hwty
          omega
  obtain ⟨y, dFl, dZB, hdFl, hmFl_le, hzb_le, ey, hyN, hyAdj, hyWt, hyT, hyD, hyPerm, hyUW, hyFr,
    hySt, hyYB, hyZB, hyMat, hyR, hyOutLe, hyOutMono, hyOutSound, hyOutComp, hyWit, hyMem⟩ :=
    hfinal
  have htotal_time : 14 + (tLoop +
      (3 + 45 * dFl + 2 * dZB * (mm.time fVal + 26 * (fVal * fVal)))) ≤
      4 * (n / fVal) * mm.time fVal + 104 * n * fVal + 145 * n := by
    have hd_le : d ≤ n := wg.d_le
    have hdiv_le : n / fVal ≤ n := Nat.div_le_self n fVal
    have hdiv_mul : n / fVal * fVal ≤ n := Nat.div_mul_le_self n fVal
    have hdiv_ff : n / fVal * (fVal * fVal) ≤ n * fVal := by
      calc n / fVal * (fVal * fVal) = (n / fVal * fVal) * fVal := by ring
        _ ≤ n * fVal := Nat.mul_le_mul_right fVal hdiv_mul
    have h104 : 104 * (n / fVal * (fVal * fVal)) ≤ 104 * n * fVal := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 104 hdiv_ff
    have hzb_mul : 2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 26 * (fVal * fVal)) ≤
        4 * (n / fVal) * mm.time fVal + 104 * (n / fVal * (fVal * fVal)) := by
      calc 2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 26 * (fVal * fVal))
        _ ≤ 2 * (2 * (n / fVal)) * (mm.time fVal + 26 * (fVal * fVal)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hzb_le)
        _ = 4 * (n / fVal) * mm.time fVal + 104 * (n / fVal * (fVal * fVal)) := by ring
    have hsum_zb : 2 * hsEnd.flushedZBlocks * (mm.time fVal + 26 * (fVal * fVal)) +
        2 * dZB * (mm.time fVal + 26 * (fVal * fVal)) =
        2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 26 * (fVal * fVal)) := by ring
    simp only [h0JP, h0YL, h0ZL, Nat.zero_add, Nat.sub_zero] at htLoop
    omega
  rw [code_eq]
  exact ⟨y, (eu0.seq (hExLoop.within.seq ey)).mono htotal_time,
    hyN, hyAdj, hyWt, hyT, hyD, hyPerm, hyUW, hyFr, hySt, hyYB, hyZB, hyMat, hyR,
    hyOutLe, hyOutMono, hyOutSound, hyOutComp, hyWit, hyMem⟩

end ProcessWeight

end Papers.arxiv_2605_08588
