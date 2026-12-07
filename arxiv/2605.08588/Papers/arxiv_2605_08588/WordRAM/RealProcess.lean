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

public import Papers.arxiv_2605_08588.WordRAM.RealProcessSub

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Real-RAM Per-Weight Streaming Two-Pointer Partition (`RealProcess`)

Proves the unit-time execution certificate `RealProcess.exec` over
`Cslib.GenericRAM.Algebraic.real` for the inner weight-class loop of
**Section 4 — Real Weights** (`main.tex:495-499`), using `RealProcessSub`.

Total time for weight class `rIdx < d` (`fVal = freq[rIdx]`) is at most
`4 * (n / fVal) * mm.time fVal + 700 * n * fVal + 150 * n`, while preserving all memory
`< yBufBase`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM

namespace RealProcess

/-- Loop invariant state for the `i = 0 .. d - 1` scan of `RealProcess`. -/
private structure LoopState {r : ℕ}
    (n adjBase wtBase d permBase uniqWBase freqBase startBase yBufBase zBufBase matBase
      rIdx : ℕ) (wVal : ℝ) (fVal xBase : ℕ)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (xMem : ℕ → ℕ ⊕ ℝ) (xOut : ℕ)
    (wg : RealWeightGroups n d wt permBase uniqWBase freqBase startBase xMem)
    (i : ℕ) (u : RealData (totalRegs r)) : Type where
  hFix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase u
  hrI : u.regs rI = .inl i
  jP1 : ℕ
  yLen : ℕ
  zLen : ℕ
  hrJP1 : u.regs rJP1 = .inl jP1
  hrYLen : u.regs rYLen = .inl yLen
  hrZLen : u.regs rZLen = .inl zLen
  hMemPres : ∀ a < yBufBase, u.mem a = xMem a
  hOutValid : u.regs rOut = .inl 0 ∨ u.regs rOut = .inl 1
  hOutMono : xOut = 1 → u.regs rOut = .inl 1
  hOutSound : u.regs rOut = .inl 1 → xOut = 1 ∨ HasZeroTriangle G wt
  hjP1_le : jP1 ≤ d
  hPtr : ∀ (j : ℕ) (hj : j < d), jP1 ≤ j →
    ∀ (i' : ℕ) (hi' : i' < d), i ≤ i' →
      0 < wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') +
        wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)
  hyLen_cap : yLen ≤ 2 * fVal
  hYValid : ∀ t < yLen, ∃ yVal : ℕ, u.mem (yBufBase + t) = .inl yVal ∧ yVal < n
  hZValid : ∀ t < zLen, ∃ zVal : ℕ, u.mem (zBufBase + t) = .inl zVal ∧ zVal < n
  batchStart : ℕ
  hBatchLe : batchStart ≤ i
  hFlushedComp : ∀ (i' : ℕ) (hi' : i' < d), i' < batchStart →
    wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
    (∃ x y z : Fin n, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      wt x = wVal ∧ wt y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') ∧
      wt x + wt y + wt z = 0) →
    u.regs rOut = .inl 1
  hBatchY : ∀ (i' : ℕ) (hi' : i' < d), batchStart ≤ i' → i' < i →
    wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
    ∀ y : Fin n, wt y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') →
      ∃ t < yLen, u.mem (yBufBase + t) = .inl y.val
  hBatchZ : ∀ (i' : ℕ) (hi' : i' < d), batchStart ≤ i' → i' < i →
    wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
    ∀ z : Fin n, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt z = 0 →
      ∃ t < zLen, u.mem (zBufBase + t) = .inl z.val
  flushedY : ℕ
  flushedZ : ℕ
  midFlushes : ℕ
  flushedZBlocks : ℕ
  hYTotal : flushedY + yLen ≤ realPosAt wg i
  hZTotal : flushedZ + zLen + realPosAt wg jP1 ≤ n
  hFlushY : midFlushes * fVal ≤ flushedY
  hFlushPair : midFlushes = 0 ∨ (midFlushes + 1) * fVal < flushedY + yLen
  hZBlocks : flushedZBlocks ≤ flushedZ / fVal + midFlushes

private abbrev LoopState.castIdx {r n adjBase wtBase d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx : ℕ} {wVal : ℝ} {fVal xBase : ℕ}
    {G : SimpleGraph (Fin n)} {wt : Fin n → ℝ} {xMem : ℕ → ℕ ⊕ ℝ} {xOut : ℕ}
    {wg : RealWeightGroups n d wt permBase uniqWBase freqBase startBase xMem}
    {i j : ℕ} {u : RealData (totalRegs r)} (h : i = j)
    (hs : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt xMem xOut wg i u) :
    LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt xMem xOut wg j u :=
  { hs with
    hrI := h ▸ hs.hrI
    hPtr := h ▸ hs.hPtr
    hBatchLe := h ▸ hs.hBatchLe
    hBatchY := h ▸ hs.hBatchY
    hBatchZ := h ▸ hs.hBatchZ
    hYTotal := h ▸ hs.hYTotal }

private theorem time_step_combine (t1 t2 a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f2 M : ℕ)
    (h1 : t1 ≤ 55 + 7 * a1 + 7 * b1 + 11 * c1 + 45 * d1 + 2 * e1 * M)
    (h2 : t2 ≤ 57 * f2 + 7 * a2 + 7 * b2 + 11 * c2 + 45 * d2 + 2 * e2 * M + 2) :
    t1 + t2 + 2 ≤
      57 * (f2 + 1) + 7 * (a1 + a2) + 7 * (b1 + b2) + 11 * (c1 + c2) +
        45 * (d1 + d2) + 2 * (e1 + e2) * M + 2 := by
  have hmul : 2 * e1 * M + 2 * e2 * M = 2 * (e1 + e2) * M := by ring
  omega

/-- Helper 5: one iteration `iBody mm` of the `i = 0 .. d - 1` loop with exact amortized step
bound. -/
private theorem exec_iBody {r w n adjBase wtBase d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx : ℕ} {wVal : ℝ} {fVal xBase iVal : ℕ}
    (mm : RealMMCallee r) (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (xMem : ℕ → ℕ ⊕ ℝ) (xOut : ℕ)
    (wg : RealWeightGroups n d wt permBase uniqWBase freqBase startBase xMem)
    (hr_lt : rIdx < d) (hwVal : wVal = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt))
    (hfVal : fVal = wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt))
    (hxBase : xBase = permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt))
    (hadj_lt : adjBase + n * n ≤ yBufBase) (hwt_lt : wtBase + n ≤ yBufBase)
    (hperm_lt : permBase + n ≤ yBufBase) (hUW_lt : uniqWBase + d ≤ yBufBase)
    (hFr_lt : freqBase + d ≤ yBufBase) (hSt_lt : startBase + d ≤ yBufBase)
    (hyz : yBufBase + n ≤ zBufBase) (hzm : zBufBase + n ≤ matBase)
    (hfit_mat : matBase + 3 * (n * n) + n + 2 < 2 ^ w)
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, xMem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmWt : ∀ v : Fin n, xMem (wtBase + v.val) = .inr (wt v))
    (u : RealData (totalRegs r))
    (hs : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt xMem xOut wg iVal u)
    (hi_lt : iVal < d) :
    ∃ (v : RealData (totalRegs r)) (t : ℕ)
      (hs' : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt xMem xOut wg (iVal + 1) v),
      RealExec w (iBody mm) u v t ∧
      hs'.jP1 ≤ hs.jP1 ∧
      hs.flushedY + hs.yLen ≤ hs'.flushedY + hs'.yLen ∧
      hs.flushedZ + hs.zLen ≤ hs'.flushedZ + hs'.zLen ∧
      hs.midFlushes ≤ hs'.midFlushes ∧
      hs.flushedZBlocks ≤ hs'.flushedZBlocks ∧
      t ≤ 55 + 7 * ((hs'.flushedY + hs'.yLen) - (hs.flushedY + hs.yLen)) +
          7 * ((hs'.flushedZ + hs'.zLen) - (hs.flushedZ + hs.zLen)) +
          11 * (hs.jP1 - hs'.jP1) +
          45 * (hs'.midFlushes - hs.midFlushes) +
          2 * (hs'.flushedZBlocks - hs.flushedZBlocks) *
            (mm.time fVal + 175 * (fVal * fVal)) := by
  classical
  have hf_pos : 0 < fVal := hfVal ▸ wg.freq_pos rIdx hr_lt
  have hf_le_n : fVal ≤ n := hfVal ▸ by have := wg.start_add_le rIdx hr_lt; omega
  have hn_pos : 1 ≤ n := by omega
  have hf_sq_le : fVal * fVal ≤ n * n := Nat.mul_le_mul hf_le_n hf_le_n
  have hfit_f : matBase + 3 * (fVal * fVal) + fVal + 2 < 2 ^ w := by omega
  have hd_le : d ≤ n := wg.hd_le
  have h1f : 1 < 2 ^ w := by omega
  have h0f : 0 < 2 ^ w := by omega
  have hw_pos : w ≠ 0 := by intro hw0; subst hw0; simp at h1f
  have hnf : n < 2 ^ w := by have : n ≤ n * n := Nat.le_mul_self n; omega
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  let fi := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
  let sti := wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt)
  have hfi_pos : 1 ≤ fi := wg.freq_pos iVal hi_lt
  have hsti_le : sti + fi ≤ n := wg.start_add_le iVal hi_lt
  have hfr_f : freqBase + iVal < 2 ^ w := by omega
  have hfi_f : fi < 2 ^ w := by omega
  have hff : fVal < 2 ^ w := by omega
  have hif : iVal < 2 ^ w := by omega
  have hi1f : iVal + 1 < 2 ^ w := by omega
  have hreadFi : u.mem (freqBase + iVal) = .inl fi := by
    rw [hs.hMemPres _ (by omega)]; exact wg.freq_mem iVal hi_lt
  -- Step 1: `loadCnt` (`2` steps)
  have sL1 := RealExecWithin.wAdd (w := w) u rAddr rFreq rI hs.hFix.hrFr hs.hrI
    (by omega) hif hfr_f
  let u0 := u.set rAddr (.inl (freqBase + iVal))
  have sL2 := RealExecWithin.load (w := w) u0 rCnt rAddr (by dsimp only [u0]; rw [real_set_eq])
    hfr_f (by change Algebraic.admissible w (u.mem (freqBase + iVal)) = true
              rw [hreadFi]; simp [Algebraic.admissible, hfi_f])
  let u1 := u0.set rCnt (u0.mem (freqBase + iVal))
  have hu1Cnt : u1.regs rCnt = .inl fi := by
    dsimp only [u1]; rw [real_set_eq]; exact hreadFi
  have eu1 : RealExecWithin w loadCnt u u1 2 := sL1.seq sL2
  have hu1Eq : ∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rCnt → u1.regs k = u.regs k :=
    fun k h1 h2 => by dsimp only [u1, u0]; rw [real_set_ne _ _ h2, real_set_ne _ _ h1]
  have h1Mem : u1.mem = u.mem := rfl
  have h1Fix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u1 :=
    hs.hFix.of_agree fun k hk => hu1Eq k (by intro h; subst h; simp at hk)
      (by intro h; subst h; simp at hk)
  have h1I : u1.regs rI = .inl iVal := by
    rw [hu1Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hs.hrI]
  by_cases hskip : fVal < fi
  · have hcond : (RealCond.wLt rF rCnt).eval w u1 = some true := by
      rw [RealCond.wLt_eval u1 rF rCnt h1Fix.hrF hu1Cnt hff hfi_f]; simp [hskip]
    have hnop := RealExecWithin.copy (w := w) u1 rZero rZero
      (by rw [h1Fix.hr0]; simp [Algebraic.admissible, h0f])
    let u2 := u1.set rZero (u1.regs rZero)
    have h2I : u2.regs rI = .inl iVal := by dsimp only [u2]; rw [real_set_ne, h1I]
    have h2One : u2.regs rOne = .inl 1 := by dsimp only [u2]; rw [real_set_ne, h1Fix.hr1]
    have hinc := RealExecWithin.wAdd (w := w) u2 rI rI rOne h2I h2One hif h1f hi1f
    let v := u2.set rI (.inl (iVal + 1))
    have hvI : v.regs rI = .inl (iVal + 1) := by dsimp only [v]; rw [real_set_eq]
    have hvEq : ∀ k : Fin (totalRegs r),
        k ≠ rAddr → k ≠ rCnt → k ≠ rZero → k ≠ rI → v.regs k = u.regs k :=
      fun k h1 h2 h3 h4 => by
        dsimp only [v, u2]; rw [real_set_ne _ _ h4, real_set_ne _ _ h3, hu1Eq k h1 h2]
    have hvZero : v.regs rZero = .inl 0 := by
      dsimp only [v, u2]; rw [real_set_ne, real_set_eq, h1Fix.hr0]
    have hvMem : v.mem = u.mem := rfl
    have hvExec : RealExecWithin w (iBody mm) u v 5 := by
      rw [iBody_eq]
      exact (eu1.seq ((RealExecWithin.branch_pos hcond hnop).seq hinc)).mono (by omega)
    obtain ⟨t, ht, hEx⟩ := hvExec
    have hvJP : v.regs rJP1 = .inl hs.jP1 := by
      rw [hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), hs.hrJP1]
    have hvYL : v.regs rYLen = .inl hs.yLen := by
      rw [hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), hs.hrYLen]
    have hvZL : v.regs rZLen = .inl hs.zLen := by
      rw [hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), hs.hrZLen]
    have hvOut : v.regs rOut = u.regs rOut :=
      hvEq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])
    have hpos_le : realPosAt wg iVal ≤ realPosAt wg (iVal + 1) := realPosAt_le_succ wg iVal
    let hs' : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt xMem xOut wg (iVal + 1) v :=
      { hFix := hs.hFix.of_agree fun k hk => by
          by_cases hk0 : k = rZero
          · subst hk0; rw [hvZero, hs.hFix.hr0]
          · exact hvEq k (by intro h; subst h; simp at hk)
              (by intro h; subst h; simp at hk) hk0 (by intro h; subst h; simp at hk)
        hrI := hvI
        jP1 := hs.jP1
        yLen := hs.yLen
        zLen := hs.zLen
        hrJP1 := hvJP
        hrYLen := hvYL
        hrZLen := hvZL
        hMemPres := fun a ha => by rw [hvMem]; exact hs.hMemPres a ha
        hOutValid := hvOut ▸ hs.hOutValid
        hOutMono := fun h => hvOut ▸ hs.hOutMono h
        hOutSound := fun h => hs.hOutSound (hvOut ▸ h)
        hjP1_le := hs.hjP1_le
        hPtr := fun j hj hlo i' hi' hge => hs.hPtr j hj hlo i' hi' (by omega)
        hyLen_cap := hs.hyLen_cap
        hYValid := fun t ht => by rw [hvMem]; exact hs.hYValid t ht
        hZValid := fun t ht => by rw [hvMem]; exact hs.hZValid t ht
        batchStart := hs.batchStart
        hBatchLe := by have := hs.hBatchLe; omega
        hFlushedComp := fun i' hi' hlt hfle hex => hvOut ▸ hs.hFlushedComp i' hi' hlt hfle hex
        hBatchY := fun i' hi' hlo hhi hfle y hy => by
          have hne : i' ≠ iVal := by intro heq; subst heq; exact absurd hfle (by omega)
          simpa only [hvMem] using hs.hBatchY i' hi' hlo (by omega) hfle y hy
        hBatchZ := fun i' hi' hlo hhi hfle z hz => by
          have hne : i' ≠ iVal := by intro heq; subst heq; exact absurd hfle (by omega)
          simpa only [hvMem] using hs.hBatchZ i' hi' hlo (by omega) hfle z hz
        flushedY := hs.flushedY
        flushedZ := hs.flushedZ
        midFlushes := hs.midFlushes
        flushedZBlocks := hs.flushedZBlocks
        hYTotal := hs.hYTotal.trans hpos_le
        hZTotal := hs.hZTotal
        hFlushY := hs.hFlushY
        hFlushPair := hs.hFlushPair
        hZBlocks := hs.hZBlocks }
    refine ⟨v, t, hs', hEx, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by dsimp only [hs']; omega⟩
  · -- Active class `fi ≤ fVal`: run `packAndMatch mm`
    have hfi_le : fi ≤ fVal := Nat.le_of_not_lt hskip
    have hcond : (RealCond.wLt rF rCnt).eval w u1 = some false := by
      rw [RealCond.wLt_eval u1 rF rCnt h1Fix.hrF hu1Cnt hff hfi_f]; simp [hskip]
    let Xvec : Fin fVal → Fin n := fun a =>
      ⟨wg.perm[wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a.val]'(by
          have := wg.start_add_le rIdx hr_lt; omega),
        hperm_bound _ (List.getElem_mem _)⟩
    have hX_eq : ∀ a : Fin fVal, xMem (xBase + a.val) = .inl (Xvec a).val := fun a => by
      dsimp [Xvec]; rw [hxBase, Nat.add_assoc]
      exact wg.perm_mem (wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + a.val) (by
        have := wg.start_add_le rIdx hr_lt; omega)
    have hX_wt : ∀ a : Fin fVal, wt (Xvec a) = wVal := by
      intro a
      obtain ⟨hv, hwt⟩ := wg.slice_wt rIdx hr_lt a.val (hfVal ▸ a.isLt)
      simpa [Xvec, hwVal] using hwt
    -- Substep A: `flushIfFull mm`
    have h1YL : u1.regs rYLen = .inl hs.yLen := by
      rw [hu1Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hs.hrYLen]
    have h1ZL : u1.regs rZLen = .inl hs.zLen := by
      rw [hu1Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hs.hrZLen]
    have h1JP : u1.regs rJP1 = .inl hs.jP1 := by
      rw [hu1Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hs.hrJP1]
    have h1Out : u1.regs rOut = u.regs rOut :=
      hu1Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hpos_i_le : realPosAt wg iVal ≤ n := realPosAt_le_n wg iVal
    have hyl_le_n : hs.yLen ≤ n := by have := hs.hYTotal; omega
    have hzl_le_n : hs.zLen ≤ n := by have := hs.hZTotal; omega
    have hyl_f : hs.yLen < 2 ^ w := by omega
    have hsum_f : hs.yLen + fi < 2 ^ w := by
      have : fVal ≤ fVal * fVal := Nat.le_mul_self fVal
      have := hs.hyLen_cap
      omega
    have hflush : ∃ (u2 : RealData (totalRegs r)) (dFl dZB : ℕ)
        (bStart' yLen2 zLen2 flY' flZ' mFl' flZB' : ℕ),
        dFl ≤ 1 ∧ mFl' = hs.midFlushes + dFl ∧ flZB' = hs.flushedZBlocks + dZB ∧
        flY' + yLen2 = hs.flushedY + hs.yLen ∧
        flZ' + zLen2 = hs.flushedZ + hs.zLen ∧
        RealExecWithin w (flushIfFull mm) u1 u2
          (4 + 45 * dFl + 2 * dZB * (mm.time fVal + 175 * (fVal * fVal))) ∧
        FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase u2 ∧
        u2.regs rI = .inl iVal ∧ u2.regs rJP1 = .inl hs.jP1 ∧ u2.regs rCnt = .inl fi ∧
        u2.regs rYLen = .inl yLen2 ∧ u2.regs rZLen = .inl zLen2 ∧
        yLen2 + fi ≤ 2 * fVal ∧
        (∀ a < yBufBase, u2.mem a = xMem a) ∧
        (u2.regs rOut = .inl 0 ∨ u2.regs rOut = .inl 1) ∧
        (xOut = 1 → u2.regs rOut = .inl 1) ∧
        (u2.regs rOut = .inl 1 → xOut = 1 ∨ HasZeroTriangle G wt) ∧
        (∀ t < yLen2, ∃ yVal : ℕ, u2.mem (yBufBase + t) = .inl yVal ∧ yVal < n) ∧
        (∀ t < zLen2, ∃ zVal : ℕ, u2.mem (zBufBase + t) = .inl zVal ∧ zVal < n) ∧
        bStart' ≤ iVal ∧
        (∀ (i' : ℕ) (hi' : i' < d), i' < bStart' →
          wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
          (∃ x y z : Fin n, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
            wt x = wVal ∧ wt y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') ∧
            wt x + wt y + wt z = 0) →
          u2.regs rOut = .inl 1) ∧
        (∀ (i' : ℕ) (hi' : i' < d), bStart' ≤ i' → i' < iVal →
          wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
          ∀ y : Fin n, wt y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') →
            ∃ t < yLen2, u2.mem (yBufBase + t) = .inl y.val) ∧
        (∀ (i' : ℕ) (hi' : i' < d), bStart' ≤ i' → i' < iVal →
          wg.freq[i']'(by rw [wg.freq_len]; exact hi') ≤ fVal →
          ∀ z : Fin n, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt z = 0 →
            ∃ t < zLen2, u2.mem (zBufBase + t) = .inl z.val) ∧
        mFl' * fVal ≤ flY' ∧
        (mFl' = 0 ∨ (mFl' + 1) * fVal < flY' + yLen2 + fi) ∧
        flZB' ≤ flZ' / fVal + mFl' := by
      have sq0 := RealExecWithin.wAdd (w := w) u1 rTmp rYLen rCnt h1YL hu1Cnt hyl_f hfi_f hsum_f
      let q0 := u1.set rTmp (.inl (hs.yLen + fi))
      have h0Tmp : q0.regs rTmp = .inl (hs.yLen + fi) := by dsimp only [q0]; rw [real_set_eq]
      have h0Mem : q0.mem = u.mem := rfl
      have h0Fix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase q0 :=
        h1Fix.of_agree fun k hk => by
          dsimp only [q0]; rw [real_set_ne _ _ (by intro h; subst h; simp at hk)]
      have h02F : fVal + fVal < 2 ^ w := by omega
      have h0YL : q0.regs rYLen = .inl hs.yLen := by dsimp only [q0]; rw [real_set_ne, h1YL]
      have h0ZL : q0.regs rZLen = .inl hs.zLen := by dsimp only [q0]; rw [real_set_ne, h1ZL]
      have h0Out : q0.regs rOut = u.regs rOut := by dsimp only [q0]; rw [real_set_ne, h1Out]
      by_cases hfull : fVal + fVal < hs.yLen + fi
      · have hcondF : (RealCond.wLt rTwoF rTmp).eval w q0 = some true := by
          rw [RealCond.wLt_eval q0 rTwoF rTmp h0Fix.hr2F h0Tmp h02F hsum_f]; simp [hfull]
        let Yvec : Fin hs.yLen → Fin n := fun j =>
          ⟨(hs.hYValid j.val j.isLt).choose, (hs.hYValid j.val j.isLt).choose_spec.2⟩
        let Zvec : Fin hs.zLen → Fin n := fun k =>
          ⟨(hs.hZValid k.val k.isLt).choose, (hs.hZValid k.val k.isLt).choose_spec.2⟩
        obtain ⟨q1, eq1, h1Frame, h1OutV, h1OutIff, h1MemPres⟩ :=
          exec_callOWF mm q0 G wt Xvec Yvec Zvec hf_pos hs.hyLen_cap (by omega) (by omega)
            (by rw [hxBase]; have := wg.start_add_le rIdx hr_lt; omega) (by omega) (by omega)
            hw_mm hfit_f h0Fix h0YL h0ZL (h0Out ▸ hs.hOutValid)
            (fun a b => by
              have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              rw [h0Mem, hs.hMemPres _ (by have := b.isLt; omega)]
              exact hmAdj a b)
            (fun v => by rw [h0Mem, hs.hMemPres _ (by have := v.isLt; omega)]; exact hmWt v)
            (fun a => by
              rw [h0Mem, hs.hMemPres _ (by
                rw [hxBase]; have := wg.start_add_le rIdx hr_lt; have := a.isLt; omega)]
              exact hX_eq a)
            (fun j => by rw [h0Mem]; exact (hs.hYValid j.val j.isLt).choose_spec.1)
            (fun k => by rw [h0Mem]; exact (hs.hZValid k.val k.isLt).choose_spec.1)
        have sR1 := RealExecWithin.wConst (w := w) (k := 0) q1 rYLen h0f
        let u2a := q1.set rYLen (.inl 0)
        have sR2 := RealExecWithin.wConst (w := w) (k := 0) u2a rZLen h0f
        let u2 := u2a.set rZLen (.inl 0)
        have eu2 : RealExecWithin w flushReset q1 u2 2 := sR1.seq sR2
        have h2Reg : ∀ k : Fin (totalRegs r), k ≠ rYLen → k ≠ rZLen → u2.regs k = q1.regs k :=
          fun k h1 h2 => by dsimp only [u2, u2a]; rw [real_set_ne _ _ h2, real_set_ne _ _ h1]
        have h2Mem : u2.mem = q1.mem := rfl
        have h2YL : u2.regs rYLen = .inl 0 := by dsimp only [u2, u2a]; rw [real_set_ne, real_set_eq]
        have h2ZL : u2.regs rZLen = .inl 0 := by dsimp only [u2]; rw [real_set_eq]
        have hbr : RealExecWithin w (flushIfFull mm) u1 u2
            (4 + 45 * 1 +
              2 * ceilDiv hs.zLen fVal * (mm.time fVal + 175 * (fVal * fVal))) := by
          rw [flushIfFull_eq]
          exact (sq0.seq (RealExecWithin.branch_pos hcondF (eq1.seq eu2))).mono (by omega)
        have hu2Out : u2.regs rOut = q1.regs rOut :=
          h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hzb_le : hs.flushedZBlocks + ceilDiv hs.zLen fVal ≤
            (hs.flushedZ + hs.zLen) / fVal + (hs.midFlushes + 1) := by
          have h1 := ceilDiv_le_div_add_one (m := hs.zLen) hf_pos
          have h2 : hs.flushedZ / fVal + hs.zLen / fVal ≤
              (hs.flushedZ + hs.zLen) / fVal := by
            rw [Nat.add_div hf_pos]; split_ifs <;> omega
          have h3 := hs.hZBlocks
          omega
        have hflY_ge : (hs.midFlushes + 1) * fVal ≤ hs.flushedY + hs.yLen := by
          rw [Nat.add_mul, Nat.one_mul]; have := hs.hFlushY; omega
        have hfl_pair :
            (hs.midFlushes + 1 + 1) * fVal < hs.flushedY + hs.yLen + 0 + fi := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
          have := hs.hFlushY; omega
        refine ⟨u2, 1, ceilDiv hs.zLen fVal, iVal, 0, 0,
          hs.flushedY + hs.yLen, hs.flushedZ + hs.zLen,
          hs.midFlushes + 1, hs.flushedZBlocks + ceilDiv hs.zLen fVal,
          le_rfl, rfl, rfl, by omega, by omega, hbr,
          h0Fix.of_agree fun k hk => by
            rw [h2Reg k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk),
              h1Frame k (by rw [callerRegs_eq]; omega) (by intro h; subst h; simp at hk)],
          by rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            h1Frame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]),
            real_set_ne, h1I],
          by rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            h1Frame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]),
            real_set_ne, h1JP],
          by rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
            h1Frame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]),
            real_set_ne, hu1Cnt],
          h2YL, h2ZL, by omega,
          fun a ha => by rw [h2Mem, h1MemPres a (by omega), h0Mem]; exact hs.hMemPres a ha,
          hu2Out ▸ h1OutV,
          fun h => by rw [hu2Out, h1OutIff, h0Out]; exact Or.inl (hs.hOutMono h),
          fun h => ?_,
          fun t ht => absurd ht (Nat.not_lt_zero _),
          fun t ht => absurd ht (Nat.not_lt_zero _),
          le_rfl, fun i' hi' hlt hfle hex => ?_,
          fun _ _ hlo hhi => by omega, fun _ _ hlo hhi => by omega,
          hflY_ge, Or.inr hfl_pair, hzb_le⟩
        · rw [hu2Out, h1OutIff, h0Out] at h
          rcases h with h | ⟨a, b, c, h1, h2, h3, h4⟩
          · exact hs.hOutSound h
          · exact Or.inr ⟨Xvec a, Yvec b, Zvec c, h1, h2, h3, by rw [hX_wt a]; exact h4⟩
        · by_cases hpre : i' < hs.batchStart
          · rw [hu2Out, h1OutIff, h0Out]; exact Or.inl (hs.hFlushedComp i' hi' hpre hfle hex)
          · obtain ⟨x, y, z, h1, h2, h3, hwx, hwy, hsum⟩ := hex
            obtain ⟨rx, hrx, offx, hoffx, hmemx, hwtx⟩ := wg.exists_pos_of_vertex x
            have hrx_eq : rx = rIdx := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rx rIdx
                  (by rw [wg.uniqW_len]; exact hrx) (by rw [wg.uniqW_len]; exact hr_lt) hlt'
                linarith
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rIdx rx
                  (by rw [wg.uniqW_len]; exact hr_lt) (by rw [wg.uniqW_len]; exact hrx) hgt'
                linarith
            have hoffx' : offx < fVal := by rw [hfVal]; simpa [hrx_eq] using hoffx
            have hx_eq : Xvec ⟨offx, hoffx'⟩ = x := by
              apply Fin.ext
              have hxe := hX_eq ⟨offx, hoffx'⟩
              have hst_eq : wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) =
                  wg.start[rx]'(by rw [wg.start_len]; exact hrx) := by simp [hrx_eq]
              rw [hxBase, Nat.add_assoc, hst_eq, hmemx] at hxe
              exact Sum.inl.inj hxe.symm
            obtain ⟨ty, hty, hmemy⟩ := hs.hBatchY i' hi' (by omega) hlt hfle y hwy
            have hy_eq : Yvec ⟨ty, hty⟩ = y :=
              Fin.ext <| Sum.inl.inj ((hs.hYValid ty hty).choose_spec.1.symm.trans hmemy)
            obtain ⟨tz, htz, hmemz⟩ :=
              hs.hBatchZ i' hi' (by omega) hlt hfle z (by rw [← hwx, ← hwy]; exact hsum)
            have hz_eq : Zvec ⟨tz, htz⟩ = z :=
              Fin.ext <| Sum.inl.inj ((hs.hZValid tz htz).choose_spec.1.symm.trans hmemz)
            rw [hu2Out, h1OutIff]
            refine Or.inr ⟨⟨offx, hoffx'⟩, ⟨ty, hty⟩, ⟨tz, htz⟩, ?_, ?_, ?_, ?_⟩
            · rwa [hx_eq, hy_eq]
            · rwa [hy_eq, hz_eq]
            · rwa [hx_eq, hz_eq]
            · rw [hy_eq, hz_eq, ← hwx]; exact hsum
      · have hcondF : (RealCond.wLt rTwoF rTmp).eval w q0 = some false := by
          rw [RealCond.wLt_eval q0 rTwoF rTmp h0Fix.hr2F h0Tmp h02F hsum_f]; simp [hfull]
        have hnop := RealExecWithin.copy (w := w) q0 rZero rZero
          (by rw [h0Fix.hr0]; simp [Algebraic.admissible, h0f])
        let u2 := q0.set rZero (q0.regs rZero)
        have h2Mem : u2.mem = u.mem := rfl
        have hbr : RealExecWithin w (flushIfFull mm) u1 u2 4 := by
          rw [flushIfFull_eq]
          exact (sq0.seq (RealExecWithin.branch_neg hcondF hnop)).mono (by omega)
        have h2Eq : ∀ k : Fin (totalRegs r), k ≠ rZero → k ≠ rTmp → u2.regs k = u1.regs k :=
          fun k h1 h2 => by dsimp only [u2, q0]; rw [real_set_ne _ _ h1, real_set_ne _ _ h2]
        have h2Zero : u2.regs rZero = .inl 0 := by
          dsimp only [u2]; rw [real_set_eq, h0Fix.hr0]
        have h2YL : u2.regs rYLen = .inl hs.yLen := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1YL]
        have h2ZL : u2.regs rZLen = .inl hs.zLen := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1ZL]
        have h2Out : u2.regs rOut = u.regs rOut := by
          rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1Out]
        refine ⟨u2, 0, 0, hs.batchStart, hs.yLen, hs.zLen, hs.flushedY, hs.flushedZ,
          hs.midFlushes, hs.flushedZBlocks, Nat.zero_le 1, rfl, rfl, rfl, rfl,
          by simpa using hbr,
          h0Fix.of_agree fun k hk => by
            by_cases hk0 : k = rZero
            · subst hk0; rw [h2Zero, h0Fix.hr0]
            · dsimp only [u2]; rw [real_set_ne _ _ hk0],
          by rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1I],
          by rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h1JP],
          by rw [h2Eq _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hu1Cnt],
          h2YL, h2ZL, by omega,
          fun a ha => by rw [h2Mem]; exact hs.hMemPres a ha,
          h2Out ▸ hs.hOutValid, fun h => h2Out ▸ hs.hOutMono h,
          fun h => hs.hOutSound (h2Out ▸ h),
          fun t ht => by rw [h2Mem]; exact hs.hYValid t ht,
          fun t ht => by rw [h2Mem]; exact hs.hZValid t ht,
          hs.hBatchLe,
          fun i' hi' hlt hfle hex => h2Out ▸ hs.hFlushedComp i' hi' hlt hfle hex,
          fun i' hi' hlo hhi hfle y hy => by
            simpa only [h2Mem] using hs.hBatchY i' hi' hlo hhi hfle y hy,
          fun i' hi' hlo hhi hfle z hz => by
            simpa only [h2Mem] using hs.hBatchZ i' hi' hlo hhi hfle z hz,
          hs.hFlushY, hs.hFlushPair.imp id (fun h => by omega), hs.hZBlocks⟩
    obtain ⟨u2, dFl, dZB, bStart', yLen2, zLen2, flY', flZ', mFl', flZB', hdFl, hmFl', hflZB',
      hflY_eq, hflZ_eq, eu2, h2Fix, h2I, h2JP, h2Cnt, h2YL, h2ZL, h2YCap, h2MemPres, h2OutV,
      h2OutMono, h2OutSound, h2YVal, h2ZVal, h2BLe, h2FlComp, h2BY, h2BZ, h2FlY, h2FlPair,
      h2ZBlk⟩ := hflush
    -- Substep B: `copyYPrep` + `copySlice` + `copyYAndWi`
    have hyLen2_fi_le_n : yLen2 + fi ≤ n := by
      have h1 : flY' + yLen2 = hs.flushedY + hs.yLen := hflY_eq
      have h2 : hs.flushedY + hs.yLen ≤ realPosAt wg iVal := hs.hYTotal
      have h3 : realPosAt wg iVal + fi = realPosAt wg (iVal + 1) :=
        (realPosAt_succ wg hi_lt).symm
      have h4 : realPosAt wg (iVal + 1) ≤ n := realPosAt_le_n wg (iVal + 1)
      omega
    have hreadSti : u2.mem (startBase + iVal) = .inl sti := by
      rw [h2MemPres _ (by omega)]; exact wg.start_mem iVal hi_lt
    have hst_f : sti < 2 ^ w := by omega
    have hst_addr_f : startBase + iVal < 2 ^ w := by omega
    have hsrcY_f : permBase + sti < 2 ^ w := by omega
    have hdstY_f : yBufBase + yLen2 < 2 ^ w := by omega
    have h2St_f : startBase < 2 ^ w := by omega
    have h2Perm_f : permBase < 2 ^ w := by omega
    have h2YB_f : yBufBase < 2 ^ w := by omega
    have h2YL_f : yLen2 < 2 ^ w := by omega
    have cY1 := RealExecWithin.wAdd (w := w) u2 rAddr rStart rI h2Fix.hrSt h2I
      h2St_f hif hst_addr_f
    let u3a := u2.set rAddr (.inl (startBase + iVal))
    have cY2 := RealExecWithin.load (w := w) u3a rVal rAddr (by dsimp only [u3a]; rw [real_set_eq])
      hst_addr_f (by change Algebraic.admissible w (u2.mem (startBase + iVal)) = true
                     rw [hreadSti]; simp [Algebraic.admissible, hst_f])
    let u3b := u3a.set rVal (u3a.mem (startBase + iVal))
    have h3bPerm : u3b.regs rPerm = .inl permBase := by
      dsimp only [u3b, u3a]; rw [real_set_ne, real_set_ne, h2Fix.hrPerm]
    have h3bVal : u3b.regs rVal = .inl sti := by
      dsimp only [u3b]; rw [real_set_eq]; exact hreadSti
    have cY3 := RealExecWithin.wAdd (w := w) u3b rSrc rPerm rVal h3bPerm h3bVal
      h2Perm_f hst_f hsrcY_f
    let u3c := u3b.set rSrc (.inl (permBase + sti))
    have h3cYB : u3c.regs rYBuf = .inl yBufBase := by
      dsimp only [u3c, u3b, u3a]; rw [real_set_ne, real_set_ne, real_set_ne, h2Fix.hrYB]
    have h3cYL : u3c.regs rYLen = .inl yLen2 := by
      dsimp only [u3c, u3b, u3a]; rw [real_set_ne, real_set_ne, real_set_ne, h2YL]
    have cY4 := RealExecWithin.wAdd (w := w) u3c rDst rYBuf rYLen h3cYB h3cYL
      h2YB_f h2YL_f hdstY_f
    let u3 := u3c.set rDst (.inl (yBufBase + yLen2))
    have eu3 : RealExecWithin w copyYPrep u2 u3 4 := cY1.seq (cY2.seq (cY3.seq cY4))
    have h3Src : u3.regs rSrc = .inl (permBase + sti) := by
      dsimp only [u3, u3c]; rw [real_set_ne, real_set_eq]
    have h3Dst : u3.regs rDst = .inl (yBufBase + yLen2) := by
      dsimp only [u3]; rw [real_set_eq]
    have h3Mem : u3.mem = u2.mem := rfl
    have h3Reg : ∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rVal → k ≠ rSrc → k ≠ rDst →
        u3.regs k = u2.regs k := fun k h1 h2 h3 h4 => by
      dsimp only [u3, u3c, u3b, u3a]
      rw [real_set_ne _ _ h4, real_set_ne _ _ h3, real_set_ne _ _ h2, real_set_ne _ _ h1]
    have h3One : u3.regs rOne = .inl 1 := by
      rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), h2Fix.hr1]
    have h3Cnt : u3.regs rCnt = .inl fi := by
      rw [h3Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), h2Cnt]
    have hsrcY_adm : ∀ t < fi, ∃ v : ℕ, u3.mem (permBase + sti + t) = .inl v ∧ v < 2 ^ w := by
      intro t ht
      have hlt : sti + t < n := by omega
      have hval_lt : wg.perm[sti + t]'(by omega) < n :=
        hperm_bound _ (List.getElem_mem _)
      refine ⟨wg.perm[sti + t]'(by omega), ?_, by omega⟩
      rw [h3Mem, h2MemPres _ (by omega), Nat.add_assoc]
      exact wg.perm_mem (sti + t) hlt
    obtain ⟨u4, eu4, h4Reg, h4Copied, h4Mod⟩ := exec_copySlice u3 (by omega)
      (by omega : yBufBase + yLen2 + fi + 1 < 2 ^ w) hsrcY_adm h3One h3Src h3Dst h3Cnt
    have h4Eq2 : ∀ k : Fin (totalRegs r),
        k ≠ rAddr → k ≠ rVal → k ≠ rSrc → k ≠ rDst → k ≠ rK → u4.regs k = u2.regs k :=
      fun k h1 h2 h3 h4 h5 => by rw [h4Reg k h1 h2 h5, h3Reg k h1 h2 h3 h4]
    have h4MemPres : ∀ a < yBufBase, u4.mem a = xMem a := fun a ha => by
      rw [h4Mod a (Or.inl (by omega)), h3Mem]; exact h2MemPres a ha
    have h4ZMem : ∀ t < zLen2, u4.mem (zBufBase + t) = u2.mem (zBufBase + t) := fun t ht => by
      rw [h4Mod (zBufBase + t) (Or.inr (by omega)), h3Mem]
    have h4YMemOld : ∀ t < yLen2, u4.mem (yBufBase + t) = u2.mem (yBufBase + t) := fun t ht => by
      rw [h4Mod (yBufBase + t) (Or.inl (by omega)), h3Mem]
    have hreadWi : u4.mem (uniqWBase + iVal) =
        .inr (wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt)) := by
      rw [h4MemPres _ (by omega)]; exact wg.uniqW_mem iVal hi_lt
    have huw_addr_f : uniqWBase + iVal < 2 ^ w := by omega
    have hyLen_add_f : yLen2 + fi < 2 ^ w := by omega
    have huw_f : uniqWBase < 2 ^ w := by omega
    have h4YL : u4.regs rYLen = .inl yLen2 := by
      rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2YL]
    have h4Cnt : u4.regs rCnt = .inl fi := by
      rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Cnt]
    have h4UW : u4.regs rUniqW = .inl uniqWBase := by
      rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Fix.hrUW]
    have h4I : u4.regs rI = .inl iVal := by
      rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2I]
    have h4W : u4.regs rW = .inr wVal := by
      rw [h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Fix.hrW]
    have w1 := RealExecWithin.wAdd (w := w) u4 rYLen rYLen rCnt h4YL h4Cnt
      h2YL_f hfi_f hyLen_add_f
    let u5a := u4.set rYLen (.inl (yLen2 + fi))
    have h5aUW : u5a.regs rUniqW = .inl uniqWBase := by dsimp only [u5a]; rw [real_set_ne, h4UW]
    have h5aI : u5a.regs rI = .inl iVal := by dsimp only [u5a]; rw [real_set_ne, h4I]
    have w2 := RealExecWithin.wAdd (w := w) u5a rAddr rUniqW rI h5aUW h5aI huw_f hif huw_addr_f
    let u5b := u5a.set rAddr (.inl (uniqWBase + iVal))
    have h5b_read : u5b.mem (uniqWBase + iVal) =
        .inr (wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt)) := hreadWi
    have w3 := RealExecWithin.load (w := w) u5b rWj rAddr (by dsimp only [u5b]; rw [real_set_eq])
      huw_addr_f (by rw [h5b_read]; simp [Algebraic.admissible])
    let u5c := u5b.set rWj (u5b.mem (uniqWBase + iVal))
    have h5cW : u5c.regs rW = .inr wVal := by
      dsimp only [u5c, u5b, u5a]; rw [real_set_ne, real_set_ne, real_set_ne, h4W]
    have h5cWj : u5c.regs rWj = .inr (wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt)) := by
      dsimp only [u5c]; rw [real_set_eq]; exact h5b_read
    have w4 := RealExecWithin.rAdd (w := w) u5c rWi rW rWj h5cW h5cWj
    let wiVal := wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt)
    let u5 := u5c.set rWi (.inr wiVal)
    have eu5 : RealExecWithin w copyYAndWi u4 u5 4 := w1.seq (w2.seq (w3.seq w4))
    have h5YL : u5.regs rYLen = .inl (yLen2 + fi) := by
      dsimp only [u5, u5c, u5b, u5a]
      rw [real_set_ne, real_set_ne, real_set_ne, real_set_eq]
    have h5Wi : u5.regs rWi = .inr wiVal := by dsimp only [u5]; rw [real_set_eq]
    have h5Mem : u5.mem = u4.mem := rfl
    have h5Reg : ∀ k : Fin (totalRegs r),
        k ≠ rYLen → k ≠ rAddr → k ≠ rWj → k ≠ rWi → u5.regs k = u4.regs k :=
      fun k h1 h2 h3 h4 => by
        dsimp only [u5, u5c, u5b, u5a]
        rw [real_set_ne _ _ h4, real_set_ne _ _ h3, real_set_ne _ _ h2, real_set_ne _ _ h1]
    have h5Fix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u5 :=
      h2Fix.of_agree fun k hk => by
        rw [h5Reg k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk),
          h4Eq2 k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk)]
    have h5JP : u5.regs rJP1 = .inl hs.jP1 := by
      rw [h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2JP]
    have h5ZL : u5.regs rZLen = .inl zLen2 := by
      rw [h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2ZL]
    have h5MemPres : ∀ a < yBufBase, u5.mem a = xMem a := fun a ha => by
      rw [h5Mem]; exact h4MemPres a ha
    have h5UW : ∀ j (hj : j < d), u5.mem (uniqWBase + j) =
        .inr (wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)) := fun j hj => by
      rw [h5MemPres _ (by omega)]; exact wg.uniqW_mem j hj
    -- Substep C: `decJLoop`
    obtain ⟨u6, jMid, hjMid_le, eu6, h6JP, h6Mem, h6Reg, h6Gt, h6Stop⟩ :=
      exec_decJLoop (w := w) u5 wg.uniqW wg.uniqW_len h5UW (by omega)
        h5Fix.hr0 h5Fix.hr1 h5Fix.hr0R h5Fix.hrUW h5Wi h5JP hs.hjP1_le
    have h6Fix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u6 :=
      h5Fix.of_agree fun k hk => h6Reg k (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk)
    have h6MemPres : ∀ a < yBufBase, u6.mem a = xMem a := fun a ha => by
      rw [h6Mem]; exact h5MemPres a ha
    let hwg6 : RealWeightGroups n d wt permBase uniqWBase freqBase startBase u6.mem :=
      { wg with
        perm_mem := fun i hi => by
          rw [h6MemPres (permBase + i) (by omega)]; exact wg.perm_mem i hi
        uniqW_mem := fun i hi => by
          rw [h6MemPres (uniqWBase + i) (by omega)]; exact wg.uniqW_mem i hi
        freq_mem := fun i hi => by
          rw [h6MemPres (freqBase + i) (by omega)]; exact wg.freq_mem i hi
        start_mem := fun i hi => by
          rw [h6MemPres (startBase + i) (by omega)]; exact wg.start_mem i hi }
    have hpos_mono_j : realPosAt wg jMid ≤ realPosAt wg hs.jP1 := by
      have hstep : ∀ a b, a ≤ b → realPosAt wg a ≤ realPosAt wg b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (realPosAt_le_succ wg _)
      exact hstep jMid hs.jP1 hjMid_le
    have hz_bound6 : zLen2 + realPosAt hwg6 jMid ≤ n := by
      have hpos_eq : realPosAt hwg6 jMid = realPosAt wg jMid := realPosAt_congr hwg6 wg rfl jMid
      rw [hpos_eq]
      have := hs.hZTotal
      omega
    -- Substep D: `matchZ`
    have h6ZL : u6.regs rZLen = .inl zLen2 := by
      rw [h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5ZL]
    have h6Wi : u6.regs rWi = .inr wiVal := by
      rw [h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5Wi]
    obtain ⟨u7, jNew, addedZ, hjNew_le, hadd_pos, eu7, h7JP, h7ZL, h7Reg, h7Pres, h7Valid,
        h7Match, h7Ge⟩ :=
      exec_matchZ u6 wt hwg6 (by omega) (by omega) (by omega) (by omega)
        (hjMid_le.trans hs.hjP1_le) hz_bound6 (by omega : zBufBase + n + 1 < 2 ^ w) h6Fix
        h6JP h6ZL h6Wi
    have h7Fix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u7 :=
      h6Fix.of_agree fun k hk => h7Reg k (Or.inl (by omega))
    have h7I : u7.regs rI = .inl iVal := by
      rw [h7Reg rI (Or.inl (by simp)),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2I]
    have hinc := RealExecWithin.wAdd (w := w) u7 rI rI rOne h7I h7Fix.hr1 hif h1f hi1f
    let v := u7.set rI (.inl (iVal + 1))
    have hvI : v.regs rI = .inl (iVal + 1) := by dsimp only [v]; rw [real_set_eq]
    have hvMem : v.mem = u7.mem := rfl
    have hvReg : ∀ k : Fin (totalRegs r), k ≠ rI → v.regs k = u7.regs k :=
      fun k hk => by dsimp only [v]; rw [real_set_ne _ _ hk]
    have hpack_exec : RealExecWithin w (packAndMatch mm) u1 u7
        (4 + 45 * dFl + 2 * dZB * (mm.time fVal + 175 * (fVal * fVal)) +
          (4 + ((7 * fi + 3) + (4 + ((11 * (hs.jP1 - jMid) + 13) +
            (7 * addedZ + 22)))))) := by
      rw [packAndMatch_eq]
      exact eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq eu7))))
    have hiBody_exec : RealExecWithin w (iBody mm) u v
        (55 + 7 * fi + 7 * addedZ + 11 * (hs.jP1 - jNew) + 45 * dFl +
          2 * dZB * (mm.time fVal + 175 * (fVal * fVal))) := by
      rw [iBody_eq]
      exact (eu1.seq ((RealExecWithin.branch_neg hcond hpack_exec).seq hinc)).mono (by omega)
    obtain ⟨t, ht, hEx⟩ := hiBody_exec
    have hvJP : v.regs rJP1 = .inl jNew := by rw [hvReg _ (by simp [Fin.ext_iff]), h7JP]
    have hvYL : v.regs rYLen = .inl (yLen2 + fi) := by
      rw [hvReg _ (by simp [Fin.ext_iff]), h7Reg _ (Or.inr rfl),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5YL]
    have hvZL : v.regs rZLen = .inl (zLen2 + addedZ) := by
      rw [hvReg _ (by simp [Fin.ext_iff]), h7ZL]
    have hvOut : v.regs rOut = u2.regs rOut := by
      rw [hvReg _ (by simp [Fin.ext_iff]), h7Reg _ (Or.inl (by simp)),
        h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]),
        h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    have hvMemY : ∀ a < zBufBase, v.mem a = u4.mem a := fun a ha => by
      rw [hvMem, h7Pres a (Or.inl (by omega)), h6Mem, h5Mem]
    have hvMemPres : ∀ a < yBufBase, v.mem a = xMem a := fun a ha => by
      rw [hvMemY a (by omega)]; exact h4MemPres a ha
    have hvPtr : ∀ (j : ℕ) (hj : j < d), jNew ≤ j →
        ∀ (i' : ℕ) (hi' : i' < d), iVal + 1 ≤ i' →
          0 < wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') +
            wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) := by
      intro j hj hlo i' hi' hge
      have hwi_lt : wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) <
          wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') :=
        List.pairwise_iff_getElem.mp wg.uniqW_strict iVal i' (by rw [wg.uniqW_len]; exact hi_lt)
          (by rw [wg.uniqW_len]; exact hi') (by omega)
      by_cases hj1 : hs.jP1 ≤ j
      · exact hs.hPtr j hj hj1 i' hi' (by omega)
      · by_cases hj2 : jMid ≤ j
        · have hgt := h6Gt j hj hj2 (by omega)
          dsimp only [wiVal] at hgt
          linarith
        · have heq := h7Ge j hj hlo (by omega)
          dsimp only [hwg6, wiVal] at heq
          linarith
    let hs' : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt xMem xOut wg (iVal + 1) v :=
      { hFix := h7Fix.of_agree fun k hk => hvReg k (by intro h; subst h; simp at hk)
        hrI := hvI
        jP1 := jNew
        yLen := yLen2 + fi
        zLen := zLen2 + addedZ
        hrJP1 := hvJP
        hrYLen := hvYL
        hrZLen := hvZL
        hMemPres := hvMemPres
        hOutValid := hvOut ▸ h2OutV
        hOutMono := fun h => hvOut ▸ h2OutMono h
        hOutSound := fun h => h2OutSound (hvOut ▸ h)
        hjP1_le := hjNew_le.trans (hjMid_le.trans hs.hjP1_le)
        hPtr := hvPtr
        hyLen_cap := h2YCap
        hYValid := fun t ht => by
          rw [hvMemY _ (by omega)]
          by_cases htl : t < yLen2
          · rw [h4YMemOld t htl]; exact h2YVal t htl
          · have hsub : t - yLen2 < fi := by omega
            have haddr : yBufBase + t = yBufBase + yLen2 + (t - yLen2) := by omega
            rw [haddr, h4Copied (t - yLen2) hsub, h3Mem, Nat.add_assoc,
              h2MemPres _ (by omega), wg.perm_mem (sti + (t - yLen2)) (by omega)]
            exact ⟨_, rfl, hperm_bound _ (List.getElem_mem _)⟩
        hZValid := fun t ht => by
          by_cases htl : t < zLen2
          · rw [hvMem, h7Pres (zBufBase + t) (Or.inl (by omega)), h6Mem, h5Mem, h4ZMem t htl]
            exact h2ZVal t htl
          · have hsub : t - zLen2 < addedZ := by omega
            have haddr : zBufBase + t = zBufBase + zLen2 + (t - zLen2) := by omega
            rw [hvMem, haddr]; exact h7Valid (t - zLen2) hsub
        batchStart := bStart'
        hBatchLe := by omega
        hFlushedComp := fun i' hi' hlt hfle hex => hvOut ▸ h2FlComp i' hi' hlt hfle hex
        hBatchY := fun i' hi' hlo hhi hfle y hy => by
          by_cases hieq : i' = iVal
          · obtain ⟨jy, hjy, offy, hoffy, hmemy, hwty⟩ := wg.exists_pos_of_vertex y
            have hy_eq : wg.uniqW[jy]'(by rw [wg.uniqW_len]; exact hjy) =
                wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) := by
              rw [← hwty, hy]; simp [hieq]
            have hjyeq : jy = iVal := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict jy iVal
                  (by rw [wg.uniqW_len]; exact hjy) (by rw [wg.uniqW_len]; exact hi_lt) hlt'
                linarith
              · have := List.pairwise_iff_getElem.mp wg.uniqW_strict iVal jy
                  (by rw [wg.uniqW_len]; exact hi_lt) (by rw [wg.uniqW_len]; exact hjy) hgt'
                linarith
            subst hjyeq
            refine ⟨yLen2 + offy, by omega, ?_⟩
            rw [hvMemY _ (by omega), ← Nat.add_assoc, h4Copied offy hoffy, h3Mem,
              Nat.add_assoc, h2MemPres _ (by omega)]
            exact hmemy
          · obtain ⟨t, ht, hmemt⟩ := h2BY i' hi' hlo (by omega) hfle y hy
            refine ⟨t, by omega, ?_⟩
            rw [hvMemY _ (by omega), h4YMemOld t ht]; exact hmemt
        hBatchZ := fun i' hi' hlo hhi hfle z hz => by
          by_cases hieq : i' = iVal
          · obtain ⟨jz, hjz, offz, hoffz, hmemz, hwtz⟩ := wg.exists_pos_of_vertex z
            have hz' : wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) + wt z = 0 := by
              have hwi : wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') =
                  wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) := by simp [hieq]
              linarith
            have hsum_jz :
                wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
                  wg.uniqW[jz]'(by rw [wg.uniqW_len]; exact hjz) = 0 := by
              rw [← hwtz]; exact hz'
            have hjz_lt_mid : jz < jMid := by
              by_contra hge
              push Not at hge
              by_cases hj1 : hs.jP1 ≤ jz
              · have := hs.hPtr jz hjz hj1 iVal hi_lt le_rfl
                linarith
              · have := h6Gt jz hjz hge (by omega)
                dsimp only [wiVal] at this
                linarith
            obtain ⟨_, _, haddEq, hmemCopy⟩ :=
              h7Match jz hjz hjz_lt_mid (by dsimp only [wiVal]; linarith) h6Stop
            refine ⟨zLen2 + offz, by dsimp only [hwg6] at haddEq; omega, ?_⟩
            rw [hvMem, ← Nat.add_assoc, hmemCopy offz hoffz, h6MemPres _ (by
              dsimp only [hwg6]; have := wg.start_add_le jz hjz; omega)]
            exact hmemz
          · obtain ⟨t, ht, hmemt⟩ := h2BZ i' hi' hlo (by omega) hfle z hz
            refine ⟨t, by omega, ?_⟩
            rw [hvMem, h7Pres (zBufBase + t) (Or.inl (by omega)), h6Mem, h5Mem, h4ZMem t ht]
            exact hmemt
        flushedY := flY'
        flushedZ := flZ'
        midFlushes := mFl'
        flushedZBlocks := flZB'
        hYTotal := by
          rw [realPosAt_succ wg hi_lt]
          have hfi_eq : fi = wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt) := rfl
          have := hs.hYTotal; omega
        hZTotal := by
          have hadd_le : addedZ + realPosAt wg jNew ≤ realPosAt wg jMid := by
            simpa only [realPosAt_congr hwg6 wg rfl] using hadd_pos
          have := hs.hZTotal
          omega
        hFlushY := h2FlY
        hFlushPair := by rw [← Nat.add_assoc]; exact h2FlPair
        hZBlocks := h2ZBlk }
    refine ⟨v, t, hs', hEx, by dsimp only [hs']; omega,
      by dsimp only [hs']; omega, by dsimp only [hs']; omega,
      by dsimp only [hs']; omega, by dsimp only [hs']; omega, ?_⟩
    dsimp only [hs']
    have hdy : flY' + (yLen2 + fi) - (hs.flushedY + hs.yLen) = fi := by omega
    have hdz : flZ' + (zLen2 + addedZ) - (hs.flushedZ + hs.zLen) = addedZ := by omega
    have hdfl : mFl' - hs.midFlushes = dFl := by omega
    have hdzb : flZB' - hs.flushedZBlocks = dZB := by omega
    rw [hdy, hdz, hdfl, hdzb]
    exact ht

/-- Main certified execution theorem for `RealProcess.code mm` over `Algebraic.real`: processes
weight class `rIdx < d` (`wVal = uniqW[rIdx]`, `fVal = freq[rIdx]`) in
`≤ 4 * (n / fVal) * mm.time fVal + 700 * n * fVal + 150 * n` unit-time instructions, preserving
all memory `< yBufBase` and all protocol registers `rN .. rR`. -/
theorem exec {r w n adjBase wtBase d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx : ℕ}
    (mm : RealMMCallee r) (x : RealData (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℝ)
    (wg : RealWeightGroups n d wt permBase uniqWBase freqBase startBase x.mem)
    (hr_lt : rIdx < d)
    (hadj_lt : adjBase + n * n ≤ yBufBase) (hwt_lt : wtBase + n ≤ yBufBase)
    (hperm_lt : permBase + n ≤ yBufBase) (hUW_lt : uniqWBase + d ≤ yBufBase)
    (hFr_lt : freqBase + d ≤ yBufBase) (hSt_lt : startBase + d ≤ yBufBase)
    (hyz : yBufBase + n ≤ zBufBase) (hzm : zBufBase + n ≤ matBase)
    (hfit_mat : matBase + 3 * (n * n) + n + 2 < 2 ^ w)
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (n * n) + n + 2) ≤ w)
    (hrN : x.regs rN = .inl n) (hrAdj : x.regs rAdj = .inl adjBase)
    (hrWt : x.regs rWt = .inl wtBase) (hrD : x.regs rD = .inl d)
    (hrPerm : x.regs rPerm = .inl permBase) (hrUW : x.regs rUniqW = .inl uniqWBase)
    (hrFr : x.regs rFreq = .inl freqBase) (hrSt : x.regs rStart = .inl startBase)
    (hrYB : x.regs rYBuf = .inl yBufBase) (hrZB : x.regs rZBuf = .inl zBufBase)
    (hrMat : x.regs rMat = .inl matBase) (hrR : x.regs rR = .inl rIdx)
    (hrOut : x.regs rOut = .inl 0 ∨ x.regs rOut = .inl 1)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; .inl (if G.Adj a b then 1 else 0))
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = .inr (wt v)) :
    let wVal := wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt)
    let fVal := wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt)
    ∃ y : RealData (totalRegs r),
      RealExecWithin w (code mm) x y
        (4 * (n / fVal) * mm.time fVal + 700 * n * fVal + 150 * n) ∧
      y.regs rN = .inl n ∧ y.regs rAdj = .inl adjBase ∧ y.regs rWt = .inl wtBase ∧
      y.regs rD = .inl d ∧ y.regs rPerm = .inl permBase ∧
      y.regs rUniqW = .inl uniqWBase ∧ y.regs rFreq = .inl freqBase ∧
      y.regs rStart = .inl startBase ∧ y.regs rYBuf = .inl yBufBase ∧
      y.regs rZBuf = .inl zBufBase ∧ y.regs rMat = .inl matBase ∧ y.regs rR = .inl rIdx ∧
      (y.regs rOut = .inl 0 ∨ y.regs rOut = .inl 1) ∧
      (x.regs rOut = .inl 1 → y.regs rOut = .inl 1) ∧
      (y.regs rOut = .inl 1 → x.regs rOut = .inl 1 ∨ HasZeroTriangle G wt) ∧
      (HasZeroAtWeight G wt wVal fVal → y.regs rOut = .inl 1) ∧
      ∀ a < yBufBase, y.mem a = x.mem a := by
  classical
  intro wVal fVal
  have hf_pos : 0 < fVal := wg.freq_pos rIdx hr_lt
  have hf_le_n : fVal ≤ n := by have := wg.start_add_le rIdx hr_lt; omega
  have hn_pos : 1 ≤ n := by omega
  have hf_sq_le : fVal * fVal ≤ n * n := Nat.mul_le_mul hf_le_n hf_le_n
  have hfit_f : matBase + 3 * (fVal * fVal) + fVal + 2 < 2 ^ w := by omega
  have hw_mm_f : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))).trans hw_mm
  let stR := wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt)
  let xBase := permBase + stR
  have hxBase_le : xBase + fVal ≤ yBufBase := by
    dsimp only [xBase, stR]; have := wg.start_add_le rIdx hr_lt; omega
  -- Phase 1: `setup` (15 instructions)
  have h1f : 1 < 2 ^ w := by omega
  have h0f : 0 < 2 ^ w := by omega
  have hnf : n < 2 ^ w := by have : n ≤ n * n := Nat.le_mul_self n; omega
  have hdf : d < 2 ^ w := by have := wg.hd_le; omega
  have huwf : uniqWBase < 2 ^ w := by omega
  have hfrf : freqBase < 2 ^ w := by omega
  have hstf : startBase < 2 ^ w := by omega
  have hpf : permBase < 2 ^ w := by omega
  have hrf : rIdx < 2 ^ w := by omega
  have hff : fVal < 2 ^ w := by omega
  have h2ff : fVal + fVal < 2 ^ w := by
    have : fVal ≤ fVal * fVal := Nat.le_mul_self fVal; omega
  have hstRf : stR < 2 ^ w := by have := wg.start_add_le rIdx hr_lt; omega
  have hxBf : xBase < 2 ^ w := by omega
  have huwRf : uniqWBase + rIdx < 2 ^ w := by omega
  have hfrRf : freqBase + rIdx < 2 ^ w := by omega
  have hstRf_addr : startBase + rIdx < 2 ^ w := by omega
  have hreadW : x.mem (uniqWBase + rIdx) = .inr wVal := wg.uniqW_mem rIdx hr_lt
  have hreadF : x.mem (freqBase + rIdx) = .inl fVal := wg.freq_mem rIdx hr_lt
  have hreadSt : x.mem (startBase + rIdx) = .inl stR := wg.start_mem rIdx hr_lt
  have a1 := RealExecWithin.wConst (w := w) (k := 0) x rZero h0f
  let s1 := x.set rZero (.inl 0)
  have a2 := RealExecWithin.wConst (w := w) (k := 1) s1 rOne h1f
  let s2 := s1.set rOne (.inl 1)
  have a3 := RealExecWithin.rZeroConst (w := w) s2 rZeroR
  let s3 := s2.set rZeroR (.inr 0)
  have a4 := RealExecWithin.wAdd (w := w) s3 rAddr rUniqW rR
    (by dsimp only [s3, s2, s1]; rw [real_set_ne, real_set_ne, real_set_ne, hrUW])
    (by dsimp only [s3, s2, s1]; rw [real_set_ne, real_set_ne, real_set_ne, hrR])
    huwf hrf huwRf
  let s4 := s3.set rAddr (.inl (uniqWBase + rIdx))
  have a5 := RealExecWithin.load (w := w) s4 rW rAddr (by dsimp only [s4]; rw [real_set_eq])
    huwRf (by change Algebraic.admissible w (x.mem (uniqWBase + rIdx)) = true
              rw [hreadW]; simp [Algebraic.admissible])
  let s5 := s4.set rW (s4.mem (uniqWBase + rIdx))
  have a6 := RealExecWithin.wAdd (w := w) s5 rAddr rFreq rR
    (by dsimp only [s5, s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrFr])
    (by dsimp only [s5, s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrR])
    hfrf hrf hfrRf
  let s6 := s5.set rAddr (.inl (freqBase + rIdx))
  have a7 := RealExecWithin.load (w := w) s6 rF rAddr (by dsimp only [s6]; rw [real_set_eq])
    hfrRf (by change Algebraic.admissible w (x.mem (freqBase + rIdx)) = true
              rw [hreadF]; simp [Algebraic.admissible, hff])
  let s7 := s6.set rF (s6.mem (freqBase + rIdx))
  have hs7F : s7.regs rF = .inl fVal := by dsimp only [s7]; rw [real_set_eq]; exact hreadF
  have a8 := RealExecWithin.wAdd (w := w) s7 rTwoF rF rF hs7F hs7F hff hff h2ff
  let s8 := s7.set rTwoF (.inl (fVal + fVal))
  have a9 := RealExecWithin.wAdd (w := w) s8 rAddr rStart rR
    (by dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, hrSt])
    (by dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, hrR])
    hstf hrf hstRf_addr
  let s9 := s8.set rAddr (.inl (startBase + rIdx))
  have a10 := RealExecWithin.load (w := w) s9 rVal rAddr (by dsimp only [s9]; rw [real_set_eq])
    hstRf_addr (by change Algebraic.admissible w (x.mem (startBase + rIdx)) = true
                   rw [hreadSt]; simp [Algebraic.admissible, hstRf])
  let s10 := s9.set rVal (s9.mem (startBase + rIdx))
  have a11 := RealExecWithin.wAdd (w := w) s10 rXBase rPerm rVal
    (by dsimp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrPerm])
    (by dsimp only [s10]; rw [real_set_eq]; exact hreadSt) hpf hstRf hxBf
  let s11 := s10.set rXBase (.inl xBase)
  have a12 := RealExecWithin.wConst (w := w) (k := 0) s11 rI h0f
  let s12 := s11.set rI (.inl 0)
  have hs12D : s12.regs rD = .inl d := by
    dsimp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
      real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, hrD]
  have a13 := RealExecWithin.copy (w := w) s12 rJP1 rD
    (by rw [hs12D]; simp [Algebraic.admissible, hdf])
  let s13 := s12.set rJP1 (s12.regs rD)
  have a14 := RealExecWithin.wConst (w := w) (k := 0) s13 rYLen h0f
  let s14 := s13.set rYLen (.inl 0)
  have a15 := RealExecWithin.wConst (w := w) (k := 0) s14 rZLen h0f
  let u0 := s14.set rZLen (.inl 0)
  have eu0 : RealExecWithin w setup x u0 15 := by
    rw [setup_eq]
    exact a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq (a8.seq
      (a9.seq (a10.seq (a11.seq (a12.seq (a13.seq (a14.seq a15)))))))))))))
  have hu0_keep : ∀ k : Fin (totalRegs r), k.val ≤ 12 → u0.regs k = x.regs k := by
    intro k hk
    dsimp only [u0, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    rw [real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk),
      real_set_ne _ _ (by intro h; subst h; simp at hk)]
  have h0Fix : FixedRegs n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u0 :=
    { hrN := by rw [hu0_keep _ (by simp), hrN]
      hrAdj := by rw [hu0_keep _ (by simp), hrAdj]
      hrWt := by rw [hu0_keep _ (by simp), hrWt]
      hrD := by rw [hu0_keep _ (by simp), hrD]
      hrPerm := by rw [hu0_keep _ (by simp), hrPerm]
      hrUW := by rw [hu0_keep _ (by simp), hrUW]
      hrFr := by rw [hu0_keep _ (by simp), hrFr]
      hrSt := by rw [hu0_keep _ (by simp), hrSt]
      hrYB := by rw [hu0_keep _ (by simp), hrYB]
      hrZB := by rw [hu0_keep _ (by simp), hrZB]
      hrMat := by rw [hu0_keep _ (by simp), hrMat]
      hrR := by rw [hu0_keep _ (by simp), hrR]
      hr0 := by
        dsimp only [u0, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_eq]
      hr1 := by
        dsimp only [u0, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, real_set_eq]
      hr0R := by
        dsimp only [u0, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_eq]
      hrW := by
        dsimp only [u0, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_eq]
        exact hreadW
      hrF := by
        dsimp only [u0, s14, s13, s12, s11, s10, s9, s8, s7]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_ne, hs7F]
      hr2F := by
        dsimp only [u0, s14, s13, s12, s11, s10, s9, s8]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_ne,
          real_set_ne, real_set_ne, real_set_eq]
      hrX := by
        dsimp only [u0, s14, s13, s12, s11]
        rw [real_set_ne, real_set_ne, real_set_ne, real_set_ne, real_set_eq] }
  have h0Out : u0.regs rOut = x.regs rOut := hu0_keep rOut (by simp)
  have h0I : u0.regs rI = .inl 0 := by
    dsimp only [u0, s14, s13, s12]; rw [real_set_ne, real_set_ne, real_set_ne, real_set_eq]
  have h0JP : u0.regs rJP1 = .inl d := by
    dsimp only [u0, s14, s13]; rw [real_set_ne, real_set_ne, real_set_eq, hs12D]
  have h0YL : u0.regs rYLen = .inl 0 := by
    dsimp only [u0, s14]; rw [real_set_ne, real_set_eq]
  have h0ZL : u0.regs rZLen = .inl 0 := by dsimp only [u0]; rw [real_set_eq]
  have h0Mem : u0.mem = x.mem := rfl
  let hs0 : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase G wt x.mem
      (match x.regs rOut with | .inl v => v | .inr _ => 0) wg 0 u0 :=
    { hFix := h0Fix
      hrI := h0I
      jP1 := d
      yLen := 0
      zLen := 0
      hrJP1 := h0JP
      hrYLen := h0YL
      hrZLen := h0ZL
      hMemPres := fun _ _ => congrFun h0Mem _
      hOutValid := h0Out ▸ hrOut
      hOutMono := fun h => by
        rw [h0Out]
        rcases hrOut with hx0 | hx1
        · rw [hx0] at h; simp at h
        · exact hx1
      hOutSound := fun h => by
        rw [h0Out] at h
        refine Or.inl ?_
        rcases hrOut with hx0 | hx1
        · rw [h] at hx0; exact absurd (Sum.inl.inj hx0) (by decide)
        · simp [hx1]
      hjP1_le := le_rfl
      hPtr := fun _ hj hlo => by omega
      hyLen_cap := Nat.zero_le _
      hYValid := fun _ h => absurd h (Nat.not_lt_zero _)
      hZValid := fun _ h => absurd h (Nat.not_lt_zero _)
      batchStart := 0
      hBatchLe := le_rfl
      hFlushedComp := fun _ _ h => absurd h (Nat.not_lt_zero _)
      hBatchY := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      hBatchZ := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      flushedY := 0
      flushedZ := 0
      midFlushes := 0
      flushedZBlocks := 0
      hYTotal := by simp [realPosAt_zero]
      hZTotal := by simp [realPosAt_d]
      hFlushY := by simp
      hFlushPair := Or.inl rfl
      hZBlocks := by simp }
  -- Phase 2: amortized induction over `.loop (RealCond.wLt rI rD) (iBody mm)`
  let xOutN := match x.regs rOut with | .inl v => v | .inr _ => 0
  have hloop : ∀ (rem iCur : ℕ) (u : RealData (totalRegs r)),
      d - iCur = rem → iCur ≤ d →
      (hs : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase G wt x.mem xOutN wg iCur u) →
      ∃ (uEnd : RealData (totalRegs r)) (t : ℕ)
        (hsEnd : LoopState n adjBase wtBase d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase G wt x.mem xOutN wg d uEnd),
        RealExec w (.loop (RealCond.wLt rI rD) (iBody mm)) u uEnd t ∧
        hsEnd.jP1 ≤ hs.jP1 ∧
        hs.flushedY + hs.yLen ≤ hsEnd.flushedY + hsEnd.yLen ∧
        hs.flushedZ + hs.zLen ≤ hsEnd.flushedZ + hsEnd.zLen ∧
        hs.midFlushes ≤ hsEnd.midFlushes ∧
        hs.flushedZBlocks ≤ hsEnd.flushedZBlocks ∧
        t ≤ 57 * rem +
            7 * ((hsEnd.flushedY + hsEnd.yLen) - (hs.flushedY + hs.yLen)) +
            7 * ((hsEnd.flushedZ + hsEnd.zLen) - (hs.flushedZ + hs.zLen)) +
            11 * (hs.jP1 - hsEnd.jP1) +
            45 * (hsEnd.midFlushes - hs.midFlushes) +
            2 * (hsEnd.flushedZBlocks - hs.flushedZBlocks) *
              (mm.time fVal + 175 * (fVal * fVal)) + 2 := by
    intro rem
    induction rem with
    | zero =>
      intro iCur u hrem hle hs
      have hi_eq : iCur = d := by omega
      have hcond : (RealCond.wLt rI rD).eval w u = some false := by
        rw [RealCond.wLt_eval u rI rD hs.hrI hs.hFix.hrD (by omega) hdf]; simp [hi_eq]
      exact ⟨u, 2, hs.castIdx hi_eq, RealExec.loop_exit hcond, le_rfl, le_rfl, le_rfl,
        le_rfl, le_rfl, by simp⟩
    | succ rem' ih =>
      intro iCur u hrem hle hs
      have hi_lt : iCur < d := by omega
      have hcond : (RealCond.wLt rI rD).eval w u = some true := by
        rw [RealCond.wLt_eval u rI rD hs.hrI hs.hFix.hrD (by omega) hdf]; simp [hi_lt]
      obtain ⟨v, t1, hs1, hEx1, hvJP_le, hvY_le, hvZ_le, hvFl_le, hvZB_le, ht1⟩ :=
        exec_iBody mm G wt x.mem xOutN wg hr_lt rfl rfl rfl
          hadj_lt hwt_lt hperm_lt hUW_lt hFr_lt hSt_lt hyz hzm hfit_mat hw_mm_f
          hmAdj hmWt u hs hi_lt
      obtain ⟨uEnd, t2, hsEnd, hEx2, hEndJP, hEndY, hEndZ, hEndFl, hEndZB, ht2⟩ :=
        ih (iCur + 1) v (by omega) (by omega) hs1
      have ht_comb := time_step_combine t1 t2
        ((hs1.flushedY + hs1.yLen) - (hs.flushedY + hs.yLen))
        ((hsEnd.flushedY + hsEnd.yLen) - (hs1.flushedY + hs1.yLen))
        ((hs1.flushedZ + hs1.zLen) - (hs.flushedZ + hs.zLen))
        ((hsEnd.flushedZ + hsEnd.zLen) - (hs1.flushedZ + hs1.zLen))
        (hs.jP1 - hs1.jP1) (hs1.jP1 - hsEnd.jP1)
        (hs1.midFlushes - hs.midFlushes) (hsEnd.midFlushes - hs1.midFlushes)
        (hs1.flushedZBlocks - hs.flushedZBlocks) (hsEnd.flushedZBlocks - hs1.flushedZBlocks)
        rem' (mm.time fVal + 175 * (fVal * fVal)) ht1 ht2
      have hsub1 : ((hs1.flushedY + hs1.yLen) - (hs.flushedY + hs.yLen)) +
          ((hsEnd.flushedY + hsEnd.yLen) - (hs1.flushedY + hs1.yLen)) =
          (hsEnd.flushedY + hsEnd.yLen) - (hs.flushedY + hs.yLen) := by omega
      have hsub2 : ((hs1.flushedZ + hs1.zLen) - (hs.flushedZ + hs.zLen)) +
          ((hsEnd.flushedZ + hsEnd.zLen) - (hs1.flushedZ + hs1.zLen)) =
          (hsEnd.flushedZ + hsEnd.zLen) - (hs.flushedZ + hs.zLen) := by omega
      have hsub3 : (hs.jP1 - hs1.jP1) + (hs1.jP1 - hsEnd.jP1) = hs.jP1 - hsEnd.jP1 := by omega
      have hsub4 : (hs1.midFlushes - hs.midFlushes) + (hsEnd.midFlushes - hs1.midFlushes) =
          hsEnd.midFlushes - hs.midFlushes := by omega
      have hsub5 : (hs1.flushedZBlocks - hs.flushedZBlocks) +
          (hsEnd.flushedZBlocks - hs1.flushedZBlocks) =
          hsEnd.flushedZBlocks - hs.flushedZBlocks := by omega
      rw [hsub1, hsub2, hsub3, hsub4, hsub5] at ht_comb
      exact ⟨uEnd, t1 + t2 + 2, hsEnd, RealExec.loop_iter hcond hEx1 hEx2,
        hEndJP.trans hvJP_le, hvY_le.trans hEndY, hvZ_le.trans hEndZ,
        hvFl_le.trans hEndFl, hvZB_le.trans hEndZB, ht_comb⟩
  obtain ⟨uEnd, tLoop, hsEnd, hExLoop, _, _, _, _, _, htLoop⟩ :=
    hloop d 0 u0 (by omega) (Nat.zero_le _) hs0
  dsimp only [hs0] at htLoop
  -- Phase 3: `finalFlush mm`
  have hYEnd_le : hsEnd.flushedY + hsEnd.yLen ≤ n := by
    have := hsEnd.hYTotal; rw [realPosAt_d] at this; exact this
  have hZEnd_le : hsEnd.flushedZ + hsEnd.zLen ≤ n := by
    have := hsEnd.hZTotal; omega
  have hEndYL_f : hsEnd.yLen < 2 ^ w := by omega
  have hfinal : ∃ (y : RealData (totalRegs r)) (dFl dZB : ℕ),
      dFl ≤ 1 ∧ hsEnd.midFlushes + dFl ≤ n / fVal ∧
      hsEnd.flushedZBlocks + dZB ≤ 2 * (n / fVal) ∧
      RealExecWithin w (finalFlush mm) uEnd y
        (3 + 45 * dFl + 2 * dZB * (mm.time fVal + 175 * (fVal * fVal))) ∧
      y.regs rN = .inl n ∧ y.regs rAdj = .inl adjBase ∧ y.regs rWt = .inl wtBase ∧
      y.regs rD = .inl d ∧ y.regs rPerm = .inl permBase ∧
      y.regs rUniqW = .inl uniqWBase ∧ y.regs rFreq = .inl freqBase ∧
      y.regs rStart = .inl startBase ∧ y.regs rYBuf = .inl yBufBase ∧
      y.regs rZBuf = .inl zBufBase ∧ y.regs rMat = .inl matBase ∧ y.regs rR = .inl rIdx ∧
      (y.regs rOut = .inl 0 ∨ y.regs rOut = .inl 1) ∧
      (x.regs rOut = .inl 1 → y.regs rOut = .inl 1) ∧
      (y.regs rOut = .inl 1 → x.regs rOut = .inl 1 ∨ HasZeroTriangle G wt) ∧
      (HasZeroAtWeight G wt wVal fVal → y.regs rOut = .inl 1) ∧
      ∀ a < yBufBase, y.mem a = x.mem a := by
    have hxOut_one : x.regs rOut = .inl 1 → xOutN = 1 := fun h => by
      dsimp only [xOutN]; rw [h]
    have hxOut_back : uEnd.regs rOut = .inl 1 → xOutN = 1 ∨ HasZeroTriangle G wt :=
      hsEnd.hOutSound
    have hxOutN_one : xOutN = 1 → x.regs rOut = .inl 1 := fun h => by
      rcases hrOut with hx0 | hx1
      · dsimp only [xOutN] at h; rw [hx0] at h; simp at h
      · exact hx1
    have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
    have hperm_bound : ∀ p ∈ wg.perm, p < n :=
      fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
    by_cases hYpos : 0 < hsEnd.yLen
    · have hcond : (RealCond.wLt rZero rYLen).eval w uEnd = some true := by
        rw [RealCond.wLt_eval uEnd rZero rYLen hsEnd.hFix.hr0 hsEnd.hrYLen h0f hEndYL_f]
        simp [hYpos]
      let Xvec : Fin fVal → Fin n := fun a =>
        ⟨wg.perm[stR + a.val]'(by
            dsimp only [stR]; have := wg.start_add_le rIdx hr_lt; omega),
          hperm_bound _ (List.getElem_mem _)⟩
      have hX_eq : ∀ a : Fin fVal, x.mem (xBase + a.val) = .inl (Xvec a).val := fun a => by
        dsimp [Xvec]; rw [show xBase = permBase + stR from rfl, Nat.add_assoc]
        exact wg.perm_mem (stR + a.val) (by
          dsimp only [stR]; have := wg.start_add_le rIdx hr_lt; omega)
      have hX_wt : ∀ a : Fin fVal, wt (Xvec a) = wVal := by
        intro a
        obtain ⟨hv, hwt⟩ := wg.slice_wt rIdx hr_lt a.val a.isLt
        simpa [Xvec] using hwt
      let Yvec : Fin hsEnd.yLen → Fin n := fun j =>
        ⟨(hsEnd.hYValid j.val j.isLt).choose, (hsEnd.hYValid j.val j.isLt).choose_spec.2⟩
      let Zvec : Fin hsEnd.zLen → Fin n := fun k =>
        ⟨(hsEnd.hZValid k.val k.isLt).choose, (hsEnd.hZValid k.val k.isLt).choose_spec.2⟩
      obtain ⟨y, ey, hyFrame, hyOutV, hyOutIff, hyMem⟩ :=
        exec_callOWF mm uEnd G wt Xvec Yvec Zvec hf_pos hsEnd.hyLen_cap (by omega) (by omega)
          (by dsimp [xBase, stR]; have := wg.start_add_le rIdx hr_lt; omega) (by omega) (by omega)
          hw_mm_f hfit_f hsEnd.hFix hsEnd.hrYLen hsEnd.hrZLen hsEnd.hOutValid
          (fun a b => by
            have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            rw [hsEnd.hMemPres _ (by have := b.isLt; omega)]
            exact hmAdj a b)
          (fun v => by rw [hsEnd.hMemPres _ (by have := v.isLt; omega)]; exact hmWt v)
          (fun a => by
            rw [hsEnd.hMemPres _ (by
              dsimp [xBase, stR]; have := wg.start_add_le rIdx hr_lt; have := a.isLt; omega)]
            exact hX_eq a)
          (fun j => (hsEnd.hYValid j.val j.isLt).choose_spec.1)
          (fun k => (hsEnd.hZValid k.val k.isLt).choose_spec.1)
      have hmFl_bound : hsEnd.midFlushes + 1 ≤ n / fVal := by
        rcases hsEnd.hFlushPair with h0 | hgt
        · rw [h0, Nat.zero_add]
          exact (Nat.le_div_iff_mul_le hf_pos).mpr (by omega)
        · exact (Nat.le_div_iff_mul_le hf_pos).mpr (by omega)
      have hzb_bound :
          hsEnd.flushedZBlocks + ceilDiv hsEnd.zLen fVal ≤ 2 * (n / fVal) := by
        have h1 := ceilDiv_le_div_add_one (m := hsEnd.zLen) hf_pos
        have h2 : hsEnd.flushedZ / fVal + hsEnd.zLen / fVal ≤
            (hsEnd.flushedZ + hsEnd.zLen) / fVal := by
          rw [Nat.add_div hf_pos]; split_ifs <;> omega
        have h3 : (hsEnd.flushedZ + hsEnd.zLen) / fVal ≤ n / fVal :=
          Nat.div_le_div_right hZEnd_le
        have h4 := hsEnd.hZBlocks
        omega
      have hbr : RealExecWithin w (finalFlush mm) uEnd y
          (3 + 45 * 1 +
            2 * ceilDiv hsEnd.zLen fVal * (mm.time fVal + 175 * (fVal * fVal))) := by
        rw [finalFlush_eq]
        exact (RealExecWithin.branch_pos hcond ey).mono (by omega)
      refine ⟨y, 1, ceilDiv hsEnd.zLen fVal, le_rfl, hmFl_bound, hzb_bound, hbr,
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrN],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrAdj],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrWt],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrD],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrPerm],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrUW],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrFr],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrSt],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrYB],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrZB],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrMat],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrR],
        hyOutV,
        fun h => hyOutIff.mpr (Or.inl (hsEnd.hOutMono (hxOut_one h))),
        fun h => ?_, fun hHas => ?_,
        fun a ha => by rw [hyMem a (by omega)]; exact hsEnd.hMemPres a ha⟩
      · rcases hyOutIff.mp h with h1 | ⟨a, b, c, h1, h2, h3, h4⟩
        · exact (hxOut_back h1).imp hxOutN_one id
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
                (by rw [wg.uniqW_len]; exact hrx) (by rw [wg.uniqW_len]; exact hr_lt) hlt'
              linarith
            · have := List.pairwise_iff_getElem.mp wg.uniqW_strict rIdx rx
                (by rw [wg.uniqW_len]; exact hr_lt) (by rw [wg.uniqW_len]; exact hrx) hgt'
              linarith
          subst hrx_eq
          have hx_eq : Xvec ⟨offx, hoffx⟩ = vx := by
            apply Fin.ext
            have hxe := hX_eq ⟨offx, hoffx⟩
            rw [show xBase = permBase + stR from rfl, Nat.add_assoc, hmemx] at hxe
            exact Sum.inl.inj hxe.symm
          obtain ⟨ty, hty, hmemy⟩ := hsEnd.hBatchY iy hiy (by omega) hiy hfreq_iy vy hwty
          have hy_eq : Yvec ⟨ty, hty⟩ = vy :=
            Fin.ext <| Sum.inl.inj ((hsEnd.hYValid ty hty).choose_spec.1.symm.trans hmemy)
          obtain ⟨tz, htz, hmemz⟩ :=
            hsEnd.hBatchZ iy hiy (by omega) hiy hfreq_iy vz (by rw [← hwx, ← hwty]; exact hsum)
          have hz_eq : Zvec ⟨tz, htz⟩ = vz :=
            Fin.ext <| Sum.inl.inj ((hsEnd.hZValid tz htz).choose_spec.1.symm.trans hmemz)
          refine hyOutIff.mpr (Or.inr ⟨⟨offx, hoffx⟩, ⟨ty, hty⟩, ⟨tz, htz⟩, ?_, ?_, ?_, ?_⟩)
          · rwa [hx_eq, hy_eq]
          · rwa [hy_eq, hz_eq]
          · rwa [hx_eq, hz_eq]
          · rw [hy_eq, hz_eq, ← hwx]; exact hsum
    · have hY0 : hsEnd.yLen = 0 := by omega
      have hcond : (RealCond.wLt rZero rYLen).eval w uEnd = some false := by
        rw [RealCond.wLt_eval uEnd rZero rYLen hsEnd.hFix.hr0 hsEnd.hrYLen h0f hEndYL_f]
        simp [hY0]
      have hnop := RealExecWithin.copy (w := w) uEnd rZero rZero
        (by rw [hsEnd.hFix.hr0]; simp [Algebraic.admissible, h0f])
      let y := uEnd.set rZero (uEnd.regs rZero)
      have hyMem : y.mem = uEnd.mem := rfl
      have hyReg : ∀ k : Fin (totalRegs r), k ≠ rZero → y.regs k = uEnd.regs k :=
        fun k hk => by dsimp only [y]; rw [real_set_ne _ _ hk]
      have hmFl_bound : hsEnd.midFlushes + 0 ≤ n / fVal := by
        rw [Nat.add_zero]
        exact (Nat.le_div_iff_mul_le hf_pos).mpr (by have := hsEnd.hFlushY; omega)
      have hzb_bound : hsEnd.flushedZBlocks + 0 ≤ 2 * (n / fVal) := by
        have h1 : hsEnd.flushedZ / fVal ≤ n / fVal := Nat.div_le_div_right (by omega)
        have h2 := hsEnd.hZBlocks
        omega
      have hbr : RealExecWithin w (finalFlush mm) uEnd y 3 := by
        rw [finalFlush_eq]
        exact (RealExecWithin.branch_neg hcond hnop).mono (by omega)
      refine ⟨y, 0, 0, Nat.zero_le 1, hmFl_bound, hzb_bound, by simpa using hbr,
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrN],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrAdj],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrWt],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrD],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrPerm],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrUW],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrFr],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrSt],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrYB],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrZB],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrMat],
        by rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hFix.hrR],
        by rw [hyReg _ (by simp [Fin.ext_iff])]; exact hsEnd.hOutValid,
        fun h => by rw [hyReg _ (by simp [Fin.ext_iff])]; exact hsEnd.hOutMono (hxOut_one h),
        fun h => (hxOut_back (by rw [← hyReg rOut (by simp [Fin.ext_iff])]; exact h)).imp
          hxOutN_one id,
        fun hHas => ?_,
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
  obtain ⟨y, dFl, dZB, hdFl, hmFl_le, hzb_le, ey, hyN, hyAdj, hyWt, hyD, hyPerm, hyUW, hyFr,
    hySt, hyYB, hyZB, hyMat, hyR, hyOutV, hyOutMono, hyOutSound, hyOutComp, hyMem⟩ :=
    hfinal
  have htotal_time : 15 + (tLoop +
      (3 + 45 * dFl + 2 * dZB * (mm.time fVal + 175 * (fVal * fVal)))) ≤
      4 * (n / fVal) * mm.time fVal + 700 * n * fVal + 150 * n := by
    have hd_le' : d ≤ n := wg.hd_le
    have hdiv_le : n / fVal ≤ n := Nat.div_le_self n fVal
    have hdiv_mul : n / fVal * fVal ≤ n := Nat.div_mul_le_self n fVal
    have hdiv_ff : n / fVal * (fVal * fVal) ≤ n * fVal := by
      calc n / fVal * (fVal * fVal) = (n / fVal * fVal) * fVal := by ring
        _ ≤ n * fVal := Nat.mul_le_mul_right fVal hdiv_mul
    have h700 : 700 * (n / fVal * (fVal * fVal)) ≤ 700 * n * fVal := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 700 hdiv_ff
    have hzb_mul : 2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 175 * (fVal * fVal)) ≤
        4 * (n / fVal) * mm.time fVal + 700 * (n / fVal * (fVal * fVal)) := by
      calc 2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 175 * (fVal * fVal))
        _ ≤ 2 * (2 * (n / fVal)) * (mm.time fVal + 175 * (fVal * fVal)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hzb_le)
        _ = 4 * (n / fVal) * mm.time fVal + 700 * (n / fVal * (fVal * fVal)) := by ring
    have hsum_zb : 2 * hsEnd.flushedZBlocks * (mm.time fVal + 175 * (fVal * fVal)) +
        2 * dZB * (mm.time fVal + 175 * (fVal * fVal)) =
        2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 175 * (fVal * fVal)) := by ring
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mul_assoc] at htLoop h700 hzb_mul hsum_zb ⊢
    omega
  rw [code_eq]
  exact ⟨y, (eu0.seq (hExLoop.within.seq ey)).mono htotal_time,
    hyN, hyAdj, hyWt, hyD, hyPerm, hyUW, hyFr, hySt, hyYB, hyZB, hyMat, hyR,
    hyOutV, hyOutMono, hyOutSound, hyOutComp, hyMem⟩

end RealProcess

end Papers.arxiv_2605_08588
