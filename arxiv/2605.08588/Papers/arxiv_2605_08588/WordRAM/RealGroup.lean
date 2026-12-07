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

public import Papers.arxiv_2605_08588.WordRAM.RealSort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Weight Sorting and Grouping (`RealGroup`)

Defines `RealWeightGroups` (the real-weighted analogue of `WeightGroups` storing distinct weights
`.inr (uniqW[i])` alongside natural word permutation/frequency/start arrays) and the certified
16-register `Algebraic.real` routine `RealSortAndGroup.code` (`RealSortAndGroup.exec`) for
**Section 4 — Real Weights** (`main.tex:495-499`):

1. **`RealWeightGroups`**: partitions `Fin n` into `d` strictly increasing real weight classes
   with `RealWeightGroups.exists_pos_of_vertex` and `RealWeightGroups.freq_eq_weightFreq`.
2. **`RealSortAndGroup.code`**, **`RealSortAndGroup.exec`**: initializes `perm[i] = .inl i`,
   sorts `perm[0..n)` by exact real weights via `RealCond.rLt` in `O(n^2)` steps, and linearly
   scans with `RealCond.rEq` to populate `uniqW`, `freq`, `start`, and `rD = .inl d` in total
   `≤ 15 * (n * n) + 35 * n + 25` steps, preserving all memory `< workBase`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM


namespace RealSortAndGroup

/-! #### Phase 3: Linear Grouping (`initGroup`, `groupBody`, `finGroup`) -/

private def initGroup : RealCode 16 :=
  .seq (.op (RealOp.wAdd rUniqW rWork rN))
  (.seq (.op (RealOp.wAdd rFreq rUniqW rN))
  (.seq (.op (RealOp.wAdd rStart rFreq rN))
  (.seq (.op (.load rV rWork))
  (.seq (.op (RealOp.wAdd rAddr rWt rV))
  (.seq (.op (.load rCurW rAddr))
  (.seq (.op (.store rUniqW rCurW))
  (.seq (.op (RealOp.wConst rAddr2 0))
  (.seq (.op (.store rStart rAddr2))
  (.seq (.op (RealOp.wConst rAddr2 1))
  (.seq (.op (RealOp.wConst rD 1))
        (.op (RealOp.wConst rI 1))))))))))))

private def groupBody : RealCode 16 :=
  .seq (.op (RealOp.wAdd rAddr rWork rI))
  (.seq (.op (.load rV rAddr))
  (.seq (.op (RealOp.wAdd rAddr rWt rV))
  (.seq (.op (.load rW rAddr))
  (.seq (.branch (RealCond.rEq rW rCurW)
          (.op (RealOp.wAdd rAddr2 rAddr2 rOne))
          (.seq (.op (RealOp.wSub rU rD rOne))
          (.seq (.op (RealOp.wAdd rAddr rFreq rU))
          (.seq (.op (.store rAddr rAddr2))
          (.seq (.op (RealOp.wAdd rAddr rUniqW rD))
          (.seq (.op (.store rAddr rW))
          (.seq (.op (RealOp.wAdd rAddr rStart rD))
          (.seq (.op (.store rAddr rI))
          (.seq (.op (.copy rCurW rW))
          (.seq (.op (RealOp.wConst rAddr2 1))
                (.op (RealOp.wAdd rD rD rOne))))))))))))
        (.op (RealOp.wAdd rI rI rOne))))))

private def finGroup : RealCode 16 :=
  .seq (.op (RealOp.wSub rU rD rOne))
  (.seq (.op (RealOp.wAdd rAddr rFreq rU))
        (.op (.store rAddr rAddr2)))

private def groupCode : RealCode 16 :=
  .seq initGroup
  (.seq (.loop (RealCond.wLt rI rN) groupBody)
        finGroup)

private structure RealGroupState (n wtBase workBase idx : ℕ) (wt : Fin n → ℝ)
    (perm : List ℕ) (hperm_len : perm.length = n) (hperm_lt : ∀ p ∈ perm, p < n)
    (x2mem : ℕ → ℕ ⊕ ℝ) (u : RealData 16) where
  hrN : u.regs rN = .inl n
  hrWt : u.regs rWt = .inl wtBase
  hrWork : u.regs rWork = .inl workBase
  hrUW : u.regs rUniqW = .inl (workBase + n)
  hrFr : u.regs rFreq = .inl (workBase + 2 * n)
  hrSt : u.regs rStart = .inl (workBase + 3 * n)
  hr1 : u.regs rOne = .inl 1
  hrI : u.regs rI = .inl idx
  hPres : ∀ a, a < workBase + n ∨ workBase + 4 * n ≤ a → u.mem a = x2mem a
  d : ℕ
  curF : ℕ
  uniqW : List ℝ
  freqPrev : List ℕ
  start : List ℕ
  hd1 : 1 ≤ d
  hd_le : d ≤ idx
  hrD : u.regs rD = .inl d
  hrCF : u.regs rAddr2 = .inl curF
  hCF1 : 1 ≤ curF
  hUW_len : uniqW.length = d
  hFr_len : freqPrev.length = d - 1
  hSt_len : start.length = d
  hUW_mem : ∀ i (hi : i < d), u.mem (workBase + n + i) = .inr (uniqW[i]'(hUW_len ▸ hi))
  hFr_mem : ∀ i (hi : i < d - 1), u.mem (workBase + 2 * n + i) = .inl (freqPrev[i]'(hFr_len ▸ hi))
  hSt_mem : ∀ i (hi : i < d), u.mem (workBase + 3 * n + i) = .inl (start[i]'(hSt_len ▸ hi))
  hUW_strict : uniqW.Pairwise (· < ·)
  hrCW : u.regs rCurW = .inr (uniqW[d - 1]'(by omega))
  hSt0 : start[0]'(by omega) = 0
  hSt_step : ∀ (i : ℕ) (hi : i + 1 < d), 1 ≤ freqPrev[i]'(by omega) ∧
    start[i + 1]'(by omega) = start[i]'(by omega) + freqPrev[i]'(by omega)
  hEnd : start[d - 1]'(by omega) + curF = idx
  hSlPrev : ∀ (i : ℕ) (hi : i < d - 1) (off : ℕ), off < freqPrev[i]'(by omega) →
    ∃ (hp : start[i]'(by omega) + off < n),
      wt ⟨perm[start[i]'(by omega) + off]'(hperm_len ▸ hp), hperm_lt _ (List.getElem_mem _)⟩ =
        uniqW[i]'(by omega)
  hSlCur : ∀ (off : ℕ), off < curF →
    ∃ (hp : start[d - 1]'(by omega) + off < n),
      wt ⟨perm[start[d - 1]'(by omega) + off]'(hperm_len ▸ hp), hperm_lt _ (List.getElem_mem _)⟩ =
        uniqW[d - 1]'(by omega)

private theorem exec_groupBody {w n wtBase workBase idx : ℕ} (wt : Fin n → ℝ)
    (perm : List ℕ) (hperm_len : perm.length = n) (hperm_lt : ∀ p ∈ perm, p < n)
    (hperm_mono : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a < b →
      wt ⟨perm[a]'(hperm_len ▸ ha), hperm_lt _ (List.getElem_mem _)⟩ ≤
      wt ⟨perm[b]'(hperm_len ▸ hb), hperm_lt _ (List.getElem_mem _)⟩)
    (x2mem : ℕ → ℕ ⊕ ℝ)
    (h2Perm : ∀ (k : ℕ) (hk : k < n), x2mem (workBase + k) = .inl (perm[k]'(hperm_len ▸ hk)))
    (h2WtMem : ∀ v : Fin n, x2mem (wtBase + v.val) = .inr (wt v))
    (hdisj : wtBase + n ≤ workBase) (hfit : workBase + 4 * n + 2 < 2 ^ w)
    (u : RealData 16)
    (hs : RealGroupState n wtBase workBase idx wt perm hperm_len hperm_lt x2mem u)
    (hidx_lt : idx < n) :
    ∃ v, RealExecWithin w groupBody u v 17 ∧
      Nonempty (RealGroupState n wtBase workBase (idx + 1) wt perm hperm_len hperm_lt x2mem v) := by
  obtain ⟨huN, huWt, huWork, huUW, huFr, huSt, hu1, huI, huPres,
    d, curF, uniqW, freqPrev, start, hd1, hd_le, huD, huCF, hCF1,
    hUW_len, hFr_len, hSt_len, hUW_mem, hFr_mem, hSt_mem, hUW_strict, huCW,
    hSt0, hSt_step, hEnd, hSlPrev, hSlCur⟩ := hs
  let wAt (k : ℕ) (hk : k < n) : ℝ :=
    wt ⟨perm[k]'(hperm_len ▸ hk), hperm_lt _ (List.getElem_mem _)⟩
  have h1f : 1 < 2 ^ w := by omega
  have hwf : workBase < 2 ^ w := by omega
  have hwtf : wtBase < 2 ^ w := by omega
  have hif : idx < 2 ^ w := by omega
  have hi1f : idx + 1 < 2 ^ w := by omega
  have hwif : workBase + idx < 2 ^ w := by omega
  have hv_lt : perm[idx]'(hperm_len ▸ hidx_lt) < n := hperm_lt _ (List.getElem_mem _)
  have hvf : perm[idx]'(hperm_len ▸ hidx_lt) < 2 ^ w := by omega
  have hwtvf : wtBase + perm[idx]'(hperm_len ▸ hidx_lt) < 2 ^ w := by omega
  have hcurF_le : curF ≤ idx := by omega
  have hcf_f : curF < 2 ^ w := by omega
  have hcf1_f : curF + 1 < 2 ^ w := by omega
  have hread_v : u.mem (workBase + idx) = .inl (perm[idx]'(hperm_len ▸ hidx_lt)) := by
    rw [huPres _ (Or.inl (by omega))]; exact h2Perm idx hidx_lt
  have hread_w : u.mem (wtBase + perm[idx]'(hperm_len ▸ hidx_lt)) = .inr (wAt idx hidx_lt) := by
    rw [huPres _ (Or.inl (by omega))]; exact h2WtMem ⟨perm[idx]'(hperm_len ▸ hidx_lt), hv_lt⟩
  let u1 := u.set rAddr (.inl (workBase + idx))
  have s1 : RealExecWithin w (.op (RealOp.wAdd rAddr rWork rI)) u u1 1 :=
    RealExecWithin.wAdd (w := w) u rAddr rWork rI huWork huI hwf hif hwif
  let u2 := u1.set rV (.inl (perm[idx]'(hperm_len ▸ hidx_lt)))
  have s2 : RealExecWithin w (.op (.load rV rAddr)) u1 u2 1 := by
    have hm1 : u1.mem (workBase + idx) = .inl (perm[idx]'(hperm_len ▸ hidx_lt)) := hread_v
    simpa only [u2, hm1] using RealExecWithin.load (w := w) u1 rV rAddr
      (by dsimp only [u1]; rw [set_regs_eq]) hwif (by rw [hm1]; simp [Algebraic.admissible]; omega)
  let u3 := u2.set rAddr (.inl (wtBase + perm[idx]'(hperm_len ▸ hidx_lt)))
  have s3 : RealExecWithin w (.op (RealOp.wAdd rAddr rWt rV)) u2 u3 1 := by
    have h2Wt : u2.regs rWt = .inl wtBase := by
      dsimp only [u2, u1]; rw [set_regs_ne, set_regs_ne, huWt]
    have h2V : u2.regs rV = .inl (perm[idx]'(hperm_len ▸ hidx_lt)) := by
      dsimp only [u2]; rw [set_regs_eq]
    exact RealExecWithin.wAdd (w := w) u2 rAddr rWt rV h2Wt h2V hwtf hvf hwtvf
  let u4 := u3.set rW (.inr (wAt idx hidx_lt))
  have s4 : RealExecWithin w (.op (.load rW rAddr)) u3 u4 1 := by
    have hm3 : u3.mem (wtBase + perm[idx]'(hperm_len ▸ hidx_lt)) = .inr (wAt idx hidx_lt) := hread_w
    simpa only [u4, hm3] using RealExecWithin.load (w := w) u3 rW rAddr
      (by dsimp only [u3]; rw [set_regs_eq]) hwtvf (by rw [hm3]; simp [Algebraic.admissible])
  have h4W : u4.regs rW = .inr (wAt idx hidx_lt) := by dsimp only [u4]; rw [set_regs_eq]
  have h4CW : u4.regs rCurW = .inr (uniqW[d - 1]'(by omega)) := by
    dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huCW]
  have hev : (RealCond.rEq rW rCurW).eval w u4 =
      some (decide (wAt idx hidx_lt = uniqW[d - 1]'(by omega))) :=
    RealCond.rEq_eval u4 rW rCurW h4W h4CW
  by_cases hweq : wAt idx hidx_lt = uniqW[d - 1]'(by omega)
  · have hev_t : (RealCond.rEq rW rCurW).eval w u4 = some true := by simpa [hweq] using hev
    let u5 := u4.set rAddr2 (.inl (curF + 1))
    have s5 : RealExecWithin w (.op (RealOp.wAdd rAddr2 rAddr2 rOne)) u4 u5 1 := by
      have h4CF : u4.regs rAddr2 = .inl curF := by
        dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huCF]
      have h41 : u4.regs rOne = .inl 1 := by
        dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      exact RealExecWithin.wAdd (w := w) u4 rAddr2 rAddr2 rOne h4CF h41 hcf_f h1f hcf1_f
    have sbranch : RealExecWithin w
        (.branch (RealCond.rEq rW rCurW)
          (.op (RealOp.wAdd rAddr2 rAddr2 rOne))
          (.seq (.op (RealOp.wSub rU rD rOne))
          (.seq (.op (RealOp.wAdd rAddr rFreq rU))
          (.seq (.op (.store rAddr rAddr2))
          (.seq (.op (RealOp.wAdd rAddr rUniqW rD))
          (.seq (.op (.store rAddr rW))
          (.seq (.op (RealOp.wAdd rAddr rStart rD))
          (.seq (.op (.store rAddr rI))
          (.seq (.op (.copy rCurW rW))
          (.seq (.op (RealOp.wConst rAddr2 1))
                (.op (RealOp.wAdd rD rD rOne)))))))))))) u4 u5 2 :=
      (RealExecWithin.branch_pos hev_t s5).mono (by omega)
    let u6 := u5.set rI (.inl (idx + 1))
    have s6 : RealExecWithin w (.op (RealOp.wAdd rI rI rOne)) u5 u6 1 := by
      have h5I : u5.regs rI = .inl idx := by
        dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI]
      have h51 : u5.regs rOne = .inl 1 := by
        dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      exact RealExecWithin.wAdd (w := w) u5 rI rI rOne h5I h51 hif h1f hi1f
    have sfull : RealExecWithin w groupBody u u6 17 := by
      refine (s1.seq (s2.seq (s3.seq (s4.seq (sbranch.seq s6))))).mono ?_
      norm_num
    refine ⟨u6, sfull,
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, huPres, d, curF + 1, uniqW, freqPrev, start, hd1,
        by omega, ?_, ?_, by omega, hUW_len, hFr_len, hSt_len, hUW_mem, hFr_mem, hSt_mem,
        hUW_strict, ?_, hSt0, hSt_step, by omega, hSlPrev, ?_⟩⟩⟩
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huN]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huWt]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huWork]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huUW]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huFr]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huSt]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
    · dsimp only [u6]; rw [set_regs_eq]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huD]
    · dsimp only [u6, u5]; rw [set_regs_ne, set_regs_eq]
    · dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huCW]
    · intro off hoff
      by_cases hoff_eq : off = curF
      · subst hoff_eq; refine ⟨by omega, ?_⟩; simpa only [hEnd] using hweq
      · exact hSlCur off (by omega)
  · have hev_f : (RealCond.rEq rW rCurW).eval w u4 = some false := by simpa [hweq] using hev
    have hprev_lt_w : uniqW[d - 1]'(by omega) < wAt idx hidx_lt := by
      obtain ⟨hp0, hw0⟩ := hSlCur 0 (by omega)
      have hlt_idx : start[d - 1]'(by omega) + 0 < idx := by omega
      have hle := hperm_mono (start[d - 1]'(by omega) + 0) idx hp0 hidx_lt hlt_idx
      rw [hw0] at hle
      exact lt_of_le_of_ne hle (Ne.symm hweq)
    have hdf : d < 2 ^ w := by omega
    have hd1f : d + 1 < 2 ^ w := by omega
    have huwf : workBase + n < 2 ^ w := by omega
    have hfrf : workBase + 2 * n < 2 ^ w := by omega
    have hstf : workBase + 3 * n < 2 ^ w := by omega
    have hfaddr : workBase + 2 * n + (d - 1) < 2 ^ w := by omega
    have huaddr : workBase + n + d < 2 ^ w := by omega
    have hsaddr : workBase + 3 * n + d < 2 ^ w := by omega
    let u5 := u4.set rU (.inl (d - 1))
    have s5 : RealExecWithin w (.op (RealOp.wSub rU rD rOne)) u4 u5 1 := by
      have h4D : u4.regs rD = .inl d := by
        dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huD]
      have h41 : u4.regs rOne = .inl 1 := by
        dsimp only [u4, u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      exact RealExecWithin.wSub (w := w) u4 rU rD rOne h4D h41 hdf h1f hd1
    let u6 := u5.set rAddr (.inl (workBase + 2 * n + (d - 1)))
    have s6 : RealExecWithin w (.op (RealOp.wAdd rAddr rFreq rU)) u5 u6 1 := by
      have h5Fr : u5.regs rFreq = .inl (workBase + 2 * n) := by
        dsimp only [u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huFr]
      have h5U : u5.regs rU = .inl (d - 1) := by dsimp only [u5]; rw [set_regs_eq]
      exact RealExecWithin.wAdd (w := w) u5 rAddr rFreq rU h5Fr h5U hfrf (by omega) hfaddr
    let u7 := u6.write (workBase + 2 * n + (d - 1)) (.inl curF)
    have s7 : RealExecWithin w (.op (.store rAddr rAddr2)) u6 u7 1 := by
      have h6CF : u6.regs rAddr2 = .inl curF := by
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huCF]
      simpa only [u7, h6CF] using RealExecWithin.store (w := w) u6 rAddr rAddr2
        (by dsimp only [u6]; rw [set_regs_eq]) hfaddr
        (by rw [h6CF]; simp [Algebraic.admissible]; omega)
    let u8 := u7.set rAddr (.inl (workBase + n + d))
    have s8 : RealExecWithin w (.op (RealOp.wAdd rAddr rUniqW rD)) u7 u8 1 := by
      have h7UW : u7.regs rUniqW = .inl (workBase + n) := by
        change u6.regs rUniqW = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huUW]
      have h7D : u7.regs rD = .inl d := by
        change u6.regs rD = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huD]
      exact RealExecWithin.wAdd (w := w) u7 rAddr rUniqW rD h7UW h7D huwf hdf huaddr
    let u9 := u8.write (workBase + n + d) (.inr (wAt idx hidx_lt))
    have s9 : RealExecWithin w (.op (.store rAddr rW)) u8 u9 1 := by
      have h8W : u8.regs rW = .inr (wAt idx hidx_lt) := by
        change u6.regs rW = _
        dsimp only [u6, u5, u4]
        rw [set_regs_ne, set_regs_ne, set_regs_eq]
      simpa only [u9, h8W] using RealExecWithin.store (w := w) u8 rAddr rW
        (by dsimp only [u8]; rw [set_regs_eq]) huaddr (by rw [h8W]; simp [Algebraic.admissible])
    let u10 := u9.set rAddr (.inl (workBase + 3 * n + d))
    have s10 : RealExecWithin w (.op (RealOp.wAdd rAddr rStart rD)) u9 u10 1 := by
      have h9St : u9.regs rStart = .inl (workBase + 3 * n) := by
        change u8.regs rStart = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rStart = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huSt]
      have h9D : u9.regs rD = .inl d := by
        change u8.regs rD = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rD = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huD]
      exact RealExecWithin.wAdd (w := w) u9 rAddr rStart rD h9St h9D hstf hdf hsaddr
    let u11 := u10.write (workBase + 3 * n + d) (.inl idx)
    have s11 : RealExecWithin w (.op (.store rAddr rI)) u10 u11 1 := by
      have h10I : u10.regs rI = .inl idx := by
        change u8.regs rI = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rI = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI]
      simpa only [u11, h10I] using RealExecWithin.store (w := w) u10 rAddr rI
        (by dsimp only [u10]; rw [set_regs_eq]) hsaddr
        (by rw [h10I]; simp [Algebraic.admissible]; omega)
    let u12 := u11.set rCurW (.inr (wAt idx hidx_lt))
    have s12 : RealExecWithin w (.op (.copy rCurW rW)) u11 u12 1 := by
      have h11W : u11.regs rW = .inr (wAt idx hidx_lt) := by
        change u10.regs rW = _
        dsimp only [u10]; rw [set_regs_ne]
        change u8.regs rW = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rW = _
        dsimp only [u6, u5, u4]; rw [set_regs_ne, set_regs_ne, set_regs_eq]
      simpa only [u12, h11W] using RealExecWithin.copy (w := w) u11 rCurW rW
        (by rw [h11W]; simp [Algebraic.admissible])
    let u13 := u12.set rAddr2 (.inl 1)
    have s13 : RealExecWithin w (.op (RealOp.wConst rAddr2 1)) u12 u13 1 :=
      RealExecWithin.wConst (w := w) u12 rAddr2 h1f
    let u14 := u13.set rD (.inl (d + 1))
    have s14 : RealExecWithin w (.op (RealOp.wAdd rD rD rOne)) u13 u14 1 := by
      have h13D : u13.regs rD = .inl d := by
        dsimp only [u13, u12]; rw [set_regs_ne, set_regs_ne]
        change u10.regs rD = _
        dsimp only [u10]; rw [set_regs_ne]
        change u8.regs rD = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rD = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huD]
      have h131 : u13.regs rOne = .inl 1 := by
        dsimp only [u13, u12]; rw [set_regs_ne, set_regs_ne]
        change u10.regs rOne = _
        dsimp only [u10]; rw [set_regs_ne]
        change u8.regs rOne = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rOne = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      exact RealExecWithin.wAdd (w := w) u13 rD rD rOne h13D h131 hdf h1f hd1f
    have sbranch : RealExecWithin w
        (.branch (RealCond.rEq rW rCurW) (.op (RealOp.wAdd rAddr2 rAddr2 rOne))
          (.seq (.op (RealOp.wSub rU rD rOne))
            (.seq (.op (RealOp.wAdd rAddr rFreq rU))
              (.seq (.op (.store rAddr rAddr2))
                (.seq (.op (RealOp.wAdd rAddr rUniqW rD))
                  (.seq (.op (.store rAddr rW))
                    (.seq (.op (RealOp.wAdd rAddr rStart rD))
                      (.seq (.op (.store rAddr rI))
                        (.seq (.op (.copy rCurW rW))
                          (.seq (.op (RealOp.wConst rAddr2 1))
                            (.op (RealOp.wAdd rD rD rOne))))))))))))
        u4 u14 12 := RealExecWithin.branch_neg hev_f
      (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq (s12.seq (s13.seq s14)))))))))
    let u15 := u14.set rI (.inl (idx + 1))
    have s15 : RealExecWithin w (.op (RealOp.wAdd rI rI rOne)) u14 u15 1 := by
      have h14I : u14.regs rI = .inl idx := by
        dsimp only [u14, u13, u12]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
        change u10.regs rI = _
        dsimp only [u10]; rw [set_regs_ne]
        change u8.regs rI = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rI = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI]
      have h141 : u14.regs rOne = .inl 1 := by
        dsimp only [u14, u13, u12]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
        change u10.regs rOne = _
        dsimp only [u10]; rw [set_regs_ne]
        change u8.regs rOne = _
        dsimp only [u8]; rw [set_regs_ne]
        change u6.regs rOne = _
        dsimp only [u6, u5, u4, u3, u2, u1]
        rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
      exact RealExecWithin.wAdd (w := w) u14 rI rI rOne h14I h141 hif h1f hi1f
    have sfull : RealExecWithin w groupBody u u15 17 := by
      refine (s1.seq (s2.seq (s3.seq (s4.seq (sbranch.seq s15))))).mono ?_
      norm_num
    have h15_keep : ∀ r' : Fin 16, r' ≠ rI → r' ≠ rD → r' ≠ rAddr2 → r' ≠ rCurW →
        r' ≠ rAddr → r' ≠ rU → r' ≠ rW → r' ≠ rV → u15.regs r' = u.regs r' := by
      intro r' h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [u15, u14, u13, u12]
      rw [set_regs_ne _ _ h1, set_regs_ne _ _ h2, set_regs_ne _ _ h3, set_regs_ne _ _ h4]
      change u10.regs r' = _
      dsimp only [u10]; rw [set_regs_ne _ _ h5]
      change u8.regs r' = _
      dsimp only [u8]; rw [set_regs_ne _ _ h5]
      change u6.regs r' = _
      dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne _ _ h5, set_regs_ne _ _ h6, set_regs_ne _ _ h7, set_regs_ne _ _ h5,
        set_regs_ne _ _ h8, set_regs_ne _ _ h5]
    refine ⟨u15, sfull, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      d + 1, 1, uniqW ++ [wAt idx hidx_lt], freqPrev ++ [curF], start ++ [idx],
      by omega, by omega, ?_, ?_, le_rfl,
      by simp [hUW_len], by simp [hFr_len]; omega, by simp [hSt_len],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · exact (h15_keep rN (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans huN
    · exact (h15_keep rWt (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans huWt
    · exact (h15_keep rWork (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans huWork
    · exact (h15_keep rUniqW (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans huUW
    · exact (h15_keep rFreq (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans huFr
    · exact (h15_keep rStart (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans huSt
    · exact (h15_keep rOne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hu1
    · dsimp only [u15]; rw [set_regs_eq]
    · intro a ha
      dsimp only [u15, u14, u13, u12, u11, u10, u9, u8, u7]
      change Function.update (Function.update (Function.update u.mem
          (workBase + 2 * n + (d - 1)) (.inl curF))
          (workBase + n + d) (.inr (wAt idx hidx_lt)))
        (workBase + 3 * n + d) (.inl idx) a = x2mem a
      have hne1 : a ≠ workBase + 3 * n + d := by rcases ha with h1 | h2 <;> omega
      have hne2 : a ≠ workBase + n + d := by rcases ha with h1 | h2 <;> omega
      have hne3 : a ≠ workBase + 2 * n + (d - 1) := by rcases ha with h1 | h2 <;> omega
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3]
      exact huPres a ha
    · dsimp only [u15, u14]; rw [set_regs_ne, set_regs_eq]
    · dsimp only [u15, u14, u13]; rw [set_regs_ne, set_regs_ne, set_regs_eq]
    · intro i hi
      dsimp only [u15, u14, u13, u12, u11, u10, u9, u8, u7]
      change Function.update (Function.update (Function.update u.mem
          (workBase + 2 * n + (d - 1)) (.inl curF))
          (workBase + n + d) (.inr (wAt idx hidx_lt)))
        (workBase + 3 * n + d) (.inl idx) (workBase + n + i) = _
      by_cases hid : i = d
      · rcases hid with rfl
        have hne1 : workBase + n + i ≠ workBase + 3 * n + i := by omega
        rw [Function.update_of_ne hne1, Function.update_self,
          List.getElem_append_right (by omega)]
        simp [hUW_len]
      · have hne1 : workBase + n + i ≠ workBase + 3 * n + d := by omega
        have hne2 : workBase + n + i ≠ workBase + n + d := by omega
        have hne3 : workBase + n + i ≠ workBase + 2 * n + (d - 1) := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, List.getElem_append_left (by omega)]
        exact hUW_mem i (by omega)
    · intro i hi
      dsimp only [u15, u14, u13, u12, u11, u10, u9, u8, u7]
      change Function.update (Function.update (Function.update u.mem
          (workBase + 2 * n + (d - 1)) (.inl curF))
          (workBase + n + d) (.inr (wAt idx hidx_lt)))
        (workBase + 3 * n + d) (.inl idx) (workBase + 2 * n + i) = _
      by_cases hid : i = d - 1
      · subst hid
        have hne1 : workBase + 2 * n + (d - 1) ≠ workBase + 3 * n + d := by omega
        have hne2 : workBase + 2 * n + (d - 1) ≠ workBase + n + d := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_self, List.getElem_append_right (by omega)]
        simp [hFr_len]
      · have hne1 : workBase + 2 * n + i ≠ workBase + 3 * n + d := by omega
        have hne2 : workBase + 2 * n + i ≠ workBase + n + d := by omega
        have hne3 : workBase + 2 * n + i ≠ workBase + 2 * n + (d - 1) := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, List.getElem_append_left (by omega)]
        exact hFr_mem i (by omega)
    · intro i hi
      dsimp only [u15, u14, u13, u12, u11, u10, u9, u8, u7]
      change Function.update (Function.update (Function.update u.mem
          (workBase + 2 * n + (d - 1)) (.inl curF))
          (workBase + n + d) (.inr (wAt idx hidx_lt)))
        (workBase + 3 * n + d) (.inl idx) (workBase + 3 * n + i) = _
      by_cases hid : i = d
      · subst hid
        rw [Function.update_self, List.getElem_append_right (by omega)]
        simp [hSt_len]
      · have hne1 : workBase + 3 * n + i ≠ workBase + 3 * n + d := by omega
        have hne2 : workBase + 3 * n + i ≠ workBase + n + d := by omega
        have hne3 : workBase + 3 * n + i ≠ workBase + 2 * n + (d - 1) := by omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, List.getElem_append_left (by omega)]
        exact hSt_mem i (by omega)
    · rw [List.pairwise_append]
      refine ⟨hUW_strict, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      by_cases hk_last : k = d - 1
      · subst hk_last; exact hprev_lt_w
      · have hlt := List.pairwise_iff_getElem.mp hUW_strict k (d - 1) hk (by omega) (by omega)
        exact hlt.trans hprev_lt_w
    · dsimp only [u15, u14, u13, u12]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq,
        List.getElem_append_right (by omega)]
      simp [hUW_len]
    · rw [List.getElem_append_left (by omega)]; exact hSt0
    · intro i hi
      by_cases hil : i + 1 = d
      · have hieq : i = d - 1 := by omega
        subst hieq
        have hF : (freqPrev ++ [curF])[d - 1]'(by
            rw [List.length_append, List.length_singleton, hFr_len]; omega) = curF := by
          rw [List.getElem_append_right (by omega)]; simp [hFr_len]
        have hS1 : (start ++ [idx])[d - 1 + 1]'(by
            rw [List.length_append, List.length_singleton, hSt_len]; omega) = idx := by
          rw [List.getElem_append_right (by omega)]
          have hsub : d - 1 + 1 - start.length = 0 := by omega
          simp [hsub]
        have hS0 : (start ++ [idx])[d - 1]'(by
            rw [List.length_append, List.length_singleton, hSt_len]; omega) =
            start[d - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hF, hS1, hS0]
        exact ⟨hCF1, hEnd.symm⟩
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega)]
        exact hSt_step i (by omega)
    · rw [List.getElem_append_right (by omega)]; simp [hSt_len]
    · intro i hi off hoff
      by_cases hieq : i = d - 1
      · subst hieq
        rw [List.getElem_append_right (by omega)] at hoff
        simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero] at hoff
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hSlCur off hoff
      · rw [List.getElem_append_left (by omega)] at hoff
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hSlPrev i (by omega) off hoff
    · intro off hoff
      have hoff0 : off = 0 := by omega
      subst hoff0
      have hS : (start ++ [idx])[d]'(by simp [hSt_len]) = idx := by
        rw [List.getElem_append_right (by omega)]; simp [hSt_len]
      have hU : (uniqW ++ [wAt idx hidx_lt])[d]'(by simp [hUW_len]) = wAt idx hidx_lt := by
        rw [List.getElem_append_right (by omega)]; simp [hUW_len]
      refine ⟨by simp only [Nat.add_sub_cancel, hS]; omega, ?_⟩
      simp only [Nat.add_sub_cancel, hS, hU, Nat.add_zero, wAt]

private theorem exec_groupCode {w n wtBase workBase : ℕ} (x2 : RealData 16) (wt : Fin n → ℝ)
    (perm : List ℕ) (hn : 1 ≤ n) (hdisj : wtBase + n ≤ workBase)
    (hfit : workBase + 4 * n + 2 < 2 ^ w)
    (hperm_len : perm.length = n) (hperm_perm : perm.Perm (List.range n))
    (hperm_mono : ∀ (a : ℕ) (ha_lt : a < n) (b : ℕ), a < b → ∀ (hb_lt : b < n),
      ∃ (ha : perm[a]'(hperm_len ▸ ha_lt) < n)
        (hb : perm[b]'(hperm_len ▸ hb_lt) < n),
        wt ⟨perm[a]'(hperm_len ▸ ha_lt), ha⟩ ≤
          wt ⟨perm[b]'(hperm_len ▸ hb_lt), hb⟩)
    (hrN : x2.regs rN = .inl n) (hrWt : x2.regs rWt = .inl wtBase)
    (hrWork : x2.regs rWork = .inl workBase) (hr1 : x2.regs rOne = .inl 1)
    (hmPerm : ∀ (k : ℕ) (hk : k < n), x2.mem (workBase + k) = .inl (perm[k]'(hperm_len ▸ hk)))
    (hmWt : ∀ v : Fin n, x2.mem (wtBase + v.val) = .inr (wt v)) :
    ∃ (y : RealData 16) (d : ℕ)
      (_wg : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
        (workBase + 3 * n) y.mem),
      RealExecWithin w groupCode x2 y (19 * n + 17) ∧
      y.regs rN = .inl n ∧ y.regs rWt = .inl wtBase ∧ y.regs rWork = .inl workBase ∧
      y.regs rD = .inl d ∧ 1 ≤ d ∧ d ≤ n ∧
      (∀ a, a < workBase ∨ workBase + 4 * n ≤ a → y.mem a = x2.mem a) := by
  have hperm_lt : ∀ p ∈ perm, p < n := fun p hp =>
    List.mem_range.mp (hperm_perm.subset hp)
  have hperm_mono' : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a < b →
      wt ⟨perm[a]'(hperm_len ▸ ha), hperm_lt _ (List.getElem_mem _)⟩ ≤
      wt ⟨perm[b]'(hperm_len ▸ hb), hperm_lt _ (List.getElem_mem _)⟩ := by
    intro a b ha hb hab
    obtain ⟨_, _, hle⟩ := hperm_mono a ha b hab hb
    exact hle
  have h1f : 1 < 2 ^ w := by omega
  have hnf : n < 2 ^ w := by omega
  have hwf : workBase < 2 ^ w := by omega
  have hwtf : wtBase < 2 ^ w := by omega
  have huwf : workBase + n < 2 ^ w := by omega
  have hfrf : workBase + 2 * n < 2 ^ w := by omega
  have hstf : workBase + 3 * n < 2 ^ w := by omega
  let v0 := perm[0]'(by omega)
  have hv0_lt : v0 < n := hperm_lt _ (List.getElem_mem _)
  have hv0f : v0 < 2 ^ w := by omega
  have hwtv0f : wtBase + v0 < 2 ^ w := by omega
  have hm_v0 : x2.mem workBase = .inl v0 := by simpa using hmPerm 0 hn
  have hm_w0 : x2.mem (wtBase + v0) = .inr (wt ⟨v0, hv0_lt⟩) := hmWt ⟨v0, hv0_lt⟩
  let a1 := x2.set rUniqW (.inl (workBase + n))
  have s1 : RealExecWithin w (.op (RealOp.wAdd rUniqW rWork rN)) x2 a1 1 :=
    RealExecWithin.wAdd (w := w) x2 rUniqW rWork rN hrWork hrN hwf hnf huwf
  let a2 := a1.set rFreq (.inl (workBase + 2 * n))
  have s2 : RealExecWithin w (.op (RealOp.wAdd rFreq rUniqW rN)) a1 a2 1 := by
    have h1UW : a1.regs rUniqW = .inl (workBase + n) := by dsimp only [a1]; rw [set_regs_eq]
    have h1N : a1.regs rN = .inl n := by dsimp only [a1]; rw [set_regs_ne, hrN]
    simpa only [a2, show workBase + n + n = workBase + 2 * n by omega] using
      RealExecWithin.wAdd (w := w) a1 rFreq rUniqW rN h1UW h1N huwf hnf (by omega)
  let a3 := a2.set rStart (.inl (workBase + 3 * n))
  have s3 : RealExecWithin w (.op (RealOp.wAdd rStart rFreq rN)) a2 a3 1 := by
    have h2Fr : a2.regs rFreq = .inl (workBase + 2 * n) := by dsimp only [a2]; rw [set_regs_eq]
    have h2N : a2.regs rN = .inl n := by dsimp only [a2, a1]; rw [set_regs_ne, set_regs_ne, hrN]
    simpa only [a3, show workBase + 2 * n + n = workBase + 3 * n by omega] using
      RealExecWithin.wAdd (w := w) a2 rStart rFreq rN h2Fr h2N hfrf hnf (by omega)
  let a4 := a3.set rV (.inl v0)
  have s4 : RealExecWithin w (.op (.load rV rWork)) a3 a4 1 := by
    have h3Wk : a3.regs rWork = .inl workBase := by
      dsimp only [a3, a2, a1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, hrWork]
    have hm3 : a3.mem workBase = .inl v0 := hm_v0
    simpa only [a4, hm3] using RealExecWithin.load (w := w) a3 rV rWork h3Wk hwf
      (by rw [hm3]; simp [Algebraic.admissible]; omega)
  let a5 := a4.set rAddr (.inl (wtBase + v0))
  have s5 : RealExecWithin w (.op (RealOp.wAdd rAddr rWt rV)) a4 a5 1 := by
    have h4Wt : a4.regs rWt = .inl wtBase := by
      dsimp only [a4, a3, a2, a1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hrWt]
    have h4V : a4.regs rV = .inl v0 := by dsimp only [a4]; rw [set_regs_eq]
    exact RealExecWithin.wAdd (w := w) a4 rAddr rWt rV h4Wt h4V hwtf hv0f hwtv0f
  let a6 := a5.set rCurW (.inr (wt ⟨v0, hv0_lt⟩))
  have s6 : RealExecWithin w (.op (.load rCurW rAddr)) a5 a6 1 := by
    have hm5 : a5.mem (wtBase + v0) = .inr (wt ⟨v0, hv0_lt⟩) := hm_w0
    simpa only [a6, hm5] using RealExecWithin.load (w := w) a5 rCurW rAddr
      (by dsimp only [a5]; rw [set_regs_eq]) hwtv0f
      (by rw [hm5]; simp [Algebraic.admissible])
  let a7 := a6.write (workBase + n) (.inr (wt ⟨v0, hv0_lt⟩))
  have s7 : RealExecWithin w (.op (.store rUniqW rCurW)) a6 a7 1 := by
    have h6UW : a6.regs rUniqW = .inl (workBase + n) := by
      dsimp only [a6, a5, a4, a3, a2, a1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
    have h6CW : a6.regs rCurW = .inr (wt ⟨v0, hv0_lt⟩) := by dsimp only [a6]; rw [set_regs_eq]
    simpa only [a7, h6CW] using RealExecWithin.store (w := w) a6 rUniqW rCurW h6UW huwf
      (by rw [h6CW]; simp [Algebraic.admissible])
  let a8 := a7.set rAddr2 (.inl 0)
  have s8 : RealExecWithin w (.op (RealOp.wConst rAddr2 0)) a7 a8 1 :=
    RealExecWithin.wConst (w := w) a7 rAddr2 (by omega)
  let a9 := a8.write (workBase + 3 * n) (.inl 0)
  have s9 : RealExecWithin w (.op (.store rStart rAddr2)) a8 a9 1 := by
    have h8St : a8.regs rStart = .inl (workBase + 3 * n) := by
      dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rStart = _
      dsimp only [a6, a5, a4, a3]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
    have h8A2 : a8.regs rAddr2 = .inl 0 := by dsimp only [a8]; rw [set_regs_eq]
    simpa only [a9, h8A2] using RealExecWithin.store (w := w) a8 rStart rAddr2 h8St hstf
      (by rw [h8A2]; simp [Algebraic.admissible])
  let a10 := a9.set rAddr2 (.inl 1)
  have s10 : RealExecWithin w (.op (RealOp.wConst rAddr2 1)) a9 a10 1 :=
    RealExecWithin.wConst (w := w) a9 rAddr2 h1f
  let a11 := a10.set rD (.inl 1)
  have s11 : RealExecWithin w (.op (RealOp.wConst rD 1)) a10 a11 1 :=
    RealExecWithin.wConst (w := w) a10 rD h1f
  let a12 := a11.set rI (.inl 1)
  have s12 : RealExecWithin w (.op (RealOp.wConst rI 1)) a11 a12 1 :=
    RealExecWithin.wConst (w := w) a11 rI h1f
  have sinit : RealExecWithin w initGroup x2 a12 12 :=
    s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq
      (s11.seq s12))))))))))
  let Inv : RealData 16 → Prop := fun u =>
    ∃ idx, idx ≤ n ∧
      Nonempty (RealGroupState n wtBase workBase idx wt perm hperm_len hperm_lt x2.mem u)
  let μ : RealData 16 → ℕ := fun u =>
    n - (match u.regs rI with | .inl k => k | .inr _ => 0)
  have ha12_inv : Inv a12 := by
    refine ⟨1, hn, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      1, 1, [wt ⟨v0, hv0_lt⟩], [], [0], le_rfl, le_rfl, ?_, ?_, le_rfl,
      rfl, rfl, rfl, ?_, fun _ hi => absurd hi (Nat.not_lt_zero _), ?_,
      List.pairwise_singleton _ _, ?_, rfl, fun _ hi => by omega, rfl,
      fun _ hi => by omega, ?_⟩⟩⟩
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rN = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rN = _; dsimp only [a6, a5, a4, a3, a2, a1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hrN]
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rWt = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rWt = _; dsimp only [a6, a5, a4, a3, a2, a1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hrWt]
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rWork = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rWork = _; dsimp only [a6, a5, a4, a3, a2, a1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hrWork]
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rUniqW = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rUniqW = _; dsimp only [a6, a5, a4, a3, a2, a1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rFreq = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rFreq = _; dsimp only [a6, a5, a4, a3, a2]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rStart = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rStart = _; dsimp only [a6, a5, a4, a3]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rOne = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rOne = _; dsimp only [a6, a5, a4, a3, a2, a1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hr1]
    · dsimp only [a12]; rw [set_regs_eq]
    · intro a ha
      dsimp only [a12, a11, a10, a9, a8, a7]
      change Function.update (Function.update x2.mem (workBase + n) (.inr (wt ⟨v0, hv0_lt⟩)))
        (workBase + 3 * n) (.inl 0) a = x2.mem a
      have hne1 : a ≠ workBase + 3 * n := by rcases ha with h1 | h2 <;> omega
      have hne2 : a ≠ workBase + n := by rcases ha with h1 | h2 <;> omega
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    · dsimp only [a12, a11]; rw [set_regs_ne, set_regs_eq]
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_eq]
    · intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      dsimp only [a12, a11, a10, a9, a8, a7]
      change Function.update (Function.update x2.mem (workBase + n) (.inr (wt ⟨v0, hv0_lt⟩)))
        (workBase + 3 * n) (.inl 0) (workBase + n + 0) = _
      have hne : workBase + n + 0 ≠ workBase + 3 * n := by omega
      rw [Function.update_of_ne hne, Nat.add_zero, Function.update_self]; rfl
    · intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      dsimp only [a12, a11, a10, a9, a8, a7]
      change Function.update (Function.update x2.mem (workBase + n) (.inr (wt ⟨v0, hv0_lt⟩)))
        (workBase + 3 * n) (.inl 0) (workBase + 3 * n + 0) = _
      rw [Nat.add_zero, Function.update_self]; rfl
    · dsimp only [a12, a11, a10]; rw [set_regs_ne, set_regs_ne, set_regs_ne]
      change a8.regs rCurW = _; dsimp only [a8]; rw [set_regs_ne]
      change a6.regs rCurW = _; dsimp only [a6]; rw [set_regs_eq]; rfl
    · intro off hoff
      have hoff0 : off = 0 := Nat.lt_one_iff.mp hoff
      subst hoff0
      exact ⟨by simpa only [tsub_self, List.getElem_cons_zero, add_zero] using
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hn), rfl⟩
  have hbody : ∀ u, Inv u → (RealCond.wLt rI rN).eval w u = some true →
      ∃ v, RealExecWithin w groupBody u v 17 ∧ Inv v ∧ μ v < μ u := by
    intro u ⟨idx, hle, ⟨hs⟩⟩ hcond
    have hif : idx < 2 ^ w := by omega
    rw [RealCond.wLt_eval u rI rN hs.hrI hs.hrN hif hnf, Option.some.injEq,
      decide_eq_true_eq] at hcond
    obtain ⟨v, ev, ⟨hvs⟩⟩ :=
      exec_groupBody wt perm hperm_len hperm_lt hperm_mono' x2.mem hmPerm hmWt hdisj hfit u hs hcond
    refine ⟨v, ev, ⟨idx + 1, hcond, ⟨hvs⟩⟩, ?_⟩
    dsimp only [μ]; rw [hvs.hrI, hs.hrI]; dsimp only
    exact Nat.sub_lt_sub_left hcond (Nat.lt_succ_self idx)
  have hfalse : ∀ u, Inv u →
      (RealCond.wLt rI rN).eval w u = some true ∨
      (RealCond.wLt rI rN).eval w u = some false := by
    intro u ⟨idx, hle, ⟨hs⟩⟩
    rw [RealCond.wLt_eval u rI rN hs.hrI hs.hrN (by omega) hnf]
    cases decide (idx < n) <;> simp
  obtain ⟨x4, ex4, ⟨idx, hle, ⟨hx4⟩⟩, hcond⟩ :=
    RealExecWithin.loop_invariant (w := w) (T := 17) Inv μ hbody hfalse ha12_inv
  rw [RealCond.wLt_eval x4 rI rN hx4.hrI hx4.hrN (by omega) hnf, Option.some.injEq,
    decide_eq_false_iff_not, Nat.not_lt] at hcond
  have hidx_eq : idx = n := Nat.le_antisymm hle hcond
  subst idx
  obtain ⟨h4N, h4Wt, h4Work, h4UW, h4Fr, h4St, h41, h4I, h4Pres,
    d, curF, uniqW, freqPrev, start, hd1, hd_le, h4D, h4CF, hCF1,
    hUW_len, hFr_len, hSt_len, hUW_mem, hFr_mem, hSt_mem, hUW_strict, _,
    hSt0, hSt_step, hEnd, hSlPrev, hSlCur⟩ := hx4
  have hdf : d < 2 ^ w := by omega
  have hfend : workBase + 2 * n + (d - 1) < 2 ^ w := by omega
  have hcf_f : curF < 2 ^ w := by omega
  let b1 := x4.set rU (.inl (d - 1))
  have f1 : RealExecWithin w (.op (RealOp.wSub rU rD rOne)) x4 b1 1 :=
    RealExecWithin.wSub (w := w) x4 rU rD rOne h4D h41 hdf h1f hd1
  let b2 := b1.set rAddr (.inl (workBase + 2 * n + (d - 1)))
  have f2 : RealExecWithin w (.op (RealOp.wAdd rAddr rFreq rU)) b1 b2 1 := by
    have hb1Fr : b1.regs rFreq = .inl (workBase + 2 * n) := by
      dsimp only [b1]; rw [set_regs_ne, h4Fr]
    have hb1U : b1.regs rU = .inl (d - 1) := by dsimp only [b1]; rw [set_regs_eq]
    exact RealExecWithin.wAdd (w := w) b1 rAddr rFreq rU hb1Fr hb1U hfrf (by omega) hfend
  let y := b2.write (workBase + 2 * n + (d - 1)) (.inl curF)
  have f3 : RealExecWithin w (.op (.store rAddr rAddr2)) b2 y 1 := by
    have hb2CF : b2.regs rAddr2 = .inl curF := by
      dsimp only [b2, b1]; rw [set_regs_ne, set_regs_ne, h4CF]
    simpa only [y, hb2CF] using RealExecWithin.store (w := w) b2 rAddr rAddr2
      (by dsimp only [b2]; rw [set_regs_eq]) hfend
      (by rw [hb2CF]; simp [Algebraic.admissible]; omega)
  have sfin : RealExecWithin w finGroup x4 y 3 := f1.seq (f2.seq f3)
  have hmu : μ a12 = n - 1 := by dsimp only [μ, a12]; rw [set_regs_eq]
  have hmem_pres : ∀ a, a < workBase + n ∨ workBase + 4 * n ≤ a → y.mem a = x2.mem a := by
    intro a ha
    dsimp only [y]
    change Function.update x4.mem (workBase + 2 * n + (d - 1)) (.inl curF) a = x2.mem a
    have hne : a ≠ workBase + 2 * n + (d - 1) := by rcases ha with h1 | h2 <;> omega
    rw [Function.update_of_ne hne]
    exact h4Pres a ha
  have hwg : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
      (workBase + 3 * n) y.mem := by
    refine ⟨hd1, hd_le, perm, hperm_perm, ?_, uniqW, hUW_len, ?_, hUW_strict,
      freqPrev ++ [curF], by simp [hFr_len]; omega, ?_, start, hSt_len, ?_,
      ?_, ?_, hSt0, ?_, ?_, ?_⟩
    · intro i hi
      rw [hmem_pres _ (Or.inl (by omega))]
      exact hmPerm i hi
    · intro i hi
      dsimp only [y]
      change Function.update x4.mem (workBase + 2 * n + (d - 1)) (.inl curF)
        (workBase + n + i) = _
      have hne : workBase + n + i ≠ workBase + 2 * n + (d - 1) := by omega
      rw [Function.update_of_ne hne]
      exact hUW_mem i hi
    · intro i hi
      dsimp only [y]
      change Function.update x4.mem (workBase + 2 * n + (d - 1)) (.inl curF)
        (workBase + 2 * n + i) = _
      by_cases hie : i = d - 1
      · subst hie
        rw [Function.update_self, List.getElem_append_right (by omega)]
        simp [hFr_len]
      · have hne : workBase + 2 * n + i ≠ workBase + 2 * n + (d - 1) := by omega
        rw [Function.update_of_ne hne, List.getElem_append_left (by omega)]
        exact hFr_mem i (by omega)
    · intro i hi
      dsimp only [y]
      change Function.update x4.mem (workBase + 2 * n + (d - 1)) (.inl curF)
        (workBase + 3 * n + i) = _
      have hne : workBase + 3 * n + i ≠ workBase + 2 * n + (d - 1) := by omega
      rw [Function.update_of_ne hne]
      exact hSt_mem i hi
    · intro i hi
      by_cases hie : i = d - 1
      · subst hie; rw [List.getElem_append_right (by omega)]; simpa [hFr_len] using hCF1
      · rw [List.getElem_append_left (by omega)]; exact (hSt_step i (by omega)).1
    · intro i hi
      by_cases hie : i = d - 1
      · subst hie
        rw [List.getElem_append_right (by omega)]
        simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero]
        omega
      · rw [List.getElem_append_left (by omega)]
        have hst_le : ∀ (j : ℕ) (hj : j < d), start[j]'(by omega) ≤ n := by
          intro j hj
          suffices ∀ m (j : ℕ) (hj : j < d), d - 1 - j = m → start[j]'(by omega) ≤ n from
            this (d - 1 - j) j hj rfl
          intro m
          induction m with
          | zero =>
            intro j hj hm
            have hje : j = d - 1 := by omega
            have hst_eq : start[j]'(by omega) = start[d - 1]'(by omega) := by congr 1
            have := hEnd
            omega
          | succ m ih =>
            intro j hj hm
            have hstep := (hSt_step j (by omega)).2
            have hnext := ih (j + 1) (by omega) (by omega)
            omega
        have hnext_le := hst_le (i + 1) (by omega)
        have hstep := (hSt_step i (by omega)).2
        omega
    · intro i hi
      rw [List.getElem_append_left (by omega)]
      exact (hSt_step i hi).2
    · rw [List.getElem_append_right (by omega)]
      simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero]
      exact hEnd
    · intro i hi off hoff
      by_cases hie : i = d - 1
      · subst hie
        rw [List.getElem_append_right (by omega)] at hoff
        simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero] at hoff
        obtain ⟨hp, hw⟩ := hSlCur off hoff
        exact ⟨hperm_lt _ (List.getElem_mem _), hw⟩
      · rw [List.getElem_append_left (by omega)] at hoff
        obtain ⟨hp, hw⟩ := hSlPrev i (by omega) off hoff
        exact ⟨hperm_lt _ (List.getElem_mem _), hw⟩
  refine ⟨y, d, hwg, (sinit.seq (ex4.seq sfin)).mono ?_, ?_, ?_, ?_, ?_, hd1, hd_le,
    fun a ha => hmem_pres a (by rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr h])⟩
  · rw [hmu]; omega
  · change b2.regs rN = _; dsimp only [b2, b1]; rw [set_regs_ne, set_regs_ne, h4N]
  · change b2.regs rWt = _; dsimp only [b2, b1]; rw [set_regs_ne, set_regs_ne, h4Wt]
  · change b2.regs rWork = _; dsimp only [b2, b1]; rw [set_regs_ne, set_regs_ne, h4Work]
  · change b2.regs rD = _; dsimp only [b2, b1]; rw [set_regs_ne, set_regs_ne, h4D]

/-! #### Combined Program `RealSortAndGroup.code` and `RealSortAndGroup.exec` -/

/-- Full deterministic `O(n^2)` `Algebraic.real` sorting and grouping program (`RealSortAndGroup`):
initializes `perm[i] = .inl i`, sorts by exact real weights via `RealCond.rLt`, and groups into
`uniqW` (at `workBase + n`), `freq` (at `workBase + 2 * n`), `start` (at `workBase + 3 * n`),
and `rD = .inl d`. Assumes `1 ≤ n`. -/
def code : RealCode 16 :=
  .seq initPermCode
  (.seq sortPermCode
        groupCode)

theorem code_size : code.size = 70 := by
  simp only [code, groupCode, initGroup, groupBody, finGroup,
    RealCode.size_op, RealCode.size_seq, RealCode.size_branch, RealCode.size_loop,
    initPermCode_size, sortPermCode_size]

/-- Certified execution theorem for `RealSortAndGroup.code` (`1 ≤ n`): executes in
`≤ 15 * (n * n) + 35 * n + 25` instructions, produces a valid `RealWeightGroups`, and
preserves all memory strictly below `workBase`. -/
theorem exec {w n wtBase workBase : ℕ} (x : RealData 16) (wt : Fin n → ℝ)
    (hn : 1 ≤ n) (hdisj : wtBase + n ≤ workBase)
    (hfit : workBase + 4 * n + 2 < 2 ^ w)
    (hrN : x.regs rN = .inl n) (hrWt : x.regs rWt = .inl wtBase)
    (hrWork : x.regs rWork = .inl workBase)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = .inr (wt v)) :
    ∃ (y : RealData 16) (d : ℕ)
      (_wg : RealWeightGroups n d wt workBase (workBase + n) (workBase + 2 * n)
        (workBase + 3 * n) y.mem),
      RealExecWithin w code x y (15 * (n * n) + 35 * n + 25) ∧
      y.regs rN = .inl n ∧ y.regs rWt = .inl wtBase ∧
      y.regs rWork = .inl workBase ∧ y.regs rD = .inl d ∧
      1 ≤ d ∧ d ≤ n ∧
      ∀ a < workBase, y.mem a = x.mem a := by
  obtain ⟨x1, ex1, h1N, h1Wt, h1Work, h11, hmPerm0, h1Pres⟩ :=
    exec_initPerm x wt hn hfit hrN hrWt hrWork hmWt
  have hm1Wt : ∀ v : Fin n, x1.mem (wtBase + v.val) = .inr (wt v) := fun v => by
    rw [h1Pres _ (Or.inl (by omega))]; exact hmWt v
  obtain ⟨x2, perm, hplen, ex2, h2N, h2Wt, h2Work, h21, hpp, hmono, hmPerm, h2Pres⟩ :=
    exec_sortPerm x1 wt hn hdisj hfit h1N h1Wt h1Work h11 hmPerm0 hm1Wt
  have hm2Wt : ∀ v : Fin n, x2.mem (wtBase + v.val) = .inr (wt v) := fun v => by
    rw [h2Pres _ (Or.inl (by omega))]; exact hm1Wt v
  obtain ⟨y, d, hwg, ex3, hyN, hyWt, hyWork, hyD, hd1, hd_le, hyPres⟩ :=
    exec_groupCode x2 wt perm hn hdisj hfit hplen hpp hmono h2N h2Wt h2Work h21 hmPerm hm2Wt
  refine ⟨y, d, hwg, (ex1.seq (ex2.seq ex3)).mono (by nlinarith),
    hyN, hyWt, hyWork, hyD, hd1, hd_le, fun a ha => ?_⟩
  rw [hyPres a (Or.inl (by omega)), h2Pres a (Or.inl (by omega)), h1Pres a (Or.inl ha)]

end RealSortAndGroup

end Papers.arxiv_2605_08588
