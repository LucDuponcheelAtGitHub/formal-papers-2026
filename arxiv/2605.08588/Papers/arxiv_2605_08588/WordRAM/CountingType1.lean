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

public import Papers.arxiv_2605_08588.WordRAM.CountingType1Sub

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Counting: Type-1 Per-Weight Subroutine (`CountingType1`)

Proves the certified execution theorem `CountingType1.exec` for `CountingType1.code mm`
(`main.tex:509-510`), accumulating exact `t1Count G wt' S wg rIdx 0 d` in
`≤ 4 * (n / fVal) * mm.time fVal + 600 * n * fVal + 190 * n` charged instructions.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace CountingType1

private theorem time_step_combine (t1 t2 a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f2 M : ℕ)
    (h1 : t1 ≤ 55 + 7 * a1 + 7 * b1 + 10 * c1 + 45 * d1 + 2 * e1 * M)
    (h2 : t2 ≤ 57 * f2 + 7 * a2 + 7 * b2 + 10 * c2 + 45 * d2 + 2 * e2 * M + 2) :
    t1 + t2 + 2 ≤
      57 * (f2 + 1) + 7 * (a1 + a2) + 7 * (b1 + b2) + 10 * (c1 + c2) +
        45 * (d1 + d2) + 2 * (e1 + e2) * M + 2 := by
  have hmul : 2 * e1 * M + 2 * e2 * M = 2 * (e1 + e2) * M := by ring
  omega

private theorem packAndMatch_Y_inv {n d permBase uniqWBase freqBase startBase yBufBase zBufBase
    rIdx iVal yLen2 bStart2 : ℕ}
    (hi_lt : iVal < d) (wt' : Fin n → ℕ)
    (xMem u2Mem u4Mem u7Mem : ℕ → ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (hcl : ClassLt wg rIdx iVal)
    (hyz : yBufBase + n ≤ zBufBase) (hperm_lt : permBase + n ≤ yBufBase)
    (h2BLe : bStart2 ≤ iVal)
    (hy_bound : yLen2 + wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt) ≤ n)
    (h2MemPres : ∀ a < yBufBase, u2Mem a = xMem a)
    (h2YValid : ∀ t < yLen2, u2Mem (yBufBase + t) < n)
    (h2YInj : ∀ t1 t2, t1 < yLen2 → t2 < yLen2 →
      u2Mem (yBufBase + t1) = u2Mem (yBufBase + t2) → t1 = t2)
    (h2YMem : ∀ y : Fin n, (∃ t < yLen2, u2Mem (yBufBase + t) = y.val) ↔
      ∃ i', bStart2 ≤ i' ∧ i' < iVal ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi'))
    (h4Copied : ∀ t < wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt),
      u4Mem (yBufBase + yLen2 + t) =
        u2Mem (permBase + wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt) + t))
    (h4YMemOld : ∀ t < yLen2, u4Mem (yBufBase + t) = u2Mem (yBufBase + t))
    (h7MemY : ∀ a < zBufBase, u7Mem a = u4Mem a) :
    let fi := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
    (∀ t < yLen2 + fi, u7Mem (yBufBase + t) < n) ∧
    (∀ t1 t2, t1 < yLen2 + fi → t2 < yLen2 + fi →
      u7Mem (yBufBase + t1) = u7Mem (yBufBase + t2) → t1 = t2) ∧
    (∀ y : Fin n, (∃ t < yLen2 + fi, u7Mem (yBufBase + t) = y.val) ↔
      ∃ i', bStart2 ≤ i' ∧ i' < iVal + 1 ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi')) := by
  classical
  let fi := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
  let sti := wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt)
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  have hsi_fi : sti + fi ≤ n := wg.start_add_le iVal hi_lt
  have hYValid : ∀ t < yLen2 + fi, u7Mem (yBufBase + t) < n := fun t ht => by
    rw [h7MemY _ (by omega)]
    by_cases ht_old : t < yLen2
    · rw [h4YMemOld t ht_old]; exact h2YValid t ht_old
    · have ht_off : t - yLen2 < fi := by omega
      have hpos_eq : yBufBase + t = yBufBase + yLen2 + (t - yLen2) := by omega
      rw [hpos_eq, h4Copied _ ht_off, h2MemPres _ (by omega), Nat.add_assoc]
      rw [wg.perm_holds.get (sti + (t - yLen2)) (by rw [hperm_len]; omega)]
      exact hperm_bound _ (List.getElem_mem _)
  refine ⟨hYValid, ?_, ?_⟩
  · intro t1 t2 ht1 ht2 heq
    rw [h7MemY _ (by omega), h7MemY _ (by omega)] at heq
    by_cases h1 : t1 < yLen2 <;> by_cases h2 : t2 < yLen2
    · rw [h4YMemOld t1 h1, h4YMemOld t2 h2] at heq; exact h2YInj t1 t2 h1 h2 heq
    · exfalso
      rw [h4YMemOld t1 h1] at heq
      have hmem1 := h2YValid t1 h1
      let y1 : Fin n := ⟨u2Mem (yBufBase + t1), hmem1⟩
      obtain ⟨i', _, hi'lt, _, hi'd, hwt1⟩ := (h2YMem y1).mp ⟨t1, h1, rfl⟩
      have ht2_off : t2 - yLen2 < fi := by omega
      have hp2 : yBufBase + t2 = yBufBase + yLen2 + (t2 - yLen2) := by omega
      rw [hp2, h4Copied _ ht2_off, h2MemPres (permBase + sti + (t2 - yLen2)) (by omega),
        Nat.add_assoc] at heq
      rw [wg.perm_holds.get (sti + (t2 - yLen2)) (by rw [hperm_len]; omega)] at heq
      obtain ⟨hv2, hwt2⟩ := wg.slice_wt iVal hi_lt (t2 - yLen2) ht2_off
      have hy1_eq : y1 = ⟨wg.perm[sti + (t2 - yLen2)]'_, hv2⟩ := Fin.ext heq
      rw [hy1_eq, hwt2] at hwt1
      have hst := List.pairwise_iff_getElem.mp wg.uniqW_strict i' iVal
        (by rw [wg.uniqW_len]; exact hi'd) (by rw [wg.uniqW_len]; exact hi_lt) hi'lt
      omega
    · exfalso
      rw [h4YMemOld t2 h2] at heq
      let y2 : Fin n := ⟨u2Mem (yBufBase + t2), h2YValid t2 h2⟩
      obtain ⟨i', _, hi'lt, _, hi'd, hwt2⟩ := (h2YMem y2).mp ⟨t2, h2, rfl⟩
      have ht1_off : t1 - yLen2 < fi := by omega
      have hp1 : yBufBase + t1 = yBufBase + yLen2 + (t1 - yLen2) := by omega
      rw [hp1, h4Copied _ ht1_off, h2MemPres (permBase + sti + (t1 - yLen2)) (by omega),
        Nat.add_assoc] at heq
      rw [wg.perm_holds.get (sti + (t1 - yLen2)) (by rw [hperm_len]; omega)] at heq
      obtain ⟨hv1, hwt1⟩ := wg.slice_wt iVal hi_lt (t1 - yLen2) ht1_off
      have hy2_eq : y2 = ⟨wg.perm[sti + (t1 - yLen2)]'_, hv1⟩ := Fin.ext heq.symm
      rw [hy2_eq, hwt1] at hwt2
      have hst := List.pairwise_iff_getElem.mp wg.uniqW_strict i' iVal
        (by rw [wg.uniqW_len]; exact hi'd) (by rw [wg.uniqW_len]; exact hi_lt) hi'lt
      omega
    · have h1o : t1 - yLen2 < fi := by omega
      have h2o : t2 - yLen2 < fi := by omega
      have hp1 : yBufBase + t1 = yBufBase + yLen2 + (t1 - yLen2) := by omega
      have hp2 : yBufBase + t2 = yBufBase + yLen2 + (t2 - yLen2) := by omega
      rw [hp1, hp2, h4Copied _ h1o, h4Copied _ h2o,
        h2MemPres (permBase + sti + (t1 - yLen2)) (by omega),
        h2MemPres (permBase + sti + (t2 - yLen2)) (by omega), Nat.add_assoc, Nat.add_assoc,
        wg.perm_holds.get (sti + (t1 - yLen2)) (by rw [hperm_len]; omega),
        wg.perm_holds.get (sti + (t2 - yLen2)) (by rw [hperm_len]; omega)] at heq
      have hinj := List.pairwise_iff_getElem.mp
        (wg.perm_perm.nodup_iff.mpr (@List.nodup_range n))
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq (hinj _ _ (by omega) (by omega) (by omega))
      · exact absurd heq.symm (hinj _ _ (by omega) (by omega) (by omega))
  · intro y; constructor
    · rintro ⟨t, ht, hmem⟩
      rw [h7MemY _ (by omega)] at hmem
      by_cases ht_old : t < yLen2
      · rw [h4YMemOld t ht_old] at hmem
        obtain ⟨i', hbi, hii, hcli, hi'd, hwty⟩ := (h2YMem y).mp ⟨t, ht_old, hmem⟩
        exact ⟨i', hbi, by omega, hcli, hi'd, hwty⟩
      · have ht_off : t - yLen2 < fi := by omega
        have hp : yBufBase + t = yBufBase + yLen2 + (t - yLen2) := by omega
        rw [hp, h4Copied _ ht_off, h2MemPres (permBase + sti + (t - yLen2)) (by omega),
          Nat.add_assoc, wg.perm_holds.get (sti + (t - yLen2)) (by rw [hperm_len]; omega)] at hmem
        obtain ⟨hv, hwt⟩ := wg.slice_wt iVal hi_lt (t - yLen2) ht_off
        have hy_eq : y = ⟨wg.perm[sti + (t - yLen2)]'_, hv⟩ := Fin.ext hmem.symm
        exact ⟨iVal, h2BLe, Nat.lt_succ_self _, hcl, hi_lt, by rw [hy_eq]; exact hwt⟩
    · rintro ⟨i', hbi, hii, hcli, hi'd, hwty⟩
      by_cases hi'_eq : i' = iVal
      · simp only [hi'_eq] at hwty
        obtain ⟨ii, hii_d, offi, hoffi, hmemi, _⟩ := wg.exists_pos_of_vertex y
        have hii_eq : ii = iVal := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := List.pairwise_iff_getElem.mp wg.uniqW_strict ii iVal
              (by rw [wg.uniqW_len]; exact hii_d) (by rw [wg.uniqW_len]; exact hi_lt) hlt; omega
          · have := List.pairwise_iff_getElem.mp wg.uniqW_strict iVal ii
              (by rw [wg.uniqW_len]; exact hi_lt) (by rw [wg.uniqW_len]; exact hii_d) hgt; omega
        subst hii_eq
        refine ⟨yLen2 + offi, by omega, ?_⟩
        rw [h7MemY _ (by omega), ← Nat.add_assoc, h4Copied offi hoffi,
          h2MemPres (permBase + sti + offi) (by omega), Nat.add_assoc]; exact hmemi
      · obtain ⟨t, ht, hmem⟩ := (h2YMem y).mpr ⟨i', hbi, by omega, hcli, hi'd, hwty⟩
        refine ⟨t, by omega, ?_⟩
        rw [h7MemY _ (by omega), h4YMemOld t ht]; exact hmem

private theorem packAndMatch_Z_inv {n S d permBase uniqWBase freqBase startBase yBufBase zBufBase
    rIdx wVal iVal zLen2 bStart2 jMid jNew addedZ jp1 : ℕ}
    (hi_lt : iVal < d) (wt' : Fin n → ℕ)
    (xMem u2Mem u4Mem u5Mem u6Mem u7Mem : ℕ → ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (hwg6 : WeightGroups n d wt' permBase uniqWBase freqBase startBase u6Mem)
    (hwg6_uw : hwg6.uniqW = wg.uniqW) (hwg6_fr : hwg6.freq = wg.freq)
    (hwg6_st : hwg6.start = wg.start)
    (hcl : ClassLt wg rIdx iVal)
    (hperm_lt : permBase + n ≤ yBufBase)
    (h2BLe : bStart2 ≤ iVal) (hjMid_le : jMid ≤ d)
    (h2ZValid : ∀ t < zLen2, u2Mem (zBufBase + t) < n)
    (h2ZInj : ∀ t1 t2, t1 < zLen2 → t2 < zLen2 →
      u2Mem (zBufBase + t1) = u2Mem (zBufBase + t2) → t1 = t2)
    (h2ZMem : ∀ z : Fin n, (∃ t < zLen2, u2Mem (zBufBase + t) = z.val) ↔
      ∃ i', bStart2 ≤ i' ∧ i' < iVal ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S)
    (h4ZMem : ∀ t < zLen2, u4Mem (zBufBase + t) = u2Mem (zBufBase + t))
    (h5Mem : u5Mem = u4Mem) (h6Mem : u6Mem = u5Mem)
    (h6MemPres : ∀ a < yBufBase, u6Mem a = xMem a)
    (h7Mod : Modifies (Block.mk (zBufBase + zLen2) addedZ).footprint u6Mem u7Mem)
    (h7Valid : ∀ t < addedZ, u7Mem (zBufBase + zLen2 + t) < n)
    (h7Match : ∀ (j : ℕ) (hj : j < d), j < jMid →
      wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
        hwg6.uniqW[j]'(by rw [hwg6.uniqW_len]; exact hj) = S →
      (∀ hj0 : 0 < jMid, wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
        hwg6.uniqW[jMid - 1]'(by rw [hwg6.uniqW_len]; omega) ≤ S) →
      j = jMid - 1 ∧ jNew = j ∧ addedZ = hwg6.freq[j]'(by rw [hwg6.freq_len]; exact hj) ∧
        ∀ off < hwg6.freq[j]'(by rw [hwg6.freq_len]; exact hj),
          u7Mem (zBufBase + zLen2 + off) =
            u6Mem (permBase + (hwg6.start[j]'(by rw [hwg6.start_len]; exact hj) + off)))
    (h7Exact : 0 < addedZ → ∃ j, ∃ hj : j < d,
      addedZ = hwg6.freq[j]'(by rw [hwg6.freq_len]; exact hj) ∧
      wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
        hwg6.uniqW[j]'(by rw [hwg6.uniqW_len]; exact hj) = S ∧
      (∀ t < addedZ, ∃ v0 : Fin n, u7Mem (zBufBase + zLen2 + t) = v0.val ∧
        wt' v0 = hwg6.uniqW[j]'(by rw [hwg6.uniqW_len]; exact hj)) ∧
      ∀ t1 t2, t1 < addedZ → t2 < addedZ →
        u7Mem (zBufBase + zLen2 + t1) = u7Mem (zBufBase + zLen2 + t2) → t1 = t2)
    (h6Gt : ∀ j (hj : j < d), jMid ≤ j → j < jp1 →
      S < wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
        wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj))
    (h6Stop : ∀ hj : 0 < jMid,
      wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
        wg.uniqW[jMid - 1]'(by rw [wg.uniqW_len]; omega) ≤ S)
    (hPtr : ∀ j (hj : j < d), jp1 ≤ j → ∀ i' (hi' : i' < d), iVal ≤ i' →
      S < wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') +
        wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj)) :
    (∀ t < zLen2 + addedZ, u7Mem (zBufBase + t) < n) ∧
    (∀ t1 t2, t1 < zLen2 + addedZ → t2 < zLen2 + addedZ →
      u7Mem (zBufBase + t1) = u7Mem (zBufBase + t2) → t1 = t2) ∧
    (∀ z : Fin n, (∃ t < zLen2 + addedZ, u7Mem (zBufBase + t) = z.val) ↔
      ∃ i', bStart2 ≤ i' ∧ i' < iVal + 1 ∧ ClassLt wg rIdx i' ∧
        ∃ hi' : i' < d, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S) := by
  classical
  have hZValid : ∀ t < zLen2 + addedZ, u7Mem (zBufBase + t) < n := fun t ht => by
    by_cases ht_old : t < zLen2
    · rw [Modifies.block_iff.mp h7Mod (zBufBase + t) (by dsimp only; omega), h6Mem, h5Mem,
        h4ZMem t ht_old]
      exact h2ZValid t ht_old
    · have ht_off : t - zLen2 < addedZ := by omega
      have hp : zBufBase + t = zBufBase + zLen2 + (t - zLen2) := by omega
      rw [hp]; exact h7Valid _ ht_off
  refine ⟨hZValid, ?_, ?_⟩
  · intro t1 t2 ht1 ht2 heq
    by_cases h1 : t1 < zLen2 <;> by_cases h2 : t2 < zLen2
    · rw [Modifies.block_iff.mp h7Mod (zBufBase + t1) (by dsimp only; omega), h6Mem, h5Mem,
        h4ZMem t1 h1, Modifies.block_iff.mp h7Mod (zBufBase + t2) (by dsimp only; omega), h6Mem,
        h5Mem, h4ZMem t2 h2] at heq
      exact h2ZInj t1 t2 h1 h2 heq
    · exfalso
      have ht2_off : t2 - zLen2 < addedZ := by omega
      obtain ⟨j, hjd, _, hsumJ, hwtJ, _⟩ := h7Exact (by omega)
      obtain ⟨z2, hm2, hwz2⟩ := hwtJ (t2 - zLen2) ht2_off
      rw [Modifies.block_iff.mp h7Mod (zBufBase + t1) (by dsimp only; omega), h6Mem, h5Mem,
        h4ZMem t1 h1] at heq
      have hp2 : zBufBase + t2 = zBufBase + zLen2 + (t2 - zLen2) := by omega
      rw [hp2, hm2] at heq
      let z1 : Fin n := ⟨u2Mem (zBufBase + t1), h2ZValid t1 h1⟩
      obtain ⟨i', _, hi'lt, _, hi'd, hsum1⟩ := (h2ZMem z1).mp ⟨t1, h1, rfl⟩
      have hz_eq : z1 = z2 := Fin.ext heq
      rw [hz_eq, hwz2] at hsum1
      have hst := List.pairwise_iff_getElem.mp wg.uniqW_strict i' iVal
        (by rw [wg.uniqW_len]; exact hi'd) (by rw [wg.uniqW_len]; exact hi_lt) hi'lt
      omega
    · exfalso
      have ht1_off : t1 - zLen2 < addedZ := by omega
      obtain ⟨j, hjd, _, hsumJ, hwtJ, _⟩ := h7Exact (by omega)
      obtain ⟨z1, hm1, hwz1⟩ := hwtJ (t1 - zLen2) ht1_off
      rw [Modifies.block_iff.mp h7Mod (zBufBase + t2) (by dsimp only; omega), h6Mem, h5Mem,
        h4ZMem t2 h2] at heq
      have hp1 : zBufBase + t1 = zBufBase + zLen2 + (t1 - zLen2) := by omega
      rw [hp1, hm1] at heq
      let z2 : Fin n := ⟨u2Mem (zBufBase + t2), h2ZValid t2 h2⟩
      obtain ⟨i', _, hi'lt, _, hi'd, hsum2⟩ := (h2ZMem z2).mp ⟨t2, h2, rfl⟩
      have hz_eq : z2 = z1 := Fin.ext heq.symm
      rw [hz_eq, hwz1] at hsum2
      have hst := List.pairwise_iff_getElem.mp wg.uniqW_strict i' iVal
        (by rw [wg.uniqW_len]; exact hi'd) (by rw [wg.uniqW_len]; exact hi_lt) hi'lt
      omega
    · have h1o : t1 - zLen2 < addedZ := by omega
      have h2o : t2 - zLen2 < addedZ := by omega
      obtain ⟨_, _, _, _, _, hinjZ⟩ := h7Exact (by omega)
      have hp1 : zBufBase + t1 = zBufBase + zLen2 + (t1 - zLen2) := by omega
      have hp2 : zBufBase + t2 = zBufBase + zLen2 + (t2 - zLen2) := by omega
      rw [hp1, hp2] at heq
      have := hinjZ (t1 - zLen2) (t2 - zLen2) h1o h2o heq
      omega
  · intro z; constructor
    · rintro ⟨t, ht, hmem⟩
      by_cases ht_old : t < zLen2
      · rw [Modifies.block_iff.mp h7Mod (zBufBase + t) (by dsimp only; omega), h6Mem, h5Mem,
          h4ZMem t ht_old] at hmem
        obtain ⟨i', hbi, hii, hcli, hi'd, hsumz⟩ := (h2ZMem z).mp ⟨t, ht_old, hmem⟩
        exact ⟨i', hbi, by omega, hcli, hi'd, hsumz⟩
      · have ht_off : t - zLen2 < addedZ := by omega
        obtain ⟨j, hjd, _, hsumJ, hwtJ, _⟩ := h7Exact (by omega)
        obtain ⟨z0, hm0, hwz0⟩ := hwtJ (t - zLen2) ht_off
        have hp : zBufBase + t = zBufBase + zLen2 + (t - zLen2) := by omega
        rw [hp, hm0] at hmem
        have hz_eq : z = z0 := Fin.ext hmem.symm
        exact ⟨iVal, h2BLe, Nat.lt_succ_self _, hcl, hi_lt, by rw [hz_eq, hwz0]; exact hsumJ⟩
    · rintro ⟨i', hbi, hii, hcli, hi'd, hsumz⟩
      by_cases hi'_eq : i' = iVal
      · simp only [hi'_eq] at hsumz
        obtain ⟨jz, hjz, offz, hoffz, hmemz, hwtz⟩ := wg.exists_pos_of_vertex z
        have hsum_jz : wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
            hwg6.uniqW[jz]'(by rw [hwg6.uniqW_len]; exact hjz) = S := by
          simp only [hwg6_uw]; rw [← hwtz]; exact hsumz
        have hjz_lt : jz < jMid := by
          by_contra hge
          by_cases h1 : jp1 ≤ jz
          · have := hPtr jz hjz h1 iVal hi_lt le_rfl; omega
          · have := h6Gt jz hjz (Nat.le_of_not_lt hge) (Nat.lt_of_not_le h1); omega
        have h6Stop' : ∀ hj0 : 0 < jMid,
            wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) +
              hwg6.uniqW[jMid - 1]'(by rw [hwg6.uniqW_len]; omega) ≤ S := by
          intro hj0; simp only [hwg6_uw]; exact h6Stop hj0
        obtain ⟨hj_eq, _, hadd_eq, hcopy_fn⟩ := h7Match jz hjz hjz_lt hsum_jz h6Stop'
        subst hj_eq
        have hlen_eq : hwg6.freq[jMid - 1]'(by rw [hwg6.freq_len]; exact hjz) =
            wg.freq[jMid - 1]'(by rw [wg.freq_len]; exact hjz) := by simp only [hwg6_fr]
        have hst_eq : hwg6.start[jMid - 1]'(by rw [hwg6.start_len]; exact hjz) =
            wg.start[jMid - 1]'(by rw [wg.start_len]; exact hjz) := by simp only [hwg6_st]
        have hst_le := wg.start_add_le (jMid - 1) hjz
        refine ⟨zLen2 + offz, by omega, ?_⟩
        rw [← Nat.add_assoc, hcopy_fn offz (hlen_eq ▸ hoffz), h6MemPres _ (by omega), hst_eq]
        exact hmemz
      · obtain ⟨t, ht, hmem⟩ := (h2ZMem z).mpr ⟨i', hbi, by omega, hcli, hi'd, hsumz⟩
        refine ⟨t, by omega, ?_⟩
        rw [Modifies.block_iff.mp h7Mod (zBufBase + t) (by dsimp only; omega), h6Mem, h5Mem,
          h4ZMem t ht]; exact hmem

private theorem exec_packAndMatch {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc maxW iVal : ℕ}
    (mm : SquareIntMMCallee r) (hr_lt : rIdx < d) (hi_lt : iVal < d)
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ) (xMem : ℕ → ℕ)
    (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (hwVal : wVal = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt))
    (hfVal : fVal = wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt))
    (hxBase : xBase = permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt))
    (hadj_lt : adjBase + n * n ≤ yBufBase) (hwt_lt : wtBase + n ≤ yBufBase)
    (hperm_lt : permBase + n ≤ yBufBase) (hUW_lt : uniqWBase + d ≤ yBufBase)
    (hFr_lt : freqBase + d ≤ yBufBase) (hSt_lt : startBase + d ≤ yBufBase)
    (hyz : yBufBase + n ≤ zBufBase) (hzm : zBufBase + n ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2))
    (hfit_wt : Fits w (3 * maxW + 1)) (hfit_acc : Fits w (initAcc + 2 * (n * n * n) + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, xMem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, xMem (wtBase + v.val) = wt' v)
    (u u1 : Data (totalRegs r))
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg iVal u)
    (huI : u.regs rI = iVal)
    (h1Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u1)
    (h1Mem : u1.mem = u.mem)
    (h1Acc : u1.regs rAcc = initAcc + t1Count G wt' S wg rIdx 0 hs.batchStart hr_lt)
    (h1I : u1.regs rI = iVal) (h1JP : u1.regs rJP1 = u.regs rJP1)
    (h1YL : u1.regs rYLen = u.regs rYLen) (h1ZL : u1.regs rZLen = u.regs rZLen)
    (h1Cnt : u1.regs rCnt = wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt))
    (hcl : ClassLt wg rIdx iVal) :
    ∃ (u7 : Data (totalRegs r)) (dFl dZB : ℕ)
      (hs7 : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg
        (iVal + 1) u7),
      ExecWithin w (packAndMatch mm) u1 u7
        (46 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal)) +
          7 * (wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)) +
          7 * (hs7.flushedZ + u7.regs rZLen - (hs.flushedZ + u.regs rZLen)) +
          10 * (u.regs rJP1 - u7.regs rJP1)) ∧
      u7.regs rI = iVal ∧
      hs.flushedY + u.regs rYLen + wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt) =
        hs7.flushedY + u7.regs rYLen ∧
      hs.flushedZ + u.regs rZLen ≤ hs7.flushedZ + u7.regs rZLen ∧
      hs.midFlushes + dFl = hs7.midFlushes ∧
      hs.flushedZBlocks + dZB = hs7.flushedZBlocks ∧
      dFl ≤ 1 ∧ u7.regs rJP1 ≤ u.regs rJP1 := by
  classical
  let fi := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
  let sti := wg.start[iVal]'(by rw [wg.start_len]; exact hi_lt)
  have hfi_pos : 0 < fi := wg.freq_pos iVal hi_lt
  have hfi_le : fi ≤ fVal := by
    rcases hcl with ⟨_, _, hlt | ⟨heq, _⟩⟩ <;> omega
  have hf_pos : 0 < fVal := hfVal ▸ wg.freq_pos rIdx hr_lt
  have hd_le : d ≤ n := wg.d_le
  have hperm_len : wg.perm.length = n := by simpa using wg.perm_perm.length_eq
  have hperm_bound : ∀ p ∈ wg.perm, p < n := fun p hp => List.mem_range.mp (wg.perm_perm.subset hp)
  have hUW_le : ∀ j (hj : j < d),
      wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≤ maxW := fun j hj => by
    obtain ⟨hv, hwt⟩ := wg.slice_wt j hj 0 (wg.freq_pos j hj)
    rw [← hwt]; exact hwt_le _
  have hpos_i : posAt wg iVal = sti := by rw [posAt_eq]; simp only [hi_lt, ↓reduceDIte]; rfl
  have hpos_step : posAt wg (iVal + 1) = sti + fi := by
    rw [posAt_succ wg hi_lt, hpos_i]
  have hy_total : hs.flushedY + u.regs rYLen ≤ sti := hpos_i ▸ hs.hYTotal
  have hsi_fi : sti + fi ≤ n := wg.start_add_le iVal hi_lt
  have hfit_2f : Fits w (u.regs rYLen + fi) := hfit_mat.of_le (by omega)
  let hs1 : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg iVal u1 :=
    { hFix := h1Fix
      hMemPres := fun a ha => h1Mem ▸ hs.hMemPres a ha
      batchStart := hs.batchStart
      hBatchLe := hs.hBatchLe
      hAcc := h1Acc
      hjP1_le := h1JP ▸ hs.hjP1_le
      hPtr := fun j hj hle => hs.hPtr j hj (h1JP ▸ hle)
      hyLen_cap := h1YL ▸ hs.hyLen_cap
      hYValid := fun t ht => h1Mem ▸ hs.hYValid t (h1YL ▸ ht)
      hYInj := fun t1 t2 ht1 ht2 heq => by
        rw [h1Mem] at heq; exact hs.hYInj t1 t2 (h1YL ▸ ht1) (h1YL ▸ ht2) heq
      hYMem := fun y => by simp only [h1Mem, h1YL]; exact hs.hYMem y
      hZValid := fun t ht => h1Mem ▸ hs.hZValid t (h1ZL ▸ ht)
      hZInj := fun t1 t2 ht1 ht2 heq => by
        rw [h1Mem] at heq; exact hs.hZInj t1 t2 (h1ZL ▸ ht1) (h1ZL ▸ ht2) heq
      hZMem := fun z => by simp only [h1Mem, h1ZL]; exact hs.hZMem z
      flushedY := hs.flushedY
      flushedZ := hs.flushedZ
      midFlushes := hs.midFlushes
      flushedZBlocks := hs.flushedZBlocks
      hYTotal := h1YL ▸ hs.hYTotal
      hZTotal := h1JP ▸ h1ZL ▸ hs.hZTotal
      hFlushY := hs.hFlushY
      hFlushPair := h1YL ▸ hs.hFlushPair
      hZBlocks := hs.hZBlocks }
  have hflush_step : ∃ (u2 : Data (totalRegs r)) (yLen2 zLen2 flY2 flZ2 mFl2 flZB2 dFl dZB
      bStart2 : ℕ),
      ExecWithin w (flushIfFull mm) u1 u2
        (4 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal))) ∧
      dFl ≤ 1 ∧ u2.regs rI = iVal ∧ u2.regs rJP1 = u.regs rJP1 ∧
      u2.regs rYLen = yLen2 ∧ u2.regs rZLen = zLen2 ∧ u2.regs rCnt = fi ∧
      u2.regs rAcc = initAcc + t1Count G wt' S wg rIdx 0 bStart2 hr_lt ∧
      bStart2 ≤ iVal ∧ yLen2 + fi ≤ 2 * fVal ∧ flY2 + yLen2 = hs.flushedY + u.regs rYLen ∧
      flZ2 + zLen2 = hs.flushedZ + u.regs rZLen ∧ mFl2 * fVal ≤ flY2 ∧
      (mFl2 = 0 ∨ (mFl2 + 1) * fVal < flY2 + yLen2 + fi) ∧
      flZB2 ≤ flZ2 / fVal + mFl2 ∧ hs.midFlushes + dFl = mFl2 ∧ hs.flushedZBlocks + dZB = flZB2 ∧
      FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u2 ∧
      (∀ a < yBufBase, u2.mem a = xMem a) ∧
      (∀ t < yLen2, u2.mem (yBufBase + t) < n) ∧
      (∀ t1 t2, t1 < yLen2 → t2 < yLen2 →
        u2.mem (yBufBase + t1) = u2.mem (yBufBase + t2) → t1 = t2) ∧
      (∀ y : Fin n, (∃ t < yLen2, u2.mem (yBufBase + t) = y.val) ↔
        ∃ i', bStart2 ≤ i' ∧ i' < iVal ∧ ClassLt wg rIdx i' ∧
          ∃ hi' : i' < d, wt' y = wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi')) ∧
      (∀ t < zLen2, u2.mem (zBufBase + t) < n) ∧
      (∀ t1 t2, t1 < zLen2 → t2 < zLen2 →
        u2.mem (zBufBase + t1) = u2.mem (zBufBase + t2) → t1 = t2) ∧
      (∀ z : Fin n, (∃ t < zLen2, u2.mem (zBufBase + t) = z.val) ↔
        ∃ i', bStart2 ≤ i' ∧ i' < iVal ∧ ClassLt wg rIdx i' ∧
          ∃ hi' : i' < d, wVal + wg.uniqW[i']'(by rw [wg.uniqW_len]; exact hi') + wt' z = S) ∧
      flZ2 + zLen2 + posAt wg (u.regs rJP1) ≤ n := by
    have htmp : ∃ u1', ExecWithin w (ram[ rTmp ← rYLen + rCnt ] : Code .standard (totalRegs r))
        u1 u1' 1 ∧ u1'.regs rTmp = u.regs rYLen + fi ∧ u1'.mem = u1.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rTmp → u1'.regs k = u1.regs k) := by
      refine WP.exists_execWithin ?_; wram_exec [h1YL, h1Cnt, hfit_2f]
      exact ⟨by wram_simp; rfl, rfl, fun k hk => by simp [Data.set_regs, hk]⟩
    obtain ⟨u1', eu1', h1'Tmp, h1'Mem, h1'Reg⟩ := htmp
    have h1'YL : u1'.regs rYLen = u.regs rYLen := by
      rw [h1'Reg _ (by simp [Fin.ext_iff]), h1YL]
    have h1'ZL : u1'.regs rZLen = u.regs rZLen := by
      rw [h1'Reg _ (by simp [Fin.ext_iff]), h1ZL]
    have h1'I : u1'.regs rI = iVal := by rw [h1'Reg _ (by simp [Fin.ext_iff]), h1I]
    have h1'JP : u1'.regs rJP1 = u.regs rJP1 := by rw [h1'Reg _ (by simp [Fin.ext_iff]), h1JP]
    have h1'Cnt : u1'.regs rCnt = fi := by rw [h1'Reg _ (by simp [Fin.ext_iff]), h1Cnt]
    have h1'Acc : u1'.regs rAcc = initAcc + t1Count G wt' S wg rIdx 0 hs.batchStart hr_lt := by
      rw [h1'Reg _ (by simp [Fin.ext_iff]), h1Acc]
    have h1'Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u1' :=
      h1Fix.of_agree fun k hk => h1'Reg k (by intro h; subst h; simp at hk)
    by_cases hfull : 2 * fVal < u.regs rYLen + fi
    · have hcond : (Cond.lt rTwoF rTmp).Holds u1' := by
        simp [Cond.holds_lt, h1'Fix.hr2F, h1'Tmp]; omega
      let hs1' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg iVal u1' :=
        { hFix := h1'Fix
          hMemPres := fun a ha => h1'Mem ▸ hs1.hMemPres a ha
          batchStart := hs.batchStart
          hBatchLe := hs.hBatchLe
          hAcc := h1'Acc
          hjP1_le := h1'JP ▸ hs.hjP1_le
          hPtr := fun j hj hle => hs.hPtr j hj (h1'JP ▸ hle)
          hyLen_cap := h1'YL ▸ hs.hyLen_cap
          hYValid := fun t ht => h1'Mem ▸ h1Mem ▸ hs.hYValid t (h1'YL ▸ ht)
          hYInj := fun t1 t2 ht1 ht2 heq => by
            rw [h1'Mem, h1Mem] at heq; exact hs.hYInj t1 t2 (h1'YL ▸ ht1) (h1'YL ▸ ht2) heq
          hYMem := fun y => by simp only [h1'Mem, h1Mem, h1'YL]; exact hs.hYMem y
          hZValid := fun t ht => h1'Mem ▸ h1Mem ▸ hs.hZValid t (h1'ZL ▸ ht)
          hZInj := fun t1 t2 ht1 ht2 heq => by
            rw [h1'Mem, h1Mem] at heq; exact hs.hZInj t1 t2 (h1'ZL ▸ ht1) (h1'ZL ▸ ht2) heq
          hZMem := fun z => by simp only [h1'Mem, h1Mem, h1'ZL]; exact hs.hZMem z
          flushedY := hs.flushedY
          flushedZ := hs.flushedZ
          midFlushes := hs.midFlushes
          flushedZBlocks := hs.flushedZBlocks
          hYTotal := h1'YL ▸ hs.hYTotal
          hZTotal := h1'JP ▸ h1'ZL ▸ hs.hZTotal
          hFlushY := hs.hFlushY
          hFlushPair := h1'YL ▸ hs.hFlushPair
          hZBlocks := hs.hZBlocks }
      obtain ⟨uc, euc, hcFrame, hcAcc, hcMem⟩ :=
        callCWF_state mm hr_lt G wt' xMem wg hwVal hfVal hxBase hadj_lt hwt_lt hperm_lt
          (by have := wg.start_add_le rIdx hr_lt; omega) (by omega) (by omega) hwt_le hUW_le
          hfit_mat hfit_wt hfit_acc hw_mm hmAdj hmWt iVal u1' hs1'
          (by rw [h1'YL]; omega) (by rw [h1'ZL]; have := hs.hZTotal; omega) hs1'.hMemPres
      have hres : ∃ u2, ExecWithin w flushReset uc u2 2 ∧ u2.regs rYLen = 0 ∧
          u2.regs rZLen = 0 ∧ u2.mem = uc.mem ∧
          (∀ k : Fin (totalRegs r), k ≠ rYLen → k ≠ rZLen → u2.regs k = uc.regs k) := by
        refine WP.exists_execWithin ?_; rw [flushReset_eq]; wram_exec []
        exact ⟨by wram_simp, by wram_simp, rfl, fun k h1 h2 => by
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
      obtain ⟨u2, eu2, h2YL, h2ZL, h2Mem, h2Reg⟩ := hres
      have hcFix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase uc :=
        h1'Fix.of_agree fun k hk => hcFrame k (by rw [callerRegs_eq]; omega)
          (by intro h; subst h; simp at hk)
      have h2Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase u2 :=
        hcFix.of_agree fun k hk => h2Reg k (by intro h; subst h; simp at hk)
          (by intro h; subst h; simp at hk)
      have hz_ceil : ceilDiv (u.regs rZLen) fVal ≤ u.regs rZLen / fVal + 1 :=
        ceilDiv_le_div_add_one hf_pos
      have hzb_le : hs.flushedZBlocks + ceilDiv (u.regs rZLen) fVal ≤
          (hs.flushedZ + u.regs rZLen) / fVal + (hs.midFlushes + 1) := by
        have hadd_div : hs.flushedZ / fVal + u.regs rZLen / fVal ≤
            (hs.flushedZ + u.regs rZLen) / fVal :=
          Nat.div_add_div_le_add_div
        have h1 := hs.hZBlocks; omega
      have hmul_fl : (hs.midFlushes + 1) * fVal ≤ hs.flushedY + u.regs rYLen := by
        have hp := hs.hFlushPair
        rcases hp with h0 | hgt
        · rw [h0]; omega
        · omega
      have hexec_fl : ExecWithin w (flushIfFull mm) u1 u2
          (4 + 45 * 1 +
            2 * ceilDiv (u.regs rZLen) fVal * (mm.time fVal + 150 * (fVal * fVal))) := by
        rw [flushIfFull_eq]
        refine (eu1'.seq (ExecWithin.branch_pos hcond (euc.seq eu2))).mono ?_
        rw [h1'ZL]; omega
      refine ⟨u2, 0, 0, hs.flushedY + u.regs rYLen, hs.flushedZ + u.regs rZLen,
        hs.midFlushes + 1, hs.flushedZBlocks + ceilDiv (u.regs rZLen) fVal, 1,
        ceilDiv (u.regs rZLen) fVal, iVal, hexec_fl, le_rfl, ?_, ?_, h2YL, h2ZL, ?_, ?_,
        le_rfl, by omega, by omega, by omega, hmul_fl, Or.inr ?_, hzb_le, rfl, rfl, h2Fix,
        fun a ha => by rw [h2Mem, hcMem a (by omega), h1'Mem, h1Mem]; exact hs.hMemPres a ha,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ => ⟨fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _), fun ⟨_, h1, h2, _⟩ => by omega⟩,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ => ⟨fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _), fun ⟨_, h1, h2, _⟩ => by omega⟩,
        by have := hs.hZTotal; omega⟩
      · rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hcFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), h1'I]
      · rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hcFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), h1'JP]
      · rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          hcFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), h1'Cnt]
      · rw [h2Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hcAcc]
      · have hfy := hs.hFlushY
        have hmul2 : (hs.midFlushes + 1 + 1) * fVal = hs.midFlushes * fVal + 2 * fVal := by ring
        omega
    · have hcond : ¬(Cond.lt rTwoF rTmp).Holds u1' := by
        simp [Cond.holds_lt, h1'Fix.hr2F, h1'Tmp]; omega
      have hnop : ∃ u2,
          ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) u1' u2 1 ∧
          u2.mem = u1'.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rAddr → u2.regs k = u1'.regs k) := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨rfl, fun k hk => by simp [Data.set_regs, hk]⟩
      obtain ⟨u2, eu2, h2Mem, h2Reg⟩ := hnop
      have h2Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase u2 :=
        h1'Fix.of_agree fun k hk => h2Reg k (by intro h; subst h; simp at hk)
      have h2Pair : hs.midFlushes = 0 ∨
          (hs.midFlushes + 1) * fVal < hs.flushedY + u.regs rYLen + fi := by
        rcases hs.hFlushPair with h0 | hgt
        · exact Or.inl h0
        · exact Or.inr (by omega)
      refine ⟨u2, u.regs rYLen, u.regs rZLen, hs.flushedY, hs.flushedZ,
        hs.midFlushes, hs.flushedZBlocks, 0, 0, hs.batchStart,
        by rw [flushIfFull_eq]; exact (eu1'.seq (ExecWithin.branch_neg hcond eu2)).mono (by omega),
        Nat.zero_le 1,
        by rw [h2Reg _ (by simp [Fin.ext_iff]), h1'I],
        by rw [h2Reg _ (by simp [Fin.ext_iff]), h1'JP],
        by rw [h2Reg _ (by simp [Fin.ext_iff]), h1'YL],
        by rw [h2Reg _ (by simp [Fin.ext_iff]), h1'ZL],
        by rw [h2Reg _ (by simp [Fin.ext_iff]), h1'Cnt],
        by rw [h2Reg _ (by simp [Fin.ext_iff]), h1'Acc],
        hs.hBatchLe, by omega, rfl, rfl, hs.hFlushY, h2Pair, hs.hZBlocks, rfl, rfl, h2Fix,
        fun a ha => by rw [h2Mem, h1'Mem, h1Mem]; exact hs.hMemPres a ha,
        fun t ht => by rw [h2Mem, h1'Mem, h1Mem]; exact hs.hYValid t ht,
        fun t1 t2 ht1 ht2 heq => by
          rw [h2Mem, h1'Mem, h1Mem] at heq; exact hs.hYInj t1 t2 ht1 ht2 heq,
        fun y => by simp only [h2Mem, h1'Mem, h1Mem]; exact hs.hYMem y,
        fun t ht => by rw [h2Mem, h1'Mem, h1Mem]; exact hs.hZValid t ht,
        fun t1 t2 ht1 ht2 heq => by
          rw [h2Mem, h1'Mem, h1Mem] at heq; exact hs.hZInj t1 t2 ht1 ht2 heq,
        fun z => by simp only [h2Mem, h1'Mem, h1Mem]; exact hs.hZMem z, hs.hZTotal⟩
  obtain ⟨u2, yLen2, zLen2, flY2, flZ2, mFl2, flZB2, dFl, dZB, bStart2, eu2, hdFl,
    h2I, h2JP, h2YL, h2ZL, h2Cnt, h2Acc, h2BLe, h2YCap, h2FlY, h2FlZ, h2FlMul, h2Pair, h2ZBl,
    hmFl_add, hflZB_add, h2Fix, h2MemPres, h2YValid, h2YInj, h2YMem, h2ZValid, h2ZInj, h2ZMem,
    h2ZTot⟩ := hflush_step
  have hreadSt : u2.mem (startBase + iVal) = sti := by
    rw [h2MemPres _ (by omega)]; exact wg.start_holds.get iVal (by rw [wg.start_len]; exact hi_lt)
  have hfStI : Fits w (startBase + iVal) := hfit_mat.of_le (by omega)
  have hfSrc : Fits w (permBase + sti) := hfit_mat.of_le (by omega)
  have hfDst : Fits w (yBufBase + yLen2) := hfit_mat.of_le (by omega)
  have hcopyYPrep : ∃ u3, ExecWithin w copyYPrep u2 u3 4 ∧
      u3.regs rSrc = permBase + sti ∧ u3.regs rDst = yBufBase + yLen2 ∧ u3.mem = u2.mem ∧
      (∀ k : Fin (totalRegs r), k ≠ rAddr → k ≠ rVal → k ≠ rSrc → k ≠ rDst →
        u3.regs k = u2.regs k) := by
    refine WP.exists_execWithin ?_; rw [copyYPrep_eq]
    wram_exec [h2Fix.hrSt, h2I, h2Fix.hrPerm, h2Fix.hrYB, h2YL, hreadSt, hfStI, hfSrc, hfDst]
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
    rw [Modifies.block_iff.mp h4Mod a (by dsimp only; omega), h3Mem]; exact h2MemPres a ha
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
    have := hUW_le iVal hi_lt; have := hUW_le rIdx hr_lt; omega
  have hfWi : Fits w (wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt)) :=
    hfit_wt.of_le (by omega)
  have hcyw : ∃ u5, ExecWithin w copyYAndWi u4 u5 4 ∧ u5.regs rYLen = yLen2 + fi ∧
      u5.regs rWi = wVal + wg.uniqW[iVal]'(by rw [wg.uniqW_len]; exact hi_lt) ∧
      u5.mem = u4.mem ∧ (∀ k : Fin (totalRegs r),
        k ≠ rYLen → k ≠ rAddr → k ≠ rVal → k ≠ rWi → u5.regs k = u4.regs k) := by
    refine WP.exists_execWithin ?_; rw [copyYAndWi_eq]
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
      rw [h5Reg k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk),
        h4Eq2 k (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
        (by intro h; subst h; simp at hk)]
  have h5JP : u5.regs rJP1 = u.regs rJP1 := by
    rw [h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2JP]
  have h5ZL : u5.regs rZLen = zLen2 := by
    rw [h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2ZL]
  have h5MemPres : ∀ a < yBufBase, u5.mem a = xMem a := fun a ha => by
    rw [h5Mem]; exact h4MemPres a ha
  have h5UW : Block.HoldsList uniqWBase wg.uniqW u5.mem :=
    wg.uniqW_holds.frame fun a ha1 ha2 => h5MemPres a (by rw [wg.uniqW_len] at ha2; omega)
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
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (posAt_le_succ wg _)
    exact hstep jMid (u.regs rJP1) (h5JP ▸ hjMid_le)
  have hz_bound6 : zLen2 + posAt hwg6 jMid ≤ n := by
    rw [posAt_congr hwg6 wg rfl jMid]; omega
  obtain ⟨u7, jNew, addedZ, hjNew_le, hadd_pos, eu7, h7JP, h7ZL, h7Reg, h7Mod, h7Valid,
      h7Match, h7Ge, h7Exact⟩ :=
    exec_matchZ u6 wt' hwg6 (by omega) (by omega) (by omega) (by omega) hUW_le hwi_val_le
      (by have := hs.hjP1_le; omega) hz_bound6 (hfit_mat.of_le (by omega)) hfit_wt h6Fix
      h6JP (by rw [h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5ZL])
      (by rw [h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5Wi])
  have h7Fix : FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase u7 :=
    h6Fix.of_agree fun k hk => h7Reg k (Or.inl (by omega))
  have h7I : u7.regs rI = iVal := by
    rw [h7Reg rI (Or.inl (by simp)), h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]),
      h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2I]
  have h7YL : u7.regs rYLen = yLen2 + fi := by
    rw [h7Reg _ (Or.inr rfl), h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h5YL]
  have h7Acc : u7.regs rAcc = initAcc + t1Count G wt' S wg rIdx 0 bStart2 hr_lt := by
    rw [h7Reg rAcc (Or.inl (by simp)), h6Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      h5Reg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]),
      h4Eq2 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), h2Acc]
  have h7MemY : ∀ a < zBufBase, u7.mem a = u4.mem a := fun a ha => by
    rw [Modifies.block_iff.mp h7Mod a (by dsimp only; omega), h6Mem, h5Mem]
  have h7MemPres : ∀ a < yBufBase, u7.mem a = xMem a := fun a ha => by
    rw [h7MemY a (by omega)]; exact h4MemPres a ha
  have h7Ptr : ∀ (j : ℕ) (hj : j < d), jNew ≤ j →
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
      · have hgt := h6Gt j hj hj2 (h5JP ▸ Nat.lt_of_not_le hj1)
        omega
      · have hge_w := h7Ge j hj hlo (Nat.lt_of_not_le hj2)
        dsimp only [hwg6] at hge_w
        omega
  obtain ⟨h7YValid, h7YInj, h7YMem⟩ :=
    packAndMatch_Y_inv hi_lt wt' xMem u2.mem u4.mem u7.mem wg hcl hyz hperm_lt h2BLe
      (by omega) h2MemPres h2YValid h2YInj h2YMem
      (fun t ht => by rw [h4Copied t ht, h3Mem]) h4YMemOld h7MemY
  obtain ⟨h7ZValid, h7ZInj, h7ZMem⟩ :=
    packAndMatch_Z_inv hi_lt wt' xMem u2.mem u4.mem u5.mem u6.mem u7.mem wg hwg6 rfl rfl rfl
      hcl hperm_lt h2BLe (hjMid_le.trans (h5JP ▸ hs.hjP1_le)) h2ZValid h2ZInj h2ZMem h4ZMem
      h5Mem h6Mem h6MemPres h7Mod h7Valid h7Match h7Exact h6Gt (fun hj => h6Stop (h6JP ▸ hj))
      (fun j hj hle => hs.hPtr j hj (h5JP ▸ hle))
  let hs7 : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg
      (iVal + 1) u7 :=
    { hFix := h7Fix
      hMemPres := h7MemPres
      batchStart := bStart2
      hBatchLe := Nat.le_trans h2BLe (Nat.le_succ _)
      hAcc := h7Acc
      hjP1_le := h7JP ▸ Nat.le_trans hjNew_le (Nat.le_trans hjMid_le (h5JP ▸ hs.hjP1_le))
      hPtr := fun j hj hlo i' hi' hge => h7Ptr j hj (h7JP ▸ hlo) i' hi' hge
      hyLen_cap := h7YL ▸ h2YCap
      hYValid := h7YL ▸ h7YValid
      hYInj := h7YL ▸ h7YInj
      hYMem := fun y => by simp only [h7YL]; exact h7YMem y
      hZValid := h7ZL ▸ h7ZValid
      hZInj := h7ZL ▸ h7ZInj
      hZMem := fun z => by simp only [h7ZL]; exact h7ZMem z
      flushedY := flY2
      flushedZ := flZ2
      midFlushes := mFl2
      flushedZBlocks := flZB2
      hYTotal := by rw [h7YL, hpos_step]; omega
      hZTotal := by
        have hpos_eq := posAt_congr hwg6 wg rfl jNew
        have hpos_j := posAt_congr hwg6 wg rfl jMid
        rw [h7ZL, h7JP, ← hpos_eq]; omega
      hFlushY := h2FlMul
      hFlushPair := by rw [h7YL, ← Nat.add_assoc]; exact h2Pair
      hZBlocks := h2ZBl }
  have hexec_pack : ExecWithin w (packAndMatch mm) u1 u7
      (46 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal)) +
        7 * fi + 7 * addedZ + 10 * (u.regs rJP1 - jNew)) := by
    rw [packAndMatch_eq]
    refine (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq eu7))))).mono ?_
    rw [h5JP] at hjMid_le ⊢; omega
  refine ⟨u7, dFl, dZB, hs7, ?_, h7I, by dsimp only [hs7]; rw [h7YL]; omega,
    by dsimp only [hs7]; rw [h7ZL]; omega, hmFl_add, hflZB_add, hdFl,
    by rw [h7JP]; exact Nat.le_trans hjNew_le (h5JP ▸ hjMid_le)⟩
  dsimp only [hs7]; rw [h7ZL, h7JP]; exact hexec_pack.mono (by omega)

private theorem exec_iBody {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc maxW : ℕ}
    (mm : SquareIntMMCallee r) (hr_lt : rIdx < d) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (xMem : ℕ → ℕ) (wg : WeightGroups n d wt' permBase uniqWBase freqBase startBase xMem)
    (hwVal : wVal = wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt))
    (hfVal : fVal = wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt))
    (hxBase : xBase = permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt))
    (hadj_lt : adjBase + n * n ≤ yBufBase) (hwt_lt : wtBase + n ≤ yBufBase)
    (hperm_lt : permBase + n ≤ yBufBase) (hUW_lt : uniqWBase + d ≤ yBufBase)
    (hFr_lt : freqBase + d ≤ yBufBase) (hSt_lt : startBase + d ≤ yBufBase)
    (hyz : yBufBase + n ≤ zBufBase) (hzm : zBufBase + n ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW)
    (hfit_mat : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2))
    (hfit_wt : Fits w (3 * maxW + 1)) (hfit_acc : Fits w (initAcc + 2 * (n * n * n) + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, xMem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, xMem (wtBase + v.val) = wt' v)
    (u : Data (totalRegs r))
    (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg (u.regs rI) u)
    (hi_lt : u.regs rI < d) :
    ∃ (v : Data (totalRegs r)) (t : ℕ)
      (hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg
        (u.regs rI + 1) v),
      Exec w (iBody mm) u v t ∧ v.regs rI = u.regs rI + 1 ∧ v.regs rJP1 ≤ u.regs rJP1 ∧
      hs.flushedY + u.regs rYLen ≤ hs'.flushedY + v.regs rYLen ∧
      hs.flushedZ + u.regs rZLen ≤ hs'.flushedZ + v.regs rZLen ∧
      hs.midFlushes ≤ hs'.midFlushes ∧ hs.flushedZBlocks ≤ hs'.flushedZBlocks ∧
      t ≤ 55 + 7 * ((hs'.flushedY + v.regs rYLen) - (hs.flushedY + u.regs rYLen)) +
          7 * ((hs'.flushedZ + v.regs rZLen) - (hs.flushedZ + u.regs rZLen)) +
          10 * (u.regs rJP1 - v.regs rJP1) + 45 * (hs'.midFlushes - hs.midFlushes) +
          2 * (hs'.flushedZBlocks - hs.flushedZBlocks) * (mm.time fVal + 150 * (fVal * fVal)) := by
  let iVal := u.regs rI
  have huI : u.regs rI = iVal := rfl
  let fi := wg.freq[iVal]'(by rw [wg.freq_len]; exact hi_lt)
  have hfFrI : Fits w (freqBase + iVal) := hfit_mat.of_le (by omega)
  have hfI1 : Fits w (iVal + 1) := hfit_mat.of_le (by omega)
  have hreadFr : u.mem (freqBase + iVal) = fi := by
    rw [hs.hMemPres _ (by omega)]; exact wg.freq_holds.get iVal (by rw [wg.freq_len]; exact hi_lt)
  have hload : ∃ u1, ExecWithin w loadCnt u u1 2 ∧
      FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u1 ∧
      u1.mem = u.mem ∧ u1.regs rAcc = u.regs rAcc ∧ u1.regs rI = iVal ∧
      u1.regs rJP1 = u.regs rJP1 ∧ u1.regs rYLen = u.regs rYLen ∧
      u1.regs rZLen = u.regs rZLen ∧ u1.regs rCnt = fi := by
    refine WP.exists_execWithin ?_; rw [loadCnt_eq]
    wram_exec [hs.hFix.hrFr, huI, hreadFr, hfFrI]
    exact ⟨hs.hFix.of_agree fun k hk => by wram_simp [
        (show k ≠ rAddr by intro h; subst h; simp at hk),
        (show k ≠ rCnt by intro h; subst h; simp at hk)],
      rfl, by wram_simp, by wram_simp [huI], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨u1, eu1, h1Fix, h1Mem, h1Acc, h1I, h1JP, h1YL, h1ZL, h1Cnt⟩ := hload
  have h1Acc' : u1.regs rAcc = initAcc + t1Count G wt' S wg rIdx 0 hs.batchStart hr_lt := by
    rw [h1Acc, hs.hAcc]
  by_cases hltF : fi < fVal
  · have hcl : ClassLt wg rIdx iVal := ⟨hi_lt, hr_lt, Or.inl (hfVal ▸ hltF)⟩
    obtain ⟨u7, dFl, dZB, hs7, eu7, h7I, hy_eq, hz_le, hmFl_add, hzb_eq, hdFl, hjp_le⟩ :=
      exec_packAndMatch (iVal := iVal) mm hr_lt hi_lt G wt' xMem wg hwVal hfVal hxBase
        hadj_lt hwt_lt hperm_lt hUW_lt hFr_lt hSt_lt hyz hzm hwt_le hfit_mat hfit_wt hfit_acc
        hw_mm hmAdj hmWt u u1 hs huI h1Fix h1Mem h1Acc' h1I h1JP h1YL h1ZL h1Cnt hcl
    change ExecWithin w (packAndMatch mm) u1 u7
      (46 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal)) + 7 * fi +
        7 * (hs7.flushedZ + u7.regs rZLen - (hs.flushedZ + u.regs rZLen)) +
        10 * (u.regs rJP1 - u7.regs rJP1)) at eu7
    change hs.flushedY + u.regs rYLen + fi = hs7.flushedY + u7.regs rYLen at hy_eq
    have hcond1 : (Cond.lt rCnt rF).Holds u1 := by simp [Cond.holds_lt, h1Cnt, h1Fix.hrF, hltF]
    have hinc : ∃ v, ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r)) u7 v 1 ∧
        v.regs rI = iVal + 1 ∧ v.mem = u7.mem ∧
        (∀ k : Fin (totalRegs r), k ≠ rI → v.regs k = u7.regs k) := by
      refine WP.exists_execWithin ?_; wram_exec [h7I, hs7.hFix.hr1, hfI1]
      exact ⟨by wram_simp, rfl, fun k hk => by simp [Data.set_regs, hk]⟩
    obtain ⟨v, ev, hvI, hvMem, hvReg⟩ := hinc
    have hbr : ExecWithin w (iBranch mm) u1 u7
        (47 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal)) + 7 * fi +
          7 * (hs7.flushedZ + u7.regs rZLen - (hs.flushedZ + u.regs rZLen)) +
          10 * (u.regs rJP1 - u7.regs rJP1)) := by
      rw [iBranch_eq]; exact (ExecWithin.branch_pos hcond1 eu7).mono (by omega)
    obtain ⟨t, ht, hEx⟩ := (eu1.seq (hbr.seq ev))
    let hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg
        (iVal + 1) v :=
      { hFix := hs7.hFix.of_agree fun k hk => hvReg k (by intro h; subst h; simp at hk)
        hMemPres := fun a ha => by rw [hvMem]; exact hs7.hMemPres a ha
        batchStart := hs7.batchStart
        hBatchLe := hs7.hBatchLe
        hAcc := by rw [hvReg _ (by simp [Fin.ext_iff]), hs7.hAcc]
        hjP1_le := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hjP1_le
        hPtr := fun j hj hlo => by
          rw [hvReg _ (by simp [Fin.ext_iff])] at hlo; exact hs7.hPtr j hj hlo
        hyLen_cap := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hyLen_cap
        hYValid := fun t ht => by
          rw [hvMem]; exact hs7.hYValid t (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht; exact ht)
        hYInj := fun t1 t2 ht1 ht2 heq => by
          rw [hvMem] at heq
          exact hs7.hYInj t1 t2 (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht1; exact ht1)
            (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht2; exact ht2) heq
        hYMem := fun y => by
          simp only [hvMem, hvReg rYLen (by simp [Fin.ext_iff])]; exact hs7.hYMem y
        hZValid := fun t ht => by
          rw [hvMem]; exact hs7.hZValid t (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht; exact ht)
        hZInj := fun t1 t2 ht1 ht2 heq => by
          rw [hvMem] at heq
          exact hs7.hZInj t1 t2 (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht1; exact ht1)
            (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht2; exact ht2) heq
        hZMem := fun z => by
          simp only [hvMem, hvReg rZLen (by simp [Fin.ext_iff])]; exact hs7.hZMem z
        flushedY := hs7.flushedY
        flushedZ := hs7.flushedZ
        midFlushes := hs7.midFlushes
        flushedZBlocks := hs7.flushedZBlocks
        hYTotal := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hYTotal
        hZTotal := by
          rw [hvReg _ (by simp [Fin.ext_iff]), hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hZTotal
        hFlushY := hs7.hFlushY
        hFlushPair := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hFlushPair
        hZBlocks := hs7.hZBlocks }
    refine ⟨v, t, hs', hEx, hvI, ?_, ?_, ?_, by dsimp only [hs']; omega,
      by dsimp only [hs']; omega, ?_⟩
    · rw [hvReg _ (by simp [Fin.ext_iff])]; exact hjp_le
    · rw [hvReg _ (by simp [Fin.ext_iff])]; dsimp only [hs']; omega
    · rw [hvReg _ (by simp [Fin.ext_iff])]; exact hz_le
    · rw [hvReg _ (by simp [Fin.ext_iff]), hvReg _ (by simp [Fin.ext_iff]),
        hvReg _ (by simp [Fin.ext_iff])]
      have hdy : hs7.flushedY + u7.regs rYLen - (hs.flushedY + u.regs rYLen) = fi := by omega
      have hdzb : hs7.flushedZBlocks - hs.flushedZBlocks = dZB := by omega
      have hdfl : hs7.midFlushes - hs.midFlushes = dFl := by omega
      dsimp only [hs']
      rw [hdfl, hdzb]
      omega
  · by_cases heqF : fi = fVal
    · by_cases hltR : iVal < rIdx
      · have hcl : ClassLt wg rIdx iVal := ⟨hi_lt, hr_lt, Or.inr ⟨hfVal ▸ heqF, hltR⟩⟩
        obtain ⟨u7, dFl, dZB, hs7, eu7, h7I, hy_eq, hz_le, hmFl_add, hzb_eq, hdFl, hjp_le⟩ :=
          exec_packAndMatch (iVal := iVal) mm hr_lt hi_lt G wt' xMem wg hwVal hfVal hxBase
            hadj_lt hwt_lt hperm_lt hUW_lt hFr_lt hSt_lt hyz hzm hwt_le hfit_mat hfit_wt hfit_acc
            hw_mm hmAdj hmWt u u1 hs huI h1Fix h1Mem h1Acc' h1I h1JP h1YL h1ZL h1Cnt hcl
        change ExecWithin w (packAndMatch mm) u1 u7
          (46 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal)) + 7 * fi +
            7 * (hs7.flushedZ + u7.regs rZLen - (hs.flushedZ + u.regs rZLen)) +
            10 * (u.regs rJP1 - u7.regs rJP1)) at eu7
        change hs.flushedY + u.regs rYLen + fi = hs7.flushedY + u7.regs rYLen at hy_eq
        have hcond1 : ¬(Cond.lt rCnt rF).Holds u1 := by simp [Cond.holds_lt, h1Cnt, h1Fix.hrF, hltF]
        have hcond2 : (Cond.eq rCnt rF).Holds u1 := by simp [Cond.holds_eq, h1Cnt, h1Fix.hrF, heqF]
        have hcond3 : (Cond.lt rI rR).Holds u1 := by simp [Cond.holds_lt, h1I, h1Fix.hrR, hltR]
        have hinc : ∃ v,
            ExecWithin w (ram[ rI ← rI + rOne ] : Code .standard (totalRegs r)) u7 v 1 ∧
            v.regs rI = iVal + 1 ∧ v.mem = u7.mem ∧
            (∀ k : Fin (totalRegs r), k ≠ rI → v.regs k = u7.regs k) := by
          refine WP.exists_execWithin ?_; wram_exec [h7I, hs7.hFix.hr1, hfI1]
          exact ⟨by wram_simp, rfl, fun k hk => by simp [Data.set_regs, hk]⟩
        obtain ⟨v, ev, hvI, hvMem, hvReg⟩ := hinc
        have hbr : ExecWithin w (iBranch mm) u1 u7
            (50 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal)) + 7 * fi +
              7 * (hs7.flushedZ + u7.regs rZLen - (hs.flushedZ + u.regs rZLen)) +
              10 * (u.regs rJP1 - u7.regs rJP1)) := by
          rw [iBranch_eq]
          exact (ExecWithin.branch_neg hcond1
            (ExecWithin.branch_pos hcond2 (ExecWithin.branch_pos hcond3 eu7))).mono (by omega)
        obtain ⟨t, ht, hEx⟩ := eu1.seq (hbr.seq ev)
        let hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
            yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg
            (iVal + 1) v :=
          { hFix := hs7.hFix.of_agree fun k hk => hvReg k (by intro h; subst h; simp at hk)
            hMemPres := fun a ha => by rw [hvMem]; exact hs7.hMemPres a ha
            batchStart := hs7.batchStart
            hBatchLe := hs7.hBatchLe
            hAcc := by rw [hvReg _ (by simp [Fin.ext_iff]), hs7.hAcc]
            hjP1_le := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hjP1_le
            hPtr := fun j hj hlo => by
              rw [hvReg _ (by simp [Fin.ext_iff])] at hlo; exact hs7.hPtr j hj hlo
            hyLen_cap := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hyLen_cap
            hYValid := fun t ht => by
              rw [hvMem]
              exact hs7.hYValid t (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht; exact ht)
            hYInj := fun t1 t2 ht1 ht2 heq => by
              rw [hvMem] at heq
              exact hs7.hYInj t1 t2 (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht1; exact ht1)
                (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht2; exact ht2) heq
            hYMem := fun y => by
              simp only [hvMem, hvReg rYLen (by simp [Fin.ext_iff])]; exact hs7.hYMem y
            hZValid := fun t ht => by
              rw [hvMem]
              exact hs7.hZValid t (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht; exact ht)
            hZInj := fun t1 t2 ht1 ht2 heq => by
              rw [hvMem] at heq
              exact hs7.hZInj t1 t2 (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht1; exact ht1)
                (by rw [hvReg _ (by simp [Fin.ext_iff])] at ht2; exact ht2) heq
            hZMem := fun z => by
              simp only [hvMem, hvReg rZLen (by simp [Fin.ext_iff])]; exact hs7.hZMem z
            flushedY := hs7.flushedY
            flushedZ := hs7.flushedZ
            midFlushes := hs7.midFlushes
            flushedZBlocks := hs7.flushedZBlocks
            hYTotal := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hYTotal
            hZTotal := by
              rw [hvReg _ (by simp [Fin.ext_iff]), hvReg _ (by simp [Fin.ext_iff])]
              exact hs7.hZTotal
            hFlushY := hs7.hFlushY
            hFlushPair := by rw [hvReg _ (by simp [Fin.ext_iff])]; exact hs7.hFlushPair
            hZBlocks := hs7.hZBlocks }
        refine ⟨v, t, hs', hEx, hvI, ?_, ?_, ?_, by dsimp only [hs']; omega,
          by dsimp only [hs']; omega, ?_⟩
        · rw [hvReg _ (by simp [Fin.ext_iff])]; exact hjp_le
        · rw [hvReg _ (by simp [Fin.ext_iff])]; dsimp only [hs']; omega
        · rw [hvReg _ (by simp [Fin.ext_iff])]; exact hz_le
        · rw [hvReg _ (by simp [Fin.ext_iff]), hvReg _ (by simp [Fin.ext_iff]),
            hvReg _ (by simp [Fin.ext_iff])]
          have hdzb : hs7.flushedZBlocks - hs.flushedZBlocks = dZB := by omega
          have hdfl : hs7.midFlushes - hs.midFlushes = dFl := by omega
          dsimp only [hs']
          rw [hdfl, hdzb]
          omega
      · have hnot : ¬ClassLt wg rIdx iVal := fun ⟨_, _, h⟩ => by
          rcases h with h | ⟨_, h⟩ <;> omega
        have hskip : ∃ v, ExecWithin w (iBody mm) u v 10 ∧ v.regs rI = iVal + 1 ∧
            v.mem = u.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rI → k ≠ rAddr → k ≠ rCnt →
              v.regs k = u.regs k) := by
          refine WP.exists_execWithin ?_; rw [iBody_eq, loadCnt_eq, iBranch_eq]
          wram_exec [hs.hFix.hrFr, huI, hreadFr, hltF, heqF, hltR, hs.hFix.hrF, hs.hFix.hrR,
            hs.hFix.hr1, hfFrI, hfI1]
          exact ⟨by wram_simp [huI], rfl, fun k h1 h2 h3 => by wram_simp [h1, h2, h3]⟩
        obtain ⟨v, ev, hvI, hvMem, hvReg⟩ := hskip
        obtain ⟨t, ht, hEx⟩ := ev
        have hpos_step : posAt wg iVal ≤ posAt wg (iVal + 1) := posAt_le_succ wg iVal
        have hvAcc : v.regs rAcc = u.regs rAcc :=
          hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hvJP : v.regs rJP1 = u.regs rJP1 :=
          hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hvYL : v.regs rYLen = u.regs rYLen :=
          hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hvZL : v.regs rZLen = u.regs rZLen :=
          hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        let hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
            yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg
            (iVal + 1) v :=
          { hFix := hs.hFix.of_agree fun k hk => hvReg k (by intro h; subst h; simp at hk)
              (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
            hMemPres := fun a ha => by rw [hvMem]; exact hs.hMemPres a ha
            batchStart := hs.batchStart
            hBatchLe := Nat.le_trans hs.hBatchLe (Nat.le_succ _)
            hAcc := hvAcc ▸ hs.hAcc
            hjP1_le := hvJP ▸ hs.hjP1_le
            hPtr := fun j hj hlo i' hi' hge => hs.hPtr j hj (hvJP ▸ hlo) i' hi' (by omega)
            hyLen_cap := hvYL ▸ hs.hyLen_cap
            hYValid := fun t ht => hvMem ▸ hs.hYValid t (hvYL ▸ ht)
            hYInj := fun t1 t2 ht1 ht2 heq =>
              hs.hYInj t1 t2 (hvYL ▸ ht1) (hvYL ▸ ht2) (hvMem ▸ heq)
            hYMem := fun y => by
              simp only [hvMem, hvYL]; rw [hs.hYMem y]
              exact ⟨fun ⟨i', h1, h2, hcl', hd', hw'⟩ => ⟨i', h1, by omega, hcl', hd', hw'⟩,
                fun ⟨i', h1, h2, hcl', hd', hw'⟩ =>
                  ⟨i', h1, by have : i' ≠ iVal := fun h => hnot (h ▸ hcl'); omega, hcl', hd', hw'⟩⟩
            hZValid := fun t ht => hvMem ▸ hs.hZValid t (hvZL ▸ ht)
            hZInj := fun t1 t2 ht1 ht2 heq =>
              hs.hZInj t1 t2 (hvZL ▸ ht1) (hvZL ▸ ht2) (hvMem ▸ heq)
            hZMem := fun z => by
              simp only [hvMem, hvZL]; rw [hs.hZMem z]
              exact ⟨fun ⟨i', h1, h2, hcl', hd', hw'⟩ => ⟨i', h1, by omega, hcl', hd', hw'⟩,
                fun ⟨i', h1, h2, hcl', hd', hw'⟩ =>
                  ⟨i', h1, by have : i' ≠ iVal := fun h => hnot (h ▸ hcl'); omega, hcl', hd', hw'⟩⟩
            flushedY := hs.flushedY
            flushedZ := hs.flushedZ
            midFlushes := hs.midFlushes
            flushedZBlocks := hs.flushedZBlocks
            hYTotal := by rw [hvYL]; exact hs.hYTotal.trans hpos_step
            hZTotal := by rw [hvZL, hvJP]; exact hs.hZTotal
            hFlushY := hs.hFlushY
            hFlushPair := hvYL ▸ hs.hFlushPair
            hZBlocks := hs.hZBlocks }
        refine ⟨v, t, hs', hEx, hvI, by rw [hvJP], by rw [hvYL], by rw [hvZL],
          le_rfl, le_rfl, by omega⟩
    · have hnot : ¬ClassLt wg rIdx iVal := fun ⟨_, _, h⟩ => by
        rcases h with h | ⟨h, _⟩ <;> omega
      have hskip : ∃ v, ExecWithin w (iBody mm) u v 10 ∧ v.regs rI = iVal + 1 ∧
          v.mem = u.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rI → k ≠ rAddr → k ≠ rCnt →
            v.regs k = u.regs k) := by
        refine WP.exists_execWithin ?_; rw [iBody_eq, loadCnt_eq, iBranch_eq]
        wram_exec [hs.hFix.hrFr, huI, hreadFr, hltF, heqF, hs.hFix.hrF, hs.hFix.hr1, hfFrI, hfI1]
        exact ⟨by wram_simp [huI], rfl, fun k h1 h2 h3 => by wram_simp [h1, h2, h3]⟩
      obtain ⟨v, ev, hvI, hvMem, hvReg⟩ := hskip
      obtain ⟨t, ht, hEx⟩ := ev
      have hpos_step : posAt wg iVal ≤ posAt wg (iVal + 1) := posAt_le_succ wg iVal
      have hvAcc : v.regs rAcc = u.regs rAcc :=
        hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have hvJP : v.regs rJP1 = u.regs rJP1 :=
        hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have hvYL : v.regs rYLen = u.regs rYLen :=
        hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have hvZL : v.regs rZLen = u.regs rZLen :=
        hvReg _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      let hs' : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase initAcc hr_lt G wt' xMem wg
          (iVal + 1) v :=
        { hFix := hs.hFix.of_agree fun k hk => hvReg k (by intro h; subst h; simp at hk)
            (by intro h; subst h; simp at hk) (by intro h; subst h; simp at hk)
          hMemPres := fun a ha => by rw [hvMem]; exact hs.hMemPres a ha
          batchStart := hs.batchStart
          hBatchLe := Nat.le_trans hs.hBatchLe (Nat.le_succ _)
          hAcc := hvAcc ▸ hs.hAcc
          hjP1_le := hvJP ▸ hs.hjP1_le
          hPtr := fun j hj hlo i' hi' hge => hs.hPtr j hj (hvJP ▸ hlo) i' hi' (by omega)
          hyLen_cap := hvYL ▸ hs.hyLen_cap
          hYValid := fun t ht => hvMem ▸ hs.hYValid t (hvYL ▸ ht)
          hYInj := fun t1 t2 ht1 ht2 heq =>
            hs.hYInj t1 t2 (hvYL ▸ ht1) (hvYL ▸ ht2) (hvMem ▸ heq)
          hYMem := fun y => by
            simp only [hvMem, hvYL]; rw [hs.hYMem y]
            exact ⟨fun ⟨i', h1, h2, hcl', hd', hw'⟩ => ⟨i', h1, by omega, hcl', hd', hw'⟩,
              fun ⟨i', h1, h2, hcl', hd', hw'⟩ =>
                ⟨i', h1, by have : i' ≠ iVal := fun h => hnot (h ▸ hcl'); omega, hcl', hd', hw'⟩⟩
          hZValid := fun t ht => hvMem ▸ hs.hZValid t (hvZL ▸ ht)
          hZInj := fun t1 t2 ht1 ht2 heq =>
            hs.hZInj t1 t2 (hvZL ▸ ht1) (hvZL ▸ ht2) (hvMem ▸ heq)
          hZMem := fun z => by
            simp only [hvMem, hvZL]; rw [hs.hZMem z]
            exact ⟨fun ⟨i', h1, h2, hcl', hd', hw'⟩ => ⟨i', h1, by omega, hcl', hd', hw'⟩,
              fun ⟨i', h1, h2, hcl', hd', hw'⟩ =>
                ⟨i', h1, by have : i' ≠ iVal := fun h => hnot (h ▸ hcl'); omega, hcl', hd', hw'⟩⟩
          flushedY := hs.flushedY
          flushedZ := hs.flushedZ
          midFlushes := hs.midFlushes
          flushedZBlocks := hs.flushedZBlocks
          hYTotal := by rw [hvYL]; exact hs.hYTotal.trans hpos_step
          hZTotal := by rw [hvZL, hvJP]; exact hs.hZTotal
          hFlushY := hs.hFlushY
          hFlushPair := hvYL ▸ hs.hFlushPair
          hZBlocks := hs.hZBlocks }
      refine ⟨v, t, hs', hEx, hvI, by rw [hvJP], by rw [hvYL], by rw [hvZL],
        le_rfl, le_rfl, by omega⟩

/-- Certified execution of `CountingType1.code mm`: processes weight class `rIdx < d` (`fVal =
freq[rIdx]`) in `≤ 4 * (n / fVal) * mm.time fVal + 600 * n * fVal + 190 * n` charged
instructions, adding `t1Count G wt' S wg rIdx 0 d hr_lt` into `rAcc` while preserving all
memory `< yBufBase` and all protocol registers `rN .. rR`. -/
theorem exec {r w n adjBase wtBase S d permBase uniqWBase freqBase startBase
    yBufBase zBufBase matBase rIdx maxW : ℕ}
    (mm : SquareIntMMCallee r) (x : Data (totalRegs r))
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
    (hfit_acc : Fits w (x.regs rAcc + 2 * (n * n * n) + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (n * n) + n + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrT : x.regs rTarget = S) (hrD : x.regs rD = d) (hrPerm : x.regs rPerm = permBase)
    (hrUW : x.regs rUniqW = uniqWBase) (hrFr : x.regs rFreq = freqBase)
    (hrSt : x.regs rStart = startBase) (hrYB : x.regs rYBuf = yBufBase)
    (hrZB : x.regs rZBuf = zBufBase) (hrMat : x.regs rMat = matBase)
    (hrR : x.regs rR = rIdx)
    (hmAdj : ∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v) :
    let fVal := wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt)
    ∃ y : Data (totalRegs r),
      ExecWithin w (code mm) x y
        (4 * (n / fVal) * mm.time fVal + 600 * n * fVal + 190 * n) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rTarget = S ∧ y.regs rD = d ∧ y.regs rPerm = permBase ∧
      y.regs rUniqW = uniqWBase ∧ y.regs rFreq = freqBase ∧ y.regs rStart = startBase ∧
      y.regs rYBuf = yBufBase ∧ y.regs rZBuf = zBufBase ∧ y.regs rMat = matBase ∧
      y.regs rR = rIdx ∧
      y.regs rAcc = x.regs rAcc + t1Count G wt' S wg rIdx 0 d hr_lt ∧
      ∀ a < yBufBase, y.mem a = x.mem a := by
  classical
  let wVal := wg.uniqW[rIdx]'(by rw [wg.uniqW_len]; exact hr_lt)
  let fVal := wg.freq[rIdx]'(by rw [wg.freq_len]; exact hr_lt)
  let xBase := permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt)
  have hf_pos : 0 < fVal := wg.freq_pos rIdx hr_lt
  have hd_le : d ≤ n := wg.d_le
  have hst_f_le : wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) + fVal ≤ n :=
    wg.start_add_le rIdx hr_lt
  have hf_le_n : fVal ≤ n := by omega
  have hUW_le : ∀ j (hj : j < d), wg.uniqW[j]'(by rw [wg.uniqW_len]; exact hj) ≤ maxW :=
    fun j hj => by
      obtain ⟨hv, hwt⟩ := wg.slice_wt j hj 0 (wg.freq_pos j hj)
      rw [← hwt]; exact hwt_le _
  have hfit_mat' : Fits w (matBase + 3 * (fVal * fVal) + fVal + 2) :=
    hfit_mat.of_le (by have := Nat.mul_le_mul hf_le_n hf_le_n; omega)
  have hw_mm' : mm.widthCoeff * Nat.clog 2 (matBase + 3 * (fVal * fVal) + fVal + 2) ≤ w :=
    le_trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2
      (by have := Nat.mul_le_mul hf_le_n hf_le_n; omega))) hw_mm
  have hreadW : x.mem (uniqWBase + rIdx) = wVal :=
    wg.uniqW_holds.get rIdx (by rw [wg.uniqW_len]; exact hr_lt)
  have hreadF : x.mem (freqBase + rIdx) = fVal :=
    wg.freq_holds.get rIdx (by rw [wg.freq_len]; exact hr_lt)
  have hreadS : x.mem (startBase + rIdx) = wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt) :=
    wg.start_holds.get rIdx (by rw [wg.start_len]; exact hr_lt)
  have hsetup : ∃ u0, ExecWithin w setup x u0 14 ∧
      FixedRegs n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase u0 ∧
      u0.regs rI = 0 ∧ u0.regs rJP1 = d ∧ u0.regs rYLen = 0 ∧ u0.regs rZLen = 0 ∧
      u0.regs rAcc = x.regs rAcc ∧ u0.mem = x.mem := by
    refine WP.exists_execWithin ?_; rw [setup_eq]
    wram_exec [hrUW, hrR, hrFr, hrSt, hrPerm, hrD, hreadW, hreadF, hreadS,
      (hfit_mat'.of_le (by omega) : Fits w (uniqWBase + rIdx)),
      (hfit_mat'.of_le (by omega) : Fits w (freqBase + rIdx)),
      (hfit_mat'.of_le (by have : n ≤ n * n := Nat.le_mul_self n; omega) : Fits w (fVal + fVal)),
      (hfit_mat'.of_le (by omega) : Fits w (startBase + rIdx)),
      (hfit_mat'.of_le (by omega) :
        Fits w (permBase + wg.start[rIdx]'(by rw [wg.start_len]; exact hr_lt)))]
    exact ⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrT],
      by wram_simp [hrD], by wram_simp [hrPerm], by wram_simp [hrUW], by wram_simp [hrFr],
      by wram_simp [hrSt], by wram_simp [hrYB], by wram_simp [hrZB], by wram_simp [hrMat],
      by wram_simp [hrR], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hrPerm, hreadS]; rfl⟩, by wram_simp, by wram_simp [hrD], by wram_simp,
      by wram_simp, by wram_simp, rfl⟩
  obtain ⟨u0, eu0, h0Fix, h0I, h0JP, h0YL, h0ZL, h0Acc, h0Mem⟩ := hsetup
  let hs0 : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
      yBufBase zBufBase matBase rIdx wVal fVal xBase (x.regs rAcc) hr_lt G wt' x.mem wg 0 u0 :=
    { hFix := h0Fix
      hMemPres := fun _ _ => h0Mem ▸ rfl
      batchStart := 0
      hBatchLe := le_rfl
      hAcc := by rw [h0Acc, t1Count_self]; exact (Nat.add_zero _).symm
      hjP1_le := h0JP ▸ le_rfl
      hPtr := fun _ hj hlo => absurd (h0JP ▸ hlo : d ≤ _) (Nat.not_le_of_lt hj)
      hyLen_cap := by omega
      hYValid := fun _ h => absurd (h0YL ▸ h) (Nat.not_lt_zero _)
      hYInj := fun _ _ h => absurd (h0YL ▸ h) (Nat.not_lt_zero _)
      hYMem := fun _ => ⟨fun ⟨_, h, _⟩ => absurd (h0YL ▸ h) (Nat.not_lt_zero _),
        fun ⟨_, h1, h2, _⟩ => absurd h2 (by omega)⟩
      hZValid := fun _ h => absurd (h0ZL ▸ h) (Nat.not_lt_zero _)
      hZInj := fun _ _ h => absurd (h0ZL ▸ h) (Nat.not_lt_zero _)
      hZMem := fun _ => ⟨fun ⟨_, h, _⟩ => absurd (h0ZL ▸ h) (Nat.not_lt_zero _),
        fun ⟨_, h1, h2, _⟩ => absurd h2 (by omega)⟩
      flushedY := 0
      flushedZ := 0
      midFlushes := 0
      flushedZBlocks := 0
      hYTotal := by simp [h0YL, posAt_zero]
      hZTotal := by simp [h0ZL, h0JP, posAt_d]
      hFlushY := by simp
      hFlushPair := Or.inl rfl
      hZBlocks := by simp }
  have hloop : ∀ (rem : ℕ) (u : Data (totalRegs r)),
      d - u.regs rI = rem → u.regs rI ≤ d →
      (hs : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
        yBufBase zBufBase matBase rIdx wVal fVal xBase (x.regs rAcc) hr_lt G wt' x.mem wg
        (u.regs rI) u) →
      ∃ (uEnd : Data (totalRegs r)) (tLoop : ℕ)
        (hsEnd : LoopState n adjBase wtBase S d permBase uniqWBase freqBase startBase
          yBufBase zBufBase matBase rIdx wVal fVal xBase (x.regs rAcc) hr_lt G wt' x.mem wg
          d uEnd),
        Exec w (.loop (.lt rI rD) (iBody mm)) u uEnd tLoop ∧
        uEnd.regs rI = d ∧ uEnd.regs rJP1 ≤ u.regs rJP1 ∧
        hs.flushedY + u.regs rYLen ≤ hsEnd.flushedY + uEnd.regs rYLen ∧
        hs.flushedZ + u.regs rZLen ≤ hsEnd.flushedZ + uEnd.regs rZLen ∧
        hs.midFlushes ≤ hsEnd.midFlushes ∧ hs.flushedZBlocks ≤ hsEnd.flushedZBlocks ∧
        tLoop ≤ 57 * rem +
          7 * ((hsEnd.flushedY + uEnd.regs rYLen) - (hs.flushedY + u.regs rYLen)) +
          7 * ((hsEnd.flushedZ + uEnd.regs rZLen) - (hs.flushedZ + u.regs rZLen)) +
          10 * (u.regs rJP1 - uEnd.regs rJP1) + 45 * (hsEnd.midFlushes - hs.midFlushes) +
          2 * (hsEnd.flushedZBlocks - hs.flushedZBlocks) * (mm.time fVal + 150 * (fVal * fVal)) +
          2 := by
    intro rem; induction rem with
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
      obtain ⟨v, t1, hs1, hEx1, hvI, hvJP, hvY, hvZ, hvFl, hvZB, ht1⟩ :=
        exec_iBody mm hr_lt G wt' x.mem wg (rfl : wVal = _) (rfl : fVal = _) (rfl : xBase = _)
          hadj_lt hwt_lt hperm_lt hUW_lt hFr_lt hSt_lt hyz hzm hwt_le hfit_mat' hfit_wt hfit_acc
          hw_mm' hmAdj hmWt u hs hi_lt
      obtain ⟨uEnd, t2, hsEnd, hEx2, hEndI, hEndJP, hEndY, hEndZ, hEndFl, hEndZB, ht2⟩ :=
        ih v (by omega) (by omega) (hs1.castIdx hvI.symm)
      rw [LoopState.castIdx_flushedY hvI.symm hs1] at hEndY ht2
      rw [LoopState.castIdx_flushedZ hvI.symm hs1] at hEndZ ht2
      rw [LoopState.castIdx_midFlushes hvI.symm hs1] at hEndFl ht2
      rw [LoopState.castIdx_flushedZBlocks hvI.symm hs1] at hEndZB ht2
      have ht_comb := time_step_combine t1 t2
        ((hs1.flushedY + v.regs rYLen) - (hs.flushedY + u.regs rYLen))
        ((hsEnd.flushedY + uEnd.regs rYLen) - (hs1.flushedY + v.regs rYLen))
        ((hs1.flushedZ + v.regs rZLen) - (hs.flushedZ + u.regs rZLen))
        ((hsEnd.flushedZ + uEnd.regs rZLen) - (hs1.flushedZ + v.regs rZLen))
        (u.regs rJP1 - v.regs rJP1) (v.regs rJP1 - uEnd.regs rJP1)
        (hs1.midFlushes - hs.midFlushes) (hsEnd.midFlushes - hs1.midFlushes)
        (hs1.flushedZBlocks - hs.flushedZBlocks) (hsEnd.flushedZBlocks - hs1.flushedZBlocks)
        rem' (mm.time fVal + 150 * (fVal * fVal)) ht1 ht2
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
        hEndJP.trans hvJP, hvY.trans hEndY, hvZ.trans hEndZ,
        hvFl.trans hEndFl, hvZB.trans hEndZB, ht_comb⟩
  obtain ⟨uEnd, tLoop, hsEnd, hExLoop, _, _, _, _, _, _, htLoop⟩ :=
    hloop d u0 (by rw [h0I]; omega) (by omega) (hs0.castIdx h0I.symm)
  rw [LoopState.castIdx_flushedY h0I.symm hs0,
    LoopState.castIdx_flushedZ h0I.symm hs0,
    LoopState.castIdx_midFlushes h0I.symm hs0,
    LoopState.castIdx_flushedZBlocks h0I.symm hs0] at htLoop
  dsimp only [hs0] at htLoop
  have hYEnd_le : hsEnd.flushedY + uEnd.regs rYLen ≤ n := by
    have := hsEnd.hYTotal; rw [posAt_d] at this; exact this
  have hZEnd_le : hsEnd.flushedZ + uEnd.regs rZLen ≤ n := by
    have := hsEnd.hZTotal; omega
  have hfinal : ∃ (y : Data (totalRegs r)) (dFl dZB : ℕ),
      dFl ≤ 1 ∧ hsEnd.midFlushes + dFl ≤ n / fVal ∧
      hsEnd.flushedZBlocks + dZB ≤ 2 * (n / fVal) ∧
      ExecWithin w (finalFlush mm) uEnd y
        (3 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal))) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rTarget = S ∧ y.regs rD = d ∧ y.regs rPerm = permBase ∧
      y.regs rUniqW = uniqWBase ∧ y.regs rFreq = freqBase ∧ y.regs rStart = startBase ∧
      y.regs rYBuf = yBufBase ∧ y.regs rZBuf = zBufBase ∧ y.regs rMat = matBase ∧
      y.regs rR = rIdx ∧ y.regs rAcc = x.regs rAcc + t1Count G wt' S wg rIdx 0 d hr_lt ∧
      ∀ a < yBufBase, y.mem a = x.mem a := by
    by_cases hYpos : 0 < uEnd.regs rYLen
    · have hcond : (Cond.lt rZero rYLen).Holds uEnd := by
        simp [Cond.holds_lt, hsEnd.hFix.hr0, hYpos]
      obtain ⟨y, ey, hyFrame, hyAcc, hyMem⟩ :=
        callCWF_state mm hr_lt G wt' x.mem wg (rfl : wVal = _) (rfl : fVal = _) (rfl : xBase = _)
          hadj_lt hwt_lt hperm_lt
          (by dsimp only [xBase]; omega) (by omega) (by omega) hwt_le hUW_le
          hfit_mat' hfit_wt hfit_acc hw_mm' hmAdj hmWt d uEnd hsEnd
          (by omega) (by omega) hsEnd.hMemPres
      have hmFl_bound : hsEnd.midFlushes + 1 ≤ n / fVal := by
        rcases hsEnd.hFlushPair with h0 | hgt
        · rw [h0, Nat.zero_add]; exact (Nat.le_div_iff_mul_le hf_pos).mpr (by omega)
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
            2 * ceilDiv (uEnd.regs rZLen) fVal * (mm.time fVal + 150 * (fVal * fVal))) := by
        rw [finalFlush_eq]
        exact (ExecWithin.branch_pos hcond ey).mono (by omega)
      refine ⟨y, 1, ceilDiv (uEnd.regs rZLen) fVal, le_rfl, hmFl_bound, hzb_bound, hbr,
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrN],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrAdj],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrWt],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrT],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrD],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrPerm],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrUW],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrFr],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrSt],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrYB],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrZB],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrMat],
        by rw [hyFrame _ (by simp [callerRegs_eq]) (by simp [Fin.ext_iff]), hsEnd.hFix.hrR],
        hyAcc, fun a ha => by rw [hyMem a (by omega)]; exact hsEnd.hMemPres a ha⟩
    · have hY0 : uEnd.regs rYLen = 0 := by omega
      have hcond : ¬(Cond.lt rZero rYLen).Holds uEnd := by
        simp [Cond.holds_lt, hsEnd.hFix.hr0, hY0]
      have hnop : ∃ y,
          ExecWithin w (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) uEnd y 1 ∧
          y.mem = uEnd.mem ∧ (∀ k : Fin (totalRegs r), k ≠ rAddr → y.regs k = uEnd.regs k) := by
        refine WP.exists_execWithin ?_; wram_exec []
        exact ⟨rfl, fun k hk => by simp [Data.set_regs, hk]⟩
      obtain ⟨y, ey, hyMem, hyReg⟩ := hnop
      have hmFl_bound : hsEnd.midFlushes + 0 ≤ n / fVal := by
        rw [Nat.add_zero]
        exact (Nat.le_div_iff_mul_le hf_pos).mpr (by have := hsEnd.hFlushY; omega)
      have hzb_bound : hsEnd.flushedZBlocks + 0 ≤ 2 * (n / fVal) := by
        have h1 : hsEnd.flushedZ / fVal ≤ n / fVal := Nat.div_le_div_right (by omega)
        have h2 := hsEnd.hZBlocks
        omega
      have ht1_empty : t1Count G wt' S wg rIdx hsEnd.batchStart d hr_lt = 0 := by
        rw [t1Count_eq, batchT1Triples_eq]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hp
        obtain ⟨i', hbi, hid, hcl, hi'd, hwy⟩ := hp.2.2.2.2.1
        obtain ⟨t, ht, _⟩ := (hsEnd.hYMem p.2.1).mpr ⟨i', hbi, hid, hcl, hi'd, hwy⟩
        omega
      have hyAcc : y.regs rAcc = x.regs rAcc + t1Count G wt' S wg rIdx 0 d hr_lt := by
        rw [hyReg _ (by simp [Fin.ext_iff]), hsEnd.hAcc,
          t1Count_split G wt' S wg rIdx 0 hsEnd.batchStart d hr_lt (Nat.zero_le _) hsEnd.hBatchLe,
          ht1_empty, Nat.add_zero]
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
        hyAcc, fun a ha => by rw [hyMem]; exact hsEnd.hMemPres a ha⟩
  obtain ⟨y, dFl, dZB, hdFl, hmFl_le, hzb_le, ey, hyN, hyAdj, hyWt, hyT, hyD, hyPerm, hyUW, hyFr,
    hySt, hyYB, hyZB, hyMat, hyR, hyAcc, hyMem⟩ := hfinal
  have htotal_time : 14 + (tLoop +
      (3 + 45 * dFl + 2 * dZB * (mm.time fVal + 150 * (fVal * fVal)))) ≤
      4 * (n / fVal) * mm.time fVal + 600 * n * fVal + 190 * n := by
    have hn_pos : 1 ≤ n := by omega
    have hdiv_le : n / fVal ≤ n := Nat.div_le_self n fVal
    have hdiv_mul : n / fVal * fVal ≤ n := Nat.div_mul_le_self n fVal
    have hdiv_ff : n / fVal * (fVal * fVal) ≤ n * fVal := by
      calc n / fVal * (fVal * fVal) = (n / fVal * fVal) * fVal := by ring
        _ ≤ n * fVal := Nat.mul_le_mul_right fVal hdiv_mul
    have h600 : 600 * (n / fVal * (fVal * fVal)) ≤ 600 * n * fVal := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 hdiv_ff
    have hzb_mul : 2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 150 * (fVal * fVal)) ≤
        4 * (n / fVal) * mm.time fVal + 600 * (n / fVal * (fVal * fVal)) := by
      calc 2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 150 * (fVal * fVal))
        _ ≤ 2 * (2 * (n / fVal)) * (mm.time fVal + 150 * (fVal * fVal)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hzb_le)
        _ = 4 * (n / fVal) * mm.time fVal + 600 * (n / fVal * (fVal * fVal)) := by ring
    have hsum_zb : 2 * hsEnd.flushedZBlocks * (mm.time fVal + 150 * (fVal * fVal)) +
        2 * dZB * (mm.time fVal + 150 * (fVal * fVal)) =
        2 * (hsEnd.flushedZBlocks + dZB) * (mm.time fVal + 150 * (fVal * fVal)) := by ring
    simp only [h0JP, h0YL, h0ZL, Nat.zero_add, Nat.sub_zero] at htLoop
    omega
  rw [code_eq]
  exact ⟨y, (eu0.seq (hExLoop.within.seq ey)).mono htotal_time,
    hyN, hyAdj, hyWt, hyT, hyD, hyPerm, hyUW, hyFr, hySt, hyYB, hyZB, hyMat, hyR, hyAcc, hyMem⟩

end CountingType1

end Papers.arxiv_2605_08588
