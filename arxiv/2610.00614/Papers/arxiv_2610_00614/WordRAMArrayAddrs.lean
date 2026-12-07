module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00614.WordRAMSim

import Mathlib.Tactic.Ring

/-!
# Deterministic Memory Address Profile for `youngAgeArrayProg`

This module proves the exact memory read/write address footprint (`{0}` for `n < 2` and
`{0}` read / `Finset.range (n - 1)` written for `2 ≤ n`) and non-vacuity deterministic execution
witness for `youngAgeArrayProg` in Corollary 3.2 of Gałązka and Wdowicka,
*Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations*
(`arXiv:2610.00614v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_00614

private theorem array_prelude_det_ok {n : ℕ} (hn : 2 ≤ n) (d : ℕ → ℕ) :
    runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg d 5 (initRandState [n]) =
        some (arrayPreludeState n) ∧
      randReadAddresses (youngAgeWordBound n) youngAgeArrayProg d 5 (initRandState [n]) = {0} ∧
      randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg d 5 (initRandState [n]) = ∅ := by
  have hs0 := array_step0 n (d 0)
  have hs1 := array_step1 n (d 1)
  have hs2 := array_step2 n (d 2)
  have hs3 := array_step3_ge hn (d 3)
  have hs4 := array_step4 hn (d 4)
  refine ⟨?_, ?_, ?_⟩
  · rw [runDetWithDraws_step_some (by simp) hs0,
      runDetWithDraws_step_some (by simp) hs1,
      runDetWithDraws_step_some (by simp) hs2,
      runDetWithDraws_step_some (by simp) hs3,
      runDetWithDraws_step_some (by simp) hs4,
      runDetWithDraws_zero]
  · have hr0 := stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg)
      (st := initRandState [n]) fun _ _ h ↦ by
      rw [initRandState_pc, array_code_0] at h; cases h
    have hr1 := stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt1 n) fun _ _ h ↦ by
      rw [arrayPreludeSt1_pc, array_code_1] at h; cases h
    have hr2 : stepRandReadAddr? youngAgeArrayProg (arrayPreludeSt2 n) = some 0 := by
      rw [stepRandReadAddr?_loadInd array_code_2]
      simp
    have hr3 := stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt3 n) fun _ _ h ↦ by
      rw [arrayPreludeSt3_pc, array_code_3] at h; cases h
    have hr4 := stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt4 n) fun _ _ h ↦ by
      rw [arrayPreludeSt4_pc, array_code_4] at h; cases h
    rw [randReadAddresses_step_some (by simp) hs0 hr0,
      randReadAddresses_step_some (by simp) hs1 hr1,
      randReadAddresses_step_loadInd (by simp) hs2 hr2,
      randReadAddresses_step_some (by simp) hs3 hr3,
      randReadAddresses_step_some (by simp) hs4 hr4,
      randReadAddresses_zero]
    simp
  · have hw0 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := initRandState [n]) fun _ _ h ↦ by
      rw [initRandState_pc, array_code_0] at h; cases h
    have hw1 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt1 n) fun _ _ h ↦ by
      rw [arrayPreludeSt1_pc, array_code_1] at h; cases h
    have hw2 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt2 n) fun _ _ h ↦ by
      rw [arrayPreludeSt2_pc, array_code_2] at h; cases h
    have hw3 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt3 n) fun _ _ h ↦ by
      rw [arrayPreludeSt3_pc, array_code_3] at h; cases h
    have hw4 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt4 n) fun _ _ h ↦ by
      rw [arrayPreludeSt4_pc, array_code_4] at h; cases h
    rw [randWriteAddresses_step_some (by simp) hs0 hw0,
      randWriteAddresses_step_some (by simp) hs1 hw1,
      randWriteAddresses_step_some (by simp) hs2 hw2,
      randWriteAddresses_step_some (by simp) hs3 hw3,
      randWriteAddresses_step_some (by simp) hs4 hw4,
      randWriteAddresses_zero]

private theorem youngAgeArrayProg_det_one_iter_ok {n m : ℕ} (hn : 2 ≤ n) (hm : m < n - 1)
    {st : WordRAMRandState} (hinv : ArrayLoopInv n m st) {d : ℕ → ℕ}
    (hd2 : d 2 < m + 2) (hd4 : d 4 < m + 1) :
    let s : Fin (m + 2) × Fin (m + 1) := (⟨d 2, hd2⟩, ⟨d 4, hd4⟩)
    runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg d 11 st =
        some (arrayLoopStepRaw m st s) ∧
      randReadAddresses (youngAgeWordBound n) youngAgeArrayProg d 11 st = ∅ ∧
      randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg d 11 st = {m} := by
  rcases hinv with ⟨hpc, _, hr1, hr2, hr6, hr7⟩
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have hm2 : m + 2 < youngAgeWordBound n := by omega
  have hm1 : m + 1 < youngAgeWordBound n := by omega
  let s : Fin (m + 2) × Fin (m + 1) := (⟨d 2, hd2⟩, ⟨d 4, hd4⟩)
  let st7 : WordRAMRandState := { st with core := { st.core with pc := 7 } }
  have hs5 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st (d 0) = some st7 :=
    stepWithDraw?_jumpIfLt_lt (wordBound := youngAgeWordBound n) (draw := d 0)
      (by rw [hpc]; exact array_code_5) (by simp) (by simp) (by rw [hr1, hr2]; exact hm) (by omega)
  let st8 : WordRAMRandState :=
    { st7 with core := { st7.core with pc := 8, regs := Function.update st.core.regs 3 (m + 2) } }
  have hs7 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st7 (d 1) = some st8 := by
    rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := d 1) (st := st7)
      array_code_7 (by simp) (by simp) (by simp) (by dsimp [st7]; rw [hr2, hr7]; exact hm2)]
    simp [st8, st7, hr2, hr7]
  let st9 : WordRAMRandState :=
    { st8 with core := { st8.core with pc := 9, regs := Function.update st8.core.regs 4 (d 2) } }
  have hs8 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st8 (d 2) = some st9 :=
    stepWithDraw?_sampleUnif_pos (st := st8) array_code_8
      ⟨by simp, by simp, by simp [st8], by simp [st8]; omega,
        by dsimp only [st8]; rw [Function.update_self]; exact hd2⟩
  let st10 : WordRAMRandState :=
    { st9 with core := { st9.core with pc := 10, regs := Function.update st9.core.regs 3 (m + 1) } }
  have hs9 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st9 (d 3) = some st10 := by
    rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := d 3) (st := st9)
      array_code_9 (by simp) (by simp) (by simp)
      (by simp [st9, st8, Function.update_of_ne, hr2, hr6, hm1])]
    simp [st10, st9, st8, Function.update_of_ne, hr2, hr6]
  let st11 : WordRAMRandState :=
    { st10 with
      core := { st10.core with pc := 11, regs := Function.update st10.core.regs 5 (d 4) } }
  have hs10 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st10 (d 4) = some st11 :=
    stepWithDraw?_sampleUnif_pos (st := st10) array_code_10
      ⟨by simp, by simp, by simp [st10], by simp [st10]; omega,
        by dsimp only [st10]; rw [Function.update_self]; exact hd4⟩
  have hpc11 : st11.core.pc = 11 := rfl
  have hr4_11 : st11.core.regs 4 = d 2 := by
    simp [st11, st10, st9, st8, Function.update_of_ne]
  have hr5_11 : st11.core.regs 5 = d 4 := by simp [st11]
  have hr6_11 : st11.core.regs 6 = 1 := by
    simp [st11, st10, st9, st8, Function.update_of_ne, hr6]
  have hr2_11 : st11.core.regs 2 = m := by
    simp [st11, st10, st9, st8, Function.update_of_ne, hr2]
  let st16 : WordRAMRandState :=
    { st11 with
      core := { st11.core with
        pc := 16
        regs := Function.update st11.core.regs 4 (youngAgeRawStep (d 2) (d 4)) } }
  have hto16 :
      runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg (fun k ↦ d (k + 5)) 3 st11 =
        some st16 ∧
      randReadAddresses (youngAgeWordBound n) youngAgeArrayProg (fun k ↦ d (k + 5)) 3 st11 =
        ∅ ∧
      randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg (fun k ↦ d (k + 5)) 3 st11 =
        ∅ := by
    by_cases hlt_ru : d 4 < d 2
    · have hy : youngAgeRawStep (d 2) (d 4) = d 2 := youngAgeRawStep_lt hlt_ru
      let st14 : WordRAMRandState := { st11 with core := { st11.core with pc := 14 } }
      have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st11 (d 5) = some st14 :=
        stepWithDraw?_jumpIfLt_lt (st := st11) array_code_11 (by simp) (by simp)
          (by rw [hr4_11, hr5_11]; exact hlt_ru) (by omega)
      let st15 : WordRAMRandState :=
        { st14 with
          core := { st14.core with pc := 15, regs := Function.update st11.core.regs 4 (d 2) } }
      have hs14 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st14 (d 6) = some st15 := by
        rw [stepWithDraw?_move (wordBound := youngAgeWordBound n) (draw := d 6) (st := st14)
          array_code_14 (by simp) (by simp) (by dsimp [st14]; rw [hr4_11]; omega)]
        simp [st15, st14, hr4_11]
      have hs15 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st15 (d 7) = some st16 := by
        have h := stepWithDraw?_move (wordBound := youngAgeWordBound n) (draw := d 7) (st := st15)
          array_code_15 (by simp) (by simp) (by simp [st15]; omega)
        have hupd : Function.update (Function.update st11.core.regs 4 (d 2)) 4 (d 2) =
            Function.update st11.core.regs 4 (d 2) := by
          ext a; by_cases ha : a = 4 <;> simp [ha]
        rw [h]
        simp [st16, st15, st14, hy, hupd]
      refine ⟨?_, ?_, ?_⟩
      · rw [runDetWithDraws_step_some (by simp [st11]) hs11,
          runDetWithDraws_step_some (by simp [st14]) hs14,
          runDetWithDraws_step_some (by simp [st15]) hs15,
          runDetWithDraws_zero]
      · rw [randReadAddresses_step_some (by simp [st11]) hs11
            (stepRandReadAddr?_ne_loadInd (st := st11) fun _ _ h ↦ by
              rw [hpc11, array_code_11] at h; cases h),
          randReadAddresses_step_some (by simp [st14]) hs14
            (stepRandReadAddr?_ne_loadInd (st := st14) fun _ _ h ↦ by
              rw [array_code_14] at h; cases h),
          randReadAddresses_step_some (by simp [st15]) hs15
            (stepRandReadAddr?_ne_loadInd (st := st15) fun _ _ h ↦ by
              rw [array_code_15] at h; cases h),
          randReadAddresses_zero]
      · rw [randWriteAddresses_step_some (by simp [st11]) hs11
            (stepRandWriteAddr?_ne_storeInd (st := st11) fun _ _ h ↦ by
              rw [hpc11, array_code_11] at h; cases h),
          randWriteAddresses_step_some (by simp [st14]) hs14
            (stepRandWriteAddr?_ne_storeInd (st := st14) fun _ _ h ↦ by
              rw [array_code_14] at h; cases h),
          randWriteAddresses_step_some (by simp [st15]) hs15
            (stepRandWriteAddr?_ne_storeInd (st := st15) fun _ _ h ↦ by
              rw [array_code_15] at h; cases h),
          randWriteAddresses_zero]
    · have hy : youngAgeRawStep (d 2) (d 4) = d 4 + 1 := youngAgeRawStep_ge hlt_ru
      let st12 : WordRAMRandState := { st11 with core := { st11.core with pc := 12 } }
      have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st11 (d 5) = some st12 :=
        stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := d 5)
          (st := st11) array_code_11 (by simp) (by simp) (by rw [hr4_11, hr5_11]; exact hlt_ru)
      let st13 : WordRAMRandState :=
        { st12 with
          core := { st12.core with pc := 13, regs := Function.update st11.core.regs 4 (d 4 + 1) } }
      have hs12 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st12 (d 6) = some st13 := by
        rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := d 6) (st := st12)
          array_code_12 (by simp) (by simp) (by simp)
          (by dsimp [st12]; rw [hr5_11, hr6_11]; omega)]
        simp [st13, st12, hr5_11, hr6_11]
      have hs13 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st13 (d 7) = some st16 := by
        rw [stepWithDraw?_jump (wordBound := youngAgeWordBound n) (draw := d 7) (st := st13)
          array_code_13 (by omega)]
        simp [st16, st13, st12, hy]
      refine ⟨?_, ?_, ?_⟩
      · rw [runDetWithDraws_step_some (by simp [st11]) hs11,
          runDetWithDraws_step_some (by simp [st12]) hs12,
          runDetWithDraws_step_some (by simp [st13]) hs13,
          runDetWithDraws_zero]
      · rw [randReadAddresses_step_some (by simp [st11]) hs11
            (stepRandReadAddr?_ne_loadInd (st := st11) fun _ _ h ↦ by
              rw [hpc11, array_code_11] at h; cases h),
          randReadAddresses_step_some (by simp [st12]) hs12
            (stepRandReadAddr?_ne_loadInd (st := st12) fun _ _ h ↦ by
              rw [array_code_12] at h; cases h),
          randReadAddresses_step_some (by simp [st13]) hs13
            (stepRandReadAddr?_ne_loadInd (st := st13) fun _ _ h ↦ by
              rw [array_code_13] at h; cases h),
          randReadAddresses_zero]
      · rw [randWriteAddresses_step_some (by simp [st11]) hs11
            (stepRandWriteAddr?_ne_storeInd (st := st11) fun _ _ h ↦ by
              rw [hpc11, array_code_11] at h; cases h),
          randWriteAddresses_step_some (by simp [st12]) hs12
            (stepRandWriteAddr?_ne_storeInd (st := st12) fun _ _ h ↦ by
              rw [array_code_12] at h; cases h),
          randWriteAddresses_step_some (by simp [st13]) hs13
            (stepRandWriteAddr?_ne_storeInd (st := st13) fun _ _ h ↦ by
              rw [array_code_13] at h; cases h),
          randWriteAddresses_zero]
  have hy_lt : youngAgeRawStep (d 2) (d 4) < youngAgeWordBound n := by
    rw [youngAgeRawStep_def]; split_ifs <;> omega
  have hr2_16 : st16.core.regs 2 = m := by simp [st16, Function.update_of_ne, hr2_11]
  have hr4_16 : st16.core.regs 4 = youngAgeRawStep (d 2) (d 4) := by simp [st16]
  have hr6_16 : st16.core.regs 6 = 1 := by simp [st16, Function.update_of_ne, hr6_11]
  let st17 : WordRAMRandState :=
    { st16 with
      core := { st16.core with
        pc := 17
        mem := Function.update st16.core.mem m (youngAgeRawStep (d 2) (d 4)) } }
  have hs16 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st16 (d 8) = some st17 := by
    rw [stepWithDraw?_storeInd (wordBound := youngAgeWordBound n) (draw := d 8) (st := st16)
      array_code_16 (by simp) (by simp) (by rw [hr2_16]; omega) (by rw [hr4_16]; exact hy_lt)]
    rw [hr2_16, hr4_16]
  let st18 : WordRAMRandState :=
    { st17 with
      core := { st17.core with pc := 18, regs := Function.update st17.core.regs 2 (m + 1) } }
  have hs17 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st17 (d 9) = some st18 := by
    rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := d 9) (st := st17)
      array_code_17 (by simp) (by simp) (by simp)
      (by dsimp [st17]; rw [hr2_16, hr6_16]; exact hm1)]
    simp [st18, st17, hr2_16, hr6_16]
  let st5' := arrayLoopStepRaw m st s
  have hs18 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st18 (d 10) = some st5' := by
    have hstep : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st18 (d 10) =
        some { st18 with core := { st18.core with pc := 5 } } :=
      stepWithDraw?_jump (st := st18) array_code_18 (by omega)
    rw [hstep]
    congr 1
    refine WordRAMRandState.ext
      (PaperLib.Computability.WordRAM.State.ext
        (by dsimp only [st5']; rw [arrayLoopStepRaw_pc]) ?_ ?_)
      (by dsimp only [st5']; rw [arrayLoopStepRaw_stream])
    · funext a
      dsimp only [st5']
      rw [arrayLoopStepRaw_regs]
      rcases (by omega :
          a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5)) with
        rfl | rfl | rfl | rfl | ⟨ha2, ha3, ha4, ha5⟩
      · simp [st18, st17, st16, st11, st10, st9, st8, s]
      · simp [st18, st17, st16, st11, st10, st9, st8, s, Function.update_of_ne]
      · simp [st18, st17, st16, st11, st10, st9, st8, s, Function.update_of_ne]
      · simp [st18, st17, st16, st11, st10, st9, st8, s, Function.update_of_ne]
      · simp [st18, st17, st16, st11, st10, st9, st8, s, Function.update_of_ne,
          ha2, ha3, ha4, ha5]
    · dsimp only [st5']
      rw [arrayLoopStepRaw_mem]
  refine ⟨?_, ?_, ?_⟩
  · rw [runDetWithDraws_step_some (by simp [hpc]) hs5,
      runDetWithDraws_step_some (by simp [st7]) hs7,
      runDetWithDraws_step_some (by simp [st8]) hs8,
      runDetWithDraws_step_some (by simp [st9]) hs9,
      runDetWithDraws_step_some (by simp [st10]) hs10,
      show (6 : ℕ) = 3 + 3 by rfl, runDetWithDraws_add, hto16.1]
    dsimp only
    rw [runDetWithDraws_step_some (by simp [st16]) hs16,
      runDetWithDraws_step_some (by simp [st17]) hs17,
      runDetWithDraws_step_some (by simp [st18]) hs18,
      runDetWithDraws_zero]
  · rw [randReadAddresses_step_some (by simp [hpc]) hs5
        (stepRandReadAddr?_ne_loadInd fun _ _ h ↦ by rw [hpc, array_code_5] at h; cases h),
      randReadAddresses_step_some (by simp [st7]) hs7
        (stepRandReadAddr?_ne_loadInd (st := st7) fun _ _ h ↦ by rw [array_code_7] at h; cases h),
      randReadAddresses_step_some (by simp [st8]) hs8
        (stepRandReadAddr?_ne_loadInd (st := st8) fun _ _ h ↦ by rw [array_code_8] at h; cases h),
      randReadAddresses_step_some (by simp [st9]) hs9
        (stepRandReadAddr?_ne_loadInd (st := st9) fun _ _ h ↦ by rw [array_code_9] at h; cases h),
      randReadAddresses_step_some (by simp [st10]) hs10
        (stepRandReadAddr?_ne_loadInd (st := st10) fun _ _ h ↦ by
          rw [array_code_10] at h; cases h),
      show (6 : ℕ) = 3 + 3 by rfl, randReadAddresses_add, hto16.1, hto16.2.1]
    dsimp only
    rw [randReadAddresses_step_some (by simp [st16]) hs16
        (stepRandReadAddr?_ne_loadInd (st := st16) fun _ _ h ↦ by
          rw [array_code_16] at h; cases h),
      randReadAddresses_step_some (by simp [st17]) hs17
        (stepRandReadAddr?_ne_loadInd (st := st17) fun _ _ h ↦ by
          rw [array_code_17] at h; cases h),
      randReadAddresses_step_some (by simp [st18]) hs18
        (stepRandReadAddr?_ne_loadInd (st := st18) fun _ _ h ↦ by
          rw [array_code_18] at h; cases h),
      randReadAddresses_zero]
    simp
  · have hw16 : stepRandWriteAddr? youngAgeArrayProg st16 = some m := by
      rw [stepRandWriteAddr?_storeInd (st := st16) array_code_16, hr2_16]
    rw [randWriteAddresses_step_some (by simp [hpc]) hs5
        (stepRandWriteAddr?_ne_storeInd fun _ _ h ↦ by rw [hpc, array_code_5] at h; cases h),
      randWriteAddresses_step_some (by simp [st7]) hs7
        (stepRandWriteAddr?_ne_storeInd (st := st7) fun _ _ h ↦ by
          rw [array_code_7] at h; cases h),
      randWriteAddresses_step_some (by simp [st8]) hs8
        (stepRandWriteAddr?_ne_storeInd (st := st8) fun _ _ h ↦ by
          rw [array_code_8] at h; cases h),
      randWriteAddresses_step_some (by simp [st9]) hs9
        (stepRandWriteAddr?_ne_storeInd (st := st9) fun _ _ h ↦ by
          rw [array_code_9] at h; cases h),
      randWriteAddresses_step_some (by simp [st10]) hs10
        (stepRandWriteAddr?_ne_storeInd (st := st10) fun _ _ h ↦ by
          rw [array_code_10] at h; cases h),
      show (6 : ℕ) = 3 + 3 by rfl, randWriteAddresses_add, hto16.1, hto16.2.2]
    dsimp only
    rw [randWriteAddresses_step_storeInd (by simp [st16]) hs16 hw16,
      randWriteAddresses_step_some (by simp [st17]) hs17
        (stepRandWriteAddr?_ne_storeInd (st := st17) fun _ _ h ↦ by
          rw [array_code_17] at h; cases h),
      randWriteAddresses_step_some (by simp [st18]) hs18
        (stepRandWriteAddr?_ne_storeInd (st := st18) fun _ _ h ↦ by
          rw [array_code_18] at h; cases h),
      randWriteAddresses_zero]
    simp

/-- Exact memory accessed address profile of `youngAgeArrayProg` for `n < 2`. -/
theorem youngAgeArrayProg_det_addrs_lt {n : ℕ} (hn : n < 2) (draws : ℕ → ℕ) :
    randAccessedAddresses (youngAgeWordBound n) youngAgeArrayProg draws
      (youngAgeArraySteps n) (initRandState [n]) = {0} := by
  have hs0 := array_step0 n (draws 0)
  have hs1 := array_step1 n (draws 1)
  have hs2 := array_step2 n (draws 2)
  have hs3 := array_step3_lt hn (draws 3)
  have hr : randReadAddresses (youngAgeWordBound n) youngAgeArrayProg draws 4
      (initRandState [n]) = {0} := by
    have hr0 := stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg)
      (st := initRandState [n]) fun _ _ h ↦ by
      rw [initRandState_pc, array_code_0] at h; cases h
    have hr1 := stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt1 n) fun _ _ h ↦ by
      rw [arrayPreludeSt1_pc, array_code_1] at h; cases h
    have hr2 : stepRandReadAddr? youngAgeArrayProg (arrayPreludeSt2 n) = some 0 := by
      rw [stepRandReadAddr?_loadInd array_code_2]
      simp
    have hr3 := stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt3 n) fun _ _ h ↦ by
      rw [arrayPreludeSt3_pc, array_code_3] at h; cases h
    rw [randReadAddresses_step_some (by simp) hs0 hr0,
      randReadAddresses_step_some (by simp) hs1 hr1,
      randReadAddresses_step_loadInd (by simp) hs2 hr2,
      randReadAddresses_step_some (by simp) hs3 hr3,
      randReadAddresses_zero]
    simp
  have hw : randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg draws 4
      (initRandState [n]) = ∅ := by
    have hw0 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := initRandState [n]) fun _ _ h ↦ by
      rw [initRandState_pc, array_code_0] at h; cases h
    have hw1 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt1 n) fun _ _ h ↦ by
      rw [arrayPreludeSt1_pc, array_code_1] at h; cases h
    have hw2 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt2 n) fun _ _ h ↦ by
      rw [arrayPreludeSt2_pc, array_code_2] at h; cases h
    have hw3 := stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg)
      (st := arrayPreludeSt3 n) fun _ _ h ↦ by
      rw [arrayPreludeSt3_pc, array_code_3] at h; cases h
    rw [randWriteAddresses_step_some (by simp) hs0 hw0,
      randWriteAddresses_step_some (by simp) hs1 hw1,
      randWriteAddresses_step_some (by simp) hs2 hw2,
      randWriteAddresses_step_some (by simp) hs3 hw3,
      randWriteAddresses_zero]
  rw [youngAgeArraySteps_lt hn, randAccessedAddresses_def, hr, hw, Finset.union_empty]

/-- Exact memory read/write address profile of `youngAgeArrayProg` on any valid non-trapping
deterministic trace (`n ≥ 2`). -/
theorem youngAgeArrayProg_det_addrs {n : ℕ} (hn : 2 ≤ n) (draws : ℕ → ℕ)
    (hvalid : runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg draws
      (youngAgeArraySteps n) (initRandState [n]) ≠ none) :
    randReadAddresses (youngAgeWordBound n) youngAgeArrayProg draws
        (youngAgeArraySteps n) (initRandState [n]) = {0} ∧
      randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg draws
        (youngAgeArraySteps n) (initRandState [n]) = Finset.range (n - 1) := by
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have hpre := array_prelude_det_ok hn draws
  have hiter_step : ∀ (m : ℕ) (hm : m < n - 1) (st : WordRAMRandState) (hinv : ArrayLoopInv n m st)
      (d : ℕ → ℕ),
      (runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg d 11 st = none) ∨
      (∃ st', runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg d 11 st = some st' ∧
        ArrayLoopInv n (m + 1) st' ∧
        randReadAddresses (youngAgeWordBound n) youngAgeArrayProg d 11 st = ∅ ∧
        randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg d 11 st = {m}) := by
    intro m hm st hinv d
    have hm2 : m + 2 < youngAgeWordBound n := by omega
    have hm1 : m + 1 < youngAgeWordBound n := by omega
    by_cases hd2 : d 2 < m + 2
    · by_cases hd4 : d 4 < m + 1
      · right
        obtain ⟨hrun, hr, hw⟩ := youngAgeArrayProg_det_one_iter_ok hn hm hinv hd2 hd4
        exact ⟨_, hrun, arrayLoopStepRaw_inv hinv _, hr, hw⟩
      · left
        rcases hinv with ⟨hpc, _, hr1, hr2, hr6, hr7⟩
        let st7 : WordRAMRandState := { st with core := { st.core with pc := 7 } }
        let st8 : WordRAMRandState :=
          { st7 with
            core := { st7.core with pc := 8, regs := Function.update st.core.regs 3 (m + 2) } }
        let st9 : WordRAMRandState :=
          { st8 with
            core := { st8.core with pc := 9, regs := Function.update st8.core.regs 4 (d 2) } }
        let st10 : WordRAMRandState :=
          { st9 with
            core := { st9.core with pc := 10, regs := Function.update st9.core.regs 3 (m + 1) } }
        have hs5 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st (d 0) = some st7 :=
          stepWithDraw?_jumpIfLt_lt (wordBound := youngAgeWordBound n) (draw := d 0)
            (by rw [hpc]; exact array_code_5) (by simp) (by simp) (by rw [hr1, hr2]; exact hm)
            (by omega)
        have hs7 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st7 (d 1) = some st8 := by
          rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := d 1) (st := st7)
            array_code_7 (by simp) (by simp) (by simp) (by dsimp [st7]; rw [hr2, hr7]; exact hm2)]
          simp [st8, st7, hr2, hr7]
        have hs8 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st8 (d 2) = some st9 :=
          stepWithDraw?_sampleUnif_pos (st := st8) array_code_8
            ⟨by simp, by simp, by simp [st8], by simp [st8]; omega,
              by dsimp only [st8]; rw [Function.update_self]; exact hd2⟩
        have hs9 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st9 (d 3) = some st10 := by
          rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := d 3) (st := st9)
            array_code_9 (by simp) (by simp) (by simp)
            (by simp [st9, st8, Function.update_of_ne, hr2, hr6, hm1])]
          simp [st10, st9, st8, Function.update_of_ne, hr2, hr6]
        have hs10 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st10 (d 4) = none :=
          stepWithDraw?_sampleUnif_neg (st := st10) array_code_10 (by simp [st10, hd4])
        rw [runDetWithDraws_step_some (by simp [hpc]) hs5,
          runDetWithDraws_step_some (by simp [st7]) hs7,
          runDetWithDraws_step_some (by simp [st8]) hs8,
          runDetWithDraws_step_some (by simp [st9]) hs9,
          runDetWithDraws_step_none (by simp [st10]) hs10]
    · left
      rcases hinv with ⟨hpc, _, hr1, hr2, _, hr7⟩
      let st7 : WordRAMRandState := { st with core := { st.core with pc := 7 } }
      let st8 : WordRAMRandState :=
        { st7 with
          core := { st7.core with pc := 8, regs := Function.update st.core.regs 3 (m + 2) } }
      have hs5 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st (d 0) = some st7 :=
        stepWithDraw?_jumpIfLt_lt (wordBound := youngAgeWordBound n) (draw := d 0)
          (by rw [hpc]; exact array_code_5) (by simp) (by simp) (by rw [hr1, hr2]; exact hm)
          (by omega)
      have hs7 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st7 (d 1) = some st8 := by
        rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := d 1) (st := st7)
          array_code_7 (by simp) (by simp) (by simp) (by dsimp [st7]; rw [hr2, hr7]; exact hm2)]
        simp [st8, st7, hr2, hr7]
      have hs8 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st8 (d 2) = none :=
        stepWithDraw?_sampleUnif_neg (st := st8) array_code_8 (by simp [st8, hd2])
      rw [runDetWithDraws_step_some (by simp [hpc]) hs5,
        runDetWithDraws_step_some (by simp [st7]) hs7,
        runDetWithDraws_step_none (by simp [st8]) hs8]
  have hloop : ∀ k ≤ n - 1, ∀ (d : ℕ → ℕ) (st : WordRAMRandState),
      ArrayLoopInv n 0 st →
      (runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg d (11 * k) st = none) ∨
      (∃ st', runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg d (11 * k) st = some st' ∧
        ArrayLoopInv n k st' ∧
        randReadAddresses (youngAgeWordBound n) youngAgeArrayProg d (11 * k) st = ∅ ∧
        randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg d (11 * k) st =
          Finset.range k) := by
    intro k hk d st hinv0
    induction k with
    | zero =>
      right
      refine ⟨st, rfl, hinv0, rfl, rfl⟩
    | succ k ih =>
      rcases ih (by omega) with hnone | ⟨stk, hrun_k, hinv_k, hr_k, hw_k⟩
      · left
        rw [Nat.mul_succ, runDetWithDraws_add, hnone]
      · rcases hiter_step k (by omega) stk hinv_k (fun i ↦ d (i + 11 * k)) with
          hnone' | ⟨st', hrun', hinv', hr', hw'⟩
        · left
          rw [Nat.mul_succ, runDetWithDraws_add, hrun_k]
          dsimp only
          exact hnone'
        · right
          refine ⟨st', ?_, hinv', ?_, ?_⟩
          · rw [Nat.mul_succ, runDetWithDraws_add, hrun_k]
            dsimp only
            exact hrun'
          · rw [Nat.mul_succ, randReadAddresses_add, hrun_k]
            dsimp only
            rw [hr_k, hr', Finset.empty_union]
          · rw [Nat.mul_succ, randWriteAddresses_add, hrun_k]
            dsimp only
            rw [hw_k, hw', Finset.range_add_one]
            ext a; simp [Finset.mem_insert]
  have hsteps : youngAgeArraySteps n = 5 + 11 * (n - 1) + 1 := by
    rw [youngAgeArraySteps_ge hn]; ring
  rw [hsteps] at hvalid ⊢
  rcases hloop (n - 1) (le_refl _) (fun k ↦ draws (k + 5)) (arrayPreludeState n)
      (arrayPreludeState_inv n) with
    hnone | ⟨stf, hrun_f, hinv_f, hr_f, hw_f⟩
  · exfalso
    apply hvalid
    rw [runDetWithDraws_add, runDetWithDraws_add, hpre.1]
    dsimp only
    rw [hnone]
  · rcases hinv_f with ⟨hpc_f, _, _, _, _, _⟩
    have hlast_r : randReadAddresses (youngAgeWordBound n) youngAgeArrayProg
        (fun k ↦ draws (k + (5 + 11 * (n - 1)))) 1 stf = ∅ := by
      have hr : stepRandReadAddr? youngAgeArrayProg stf = none :=
        stepRandReadAddr?_ne_loadInd (P := youngAgeArrayProg) fun _ _ h ↦ by
          rw [hpc_f, array_code_5] at h; cases h
      rw [randReadAddresses_succ, hr]
      simp only [youngAgeArrayProg_isHalted_iff, hpc_f, randReadAddresses_zero]
      split_ifs
      · omega
      · rw [Finset.empty_union]
        split <;> rfl
    have hlast_w : randWriteAddresses (youngAgeWordBound n) youngAgeArrayProg
        (fun k ↦ draws (k + (5 + 11 * (n - 1)))) 1 stf = ∅ := by
      have hw : stepRandWriteAddr? youngAgeArrayProg stf = none :=
        stepRandWriteAddr?_ne_storeInd (P := youngAgeArrayProg) fun _ _ h ↦ by
          rw [hpc_f, array_code_5] at h; cases h
      rw [randWriteAddresses_succ, hw]
      simp only [youngAgeArrayProg_isHalted_iff, hpc_f, randWriteAddresses_zero]
      split_ifs
      · omega
      · rw [Finset.empty_union]
        split <;> rfl
    have hrun_mid : runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg draws
        (5 + 11 * (n - 1)) (initRandState [n]) = some stf := by
      rw [runDetWithDraws_add, hpre.1]; exact hrun_f
    constructor
    · rw [randReadAddresses_add, randReadAddresses_add, hpre.1, hpre.2.1, hrun_mid]
      dsimp only
      rw [hr_f, hlast_r]
      simp
    · rw [randWriteAddresses_add, randWriteAddresses_add, hpre.1, hpre.2.2, hrun_mid]
      dsimp only
      rw [hw_f, hlast_w]
      simp

/-- Non-vacuity witness for deterministic bounded-word RAM execution of `youngAgeArrayProg`:
the all-zero draw stream `fun _ ↦ 0` executes without trapping on every `n`. -/
theorem youngAgeArrayProg_det_zero_valid (n : ℕ) :
    runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg (fun _ ↦ 0)
      (youngAgeArraySteps n) (initRandState [n]) ≠ none := by
  by_cases hn : n < 2
  · rw [youngAgeArraySteps_lt hn]
    rw [runDetWithDraws_step_some (by simp) (array_step0 n 0),
      runDetWithDraws_step_some (by simp) (array_step1 n 0),
      runDetWithDraws_step_some (by simp) (array_step2 n 0),
      runDetWithDraws_step_some (by simp) (array_step3_lt hn 0),
      runDetWithDraws_zero]
    simp
  · have hloop : ∀ k ≤ n - 1, ∃ st',
        runDetWithDraws (youngAgeWordBound n) youngAgeArrayProg (fun _ ↦ 0) (11 * k)
          (arrayPreludeState n) = some st' ∧ ArrayLoopInv n k st' := by
      intro k hk
      induction k with
      | zero => exact ⟨arrayPreludeState n, rfl, arrayPreludeState_inv n⟩
      | succ k ih =>
        rcases ih (by omega) with ⟨stk, hrun_k, hinv_k⟩
        let s0 : Fin (k + 2) × Fin (k + 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
        obtain ⟨hrun', _, _⟩ :=
          youngAgeArrayProg_det_one_iter_ok (by omega : 2 ≤ n) (by omega : k < n - 1) hinv_k
            (d := fun _ ↦ 0) (by omega) (by omega)
        refine ⟨arrayLoopStepRaw k stk s0, ?_, arrayLoopStepRaw_inv hinv_k s0⟩
        rw [Nat.mul_succ, runDetWithDraws_add, hrun_k]
        exact hrun'
    have hpre := (array_prelude_det_ok (by omega : 2 ≤ n) (fun _ ↦ 0)).1
    have hsteps : youngAgeArraySteps n = 5 + 11 * (n - 1) + 1 := by
      rw [youngAgeArraySteps_ge (by omega)]; ring
    rcases hloop (n - 1) (le_refl _) with ⟨stf, hrun_f, ⟨hpc_f, _, hr1_f, hr2_f, _, _⟩⟩
    rw [hsteps, runDetWithDraws_add, runDetWithDraws_add, hpre]
    dsimp only
    rw [hrun_f]
    dsimp only
    have hs5 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg stf 0 =
        some { stf with core := { stf.core with pc := 6 } } := by
      rw [stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := 0)
        (by rw [hpc_f]; exact array_code_5) (by simp) (by simp) (by rw [hr1_f, hr2_f]; omega)]
      simp [hpc_f]
    rw [runDetWithDraws_step_some (by simp [hpc_f]) hs5, runDetWithDraws_zero]
    simp

end Papers.arxiv_2610_00614
