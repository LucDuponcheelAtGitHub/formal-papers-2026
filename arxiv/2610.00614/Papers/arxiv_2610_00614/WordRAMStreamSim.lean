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
# Streaming Bounded-Word RAM Trace Lemmas for Young-Age Sampling

This module proves the exact `PMF` execution semantics, probability-1 exact-time halting,
non-early-halting lower bound, and emitted directed-edge stream invariant for `youngAgeStreamProg`
from Corollary 3.2 of Gałązka and Wdowicka, *Total Path Length in Power-Weight Recursive Trees:
Martingale Limits and Global Fluctuations* (`arXiv:2610.00614v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_00614

/-- Raw single-iteration loop state update for `youngAgeStreamProg`. -/
@[expose] def streamLoopStepRaw (m : ℕ) (st : WordRAMRandState)
    (s : Fin (m + 2) × Fin (m + 1)) : WordRAMRandState :=
  let y := youngAgeRawStep s.1.val s.2.val
  ⟨⟨5, Function.update (Function.update (Function.update (Function.update st.core.regs
      3 (m + 2)) 4 y) 5 s.2.val) 2 (m + 1), st.core.mem⟩,
    st.stream ++ [(m + 2, y)]⟩

/-- Intermediate state `1` of the `youngAgeStreamProg` prelude. -/
@[expose] def streamPreludeSt1 (n : ℕ) : WordRAMRandState :=
  ⟨⟨1, Function.update (initRandState [n]).core.regs 6 1, (initRandState [n]).core.mem⟩, []⟩

/-- Intermediate state `2` of the `youngAgeStreamProg` prelude. -/
@[expose] def streamPreludeSt2 (n : ℕ) : WordRAMRandState :=
  ⟨⟨2, Function.update (streamPreludeSt1 n).core.regs 7 2, (initRandState [n]).core.mem⟩, []⟩

/-- Intermediate state `3` of the `youngAgeStreamProg` prelude. -/
@[expose] def streamPreludeSt3 (n : ℕ) : WordRAMRandState :=
  ⟨⟨3, Function.update (streamPreludeSt2 n).core.regs 0 n, (initRandState [n]).core.mem⟩, []⟩

/-- Intermediate state `4` of the `youngAgeStreamProg` prelude (`n ≥ 2`). -/
@[expose] def streamPreludeSt4 (n : ℕ) : WordRAMRandState :=
  ⟨⟨4, (streamPreludeSt3 n).core.regs, (streamPreludeSt3 n).core.mem⟩, []⟩

/-- State entering the `youngAgeStreamProg` loop after the `5`-step prelude (`n ≥ 2`). -/
@[expose] def streamPreludeState (n : ℕ) : WordRAMRandState :=
  ⟨⟨5, Function.update (Function.update (Function.update
      (Function.update (initRandState [n]).core.regs 6 1) 7 2) 0 n) 1 (n - 1),
    (initRandState [n]).core.mem⟩, []⟩

/-- Terminal loop state of `youngAgeStreamProg` after `k` iterations on `samples`. -/
@[expose] def streamIterStateRaw (n : ℕ) :
    (k : ℕ) → (∀ i : Fin k, Fin (i.val + 2) × Fin (i.val + 1)) → WordRAMRandState
  | 0, _ => streamPreludeState n
  | k + 1, samples =>
    streamLoopStepRaw k (streamIterStateRaw n k (fun i ↦ samples i.castSucc)) (samples (Fin.last k))

private def StreamLoopInv (n m : ℕ) (st : WordRAMRandState) : Prop :=
  st.core.pc = 5 ∧ st.core.regs 0 = n ∧ st.core.regs 1 = n - 1 ∧ st.core.regs 2 = m ∧
    st.core.regs 6 = 1 ∧ st.core.regs 7 = 2

private theorem streamLoopStepRaw_inv {n m : ℕ} {st : WordRAMRandState}
    (hinv : StreamLoopInv n m st) (s : Fin (m + 2) × Fin (m + 1)) :
    StreamLoopInv n (m + 1) (streamLoopStepRaw m st s) := by
  rcases hinv with ⟨_, hr0, hr1, _, hr6, hr7⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [streamLoopStepRaw, Function.update_of_ne, hr0, hr1, hr6, hr7]

private theorem streamIterStateRaw_inv {n : ℕ} (k : ℕ)
    (samples : ∀ i : Fin k, Fin (i.val + 2) × Fin (i.val + 1)) :
    StreamLoopInv n k (streamIterStateRaw n k samples) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [streamIterStateRaw, streamPreludeState, Function.update_of_ne]
  | succ k ih =>
    exact streamLoopStepRaw_inv (ih _) _

/-- Exact output-stream invariant of `streamIterStateRaw` after `k` iterations. -/
theorem streamIterStateRaw_stream {n : ℕ} (k : ℕ)
    (samples : ∀ i : Fin k, Fin (i.val + 2) × Fin (i.val + 1)) :
    (streamIterStateRaw n k samples).stream =
      List.ofFn (fun i : Fin k ↦
        (i.val + 2, youngAgeRawStep (samples i).1.val (samples i).2.val)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [streamIterStateRaw, streamLoopStepRaw, ih, List.ofFn_succ']
    simp [List.concat_eq_append, Fin.last]

private theorem stream_step0 (n d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg (initRandState [n]) d =
      some (streamPreludeSt1 n) :=
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  stepWithDraw?_loadConst youngAgeStreamProg_code_0 (by simp) (by omega)

private theorem stream_step1 (n d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg (streamPreludeSt1 n) d =
      some (streamPreludeSt2 n) :=
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  stepWithDraw?_loadConst youngAgeStreamProg_code_1 (by simp) (by omega)

private theorem stream_step2 (n d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg (streamPreludeSt2 n) d =
      some (streamPreludeSt3 n) := by
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have h2 := stepWithDraw?_loadInd (wordBound := youngAgeWordBound n)
    (P := youngAgeStreamProg) (st := streamPreludeSt2 n) (draw := d) youngAgeStreamProg_code_2
    (by simp) (by simp [streamPreludeSt2, streamPreludeSt1, Function.update_of_ne]; omega)
    (by simp) (by simp [streamPreludeSt2, streamPreludeSt1, Function.update_of_ne, hlt])
  simpa [streamPreludeSt3, streamPreludeSt2, streamPreludeSt1, Function.update_of_ne] using h2

private theorem stream_step3_lt {n : ℕ} (hn : n < 2) (d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg (streamPreludeSt3 n) d =
      some ⟨⟨20, (streamPreludeSt3 n).core.regs, (streamPreludeSt3 n).core.mem⟩, []⟩ :=
  stepWithDraw?_jumpIfLt_lt youngAgeStreamProg_code_3 (by simp) (by simp)
    (by simp [streamPreludeSt3, streamPreludeSt2, streamPreludeSt1, Function.update_of_ne, hn])
    (by have := thirtyTwo_le_youngAgeWordBound n; omega)

private theorem stream_step3_ge {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg (streamPreludeSt3 n) d =
      some (streamPreludeSt4 n) :=
  stepWithDraw?_jumpIfLt_ge youngAgeStreamProg_code_3 (by simp) (by simp)
    (by simp [streamPreludeSt3, streamPreludeSt2, streamPreludeSt1, Function.update_of_ne]; omega)

private theorem stream_step4 {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg (streamPreludeSt4 n) d =
      some (streamPreludeState n) := by
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have h4 := stepWithDraw?_sub (wordBound := youngAgeWordBound n)
    (P := youngAgeStreamProg) (st := streamPreludeSt4 n) (draw := d) youngAgeStreamProg_code_4
    (by simp) (by simp)
    (by simp [streamPreludeSt4, streamPreludeSt3, streamPreludeSt2, streamPreludeSt1,
      Function.update_of_ne]; omega)
    (by simp) (by simp [streamPreludeSt4, streamPreludeSt3, streamPreludeSt2, streamPreludeSt1,
      Function.update_of_ne]; omega)
  simpa [streamPreludeSt4, streamPreludeSt3, streamPreludeSt2, streamPreludeSt1,
    Function.update_of_ne, streamPreludeState] using h4

private theorem stream_prelude_run_three (n : ℕ) :
    runStepsPMF (youngAgeWordBound n) youngAgeStreamProg 3 (initRandState [n]) =
      PMF.pure (some (streamPreludeSt3 n)) := by
  rw [runStepsPMF_step_det (by simp)
      (by rw [randStepPMF_base youngAgeStreamProg_code_0, stream_step0]),
    runStepsPMF_step_det (by simp [streamPreludeSt1])
      (by rw [randStepPMF_base youngAgeStreamProg_code_1, stream_step1]),
    runStepsPMF_step_det (by simp [streamPreludeSt2])
      (by rw [randStepPMF_base youngAgeStreamProg_code_2, stream_step2]),
    runStepsPMF_zero]

/-- Unfolding identity at `n < 2` (4 steps to halt) for `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_prelude_le_one {n : ℕ} (hn : n < 2) :
    runStepsPMF (youngAgeWordBound n) youngAgeStreamProg 4 (initRandState [n]) =
      PMF.pure (some ⟨⟨20, Function.update (Function.update
        (Function.update (initRandState [n]).core.regs 6 1) 7 2) 0 n,
        (initRandState [n]).core.mem⟩, []⟩) := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, runStepsPMF_add, stream_prelude_run_three, PMF.pure_bind]
  dsimp only
  rw [runStepsPMF_step_det (by simp [streamPreludeSt3])
      (by rw [randStepPMF_base youngAgeStreamProg_code_3, stream_step3_lt hn]),
    runStepsPMF_zero]
  rfl

private theorem youngAgeStreamProg_prelude_ge_two {n : ℕ} (hn : 2 ≤ n) :
    runStepsPMF (youngAgeWordBound n) youngAgeStreamProg 5 (initRandState [n]) =
      PMF.pure (some (streamPreludeState n)) := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, runStepsPMF_add, stream_prelude_run_three, PMF.pure_bind]
  dsimp only
  rw [runStepsPMF_step_det (by simp [streamPreludeSt3])
      (by rw [randStepPMF_base youngAgeStreamProg_code_3, stream_step3_ge hn]),
    runStepsPMF_step_det (by simp [streamPreludeSt4])
      (by rw [randStepPMF_base youngAgeStreamProg_code_4, stream_step4 hn]),
    runStepsPMF_zero]

private theorem stream_step5_lt {n m : ℕ} (hm : m < n - 1) {st : WordRAMRandState}
    (hpc : st.core.pc = 5) (hr1 : st.core.regs 1 = n - 1) (hr2 : st.core.regs 2 = m) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st 0 =
      some { st with core := { st.core with pc := 7 } } :=
  have _hW := thirtyTwo_le_youngAgeWordBound n
  stepWithDraw?_jumpIfLt_lt (by rw [hpc]; exact youngAgeStreamProg_code_5)
    (by simp) (by simp) (by rw [hr1, hr2]; exact hm) (by omega)

private theorem stream_step7 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 7) (hr2 : st.core.regs 2 = m) (hr7 : st.core.regs 7 = 2)
    (hm2 : m + 2 < youngAgeWordBound n) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st 0 =
      some { st with
        core := { st.core with pc := 8, regs := Function.update st.core.regs 3 (m + 2) } } := by
  rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0)
    (by rw [hpc]; exact youngAgeStreamProg_code_7) (by simp) (by simp) (by simp)
    (by rw [hr2, hr7]; exact hm2)]
  simp [hr2, hr7, hpc]

private theorem stream_step8 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 8) (hr3 : st.core.regs 3 = m + 2)
    (hm2 : m + 2 < youngAgeWordBound n) :
    randStepPMF (youngAgeWordBound n) youngAgeStreamProg st =
      (unifFinPMF (m + 2) (by omega)).map (fun u ↦ some
        { st with
          core := { st.core with pc := 9, regs := Function.update st.core.regs 4 u.val } }) := by
  simpa [hpc] using randStepPMF_sampleUnif_pos_val
    (by rw [hpc]; exact youngAgeStreamProg_code_8) (by simp) (by simp) hr3 (by omega) hm2.le

private theorem stream_step9 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 9) (hr2 : st.core.regs 2 = m) (hr6 : st.core.regs 6 = 1)
    (hm1 : m + 1 < youngAgeWordBound n) :
    stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st 0 =
      some { st with
        core := { st.core with pc := 10, regs := Function.update st.core.regs 3 (m + 1) } } := by
  rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0)
    (by rw [hpc]; exact youngAgeStreamProg_code_9) (by simp) (by simp) (by simp)
    (by rw [hr2, hr6]; exact hm1)]
  simp [hr2, hr6, hpc]

private theorem stream_step10 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 10) (hr3 : st.core.regs 3 = m + 1)
    (hm1 : m + 1 < youngAgeWordBound n) :
    randStepPMF (youngAgeWordBound n) youngAgeStreamProg st =
      (unifFinPMF (m + 1) (by omega)).map (fun r ↦ some
        { st with
          core := { st.core with pc := 11, regs := Function.update st.core.regs 5 r.val } }) := by
  simpa [hpc] using randStepPMF_sampleUnif_pos_val
    (by rw [hpc]; exact youngAgeStreamProg_code_10) (by simp) (by simp) hr3 (by omega) hm1.le

private theorem stream_to16_PMF {n m : ℕ} {st11 : WordRAMRandState}
    (hpc11 : st11.core.pc = 11) (u : Fin (m + 2)) (r : Fin (m + 1))
    (hr4 : st11.core.regs 4 = u.val) (hr5 : st11.core.regs 5 = r.val) (hr6 : st11.core.regs 6 = 1)
    (hm2 : m + 2 < youngAgeWordBound n) :
    runStepsPMF (youngAgeWordBound n) youngAgeStreamProg 3 st11 =
      PMF.pure (some
        { st11 with
          core := { st11.core with
            pc := 16
            regs := Function.update st11.core.regs 4 (youngAgeRawStep u.val r.val) } }) := by
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  have hu : u.val < youngAgeWordBound n := lt_trans u.isLt hm2
  have hr : r.val + 1 < youngAgeWordBound n := by omega
  by_cases hlt_ru : r.val < u.val
  · rw [youngAgeRawStep_lt hlt_ru]
    let st14 : WordRAMRandState := { st11 with core := { st11.core with pc := 14 } }
    let st15 : WordRAMRandState :=
      { st14 with
        core := { st14.core with pc := 15, regs := Function.update st11.core.regs 4 u.val } }
    have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st11 0 = some st14 :=
      stepWithDraw?_jumpIfLt_lt (by rw [hpc11]; exact youngAgeStreamProg_code_11)
        (by simp) (by simp) (by rw [hr4, hr5]; exact hlt_ru) (by omega)
    have hs14 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st14 0 = some st15 := by
      simpa [st14, st15, hr4] using stepWithDraw?_move (st := st14) youngAgeStreamProg_code_14
        (by simp) (by simp) (by simpa [st14, hr4] using hu)
    have hs15 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st15 0 =
        some { st11 with
          core := { st11.core with
            pc := 16, regs := Function.update st11.core.regs 4 u.val } } := by
      have h := stepWithDraw?_move (wordBound := youngAgeWordBound n) (draw := 0) (st := st15)
        youngAgeStreamProg_code_15 (by simp) (by simp) (by simpa [st15] using hu)
      have hupd : Function.update (Function.update st11.core.regs 4 u.val) 4 u.val =
          Function.update st11.core.regs 4 u.val := by
        ext a; by_cases ha : a = 4 <;> simp [ha]
      simpa [st15, st14, hupd] using h
    rw [runStepsPMF_step_det (by simp [hpc11])
        (by rw [randStepPMF_base (by rw [hpc11]; exact youngAgeStreamProg_code_11), hs11]),
      runStepsPMF_step_det (by simp [st14])
        (by rw [randStepPMF_base youngAgeStreamProg_code_14, hs14]),
      runStepsPMF_step_det (by simp [st15])
        (by rw [randStepPMF_base youngAgeStreamProg_code_15, hs15]),
      runStepsPMF_zero]
  · rw [youngAgeRawStep_ge hlt_ru]
    let st12 : WordRAMRandState := { st11 with core := { st11.core with pc := 12 } }
    let st13 : WordRAMRandState :=
      { st12 with
        core := { st12.core with pc := 13, regs := Function.update st11.core.regs 4 (r.val + 1) } }
    have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st11 0 = some st12 := by
      rw [stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := 0)
        (by rw [hpc11]; exact youngAgeStreamProg_code_11)
        (by simp) (by simp) (by rw [hr4, hr5]; exact hlt_ru)]
      simp [st12, hpc11]
    have hs12 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st12 0 = some st13 := by
      simpa [st12, st13, hr5, hr6] using
        stepWithDraw?_add (st := st12) youngAgeStreamProg_code_12
          (by simp) (by simp) (by simp) (by simpa [st12, hr5, hr6] using hr)
    have hs13 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st13 0 =
        some { st11 with
          core := { st11.core with
            pc := 16
            regs := Function.update st11.core.regs 4 (r.val + 1) } } := by
      simpa [st13, st12] using stepWithDraw?_jump (st := st13) youngAgeStreamProg_code_13 (by omega)
    rw [runStepsPMF_step_det (by simp [hpc11])
        (by rw [randStepPMF_base (by rw [hpc11]; exact youngAgeStreamProg_code_11), hs11]),
      runStepsPMF_step_det (by simp [st12])
        (by rw [randStepPMF_base youngAgeStreamProg_code_12, hs12]),
      runStepsPMF_step_det (by simp [st13])
        (by rw [randStepPMF_base youngAgeStreamProg_code_13, hs13]),
      runStepsPMF_zero]

private theorem youngAgeStreamProg_one_iter {n m : ℕ} (hn : 2 ≤ n) (hm : m < n - 1)
    {st : WordRAMRandState} (hinv : StreamLoopInv n m st) :
    runStepsPMF (youngAgeWordBound n) youngAgeStreamProg 12 st =
      (stepPairPMF m).map (fun s ↦ some (streamLoopStepRaw m st s)) := by
  rcases hinv with ⟨hpc, _, hr1, hr2, hr6, hr7⟩
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have hm2 : m + 2 < youngAgeWordBound n := by omega
  have hm1 : m + 1 < youngAgeWordBound n := by omega
  let st7 : WordRAMRandState := { st with core := { st.core with pc := 7 } }
  let st8 : WordRAMRandState :=
    { st7 with core := { st7.core with pc := 8, regs := Function.update st.core.regs 3 (m + 2) } }
  have hs5 := stream_step5_lt hm hpc hr1 hr2
  have hs7 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st7 0 = some st8 :=
    stream_step7 rfl hr2 hr7 hm2
  have hs8 := stream_step8 (st := st8) rfl (by simp [st8]) hm2
  rw [runStepsPMF_step_det (by simp [hpc])
      (by rw [randStepPMF_base (by rw [hpc]; exact youngAgeStreamProg_code_5), hs5]),
    runStepsPMF_step_det (by simp)
      (by rw [randStepPMF_base youngAgeStreamProg_code_7, hs7]),
    runStepsPMF_succ_of_not_isHalted (by simp [st8]), hs8, PMF.bind_map]
  have hcont : ∀ u : Fin (m + 2),
      runStepsPMF (youngAgeWordBound n) youngAgeStreamProg 9
        { st8 with
          core := { st8.core with pc := 9, regs := Function.update st8.core.regs 4 u.val } } =
      (unifFinPMF (m + 1) (by omega)).map (fun r ↦ some (streamLoopStepRaw m st (u, r))) := by
    intro u
    let st9 : WordRAMRandState :=
      { st8 with core := { st8.core with pc := 9, regs := Function.update st8.core.regs 4 u.val } }
    let st10 : WordRAMRandState :=
      { st9 with
        core := { st9.core with pc := 10, regs := Function.update st9.core.regs 3 (m + 1) } }
    have hs9 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st9 0 = some st10 :=
      stream_step9 rfl (by simp [st9, st8, Function.update_of_ne, hr2])
        (by simp [st9, st8, Function.update_of_ne, hr6]) hm1
    have hs10 := stream_step10 (st := st10) rfl (by simp [st10]) hm1
    rw [runStepsPMF_step_det (by simp)
        (by rw [randStepPMF_base youngAgeStreamProg_code_9, hs9]),
      runStepsPMF_succ_of_not_isHalted (by simp [st10]), hs10, PMF.bind_map]
    congr 1; funext r
    dsimp only [Function.comp_apply]
    let st11 : WordRAMRandState :=
      { st10 with
        core := { st10.core with pc := 11, regs := Function.update st10.core.regs 5 r.val } }
    have hr4_11 : st11.core.regs 4 = u.val := by simp [st11, st10, st9, Function.update_of_ne]
    have hr5_11 : st11.core.regs 5 = r.val := by simp [st11]
    have hr6_11 : st11.core.regs 6 = 1 := by
      simp [st11, st10, st9, st8, Function.update_of_ne, hr6]
    have hr2_11 : st11.core.regs 2 = m := by
      simp [st11, st10, st9, st8, Function.update_of_ne, hr2]
    have hr7_11 : st11.core.regs 7 = 2 := by
      simp [st11, st10, st9, st8, Function.update_of_ne, hr7]
    have hto16 := stream_to16_PMF (st11 := st11) rfl u r hr4_11 hr5_11 hr6_11 hm2
    rw [show (7 : ℕ) = 3 + 4 by rfl, runStepsPMF_add, hto16, PMF.pure_bind]
    dsimp only
    have hy_lt : youngAgeRawStep u.val r.val < youngAgeWordBound n := by
      rw [youngAgeRawStep_def]; split_ifs <;> omega
    let st16 : WordRAMRandState :=
      { st11 with
        core := { st11.core with
          pc := 16
          regs := Function.update st11.core.regs 4 (youngAgeRawStep u.val r.val) } }
    have hr2_16 : st16.core.regs 2 = m := by simp [st16, Function.update_of_ne, hr2_11]
    have hr4_16 : st16.core.regs 4 = youngAgeRawStep u.val r.val := by simp [st16]
    have hr6_16 : st16.core.regs 6 = 1 := by simp [st16, Function.update_of_ne, hr6_11]
    have hr7_16 : st16.core.regs 7 = 2 := by simp [st16, Function.update_of_ne, hr7_11]
    let st17 : WordRAMRandState :=
      { st16 with
        core := { st16.core with pc := 17, regs := Function.update st16.core.regs 3 (m + 2) } }
    have hr3_17 : st17.core.regs 3 = m + 2 := by simp [st17]
    have hr4_17 : st17.core.regs 4 = youngAgeRawStep u.val r.val := by
      simp [st17, Function.update_of_ne, hr4_16]
    have hr2_17 : st17.core.regs 2 = m := by simp [st17, Function.update_of_ne, hr2_16]
    have hr6_17 : st17.core.regs 6 = 1 := by simp [st17, Function.update_of_ne, hr6_16]
    let st18 : WordRAMRandState :=
      { st17 with
        core := { st17.core with pc := 18 }
        stream := st17.stream ++ [(m + 2, youngAgeRawStep u.val r.val)] }
    let st19 : WordRAMRandState :=
      { st18 with
        core := { st18.core with pc := 19, regs := Function.update st18.core.regs 2 (m + 1) } }
    have hs16 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st16 0 = some st17 := by
      have h := stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0) (st := st16)
        youngAgeStreamProg_code_16 (by simp) (by simp) (by simp)
        (by rw [hr2_16, hr7_16]; exact hm2)
      rw [hr2_16, hr7_16] at h
      exact h
    have hs17 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st17 0 = some st18 := by
      have h := stepWithDraw?_emitPair_pos (wordBound := youngAgeWordBound n) (draw := 0)
        (st := st17) youngAgeStreamProg_code_17
        ⟨by simp, by simp, by rw [hr3_17]; exact hm2, by rw [hr4_17]; exact hy_lt⟩
      rw [hr3_17, hr4_17] at h
      exact h
    have hs18 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st18 0 = some st19 := by
      have h := stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0) (st := st18)
        youngAgeStreamProg_code_18 (by simp) (by simp) (by simp)
        (by dsimp only [st18]; rw [hr2_17, hr6_17]; exact hm1)
      dsimp only [st18] at h
      rw [hr2_17, hr6_17] at h
      exact h
    have hs19 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st19 0 =
        some { st19 with core := { st19.core with pc := 5 } } :=
      stepWithDraw?_jump (st := st19) youngAgeStreamProg_code_19 (by omega)
    rw [runStepsPMF_step_det (by simp)
        (by rw [randStepPMF_base youngAgeStreamProg_code_16, hs16]),
      runStepsPMF_step_det (by simp [st17])
        (by rw [randStepPMF_emitPair youngAgeStreamProg_code_17, hs17]),
      runStepsPMF_step_det (by simp [st18])
        (by rw [randStepPMF_base youngAgeStreamProg_code_18, hs18]),
      runStepsPMF_step_det (by simp [st19])
        (by rw [randStepPMF_base youngAgeStreamProg_code_19, hs19]),
      runStepsPMF_zero]
    congr 2
    refine WordRAMRandState.ext (PaperLib.Computability.WordRAM.State.ext rfl ?_ rfl) ?_
    · funext a
      rcases (by omega :
          a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5)) with
        rfl | rfl | rfl | rfl | ⟨ha2, ha3, ha4, ha5⟩
      · simp [streamLoopStepRaw, st19, st18, st17, st16, st11, st10, st9, st8]
      · simp [streamLoopStepRaw, st19, st18, st17, st16, st11, st10, st9, st8,
          Function.update_of_ne]
      · simp [streamLoopStepRaw, st19, st18, st17, st16, st11, st10, st9, st8,
          Function.update_of_ne]
      · simp [streamLoopStepRaw, st19, st18, st17, st16, st11, st10, st9, st8,
          Function.update_of_ne]
      · simp [streamLoopStepRaw, st19, st18, st17, st16, st11, st10, st9, st8,
          Function.update_of_ne, ha2, ha3, ha4, ha5]
    · simp [streamLoopStepRaw, st19, st18, st17, st16, st11, st10, st9, st8, st7]
  rw [stepPairPMF_def, PMF.map_bind]
  congr 1; funext u
  rw [Function.comp_apply]
  dsimp only
  rw [hcont u, PMF.map_comp]
  rfl

private theorem youngAgeStreamProg_loop_run {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (12 * k) (streamPreludeState n) =
      (piStepPairPMF k).map (fun samples ↦ some (streamIterStateRaw n k samples)) := by
  induction k with
  | zero =>
    simp [piStepPairPMF_zero, streamIterStateRaw, PMF.pure_map]
  | succ k ih =>
    rw [Nat.mul_succ, runStepsPMF_add, ih (by omega), PMF.bind_map]
    simp only [piStepPairPMF_succ, PMF.map_bind]
    congr 1; funext samples
    dsimp only [Function.comp_def]
    rw [youngAgeStreamProg_one_iter hn (by omega) (streamIterStateRaw_inv (n := n) k samples),
      PMF.map_comp]
    congr 1; funext s
    simp [streamIterStateRaw]

/-- Exact `PMF` characterization of `youngAgeStreamProg` at step `youngAgeStreamSteps n` for
`n ≥ 2`. -/
theorem youngAgeStreamProg_full_run {n : ℕ} (hn : 2 ≤ n) :
    runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (youngAgeStreamSteps n)
        (initRandState [n]) =
      (piStepPairPMF (n - 1)).map (fun samples ↦
        let st := streamIterStateRaw n (n - 1) samples
        some { st with core := { st.core with pc := 6 } }) := by
  have hsteps : youngAgeStreamSteps n = 5 + 12 * (n - 1) + 1 := by
    rw [youngAgeStreamSteps_ge hn]; ring
  rw [hsteps, runStepsPMF_add, runStepsPMF_add, youngAgeStreamProg_prelude_ge_two hn,
    PMF.pure_bind]
  dsimp only
  rw [youngAgeStreamProg_loop_run hn (le_refl _), PMF.bind_map]
  congr 1; funext samples
  dsimp only [Function.comp_def]
  have hinv := streamIterStateRaw_inv (n := n) (n - 1) samples
  rcases hinv with ⟨hpc, _, hr1, hr2, _, _⟩
  have hs5 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg
      (streamIterStateRaw n (n - 1) samples) 0 =
      some { streamIterStateRaw n (n - 1) samples with
        core := { (streamIterStateRaw n (n - 1) samples).core with pc := 6 } } := by
    rw [stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := 0)
      (by rw [hpc]; exact youngAgeStreamProg_code_5) (by simp) (by simp) (by rw [hr1, hr2]; omega)]
    simp [hpc]
  rw [runStepsPMF_step_det (by simp [hpc])
      (by rw [randStepPMF_base (by rw [hpc]; exact youngAgeStreamProg_code_5), hs5]),
    runStepsPMF_zero]

/-- Probability-1 exact-time halting of `youngAgeStreamProg`: every outcome in the support of
`runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (youngAgeStreamSteps n) (initRandState [n])`
is a successfully halted state. -/
theorem youngAgeStreamProg_halts_with_prob_one (n : ℕ) :
    ∀ o ∈ (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (youngAgeStreamSteps n)
      (initRandState [n])).support,
      ∃ st, o = some st ∧ youngAgeStreamProg.IsHalted st := by
  intro o ho
  by_cases hn : n < 2
  · rw [youngAgeStreamSteps_lt hn, youngAgeStreamProg_prelude_le_one hn] at ho
    simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact ⟨_, rfl, by simp⟩
  · rw [youngAgeStreamProg_full_run (by omega)] at ho
    simp only [PMF.support_map, Set.mem_image] at ho
    rcases ho with ⟨samples, _, rfl⟩
    exact ⟨_, rfl, by simp⟩

/-- For `n ≥ 2`, `youngAgeStreamProg` never halts strictly before `youngAgeStreamSteps n` steps
(non-halting runtime lower bound). -/
theorem youngAgeStreamProg_not_halted_before {n t : ℕ} (hn : 2 ≤ n)
    (ht : t < youngAgeStreamSteps n) :
    ∀ o ∈ (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg t (initRandState [n])).support,
      ∀ st, o = some st → ¬ youngAgeStreamProg.IsHalted st := by
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have hsteps : youngAgeStreamSteps n = 5 + 12 * (n - 1) + 1 := by
    rw [youngAgeStreamSteps_ge hn]; ring
  intro o ho st host
  subst host
  by_cases ht5 : t < 5
  · have hpc : st.core.pc = t := by
      rcases t with _ | _ | _ | _ | _ | t
      · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · rw [runStepsPMF_step_det (by simp)
            (by rw [randStepPMF_base youngAgeStreamProg_code_0, stream_step0]),
          runStepsPMF_zero] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · rw [runStepsPMF_step_det (by simp)
            (by rw [randStepPMF_base youngAgeStreamProg_code_0, stream_step0]),
          runStepsPMF_step_det (by simp [streamPreludeSt1])
            (by rw [randStepPMF_base youngAgeStreamProg_code_1, stream_step1]),
          runStepsPMF_zero] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · change some st ∈
          (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg 3
            (initRandState [n])).support at ho
        rw [stream_prelude_run_three] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · change some st ∈
          (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (3 + 1)
            (initRandState [n])).support at ho
        rw [runStepsPMF_add, stream_prelude_run_three, PMF.pure_bind] at ho
        dsimp only at ho
        rw [runStepsPMF_step_det (by simp [streamPreludeSt3])
            (by rw [randStepPMF_base youngAgeStreamProg_code_3, stream_step3_ge hn]),
          runStepsPMF_zero] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]
        simp [streamPreludeSt4]
      · omega
    simp only [youngAgeStreamProg_isHalted_iff]
    omega
  · have hrem : t - 5 ≤ 12 * (n - 1) := by omega
    let q := (t - 5) / 12
    let r := (t - 5) % 12
    have hq_le : q ≤ n - 1 := by omega
    have hr_lt : r < 12 := Nat.mod_lt _ (by omega)
    have ht_eq : t = 5 + 12 * q + r := by omega
    rw [ht_eq, runStepsPMF_add, runStepsPMF_add, youngAgeStreamProg_prelude_ge_two hn,
      PMF.pure_bind] at ho
    dsimp only at ho
    rw [youngAgeStreamProg_loop_run hn hq_le, PMF.bind_map] at ho
    simp only [PMF.support_bind, Set.mem_iUnion] at ho
    rcases ho with ⟨samples, _, ho'⟩
    dsimp only [Function.comp_apply] at ho'
    have hinv := streamIterStateRaw_inv (n := n) q samples
    by_cases hq_eq : q = n - 1
    · have hr0 : r = 0 := by omega
      rw [hr0] at ho'
      simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at ho'
      rw [Option.some.injEq] at ho'
      rw [ho']
      simp [hinv.1]
    · have hq_lt : q < n - 1 := by omega
      rcases hinv with ⟨hpc, _, hr1, hr2, hr6, hr7⟩
      let stq := streamIterStateRaw n q samples
      have hm2 : q + 2 < youngAgeWordBound n := by omega
      have hm1 : q + 1 < youngAgeWordBound n := by omega
      let st7 : WordRAMRandState := { stq with core := { stq.core with pc := 7 } }
      let st8 : WordRAMRandState :=
        { st7 with
          core := { st7.core with pc := 8, regs := Function.update stq.core.regs 3 (q + 2) } }
      have hs5 := stream_step5_lt hq_lt hpc hr1 hr2
      have hs7 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st7 0 = some st8 :=
        stream_step7 rfl hr2 hr7 hm2
      have hs8 := stream_step8 (st := st8) rfl (by simp [st8]) hm2
      have hpc_in : ∀ {r' : ℕ} {st' : WordRAMRandState},
          r' < 12 →
          some st' ∈ (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg r' stq).support →
          st'.core.pc ∈ ({5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) := by
        intro r' st' hr' ho_st
        rcases r' with _ | _ | _ | r''
        · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at ho_st
          rw [Option.some.injEq] at ho_st
          rw [ho_st]
          simp [stq, hpc]
        · rw [runStepsPMF_step_det (by simp [stq, hpc])
              (by rw [randStepPMF_base (by rw [hpc]; exact youngAgeStreamProg_code_5), hs5]),
            runStepsPMF_zero] at ho_st
          simp only [PMF.support_pure, Set.mem_singleton_iff] at ho_st
          rw [Option.some.injEq] at ho_st
          rw [ho_st]
          simp
        · rw [runStepsPMF_step_det (by simp [stq, hpc])
              (by rw [randStepPMF_base (by rw [hpc]; exact youngAgeStreamProg_code_5), hs5]),
            runStepsPMF_step_det (by simp)
              (by rw [randStepPMF_base youngAgeStreamProg_code_7, hs7]),
            runStepsPMF_zero] at ho_st
          simp only [PMF.support_pure, Set.mem_singleton_iff] at ho_st
          rw [Option.some.injEq] at ho_st
          rw [ho_st]
          simp [st8]
        · rw [runStepsPMF_step_det (by simp [stq, hpc])
              (by rw [randStepPMF_base (by rw [hpc]; exact youngAgeStreamProg_code_5), hs5]),
            runStepsPMF_step_det (by simp)
              (by rw [randStepPMF_base youngAgeStreamProg_code_7, hs7]),
            runStepsPMF_succ_of_not_isHalted (by simp [st8]), hs8, PMF.bind_map] at ho_st
          simp only [PMF.support_bind, Set.mem_iUnion] at ho_st
          rcases ho_st with ⟨u, _, hu'⟩
          dsimp only [Function.comp_apply] at hu'
          let st9 : WordRAMRandState :=
            { st8 with
              core := { st8.core with pc := 9, regs := Function.update st8.core.regs 4 u.val } }
          let st10 : WordRAMRandState :=
            { st9 with
              core := { st9.core with pc := 10, regs := Function.update st9.core.regs 3 (q + 1) } }
          have hs9 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st9 0 = some st10 :=
            stream_step9 rfl (by simp [st9, st8, stq, Function.update_of_ne, hr2])
              (by simp [st9, st8, stq, Function.update_of_ne, hr6]) hm1
          have hs10 := stream_step10 (st := st10) rfl (by simp [st10]) hm1
          rcases r'' with _ | r''
          · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hu'
            rw [Option.some.injEq] at hu'
            rw [hu']
            simp
          · rw [runStepsPMF_step_det (by simp)
                (by rw [randStepPMF_base (st := st9) youngAgeStreamProg_code_9, hs9])] at hu'
            rcases r'' with _ | r''
            · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hu'
              rw [Option.some.injEq] at hu'
              rw [hu']
              simp [st10]
            · rw [runStepsPMF_succ_of_not_isHalted (by simp [st10]), hs10, PMF.bind_map] at hu'
              simp only [PMF.support_bind, Set.mem_iUnion] at hu'
              rcases hu' with ⟨v, _, hv'⟩
              dsimp only [Function.comp_apply] at hv'
              let st11 : WordRAMRandState :=
                { st10 with
                  core := { st10.core with
                    pc := 11, regs := Function.update st10.core.regs 5 v.val } }
              have hr4_11 : st11.core.regs 4 = u.val := by
                simp [st11, st10, st9, Function.update_of_ne]
              have hr5_11 : st11.core.regs 5 = v.val := by simp [st11]
              have hr6_11 : st11.core.regs 6 = 1 := by
                simp [st11, st10, st9, st8, stq, Function.update_of_ne, hr6]
              have hr2_11 : st11.core.regs 2 = q := by
                simp [st11, st10, st9, st8, stq, Function.update_of_ne, hr2]
              have hr7_11 : st11.core.regs 7 = 2 := by
                simp [st11, st10, st9, st8, stq, Function.update_of_ne, hr7]
              have hto16 := stream_to16_PMF (st11 := st11) rfl u v hr4_11 hr5_11 hr6_11 hm2
              have hy_lt : youngAgeRawStep u.val v.val < youngAgeWordBound n := by
                rw [youngAgeRawStep_def]; split_ifs <;> omega
              let st16 : WordRAMRandState :=
                { st11 with
                  core := { st11.core with
                    pc := 16
                    regs := Function.update st11.core.regs 4 (youngAgeRawStep u.val v.val) } }
              have hr2_16 : st16.core.regs 2 = q := by simp [st16, Function.update_of_ne, hr2_11]
              have hr4_16 : st16.core.regs 4 = youngAgeRawStep u.val v.val := by simp [st16]
              have hr6_16 : st16.core.regs 6 = 1 := by simp [st16, Function.update_of_ne, hr6_11]
              have hr7_16 : st16.core.regs 7 = 2 := by simp [st16, Function.update_of_ne, hr7_11]
              let st17 : WordRAMRandState :=
                { st16 with
                  core := { st16.core with
                    pc := 17, regs := Function.update st16.core.regs 3 (q + 2) } }
              have hs16 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st16 0 =
                  some st17 := by
                have h := stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0)
                  (st := st16) youngAgeStreamProg_code_16 (by simp) (by simp) (by simp)
                  (by rw [hr2_16, hr7_16]; exact hm2)
                rw [hr2_16, hr7_16] at h
                exact h
              have hr3_17 : st17.core.regs 3 = q + 2 := by simp [st17]
              have hr4_17 : st17.core.regs 4 = youngAgeRawStep u.val v.val := by
                simp [st17, Function.update_of_ne, hr4_16]
              have hr2_17 : st17.core.regs 2 = q := by simp [st17, Function.update_of_ne, hr2_16]
              have hr6_17 : st17.core.regs 6 = 1 := by simp [st17, Function.update_of_ne, hr6_16]
              let st18 : WordRAMRandState :=
                { st17 with
                  core := { st17.core with pc := 18 }
                  stream := st17.stream ++ [(q + 2, youngAgeRawStep u.val v.val)] }
              have hs17 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st17 0 =
                  some st18 := by
                have h := stepWithDraw?_emitPair_pos (wordBound := youngAgeWordBound n) (draw := 0)
                  (st := st17) youngAgeStreamProg_code_17
                  ⟨by simp, by simp, by rw [hr3_17]; exact hm2, by rw [hr4_17]; exact hy_lt⟩
                rw [hr3_17, hr4_17] at h
                exact h
              rcases r'' with _ | _ | _ | _ | _ | _ | _ | r''
              · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp
              · by_cases hlt_vu : v.val < u.val
                · have hs11 := stepWithDraw?_jumpIfLt_lt (wordBound := youngAgeWordBound n)
                    (draw := 0) (st := st11) youngAgeStreamProg_code_11 (by simp) (by simp)
                    (by rw [hr4_11, hr5_11]; exact hlt_vu) (by omega)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) youngAgeStreamProg_code_11, hs11]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp
                · have hs11 := stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n)
                    (draw := 0) (st := st11) youngAgeStreamProg_code_11 (by simp) (by simp)
                    (by rw [hr4_11, hr5_11]; exact hlt_vu)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) youngAgeStreamProg_code_11, hs11]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp [st11]
              · by_cases hlt_vu : v.val < u.val
                · have hu_lt : u.val < youngAgeWordBound n := lt_trans u.isLt hm2
                  let st14 : WordRAMRandState := { st11 with core := { st11.core with pc := 14 } }
                  have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st11 0 =
                      some st14 :=
                    stepWithDraw?_jumpIfLt_lt (st := st11) youngAgeStreamProg_code_11
                      (by simp) (by simp) (by rw [hr4_11, hr5_11]; exact hlt_vu) (by omega)
                  have hs14 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st14 0 =
                      some { st14 with
                        core := { st14.core with
                          pc := 15, regs := Function.update st14.core.regs 4 u.val } } :=
                    stepWithDraw?_move (st := st14) youngAgeStreamProg_code_14 (by simp) (by simp)
                      (by simpa [st14, hr4_11] using hu_lt)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) youngAgeStreamProg_code_11, hs11]),
                    runStepsPMF_step_det (by simp [st14])
                      (by rw [randStepPMF_base (st := st14) youngAgeStreamProg_code_14, hs14]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp
                · have hv_lt : v.val + 1 < youngAgeWordBound n := by omega
                  let st12 : WordRAMRandState := { st11 with core := { st11.core with pc := 12 } }
                  have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st11 0 =
                      some st12 := by
                    rw [stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := 0)
                      (st := st11) youngAgeStreamProg_code_11 (by simp) (by simp)
                      (by rw [hr4_11, hr5_11]; exact hlt_vu)]
                  have hs12 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st12 0 =
                      some { st12 with
                        core := { st12.core with
                          pc := 13, regs := Function.update st12.core.regs 4 (v.val + 1) } } := by
                    simpa [st12, hr5_11, hr6_11] using stepWithDraw?_add (st := st12)
                      youngAgeStreamProg_code_12 (by simp) (by simp) (by simp)
                      (by simpa [st12, hr5_11, hr6_11] using hv_lt)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) youngAgeStreamProg_code_11, hs11]),
                    runStepsPMF_step_det (by simp [st12])
                      (by rw [randStepPMF_base (st := st12) youngAgeStreamProg_code_12, hs12]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp
              · change some st' ∈
                  (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (3 + 0) st11).support at hv'
                rw [runStepsPMF_add, hto16, PMF.pure_bind] at hv'
                dsimp only at hv'
                rw [runStepsPMF_zero] at hv'
                simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp
              · change some st' ∈
                  (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (3 + 1) st11).support at hv'
                rw [runStepsPMF_add, hto16, PMF.pure_bind] at hv'
                dsimp only at hv'
                rw [runStepsPMF_step_det (by simp)
                    (by rw [randStepPMF_base (st := st16) youngAgeStreamProg_code_16, hs16]),
                  runStepsPMF_zero] at hv'
                simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp [st17]
              · change some st' ∈
                  (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (3 + 2) st11).support at hv'
                rw [runStepsPMF_add, hto16, PMF.pure_bind] at hv'
                dsimp only at hv'
                rw [runStepsPMF_step_det (by simp)
                    (by rw [randStepPMF_base (st := st16) youngAgeStreamProg_code_16, hs16]),
                  runStepsPMF_step_det (by simp [st17])
                    (by rw [randStepPMF_emitPair (st := st17) youngAgeStreamProg_code_17, hs17]),
                  runStepsPMF_zero] at hv'
                simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp [st18]
              · let st19 : WordRAMRandState :=
                  { st18 with
                    core := { st18.core with
                      pc := 19, regs := Function.update st18.core.regs 2 (q + 1) } }
                have hs18 : stepWithDraw? (youngAgeWordBound n) youngAgeStreamProg st18 0 =
                    some st19 := by
                  have h := stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0)
                    (st := st18) youngAgeStreamProg_code_18 (by simp) (by simp) (by simp)
                    (by dsimp only [st18]; rw [hr2_17, hr6_17]; exact hm1)
                  dsimp only [st18] at h
                  rw [hr2_17, hr6_17] at h
                  exact h
                change some st' ∈
                  (runStepsPMF (youngAgeWordBound n) youngAgeStreamProg (3 + 3) st11).support at hv'
                rw [runStepsPMF_add, hto16, PMF.pure_bind] at hv'
                dsimp only at hv'
                rw [runStepsPMF_step_det (by simp)
                    (by rw [randStepPMF_base (st := st16) youngAgeStreamProg_code_16, hs16]),
                  runStepsPMF_step_det (by simp [st17])
                    (by rw [randStepPMF_emitPair (st := st17) youngAgeStreamProg_code_17, hs17]),
                  runStepsPMF_step_det (by simp [st18])
                    (by rw [randStepPMF_base (st := st18) youngAgeStreamProg_code_18, hs18]),
                  runStepsPMF_zero] at hv'
                simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp [st19]
              · omega
      have hmem := hpc_in hr_lt ho'
      simp only [youngAgeStreamProg_isHalted_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end Papers.arxiv_2610_00614
