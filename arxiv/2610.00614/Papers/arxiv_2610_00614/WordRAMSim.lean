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

public import Papers.arxiv_2610_00614.WordRAM

import Mathlib.Tactic.Ring

/-!
# Bounded-Word RAM Programs and Trace Lemmas for Young-Age Sampling

This module defines the concrete unit-cost bounded-word RAM programs `youngAgeArrayProg` and
`youngAgeStreamProg` and proves their exact step-count, halting, non-early-halting, memory
read/write address, and `PMF` execution semantics for Corollary 3.2 of Gałązka and Wdowicka,
*Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations*
(`arXiv:2610.00614v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_00614

/-- Raw rejection-free arithmetic rule matching `youngAgeStepSample m s` without depending on
`Sampler.lean`. -/
@[expose] def youngAgeRawStep (u r : ℕ) : ℕ := if r < u then u else r + 1

/-- Unfolding identity for `youngAgeRawStep`. -/
theorem youngAgeRawStep_def (u r : ℕ) :
    youngAgeRawStep u r = if r < u then u else r + 1 := rfl

/-- Evaluation of `youngAgeRawStep` when `r < u`. -/
theorem youngAgeRawStep_lt {u r : ℕ} (h : r < u) : youngAgeRawStep u r = u := by
  simp [youngAgeRawStep, h]

/-- Evaluation of `youngAgeRawStep` when `¬ r < u`. -/
theorem youngAgeRawStep_ge {u r : ℕ} (h : ¬ r < u) : youngAgeRawStep u r = r + 1 := by
  simp [youngAgeRawStep, h]

/-- Unit-cost bounded-word RAM program generating the exact young-age parent array
`(K_2, ..., K_n)` in memory cells `0, ..., n - 2` using `8` registers and constant-time uniform
integer sampling. -/
@[expose] def youngAgeArrayProg : WordRAMRandProgram where
  numRegs := 8
  code :=
    [ .base (.loadConst 6 1)
    , .base (.loadConst 7 2)
    , .base (.loadInd 0 0)
    , .base (.jumpIfLt 0 7 19)
    , .base (.sub 1 0 6)
    , .base (.jumpIfLt 2 1 7)
    , .base .halt
    , .base (.add 3 2 7)
    , .sampleUnif 4 3
    , .base (.add 3 2 6)
    , .sampleUnif 5 3
    , .base (.jumpIfLt 5 4 14)
    , .base (.add 4 5 6)
    , .base (.jump 16)
    , .base (.move 4 4)
    , .base (.move 4 4)
    , .base (.storeInd 2 4)
    , .base (.add 2 2 6)
    , .base (.jump 5)
    , .base .halt ]

/-- `youngAgeArrayProg` uses `8` general-purpose registers. -/
@[simp] theorem youngAgeArrayProg_numRegs : youngAgeArrayProg.numRegs = 8 := rfl

/-- Halting characterization of `youngAgeArrayProg`. -/
@[simp] theorem youngAgeArrayProg_isHalted_iff (st : WordRAMRandState) :
    youngAgeArrayProg.IsHalted st ↔ st.core.pc = 6 ∨ st.core.pc = 19 := by
  rw [WordRAMRandProgram.isHalted_iff]
  rcases st with ⟨⟨pc, regs, mem⟩, stream⟩
  dsimp only
  match pc with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 => simp [youngAgeArrayProg]
  | pc + 20 => simp [youngAgeArrayProg]

/-- Unit-cost bounded-word RAM program streaming the exact young-age directed edges
`((2, K_2), ..., (n, K_n))` onto the write-only output stream using `8` registers, zero memory
writes, and constant extra working space. -/
@[expose] def youngAgeStreamProg : WordRAMRandProgram where
  numRegs := 8
  code :=
    [ .base (.loadConst 6 1)
    , .base (.loadConst 7 2)
    , .base (.loadInd 0 0)
    , .base (.jumpIfLt 0 7 20)
    , .base (.sub 1 0 6)
    , .base (.jumpIfLt 2 1 7)
    , .base .halt
    , .base (.add 3 2 7)
    , .sampleUnif 4 3
    , .base (.add 3 2 6)
    , .sampleUnif 5 3
    , .base (.jumpIfLt 5 4 14)
    , .base (.add 4 5 6)
    , .base (.jump 16)
    , .base (.move 4 4)
    , .base (.move 4 4)
    , .base (.add 3 2 7)
    , .emitPair 3 4
    , .base (.add 2 2 6)
    , .base (.jump 5)
    , .base .halt ]

/-- `youngAgeStreamProg` uses `8` general-purpose registers. -/
@[simp] theorem youngAgeStreamProg_numRegs : youngAgeStreamProg.numRegs = 8 := rfl

/-- Halting characterization of `youngAgeStreamProg`. -/
@[simp] theorem youngAgeStreamProg_isHalted_iff (st : WordRAMRandState) :
    youngAgeStreamProg.IsHalted st ↔ st.core.pc = 6 ∨ st.core.pc = 20 := by
  rw [WordRAMRandProgram.isHalted_iff]
  rcases st with ⟨⟨pc, regs, mem⟩, stream⟩
  dsimp only
  match pc with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 => simp [youngAgeStreamProg]
  | pc + 21 => simp [youngAgeStreamProg]

/-- Instruction `0` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_0 :
    youngAgeStreamProg.code[0]? = some (.base (.loadConst 6 1)) := rfl

/-- Instruction `1` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_1 :
    youngAgeStreamProg.code[1]? = some (.base (.loadConst 7 2)) := rfl

/-- Instruction `2` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_2 :
    youngAgeStreamProg.code[2]? = some (.base (.loadInd 0 0)) := rfl

/-- Instruction `3` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_3 :
    youngAgeStreamProg.code[3]? = some (.base (.jumpIfLt 0 7 20)) := rfl

/-- Instruction `4` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_4 :
    youngAgeStreamProg.code[4]? = some (.base (.sub 1 0 6)) := rfl

/-- Instruction `5` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_5 :
    youngAgeStreamProg.code[5]? = some (.base (.jumpIfLt 2 1 7)) := rfl

/-- Instruction `6` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_6 :
    youngAgeStreamProg.code[6]? = some (.base .halt) := rfl

/-- Instruction `7` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_7 :
    youngAgeStreamProg.code[7]? = some (.base (.add 3 2 7)) := rfl

/-- Instruction `8` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_8 :
    youngAgeStreamProg.code[8]? = some (.sampleUnif 4 3) := rfl

/-- Instruction `9` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_9 :
    youngAgeStreamProg.code[9]? = some (.base (.add 3 2 6)) := rfl

/-- Instruction `10` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_10 :
    youngAgeStreamProg.code[10]? = some (.sampleUnif 5 3) := rfl

/-- Instruction `11` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_11 :
    youngAgeStreamProg.code[11]? = some (.base (.jumpIfLt 5 4 14)) := rfl

/-- Instruction `12` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_12 :
    youngAgeStreamProg.code[12]? = some (.base (.add 4 5 6)) := rfl

/-- Instruction `13` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_13 :
    youngAgeStreamProg.code[13]? = some (.base (.jump 16)) := rfl

/-- Instruction `14` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_14 :
    youngAgeStreamProg.code[14]? = some (.base (.move 4 4)) := rfl

/-- Instruction `15` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_15 :
    youngAgeStreamProg.code[15]? = some (.base (.move 4 4)) := rfl

/-- Instruction `16` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_16 :
    youngAgeStreamProg.code[16]? = some (.base (.add 3 2 7)) := rfl

/-- Instruction `17` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_17 :
    youngAgeStreamProg.code[17]? = some (.emitPair 3 4) := rfl

/-- Instruction `18` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_18 :
    youngAgeStreamProg.code[18]? = some (.base (.add 2 2 6)) := rfl

/-- Instruction `19` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_19 :
    youngAgeStreamProg.code[19]? = some (.base (.jump 5)) := rfl

/-- Instruction `20` of `youngAgeStreamProg`. -/
theorem youngAgeStreamProg_code_20 :
    youngAgeStreamProg.code[20]? = some (.base .halt) := rfl

/-- Exact unit-cost step count of `youngAgeArrayProg` on size `n`. -/
@[expose] def youngAgeArraySteps (n : ℕ) : ℕ := if n < 2 then 4 else 11 * (n - 1) + 6

/-- `youngAgeArraySteps n = 4` when `n < 2`. -/
theorem youngAgeArraySteps_lt {n : ℕ} (hn : n < 2) : youngAgeArraySteps n = 4 := by
  simp [youngAgeArraySteps, hn]

/-- `youngAgeArraySteps n = 11 * (n - 1) + 6` when `2 ≤ n`. -/
theorem youngAgeArraySteps_ge {n : ℕ} (hn : 2 ≤ n) :
    youngAgeArraySteps n = 11 * (n - 1) + 6 := by
  simp [youngAgeArraySteps, show ¬ n < 2 by omega]

/-- Exact working-space word count (registers + accessed memory cells) of `youngAgeArrayProg` on
size `n`. -/
@[expose] def youngAgeArraySpace (n : ℕ) : ℕ :=
  if n < 2 then youngAgeArrayProg.numRegs + 1 else youngAgeArrayProg.numRegs + (n - 1)

/-- `youngAgeArraySpace n = 9` when `n < 2`. -/
theorem youngAgeArraySpace_lt {n : ℕ} (hn : n < 2) : youngAgeArraySpace n = 9 := by
  simp [youngAgeArraySpace, youngAgeArrayProg, hn]

/-- `youngAgeArraySpace n = 8 + (n - 1)` when `2 ≤ n`. -/
theorem youngAgeArraySpace_ge {n : ℕ} (hn : 2 ≤ n) :
    youngAgeArraySpace n = 8 + (n - 1) := by
  simp [youngAgeArraySpace, youngAgeArrayProg, show ¬ n < 2 by omega]

/-- Exact unit-cost step count of `youngAgeStreamProg` on size `n`. -/
@[expose] def youngAgeStreamSteps (n : ℕ) : ℕ := if n < 2 then 4 else 12 * (n - 1) + 6

/-- `youngAgeStreamSteps n = 4` when `n < 2`. -/
theorem youngAgeStreamSteps_lt {n : ℕ} (hn : n < 2) : youngAgeStreamSteps n = 4 := by
  simp [youngAgeStreamSteps, hn]

/-- `youngAgeStreamSteps n = 12 * (n - 1) + 6` when `2 ≤ n`. -/
theorem youngAgeStreamSteps_ge {n : ℕ} (hn : 2 ≤ n) :
    youngAgeStreamSteps n = 12 * (n - 1) + 6 := by
  simp [youngAgeStreamSteps, show ¬ n < 2 by omega]

/-- Constant upper bound on the extra working-space words (registers + read input cell) used by
`youngAgeStreamProg` on size `n`. -/
@[expose] def youngAgeStreamWorkingSpace (_n : ℕ) : ℕ := youngAgeStreamProg.numRegs + 1

/-- Unfolding identity for `youngAgeStreamWorkingSpace`. -/
theorem youngAgeStreamWorkingSpace_def (n : ℕ) : youngAgeStreamWorkingSpace n = 9 := by
  simp [youngAgeStreamWorkingSpace, youngAgeStreamProg]

private theorem youngAgeStreamProg_no_store :
    ∀ a v, WordRAMRandInstr.base (.storeInd a v) ∉ youngAgeStreamProg.code := by
  intro a v hmem
  simp only [youngAgeStreamProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h <;>
    cases h

/-- `youngAgeStreamProg` writes zero memory addresses on every trace and step budget. -/
theorem youngAgeStreamProg_writtenAddresses_eq_empty (W : ℕ) (draws : ℕ → ℕ) (t : ℕ)
    (st : WordRAMRandState) :
    randWriteAddresses W youngAgeStreamProg draws t st = ∅ :=
  randWriteAddresses_eq_empty_of_no_store youngAgeStreamProg_no_store draws t st

private theorem stepWithDraw?_base_pc_ge_three {W d : ℕ} {P : WordRAMRandProgram}
    {st st' : WordRAMRandState} {i : PaperLib.Computability.WordRAM.Instr}
    (hcode : P.code[st.core.pc]? = some (.base i))
    (hstep : stepWithDraw? W P st d = some st') (hpc : 3 ≤ st.core.pc)
    (hj : ∀ tgt, i = .jump tgt → 3 ≤ tgt)
    (hjz : ∀ c tgt, i = .jumpIfZero c tgt → 3 ≤ tgt)
    (hjlt : ∀ r1 r2 tgt, i = .jumpIfLt r1 r2 tgt → 3 ≤ tgt) :
    3 ≤ st'.core.pc := by
  rw [stepWithDraw?_base hcode, Option.map_eq_some_iff] at hstep
  rcases hstep with ⟨c, hc, rfl⟩
  simp only [PaperLib.Computability.WordRAM.step?,
    WordRAMRandProgram.toWordRAM_code_getElem?_base hcode] at hc
  cases i with
  | jump tgt =>
    dsimp only at hc
    split_ifs at hc
    cases hc; exact hj tgt rfl
  | jumpIfZero cond tgt =>
    dsimp only at hc
    split_ifs at hc
    · cases hc; exact hjz cond tgt rfl
    · cases hc; dsimp only; omega
  | jumpIfLt r1 r2 tgt =>
    dsimp only at hc
    split_ifs at hc
    · cases hc; exact hjlt r1 r2 tgt rfl
    · cases hc; dsimp only; omega
  | halt =>
    cases hc; exact hpc
  | storeInd a v =>
    dsimp only at hc
    split_ifs at hc
    cases hc; dsimp only; omega
  | loadConst _ _ | move _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | div _ _ _ | mod _ _ _
  | bitAnd _ _ _ | bitOr _ _ _ | bitXor _ _ _ | shl _ _ _ | shr _ _ _ | loadInd _ _ =>
    dsimp only [PaperLib.Computability.WordRAM.putReg] at hc
    repeat split_ifs at hc
    cases hc; dsimp only; omega

private theorem youngAgeStreamProg_read_step_of_ge_three {st : WordRAMRandState}
    (hpc : 3 ≤ st.core.pc) :
    stepRandReadAddr? youngAgeStreamProg st = none ∧
      ∀ W d st', stepWithDraw? W youngAgeStreamProg st d = some st' → 3 ≤ st'.core.pc := by
  constructor
  · apply stepRandReadAddr?_ne_loadInd
    intro dst addrReg hload
    rcases st with ⟨⟨pc, regs, mem⟩, stream⟩
    dsimp only at hpc hload
    match pc, hpc with
    | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
    | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => cases hload
    | pc + 21, _ =>
      have hnone : youngAgeStreamProg.code[pc + 21]? = none := by simp [youngAgeStreamProg]
      rw [hnone] at hload
      cases hload
  · intro W d st' hstep
    rcases st with ⟨⟨pc, regs, mem⟩, stream⟩
    dsimp only at hpc
    match pc with
    | 3 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_3 hstep (by omega)
        (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ tgt h; cases h; omega)
    | 4 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_4 hstep (by omega)
        (by intro _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
    | 5 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_5 hstep (by omega)
        (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ tgt h; cases h; omega)
    | 6 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_6 hstep (by omega)
        (by intro _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
    | 7 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_7 hstep (by omega)
        (by intro _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
    | 9 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_9 hstep (by omega)
        (by intro _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
    | 11 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_11 hstep
        (by omega) (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ tgt h; cases h; omega)
    | 12 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_12 hstep
        (by omega) (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 13 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_13 hstep
        (by omega) (by intro tgt h; cases h; omega) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 14 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_14 hstep
        (by omega) (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 15 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_15 hstep
        (by omega) (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 16 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_16 hstep
        (by omega) (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 18 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_18 hstep
        (by omega) (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 19 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_19 hstep
        (by omega) (by intro tgt h; cases h; omega) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 20 =>
      exact stepWithDraw?_base_pc_ge_three youngAgeStreamProg_code_20 hstep
        (by omega) (by intro _ h; cases h) (by intro _ _ h; cases h)
        (by intro _ _ _ h; cases h)
    | 8 =>
      by_cases hcond : 3 < youngAgeStreamProg.numRegs ∧ 4 < youngAgeStreamProg.numRegs ∧
          0 < regs 3 ∧ regs 3 ≤ W ∧ d < regs 3
      · rw [stepWithDraw?_sampleUnif_pos youngAgeStreamProg_code_8 hcond] at hstep
        cases hstep; dsimp only; omega
      · rw [stepWithDraw?_sampleUnif_neg youngAgeStreamProg_code_8 hcond] at hstep
        cases hstep
    | 10 =>
      by_cases hcond : 3 < youngAgeStreamProg.numRegs ∧ 5 < youngAgeStreamProg.numRegs ∧
          0 < regs 3 ∧ regs 3 ≤ W ∧ d < regs 3
      · rw [stepWithDraw?_sampleUnif_pos youngAgeStreamProg_code_10 hcond] at hstep
        cases hstep; dsimp only; omega
      · rw [stepWithDraw?_sampleUnif_neg youngAgeStreamProg_code_10 hcond] at hstep
        cases hstep
    | 17 =>
      by_cases hcond : 3 < youngAgeStreamProg.numRegs ∧ 4 < youngAgeStreamProg.numRegs ∧
          regs 3 < W ∧ regs 4 < W
      · rw [stepWithDraw?_emitPair_pos youngAgeStreamProg_code_17 hcond] at hstep
        cases hstep; dsimp only; omega
      · rw [stepWithDraw?_emitPair_neg youngAgeStreamProg_code_17 hcond] at hstep
        cases hstep
    | 0 | 1 | 2 => omega
    | pc + 21 =>
      have hnone : youngAgeStreamProg.code[pc + 21]? = none := by simp [youngAgeStreamProg]
      rw [stepWithDraw?_none hnone] at hstep
      cases hstep

private theorem youngAgeStreamProg_read_empty_of_ge_three (W : ℕ) {st : WordRAMRandState}
    (hpc : 3 ≤ st.core.pc) (draws : ℕ → ℕ) (t : ℕ) :
    randReadAddresses W youngAgeStreamProg draws t st = ∅ := by
  induction t generalizing draws st with
  | zero => exact randReadAddresses_zero W youngAgeStreamProg draws st
  | succ t ih =>
    rw [randReadAddresses_succ]
    split_ifs
    · rfl
    · obtain ⟨hr, hs⟩ := youngAgeStreamProg_read_step_of_ge_three hpc
      rw [hr]
      cases hstep : stepWithDraw? W youngAgeStreamProg st (draws 0) with
      | none => simp
      | some st' => simp [ih (hs W (draws 0) st' hstep)]

/-- `youngAgeStreamProg` only ever reads memory address `0` (the input size `n`), regardless of
word bound, step budget, or random draws. -/
theorem youngAgeStreamProg_readAddresses_subset (W : ℕ) (draws : ℕ → ℕ) (t : ℕ) (n : ℕ) :
    randReadAddresses W youngAgeStreamProg draws t (initRandState [n]) ⊆ {0} := by
  rcases t with _ | t
  · simp [randReadAddresses_zero]
  · have hnh0 : ¬ youngAgeStreamProg.IsHalted (initRandState [n]) := by simp
    have hcode0 : youngAgeStreamProg.code[(initRandState [n]).core.pc]? =
        some (.base (.loadConst 6 1)) := by
      rw [initRandState_pc]; exact youngAgeStreamProg_code_0
    have hr0 : stepRandReadAddr? youngAgeStreamProg (initRandState [n]) = none :=
      stepRandReadAddr?_ne_loadInd fun _ _ h ↦ by rw [hcode0] at h; cases h
    rw [randReadAddresses_succ]
    simp only [hnh0, ↓reduceIte, hr0, Finset.empty_union]
    cases h0 : stepWithDraw? W youngAgeStreamProg (initRandState [n]) (draws 0) with
    | none => simp
    | some st1 =>
      have hpc1 : st1.core.pc = 1 ∧ st1.core.regs 0 = 0 := by
        rw [stepWithDraw?_base hcode0, Option.map_eq_some_iff] at h0
        rcases h0 with ⟨c, hc, rfl⟩
        simp only [PaperLib.Computability.WordRAM.step?, PaperLib.Computability.WordRAM.putReg,
          WordRAMRandProgram.toWordRAM_code_getElem?_base hcode0] at hc
        split_ifs at hc
        cases hc
        simp [Function.update_of_ne]
      have hnh1 : ¬ youngAgeStreamProg.IsHalted st1 := by simp [hpc1.1]
      have hcode1 : youngAgeStreamProg.code[st1.core.pc]? =
          some (.base (.loadConst 7 2)) := by
        rw [hpc1.1]; exact youngAgeStreamProg_code_1
      have hr1 : stepRandReadAddr? youngAgeStreamProg st1 = none :=
        stepRandReadAddr?_ne_loadInd fun _ _ h ↦ by rw [hcode1] at h; cases h
      rcases t with _ | t
      · simp [randReadAddresses_zero]
      · dsimp only
        rw [randReadAddresses_succ]
        simp only [hnh1, ↓reduceIte, hr1, Finset.empty_union]
        cases h1 : stepWithDraw? W youngAgeStreamProg st1 (draws 1) with
        | none => simp
        | some st2 =>
          have hpc2 : st2.core.pc = 2 ∧ st2.core.regs 0 = 0 := by
            rw [stepWithDraw?_base hcode1, Option.map_eq_some_iff] at h1
            rcases h1 with ⟨c, hc, rfl⟩
            simp only [PaperLib.Computability.WordRAM.step?, PaperLib.Computability.WordRAM.putReg,
              WordRAMRandProgram.toWordRAM_code_getElem?_base hcode1] at hc
            split_ifs at hc
            cases hc
            simp [Function.update_of_ne, hpc1.1, hpc1.2]
          have hnh2 : ¬ youngAgeStreamProg.IsHalted st2 := by simp [hpc2.1]
          have hcode2 : youngAgeStreamProg.code[st2.core.pc]? =
              some (.base (.loadInd 0 0)) := by
            rw [hpc2.1]; exact youngAgeStreamProg_code_2
          have hr2 : stepRandReadAddr? youngAgeStreamProg st2 = some 0 := by
            rw [stepRandReadAddr?_loadInd hcode2, hpc2.2]
          rcases t with _ | t
          · simp [randReadAddresses_zero]
          · dsimp only
            rw [randReadAddresses_succ]
            simp only [hnh2, ↓reduceIte, hr2]
            cases h2 : stepWithDraw? W youngAgeStreamProg st2 (draws 2) with
            | none => simp
            | some st3 =>
              have hpc3 : 3 ≤ st3.core.pc := by
                rw [stepWithDraw?_base hcode2, Option.map_eq_some_iff] at h2
                rcases h2 with ⟨c, hc, rfl⟩
                simp only [PaperLib.Computability.WordRAM.step?,
                  PaperLib.Computability.WordRAM.putReg,
                  WordRAMRandProgram.toWordRAM_code_getElem?_base hcode2] at hc
                split_ifs at hc
                cases hc
                simp [hpc2.1]
              dsimp only
              rw [youngAgeStreamProg_read_empty_of_ge_three W hpc3, Finset.union_empty]

/-- Raw single-iteration loop state update for `youngAgeArrayProg`. -/
@[expose] def arrayLoopStepRaw (m : ℕ) (st : WordRAMRandState)
    (s : Fin (m + 2) × Fin (m + 1)) : WordRAMRandState :=
  let y := youngAgeRawStep s.1.val s.2.val
  ⟨⟨5, Function.update (Function.update (Function.update (Function.update st.core.regs
      3 (m + 1)) 4 y) 5 s.2.val) 2 (m + 1),
    Function.update st.core.mem m y⟩, st.stream⟩

/-- Intermediate state `1` of the `youngAgeArrayProg` prelude. -/
@[expose] def arrayPreludeSt1 (n : ℕ) : WordRAMRandState :=
  ⟨⟨1, Function.update (initRandState [n]).core.regs 6 1, (initRandState [n]).core.mem⟩, []⟩

/-- Intermediate state `2` of the `youngAgeArrayProg` prelude. -/
@[expose] def arrayPreludeSt2 (n : ℕ) : WordRAMRandState :=
  ⟨⟨2, Function.update (arrayPreludeSt1 n).core.regs 7 2, (initRandState [n]).core.mem⟩, []⟩

/-- Intermediate state `3` of the `youngAgeArrayProg` prelude. -/
@[expose] def arrayPreludeSt3 (n : ℕ) : WordRAMRandState :=
  ⟨⟨3, Function.update (arrayPreludeSt2 n).core.regs 0 n, (initRandState [n]).core.mem⟩, []⟩

/-- Intermediate state `4` of the `youngAgeArrayProg` prelude (`n ≥ 2`). -/
@[expose] def arrayPreludeSt4 (n : ℕ) : WordRAMRandState :=
  ⟨⟨4, (arrayPreludeSt3 n).core.regs, (arrayPreludeSt3 n).core.mem⟩, []⟩

/-- Program counter of `arrayPreludeSt1 n`. -/
@[simp] theorem arrayPreludeSt1_pc (n : ℕ) : (arrayPreludeSt1 n).core.pc = 1 := rfl
/-- Program counter of `arrayPreludeSt2 n`. -/
@[simp] theorem arrayPreludeSt2_pc (n : ℕ) : (arrayPreludeSt2 n).core.pc = 2 := rfl
/-- Register `0` of `arrayPreludeSt2 n`. -/
@[simp] theorem arrayPreludeSt2_regs_zero (n : ℕ) : (arrayPreludeSt2 n).core.regs 0 = 0 := by
  simp [arrayPreludeSt2, arrayPreludeSt1, Function.update_of_ne]
/-- Program counter of `arrayPreludeSt3 n`. -/
@[simp] theorem arrayPreludeSt3_pc (n : ℕ) : (arrayPreludeSt3 n).core.pc = 3 := rfl
/-- Program counter of `arrayPreludeSt4 n`. -/
@[simp] theorem arrayPreludeSt4_pc (n : ℕ) : (arrayPreludeSt4 n).core.pc = 4 := rfl

/-- Program counter of `arrayLoopStepRaw m st s`. -/
theorem arrayLoopStepRaw_pc (m : ℕ) (st : WordRAMRandState)
    (s : Fin (m + 2) × Fin (m + 1)) :
    (arrayLoopStepRaw m st s).core.pc = 5 := rfl

/-- Register file of `arrayLoopStepRaw m st s`. -/
theorem arrayLoopStepRaw_regs (m : ℕ) (st : WordRAMRandState)
    (s : Fin (m + 2) × Fin (m + 1)) :
    (arrayLoopStepRaw m st s).core.regs =
      Function.update (Function.update (Function.update (Function.update st.core.regs
        3 (m + 1)) 4 (youngAgeRawStep s.1.val s.2.val)) 5 s.2.val) 2 (m + 1) := rfl

/-- Memory of `arrayLoopStepRaw m st s`. -/
theorem arrayLoopStepRaw_mem (m : ℕ) (st : WordRAMRandState)
    (s : Fin (m + 2) × Fin (m + 1)) :
    (arrayLoopStepRaw m st s).core.mem =
      Function.update st.core.mem m (youngAgeRawStep s.1.val s.2.val) := rfl

/-- Output stream of `arrayLoopStepRaw m st s`. -/
theorem arrayLoopStepRaw_stream (m : ℕ) (st : WordRAMRandState)
    (s : Fin (m + 2) × Fin (m + 1)) :
    (arrayLoopStepRaw m st s).stream = st.stream := rfl

/-- State entering the `youngAgeArrayProg` loop after the `5`-step prelude (`n ≥ 2`). -/
@[expose] def arrayPreludeState (n : ℕ) : WordRAMRandState :=
  ⟨⟨5, Function.update (Function.update (Function.update
      (Function.update (initRandState [n]).core.regs 6 1) 7 2) 0 n) 1 (n - 1),
    (initRandState [n]).core.mem⟩, []⟩

/-- Terminal loop state of `youngAgeArrayProg` after `k` iterations on `samples`. -/
@[expose] def arrayIterStateRaw (n : ℕ) :
    (k : ℕ) → (∀ i : Fin k, Fin (i.val + 2) × Fin (i.val + 1)) → WordRAMRandState
  | 0, _ => arrayPreludeState n
  | k + 1, samples =>
    arrayLoopStepRaw k (arrayIterStateRaw n k (fun i ↦ samples i.castSucc)) (samples (Fin.last k))

/-- Loop invariant for `youngAgeArrayProg` at loop header `pc = 5` after `m` iterations. -/
@[expose] def ArrayLoopInv (n m : ℕ) (st : WordRAMRandState) : Prop :=
  st.core.pc = 5 ∧ st.core.regs 0 = n ∧ st.core.regs 1 = n - 1 ∧ st.core.regs 2 = m ∧
    st.core.regs 6 = 1 ∧ st.core.regs 7 = 2

/-- Preservation of `ArrayLoopInv` under one iteration `arrayLoopStepRaw`. -/
theorem arrayLoopStepRaw_inv {n m : ℕ} {st : WordRAMRandState}
    (hinv : ArrayLoopInv n m st) (s : Fin (m + 2) × Fin (m + 1)) :
    ArrayLoopInv n (m + 1) (arrayLoopStepRaw m st s) := by
  rcases hinv with ⟨_, hr0, hr1, _, hr6, hr7⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [arrayLoopStepRaw, Function.update_of_ne, hr0, hr1, hr6, hr7]

/-- Base `ArrayLoopInv` for `arrayPreludeState n`. -/
theorem arrayPreludeState_inv (n : ℕ) : ArrayLoopInv n 0 (arrayPreludeState n) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [arrayPreludeState, Function.update_of_ne]

/-- `ArrayLoopInv` holds for every `arrayIterStateRaw n k samples`. -/
theorem arrayIterStateRaw_inv {n : ℕ} (k : ℕ)
    (samples : ∀ i : Fin k, Fin (i.val + 2) × Fin (i.val + 1)) :
    ArrayLoopInv n k (arrayIterStateRaw n k samples) := by
  induction k with
  | zero => exact arrayPreludeState_inv n
  | succ k ih => exact arrayLoopStepRaw_inv (ih _) _

/-- Entrywise memory invariant of `arrayIterStateRaw` after `k` iterations. -/
theorem arrayIterStateRaw_mem_lt {n : ℕ} (k : ℕ)
    (samples : ∀ i : Fin k, Fin (i.val + 2) × Fin (i.val + 1))
    {j : ℕ} (hj : j < k) :
    (arrayIterStateRaw n k samples).core.mem j =
      youngAgeRawStep (samples ⟨j, hj⟩).1.val (samples ⟨j, hj⟩).2.val := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · simp only [arrayIterStateRaw, arrayLoopStepRaw]
      rw [Function.update_of_ne (by omega)]
      exact ih _ hlt
    · simp [arrayIterStateRaw, arrayLoopStepRaw, Fin.last]

/-- Instruction `0` of `youngAgeArrayProg`. -/
theorem array_code_0 : youngAgeArrayProg.code[0]? = some (.base (.loadConst 6 1)) := rfl
/-- Instruction `1` of `youngAgeArrayProg`. -/
theorem array_code_1 : youngAgeArrayProg.code[1]? = some (.base (.loadConst 7 2)) := rfl
/-- Instruction `2` of `youngAgeArrayProg`. -/
theorem array_code_2 : youngAgeArrayProg.code[2]? = some (.base (.loadInd 0 0)) := rfl
/-- Instruction `3` of `youngAgeArrayProg`. -/
theorem array_code_3 : youngAgeArrayProg.code[3]? = some (.base (.jumpIfLt 0 7 19)) := rfl
/-- Instruction `4` of `youngAgeArrayProg`. -/
theorem array_code_4 : youngAgeArrayProg.code[4]? = some (.base (.sub 1 0 6)) := rfl
/-- Instruction `5` of `youngAgeArrayProg`. -/
theorem array_code_5 : youngAgeArrayProg.code[5]? = some (.base (.jumpIfLt 2 1 7)) := rfl
/-- Instruction `7` of `youngAgeArrayProg`. -/
theorem array_code_7 : youngAgeArrayProg.code[7]? = some (.base (.add 3 2 7)) := rfl
/-- Instruction `8` of `youngAgeArrayProg`. -/
theorem array_code_8 : youngAgeArrayProg.code[8]? = some (.sampleUnif 4 3) := rfl
/-- Instruction `9` of `youngAgeArrayProg`. -/
theorem array_code_9 : youngAgeArrayProg.code[9]? = some (.base (.add 3 2 6)) := rfl
/-- Instruction `10` of `youngAgeArrayProg`. -/
theorem array_code_10 : youngAgeArrayProg.code[10]? = some (.sampleUnif 5 3) := rfl
/-- Instruction `11` of `youngAgeArrayProg`. -/
theorem array_code_11 : youngAgeArrayProg.code[11]? = some (.base (.jumpIfLt 5 4 14)) := rfl
/-- Instruction `12` of `youngAgeArrayProg`. -/
theorem array_code_12 : youngAgeArrayProg.code[12]? = some (.base (.add 4 5 6)) := rfl
/-- Instruction `13` of `youngAgeArrayProg`. -/
theorem array_code_13 : youngAgeArrayProg.code[13]? = some (.base (.jump 16)) := rfl
/-- Instruction `14` of `youngAgeArrayProg`. -/
theorem array_code_14 : youngAgeArrayProg.code[14]? = some (.base (.move 4 4)) := rfl
/-- Instruction `15` of `youngAgeArrayProg`. -/
theorem array_code_15 : youngAgeArrayProg.code[15]? = some (.base (.move 4 4)) := rfl
/-- Instruction `16` of `youngAgeArrayProg`. -/
theorem array_code_16 : youngAgeArrayProg.code[16]? = some (.base (.storeInd 2 4)) := rfl
/-- Instruction `17` of `youngAgeArrayProg`. -/
theorem array_code_17 : youngAgeArrayProg.code[17]? = some (.base (.add 2 2 6)) := rfl
/-- Instruction `18` of `youngAgeArrayProg`. -/
theorem array_code_18 : youngAgeArrayProg.code[18]? = some (.base (.jump 5)) := rfl

/-- Step `0` of `youngAgeArrayProg` from `initRandState [n]`. -/
theorem array_step0 (n d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg (initRandState [n]) d =
      some (arrayPreludeSt1 n) :=
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  stepWithDraw?_loadConst array_code_0 (by simp) (by omega)

/-- Step `1` of `youngAgeArrayProg` from `arrayPreludeSt1 n`. -/
theorem array_step1 (n d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg (arrayPreludeSt1 n) d =
      some (arrayPreludeSt2 n) :=
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  stepWithDraw?_loadConst array_code_1 (by simp) (by omega)

/-- Step `2` of `youngAgeArrayProg` from `arrayPreludeSt2 n`. -/
theorem array_step2 (n d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg (arrayPreludeSt2 n) d =
      some (arrayPreludeSt3 n) := by
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have h2 := stepWithDraw?_loadInd (wordBound := youngAgeWordBound n)
    (P := youngAgeArrayProg) (st := arrayPreludeSt2 n) (draw := d) array_code_2
    (by simp) (by simp [arrayPreludeSt2, arrayPreludeSt1, Function.update_of_ne]; omega)
    (by simp) (by simp [arrayPreludeSt2, arrayPreludeSt1, Function.update_of_ne, hlt])
  simpa [arrayPreludeSt3, arrayPreludeSt2, arrayPreludeSt1, Function.update_of_ne] using h2

/-- Step `3` of `youngAgeArrayProg` halting when `n < 2`. -/
theorem array_step3_lt {n : ℕ} (hn : n < 2) (d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg (arrayPreludeSt3 n) d =
      some ⟨⟨19, (arrayPreludeSt3 n).core.regs, (arrayPreludeSt3 n).core.mem⟩, []⟩ :=
  stepWithDraw?_jumpIfLt_lt array_code_3 (by simp) (by simp)
    (by simp [arrayPreludeSt3, arrayPreludeSt2, arrayPreludeSt1, Function.update_of_ne, hn])
    (by have := thirtyTwo_le_youngAgeWordBound n; omega)

/-- Step `3` of `youngAgeArrayProg` entering the main loop setup when `2 ≤ n`. -/
theorem array_step3_ge {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg (arrayPreludeSt3 n) d =
      some (arrayPreludeSt4 n) :=
  stepWithDraw?_jumpIfLt_ge array_code_3 (by simp) (by simp)
    (by simp [arrayPreludeSt3, arrayPreludeSt2, arrayPreludeSt1, Function.update_of_ne]; omega)

/-- Step `4` of `youngAgeArrayProg` producing `arrayPreludeState n` when `2 ≤ n`. -/
theorem array_step4 {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg (arrayPreludeSt4 n) d =
      some (arrayPreludeState n) := by
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have h4 := stepWithDraw?_sub (wordBound := youngAgeWordBound n)
    (P := youngAgeArrayProg) (st := arrayPreludeSt4 n) (draw := d) array_code_4
    (by simp) (by simp)
    (by simp [arrayPreludeSt4, arrayPreludeSt3, arrayPreludeSt2, arrayPreludeSt1,
      Function.update_of_ne]; omega)
    (by simp) (by simp [arrayPreludeSt4, arrayPreludeSt3, arrayPreludeSt2, arrayPreludeSt1,
      Function.update_of_ne]; omega)
  simpa [arrayPreludeSt4, arrayPreludeSt3, arrayPreludeSt2, arrayPreludeSt1,
    Function.update_of_ne, arrayPreludeState] using h4

private theorem array_prelude_run_three (n : ℕ) :
    runStepsPMF (youngAgeWordBound n) youngAgeArrayProg 3 (initRandState [n]) =
      PMF.pure (some (arrayPreludeSt3 n)) := by
  rw [runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_0, array_step0]),
    runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_1, array_step1]),
    runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_2, array_step2]),
    runStepsPMF_zero]

/-- Unfolding identity at `n < 2` (4 steps to halt) for `youngAgeArrayProg`. -/
theorem youngAgeArrayProg_prelude_le_one {n : ℕ} (hn : n < 2) :
    runStepsPMF (youngAgeWordBound n) youngAgeArrayProg 4 (initRandState [n]) =
      PMF.pure (some ⟨⟨19, Function.update (Function.update
        (Function.update (initRandState [n]).core.regs 6 1) 7 2) 0 n,
        (initRandState [n]).core.mem⟩, []⟩) := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, runStepsPMF_add, array_prelude_run_three, PMF.pure_bind]
  dsimp only
  rw [runStepsPMF_step_det (by simp)
      (by rw [randStepPMF_base array_code_3, array_step3_lt hn]),
    runStepsPMF_zero]
  rfl

private theorem youngAgeArrayProg_prelude_ge_two {n : ℕ} (hn : 2 ≤ n) :
    runStepsPMF (youngAgeWordBound n) youngAgeArrayProg 5 (initRandState [n]) =
      PMF.pure (some (arrayPreludeState n)) := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, runStepsPMF_add, array_prelude_run_three, PMF.pure_bind]
  dsimp only
  rw [runStepsPMF_step_det (by simp)
      (by rw [randStepPMF_base array_code_3, array_step3_ge hn]),
    runStepsPMF_step_det (by simp)
      (by rw [randStepPMF_base array_code_4, array_step4 hn]),
    runStepsPMF_zero]

private theorem array_step5_lt {n m : ℕ} (hm : m < n - 1) {st : WordRAMRandState}
    (hpc : st.core.pc = 5) (hr1 : st.core.regs 1 = n - 1) (hr2 : st.core.regs 2 = m) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st 0 =
      some { st with core := { st.core with pc := 7 } } :=
  have _hW := thirtyTwo_le_youngAgeWordBound n
  stepWithDraw?_jumpIfLt_lt (by rw [hpc]; exact array_code_5)
    (by simp) (by simp) (by rw [hr1, hr2]; exact hm) (by omega)

private theorem array_step7 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 7) (hr2 : st.core.regs 2 = m) (hr7 : st.core.regs 7 = 2)
    (hm2 : m + 2 < youngAgeWordBound n) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st 0 =
      some { st with
        core := { st.core with pc := 8, regs := Function.update st.core.regs 3 (m + 2) } } := by
  rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0)
    (by rw [hpc]; exact array_code_7) (by simp) (by simp) (by simp) (by rw [hr2, hr7]; exact hm2)]
  simp [hr2, hr7, hpc]

private theorem array_step8 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 8) (hr3 : st.core.regs 3 = m + 2)
    (hm2 : m + 2 < youngAgeWordBound n) :
    randStepPMF (youngAgeWordBound n) youngAgeArrayProg st =
      (unifFinPMF (m + 2) (by omega)).map (fun u ↦ some
        { st with
          core := { st.core with pc := 9, regs := Function.update st.core.regs 4 u.val } }) := by
  simpa [hpc] using randStepPMF_sampleUnif_pos_val (by rw [hpc]; exact array_code_8)
    (by simp) (by simp) hr3 (by omega) hm2.le

private theorem array_step9 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 9) (hr2 : st.core.regs 2 = m) (hr6 : st.core.regs 6 = 1)
    (hm1 : m + 1 < youngAgeWordBound n) :
    stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st 0 =
      some { st with
        core := { st.core with pc := 10, regs := Function.update st.core.regs 3 (m + 1) } } := by
  rw [stepWithDraw?_add (wordBound := youngAgeWordBound n) (draw := 0)
    (by rw [hpc]; exact array_code_9) (by simp) (by simp) (by simp) (by rw [hr2, hr6]; exact hm1)]
  simp [hr2, hr6, hpc]

private theorem array_step10 {n m : ℕ} {st : WordRAMRandState}
    (hpc : st.core.pc = 10) (hr3 : st.core.regs 3 = m + 1)
    (hm1 : m + 1 < youngAgeWordBound n) :
    randStepPMF (youngAgeWordBound n) youngAgeArrayProg st =
      (unifFinPMF (m + 1) (by omega)).map (fun r ↦ some
        { st with
          core := { st.core with pc := 11, regs := Function.update st.core.regs 5 r.val } }) := by
  simpa [hpc] using randStepPMF_sampleUnif_pos_val (by rw [hpc]; exact array_code_10)
    (by simp) (by simp) hr3 (by omega) hm1.le

private theorem array_to16_PMF {n m : ℕ} {st11 : WordRAMRandState}
    (hpc11 : st11.core.pc = 11) (u : Fin (m + 2)) (r : Fin (m + 1))
    (hr4 : st11.core.regs 4 = u.val) (hr5 : st11.core.regs 5 = r.val) (hr6 : st11.core.regs 6 = 1)
    (hm2 : m + 2 < youngAgeWordBound n) :
    runStepsPMF (youngAgeWordBound n) youngAgeArrayProg 3 st11 =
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
    have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st11 0 = some st14 :=
      stepWithDraw?_jumpIfLt_lt (by rw [hpc11]; exact array_code_11)
        (by simp) (by simp) (by rw [hr4, hr5]; exact hlt_ru) (by omega)
    have hs14 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st14 0 = some st15 := by
      simpa [st14, st15, hr4] using stepWithDraw?_move (st := st14) array_code_14
        (by simp) (by simp) (by simpa [st14, hr4] using hu)
    have hs15 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st15 0 =
        some { st11 with
          core := { st11.core with
            pc := 16, regs := Function.update st11.core.regs 4 u.val } } := by
      have h := stepWithDraw?_move (wordBound := youngAgeWordBound n) (draw := 0) (st := st15)
        array_code_15 (by simp) (by simp) (by simpa [st15] using hu)
      have hupd : Function.update (Function.update st11.core.regs 4 u.val) 4 u.val =
          Function.update st11.core.regs 4 u.val := by
        ext a; by_cases ha : a = 4 <;> simp [ha]
      simpa [st15, st14, hupd] using h
    rw [runStepsPMF_step_det (by simp [hpc11])
        (by rw [randStepPMF_base (by rw [hpc11]; exact array_code_11), hs11]),
      runStepsPMF_step_det (by simp [st14]) (by rw [randStepPMF_base array_code_14, hs14]),
      runStepsPMF_step_det (by simp [st15]) (by rw [randStepPMF_base array_code_15, hs15]),
      runStepsPMF_zero]
  · rw [youngAgeRawStep_ge hlt_ru]
    let st12 : WordRAMRandState := { st11 with core := { st11.core with pc := 12 } }
    let st13 : WordRAMRandState :=
      { st12 with
        core := { st12.core with pc := 13, regs := Function.update st11.core.regs 4 (r.val + 1) } }
    have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st11 0 = some st12 := by
      rw [stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := 0)
        (by rw [hpc11]; exact array_code_11) (by simp) (by simp)
        (by rw [hr4, hr5]; exact hlt_ru)]
      simp [st12, hpc11]
    have hs12 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st12 0 = some st13 := by
      simpa [st12, st13, hr5, hr6] using stepWithDraw?_add (st := st12) array_code_12
        (by simp) (by simp) (by simp) (by simpa [st12, hr5, hr6] using hr)
    have hs13 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st13 0 =
        some { st11 with
          core := { st11.core with
            pc := 16
            regs := Function.update st11.core.regs 4 (r.val + 1) } } := by
      simpa [st13, st12] using stepWithDraw?_jump (st := st13) array_code_13 (by omega)
    rw [runStepsPMF_step_det (by simp [hpc11])
        (by rw [randStepPMF_base (by rw [hpc11]; exact array_code_11), hs11]),
      runStepsPMF_step_det (by simp [st12]) (by rw [randStepPMF_base array_code_12, hs12]),
      runStepsPMF_step_det (by simp [st13]) (by rw [randStepPMF_base array_code_13, hs13]),
      runStepsPMF_zero]

private theorem youngAgeArrayProg_one_iter {n m : ℕ} (hn : 2 ≤ n) (hm : m < n - 1)
    {st : WordRAMRandState} (hinv : ArrayLoopInv n m st) :
    runStepsPMF (youngAgeWordBound n) youngAgeArrayProg 11 st =
      (stepPairPMF m).map (fun s ↦ some (arrayLoopStepRaw m st s)) := by
  rcases hinv with ⟨hpc, hr0, hr1, hr2, hr6, hr7⟩
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have hm2 : m + 2 < youngAgeWordBound n := by omega
  have hm1 : m + 1 < youngAgeWordBound n := by omega
  let st7 : WordRAMRandState := { st with core := { st.core with pc := 7 } }
  let st8 : WordRAMRandState :=
    { st7 with core := { st7.core with pc := 8, regs := Function.update st.core.regs 3 (m + 2) } }
  have hs5 := array_step5_lt hm hpc hr1 hr2
  have hs7 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st7 0 = some st8 :=
    array_step7 rfl hr2 hr7 hm2
  have hs8 := array_step8 (st := st8) rfl (by simp [st8]) hm2
  rw [runStepsPMF_step_det (by simp [hpc])
      (by rw [randStepPMF_base (by rw [hpc]; exact array_code_5), hs5]),
    runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_7, hs7]),
    runStepsPMF_succ_of_not_isHalted (by simp [st8]), hs8, PMF.bind_map]
  have hcont : ∀ u : Fin (m + 2),
      runStepsPMF (youngAgeWordBound n) youngAgeArrayProg 8
        { st8 with
          core := { st8.core with pc := 9, regs := Function.update st8.core.regs 4 u.val } } =
      (unifFinPMF (m + 1) (by omega)).map (fun r ↦ some (arrayLoopStepRaw m st (u, r))) := by
    intro u
    let st9 : WordRAMRandState :=
      { st8 with core := { st8.core with pc := 9, regs := Function.update st8.core.regs 4 u.val } }
    let st10 : WordRAMRandState :=
      { st9 with
        core := { st9.core with pc := 10, regs := Function.update st9.core.regs 3 (m + 1) } }
    have hs9 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st9 0 = some st10 :=
      array_step9 rfl (by simp [st9, st8, Function.update_of_ne, hr2])
        (by simp [st9, st8, Function.update_of_ne, hr6]) hm1
    have hs10 := array_step10 (st := st10) rfl (by simp [st10]) hm1
    rw [runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_9, hs9]),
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
    have hto16 := array_to16_PMF (st11 := st11) rfl u r hr4_11 hr5_11 hr6_11 hm2
    rw [show (6 : ℕ) = 3 + 3 by rfl, runStepsPMF_add, hto16, PMF.pure_bind]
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
    let st17 : WordRAMRandState :=
      { st16 with
        core := { st16.core with
          pc := 17
          mem := Function.update st16.core.mem m (youngAgeRawStep u.val r.val) } }
    let st18 : WordRAMRandState :=
      { st17 with
        core := { st17.core with pc := 18, regs := Function.update st17.core.regs 2 (m + 1) } }
    have hs16 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st16 0 = some st17 := by
      rw [stepWithDraw?_storeInd (wordBound := youngAgeWordBound n) (draw := 0) (st := st16)
        array_code_16 (by simp) (by simp) (by rw [hr2_16]; omega) (by rw [hr4_16]; exact hy_lt)]
      rw [hr2_16, hr4_16]
    have hs17 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st17 0 = some st18 := by
      simpa [st17, st18, hr2_16, hr6_16] using stepWithDraw?_add (st := st17) array_code_17
        (by simp) (by simp) (by simp) (by dsimp [st17]; rw [hr2_16, hr6_16]; exact hm1)
    have hs18 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st18 0 =
        some { st18 with core := { st18.core with pc := 5 } } :=
      stepWithDraw?_jump (st := st18) array_code_18 (by omega)
    rw [runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_16, hs16]),
      runStepsPMF_step_det (by simp [st17]) (by rw [randStepPMF_base array_code_17, hs17]),
      runStepsPMF_step_det (by simp [st18]) (by rw [randStepPMF_base array_code_18, hs18]),
      runStepsPMF_zero]
    congr 2
    refine WordRAMRandState.ext (PaperLib.Computability.WordRAM.State.ext rfl ?_ ?_) rfl
    · funext a
      rcases (by omega :
          a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5)) with
        rfl | rfl | rfl | rfl | ⟨ha2, ha3, ha4, ha5⟩
      · simp [arrayLoopStepRaw, st18, st17, st16, st11, st10, st9, st8]
      · simp [arrayLoopStepRaw, st18, st17, st16, st11, st10, st9, st8, Function.update_of_ne]
      · simp [arrayLoopStepRaw, st18, st17, st16, st11, st10, st9, st8, Function.update_of_ne]
      · simp [arrayLoopStepRaw, st18, st17, st16, st11, st10, st9, st8, Function.update_of_ne]
      · simp [arrayLoopStepRaw, st18, st17, st16, st11, st10, st9, st8, Function.update_of_ne,
          ha2, ha3, ha4, ha5]
    · simp [arrayLoopStepRaw, st18, st17, st16, st11, st10, st9, st8, st7]
  rw [stepPairPMF_def, PMF.map_bind]
  congr 1; funext u
  rw [Function.comp_apply]
  dsimp only
  rw [hcont u, PMF.map_comp]
  rfl

private theorem youngAgeArrayProg_loop_run {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (11 * k) (arrayPreludeState n) =
      (piStepPairPMF k).map (fun samples ↦ some (arrayIterStateRaw n k samples)) := by
  induction k with
  | zero =>
    simp [piStepPairPMF_zero, arrayIterStateRaw, PMF.pure_map]
  | succ k ih =>
    rw [Nat.mul_succ, runStepsPMF_add, ih (by omega), PMF.bind_map]
    simp only [piStepPairPMF_succ, PMF.map_bind]
    congr 1; funext samples
    dsimp only [Function.comp_def]
    rw [youngAgeArrayProg_one_iter hn (by omega) (arrayIterStateRaw_inv (n := n) k samples),
      PMF.map_comp]
    congr 1; funext s
    simp [arrayIterStateRaw]

/-- Exact `PMF` characterization of `youngAgeArrayProg` at step `youngAgeArraySteps n` for
`n ≥ 2`. -/
theorem youngAgeArrayProg_full_run {n : ℕ} (hn : 2 ≤ n) :
    runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (youngAgeArraySteps n) (initRandState [n]) =
      (piStepPairPMF (n - 1)).map (fun samples ↦
        let st := arrayIterStateRaw n (n - 1) samples
        some { st with core := { st.core with pc := 6 } }) := by
  have hsteps : youngAgeArraySteps n = 5 + 11 * (n - 1) + 1 := by
    rw [youngAgeArraySteps_ge hn]; ring
  rw [hsteps, runStepsPMF_add, runStepsPMF_add, youngAgeArrayProg_prelude_ge_two hn,
    PMF.pure_bind]
  dsimp only
  rw [youngAgeArrayProg_loop_run hn (le_refl _), PMF.bind_map]
  congr 1; funext samples
  dsimp only [Function.comp_def]
  have hinv := arrayIterStateRaw_inv (n := n) (n - 1) samples
  rcases hinv with ⟨hpc, _, hr1, hr2, _, _⟩
  have hs5 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg
      (arrayIterStateRaw n (n - 1) samples) 0 =
      some { arrayIterStateRaw n (n - 1) samples with
        core := { (arrayIterStateRaw n (n - 1) samples).core with pc := 6 } } := by
    rw [stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := 0)
      (by rw [hpc]; exact array_code_5) (by simp) (by simp) (by rw [hr1, hr2]; omega)]
    simp [hpc]
  rw [runStepsPMF_step_det (by simp [hpc])
      (by rw [randStepPMF_base (by rw [hpc]; exact array_code_5), hs5]),
    runStepsPMF_zero]

/-- Probability-1 exact-time halting of `youngAgeArrayProg`: every outcome in the support of
`runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (youngAgeArraySteps n) (initRandState [n])`
is a successfully halted state. -/
theorem youngAgeArrayProg_halts_with_prob_one (n : ℕ) :
    ∀ o ∈ (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (youngAgeArraySteps n)
      (initRandState [n])).support,
      ∃ st, o = some st ∧ youngAgeArrayProg.IsHalted st := by
  intro o ho
  by_cases hn : n < 2
  · rw [youngAgeArraySteps_lt hn, youngAgeArrayProg_prelude_le_one hn] at ho
    simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact ⟨_, rfl, by simp⟩
  · rw [youngAgeArrayProg_full_run (by omega)] at ho
    simp only [PMF.support_map, Set.mem_image] at ho
    rcases ho with ⟨samples, _, rfl⟩
    exact ⟨_, rfl, by simp⟩

/-- For `n ≥ 2`, `youngAgeArrayProg` never halts strictly before `youngAgeArraySteps n` steps
(non-halting runtime lower bound). -/
theorem youngAgeArrayProg_not_halted_before {n t : ℕ} (hn : 2 ≤ n) (ht : t < youngAgeArraySteps n) :
    ∀ o ∈ (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg t (initRandState [n])).support,
      ∀ st, o = some st → ¬ youngAgeArrayProg.IsHalted st := by
  have hW : 32 ≤ youngAgeWordBound n := thirtyTwo_le_youngAgeWordBound n
  have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
  have hsteps : youngAgeArraySteps n = 5 + 11 * (n - 1) + 1 := by
    rw [youngAgeArraySteps_ge hn]; ring
  intro o ho st host
  subst host
  by_cases ht5 : t < 5
  · have hpc : st.core.pc = t := by
      rcases t with _ | _ | _ | _ | _ | t
      · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · rw [runStepsPMF_step_det (by simp)
            (by rw [randStepPMF_base array_code_0, array_step0]), runStepsPMF_zero] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · rw [runStepsPMF_step_det (by simp)
            (by rw [randStepPMF_base array_code_0, array_step0]),
          runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_1, array_step1]),
          runStepsPMF_zero] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · change some st ∈
          (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg 3 (initRandState [n])).support at ho
        rw [array_prelude_run_three] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · change some st ∈
          (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (3 + 1)
            (initRandState [n])).support at ho
        rw [runStepsPMF_add, array_prelude_run_three, PMF.pure_bind] at ho
        dsimp only at ho
        rw [runStepsPMF_step_det (by simp)
            (by rw [randStepPMF_base array_code_3, array_step3_ge hn]),
          runStepsPMF_zero] at ho
        simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        rw [Option.some.injEq] at ho; rw [ho]; rfl
      · omega
    simp only [youngAgeArrayProg_isHalted_iff]
    omega
  · have hrem : t - 5 ≤ 11 * (n - 1) := by omega
    let q := (t - 5) / 11
    let r := (t - 5) % 11
    have hq_le : q ≤ n - 1 := by omega
    have hr_lt : r < 11 := Nat.mod_lt _ (by omega)
    have ht_eq : t = 5 + 11 * q + r := by omega
    rw [ht_eq, runStepsPMF_add, runStepsPMF_add, youngAgeArrayProg_prelude_ge_two hn,
      PMF.pure_bind] at ho
    dsimp only at ho
    rw [youngAgeArrayProg_loop_run hn hq_le, PMF.bind_map] at ho
    simp only [PMF.support_bind, Set.mem_iUnion] at ho
    rcases ho with ⟨samples, _, ho'⟩
    dsimp only [Function.comp_apply] at ho'
    have hinv := arrayIterStateRaw_inv (n := n) q samples
    by_cases hq_eq : q = n - 1
    · have hr0 : r = 0 := by omega
      rw [hr0] at ho'
      simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at ho'
      rw [Option.some.injEq] at ho'
      rw [ho']
      simp [hinv.1]
    · have hq_lt : q < n - 1 := by omega
      rcases hinv with ⟨hpc, _, hr1, hr2, hr6, hr7⟩
      let stq := arrayIterStateRaw n q samples
      have hm2 : q + 2 < youngAgeWordBound n := by omega
      have hm1 : q + 1 < youngAgeWordBound n := by omega
      let st7 : WordRAMRandState := { stq with core := { stq.core with pc := 7 } }
      let st8 : WordRAMRandState :=
        { st7 with
          core := { st7.core with pc := 8, regs := Function.update stq.core.regs 3 (q + 2) } }
      have hs5 := array_step5_lt hq_lt hpc hr1 hr2
      have hs7 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st7 0 = some st8 :=
        array_step7 rfl hr2 hr7 hm2
      have hs8 := array_step8 (st := st8) rfl (by simp [st8]) hm2
      have hpc_in : ∀ {r' : ℕ} {st' : WordRAMRandState},
          r' < 11 →
          some st' ∈ (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg r' stq).support →
          st'.core.pc ∈ ({5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ) := by
        intro r' st' hr' ho_st
        rcases r' with _ | _ | _ | r''
        · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at ho_st
          rw [Option.some.injEq] at ho_st
          rw [ho_st]
          simp [stq, hpc]
        · rw [runStepsPMF_step_det (by simp [stq, hpc])
              (by rw [randStepPMF_base (by rw [hpc]; exact array_code_5), hs5]),
            runStepsPMF_zero] at ho_st
          simp only [PMF.support_pure, Set.mem_singleton_iff] at ho_st
          rw [Option.some.injEq] at ho_st
          rw [ho_st]
          simp
        · rw [runStepsPMF_step_det (by simp [stq, hpc])
              (by rw [randStepPMF_base (by rw [hpc]; exact array_code_5), hs5]),
            runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_7, hs7]),
            runStepsPMF_zero] at ho_st
          simp only [PMF.support_pure, Set.mem_singleton_iff] at ho_st
          rw [Option.some.injEq] at ho_st
          rw [ho_st]
          simp [st8]
        · rw [runStepsPMF_step_det (by simp [stq, hpc])
              (by rw [randStepPMF_base (by rw [hpc]; exact array_code_5), hs5]),
            runStepsPMF_step_det (by simp) (by rw [randStepPMF_base array_code_7, hs7]),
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
          have hs9 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st9 0 = some st10 :=
            array_step9 rfl (by simp [st9, st8, stq, Function.update_of_ne, hr2])
              (by simp [st9, st8, stq, Function.update_of_ne, hr6]) hm1
          have hs10 := array_step10 (st := st10) rfl (by simp [st10]) hm1
          rcases r'' with _ | r''
          · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hu'
            rw [Option.some.injEq] at hu'
            rw [hu']
            simp
          · rw [runStepsPMF_step_det (by simp)
                (by rw [randStepPMF_base (st := st9) array_code_9, hs9])] at hu'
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
              have hto16 := array_to16_PMF (st11 := st11) rfl u v hr4_11 hr5_11 hr6_11 hm2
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
              rcases r'' with _ | _ | _ | _ | _ | _ | r''
              · simp only [runStepsPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp
              · by_cases hlt_vu : v.val < u.val
                · have hs11 := stepWithDraw?_jumpIfLt_lt (wordBound := youngAgeWordBound n)
                    (draw := 0) (st := st11) array_code_11 (by simp) (by simp)
                    (by rw [hr4_11, hr5_11]; exact hlt_vu) (by omega)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) array_code_11, hs11]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp
                · have hs11 := stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n)
                    (draw := 0) (st := st11) array_code_11 (by simp) (by simp)
                    (by rw [hr4_11, hr5_11]; exact hlt_vu)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) array_code_11, hs11]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp [st11]
              · by_cases hlt_vu : v.val < u.val
                · have hu_lt : u.val < youngAgeWordBound n := lt_trans u.isLt hm2
                  let st14 : WordRAMRandState := { st11 with core := { st11.core with pc := 14 } }
                  have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st11 0 =
                      some st14 :=
                    stepWithDraw?_jumpIfLt_lt (st := st11) array_code_11 (by simp) (by simp)
                      (by rw [hr4_11, hr5_11]; exact hlt_vu) (by omega)
                  have hs14 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st14 0 =
                      some { st14 with
                        core := { st14.core with
                          pc := 15, regs := Function.update st14.core.regs 4 u.val } } :=
                    stepWithDraw?_move (st := st14) array_code_14 (by simp) (by simp)
                      (by simpa [st14, hr4_11] using hu_lt)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) array_code_11, hs11]),
                    runStepsPMF_step_det (by simp [st14])
                      (by rw [randStepPMF_base (st := st14) array_code_14, hs14]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp
                · have hv_lt : v.val + 1 < youngAgeWordBound n := by omega
                  let st12 : WordRAMRandState := { st11 with core := { st11.core with pc := 12 } }
                  have hs11 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st11 0 =
                      some st12 := by
                    rw [stepWithDraw?_jumpIfLt_ge (wordBound := youngAgeWordBound n) (draw := 0)
                      (st := st11) array_code_11 (by simp) (by simp)
                      (by rw [hr4_11, hr5_11]; exact hlt_vu)]
                  have hs12 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st12 0 =
                      some { st12 with
                        core := { st12.core with
                          pc := 13, regs := Function.update st12.core.regs 4 (v.val + 1) } } := by
                    simpa [st12, hr5_11, hr6_11] using stepWithDraw?_add (st := st12)
                      array_code_12 (by simp) (by simp) (by simp)
                      (by simpa [st12, hr5_11, hr6_11] using hv_lt)
                  rw [runStepsPMF_step_det (by simp)
                      (by rw [randStepPMF_base (st := st11) array_code_11, hs11]),
                    runStepsPMF_step_det (by simp [st12])
                      (by rw [randStepPMF_base (st := st12) array_code_12, hs12]),
                    runStepsPMF_zero] at hv'
                  simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                  rw [Option.some.injEq] at hv'
                  rw [hv']
                  simp
              · change some st' ∈
                  (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (3 + 0) st11).support at hv'
                rw [runStepsPMF_add, hto16, PMF.pure_bind] at hv'
                dsimp only at hv'
                rw [runStepsPMF_zero] at hv'
                simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp
              · let st17 : WordRAMRandState :=
                  { st16 with
                    core := { st16.core with
                      pc := 17
                      mem := Function.update st16.core.mem q (youngAgeRawStep u.val v.val) } }
                have hs16 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st16 0 =
                    some st17 := by
                  rw [stepWithDraw?_storeInd (wordBound := youngAgeWordBound n) (draw := 0)
                    (st := st16) array_code_16 (by simp) (by simp)
                    (by rw [hr2_16]; omega) (by rw [hr4_16]; exact hy_lt)]
                  rw [hr2_16, hr4_16]
                change some st' ∈
                  (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (3 + 1) st11).support at hv'
                rw [runStepsPMF_add, hto16, PMF.pure_bind] at hv'
                dsimp only at hv'
                rw [runStepsPMF_step_det (by simp)
                    (by rw [randStepPMF_base (st := st16) array_code_16, hs16]),
                  runStepsPMF_zero] at hv'
                simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp [st17]
              · let st17 : WordRAMRandState :=
                  { st16 with
                    core := { st16.core with
                      pc := 17
                      mem := Function.update st16.core.mem q (youngAgeRawStep u.val v.val) } }
                let st18 : WordRAMRandState :=
                  { st17 with
                    core := { st17.core with
                      pc := 18, regs := Function.update st17.core.regs 2 (q + 1) } }
                have hs16 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st16 0 =
                    some st17 := by
                  rw [stepWithDraw?_storeInd (wordBound := youngAgeWordBound n) (draw := 0)
                    (st := st16) array_code_16 (by simp) (by simp)
                    (by rw [hr2_16]; omega) (by rw [hr4_16]; exact hy_lt)]
                  rw [hr2_16, hr4_16]
                have hs17 : stepWithDraw? (youngAgeWordBound n) youngAgeArrayProg st17 0 =
                    some st18 := by
                  simpa [st17, st18, hr2_16, hr6_16] using stepWithDraw?_add (st := st17)
                    array_code_17 (by simp) (by simp) (by simp)
                    (by dsimp [st17]; rw [hr2_16, hr6_16]; exact hm1)
                change some st' ∈
                  (runStepsPMF (youngAgeWordBound n) youngAgeArrayProg (3 + 2) st11).support at hv'
                rw [runStepsPMF_add, hto16, PMF.pure_bind] at hv'
                dsimp only at hv'
                rw [runStepsPMF_step_det (by simp)
                    (by rw [randStepPMF_base (st := st16) array_code_16, hs16]),
                  runStepsPMF_step_det (by simp [st17])
                    (by rw [randStepPMF_base (st := st17) array_code_17, hs17]),
                  runStepsPMF_zero] at hv'
                simp only [PMF.support_pure, Set.mem_singleton_iff] at hv'
                rw [Option.some.injEq] at hv'
                rw [hv']
                simp [st18]
              · omega
      have hmem := hpc_in hr_lt ho'
      simp only [youngAgeArrayProg_isHalted_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end Papers.arxiv_2610_00614
