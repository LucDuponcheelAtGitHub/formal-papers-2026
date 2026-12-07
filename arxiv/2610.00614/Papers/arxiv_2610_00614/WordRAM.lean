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

public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Computability.Complexity.AsymptoticNotation
public import PaperLib.Computability.Complexity.BoundedWordRAM

import PaperLib.Computability.Complexity.AsymptoticCostBound
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Randomized Bounded-Word RAM Machine Model with Uniform Integer Sampling

This module extends `PaperLib.Computability.WordRAM` with a unit-cost uniform integer sampling
instruction (`sampleUnif`) and a write-only output stream instruction (`emitPair`) for formalizing
randomized linear-time and constant-working-space streaming algorithms from Section 3 of Gałązka
and Wdowicka, *Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global
Fluctuations* (`arXiv:2610.00614v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_00614.WordRAMRandInstr`: instruction set extending
  `PaperLib.Computability.WordRAM.Instr` with `.sampleUnif` and `.emitPair`.
* `Papers.arxiv_2610_00614.WordRAMRandProgram`,
  `Papers.arxiv_2610_00614.WordRAMRandState`,
  `Papers.arxiv_2610_00614.initRandState`: program, state, and initial configuration.
* `Papers.arxiv_2610_00614.stepWithDraw?`, `Papers.arxiv_2610_00614.randStepPMF`,
  `Papers.arxiv_2610_00614.runStepsPMF`, `Papers.arxiv_2610_00614.runStepsPMF_add`:
  deterministic draw-driven transition, unit-cost probabilistic step, and multi-step `PMF`
  execution.
* `Papers.arxiv_2610_00614.runDetWithDraws`, `Papers.arxiv_2610_00614.randReadAddresses`,
  `Papers.arxiv_2610_00614.randWriteAddresses`, `Papers.arxiv_2610_00614.randAccessedAddresses`:
  trace execution and memory-cell read/write tracking.
* `Papers.arxiv_2610_00614.youngAgeWordBits`, `Papers.arxiv_2610_00614.youngAgeWordBound`,
  `Papers.arxiv_2610_00614.youngAgeWordBits_isTheta_log`,
  `Papers.arxiv_2610_00614.stepPairPMF`, `Papers.arxiv_2610_00614.piStepPairPMF`:
  $\Theta(\log n)$-bit word bounds and finite-prefix uniform sample-pair product `PMF`s.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2610_00614

/-- Instruction set extending `PaperLib.Computability.WordRAM.Instr` with constant-time uniform
integer sampling (`sampleUnif`) and write-only edge streaming (`emitPair`). -/
inductive WordRAMRandInstr : Type where
  /-- Standard deterministic bounded-word RAM instruction. -/
  | base (instr : PaperLib.Computability.WordRAM.Instr)
  /-- Draw uniformly from `{0, ..., regs boundReg - 1}` into register `dst` in unit time. -/
  | sampleUnif (dst boundReg : ℕ)
  /-- Emit an ordered pair `(regs r1, regs r2)` onto the write-only output stream in unit time. -/
  | emitPair (r1 r2 : ℕ)
  deriving DecidableEq, Repr

/-- Bounded-word randomized RAM program with `numRegs` registers and instruction list `code`. -/
@[ext]
structure WordRAMRandProgram : Type where
  /-- Number of general-purpose registers `0, ..., numRegs - 1`. -/
  numRegs : ℕ
  /-- Zero-indexed list of machine instructions. -/
  code : List WordRAMRandInstr
  deriving DecidableEq, Repr

/-- Machine state pairing `PaperLib.Computability.WordRAM.State` with a write-only output
stream of emitted directed edges. -/
@[ext]
structure WordRAMRandState : Type where
  /-- Core bounded-word RAM configuration `(pc, regs, mem)`. -/
  core : PaperLib.Computability.WordRAM.State
  /-- Write-only output stream of emitted `(child, parent)` pairs. -/
  stream : List (ℕ × ℕ)

/-- Discrete measurable space on `WordRAMRandState`, scoped to this paper's namespace. -/
scoped instance instMeasurableSpaceWordRAMRandState : MeasurableSpace WordRAMRandState := ⊤

/-- Singleton sets are measurable in `WordRAMRandState`. -/
scoped instance instMeasurableSingletonClassWordRAMRandState :
    MeasurableSingletonClass WordRAMRandState := ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on `Option WordRAMRandState`, scoped to this paper's namespace. -/
scoped instance instMeasurableSpaceOptionWordRAMRandState :
    MeasurableSpace (Option WordRAMRandState) := ⊤

/-- Singleton sets are measurable in `Option WordRAMRandState`. -/
scoped instance instMeasurableSingletonClassOptionWordRAMRandState :
    MeasurableSingletonClass (Option WordRAMRandState) := ⟨fun _ ↦ trivial⟩

/-- Initial machine configuration for `input` loaded at memory `0..` with an empty output stream. -/
@[expose] def initRandState (input : List ℕ) : WordRAMRandState :=
  ⟨PaperLib.Computability.WordRAM.initState input, []⟩

/-- Core configuration of `initRandState input`. -/
@[simp] theorem initRandState_core (input : List ℕ) :
    (initRandState input).core = PaperLib.Computability.WordRAM.initState input := rfl

/-- Initial output stream of `initRandState input` is empty. -/
@[simp] theorem initRandState_stream (input : List ℕ) :
    (initRandState input).stream = [] := rfl

/-- Initial program counter of `initRandState input` is `0`. -/
@[simp] theorem initRandState_pc (input : List ℕ) :
    (initRandState input).core.pc = 0 := rfl

/-- Initial registers of `initRandState input` are all `0`. -/
@[simp] theorem initRandState_regs (input : List ℕ) (r : ℕ) :
    (initRandState input).core.regs r = 0 := rfl

/-- Initial memory of `initRandState input` reads `(input[addr]?).getD 0`. -/
@[simp] theorem initRandState_mem (input : List ℕ) (addr : ℕ) :
    (initRandState input).core.mem addr = (input[addr]?).getD 0 := rfl

/-- Halting predicate for `WordRAMRandProgram`: `st.core.pc` points to `.base .halt`. -/
@[expose] def WordRAMRandProgram.IsHalted (P : WordRAMRandProgram) (st : WordRAMRandState) :
    Prop :=
  P.code[st.core.pc]? = some (.base .halt)

/-- Characterization of `WordRAMRandProgram.IsHalted`. -/
theorem WordRAMRandProgram.isHalted_iff {P : WordRAMRandProgram} {st : WordRAMRandState} :
    P.IsHalted st ↔ P.code[st.core.pc]? = some (.base .halt) := Iff.rfl

/-- Decidability of `WordRAMRandProgram.IsHalted`. -/
instance WordRAMRandProgram.instDecidableIsHalted (P : WordRAMRandProgram) (st : WordRAMRandState) :
    Decidable (P.IsHalted st) :=
  inferInstanceAs (Decidable (P.code[st.core.pc]? = some (.base .halt)))

/-- Underlying deterministic `PaperLib.Computability.WordRAM.Program` projection used to execute
`.base` instructions via `PaperLib.Computability.WordRAM.step?`. -/
@[expose] def WordRAMRandProgram.toWordRAM (P : WordRAMRandProgram) :
    PaperLib.Computability.WordRAM.Program :=
  ⟨P.numRegs, P.code.map fun | .base i => i | _ => .halt⟩

/-- `P.toWordRAM.numRegs` equals `P.numRegs`. -/
@[simp] theorem WordRAMRandProgram.toWordRAM_numRegs (P : WordRAMRandProgram) :
    P.toWordRAM.numRegs = P.numRegs := rfl

/-- Lookup of a `.base` instruction in `P.toWordRAM.code`. -/
theorem WordRAMRandProgram.toWordRAM_code_getElem?_base {P : WordRAMRandProgram} {pc : ℕ}
    {i : PaperLib.Computability.WordRAM.Instr} (h : P.code[pc]? = some (.base i)) :
    P.toWordRAM.code[pc]? = some i := by
  simp [WordRAMRandProgram.toWordRAM, h]

/-- Single-step deterministic transition given an integer sample `draw` for `.sampleUnif`,
delegating all `.base` instructions directly to `PaperLib.Computability.WordRAM.step?`. -/
@[expose] def stepWithDraw? (wordBound : ℕ) (P : WordRAMRandProgram) (st : WordRAMRandState)
    (draw : ℕ) : Option WordRAMRandState :=
  match P.code[st.core.pc]? with
  | none => none
  | some (.base _) =>
    (PaperLib.Computability.WordRAM.step? wordBound P.toWordRAM st.core).map
      fun c ↦ { st with core := c }
  | some (.sampleUnif dst boundReg) =>
    if boundReg < P.numRegs ∧ dst < P.numRegs ∧ 0 < st.core.regs boundReg ∧
        st.core.regs boundReg ≤ wordBound ∧ draw < st.core.regs boundReg then
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          regs := Function.update st.core.regs dst draw } }
    else
      none
  | some (.emitPair r1 r2) =>
    if r1 < P.numRegs ∧ r2 < P.numRegs ∧
        st.core.regs r1 < wordBound ∧ st.core.regs r2 < wordBound then
      some { st with
        core := { st.core with pc := st.core.pc + 1 }
        stream := st.stream ++ [(st.core.regs r1, st.core.regs r2)] }
    else
      none

/-- `stepWithDraw?` traps (`none`) when `st.core.pc` is out of range. -/
theorem stepWithDraw?_none {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw : ℕ} (h : P.code[st.core.pc]? = none) :
    stepWithDraw? wordBound P st draw = none := by
  simp [stepWithDraw?, h]

/-- `stepWithDraw?` delegates `.base` instructions to `PaperLib.Computability.WordRAM.step?`. -/
theorem stepWithDraw?_base {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw : ℕ} {i : PaperLib.Computability.WordRAM.Instr}
    (h : P.code[st.core.pc]? = some (.base i)) :
    stepWithDraw? wordBound P st draw =
      (PaperLib.Computability.WordRAM.step? wordBound P.toWordRAM st.core).map
        fun c ↦ { st with core := c } := by
  simp [stepWithDraw?, h]

/-- Single-step rule for `.base (.loadConst dst val)` in `stepWithDraw?`. -/
theorem stepWithDraw?_loadConst {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw dst val : ℕ} (h : P.code[st.core.pc]? = some (.base (.loadConst dst val)))
    (hdst : dst < P.numRegs) (hval : val < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          regs := Function.update st.core.regs dst val } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?, PaperLib.Computability.WordRAM.putReg,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, hdst, hval]

/-- Single-step rule for `.base (.move dst src)` in `stepWithDraw?`. -/
theorem stepWithDraw?_move {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw dst src : ℕ} (h : P.code[st.core.pc]? = some (.base (.move dst src)))
    (hsrc : src < P.numRegs) (hdst : dst < P.numRegs) (hval : st.core.regs src < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          regs := Function.update st.core.regs dst (st.core.regs src) } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?, PaperLib.Computability.WordRAM.putReg,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, hsrc, hdst, hval]

/-- Single-step rule for `.base (.add dst r1 r2)` in `stepWithDraw?`. -/
theorem stepWithDraw?_add {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw dst r1 r2 : ℕ} (h : P.code[st.core.pc]? = some (.base (.add dst r1 r2)))
    (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs) (hdst : dst < P.numRegs)
    (hval : st.core.regs r1 + st.core.regs r2 < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          regs := Function.update st.core.regs dst (st.core.regs r1 + st.core.regs r2) } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?, PaperLib.Computability.WordRAM.putReg,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, hr1, hr2, hdst, hval]

/-- Single-step rule for `.base (.sub dst r1 r2)` in `stepWithDraw?`. -/
theorem stepWithDraw?_sub {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw dst r1 r2 : ℕ} (h : P.code[st.core.pc]? = some (.base (.sub dst r1 r2)))
    (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs) (hle : st.core.regs r2 ≤ st.core.regs r1)
    (hdst : dst < P.numRegs) (hval : st.core.regs r1 - st.core.regs r2 < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          regs := Function.update st.core.regs dst (st.core.regs r1 - st.core.regs r2) } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?, PaperLib.Computability.WordRAM.putReg,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, hr1, hr2, hle, hdst, hval]

/-- Single-step rule for `.base (.loadInd dst addrReg)` in `stepWithDraw?`. -/
theorem stepWithDraw?_loadInd {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw dst addrReg : ℕ} (h : P.code[st.core.pc]? = some (.base (.loadInd dst addrReg)))
    (ha : addrReg < P.numRegs) (haddr : st.core.regs addrReg < wordBound)
    (hdst : dst < P.numRegs) (hval : st.core.mem (st.core.regs addrReg) < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          regs := Function.update st.core.regs dst (st.core.mem (st.core.regs addrReg)) } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?, PaperLib.Computability.WordRAM.putReg,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, ha, haddr, hdst, hval]

/-- Single-step rule for `.base (.storeInd addrReg valReg)` in `stepWithDraw?`. -/
theorem stepWithDraw?_storeInd {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw addrReg valReg : ℕ}
    (h : P.code[st.core.pc]? = some (.base (.storeInd addrReg valReg)))
    (ha : addrReg < P.numRegs) (hv : valReg < P.numRegs)
    (haddr : st.core.regs addrReg < wordBound) (hval : st.core.regs valReg < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          mem := Function.update st.core.mem (st.core.regs addrReg) (st.core.regs valReg) } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, ha, hv, haddr, hval]

/-- Single-step rule for `.base (.jump tgt)` in `stepWithDraw?`. -/
theorem stepWithDraw?_jump {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw tgt : ℕ} (h : P.code[st.core.pc]? = some (.base (.jump tgt)))
    (htgt : tgt < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with core := { st.core with pc := tgt } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, htgt]

/-- Single-step rule for `.base (.jumpIfLt r1 r2 tgt)` when the comparison holds. -/
theorem stepWithDraw?_jumpIfLt_lt {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw r1 r2 tgt : ℕ} (h : P.code[st.core.pc]? = some (.base (.jumpIfLt r1 r2 tgt)))
    (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs) (hlt : st.core.regs r1 < st.core.regs r2)
    (htgt : tgt < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with core := { st.core with pc := tgt } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, hr1, hr2, hlt, htgt]

/-- Single-step rule for `.base (.jumpIfLt r1 r2 tgt)` when the comparison fails. -/
theorem stepWithDraw?_jumpIfLt_ge {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw r1 r2 tgt : ℕ} (h : P.code[st.core.pc]? = some (.base (.jumpIfLt r1 r2 tgt)))
    (hr1 : r1 < P.numRegs) (hr2 : r2 < P.numRegs) (hle : ¬ st.core.regs r1 < st.core.regs r2) :
    stepWithDraw? wordBound P st draw =
      some { st with core := { st.core with pc := st.core.pc + 1 } } := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h, hr1, hr2, hle]

/-- Single-step rule for `.base .halt` in `stepWithDraw?`. -/
theorem stepWithDraw?_halt {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {draw : ℕ} (h : P.code[st.core.pc]? = some (.base .halt)) :
    stepWithDraw? wordBound P st draw = some st := by
  rw [stepWithDraw?_base h]
  simp [PaperLib.Computability.WordRAM.step?,
    WordRAMRandProgram.toWordRAM_code_getElem?_base h]

/-- Valid single-step rule for `.sampleUnif dst boundReg` in `stepWithDraw?`. -/
theorem stepWithDraw?_sampleUnif_pos {wordBound : ℕ} {P : WordRAMRandProgram}
    {st : WordRAMRandState} {draw dst boundReg : ℕ}
    (h : P.code[st.core.pc]? = some (.sampleUnif dst boundReg))
    (hcond : boundReg < P.numRegs ∧ dst < P.numRegs ∧ 0 < st.core.regs boundReg ∧
      st.core.regs boundReg ≤ wordBound ∧ draw < st.core.regs boundReg) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with
          pc := st.core.pc + 1
          regs := Function.update st.core.regs dst draw } } := by
  simp [stepWithDraw?, h, hcond]

/-- Trapping single-step rule for `.sampleUnif dst boundReg` in `stepWithDraw?`. -/
theorem stepWithDraw?_sampleUnif_neg {wordBound : ℕ} {P : WordRAMRandProgram}
    {st : WordRAMRandState} {draw dst boundReg : ℕ}
    (h : P.code[st.core.pc]? = some (.sampleUnif dst boundReg))
    (hcond : ¬ (boundReg < P.numRegs ∧ dst < P.numRegs ∧ 0 < st.core.regs boundReg ∧
      st.core.regs boundReg ≤ wordBound ∧ draw < st.core.regs boundReg)) :
    stepWithDraw? wordBound P st draw = none := by
  simp [stepWithDraw?, h, hcond]

/-- Valid single-step rule for `.emitPair r1 r2` in `stepWithDraw?`. -/
theorem stepWithDraw?_emitPair_pos {wordBound : ℕ} {P : WordRAMRandProgram}
    {st : WordRAMRandState} {draw r1 r2 : ℕ}
    (h : P.code[st.core.pc]? = some (.emitPair r1 r2))
    (hcond : r1 < P.numRegs ∧ r2 < P.numRegs ∧
      st.core.regs r1 < wordBound ∧ st.core.regs r2 < wordBound) :
    stepWithDraw? wordBound P st draw =
      some { st with
        core := { st.core with pc := st.core.pc + 1 }
        stream := st.stream ++ [(st.core.regs r1, st.core.regs r2)] } := by
  simp [stepWithDraw?, h, hcond]

/-- Trapping single-step rule for `.emitPair r1 r2` in `stepWithDraw?`. -/
theorem stepWithDraw?_emitPair_neg {wordBound : ℕ} {P : WordRAMRandProgram}
    {st : WordRAMRandState} {draw r1 r2 : ℕ}
    (h : P.code[st.core.pc]? = some (.emitPair r1 r2))
    (hcond : ¬ (r1 < P.numRegs ∧ r2 < P.numRegs ∧
      st.core.regs r1 < wordBound ∧ st.core.regs r2 < wordBound)) :
    stepWithDraw? wordBound P st draw = none := by
  simp [stepWithDraw?, h, hcond]

/-- Uniform probability mass function on `Fin m` for `0 < m`. -/
@[expose] noncomputable def unifFinPMF (m : ℕ) (hm : 0 < m) : PMF (Fin m) :=
  PMF.ofFintype (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
      (ENNReal.natCast_ne_top m))

/-- Unfolding identity for `unifFinPMF`. -/
theorem unifFinPMF_def (m : ℕ) (hm : 0 < m) (x : Fin m) :
    unifFinPMF m hm x = (m : ℝ≥0∞)⁻¹ := by
  simp [unifFinPMF]

/-- Pointwise evaluation of `unifFinPMF`. -/
@[simp] theorem unifFinPMF_apply {m : ℕ} (hm : 0 < m) (x : Fin m) :
    unifFinPMF m hm x = (m : ℝ≥0∞)⁻¹ := by
  simp [unifFinPMF]

/-- Single-step randomized transition on `WordRAMRandState`: `.sampleUnif dst boundReg` draws
uniformly from `{0, ..., regs boundReg - 1}` in unit time, while `.base` and `.emitPair` execute
deterministically via `stepWithDraw?`. -/
@[expose] noncomputable def randStepPMF (wordBound : ℕ) (P : WordRAMRandProgram)
    (st : WordRAMRandState) : PMF (Option WordRAMRandState) :=
  match P.code[st.core.pc]? with
  | some (.sampleUnif dst boundReg) =>
    if h : boundReg < P.numRegs ∧ dst < P.numRegs ∧ 0 < st.core.regs boundReg ∧
        st.core.regs boundReg ≤ wordBound then
      (unifFinPMF (st.core.regs boundReg) h.2.2.1).map
        (fun x ↦ stepWithDraw? wordBound P st x.val)
    else
      PMF.pure none
  | _ => PMF.pure (stepWithDraw? wordBound P st 0)

/-- Unfolding identity for `randStepPMF`. -/
theorem randStepPMF_def (wordBound : ℕ) (P : WordRAMRandProgram) (st : WordRAMRandState) :
    randStepPMF wordBound P st =
      match P.code[st.core.pc]? with
      | some (.sampleUnif dst boundReg) =>
        if h : boundReg < P.numRegs ∧ dst < P.numRegs ∧ 0 < st.core.regs boundReg ∧
            st.core.regs boundReg ≤ wordBound then
          (unifFinPMF (st.core.regs boundReg) h.2.2.1).map
            (fun x ↦ stepWithDraw? wordBound P st x.val)
        else
          PMF.pure none
      | _ => PMF.pure (stepWithDraw? wordBound P st 0) := rfl

/-- On `.base` instructions, `randStepPMF` reduces to `PMF.pure (stepWithDraw? ...)`. -/
theorem randStepPMF_base {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {i : PaperLib.Computability.WordRAM.Instr} (h : P.code[st.core.pc]? = some (.base i)) :
    randStepPMF wordBound P st = PMF.pure (stepWithDraw? wordBound P st 0) := by
  simp [randStepPMF, h]

/-- On `.emitPair` instructions, `randStepPMF` reduces to `PMF.pure (stepWithDraw? ...)`. -/
theorem randStepPMF_emitPair {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    {r1 r2 : ℕ} (h : P.code[st.core.pc]? = some (.emitPair r1 r2)) :
    randStepPMF wordBound P st = PMF.pure (stepWithDraw? wordBound P st 0) := by
  simp [randStepPMF, h]

/-- On valid `.sampleUnif` instructions, `randStepPMF` reduces to a uniform `PMF.map` over
`Fin (st.core.regs boundReg)`. -/
theorem randStepPMF_sampleUnif_pos {wordBound : ℕ} {P : WordRAMRandProgram}
    {st : WordRAMRandState} {dst boundReg : ℕ}
    (h : P.code[st.core.pc]? = some (.sampleUnif dst boundReg))
    (hcond : boundReg < P.numRegs ∧ dst < P.numRegs ∧ 0 < st.core.regs boundReg ∧
      st.core.regs boundReg ≤ wordBound) :
    randStepPMF wordBound P st =
      (unifFinPMF (st.core.regs boundReg) hcond.2.2.1).map (fun x ↦
        some { st with
          core := { st.core with
            pc := st.core.pc + 1
            regs := Function.update st.core.regs dst x.val } }) := by
  rw [randStepPMF_def, h]
  dsimp only
  split_ifs
  congr 1; funext x
  exact stepWithDraw?_sampleUnif_pos h ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, x.isLt⟩

/-- Substitution-friendly form of `randStepPMF_sampleUnif_pos` taking `st.core.regs boundReg = n`.
-/
theorem randStepPMF_sampleUnif_pos_val {wordBound : ℕ} {P : WordRAMRandProgram}
    {st : WordRAMRandState} {dst boundReg n : ℕ}
    (h : P.code[st.core.pc]? = some (.sampleUnif dst boundReg))
    (hbound : boundReg < P.numRegs) (hdst : dst < P.numRegs)
    (hval : st.core.regs boundReg = n) (hpos : 0 < n) (hle : n ≤ wordBound) :
    randStepPMF wordBound P st =
      (unifFinPMF n hpos).map (fun x ↦
        some { st with
          core := { st.core with
            pc := st.core.pc + 1
            regs := Function.update st.core.regs dst x.val } }) := by
  subst hval
  exact randStepPMF_sampleUnif_pos h ⟨hbound, hdst, hpos, hle⟩

/-- Execute up to `t` unit-cost steps of `P` under `wordBound`, stopping immediately once
`P.IsHalted` holds. -/
@[expose] noncomputable def runStepsPMF (wordBound : ℕ) (P : WordRAMRandProgram) :
    ℕ → WordRAMRandState → PMF (Option WordRAMRandState)
  | 0, st => PMF.pure (some st)
  | t + 1, st =>
    if P.IsHalted st then PMF.pure (some st)
    else (randStepPMF wordBound P st).bind fun o ↦
      match o with
      | none => PMF.pure none
      | some st' => runStepsPMF wordBound P t st'

/-- Zero-step randomized execution returns `PMF.pure (some st)`. -/
@[simp] theorem runStepsPMF_zero (wordBound : ℕ) (P : WordRAMRandProgram) (st : WordRAMRandState) :
    runStepsPMF wordBound P 0 st = PMF.pure (some st) := rfl

/-- One-step unfolding equation for `runStepsPMF`. -/
theorem runStepsPMF_succ (wordBound : ℕ) (P : WordRAMRandProgram) (t : ℕ)
    (st : WordRAMRandState) :
    runStepsPMF wordBound P (t + 1) st =
      if P.IsHalted st then PMF.pure (some st)
      else (randStepPMF wordBound P st).bind fun o ↦
        match o with
        | none => PMF.pure none
        | some st' => runStepsPMF wordBound P t st' := rfl

/-- Halted states are fixed points of `runStepsPMF` for every step budget `t`. -/
theorem runStepsPMF_of_isHalted {wordBound : ℕ} {P : WordRAMRandProgram} {st : WordRAMRandState}
    (h : P.IsHalted st) (t : ℕ) : runStepsPMF wordBound P t st = PMF.pure (some st) := by
  cases t with
  | zero => rfl
  | succ t => simp [runStepsPMF_succ, h]

/-- Sequential composition of randomized step budgets in `runStepsPMF`. -/
theorem runStepsPMF_add (wordBound : ℕ) (P : WordRAMRandProgram) (t₁ t₂ : ℕ)
    (st : WordRAMRandState) :
    runStepsPMF wordBound P (t₁ + t₂) st =
      (runStepsPMF wordBound P t₁ st).bind fun o ↦
        match o with
        | none => PMF.pure none
        | some st' => runStepsPMF wordBound P t₂ st' := by
  induction t₁ generalizing st with
  | zero => simp [runStepsPMF_zero]
  | succ t₁ ih =>
    rw [Nat.succ_add, runStepsPMF_succ, runStepsPMF_succ]
    by_cases hhalt : P.IsHalted st
    · simp only [hhalt, ↓reduceIte, PMF.pure_bind]
      exact (runStepsPMF_of_isHalted hhalt t₂).symm
    · simp only [hhalt, ↓reduceIte, PMF.bind_bind]
      congr 1; funext o
      cases o with
      | none => simp
      | some st' => exact ih st'

/-- Advance `runStepsPMF` across a deterministic single-step transition. -/
theorem runStepsPMF_step_det {wordBound : ℕ} {P : WordRAMRandProgram}
    {st st' : WordRAMRandState} (hnh : ¬ P.IsHalted st)
    (hstep : randStepPMF wordBound P st = PMF.pure (some st')) (t : ℕ) :
    runStepsPMF wordBound P (t + 1) st = runStepsPMF wordBound P t st' := by
  simp [runStepsPMF_succ, hnh, hstep]

/-- One-step unfolding of `runStepsPMF` at a non-halted state. -/
theorem runStepsPMF_succ_of_not_isHalted {wordBound : ℕ} {P : WordRAMRandProgram}
    {st : WordRAMRandState} (hnh : ¬ P.IsHalted st) (t : ℕ) :
    runStepsPMF wordBound P (t + 1) st =
      (randStepPMF wordBound P st).bind fun o ↦
        match o with
        | none => PMF.pure none
        | some st' => runStepsPMF wordBound P t st' := by
  simp [runStepsPMF_succ, hnh]

/-- Deterministic multi-step execution driven by a step-indexed draw stream `draws : ℕ → ℕ`. -/
@[expose] def runDetWithDraws (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ) :
    ℕ → WordRAMRandState → Option WordRAMRandState
  | 0, st => some st
  | t + 1, st =>
    if P.IsHalted st then some st
    else match stepWithDraw? wordBound P st (draws 0) with
      | none => none
      | some st' => runDetWithDraws wordBound P (fun k ↦ draws (k + 1)) t st'

/-- Zero-step unfolding for `runDetWithDraws`. -/
@[simp] theorem runDetWithDraws_zero (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (st : WordRAMRandState) : runDetWithDraws wordBound P draws 0 st = some st := rfl

/-- Halted states are fixed points of `runDetWithDraws`. -/
theorem runDetWithDraws_of_isHalted {wordBound : ℕ} {P : WordRAMRandProgram} (draws : ℕ → ℕ)
    {st : WordRAMRandState} (h : P.IsHalted st) (t : ℕ) :
    runDetWithDraws wordBound P draws t st = some st := by
  cases t with
  | zero => rfl
  | succ t => simp [runDetWithDraws, h]

/-- One-step unfolding equation for `runDetWithDraws`. -/
theorem runDetWithDraws_succ (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t : ℕ) (st : WordRAMRandState) :
    runDetWithDraws wordBound P draws (t + 1) st =
      if P.IsHalted st then some st
      else match stepWithDraw? wordBound P st (draws 0) with
        | none => none
        | some st' => runDetWithDraws wordBound P (fun k ↦ draws (k + 1)) t st' := rfl

/-- Advance `runDetWithDraws` across a valid single-step transition at a non-halted state. -/
theorem runDetWithDraws_step_some {W : ℕ} {P : WordRAMRandProgram} {draws : ℕ → ℕ}
    {st st' : WordRAMRandState} (hnh : ¬ P.IsHalted st)
    (hstep : stepWithDraw? W P st (draws 0) = some st') (t : ℕ) :
    runDetWithDraws W P draws (t + 1) st =
      runDetWithDraws W P (fun k ↦ draws (k + 1)) t st' := by
  rw [runDetWithDraws]
  simp [hnh, hstep]

/-- Trap `runDetWithDraws` when `stepWithDraw?` returns `none` at a non-halted state. -/
theorem runDetWithDraws_step_none {W : ℕ} {P : WordRAMRandProgram} {draws : ℕ → ℕ}
    {st : WordRAMRandState} (hnh : ¬ P.IsHalted st)
    (hstep : stepWithDraw? W P st (draws 0) = none) (t : ℕ) :
    runDetWithDraws W P draws (t + 1) st = none := by
  rw [runDetWithDraws]
  simp [hnh, hstep]

/-- Indirect memory address read by `st` in one step if `P.code[st.core.pc]?` is `.base (.loadInd)`.
-/
@[expose] def stepRandReadAddr? (P : WordRAMRandProgram) (st : WordRAMRandState) : Option ℕ :=
  match P.code[st.core.pc]? with
  | some (.base (.loadInd _ addrReg)) => some (st.core.regs addrReg)
  | _ => none

/-- `stepRandReadAddr?` returns `some (st.core.regs addrReg)` at `.base (.loadInd dst addrReg)`. -/
theorem stepRandReadAddr?_loadInd {P : WordRAMRandProgram} {st : WordRAMRandState}
    {dst addrReg : ℕ} (h : P.code[st.core.pc]? = some (.base (.loadInd dst addrReg))) :
    stepRandReadAddr? P st = some (st.core.regs addrReg) := by
  simp [stepRandReadAddr?, h]

/-- `stepRandReadAddr?` returns `none` when the current instruction is not `.base (.loadInd _ _)`.
-/
theorem stepRandReadAddr?_ne_loadInd {P : WordRAMRandProgram} {st : WordRAMRandState}
    (h : ∀ dst addrReg, P.code[st.core.pc]? ≠ some (.base (.loadInd dst addrReg))) :
    stepRandReadAddr? P st = none := by
  unfold stepRandReadAddr?
  cases hcode : P.code[st.core.pc]? with
  | none => rfl
  | some instr =>
    cases instr with
    | base i =>
      cases i with
      | loadInd dst addrReg => exact absurd hcode (h dst addrReg)
      | _ => rfl
    | _ => rfl

/-- Indirect memory address written by `st` in one step if `P.code[st.core.pc]?` is
`.base (.storeInd)`. -/
@[expose] def stepRandWriteAddr? (P : WordRAMRandProgram) (st : WordRAMRandState) : Option ℕ :=
  match P.code[st.core.pc]? with
  | some (.base (.storeInd addrReg _)) => some (st.core.regs addrReg)
  | _ => none

/-- `stepRandWriteAddr?` returns `some (st.core.regs addrReg)` at `.base (.storeInd addrReg v)`. -/
theorem stepRandWriteAddr?_storeInd {P : WordRAMRandProgram} {st : WordRAMRandState}
    {addrReg valReg : ℕ} (h : P.code[st.core.pc]? = some (.base (.storeInd addrReg valReg))) :
    stepRandWriteAddr? P st = some (st.core.regs addrReg) := by
  simp [stepRandWriteAddr?, h]

/-- `stepRandWriteAddr?` returns `none` when the current instruction is not
`.base (.storeInd _ _)`. -/
theorem stepRandWriteAddr?_ne_storeInd {P : WordRAMRandProgram} {st : WordRAMRandState}
    (h : ∀ addrReg valReg, P.code[st.core.pc]? ≠ some (.base (.storeInd addrReg valReg))) :
    stepRandWriteAddr? P st = none := by
  unfold stepRandWriteAddr?
  cases hcode : P.code[st.core.pc]? with
  | none => rfl
  | some instr =>
    cases instr with
    | base i =>
      cases i with
      | storeInd addrReg valReg => exact absurd hcode (h addrReg valReg)
      | _ => rfl
    | _ => rfl

/-- Memory addresses read during up to `t` steps under `draws`. -/
@[expose] def randReadAddresses (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ) :
    ℕ → WordRAMRandState → Finset ℕ
  | 0, _ => ∅
  | t + 1, st =>
    if P.IsHalted st then ∅
    else (match stepRandReadAddr? P st with | some a => {a} | none => ∅) ∪
      match stepWithDraw? wordBound P st (draws 0) with
      | some st' => randReadAddresses wordBound P (fun k ↦ draws (k + 1)) t st'
      | none => ∅

/-- Zero-step unfolding for `randReadAddresses`. -/
@[simp] theorem randReadAddresses_zero (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (st : WordRAMRandState) : randReadAddresses wordBound P draws 0 st = ∅ := rfl

/-- One-step unfolding for `randReadAddresses`. -/
theorem randReadAddresses_succ (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t : ℕ) (st : WordRAMRandState) :
    randReadAddresses wordBound P draws (t + 1) st =
      if P.IsHalted st then ∅
      else (match stepRandReadAddr? P st with | some a => {a} | none => ∅) ∪
        match stepWithDraw? wordBound P st (draws 0) with
        | some st' => randReadAddresses wordBound P (fun k ↦ draws (k + 1)) t st'
        | none => ∅ := rfl

/-- Advance `randReadAddresses` across a non-reading transition. -/
theorem randReadAddresses_step_some {W : ℕ} {P : WordRAMRandProgram} {draws : ℕ → ℕ}
    {st st' : WordRAMRandState} (hnh : ¬ P.IsHalted st)
    (hstep : stepWithDraw? W P st (draws 0) = some st')
    (hr : stepRandReadAddr? P st = none) (t : ℕ) :
    randReadAddresses W P draws (t + 1) st =
      randReadAddresses W P (fun k ↦ draws (k + 1)) t st' := by
  rw [randReadAddresses]
  simp [hnh, hr, hstep]

/-- Advance `randReadAddresses` across an indirect-load transition. -/
theorem randReadAddresses_step_loadInd {W : ℕ} {P : WordRAMRandProgram} {draws : ℕ → ℕ}
    {st st' : WordRAMRandState} (hnh : ¬ P.IsHalted st)
    (hstep : stepWithDraw? W P st (draws 0) = some st')
    {a : ℕ} (hr : stepRandReadAddr? P st = some a) (t : ℕ) :
    randReadAddresses W P draws (t + 1) st =
      {a} ∪ randReadAddresses W P (fun k ↦ draws (k + 1)) t st' := by
  rw [randReadAddresses]
  simp [hnh, hr, hstep]

/-- Memory addresses written during up to `t` steps under `draws`. -/
@[expose] def randWriteAddresses (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ) :
    ℕ → WordRAMRandState → Finset ℕ
  | 0, _ => ∅
  | t + 1, st =>
    if P.IsHalted st then ∅
    else (match stepRandWriteAddr? P st with | some a => {a} | none => ∅) ∪
      match stepWithDraw? wordBound P st (draws 0) with
      | some st' => randWriteAddresses wordBound P (fun k ↦ draws (k + 1)) t st'
      | none => ∅

/-- Zero-step unfolding for `randWriteAddresses`. -/
@[simp] theorem randWriteAddresses_zero (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (st : WordRAMRandState) : randWriteAddresses wordBound P draws 0 st = ∅ := rfl

/-- One-step unfolding for `randWriteAddresses`. -/
theorem randWriteAddresses_succ (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t : ℕ) (st : WordRAMRandState) :
    randWriteAddresses wordBound P draws (t + 1) st =
      if P.IsHalted st then ∅
      else (match stepRandWriteAddr? P st with | some a => {a} | none => ∅) ∪
        match stepWithDraw? wordBound P st (draws 0) with
        | some st' => randWriteAddresses wordBound P (fun k ↦ draws (k + 1)) t st'
        | none => ∅ := rfl

/-- Advance `randWriteAddresses` across a non-writing transition. -/
theorem randWriteAddresses_step_some {W : ℕ} {P : WordRAMRandProgram} {draws : ℕ → ℕ}
    {st st' : WordRAMRandState} (hnh : ¬ P.IsHalted st)
    (hstep : stepWithDraw? W P st (draws 0) = some st')
    (hw : stepRandWriteAddr? P st = none) (t : ℕ) :
    randWriteAddresses W P draws (t + 1) st =
      randWriteAddresses W P (fun k ↦ draws (k + 1)) t st' := by
  rw [randWriteAddresses]
  simp [hnh, hw, hstep]

/-- Advance `randWriteAddresses` across an indirect-store transition. -/
theorem randWriteAddresses_step_storeInd {W : ℕ} {P : WordRAMRandProgram} {draws : ℕ → ℕ}
    {st st' : WordRAMRandState} (hnh : ¬ P.IsHalted st)
    (hstep : stepWithDraw? W P st (draws 0) = some st')
    {a : ℕ} (hw : stepRandWriteAddr? P st = some a) (t : ℕ) :
    randWriteAddresses W P draws (t + 1) st =
      {a} ∪ randWriteAddresses W P (fun k ↦ draws (k + 1)) t st' := by
  rw [randWriteAddresses]
  simp [hnh, hw, hstep]

/-- Total memory addresses accessed (read or written) during up to `t` steps under `draws`. -/
@[expose] def randAccessedAddresses (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t : ℕ) (st : WordRAMRandState) : Finset ℕ :=
  randReadAddresses wordBound P draws t st ∪ randWriteAddresses wordBound P draws t st

/-- Unfolding identity for `randAccessedAddresses`. -/
theorem randAccessedAddresses_def (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t : ℕ) (st : WordRAMRandState) :
    randAccessedAddresses wordBound P draws t st =
      randReadAddresses wordBound P draws t st ∪
        randWriteAddresses wordBound P draws t st := rfl

/-- Any program without `.base (.storeInd _ _)` instructions writes zero memory cells on every
trace. -/
theorem randWriteAddresses_eq_empty_of_no_store {wordBound : ℕ} {P : WordRAMRandProgram}
    (hno : ∀ a v, WordRAMRandInstr.base (.storeInd a v) ∉ P.code) (draws : ℕ → ℕ) :
    ∀ (t : ℕ) (st : WordRAMRandState), randWriteAddresses wordBound P draws t st = ∅ := by
  intro t
  induction t generalizing draws with
  | zero => intro st; rfl
  | succ t ih =>
    intro st
    simp only [randWriteAddresses]
    split_ifs
    · rfl
    · have hsw : stepRandWriteAddr? P st = none := by
        unfold stepRandWriteAddr?
        cases hcode : P.code[st.core.pc]? with
        | none => rfl
        | some instr =>
          cases instr with
          | base i =>
            cases i with
            | storeInd a v => exact absurd (List.mem_of_getElem? hcode) (hno a v)
            | _ => rfl
          | _ => rfl
      rw [hsw]
      cases stepWithDraw? wordBound P st (draws 0) with
      | none => simp
      | some st' => simp [ih]

/-- Halted states read no additional memory addresses. -/
theorem randReadAddresses_of_isHalted {wordBound : ℕ} {P : WordRAMRandProgram}
    (draws : ℕ → ℕ) {st : WordRAMRandState} (h : P.IsHalted st) (t : ℕ) :
    randReadAddresses wordBound P draws t st = ∅ := by
  cases t with
  | zero => rfl
  | succ t => simp [randReadAddresses, h]

/-- Halted states write no additional memory addresses. -/
theorem randWriteAddresses_of_isHalted {wordBound : ℕ} {P : WordRAMRandProgram}
    (draws : ℕ → ℕ) {st : WordRAMRandState} (h : P.IsHalted st) (t : ℕ) :
    randWriteAddresses wordBound P draws t st = ∅ := by
  cases t with
  | zero => rfl
  | succ t => simp [randWriteAddresses, h]

/-- Sequential composition of `runDetWithDraws`. -/
theorem runDetWithDraws_add (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t₁ t₂ : ℕ) (st : WordRAMRandState) :
    runDetWithDraws wordBound P draws (t₁ + t₂) st =
      match runDetWithDraws wordBound P draws t₁ st with
      | none => none
      | some st' => runDetWithDraws wordBound P (fun k ↦ draws (k + t₁)) t₂ st' := by
  induction t₁ generalizing draws st with
  | zero => simp [runDetWithDraws]
  | succ t₁ ih =>
    rw [Nat.succ_add, runDetWithDraws, runDetWithDraws]
    by_cases hhalt : P.IsHalted st
    · simp only [hhalt, ↓reduceIte]
      exact (runDetWithDraws_of_isHalted _ hhalt t₂).symm
    · simp only [hhalt, ↓reduceIte]
      cases hstep : stepWithDraw? wordBound P st (draws 0) with
      | none => rfl
      | some st' =>
        dsimp only
        rw [ih (fun k ↦ draws (k + 1)) st']
        have hadd : (fun k ↦ draws (k + t₁ + 1)) = (fun k ↦ draws (k + (t₁ + 1))) :=
          funext fun k ↦ by ring_nf
        rw [hadd]

/-- Sequential composition of `randReadAddresses`. -/
theorem randReadAddresses_add (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t₁ t₂ : ℕ) (st : WordRAMRandState) :
    randReadAddresses wordBound P draws (t₁ + t₂) st =
      randReadAddresses wordBound P draws t₁ st ∪
        match runDetWithDraws wordBound P draws t₁ st with
        | none => ∅
        | some st' => randReadAddresses wordBound P (fun k ↦ draws (k + t₁)) t₂ st' := by
  induction t₁ generalizing draws st with
  | zero => simp [randReadAddresses, runDetWithDraws]
  | succ t₁ ih =>
    rw [Nat.succ_add, randReadAddresses, randReadAddresses, runDetWithDraws]
    by_cases hhalt : P.IsHalted st
    · simp only [hhalt, ↓reduceIte]
      rw [randReadAddresses_of_isHalted _ hhalt, Finset.empty_union]
    · simp only [hhalt, ↓reduceIte]
      cases hstep : stepWithDraw? wordBound P st (draws 0) with
      | none => simp
      | some st' =>
        dsimp only
        rw [ih (fun k ↦ draws (k + 1)) st', Finset.union_assoc]
        have hadd : (fun k ↦ draws (k + t₁ + 1)) = (fun k ↦ draws (k + (t₁ + 1))) :=
          funext fun k ↦ by ring_nf
        rw [hadd]

/-- Sequential composition of `randWriteAddresses`. -/
theorem randWriteAddresses_add (wordBound : ℕ) (P : WordRAMRandProgram) (draws : ℕ → ℕ)
    (t₁ t₂ : ℕ) (st : WordRAMRandState) :
    randWriteAddresses wordBound P draws (t₁ + t₂) st =
      randWriteAddresses wordBound P draws t₁ st ∪
        match runDetWithDraws wordBound P draws t₁ st with
        | none => ∅
        | some st' => randWriteAddresses wordBound P (fun k ↦ draws (k + t₁)) t₂ st' := by
  induction t₁ generalizing draws st with
  | zero => simp [randWriteAddresses, runDetWithDraws]
  | succ t₁ ih =>
    rw [Nat.succ_add, randWriteAddresses, randWriteAddresses, runDetWithDraws]
    by_cases hhalt : P.IsHalted st
    · simp only [hhalt, ↓reduceIte]
      rw [randWriteAddresses_of_isHalted _ hhalt, Finset.empty_union]
    · simp only [hhalt, ↓reduceIte]
      cases hstep : stepWithDraw? wordBound P st (draws 0) with
      | none => simp
      | some st' =>
        dsimp only
        rw [ih (fun k ↦ draws (k + 1)) st', Finset.union_assoc]
        have hadd : (fun k ↦ draws (k + t₁ + 1)) = (fun k ↦ draws (k + (t₁ + 1))) :=
          funext fun k ↦ by ring_nf
        rw [hadd]

/-- Word bit-width `max 5 (Nat.clog 2 (n + 1))` for young-age size `n`, ensuring $O(\log n)$-bit
words capable of holding all indices, vertex labels, and program addresses. -/
@[expose] def youngAgeWordBits (n : ℕ) : ℕ := max 5 (Nat.clog 2 (n + 1))

/-- Machine word bound $2^{\mathrm{youngAgeWordBits}\,n}$ for young-age size `n`. -/
@[expose] def youngAgeWordBound (n : ℕ) : ℕ := 2 ^ youngAgeWordBits n

/-- Every young-age word bound is at least `32` (sufficient for all instruction jump targets). -/
theorem thirtyTwo_le_youngAgeWordBound (n : ℕ) : 32 ≤ youngAgeWordBound n := by
  calc (32 : ℕ) = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ youngAgeWordBits n := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

/-- Every vertex index `≤ n` fits strictly below `youngAgeWordBound n`. -/
theorem lt_youngAgeWordBound (n : ℕ) : n < youngAgeWordBound n := by
  have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
  have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ youngAgeWordBound n :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

/-- The young-age word bit-width satisfies $\Theta(\log n)$ (and in particular $O(\log n)$). -/
theorem youngAgeWordBits_isTheta_log :
    Computability.IsTheta (fun n : ℕ ↦ (youngAgeWordBits n : ℝ))
      (fun n : ℕ ↦ Real.log n) := by
  refine Computability.isTheta_iff_exists_pos.mpr
    ⟨1 / Real.log 2, by positivity, 9 / Real.log 2, by positivity, 2, fun n hn ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_nonneg : 0 ≤ Real.log n := le_trans hlog2_pos.le hlog2_le
  have hbits_nonneg : 0 ≤ (youngAgeWordBits n : ℝ) := Nat.cast_nonneg _
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (youngAgeWordBits n : ℝ) := by
    have hlt : n < youngAgeWordBound n := lt_youngAgeWordBound n
    have hcast : (n : ℝ) ≤ (2 : ℝ) ^ youngAgeWordBits n := by exact_mod_cast hlt.le
    simpa [Real.rpow_natCast] using hcast
  have hlower : (1 / Real.log 2) * |Real.log n| ≤ |(youngAgeWordBits n : ℝ)| := by
    rw [abs_of_nonneg hlogn_nonneg, abs_of_nonneg hbits_nonneg]
    have hlog_pow : Real.log n ≤ Real.log ((2 : ℝ) ^ (youngAgeWordBits n : ℝ)) :=
      Real.log_le_log hn_pos hpow
    rw [Real.log_rpow (by norm_num)] at hlog_pow
    rw [one_div, inv_mul_le_iff₀ hlog2_pos]
    linarith
  have hclog : (Nat.clog 2 (n + 1) : ℝ) ≤ (2 / Real.log 2) * Real.log (n + 1 : ℕ) :=
    PaperLib.Complexity.cast_clog_two_le_mul_log (by omega : 2 ≤ n + 1)
  have hlog_succ : Real.log (n + 1 : ℕ) ≤ 2 * Real.log n := by
    have hle : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    linarith
  have hupper : |(youngAgeWordBits n : ℝ)| ≤ (9 / Real.log 2) * |Real.log n| := by
    rw [abs_of_nonneg hbits_nonneg, abs_of_nonneg hlogn_nonneg]
    have hmax : (youngAgeWordBits n : ℝ) ≤ 5 + (Nat.clog 2 (n + 1) : ℝ) := by
      exact_mod_cast (show max 5 (Nat.clog 2 (n + 1)) ≤ 5 + Nat.clog 2 (n + 1) by omega)
    have h5 : (5 : ℝ) ≤ (5 / Real.log 2) * Real.log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; nlinarith
    have hclog_le : (Nat.clog 2 (n + 1) : ℝ) ≤ (4 / Real.log 2) * Real.log n := by
      calc (Nat.clog 2 (n + 1) : ℝ) ≤ (2 / Real.log 2) * Real.log (n + 1 : ℕ) := hclog
        _ ≤ (2 / Real.log 2) * (2 * Real.log n) :=
          mul_le_mul_of_nonneg_left hlog_succ (by positivity)
        _ = (4 / Real.log 2) * Real.log n := by ring
    calc (youngAgeWordBits n : ℝ)
        ≤ 5 + (Nat.clog 2 (n + 1) : ℝ) := hmax
      _ ≤ (5 / Real.log 2) * Real.log n + (4 / Real.log 2) * Real.log n := add_le_add h5 hclog_le
      _ = (9 / Real.log 2) * Real.log n := by ring
  exact ⟨hlower, hupper⟩

/-- The young-age word bit-width is $O(\log n)$. -/
theorem youngAgeWordBits_isBigO_log :
    Computability.IsBigO (fun n : ℕ ↦ (youngAgeWordBits n : ℝ)) (fun n : ℕ ↦ Real.log n) :=
  youngAgeWordBits_isTheta_log.isBigO

/-- Uniform product `PMF` of one sample pair `(u, r) : Fin (m + 2) × Fin (m + 1)`. -/
@[expose] noncomputable def stepPairPMF (m : ℕ) : PMF (Fin (m + 2) × Fin (m + 1)) :=
  (unifFinPMF (m + 2) (by omega)).bind fun u ↦
    (unifFinPMF (m + 1) (by omega)).map fun r ↦ (u, r)

/-- Unfolding identity for `stepPairPMF`. -/
theorem stepPairPMF_def (m : ℕ) :
    stepPairPMF m =
      (unifFinPMF (m + 2) (by omega)).bind fun u ↦
        (unifFinPMF (m + 1) (by omega)).map fun r ↦ (u, r) := rfl

/-- Pointwise mass of `stepPairPMF`. -/
theorem stepPairPMF_apply (m : ℕ) (s : Fin (m + 2) × Fin (m + 1)) :
    stepPairPMF m s = ((m + 2 : ℝ≥0∞)⁻¹ * (m + 1 : ℝ≥0∞)⁻¹) := by
  rw [stepPairPMF, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single_of_mem s.1 (Finset.mem_univ _)]
  · rw [unifFinPMF_apply, PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single_of_mem s.2 (Finset.mem_univ _)]
    · simp
    · intro r _ hr
      have hne : s ≠ (s.1, r) := fun h ↦ hr (congrArg Prod.snd h).symm
      simp [hne]
  · intro u _ hu
    have hmap : ((unifFinPMF (m + 1) (by omega)).map fun r ↦ (u, r)) s = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : s ≠ (u, r) := fun h ↦ hu (by rw [h])
      simp [hne]
    simp [hmap]

/-- Append one sample pair at index `m` to a length-`m` prefix of sample pairs. -/
@[expose] def snocSample {m : ℕ}
    (samples : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1))
    (s : Fin (m + 2) × Fin (m + 1)) :
    ∀ k : Fin (m + 1), Fin (k.val + 2) × Fin (k.val + 1) :=
  fun k ↦ if h : k.val < m then samples ⟨k.val, h⟩
    else (Fin.cast (by omega) s.1, Fin.cast (by omega) s.2)

/-- Evaluating `snocSample` at a `castSucc` index returns the prefix entry. -/
@[simp] theorem snocSample_castSucc {m : ℕ}
    (samples : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1))
    (s : Fin (m + 2) × Fin (m + 1)) (k : Fin m) :
    snocSample samples s k.castSucc = samples k := by
  simp [snocSample, k.isLt]

/-- First coordinate of `snocSample` at `Fin.last m`. -/
theorem snocSample_last_fst {m : ℕ}
    (samples : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1))
    (s : Fin (m + 2) × Fin (m + 1)) :
    (snocSample samples s (Fin.last m)).1.val = s.1.val := by
  simp [snocSample]

/-- Second coordinate of `snocSample` at `Fin.last m`. -/
theorem snocSample_last_snd {m : ℕ}
    (samples : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1))
    (s : Fin (m + 2) × Fin (m + 1)) :
    (snocSample samples s (Fin.last m)).2.val = s.2.val := by
  simp [snocSample]

/-- Evaluating `snocSample` at `Fin.last m` returns the appended sample pair `s`. -/
@[simp] theorem snocSample_last {m : ℕ}
    (samples : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1))
    (s : Fin (m + 2) × Fin (m + 1)) :
    snocSample samples s (Fin.last m) = s := by
  ext <;> simp [snocSample]

/-- Product `PMF` over `m` independent sample pairs `(Fin (k + 2) × Fin (k + 1))`. -/
@[expose] noncomputable def piStepPairPMF :
    (m : ℕ) → PMF (∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1))
  | 0 => PMF.pure (fun k ↦ Fin.elim0 k)
  | m + 1 => (piStepPairPMF m).bind fun samples ↦
      (stepPairPMF m).map fun s ↦ snocSample samples s

/-- Zero-length unfolding identity for `piStepPairPMF`. -/
theorem piStepPairPMF_zero :
    piStepPairPMF 0 = PMF.pure (fun k ↦ Fin.elim0 k) := rfl

/-- Successor unfolding identity for `piStepPairPMF`. -/
theorem piStepPairPMF_succ (m : ℕ) :
    piStepPairPMF (m + 1) = (piStepPairPMF m).bind fun samples ↦
      (stepPairPMF m).map fun s ↦ snocSample samples s := rfl

/-- Pointwise mass of `piStepPairPMF`. -/
theorem piStepPairPMF_apply (m : ℕ)
    (x : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1)) :
    piStepPairPMF m x = ∏ k : Fin m, ((k.val + 2 : ℝ≥0∞)⁻¹ * (k.val + 1 : ℝ≥0∞)⁻¹) := by
  induction m with
  | zero =>
    have hx : x = fun k ↦ Fin.elim0 k := by funext k; exact Fin.elim0 k
    subst hx
    simp [piStepPairPMF]
  | succ m ih =>
    rw [piStepPairPMF, PMF.bind_apply, tsum_fintype]
    let xPrev : ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1) := fun k ↦ x k.castSucc
    let xLast : Fin (m + 2) × Fin (m + 1) :=
      (Fin.cast (by simp) (x (Fin.last m)).1, Fin.cast (by simp) (x (Fin.last m)).2)
    have hsnoc : snocSample xPrev xLast = x := by
      funext k
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hk | hk
      · have hk' : k = (⟨k.val, hk⟩ : Fin m).castSucc := rfl
        rw [hk', snocSample_castSucc]
      · have hk' : k = Fin.last m := Fin.ext hk
        rw [hk']; ext <;> simp [snocSample, xLast]
    rw [Finset.sum_eq_single_of_mem xPrev (Finset.mem_univ _)]
    · rw [ih xPrev, PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single_of_mem xLast (Finset.mem_univ _)]
      · simp [hsnoc, stepPairPMF_apply, Fin.prod_univ_castSucc, Fin.last]
      · intro s _ hs
        have hneq : x ≠ snocSample xPrev s := by
          intro heq
          apply hs
          have h1 := congrArg (fun f ↦ (f (Fin.last m)).1.val) heq
          have h2 := congrArg (fun f ↦ (f (Fin.last m)).2.val) heq
          rw [snocSample_last_fst] at h1
          rw [snocSample_last_snd] at h2
          ext <;> simp [xLast, h1, h2]
        simp [hneq]
    · intro samples _ hne
      have hmap : ((stepPairPMF m).map fun s ↦ snocSample samples s) x = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hneq : x ≠ snocSample samples s := by
          intro heq
          apply hne
          funext k
          have hk := congrFun heq k.castSucc
          rw [snocSample_castSucc] at hk
          exact hk.symm
        simp [hneq]
      simp [hmap]

/-- `(piStepPairPMF m).toMeasure` equals the product uniform measure on
`∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1)`. -/
theorem piStepPairPMF_toMeasure_eq_pi (m : ℕ) :
    (piStepPairPMF m).toMeasure =
      MeasureTheory.Measure.pi
        (fun _ : Fin m ↦ MeasureTheory.Measure.uniformOfFinset Finset.univ) := by
  let α := ∀ k : Fin m, Fin (k.val + 2) × Fin (k.val + 1)
  have hsingle : ∀ x : α, (piStepPairPMF m).toMeasure {x} =
      MeasureTheory.Measure.pi
        (fun _ : Fin m ↦ MeasureTheory.Measure.uniformOfFinset Finset.univ) {x} := by
    intro x
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x), piStepPairPMF_apply]
    rw [MeasureTheory.Measure.pi_singleton]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.uniformOn_coe_finset_apply_singleton]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top _))]
    push_cast
    rfl
  ext s hs
  have hfin : s.Finite := Set.toFinite s
  have hsumL : (piStepPairPMF m).toMeasure s =
      ∑ x ∈ hfin.toFinset, (piStepPairPMF m).toMeasure {x} := by
    have hun : (⋃ x ∈ hfin.toFinset, ({x} : Set α)) = s := by ext y; simp
    conv_lhs => rw [← hun]
    exact MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ MeasurableSet.singleton _)
  have hsumR : MeasureTheory.Measure.pi
      (fun _ : Fin m ↦ MeasureTheory.Measure.uniformOfFinset Finset.univ) s =
      ∑ x ∈ hfin.toFinset, MeasureTheory.Measure.pi
        (fun _ : Fin m ↦ MeasureTheory.Measure.uniformOfFinset Finset.univ) {x} := by
    have hun : (⋃ x ∈ hfin.toFinset, ({x} : Set α)) = s := by ext y; simp
    conv_lhs => rw [← hun]
    exact MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ MeasurableSet.singleton _)
  rw [hsumL, hsumR]
  exact Finset.sum_congr rfl fun x _ ↦ hsingle x

end Papers.arxiv_2610_00614
