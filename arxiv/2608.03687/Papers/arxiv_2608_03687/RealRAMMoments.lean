module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Computability.Complexity.RealRAM.Basic
public import PaperLib.Computability.Complexity.RealRAM.Defs
public import PaperLib.Computability.Complexity.RealRAM.TimeComplexity
public import Papers.arxiv_2608_03687.RealRAMAlgorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Moment Summation and Expectation Evaluation Programs

Formal two-bank Real-RAM (`PaperLib.Computability.RealRAM`) programs and runtime bounds for
expectation-table summation (`momentSumAndSolveProg`, `ComputableInPolyTime`) and single-moment
evaluation (`momentEvalProg`, `O(nCfg * (l + 1))`), split from `RealRAMAlgorithms` for module
modularity (`fields.tex`, Sections `(1.5)` and `(2.2)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open PaperLib.Computability.RealRAM

section MomentSumAndEvalProgs

/-- Initialization of `momentSumProg`.
Reads `k = imem 0`, initializes `l = 1`, `inPtr = 20 + 8 * (k + 1)`.
Block lengths `len_l` are at `imem (20 + l)` for `1 ≤ l ≤ k`. -/
@[expose] def momentSumInit : List Instr :=
  [ .iConst 1 1, .iConst 2 1, .iAdd 7 0 1, .iConst 8 8, .iConst 12 20,
    .iMul 9 7 8, .iAdd 9 9 12,
    .iConst 13 2, .iConst 14 0,
    .iLt 5 2 7 ]

/-- Pre-inner fragment of `momentSumProg`: loads `len_l = imem (20 + l)`, zeroes `(rmem 2, 3)`,
sets `j = 0`, `inner_cond = (0 < len_l)`. -/
@[expose] def momentSumPreInner : List Instr :=
  [ .iAdd 10 12 2, .iLoad 4 10,
    .rConst 2 0, .rConst 3 0, .iConst 3 0, .iLt 6 3 4 ]

/-- Inner loop body of `momentSumProg`: adds complex number at `inPtr` into `(rmem 2, 3)`
and advances `inPtr += 2`, `j += 1`. -/
@[expose] def momentSumInnerBody : List Instr :=
  [ .rLoad 8 9, .iAdd 11 9 1, .rLoad 10 11,
    .rAdd 2 2 8, .rAdd 3 3 10,
    .iAdd 9 9 13, .iAdd 3 3 1, .iLt 6 3 4 ]

/-- Post-inner fragment of `momentSumProg`: stores `(rmem 2, 3)` into `rmem (20 + 8 * l + 0, + 1)`
and advances `l += 1`. -/
@[expose] def momentSumPostInner : List Instr :=
  [ .iMul 10 2 8, .iAdd 10 10 12, .rStore 10 2,
    .iAdd 11 10 1, .rStore 11 3,
    .iAdd 2 2 1, .iLt 5 2 7 ]

/-- Outer body of `momentSumProg`. -/
@[expose] noncomputable def momentSumOuterBody : List Instr :=
  seq momentSumPreInner (seq (whileNZ 6 momentSumInnerBody) momentSumPostInner)

/-- Relocatable `momentSumProg` summing `k` blocks of expectations into `gDeriv 1 .. gDeriv k`
at `rmem (20 + 8 * l + 0, + 1)`. -/
@[expose] noncomputable def momentSumProg : List Instr :=
  seq momentSumInit (whileNZ 5 momentSumOuterBody)

/-- Combined polynomial-time Real-RAM program: sums the `N = ∑_{l=1}^k len_l` expectations into
`gDeriv 1 .. gDeriv k` and solves `(2.1.4)` + evaluates `T_k(h; 1)` (`fields.tex:176`). -/
@[expose] noncomputable def momentSumAndSolveProg : List Instr :=
  seq (seq momentSumProg triLogCore) [.halt]

lemma momentSumAndSolveProg_def :
    momentSumAndSolveProg = seq (seq momentSumProg triLogCore) [.halt] := rfl

private lemma isStraightLine_momentSumInit : IsStraightLine momentSumInit := by
  simp [momentSumInit, IsStraightLine]
private lemma isStraightLine_momentSumPreInner : IsStraightLine momentSumPreInner := by
  simp [momentSumPreInner, IsStraightLine]
private lemma isStraightLine_momentSumInnerBody : IsStraightLine momentSumInnerBody := by
  simp [momentSumInnerBody, IsStraightLine]
private lemma isStraightLine_momentSumPostInner : IsStraightLine momentSumPostInner := by
  simp [momentSumPostInner, IsStraightLine]

private lemma execList_append (xs ys : List Instr) (s : State) :
    execList (xs ++ ys) s = execList ys (execList xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [execList, ih]

private lemma momentSumInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ sf, ExitsAt momentSumInit s 10 sf ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = 1 ∧
      sf.imem 5 = (if (1 : ℤ) < s.imem 0 + 1 then 1 else 0) ∧
      sf.imem 7 = s.imem 0 + 1 ∧ sf.imem 8 = 8 ∧
      sf.imem 9 = (s.imem 0 + 1) * 8 + 20 ∧
      sf.imem 12 = 20 ∧ sf.imem 13 = 2 ∧
      (∀ addr ≥ 20, sf.imem addr = s.imem addr) ∧
      sf.writtenR ⊆ s.writtenR ∧
      sf.writtenI ⊆ s.writtenI ∪ {1, 2, 5, 7, 8, 9, 12, 13, 14} := by
  refine ⟨execList momentSumInit s,
    by simpa [momentSumInit] using
      exitsAt_of_isStraightLine isStraightLine_momentSumInit hs hh, ?_⟩
  have h1 : momentSumInit =
      ([ .iConst 1 1, .iConst 2 1, .iAdd 7 0 1, .iConst 8 8, .iConst 12 20 ] : List Instr) ++
      ([ .iMul 9 7 8, .iAdd 9 9 12, .iConst 13 2, .iConst 14 0, .iLt 5 2 7 ] : List Instr) := rfl
  rw [h1, execList_append]
  simp only [execList, execInstr_iConst, execInstr_iAdd, execInstr_iMul, execInstr_iLt,
    State.writeI, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨fun _ _ ↦ trivial, trivial, trivial, trivial, by simp, trivial, trivial, trivial, trivial,
    trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega, subset_rfl,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma momentSumPreInner_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hi2 : 1 ≤ s.imem 2) (hi12 : s.imem 12 = 20) :
    let l := s.imem 2
    let len_l := s.imem (20 + l).natAbs
    ∃ sf, ExitsAt momentSumPreInner s 6 sf ∧
      sf.rmem 2 = 0 ∧ sf.rmem 3 = 0 ∧ (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = s.imem 1 ∧ sf.imem 2 = l ∧ sf.imem 3 = 0 ∧
      sf.imem 4 = len_l ∧ sf.imem 5 = s.imem 5 ∧
      sf.imem 6 = (if (0 : ℤ) < len_l then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = s.imem 8 ∧ sf.imem 9 = s.imem 9 ∧
      sf.imem 12 = 20 ∧ sf.imem 13 = s.imem 13 ∧
      (∀ addr ≥ 20, sf.imem addr = s.imem addr) ∧
      sf.writtenR ⊆ s.writtenR ∪ {2, 3} ∧
      sf.writtenI ⊆ s.writtenI ∪ {3, 4, 6, 10} := by
  dsimp only
  refine ⟨execList momentSumPreInner s,
    by simpa [momentSumPreInner] using
      exitsAt_of_isStraightLine isStraightLine_momentSumPreInner hs hh, ?_⟩
  have hne10 : (20 + s.imem 2).natAbs ≠ 10 := by omega
  simp only [execList, momentSumPreInner, execInstr_iAdd, execInstr_iLoad, execInstr_rConst,
    execInstr_iConst, execInstr_iLt, State.writeR, State.writeI, Function.update_apply, hi12,
    hne10, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma momentSumInnerBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hi1 : s.imem 1 = 1) (hi9 : 20 ≤ s.imem 9) (hi13 : s.imem 13 = 2) :
    let ptr := (s.imem 9).natAbs
    ∃ sf, ExitsAt momentSumInnerBody s 8 sf ∧
      sf.rmem 2 = s.rmem 2 + s.rmem ptr ∧
      sf.rmem 3 = s.rmem 3 + s.rmem (ptr + 1) ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = s.imem 2 ∧
      sf.imem 3 = s.imem 3 + 1 ∧ sf.imem 4 = s.imem 4 ∧ sf.imem 5 = s.imem 5 ∧
      sf.imem 6 = (if s.imem 3 + 1 < s.imem 4 then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = s.imem 8 ∧
      sf.imem 9 = s.imem 9 + 2 ∧ sf.imem 12 = s.imem 12 ∧ sf.imem 13 = 2 ∧
      (∀ addr ≥ 20, sf.imem addr = s.imem addr) ∧
      sf.writtenR ⊆ s.writtenR ∪ {8, 10, 2, 3} ∧
      sf.writtenI ⊆ s.writtenI ∪ {11, 9, 3, 6} := by
  dsimp only
  refine ⟨execList momentSumInnerBody s,
    by simpa [momentSumInnerBody] using
      exitsAt_of_isStraightLine isStraightLine_momentSumInnerBody hs hh, ?_⟩
  have hp1 : (s.imem 9 + 1).natAbs = (s.imem 9).natAbs + 1 := by omega
  have hne8 : (s.imem 9).natAbs + 1 ≠ 8 := by omega
  simp only [execList, momentSumInnerBody, execInstr_rLoad, execInstr_iAdd, execInstr_rAdd,
    execInstr_iLt, State.writeR, State.writeI, Function.update_apply, hi1, hi13,
    Nat.reduceEqDiff, ↓reduceIte]
  rw [hp1]
  refine ⟨trivial, by simp [hne8], fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial,
    trivial, trivial, trivial, by simp, trivial, trivial, trivial, trivial, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma momentSumPostInner_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hi1 : s.imem 1 = 1) (hi2 : 1 ≤ s.imem 2) (hi8 : s.imem 8 = 8) (hi12 : s.imem 12 = 20) :
    let l := s.imem 2
    let dst := (20 + 8 * l).natAbs
    ∃ sf, ExitsAt momentSumPostInner s 7 sf ∧
      sf.rmem dst = s.rmem 2 ∧ sf.rmem (dst + 1) = s.rmem 3 ∧
      (∀ addr ≥ 20, addr ≠ dst → addr ≠ dst + 1 → sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = l + 1 ∧
      sf.imem 5 = (if l + 1 < s.imem 7 then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = 8 ∧ sf.imem 9 = s.imem 9 ∧
      sf.imem 12 = 20 ∧ sf.imem 13 = s.imem 13 ∧
      (∀ addr ≥ 20, sf.imem addr = s.imem addr) ∧
      sf.writtenR ⊆ s.writtenR ∪ {dst, dst + 1} ∧
      sf.writtenI ⊆ s.writtenI ∪ {2, 5, 10, 11} := by
  dsimp only
  refine ⟨execList momentSumPostInner s,
    by simpa [momentSumPostInner] using
      exitsAt_of_isStraightLine isStraightLine_momentSumPostInner hs hh, ?_⟩
  have hd0 : (s.imem 2 * 8 + 20).natAbs = (20 + 8 * s.imem 2).natAbs := by omega
  have hd1 : (s.imem 2 * 8 + 20 + 1).natAbs = (20 + 8 * s.imem 2).natAbs + 1 := by omega
  simp only [execList, momentSumPostInner, execInstr_iMul, execInstr_iAdd, execInstr_rStore,
    execInstr_iLt, State.writeR, State.writeI, Function.update_apply, hi1, hi8, hi12,
    Nat.reduceEqDiff, ↓reduceIte]
  rw [hd0, hd1]
  refine ⟨by split_ifs <;> first | rfl | omega,
    by split_ifs <;> first | rfl | omega,
    fun addr haddr h1 h2 ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, by simp, trivial, trivial, trivial, trivial, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma mswr1_subset_range {k : ℕ} :
    ({2, 3} : Finset ℕ) ⊆ Finset.range (28 + 8 * (k + 1)) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
  omega

private lemma mswr2_subset_range {k : ℕ} :
    ({8, 10, 2, 3} : Finset ℕ) ⊆ Finset.range (28 + 8 * (k + 1)) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
  omega

private lemma mswr3_subset_range {l k : ℕ} (hlk : l ≤ k) :
    ({20 + 8 * l, 20 + 8 * l + 1} : Finset ℕ) ⊆ Finset.range (28 + 8 * (k + 1)) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
  omega

private lemma potOut_step_arith (k l N off0 lenL tIn : ℕ) (hlk : l ≤ k)
    (hsum : off0 + lenL ≤ N) (ht : tIn ≤ 10 * lenL + 1) :
    6 + (tIn + 7) + 2 + (16 * (k - l) + 10 * (2 * (N - (off0 + lenL)))) ≤
      16 * (k + 1 - l) + 10 * (2 * (N - off0)) := by
  have h1 : k + 1 - l = (k - l) + 1 := by omega
  have h2 : N - off0 = (N - (off0 + lenL)) + lenL := by omega
  rw [h1, h2]
  omega

private def momentSumInvOut (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (k : ℕ) (len : ℕ → ℕ)
    (gDeriv : ℕ → ℂ) (rm : ℕ → ℝ) (im : ℕ → ℤ) : Prop :=
  let inBase := 20 + 8 * (k + 1)
  im 0 = k ∧ im 1 = 1 ∧ im 7 = (k : ℤ) + 1 ∧ im 8 = 8 ∧ im 12 = 20 ∧ im 13 = 2 ∧
  (∀ addr ≥ 20, im addr = i0 addr) ∧
  (∀ addr ≥ inBase, rm addr = r0 addr) ∧
  (∃ l : ℕ, 1 ≤ l ∧ l ≤ k + 1 ∧
    im 2 = l ∧
    im 5 = (if l < k + 1 then 1 else 0) ∧
    im 9 = (inBase : ℤ) + 2 * (∑ t ∈ Finset.Ico 1 l, (len t : ℤ)) ∧
    (∀ t, 1 ≤ t → t < l →
      rm (20 + 8 * t) = (gDeriv t).re ∧ rm (20 + 8 * t + 1) = (gDeriv t).im))

private def momentSumPotOut (k N : ℕ) (_ : ℕ → ℝ) (im : ℕ → ℤ) : ℕ :=
  let inBase := 20 + 8 * (k + 1)
  16 * (k + 1 - im 2).natAbs + 10 * ((inBase : ℤ) + 2 * (N : ℤ) - im 9).natAbs

private lemma momentSumOuter_step (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (k : ℕ) (len : ℕ → ℕ)
    (blocks : ∀ l, 1 ≤ l → l ≤ k → Fin (len l) → ℂ)
    (hlen : ∀ l, 1 ≤ l → l ≤ k → i0 (20 + l) = len l)
    (hin : ∀ l (hl1 : 1 ≤ l) (hlk : l ≤ k) (j : Fin (len l)),
      let offset := ∑ t ∈ Finset.Ico 1 l, len t
      let addr := 20 + 8 * (k + 1) + 2 * (offset + j.1)
      r0 addr = (blocks l hl1 hlk j).re ∧ r0 (addr + 1) = (blocks l hl1 hlk j).im) :
    let N := ∑ l ∈ Finset.Icc 1 k, len l
    let gDeriv : ℕ → ℂ := fun l ↦
      if hl : 1 ≤ l ∧ l ≤ k then ∑ j : Fin (len l), blocks l hl.1 hl.2 j else 0
    let WR_all : Finset ℕ := Finset.range (28 + 8 * (k + 1))
    let WI_all : Finset ℕ := Finset.range 16
    ∀ s : State, s.pc = 0 → s.halted = false →
      momentSumInvOut r0 i0 k len gDeriv s.rmem s.imem →
      s.imem 5 ≠ 0 →
      ∃ tBody s',
        ExitsAt momentSumOuterBody { s with pc := 0, steps := s.steps + 1 } tBody s' ∧
        momentSumInvOut r0 i0 k len gDeriv s'.rmem s'.imem ∧
        tBody + 2 + momentSumPotOut k N s'.rmem s'.imem ≤
          momentSumPotOut k N s.rmem s.imem ∧
        s'.writtenR ⊆ s.writtenR ∪ WR_all ∧
        s'.writtenI ⊆ s.writtenI ∪ WI_all := by
  intro N gDeriv WR_all WI_all s _ hsh hInv hcond
  let inBase := 20 + 8 * (k + 1)
  rcases hInv with ⟨hi0, hi1, hi7, hi8, hi12, hi13, hi20, hr_in,
    l, hl1, hlk1, hi2, hi5, hi9, hprev⟩
  have hlk : l ≤ k := by
    by_contra hgt
    rw [show (if l < k + 1 then (1 : ℤ) else 0) = 0 from by split_ifs <;> omega] at hi5
    exact hcond hi5
  obtain ⟨sPre, hExPre, hp_r2, hp_r3, hp_r20, hp_i0, hp_i1, hp_i2, hp_i3, hp_i4, hp_i5,
    hp_i6, hp_i7, hp_i8, hp_i9, hp_i12, hp_i13, hp_i20, hp_wR, hp_wI⟩ :=
    momentSumPreInner_exitsAt (s := { s with pc := 0, steps := s.steps + 1 })
      rfl hsh (by dsimp only; omega) hi12
  dsimp only at hp_r2 hp_r3 hp_r20 hp_i0 hp_i1 hp_i2 hp_i3 hp_i4 hp_i5
  dsimp only at hp_i6 hp_i7 hp_i8 hp_i9 hp_i12 hp_i13 hp_i20 hp_wR hp_wI
  have hlen_eq : s.imem (20 + s.imem 2).natAbs = len l := by
    rw [hi2, show (20 + (l : ℤ)).natAbs = 20 + l by omega, hi20 _ (by omega)]
    exact hlen l hl1 hlk
  rw [hlen_eq] at hp_i4 hp_i6
  let off0 : ℕ := ∑ t ∈ Finset.Ico 1 l, len t
  have hoff_eq : sPre.imem 9 = (inBase : ℤ) + 2 * (off0 : ℤ) := by
    rw [hp_i9, hi9]; simp [off0, inBase]
  let InvIn : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 0 = k ∧ im 1 = 1 ∧ im 2 = l ∧ im 4 = len l ∧ im 5 = s.imem 5 ∧
    im 7 = (k : ℤ) + 1 ∧ im 8 = 8 ∧ im 12 = 20 ∧ im 13 = 2 ∧
    (∀ addr ≥ 20, im addr = i0 addr) ∧
    (∀ addr ≥ 20, rm addr = sPre.rmem addr) ∧
    (∃ j : ℕ, j ≤ len l ∧
      im 3 = j ∧
      im 6 = (if j < len l then 1 else 0) ∧
      im 9 = (inBase : ℤ) + 2 * ((off0 + j : ℕ) : ℤ) ∧
      rm 2 = (∑ u : Fin (len l), if u.1 < j then blocks l hl1 hlk u else 0).re ∧
      rm 3 = (∑ u : Fin (len l), if u.1 < j then blocks l hl1 hlk u else 0).im)
  let potIn : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ 10 * (len l - (im 3).natAbs)
  let WR_in : Finset ℕ := {8, 10, 2, 3}
  let WI_in : Finset ℕ := {11, 9, 3, 6}
  have hInvIn0 : InvIn sPre.rmem sPre.imem := by
    refine ⟨hp_i0.trans hi0, hp_i1.trans hi1, hp_i2.trans hi2, hp_i4, hp_i5,
      hp_i7.trans hi7, hp_i8.trans hi8, hp_i12, hp_i13.trans hi13,
      fun addr haddr ↦ (hp_i20 addr haddr).trans (hi20 addr haddr),
      fun _ _ ↦ rfl, 0, Nat.zero_le _, hp_i3, ?_, ?_, ?_, ?_⟩
    · rw [hp_i6]; split_ifs <;> omega
    · rw [hoff_eq]; simp
    · simp [hp_r2]
    · simp [hp_r3]
  have hInLoop : ∃ tIn sIn,
      ExitsAt (whileNZ 6 momentSumInnerBody) { sPre with pc := 0 } tIn sIn ∧
      tIn ≤ potIn sPre.rmem sPre.imem + 1 ∧
      InvIn sIn.rmem sIn.imem ∧
      sIn.imem 6 = 0 ∧
      sIn.writtenR ⊆ sPre.writtenR ∪ WR_in ∧
      sIn.writtenI ⊆ sPre.writtenI ∪ WI_in := by
    apply whileNZ_exitsAt_of_potential 6 momentSumInnerBody InvIn potIn WR_in WI_in _
      (s := { sPre with pc := 0 }) rfl hExPre.2.2.2 hInvIn0
    intro si _ hsih hInvSi hcondi
    rcases hInvSi with ⟨hii0, hii1, hii2, hii4, hii5, hii7, hii8, hii12, hii13,
      hii20, hir20, j, hjle, hii3, hii6, hii9, hir2, hir3⟩
    have hjlt : j < len l := by
      by_contra hge
      rw [ite_eq_right hge] at hii6
      exact hcondi hii6
    obtain ⟨sb, hExB, hb_r2, hb_r3, hb_r20, hb_i0, hb_i1, hb_i2, hb_i3, hb_i4, hb_i5, hb_i6,
      hb_i7, hb_i8, hb_i9, hb_i12, hb_i13, hb_i20, hb_wR, hb_wI⟩ :=
      momentSumInnerBody_exitsAt (s := { si with pc := 0, steps := si.steps + 1 })
        rfl hsih hii1 (by rw [hii9]; dsimp [inBase]; omega) hii13
    dsimp only at hb_r2 hb_r3 hb_r20 hb_i0 hb_i1 hb_i2 hb_i3 hb_i4 hb_i5 hb_i6
    dsimp only at hb_i7 hb_i8 hb_i9 hb_i12 hb_i13 hb_i20 hb_wR hb_wI
    have hptr : (si.imem 9).natAbs = inBase + 2 * (off0 + j) := by rw [hii9]; omega
    rw [hptr] at hb_r2 hb_r3
    have hval := hin l hl1 hlk ⟨j, hjlt⟩
    dsimp only at hval
    have hrm_re : si.rmem (inBase + 2 * (off0 + j)) = (blocks l hl1 hlk ⟨j, hjlt⟩).re := by
      rw [hir20 _ (by dsimp [inBase]; omega), hp_r20 _ (by dsimp [inBase]; omega),
        hr_in _ (by omega)]
      exact hval.1
    have hrm_im : si.rmem (inBase + 2 * (off0 + j) + 1) = (blocks l hl1 hlk ⟨j, hjlt⟩).im := by
      rw [hir20 _ (by dsimp [inBase]; omega), hp_r20 _ (by dsimp [inBase]; omega),
        hr_in _ (by omega)]
      exact hval.2
    have hsum_step : ∀ u : Fin (len l),
        (if u.1 < j + 1 then blocks l hl1 hlk u else 0) =
        (if u.1 < j then blocks l hl1 hlk u else 0) +
          (if u = ⟨j, hjlt⟩ then blocks l hl1 hlk ⟨j, hjlt⟩ else 0) := by
      intro u
      rcases lt_trichotomy u.1 j with h1 | h2 | h3
      · have hne : u ≠ ⟨j, hjlt⟩ := by intro he; rw [he] at h1; exact lt_irrefl _ h1
        simp [h1, hne, show u.1 < j + 1 by omega]
      · have heq : u = ⟨j, hjlt⟩ := Fin.ext h2
        subst heq
        simp
      · have hne : u ≠ ⟨j, hjlt⟩ := by intro he; rw [he] at h3; exact lt_irrefl _ h3
        simp [hne, show ¬(u.1 < j) by omega, show ¬(u.1 < j + 1) by omega]
    have hsum_re : (∑ u : Fin (len l), if u.1 < j + 1 then blocks l hl1 hlk u else 0).re =
        (∑ u : Fin (len l), if u.1 < j then blocks l hl1 hlk u else 0).re +
          (blocks l hl1 hlk ⟨j, hjlt⟩).re := by
      simp only [hsum_step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Complex.add_re]
    have hsum_im : (∑ u : Fin (len l), if u.1 < j + 1 then blocks l hl1 hlk u else 0).im =
        (∑ u : Fin (len l), if u.1 < j then blocks l hl1 hlk u else 0).im +
          (blocks l hl1 hlk ⟨j, hjlt⟩).im := by
      simp only [hsum_step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Complex.add_im]
    refine ⟨8, sb, hExB,
      ⟨hb_i0.trans hii0, hb_i1, hb_i2.trans hii2, hb_i4.trans hii4, hb_i5.trans hii5,
        hb_i7.trans hii7, hb_i8.trans hii8, hb_i12.trans hii12, hb_i13,
        fun addr haddr ↦ (hb_i20 addr haddr).trans (hii20 addr haddr),
        fun addr haddr ↦ (hb_r20 addr haddr).trans (hir20 addr haddr),
        j + 1, hjlt, ?_, ?_, ?_, ?_, ?_⟩, ?_, hb_wR, hb_wI⟩
    · rw [hb_i3, hii3]; omega
    · rw [hb_i6, hii3, hii4]; split_ifs <;> omega
    · rw [hb_i9, hii9]; push_cast; ring
    · rw [hb_r2, hrm_re, hsum_re, hir2]
    · rw [hb_r3, hrm_im, hsum_im, hir3]
    · dsimp [potIn]
      rw [hb_i3, hii3]; omega
  obtain ⟨tIn, sIn, hExIn, htIn_le, hInvIn, _, hsIn_wR, hsIn_wI⟩ := hInLoop
  rcases hInvIn with ⟨hin_i0, hin_i1, hin_i2, hin_i4, hin_i5, hin_i7, hin_i8, hin_i12, hin_i13,
    hin_i20, hin_r20, jEnd, hjEnd_le, hin_i3, hin_i6, hin_i9, hin_r2, hin_r3⟩
  have hjEnd_eq : jEnd = len l := by
    by_contra hne
    have hlt : jEnd < len l := by omega
    rw [ite_eq_left hlt] at hin_i6
    omega
  rw [hjEnd_eq] at hin_i9 hin_r2 hin_r3
  obtain ⟨sPost, hExPost, ho_r0, ho_r1, ho_r20, ho_i0, ho_i1, ho_i2, ho_i5, ho_i7, ho_i8, ho_i9,
    ho_i12, ho_i13, ho_i20, ho_wR, ho_wI⟩ :=
    momentSumPostInner_exitsAt (s := { sIn with pc := 0 }) rfl hExIn.2.2.2 hin_i1
      (by dsimp only; rw [hin_i2]; omega) hin_i8 hin_i12
  dsimp only at ho_r0 ho_r1 ho_r20 ho_i0 ho_i1 ho_i2 ho_i5 ho_i7 ho_i8 ho_i9
  dsimp only at ho_i12 ho_i13 ho_i20 ho_wR ho_wI
  have hdst_eq : (20 + 8 * sIn.imem 2).natAbs = 20 + 8 * l := by rw [hin_i2]; omega
  rw [hdst_eq] at ho_r0 ho_r1 ho_r20 ho_wR
  have hIco_l : Finset.Ico 1 (l + 1) = insert l (Finset.Ico 1 l) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot_l : l ∉ Finset.Ico 1 l := by simp
  have hpot_in : potIn sPre.rmem sPre.imem = 10 * len l := by
    dsimp [potIn]; rw [hp_i3]; simp
  have htIn_bound : tIn ≤ 10 * len l + 1 := by omega
  have hsum_ico_le : off0 + len l ≤ N := by
    have hsub : Finset.Ico 1 (l + 1) ⊆ Finset.Icc 1 k := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
    have hle := Finset.sum_le_sum_of_subset (f := len) hsub
    rw [hIco_l, Finset.sum_insert hnot_l, add_comm] at hle
    exact hle
  have hExComb : ExitsAt momentSumOuterBody { s with pc := 0, steps := s.steps + 1 }
      (6 + (tIn + 7)) { sPost with pc := momentSumOuterBody.length } := by
    have h1 := seq_exitsAt rfl hExPre (seq_exitsAt rfl hExIn hExPost)
    have hpc_eq : ({ { sPost with
        pc := (seq (whileNZ 6 momentSumInnerBody) momentSumPostInner).length } with
        pc := (seq momentSumPreInner (seq (whileNZ 6 momentSumInnerBody)
          momentSumPostInner)).length } : State) =
        { sPost with pc := momentSumOuterBody.length } := by
      ext <;> rfl
    exact hpc_eq ▸ h1
  refine ⟨6 + (tIn + 7), { sPost with pc := momentSumOuterBody.length }, hExComb, ?_, ?_, ?_, ?_⟩
  · refine ⟨ho_i0.trans hin_i0, ho_i1, ho_i7.trans hin_i7, ho_i8, ho_i12, ho_i13.trans hin_i13,
      fun addr haddr ↦ (ho_i20 addr haddr).trans (hin_i20 addr haddr),
      fun addr haddr ↦ ?_, l + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have h20 : 20 ≤ addr := by omega
      have hne0 : addr ≠ 20 + 8 * l := by omega
      have hne1 : addr ≠ 20 + 8 * l + 1 := by omega
      rw [ho_r20 addr h20 hne0 hne1, hin_r20 addr h20, hp_r20 addr h20]
      exact hr_in addr haddr
    · rw [ho_i2, hin_i2]; omega
    · rw [ho_i5, hin_i2, hin_i7]; split_ifs <;> omega
    · rw [ho_i9, hin_i9, hIco_l, Finset.sum_insert hnot_l]
      simp [off0, inBase]; ring
    · intro t ht1 htl
      by_cases hte : t = l
      · subst t
        dsimp only [gDeriv]
        rw [dite_eq_left (⟨hl1, hlk⟩ : 1 ≤ l ∧ l ≤ k)]
        rw [ho_r0, ho_r1, hin_r2, hin_r3]
        simp
      · have ht_lt : t < l := by omega
        have htp := hprev t ht1 ht_lt
        have h20a : 20 ≤ 20 + 8 * t := by omega
        have h20b : 20 ≤ 20 + 8 * t + 1 := by omega
        have hnea0 : 20 + 8 * t ≠ 20 + 8 * l := by omega
        have hnea1 : 20 + 8 * t ≠ 20 + 8 * l + 1 := by omega
        have hneb0 : 20 + 8 * t + 1 ≠ 20 + 8 * l := by omega
        have hneb1 : 20 + 8 * t + 1 ≠ 20 + 8 * l + 1 := by omega
        refine ⟨?_, ?_⟩
        · rw [ho_r20 _ h20a hnea0 hnea1, hin_r20 _ h20a, hp_r20 _ h20a]
          exact htp.1
        · rw [ho_r20 _ h20b hneb0 hneb1, hin_r20 _ h20b, hp_r20 _ h20b]
          exact htp.2
  · dsimp [momentSumPotOut]
    rw [ho_i2, ho_i9, hin_i2, hi2, hin_i9, hi9]
    dsimp only [inBase]
    have ha1 : (k + 1 - ((l : ℤ) + 1)).natAbs = k - l := by omega
    have ha0 : (k + 1 - (l : ℤ)).natAbs = k + 1 - l := by omega
    have hb1 : (20 + 8 * ((k : ℤ) + 1) + 2 * (N : ℤ) -
        ((20 + 8 * (k + 1) : ℕ) + 2 * ((off0 + len l : ℕ) : ℤ))).natAbs =
        2 * (N - (off0 + len l)) := by
      omega
    have hsum_cast : (∑ t ∈ Finset.Ico 1 l, (len t : ℤ)) = (off0 : ℤ) := by
      dsimp only [off0]; push_cast; rfl
    have hb0 : (20 + 8 * ((k : ℤ) + 1) + 2 * (N : ℤ) -
        ((20 + 8 * (k + 1) : ℕ) + 2 * (∑ t ∈ Finset.Ico 1 l, (len t : ℤ)))).natAbs =
        2 * (N - off0) := by
      rw [hsum_cast]
      have hle_off : off0 ≤ N := le_trans (Nat.le_add_right off0 (len l)) hsum_ico_le
      omega
    rw [ha1, ha0, hb1, hb0]
    exact potOut_step_arith k l N off0 (len l) tIn hlk hsum_ico_le htIn_bound
  · intro x hx
    have h1 := ho_wR hx
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with h1 | h1
    · have h2 := hsIn_wR h1
      simp only [Finset.mem_union] at h2
      rcases h2 with h2 | h2
      · have h3 := hp_wR h2
        simp only [Finset.mem_union] at h3
        rcases h3 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (mswr1_subset_range h3)
      · exact Or.inr (mswr2_subset_range h2)
    · exact Or.inr (mswr3_subset_range hlk h1)
  · intro x hx
    have hWI1 : ({3, 4, 6, 10} : Finset ℕ) ⊆ WI_all := by dsimp [WI_all]; decide
    have hWI2 : WI_in ⊆ WI_all := by dsimp [WI_in, WI_all]; decide
    have hWI3 : ({2, 5, 10, 11} : Finset ℕ) ⊆ WI_all := by dsimp [WI_all]; decide
    have h1 := ho_wI hx
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with h1 | h1
    · have h2 := hsIn_wI h1
      simp only [Finset.mem_union] at h2
      rcases h2 with h2 | h2
      · have h3 := hp_wI h2
        simp only [Finset.mem_union] at h3
        rcases h3 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (hWI1 h3)
      · exact Or.inr (hWI2 h2)
    · exact Or.inr (hWI3 h1)

/-- Correctness and polynomial step bound for `momentSumAndSolveProg`:
given `k = i0 0`, block lengths `len l = i0 (20 + l)` (`1 ≤ l ≤ k`), total block count
`N = ∑ l ∈ Finset.Icc 1 k, len l`, and flattened complex expectations stored starting at
`20 + 8 * (k + 1)`, `momentSumAndSolveProg` halts in `≤ 80 * (N + k) ^ 2 + 80` steps with
`T_k(h; 1)` in `(rmem 4, rmem 5)`. -/
theorem momentSumAndSolveProg_correct (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (k : ℕ) (len : ℕ → ℕ)
    (blocks : ∀ l, 1 ≤ l → l ≤ k → Fin (len l) → ℂ)
    (hk : i0 0 = k) (hlen : ∀ l, 1 ≤ l → l ≤ k → i0 (20 + l) = len l)
    (hin : ∀ l (hl1 : 1 ≤ l) (hlk : l ≤ k) (j : Fin (len l)),
      let offset := ∑ t ∈ Finset.Ico 1 l, len t
      let addr := 20 + 8 * (k + 1) + 2 * (offset + j.1)
      r0 addr = (blocks l hl1 hlk j).re ∧ r0 (addr + 1) = (blocks l hl1 hlk j).im) :
    let N := ∑ l ∈ Finset.Icc 1 k, len l
    let gDeriv : ℕ → ℂ := fun l ↦
      if hl : 1 ≤ l ∧ l ≤ k then ∑ j : Fin (len l), blocks l hl.1 hl.2 j else 0
    let sf := run momentSumAndSolveProg (80 * (N + k) ^ 2 + 80) (State.init r0 i0)
    sf.halted = true ∧
    sf.steps ≤ 80 * (N + k) ^ 2 + 80 ∧
    sf.rmem 4 = (∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l).re ∧
    sf.rmem 5 = (∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l).im := by
  let N := ∑ l ∈ Finset.Icc 1 k, len l
  let gDeriv : ℕ → ℂ := fun l ↦
    if hl : 1 ≤ l ∧ l ≤ k then ∑ j : Fin (len l), blocks l hl.1 hl.2 j else 0
  set s0 := State.init r0 i0
  obtain ⟨s1, hExInit, hs1_r20, hs1_i0, hs1_i1, hs1_i2, hs1_i5, hs1_i7, hs1_i8, hs1_i9, hs1_i12,
    hs1_i13, hs1_i20, _, _⟩ := momentSumInit_exitsAt (s := s0) rfl rfl
  let inBase := 20 + 8 * (k + 1)
  let InvOut := momentSumInvOut r0 i0 k len gDeriv
  let potOut := momentSumPotOut k N
  let WR_all : Finset ℕ := Finset.range (28 + 8 * (k + 1))
  let WI_all : Finset ℕ := Finset.range 16
  have hInv1 : InvOut s1.rmem s1.imem := by
    refine ⟨hs1_i0.trans hk, hs1_i1, by rw [hs1_i7]; simp [s0, hk],
      hs1_i8, hs1_i12, hs1_i13, fun addr haddr ↦ hs1_i20 addr haddr,
      fun addr haddr ↦ hs1_r20 addr (by omega),
      1, le_rfl, by omega, hs1_i2, ?_, ?_, fun t ht1 hlt ↦ by omega⟩
    · rw [hs1_i5, show s0.imem 0 = k from hk]; split_ifs <;> omega
    · rw [hs1_i9, show s0.imem 0 = k from hk]; simp; ring
  obtain ⟨tSumLoop, sSum, hExSumLoop, htSum_le, hInvSum, _, _, _⟩ :=
    whileNZ_exitsAt_of_potential 5 momentSumOuterBody InvOut potOut WR_all WI_all
      (momentSumOuter_step r0 i0 k len blocks hlen hin)
      (s := { s1 with pc := 0 }) rfl hExInit.2.2.2 hInv1
  rcases hInvSum with ⟨hsum_i0, _, _, _, _, _, _, _, lEnd, _, hlEnd_le, _, hlEnd_cond, _, hsum_prev⟩
  have hlEnd_eq : lEnd = k + 1 := by
    by_contra hne
    have hlt : lEnd < k + 1 := by omega
    rw [ite_eq_left hlt] at hlEnd_cond
    omega
  rw [hlEnd_eq] at hsum_prev
  let sSumExit : State := { sSum with pc := momentSumProg.length }
  have hExSumProg : ExitsAt momentSumProg s0 (10 + tSumLoop) sSumExit :=
    seq_exitsAt rfl hExInit hExSumLoop
  obtain ⟨tTri, sTri, hExTri, htTri_le, _, hr4Tri, hr5Tri⟩ :=
    triLogCore_exitsAt { sSumExit with pc := 0 } rfl hExSumProg.2.2.2 k hsum_i0 gDeriv
      fun l hl1 hlk ↦ hsum_prev l hl1 (Nat.lt_succ_of_le hlk)
  let sumAndCore := seq momentSumProg triLogCore
  have hExComb : ExitsAt sumAndCore s0 ((10 + tSumLoop) + tTri)
      { sTri with pc := sumAndCore.length } :=
    seq_exitsAt rfl hExSumProg hExTri
  have hEmbCore : EmbedsAt momentSumAndSolveProg 0 sumAndCore := by
    rw [momentSumAndSolveProg_def, seq_def]; exact embedsAt_progConcat_left sumAndCore [.halt]
  have hEmbHalt : EmbedsAt momentSumAndSolveProg sumAndCore.length [.halt] := by
    rw [momentSumAndSolveProg_def, seq_def]; exact embedsAt_progConcat_right sumAndCore [.halt]
  have hrun_comb : run momentSumAndSolveProg ((10 + tSumLoop) + tTri) s0 =
      { sTri with pc := sumAndCore.length } := by
    have hs0_pc : ({ s0 with pc := 0 + s0.pc } : State) = s0 := by ext <;> simp [s0]
    have hr := run_embedsAt_of_exitsAt hEmbCore hExComb
    rw [hs0_pc] at hr
    have hpc_eq : ({ sTri with pc := 0 + sumAndCore.length } : State) =
        { sTri with pc := sumAndCore.length } := by ext <;> simp
    exact hr.trans hpc_eq
  have hget_halt : momentSumAndSolveProg[sumAndCore.length]? = some .halt := by
    have hg := hEmbHalt 0 (by simp); simpa [Instr.shiftTarget] using hg
  let tExact := ((10 + tSumLoop) + tTri) + 1
  have hrun_halt : run momentSumAndSolveProg tExact s0 =
      { sTri with pc := sumAndCore.length, steps := sTri.steps + 1, halted := true } := by
    rw [run_add, hrun_comb, run_succ, run_zero]
    rw [step_of_getElem?_some hExComb.2.2.2 hget_halt]
    simp [execInstr]
  have hpot1 : potOut s1.rmem s1.imem = 16 * k + 20 * N := by
    dsimp [potOut, momentSumPotOut]
    rw [hs1_i2, hs1_i9, show s0.imem 0 = k from hk]
    have hsub1 : (k + 1 - (1 : ℤ)).natAbs = k := by omega
    have hsub2 : (20 + 8 * ((k : ℤ) + 1) + 2 * (N : ℤ) - ((k + 1 : ℤ) * 8 + 20)).natAbs =
        2 * N := by
      omega
    rw [hsub1, hsub2]
    ring
  have htSum_bound : tSumLoop ≤ 16 * k + 20 * N + 1 := by
    dsimp only at htSum_le
    rw [hpot1] at htSum_le
    exact htSum_le
  have ht_le : tExact ≤ 80 * (N + k) ^ 2 + 80 := by
    have hk_le : k ≤ k ^ 2 := by
      rcases Nat.eq_zero_or_pos k with rfl | _
      · simp
      · exact Nat.le_self_pow (by norm_num) k
    have hN_le : N ≤ N ^ 2 := by
      rcases Nat.eq_zero_or_pos N with h0 | _
      · simp [h0]
      · exact Nat.le_self_pow (by norm_num) N
    have hsq : k ^ 2 + N ^ 2 ≤ (N + k) ^ 2 := by nlinarith
    dsimp only [tExact]
    nlinarith
  have hHalts : HaltsIn momentSumAndSolveProg s0 tExact := by rw [haltsIn_def, hrun_halt]
  have hsf_eq : run momentSumAndSolveProg (80 * (N + k) ^ 2 + 80) s0 =
      { sTri with pc := sumAndCore.length, steps := sTri.steps + 1, halted := true } := by
    rw [hHalts.run_eq_of_le ht_le, hrun_halt]
  refine ⟨by rw [hsf_eq], ?_, ?_, ?_⟩
  · simpa only [s0, State.init_steps, Nat.zero_add] using
      steps_run_le momentSumAndSolveProg (80 * (N + k) ^ 2 + 80) s0
  · rw [hsf_eq]; exact hr4Tri
  · rw [hsf_eq]; exact hr5Tri

/-- Real-RAM input encoding for a `k`-block expectation table `blocks : List (List ℂ)`:
`imem 0 = blocks.length`, `imem (20 + l) = blocks[l - 1].length` for `1 ≤ l ≤ k`, and
flattened complex expectations starting at `rmem (20 + 8 * (k + 1))`. -/
noncomputable def encodeMomentBlocks (blocks : List (List ℂ)) : (ℕ → ℝ) × (ℕ → ℤ) :=
  let flat := blocks.flatten
  let k := blocks.length
  let inBase := 20 + 8 * (k + 1)
  (fun addr ↦
      if inBase ≤ addr then
        let idx := (addr - inBase) / 2
        let off := (addr - inBase) % 2
        match flat[idx]? with
        | some z => if off = 0 then z.re else z.im
        | none => 0
      else 0,
    fun idx ↦
      if idx = 0 then (k : ℤ)
      else if 21 ≤ idx ∧ idx ≤ 20 + k then
        match blocks[idx - 21]? with
        | some blk => (blk.length : ℤ)
        | none => 0
      else 0)

theorem encodeMomentBlocks_def (blocks : List (List ℂ)) :
    encodeMomentBlocks blocks =
      let flat := blocks.flatten
      let k := blocks.length
      let inBase := 20 + 8 * (k + 1)
      (fun addr ↦
          if inBase ≤ addr then
            let idx := (addr - inBase) / 2
            let off := (addr - inBase) % 2
            match flat[idx]? with
            | some z => if off = 0 then z.re else z.im
            | none => (0 : ℝ)
          else (0 : ℝ),
        fun idx ↦
          if idx = 0 then (k : ℤ)
          else if 21 ≤ idx ∧ idx ≤ 20 + k then
            match blocks[idx - 21]? with
            | some blk => (blk.length : ℤ)
            | none => (0 : ℤ)
          else (0 : ℤ)) := by
  rfl

/-- Total number of expectations in `blocks` plus the degree `blocks.length`. -/
def momentBlocksSize (blocks : List (List ℂ)) : ℕ :=
  (blocks.map List.length).sum + blocks.length

theorem momentBlocksSize_def (blocks : List (List ℂ)) :
    momentBlocksSize blocks = (blocks.map List.length).sum + blocks.length := by
  rfl

/-- Output specification reading `T_k(h; 1)` from `(rmem 4, rmem 5)`. -/
def momentSolveOutputSpec (s : State) (z : ℂ) : Prop :=
  s.rmem 4 = z.re ∧ s.rmem 5 = z.im

theorem momentSolveOutputSpec_iff (s : State) (z : ℂ) :
    momentSolveOutputSpec s z ↔ s.rmem 4 = z.re ∧ s.rmem 5 = z.im := by
  rfl

private lemma flatten_getElem_eq {α : Type*} (L : List (List α)) (i : ℕ) (hi : i < L.length)
    (j : ℕ) (hj : j < L[i].length) :
    L.flatten[(L.take i |>.map List.length).sum + j]? = some (L[i][j]) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    rcases i with _ | i
    · simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero,
        List.flatten_cons]
      have hj' : j < hd.length := hj
      rw [List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
    · simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ,
        List.flatten_cons] at hj ⊢
      have hlen : hd.length ≤ hd.length + ((tl.take i |>.map List.length).sum + j) := by omega
      rw [add_assoc, List.getElem?_append_right hlen, Nat.add_sub_cancel_left]
      exact ih i (Nat.lt_of_succ_lt_succ hi) hj

private lemma sum_Ico_take_eq (blocks : List (List ℂ)) (l : ℕ) (hl1 : 1 ≤ l)
    (hlk : l ≤ blocks.length) :
    (∑ t ∈ Finset.Ico 1 l, (match blocks[t - 1]? with | some b => b.length | none => 0)) =
      ((blocks.take (l - 1)).map List.length).sum := by
  have hsub : ∀ m ≤ blocks.length,
      (∑ t ∈ Finset.Ico 1 (m + 1),
        (match blocks[t - 1]? with | some b => b.length | none => 0)) =
        ((blocks.take m).map List.length).sum := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih (by omega),
        List.take_succ_eq_append_getElem (by omega : m < blocks.length),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega : m < blocks.length), add_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hl1)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  exact hsub m (by omega)

/-- Direct execution theorem for `momentSumAndSolveProg` on `encodeMomentBlocks blocks`
(`fields.tex:176`). -/
theorem momentSumAndSolveProg_run_encodeMomentBlocks (blocks : List (List ℂ)) :
    let gDeriv : ℕ → ℂ := fun l ↦
      if hl : 1 ≤ l ∧ l ≤ blocks.length then
        (blocks[l - 1]'(by omega)).sum
      else 0
    let sf := run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
      (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)
    sf.halted = true ∧
    sf.steps ≤ 80 * momentBlocksSize blocks ^ 2 + 80 ∧
    sf.rmem 4 = (∑ l ∈ Finset.Icc 1 blocks.length, normLogDerivSeq gDeriv l).re ∧
    sf.rmem 5 = (∑ l ∈ Finset.Icc 1 blocks.length, normLogDerivSeq gDeriv l).im := by
  let k := blocks.length
  let len : ℕ → ℕ := fun l ↦
    match blocks[l - 1]? with
    | some b => b.length
    | none => 0
  let blks : ∀ l, 1 ≤ l → l ≤ k → Fin (len l) → ℂ := fun l hl1 hlk j ↦
    let blk := blocks[l - 1]'(by omega)
    blk[j.1]'(by
      have hlen_l : len l = blk.length := by
        simp [len, blk, List.getElem?_eq_getElem (by omega : l - 1 < blocks.length)]
      exact hlen_l ▸ j.2)
  have hlen : ∀ l, 1 ≤ l → l ≤ k → (encodeMomentBlocks blocks).2 (20 + l) = len l := by
    intro l hl1 hlk
    dsimp only [encodeMomentBlocks, k, len]
    split_ifs <;> try omega
    simp only [show 20 + l - 21 = l - 1 by omega]
    cases blocks[l - 1]? <;> rfl
  have hin : ∀ l (hl1 : 1 ≤ l) (hlk : l ≤ k) (j : Fin (len l)),
      let offset := ∑ t ∈ Finset.Ico 1 l, len t
      let addr := 20 + 8 * (k + 1) + 2 * (offset + j.1)
      (encodeMomentBlocks blocks).1 addr = (blks l hl1 hlk j).re ∧
      (encodeMomentBlocks blocks).1 (addr + 1) = (blks l hl1 hlk j).im := by
    intro l hl1 hlk j
    dsimp only
    let offset := ∑ t ∈ Finset.Ico 1 l, len t
    let addr := 20 + 8 * (k + 1) + 2 * (offset + j.1)
    have hge : 20 + 8 * (blocks.length + 1) ≤ addr := by dsimp only [addr, k]; omega
    have hge1 : 20 + 8 * (blocks.length + 1) ≤ addr + 1 := by dsimp only [addr, k]; omega
    have hq0 : (addr - (20 + 8 * (blocks.length + 1))) / 2 = offset + j.1 := by
      dsimp only [addr, k]; omega
    have hr0 : (addr - (20 + 8 * (blocks.length + 1))) % 2 = 0 := by
      dsimp only [addr, k]; omega
    have hq1 : (addr + 1 - (20 + 8 * (blocks.length + 1))) / 2 = offset + j.1 := by
      dsimp only [addr, k]; omega
    have hr1 : (addr + 1 - (20 + 8 * (blocks.length + 1))) % 2 = 1 := by
      dsimp only [addr, k]; omega
    have hoff : offset = ((blocks.take (l - 1)).map List.length).sum :=
      sum_Ico_take_eq blocks l hl1 hlk
    have hj_lt : j.1 < (blocks[l - 1]'(by omega)).length := by
      have hlen_l : len l = (blocks[l - 1]'(by omega)).length := by
        simp [len, List.getElem?_eq_getElem (by omega : l - 1 < blocks.length)]
      exact hlen_l ▸ j.2
    have hget := flatten_getElem_eq blocks (l - 1) (by omega) j.1 hj_lt
    dsimp only [addr, offset, k] at hge hge1 hq0 hr0 hq1 hr1 hoff
    dsimp only [k, encodeMomentBlocks]
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left hge, hq0, hr0, hoff, hget]
      dsimp only
      rw [ite_eq_left rfl]
    · rw [ite_eq_left hge1, hq1, hr1, hoff, hget]
      dsimp only
      rw [ite_eq_right Nat.one_ne_zero]
  obtain ⟨hhalted, hsteps, hr4, hr5⟩ :=
    momentSumAndSolveProg_correct (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2
      k len blks rfl hlen hin
  have hN_eq : ∑ l ∈ Finset.Icc 1 k, len l = (blocks.map List.length).sum := by
    have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    have : ∀ m ≤ blocks.length,
        (∑ t ∈ Finset.Ico 1 (m + 1), len t) = ((blocks.take m).map List.length).sum := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih (by omega), List.take_succ_eq_append_getElem hm,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_comm]
        simp [len, List.getElem?_eq_getElem hm]
    simpa [k] using this k le_rfl
  have hg_eq : (fun l ↦ if hl : 1 ≤ l ∧ l ≤ k then
        ∑ j : Fin (len l), blks l hl.1 hl.2 j else 0) =
      (fun l ↦ if hl : 1 ≤ l ∧ l ≤ blocks.length then
        (blocks[l - 1]'(by omega)).sum else 0) := by
    ext l
    split_ifs with hl
    · have hlen_l : len l = (blocks[l - 1]'(by omega)).length := by
        simp [len, List.getElem?_eq_getElem (by omega : l - 1 < blocks.length)]
      have hsum_fin : ∀ (xs : List ℂ) (n : ℕ) (hn : n = xs.length),
          (∑ j : Fin n, xs[j.1]'(hn ▸ j.2)) = xs.sum := by
        intro xs n hn; subst hn
        rw [Fin.sum_univ_getElem]
      exact hsum_fin (blocks[l - 1]'(by omega)) (len l) hlen_l
    · rfl
  let N := ∑ l ∈ Finset.Icc 1 k, len l
  have hsz : N + k = momentBlocksSize blocks := by
    dsimp [N, momentBlocksSize, k]
    rw [hN_eq]
  rw [hsz] at hhalted hsteps hr4 hr5
  refine ⟨hhalted, hsteps, ?_, ?_⟩
  · simpa [hg_eq] using hr4
  · simpa [hg_eq] using hr5

/-- **Polynomial-time computability from expectations (`fields.tex:176`)**:
computing `T_k(h; 1)` from the `N = ∑_{l=1}^k len_l` expectations `blocks` is in
`RealRAM.ComputableInPolyTime` with respect to `momentBlocksSize blocks = N + k`. -/
theorem momentSumAndSolve_computableInPolyTime :
    ComputableInPolyTime encodeMomentBlocks momentSolveOutputSpec momentBlocksSize
      (fun blocks z ↦
        let gDeriv : ℕ → ℂ := fun l ↦
          if hl : 1 ≤ l ∧ l ≤ blocks.length then
            (blocks[l - 1]'(by omega)).sum
          else 0
        z = ∑ l ∈ Finset.Icc 1 blocks.length, normLogDerivSeq gDeriv l) := by
  rw [computableInPolyTime_iff]
  refine ⟨2, ?_⟩
  rw [computableInTime_iff]
  refine ⟨momentSumAndSolveProg, 80, by norm_num, fun blocks ↦ ?_⟩
  obtain ⟨hhalted, -, hr4, hr5⟩ := momentSumAndSolveProg_run_encodeMomentBlocks blocks
  refine ⟨80 * momentBlocksSize blocks ^ 2 + 80, le_rfl, ?_, _, rfl, hr4, hr5⟩
  rw [haltsIn_def]
  exact hhalted

/-- Initialization for `momentEvalProg`: reads `nCfg = imem 0`, `l = imem 1`, sets constants
`one = 1`, `c = 0`, `stride = 2 * (l + 1)`, `ptr = 20`, `acc = (0, 0)`,
`outer_cond = (0 < nCfg)`. -/
@[expose] def momentEvalInit : List Instr :=
  [ .rConst 4 0, .rConst 5 0,
    .iConst 2 1, .iConst 3 0, .iAdd 4 1 2, .iAdd 4 4 4,
    .iConst 5 20, .iConst 8 2, .iLt 6 3 0 ]

/-- Pre-inner fragment of `momentEvalProg`: loads probability `p_c = rmem ptr` into `(rmem 0, 1)`
with `rmem 1 := 0`, sets `t = 0`, `tPtr = ptr + 2`, `inner_cond = (0 < l)`. -/
@[expose] def momentEvalPreInner : List Instr :=
  [ .rLoad 0 5, .rConst 1 0, .iConst 7 0, .iAdd 9 5 8, .iLt 10 7 1 ]

/-- Inner body of `momentEvalProg`: multiplies `(rmem 0, 1)` by `(rmem tPtr, rmem (tPtr + 1))`
and advances `tPtr += 2`, `t += 1`. -/
@[expose] def momentEvalInnerBody : List Instr :=
  [ .rLoad 10 9, .iAdd 11 9 2, .rLoad 11 11,
    .rMul 12 0 10, .rMul 14 1 11, .rSub 12 12 14,
    .rMul 13 0 11, .rMul 14 1 10, .rAdd 13 13 14,
    .rMov 0 12, .rMov 1 13,
    .iAdd 9 9 8, .iAdd 7 7 2, .iLt 10 7 1 ]

/-- Post-inner fragment of `momentEvalProg`: adds `(rmem 0, 1)` to `(rmem 4, 5)` and advances
`ptr += stride`, `c += 1`. -/
@[expose] def momentEvalPostInner : List Instr :=
  [ .rAdd 4 4 0, .rAdd 5 5 1, .iAdd 5 5 4, .iAdd 3 3 2, .iLt 6 3 0 ]

/-- Outer body of `momentEvalProg`. -/
@[expose] noncomputable def momentEvalOuterBody : List Instr :=
  seq momentEvalPreInner (seq (whileNZ 10 momentEvalInnerBody) momentEvalPostInner)

/-- Fixed zero-parameter Real-RAM program computing a single expectation
`∑_{c < nCfg} p_c ∏_{t < l} φ_{f t}(c)` in `O(nCfg * (l + 1))` steps (`fields.tex:180`). -/
@[expose] noncomputable def momentEvalProg : List Instr :=
  seq (seq momentEvalInit (whileNZ 6 momentEvalOuterBody)) [.halt]

lemma momentEvalProg_def :
    momentEvalProg = seq (seq momentEvalInit (whileNZ 6 momentEvalOuterBody)) [.halt] := rfl

private lemma isStraightLine_momentEvalInit : IsStraightLine momentEvalInit := by
  simp [momentEvalInit, IsStraightLine]
private lemma isStraightLine_momentEvalPreInner : IsStraightLine momentEvalPreInner := by
  simp [momentEvalPreInner, IsStraightLine]
private lemma isStraightLine_momentEvalInnerBody : IsStraightLine momentEvalInnerBody := by
  simp [momentEvalInnerBody, IsStraightLine]
private lemma isStraightLine_momentEvalPostInner : IsStraightLine momentEvalPostInner := by
  simp [momentEvalPostInner, IsStraightLine]

private lemma momentEvalInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ sf, ExitsAt momentEvalInit s 9 sf ∧
      sf.rmem 4 = 0 ∧ sf.rmem 5 = 0 ∧ (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = s.imem 1 ∧ sf.imem 2 = 1 ∧ sf.imem 3 = 0 ∧
      sf.imem 4 = 2 * (s.imem 1 + 1) ∧ sf.imem 5 = 20 ∧
      sf.imem 6 = (if (0 : ℤ) < s.imem 0 then 1 else 0) ∧ sf.imem 8 = 2 ∧
      (∀ addr ≥ 20, sf.imem addr = s.imem addr) := by
  refine ⟨execList momentEvalInit s,
    by simpa [momentEvalInit] using
      exitsAt_of_isStraightLine isStraightLine_momentEvalInit hs hh, ?_⟩
  simp only [execList, momentEvalInit, execInstr_rConst, execInstr_iConst, execInstr_iAdd,
    execInstr_iLt, State.writeR, State.writeI, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, by ring, trivial, by simp, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega⟩

private lemma momentEvalPreInner_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (_hi5 : 20 ≤ s.imem 5) (hi8 : s.imem 8 = 2) :
    ∃ sf, ExitsAt momentEvalPreInner s 5 sf ∧
      sf.rmem 0 = s.rmem (s.imem 5).natAbs ∧ sf.rmem 1 = 0 ∧
      sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = s.imem 1 ∧ sf.imem 2 = s.imem 2 ∧
      sf.imem 3 = s.imem 3 ∧ sf.imem 4 = s.imem 4 ∧ sf.imem 5 = s.imem 5 ∧
      sf.imem 6 = s.imem 6 ∧ sf.imem 7 = 0 ∧ sf.imem 8 = 2 ∧
      sf.imem 9 = s.imem 5 + 2 ∧
      sf.imem 10 = (if (0 : ℤ) < s.imem 1 then 1 else 0) ∧
      sf.writtenR ⊆ s.writtenR ∪ {0, 1} ∧
      sf.writtenI ⊆ s.writtenI ∪ {7, 9, 10} := by
  refine ⟨execList momentEvalPreInner s,
    by simpa [momentEvalPreInner] using
      exitsAt_of_isStraightLine isStraightLine_momentEvalPreInner hs hh, ?_⟩
  simp only [execList, momentEvalPreInner, execInstr_rLoad, execInstr_rConst, execInstr_iConst,
    execInstr_iAdd, execInstr_iLt, State.writeR, State.writeI, Function.update_apply, hi8,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    by simp,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma momentEvalInnerBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hi2 : s.imem 2 = 1) (hi8 : s.imem 8 = 2) (hi9 : 20 ≤ s.imem 9) :
    let ptr := (s.imem 9).natAbs
    let x_re := s.rmem ptr
    let x_im := s.rmem (ptr + 1)
    ∃ sf, ExitsAt momentEvalInnerBody s 14 sf ∧
      sf.rmem 0 = s.rmem 0 * x_re - s.rmem 1 * x_im ∧
      sf.rmem 1 = s.rmem 0 * x_im + s.rmem 1 * x_re ∧
      sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = s.imem 1 ∧ sf.imem 2 = 1 ∧
      sf.imem 3 = s.imem 3 ∧ sf.imem 4 = s.imem 4 ∧ sf.imem 5 = s.imem 5 ∧
      sf.imem 6 = s.imem 6 ∧ sf.imem 7 = s.imem 7 + 1 ∧ sf.imem 8 = 2 ∧
      sf.imem 9 = s.imem 9 + 2 ∧
      sf.imem 10 = (if s.imem 7 + 1 < s.imem 1 then 1 else 0) ∧
      sf.writtenR ⊆ s.writtenR ∪ {0, 1, 10, 11, 12, 13, 14} ∧
      sf.writtenI ⊆ s.writtenI ∪ {7, 9, 10, 11} := by
  dsimp only
  refine ⟨execList momentEvalInnerBody s,
    by simpa [momentEvalInnerBody] using
      exitsAt_of_isStraightLine isStraightLine_momentEvalInnerBody hs hh, ?_⟩
  let s1 := execList [ .rLoad 10 9, .iAdd 11 9 2, .rLoad 11 11,
    .rMul 12 0 10, .rMul 14 1 11, .rSub 12 12 14, .rMul 13 0 11 ] s
  let s2 := execList [ .rMul 14 1 10, .rAdd 13 13 14,
    .rMov 0 12, .rMov 1 13, .iAdd 9 9 8, .iAdd 7 7 2, .iLt 10 7 1 ] s1
  have hsplit : execList momentEvalInnerBody s = s2 := by
    change execList (([ .rLoad 10 9, .iAdd 11 9 2, .rLoad 11 11,
      .rMul 12 0 10, .rMul 14 1 11, .rSub 12 12 14, .rMul 13 0 11 ] : List Instr) ++
      ([ .rMul 14 1 10, .rAdd 13 13 14,
      .rMov 0 12, .rMov 1 13, .iAdd 9 9 8, .iAdd 7 7 2, .iLt 10 7 1 ] : List Instr)) s = s2
    rw [execList_append]
  rw [hsplit]
  have hp1 : (s.imem 9 + 1).natAbs = (s.imem 9).natAbs + 1 := by omega
  have hne10 : (s.imem 9).natAbs + 1 ≠ 10 := by omega
  have hs1 : s1.rmem 1 = s.rmem 1 ∧ s1.rmem 4 = s.rmem 4 ∧ s1.rmem 5 = s.rmem 5 ∧
      s1.rmem 10 = s.rmem (s.imem 9).natAbs ∧
      s1.rmem 12 = s.rmem 0 * s.rmem (s.imem 9).natAbs -
        s.rmem 1 * s.rmem ((s.imem 9).natAbs + 1) ∧
      s1.rmem 13 = s.rmem 0 * s.rmem ((s.imem 9).natAbs + 1) ∧
      (∀ addr ≥ 20, s1.rmem addr = s.rmem addr) ∧
      s1.imem = (s.writeI 11 (s.imem 9 + 1)).imem ∧
      s1.writtenR ⊆ s.writtenR ∪ {10, 11, 12, 13, 14} ∧
      s1.writtenI ⊆ s.writtenI ∪ {11} := by
    simp only [s1, execList, execInstr_rLoad, execInstr_iAdd, execInstr_rMul, execInstr_rSub,
      State.writeR, State.writeI, Function.update_apply, hi2, Nat.reduceEqDiff, ↓reduceIte]
    rw [hp1]
    refine ⟨trivial, trivial, trivial, trivial,
      by simp [hne10],
      by simp [hne10],
      fun addr haddr ↦ by split_ifs <;> first | rfl | omega, trivial,
      by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto,
      by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto⟩
  rcases hs1 with ⟨hs1_1, hs1_4, hs1_5, hs1_10, hs1_12, hs1_13, hs1_20, hs1_im, hs1_wR, hs1_wI⟩
  have hs1_i : s1.imem 0 = s.imem 0 ∧ s1.imem 1 = s.imem 1 ∧ s1.imem 2 = 1 ∧
      s1.imem 3 = s.imem 3 ∧ s1.imem 4 = s.imem 4 ∧ s1.imem 5 = s.imem 5 ∧
      s1.imem 6 = s.imem 6 ∧ s1.imem 7 = s.imem 7 ∧ s1.imem 8 = 2 ∧ s1.imem 9 = s.imem 9 := by
    rw [hs1_im]; simp [State.writeI, hi2, hi8]
  simp only [s2, execList, execInstr, State.writeR, State.writeI, Function.update_apply,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨by simp [hs1_12],
    by simp [hs1_13, hs1_1, hs1_10],
    by simp [hs1_4],
    by simp [hs1_5],
    fun addr haddr ↦ by split_ifs <;> first | exact hs1_20 addr haddr | omega,
    by rw [hs1_i.1], by rw [hs1_i.2.1], by rw [hs1_i.2.2.1], by rw [hs1_i.2.2.2.1],
    by rw [hs1_i.2.2.2.2.1], by rw [hs1_i.2.2.2.2.2.1], by rw [hs1_i.2.2.2.2.2.2.1],
    by simp [hs1_i.2.2.2.2.2.2.2.1, hs1_i.2.2.1],
    by rw [hs1_i.2.2.2.2.2.2.2.2.1],
    by simp [hs1_i.2.2.2.2.2.2.2.2.2, hs1_i.2.2.2.2.2.2.2.2.1],
    by simp [hs1_i.2.2.2.2.2.2.2.1, hs1_i.2.2.1, hs1_i.2.1],
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | h
      · simp
      · simp
      · simp
      · simp
      · have hx1 := hs1_wR h
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx1
        tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | h
      · simp
      · simp
      · simp
      · have hx1 := hs1_wI h
        simp only [Finset.mem_union, Finset.mem_singleton] at hx1
        tauto⟩

private lemma momentEvalPostInner_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ sf, ExitsAt momentEvalPostInner s 5 sf ∧
      sf.rmem 4 = s.rmem 4 + s.rmem 0 ∧ sf.rmem 5 = s.rmem 5 + s.rmem 1 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = s.imem 1 ∧ sf.imem 2 = s.imem 2 ∧
      sf.imem 3 = s.imem 3 + s.imem 2 ∧ sf.imem 4 = s.imem 4 ∧
      sf.imem 5 = s.imem 5 + s.imem 4 ∧
      sf.imem 6 = (if s.imem 3 + s.imem 2 < s.imem 0 then 1 else 0) ∧
      sf.imem 8 = s.imem 8 ∧
      sf.writtenR ⊆ s.writtenR ∪ {4, 5} ∧
      sf.writtenI ⊆ s.writtenI ∪ {3, 5, 6} := by
  refine ⟨execList momentEvalPostInner s,
    by simpa [momentEvalPostInner] using
      exitsAt_of_isStraightLine isStraightLine_momentEvalPostInner hs hh, ?_⟩
  simp only [execList, momentEvalPostInner, execInstr_rAdd, execInstr_iAdd, execInstr_iLt,
    State.writeR, State.writeI, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

/-- Correctness and `O(nCfg * (l + 1))` step bound for `momentEvalProg`:
given `nCfg = i0 0`, `l = i0 1`, probability weights `prob c = r0 (20 + 2 * (l + 1) * c)`,
and potential factors `vals c t = (r0 (+ 2*(t+1)), r0 (+ 2*(t+1) + 1))`, `momentEvalProg` halts
within `20 * nCfg * (l + 1) + 15` steps with `∑ c : Fin nCfg, (prob c : ℂ) * ∏ t : Fin l, vals c t`
stored at `(rmem 4, rmem 5)`. -/
theorem momentEvalProg_correct (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (nCfg l : ℕ)
    (prob : Fin nCfg → ℝ) (vals : Fin nCfg → Fin l → ℂ)
    (hn : i0 0 = nCfg) (hl : i0 1 = l)
    (hp : ∀ c : Fin nCfg, r0 (20 + 2 * (l + 1) * c.1) = prob c)
    (hv : ∀ (c : Fin nCfg) (t : Fin l),
      r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1)) = (vals c t).re ∧
      r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1) + 1) = (vals c t).im) :
    let sf := run momentEvalProg (20 * nCfg * (l + 1) + 15) (State.init r0 i0)
    sf.halted = true ∧
    sf.steps ≤ 20 * nCfg * (l + 1) + 15 ∧
    sf.rmem 4 = (∑ c : Fin nCfg, (prob c : ℂ) * ∏ t : Fin l, vals c t).re ∧
    sf.rmem 5 = (∑ c : Fin nCfg, (prob c : ℂ) * ∏ t : Fin l, vals c t).im := by
  set s0 := State.init r0 i0
  obtain ⟨s1, hExInit, hs1_r4, hs1_r5, hs1_r20, hs1_i0, hs1_i1, hs1_i2, hs1_i3, hs1_i4,
    hs1_i5, hs1_i6, hs1_i8, _⟩ := momentEvalInit_exitsAt (s := s0) rfl rfl
  let InvOut : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 0 = nCfg ∧ im 1 = l ∧ im 2 = 1 ∧ im 4 = 2 * ((l : ℤ) + 1) ∧ im 8 = 2 ∧
    (∀ addr ≥ 20, rm addr = r0 addr) ∧
    (∃ c : ℕ, c ≤ nCfg ∧
      im 3 = c ∧
      im 5 = 20 + 2 * ((l : ℤ) + 1) * (c : ℤ) ∧
      im 6 = (if c < nCfg then 1 else 0) ∧
      rm 4 = (∑ u : Fin nCfg, if u.1 < c then (prob u : ℂ) * ∏ t : Fin l, vals u t else 0).re ∧
      rm 5 = (∑ u : Fin nCfg, if u.1 < c then (prob u : ℂ) * ∏ t : Fin l, vals u t else 0).im)
  let varOut : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ (nCfg - (im 3).natAbs)
  let WR_all : Finset ℕ := Finset.range 20
  let WI_all : Finset ℕ := Finset.range 16
  have hInv1 : InvOut s1.rmem s1.imem := by
    refine ⟨hs1_i0.trans hn, hs1_i1.trans hl, hs1_i2, by rw [hs1_i4, show s0.imem 1 = l from hl],
      hs1_i8, fun addr haddr ↦ hs1_r20 addr haddr, 0, Nat.zero_le _, hs1_i3, hs1_i5, ?_, ?_, ?_⟩
    · rw [hs1_i6, show s0.imem 0 = nCfg from hn]; split_ifs <;> omega
    · simp [hs1_r4]
    · simp [hs1_r5]
  have hStepOuter : ∀ s : State, s.pc = 0 → s.halted = false → InvOut s.rmem s.imem →
      s.imem 6 ≠ 0 →
      ∃ tBody s',
        ExitsAt momentEvalOuterBody { s with pc := 0, steps := s.steps + 1 } tBody s' ∧
        tBody ≤ 16 * l + 11 ∧
        InvOut s'.rmem s'.imem ∧
        varOut s'.rmem s'.imem < varOut s.rmem s.imem ∧
        s'.writtenR ⊆ s.writtenR ∪ WR_all ∧
        s'.writtenI ⊆ s.writtenI ∪ WI_all := by
    intro s _ hsh hInv hcond
    rcases hInv with ⟨hi0, hi1, hi2, hi4, hi8, hr20, c, hcle, hi3, hi5, hi6, hr4, hr5⟩
    have hclt : c < nCfg := by
      by_contra hge
      rw [ite_eq_right hge] at hi6
      exact hcond hi6
    have hcast_eq : ((2 * (l + 1) * c : ℕ) : ℤ) = 2 * ((l : ℤ) + 1) * (c : ℤ) := by
      push_cast; ring
    obtain ⟨sPre, hExPre, hp_r0, hp_r1, hp_r4, hp_r5, hp_r20, hp_i0, hp_i1, hp_i2, hp_i3, hp_i4,
      hp_i5, hp_i6, hp_i7, hp_i8, hp_i9, hp_i10, hp_wR, hp_wI⟩ :=
      momentEvalPreInner_exitsAt (s := { s with pc := 0, steps := s.steps + 1 })
        rfl hsh (by dsimp only; rw [hi5, ← hcast_eq]; omega) hi8
    dsimp only at hp_r0 hp_r1 hp_r4 hp_r5 hp_r20 hp_i0 hp_i1 hp_i2 hp_i3 hp_i4
    dsimp only at hp_i5 hp_i6 hp_i7 hp_i8 hp_i9 hp_i10 hp_wR hp_wI
    have hptr0 : (s.imem 5).natAbs = 20 + 2 * (l + 1) * c := by
      rw [hi5, ← hcast_eq]; omega
    rw [hptr0, hr20 _ (by omega), hp ⟨c, hclt⟩] at hp_r0
    let InvIn : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
      im 0 = nCfg ∧ im 1 = l ∧ im 2 = 1 ∧ im 3 = c ∧ im 4 = 2 * ((l : ℤ) + 1) ∧
      im 5 = 20 + 2 * ((l : ℤ) + 1) * (c : ℤ) ∧ im 6 = s.imem 6 ∧ im 8 = 2 ∧
      rm 4 = s.rmem 4 ∧ rm 5 = s.rmem 5 ∧
      (∀ addr ≥ 20, rm addr = r0 addr) ∧
      (∃ t : ℕ, t ≤ l ∧
        im 7 = t ∧
        im 9 = 20 + 2 * ((l : ℤ) + 1) * (c : ℤ) + 2 * ((t : ℤ) + 1) ∧
        im 10 = (if t < l then 1 else 0) ∧
        rm 0 = ((prob ⟨c, hclt⟩ : ℂ) *
          ∏ u : Fin l, if u.1 < t then vals ⟨c, hclt⟩ u else 1).re ∧
        rm 1 = ((prob ⟨c, hclt⟩ : ℂ) *
          ∏ u : Fin l, if u.1 < t then vals ⟨c, hclt⟩ u else 1).im)
    let varIn : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ (l - (im 7).natAbs)
    have hInvIn0 : InvIn sPre.rmem sPre.imem := by
      refine ⟨hp_i0.trans hi0, hp_i1.trans hi1, hp_i2.trans hi2, hp_i3.trans hi3,
        hp_i4.trans hi4, hp_i5.trans hi5, hp_i6, hp_i8, hp_r4, hp_r5,
        fun addr haddr ↦ (hp_r20 addr haddr).trans (hr20 addr haddr),
        0, Nat.zero_le _, hp_i7, ?_, ?_, ?_, ?_⟩
      · rw [hp_i9, hi5]; ring
      · rw [hp_i10, hi1]; split_ifs <;> omega
      · simp [hp_r0]
      · simp [hp_r1]
    have hInLoop : ∃ tIn sIn,
        ExitsAt (whileNZ 10 momentEvalInnerBody) { sPre with pc := 0 } tIn sIn ∧
        tIn ≤ varIn sPre.rmem sPre.imem * (14 + 2) + 1 ∧
        InvIn sIn.rmem sIn.imem ∧
        sIn.imem 10 = 0 ∧
        sIn.writtenR ⊆ sPre.writtenR ∪ WR_all ∧
        sIn.writtenI ⊆ sPre.writtenI ∪ WI_all := by
      apply whileNZ_exitsAt_of_variant 10 momentEvalInnerBody InvIn varIn 14 WR_all WI_all _
        (s := { sPre with pc := 0 }) rfl hExPre.2.2.2 hInvIn0
      intro si _ hsih hInvSi hcondi
      rcases hInvSi with ⟨hii0, hii1, hii2, hii3, hii4, hii5, hii6, hii8, hir4, hir5, hir20,
        t, htle, hii7, hii9, hii10, hir0, hir1⟩
      have htlt : t < l := by
        by_contra hge
        rw [ite_eq_right hge] at hii10
        exact hcondi hii10
      obtain ⟨sb, hExB, hb_r0, hb_r1, hb_r4, hb_r5, hb_r20, hb_i0, hb_i1, hb_i2, hb_i3, hb_i4,
        hb_i5, hb_i6, hb_i7, hb_i8, hb_i9, hb_i10, hb_wR, hb_wI⟩ :=
        momentEvalInnerBody_exitsAt (s := { si with pc := 0, steps := si.steps + 1 })
          rfl hsih hii2 hii8 (by dsimp only; rw [hii9, ← hcast_eq]; omega)
      dsimp only at hb_r0 hb_r1 hb_r4 hb_r5 hb_r20 hb_i0 hb_i1 hb_i2 hb_i3 hb_i4
      dsimp only at hb_i5 hb_i6 hb_i7 hb_i8 hb_i9 hb_i10 hb_wR hb_wI
      have hptr9 : (si.imem 9).natAbs = 20 + 2 * (l + 1) * c + 2 * (t + 1) := by
        rw [hii9, ← hcast_eq]; omega
      rw [hptr9, hir20 (20 + 2 * (l + 1) * c + 2 * (t + 1)) (by omega),
        hir20 (20 + 2 * (l + 1) * c + 2 * (t + 1) + 1) (by omega)] at hb_r0 hb_r1
      have hvt := hv ⟨c, hclt⟩ ⟨t, htlt⟩
      dsimp only at hvt
      rw [hvt.1, hvt.2] at hb_r0 hb_r1
      have hprod_step :
          (∏ u : Fin l, if u.1 < t + 1 then vals ⟨c, hclt⟩ u else 1) =
          (∏ u : Fin l, if u.1 < t then vals ⟨c, hclt⟩ u else 1) * vals ⟨c, hclt⟩ ⟨t, htlt⟩ := by
        have hmul : ∀ u : Fin l,
            (if u.1 < t + 1 then vals ⟨c, hclt⟩ u else 1) =
            (if u.1 < t then vals ⟨c, hclt⟩ u else 1) *
              (if u = ⟨t, htlt⟩ then vals ⟨c, hclt⟩ ⟨t, htlt⟩ else 1) := by
          intro u
          rcases lt_trichotomy u.1 t with h1 | h2 | h3
          · have hne : u ≠ ⟨t, htlt⟩ := by intro he; rw [he] at h1; exact lt_irrefl _ h1
            simp [h1, hne, show u.1 < t + 1 by omega]
          · have heq : u = ⟨t, htlt⟩ := Fin.ext h2
            subst heq
            simp
          · have hne : u ≠ ⟨t, htlt⟩ := by intro he; rw [he] at h3; exact lt_irrefl _ h3
            simp [hne, show ¬(u.1 < t) by omega, show ¬(u.1 < t + 1) by omega]
        simp only [hmul, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsubR : ({0, 1, 10, 11, 12, 13, 14} : Finset ℕ) ⊆ WR_all := by
        dsimp [WR_all]; decide
      have hsubI : ({7, 9, 10, 11} : Finset ℕ) ⊆ WI_all := by dsimp [WI_all]; decide
      refine ⟨14, sb, hExB, le_rfl, ?_, ?_,
        Finset.Subset.trans hb_wR (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans hsubR Finset.subset_union_right)),
        Finset.Subset.trans hb_wI (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans hsubI Finset.subset_union_right))⟩
      · refine ⟨hb_i0.trans hii0, hb_i1.trans hii1, hb_i2, hb_i3.trans hii3,
          hb_i4.trans hii4, hb_i5.trans hii5, hb_i6.trans hii6, hb_i8,
          hb_r4.trans hir4, hb_r5.trans hir5,
          fun addr haddr ↦ (hb_r20 addr haddr).trans (hir20 addr haddr),
          t + 1, htlt, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hb_i7, hii7]; omega
        · rw [hb_i9, hii9]; push_cast; ring
        · rw [hb_i10, hii7, hii1]; split_ifs <;> omega
        · have hre := Complex.mul_re ((prob ⟨c, hclt⟩ : ℂ) *
              ∏ u : Fin l, if u.1 < t then vals ⟨c, hclt⟩ u else 1)
            (vals ⟨c, hclt⟩ ⟨t, htlt⟩)
          rw [hb_r0, hir0, hir1, hprod_step, ← mul_assoc, hre]
        · have him := Complex.mul_im ((prob ⟨c, hclt⟩ : ℂ) *
              ∏ u : Fin l, if u.1 < t then vals ⟨c, hclt⟩ u else 1)
            (vals ⟨c, hclt⟩ ⟨t, htlt⟩)
          rw [hb_r1, hir0, hir1, hprod_step, ← mul_assoc, him]
      · dsimp [varIn]; rw [hb_i7, hii7]; omega
    obtain ⟨tIn, sIn, hExIn, htIn_le, hInvIn, _, hsIn_wR, hsIn_wI⟩ := hInLoop
    rcases hInvIn with ⟨hin_i0, hin_i1, hin_i2, hin_i3, hin_i4, hin_i5, hin_i6, hin_i8,
      hin_r4, hin_r5, hin_r20, tEnd, htEnd_le, hin_i7, hin_i9, hin_i10, hin_r0, hin_r1⟩
    have htEnd_eq : tEnd = l := by
      by_contra hne
      have hlt : tEnd < l := by omega
      rw [ite_eq_left hlt] at hin_i10
      omega
    rw [htEnd_eq] at hin_r0 hin_r1
    have hif_t : ∀ u : Fin l, (if u.1 < l then vals ⟨c, hclt⟩ u else 1) = vals ⟨c, hclt⟩ u :=
      fun u ↦ by simp [u.2]
    simp_rw [hif_t] at hin_r0 hin_r1
    obtain ⟨sPost, hExPost, ho_r4, ho_r5, ho_r20, ho_i0, ho_i1, ho_i2, ho_i3, ho_i4, ho_i5,
      ho_i6, ho_i8, ho_wR, ho_wI⟩ :=
      momentEvalPostInner_exitsAt (s := { sIn with pc := 0 }) rfl hExIn.2.2.2
    dsimp only at ho_r4 ho_r5 ho_r20 ho_i0 ho_i1 ho_i2 ho_i3 ho_i4 ho_i5 ho_i6 ho_i8 ho_wR ho_wI
    have hvar_in : varIn sPre.rmem sPre.imem = l := by dsimp [varIn]; rw [hp_i7]; omega
    have htIn_bound : tIn ≤ 16 * l + 1 := by
      rw [hvar_in] at htIn_le
      linarith [htIn_le]
    have hsum_step : ∀ u : Fin nCfg,
        (if u.1 < c + 1 then (prob u : ℂ) * ∏ t : Fin l, vals u t else 0) =
        (if u.1 < c then (prob u : ℂ) * ∏ t : Fin l, vals u t else 0) +
          (if u = ⟨c, hclt⟩ then (prob ⟨c, hclt⟩ : ℂ) * ∏ t : Fin l, vals ⟨c, hclt⟩ t else 0) := by
      intro u
      rcases lt_trichotomy u.1 c with h1 | h2 | h3
      · have hne : u ≠ ⟨c, hclt⟩ := by intro he; rw [he] at h1; exact lt_irrefl _ h1
        simp [h1, hne, show u.1 < c + 1 by omega]
      · have heq : u = ⟨c, hclt⟩ := Fin.ext h2
        subst heq; simp
      · have hne : u ≠ ⟨c, hclt⟩ := by intro he; rw [he] at h3; exact lt_irrefl _ h3
        simp [hne, show ¬(u.1 < c) by omega, show ¬(u.1 < c + 1) by omega]
    have hsum_re : (∑ u : Fin nCfg, if u.1 < c + 1 then (prob u : ℂ) *
          ∏ t : Fin l, vals u t else 0).re =
        (∑ u : Fin nCfg, if u.1 < c then (prob u : ℂ) * ∏ t : Fin l, vals u t else 0).re +
          ((prob ⟨c, hclt⟩ : ℂ) * ∏ t : Fin l, vals ⟨c, hclt⟩ t).re := by
      simp only [hsum_step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Complex.add_re]
    have hsum_im : (∑ u : Fin nCfg, if u.1 < c + 1 then (prob u : ℂ) *
          ∏ t : Fin l, vals u t else 0).im =
        (∑ u : Fin nCfg, if u.1 < c then (prob u : ℂ) * ∏ t : Fin l, vals u t else 0).im +
          ((prob ⟨c, hclt⟩ : ℂ) * ∏ t : Fin l, vals ⟨c, hclt⟩ t).im := by
      simp only [hsum_step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Complex.add_im]
    have hExComb : ExitsAt momentEvalOuterBody { s with pc := 0, steps := s.steps + 1 }
        (5 + (tIn + 5)) { sPost with pc := momentEvalOuterBody.length } := by
      have h1 := seq_exitsAt rfl hExPre (seq_exitsAt rfl hExIn hExPost)
      have hpc_eq : ({ { sPost with
          pc := (seq (whileNZ 10 momentEvalInnerBody) momentEvalPostInner).length } with
          pc := (seq momentEvalPreInner (seq (whileNZ 10 momentEvalInnerBody)
            momentEvalPostInner)).length } : State) =
          { sPost with pc := momentEvalOuterBody.length } := by
        ext <;> rfl
      exact hpc_eq ▸ h1
    have hWR_pre : ({0, 1} : Finset ℕ) ⊆ WR_all := by dsimp [WR_all]; decide
    have hWI_pre : ({7, 9, 10} : Finset ℕ) ⊆ WI_all := by dsimp [WI_all]; decide
    have hWR_post : ({4, 5} : Finset ℕ) ⊆ WR_all := by dsimp [WR_all]; decide
    have hWI_post : ({3, 5, 6} : Finset ℕ) ⊆ WI_all := by dsimp [WI_all]; decide
    refine ⟨5 + (tIn + 5), { sPost with pc := momentEvalOuterBody.length }, hExComb, by omega,
      ?_, ?_,
      Finset.Subset.trans ho_wR (Finset.union_subset
        (Finset.Subset.trans hsIn_wR (Finset.union_subset
          (Finset.Subset.trans hp_wR (Finset.union_subset Finset.subset_union_left
            (Finset.Subset.trans hWR_pre Finset.subset_union_right)))
          Finset.subset_union_right))
        (Finset.Subset.trans hWR_post Finset.subset_union_right)),
      Finset.Subset.trans ho_wI (Finset.union_subset
        (Finset.Subset.trans hsIn_wI (Finset.union_subset
          (Finset.Subset.trans hp_wI (Finset.union_subset Finset.subset_union_left
            (Finset.Subset.trans hWI_pre Finset.subset_union_right)))
          Finset.subset_union_right))
        (Finset.Subset.trans hWI_post Finset.subset_union_right))⟩
    · refine ⟨ho_i0.trans hin_i0, ho_i1.trans hin_i1, ho_i2.trans hin_i2, ho_i4.trans hin_i4,
        ho_i8.trans hin_i8, fun addr haddr ↦ (ho_r20 addr haddr).trans (hin_r20 addr haddr),
        c + 1, hclt, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ho_i3, hin_i3, hin_i2]; omega
      · rw [ho_i5, hin_i5, hin_i4]; push_cast; ring
      · rw [ho_i6, hin_i3, hin_i2, hin_i0]; split_ifs <;> omega
      · rw [ho_r4, hin_r4, hr4, hin_r0, hsum_re]
      · rw [ho_r5, hin_r5, hr5, hin_r1, hsum_im]
    · dsimp [varOut]; rw [ho_i3, hin_i3, hin_i2, hi3]; omega
  obtain ⟨tOut, sOut, hExOut, htOut_le, hInvOut, _, _, _⟩ :=
    whileNZ_exitsAt_of_variant 6 momentEvalOuterBody InvOut varOut (16 * l + 11) WR_all WI_all
      hStepOuter (s := { s1 with pc := 0 }) rfl hExInit.2.2.2 hInv1
  rcases hInvOut with ⟨_, _, _, _, _, _, cEnd, hcEnd_le, _, _, hcEnd_cond, hr4End, hr5End⟩
  have hcEnd_eq : cEnd = nCfg := by
    by_contra hne
    have hlt : cEnd < nCfg := by omega
    rw [ite_eq_left hlt] at hcEnd_cond
    omega
  rw [hcEnd_eq] at hr4End hr5End
  have hif_c : ∀ u : Fin nCfg, (if u.1 < nCfg then (prob u : ℂ) * ∏ t : Fin l, vals u t else 0) =
      (prob u : ℂ) * ∏ t : Fin l, vals u t := fun u ↦ by simp [u.2]
  simp_rw [hif_c] at hr4End hr5End
  let evalCore := seq momentEvalInit (whileNZ 6 momentEvalOuterBody)
  have hExCore : ExitsAt evalCore s0 (9 + tOut) { sOut with pc := evalCore.length } :=
    seq_exitsAt rfl hExInit hExOut
  have hEmbCore : EmbedsAt momentEvalProg 0 evalCore := by
    rw [momentEvalProg_def, seq_def]; exact embedsAt_progConcat_left evalCore [.halt]
  have hEmbHalt : EmbedsAt momentEvalProg evalCore.length [.halt] := by
    rw [momentEvalProg_def, seq_def]; exact embedsAt_progConcat_right evalCore [.halt]
  have hrun_core : run momentEvalProg (9 + tOut) s0 = { sOut with pc := evalCore.length } := by
    have hs0_pc : ({ s0 with pc := 0 + s0.pc } : State) = s0 := by ext <;> simp [s0]
    have hr := run_embedsAt_of_exitsAt hEmbCore hExCore
    rw [hs0_pc] at hr
    have hpc_eq : ({ sOut with pc := 0 + evalCore.length } : State) =
        { sOut with pc := evalCore.length } := by ext <;> simp
    exact hr.trans hpc_eq
  have hget_halt : momentEvalProg[evalCore.length]? = some .halt := by
    have hg := hEmbHalt 0 (by simp); simpa [Instr.shiftTarget] using hg
  let tExact := (9 + tOut) + 1
  have hrun_halt : run momentEvalProg tExact s0 =
      { sOut with pc := evalCore.length, steps := sOut.steps + 1, halted := true } := by
    rw [run_add, hrun_core, run_succ, run_zero]
    rw [step_of_getElem?_some (s := { sOut with pc := evalCore.length }) hExOut.2.2.2 hget_halt]
    simp [execInstr]
  have hvar1 : varOut s1.rmem s1.imem = nCfg := by dsimp [varOut]; rw [hs1_i3]; omega
  have htOut_bound : tOut ≤ nCfg * (16 * l + 13) + 1 := by simpa [hvar1] using htOut_le
  have ht_le : tExact ≤ 20 * nCfg * (l + 1) + 15 := by
    have hmul : nCfg * (16 * l + 13) ≤ nCfg * (20 * (l + 1)) :=
      Nat.mul_le_mul_left nCfg (by omega)
    have hassoc : nCfg * (20 * (l + 1)) = 20 * nCfg * (l + 1) := by ring
    omega
  have hHalts : HaltsIn momentEvalProg s0 tExact := by rw [haltsIn_def, hrun_halt]
  have hsf_eq : run momentEvalProg (20 * nCfg * (l + 1) + 15) s0 =
      { sOut with pc := evalCore.length, steps := sOut.steps + 1, halted := true } := by
    rw [hHalts.run_eq_of_le ht_le, hrun_halt]
  refine ⟨by rw [hsf_eq], ?_, ?_, ?_⟩
  · simpa only [s0, State.init_steps, Nat.zero_add] using
      steps_run_le momentEvalProg (20 * nCfg * (l + 1) + 15) s0
  · rw [hsf_eq]; exact hr4End
  · rw [hsf_eq]; exact hr5End

end MomentSumAndEvalProgs

end Papers.arxiv_2608_03687
