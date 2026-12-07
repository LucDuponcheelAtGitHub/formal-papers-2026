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

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Algorithms for Triangular Logarithmic Derivatives and Moment Evaluation

Formal two-bank Real-RAM (`PaperLib.Computability.RealRAM`) programs and step-bound complexity
proofs for:

1. **Triangular Leibniz solver (`triLogDerivProg`)**: given `(g^{(1)}(0), ..., g^{(k)}(0)) ∈ ℂ^k`
   (`g(0) = 1`), computes `(h^{(1)}(0), ..., h^{(k)}(0))` via `(2.1.4)` and evaluates
   `T_k(h; 1) = ∑_{l=1}^k h^{(l)}(0) / l!` in `O(k^2)` Real-RAM steps (`Lemma (2.1)`,
   `fields.tex:236, 254-255`).
2. **Expectation-to-Taylor solver (`momentSumAndSolveProg`)**: sums the `N = ∑_{l=1}^k m^l`
   expectations `E[φ_{i_1} ⋯ φ_{i_l}]` into `(g^{(1)}(0), ..., g^{(k)}(0))` and runs the
   triangular solver in `O((N + k)^2)` Real-RAM steps (`ComputableInPolyTime`, `fields.tex:176`).
3. **Single-moment evaluator (`momentEvalProg`)**: computes a single `l`-fold expectation
   `∑_y p_y ∏_{t=0}^{l-1} φ_{f t}(y)` over `nCfg` local configurations in `O((l + 1) * nCfg)`
   Real-RAM steps (`fields.tex:180`).

## Source correspondence

* `fields.tex`, Sections `(1.5)`, `(2.1)` (`Lemma (2.1)`, `(2.1.4)`), and `(2.2)`,
  `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open PaperLib.Computability.RealRAM

section RecurrenceAlgebra

/-- Normalized logarithmic-derivative recurrence
`a_l = b_l - (1 / l) * ∑_{i=1}^{l-1} (l - i) a_{l-i} b_i`, where `b_l = gDeriv l / l!`. -/
noncomputable def normLogDerivSeq (gDeriv : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | l + 1 =>
    gDeriv (l + 1) / (((l + 1).factorial : ℝ) : ℂ) -
      (∑ i ∈ Finset.Ico 1 (l + 1),
        (((l + 1 - i : ℕ) : ℝ) : ℂ) *
          ((if _ : 1 ≤ i then normLogDerivSeq gDeriv (l + 1 - i) else 0) *
            (gDeriv i / ((i.factorial : ℝ) : ℂ)))) /
        (((l + 1 : ℕ) : ℝ) : ℂ)

@[simp]
theorem normLogDerivSeq_zero (gDeriv : ℕ → ℂ) : normLogDerivSeq gDeriv 0 = 0 := by
  simp [normLogDerivSeq]

theorem normLogDerivSeq_succ (gDeriv : ℕ → ℂ) (l : ℕ) :
    normLogDerivSeq gDeriv (l + 1) =
      gDeriv (l + 1) / (((l + 1).factorial : ℝ) : ℂ) -
        (∑ i ∈ Finset.Ico 1 (l + 1),
          (((l + 1 - i : ℕ) : ℝ) : ℂ) *
            (normLogDerivSeq gDeriv (l + 1 - i) *
              (gDeriv i / ((i.factorial : ℝ) : ℂ)))) /
          (((l + 1 : ℕ) : ℝ) : ℂ) := by
  conv_lhs => rw [normLogDerivSeq]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  split_ifs
  rfl

/-- Unnormalized triangular recurrence matching `logDerivSeq` without importing
`TaylorApproximation`. -/
noncomputable def triLogSeq (gDeriv : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | l + 1 =>
    gDeriv (l + 1) - ∑ i ∈ Finset.Ico 1 (l + 1),
      (Nat.choose l i : ℂ) *
        (if _ : 1 ≤ i then triLogSeq gDeriv (l + 1 - i) else 0) * gDeriv i

@[simp]
theorem triLogSeq_zero (gDeriv : ℕ → ℂ) : triLogSeq gDeriv 0 = 0 := by
  simp [triLogSeq]

theorem triLogSeq_succ (gDeriv : ℕ → ℂ) (l : ℕ) :
    triLogSeq gDeriv (l + 1) =
      gDeriv (l + 1) - ∑ i ∈ Finset.Ico 1 (l + 1),
        (Nat.choose l i : ℂ) * triLogSeq gDeriv (l + 1 - i) * gDeriv i := by
  conv_lhs => rw [triLogSeq]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  split_ifs
  rfl

/-- Exact factorial identity `l! * normLogDerivSeq gDeriv l = triLogSeq gDeriv l`. -/
theorem factorial_mul_normLogDerivSeq_eq_triLogSeq (gDeriv : ℕ → ℂ) (l : ℕ) :
    ((l.factorial : ℝ) : ℂ) * normLogDerivSeq gDeriv l = triLogSeq gDeriv l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · simp
    · have hm1 : (((m + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hfac_ne : (((m + 1).factorial : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
      have hfac_split : (((m + 1).factorial : ℝ) : ℂ) =
          (((m + 1 : ℕ) : ℝ) : ℂ) * ((m.factorial : ℝ) : ℂ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [normLogDerivSeq_succ, triLogSeq_succ, mul_sub]
      rw [mul_div_cancel₀ _ hfac_ne]
      congr 1
      rw [hfac_split, mul_comm (((m + 1 : ℕ) : ℝ) : ℂ) ((m.factorial : ℝ) : ℂ)]
      rw [mul_assoc, mul_div_cancel₀ _ hm1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
      have him_le : i ≤ m := Nat.lt_succ_iff.mp him
      have hlt : m + 1 - i < m + 1 := by omega
      have hih := ih (m + 1 - i) hlt
      have hfac_i_ne : ((i.factorial : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos i).ne'
      have hfac_sub_ne : (((m + 1 - i).factorial : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (m + 1 - i)).ne'
      have hfac_sub : (((m + 1 - i).factorial : ℝ) : ℂ) =
          (((m + 1 - i : ℕ) : ℝ) : ℂ) * (((m - i).factorial : ℝ) : ℂ) := by
        have hpos : m + 1 - i = (m - i) + 1 := by omega
        rw [hpos, Nat.factorial_succ]
        push_cast
        ring
      have hchoose_nat : Nat.choose m i * i.factorial * (m - i).factorial = m.factorial :=
        Nat.choose_mul_factorial_mul_factorial him_le
      have hchoose : (Nat.choose m i : ℂ) * ((i.factorial : ℝ) : ℂ) *
          (((m - i).factorial : ℝ) : ℂ) = ((m.factorial : ℝ) : ℂ) := by
        exact_mod_cast hchoose_nat
      have hnorm_eq : normLogDerivSeq gDeriv (m + 1 - i) =
          triLogSeq gDeriv (m + 1 - i) / (((m + 1 - i).factorial : ℝ) : ℂ) := by
        rw [← hih, mul_div_cancel_left₀ _ hfac_sub_ne]
      rw [hnorm_eq, ← hchoose]
      calc ((Nat.choose m i : ℂ) * ((i.factorial : ℝ) : ℂ) * (((m - i).factorial : ℝ) : ℂ)) *
            ((((m + 1 - i : ℕ) : ℝ) : ℂ) *
              ((triLogSeq gDeriv (m + 1 - i) / (((m + 1 - i).factorial : ℝ) : ℂ)) *
                (gDeriv i / ((i.factorial : ℝ) : ℂ))))
          = ((Nat.choose m i : ℂ) * triLogSeq gDeriv (m + 1 - i) * gDeriv i) *
              ((((m + 1 - i : ℕ) : ℝ) : ℂ) * (((m - i).factorial : ℝ) : ℂ) /
                (((m + 1 - i).factorial : ℝ) : ℂ)) *
              (((i.factorial : ℝ) : ℂ) / ((i.factorial : ℝ) : ℂ)) := by ring
        _ = (Nat.choose m i : ℂ) * triLogSeq gDeriv (m + 1 - i) * gDeriv i := by
            rw [← hfac_sub, div_self hfac_sub_ne, div_self hfac_i_ne, mul_one, mul_one]

theorem normLogDerivSeq_eq_triLogSeq_div_factorial (gDeriv : ℕ → ℂ) (l : ℕ) :
    normLogDerivSeq gDeriv l = triLogSeq gDeriv l / ((l.factorial : ℝ) : ℂ) := by
  have hfac : ((l.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
  rw [← factorial_mul_normLogDerivSeq_eq_triLogSeq, mul_div_cancel_left₀ _ hfac]

end RecurrenceAlgebra

section ExecListHelpers

private lemma execList_append (p₁ p₂ : List Instr) (s : State) :
    execList (p₁ ++ p₂) s = execList p₂ (execList p₁ s) := by
  induction p₁ generalizing s with
  | nil => rfl
  | cons a t ih => simp [execList, ih]

private lemma execInstr_rConst (dst : ℕ) (v : ℝ) (s : State) :
    execInstr (.rConst dst v) s =
      { (s.writeR dst v) with pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_rLoad (dst ptr : ℕ) (s : State) :
    execInstr (.rLoad dst ptr) s =
      { (s.writeR dst (s.rmem (s.imem ptr).natAbs)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_rStore (ptr src : ℕ) (s : State) :
    execInstr (.rStore ptr src) s =
      { (s.writeR (s.imem ptr).natAbs (s.rmem src)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_rAdd (dst a b : ℕ) (s : State) :
    execInstr (.rAdd dst a b) s =
      { (s.writeR dst (s.rmem a + s.rmem b)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_rSub (dst a b : ℕ) (s : State) :
    execInstr (.rSub dst a b) s =
      { (s.writeR dst (s.rmem a - s.rmem b)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_rMul (dst a b : ℕ) (s : State) :
    execInstr (.rMul dst a b) s =
      { (s.writeR dst (s.rmem a * s.rmem b)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_rDiv (dst a b : ℕ) (s : State) :
    execInstr (.rDiv dst a b) s =
      { (s.writeR dst (s.rmem a / s.rmem b)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_iConst (dst : ℕ) (v : ℤ) (s : State) :
    execInstr (.iConst dst v) s =
      { (s.writeI dst v) with pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_iLoad (dst ptr : ℕ) (s : State) :
    execInstr (.iLoad dst ptr) s =
      { (s.writeI dst (s.imem (s.imem ptr).natAbs)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_iAdd (dst a b : ℕ) (s : State) :
    execInstr (.iAdd dst a b) s =
      { (s.writeI dst (s.imem a + s.imem b)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_iSub (dst a b : ℕ) (s : State) :
    execInstr (.iSub dst a b) s =
      { (s.writeI dst (s.imem a - s.imem b)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_iMul (dst a b : ℕ) (s : State) :
    execInstr (.iMul dst a b) s =
      { (s.writeI dst (s.imem a * s.imem b)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

private lemma execInstr_iLt (dst a b : ℕ) (s : State) :
    execInstr (.iLt dst a b) s =
      { (s.writeI dst (if s.imem a < s.imem b then 1 else 0)) with
        pc := s.pc + 1, steps := s.steps + 1 } := rfl

end ExecListHelpers

section TriangularSolverProg

/-- Initialization straight-line fragment for `triLogDerivProg`. -/
@[expose] def triLogInit : List Instr :=
  [ .rConst 0 1, .rConst 1 1, .rConst 4 0, .rConst 5 0, .rConst 7 1,
    .iConst 1 1, .iConst 2 1, .iAdd 7 0 1, .iConst 8 8, .iConst 12 20,
    .iConst 13 2, .iConst 14 4, .iConst 15 6, .iLt 5 2 7 ]

/-- Pre-inner-loop fragment for `triLogDerivProg`. -/
@[expose] def triLogPreInner : List Instr :=
  [ .rMul 0 0 1, .iMul 9 2 8, .iAdd 9 9 12,
    .rLoad 14 9, .iAdd 11 9 1, .rLoad 15 11,
    .rDiv 16 14 0, .rDiv 17 15 0,
    .iAdd 10 9 13, .rStore 10 16, .iAdd 11 10 1, .rStore 11 17,
    .rConst 2 0, .rConst 3 0, .iConst 3 1, .rSub 6 1 7, .iLt 6 3 2 ]

/-- Inner-loop body for `triLogDerivProg`: accumulates `(l - i) * a_{l-i} * b_i` into `sum`. -/
@[expose] def triLogInnerBody : List Instr :=
  [ .iSub 4 2 3, .iMul 10 4 8, .iAdd 10 10 12, .iAdd 10 10 14,
    .rLoad 8 10, .iAdd 11 10 1, .rLoad 9 11,
    .iMul 10 3 8, .iAdd 10 10 12, .iAdd 10 10 13,
    .rLoad 10 10, .iAdd 11 10 1, .rLoad 11 11,
    .rMul 12 8 10, .rMul 14 9 11, .rSub 12 12 14,
    .rMul 13 8 11, .rMul 14 9 10, .rAdd 13 13 14,
    .rMul 12 6 12, .rMul 13 6 13,
    .rAdd 2 2 12, .rAdd 3 3 13,
    .rSub 6 6 7, .iAdd 3 3 1, .iLt 6 3 2 ]

/-- Post-inner-loop fragment for `triLogDerivProg`. -/
@[expose] def triLogPostInner : List Instr :=
  [ .rDiv 14 2 1, .rDiv 15 3 1, .rSub 18 16 14, .rSub 19 17 15,
    .iAdd 10 9 14, .rStore 10 18, .iAdd 11 10 1, .rStore 11 19,
    .rMul 14 0 18, .rMul 15 0 19,
    .iAdd 10 9 15, .rStore 10 14, .iAdd 11 10 1, .rStore 11 15,
    .rAdd 4 4 18, .rAdd 5 5 19,
    .rAdd 1 1 7, .iAdd 2 2 1, .iLt 5 2 7 ]

/-- Outer-loop body of `triLogDerivProg`. -/
@[expose] noncomputable def triLogOuterBody : List Instr :=
  seq triLogPreInner (seq (whileNZ 6 triLogInnerBody) triLogPostInner)

/-- Relocatable core (without trailing `.halt`) of `triLogDerivProg`. -/
@[expose] noncomputable def triLogCore : List Instr :=
  seq triLogInit (whileNZ 5 triLogOuterBody)

/-- Fixed zero-parameter Real-RAM program solving the triangular system `(2.1.4)` and evaluating
the Taylor polynomial `T_k(h; 1)` in `O(k^2)` steps (`fields.tex:236, 254-255`). -/
@[expose] noncomputable def triLogDerivProg : List Instr :=
  seq triLogCore [.halt]

lemma triLogDerivProg_def : triLogDerivProg = seq triLogCore [.halt] := rfl

private lemma isStraightLine_triLogInit : IsStraightLine triLogInit := by
  simp [triLogInit, IsStraightLine]
private lemma isStraightLine_triLogPreInner : IsStraightLine triLogPreInner := by
  simp [triLogPreInner, IsStraightLine]
private lemma isStraightLine_triLogInnerBody : IsStraightLine triLogInnerBody := by
  simp [triLogInnerBody, IsStraightLine]
private lemma isStraightLine_triLogPostInner : IsStraightLine triLogPostInner := by
  simp [triLogPostInner, IsStraightLine]

private lemma triLogInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ sf, ExitsAt triLogInit s 14 sf ∧
      sf.rmem 0 = 1 ∧ sf.rmem 1 = 1 ∧ sf.rmem 4 = 0 ∧ sf.rmem 5 = 0 ∧ sf.rmem 7 = 1 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = 1 ∧
      sf.imem 5 = (if (1 : ℤ) < s.imem 0 + 1 then 1 else 0) ∧
      sf.imem 7 = s.imem 0 + 1 ∧ sf.imem 8 = 8 ∧ sf.imem 12 = 20 ∧
      sf.imem 13 = 2 ∧ sf.imem 14 = 4 ∧ sf.imem 15 = 6 ∧
      sf.writtenR ⊆ s.writtenR ∪ {0, 1, 4, 5, 7} ∧
      sf.writtenI ⊆ s.writtenI ∪ {1, 2, 5, 7, 8, 12, 13, 14, 15} := by
  refine ⟨execList triLogInit s,
    by simpa [triLogInit] using exitsAt_of_isStraightLine isStraightLine_triLogInit hs hh, ?_⟩
  have h1 : triLogInit =
      ([.rConst 0 1, .rConst 1 1, .rConst 4 0, .rConst 5 0, .rConst 7 1] : List Instr) ++
      ([.iConst 1 1, .iConst 2 1, .iAdd 7 0 1, .iConst 8 8, .iConst 12 20] : List Instr) ++
      ([.iConst 13 2, .iConst 14 4, .iConst 15 6, .iLt 5 2 7] : List Instr) := rfl
  rw [h1, execList_append, execList_append]
  simp only [execList, execInstr_rConst, execInstr_iConst, execInstr_iAdd, execInstr_iLt,
    State.writeR, State.writeI, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, by simp, trivial, trivial, trivial, trivial, trivial, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma triLogPreInner_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hi1 : s.imem 1 = 1) (hi2 : 1 ≤ s.imem 2) (hi8 : s.imem 8 = 8) (hi12 : s.imem 12 = 20)
    (hi13 : s.imem 13 = 2) :
    let l := s.imem 2
    let base := (20 + 8 * l).natAbs
    let fact' := s.rmem 0 * s.rmem 1
    let g_re := s.rmem base
    let g_im := s.rmem (base + 1)
    ∃ sf, ExitsAt triLogPreInner s 17 sf ∧
      sf.rmem 0 = fact' ∧ sf.rmem 1 = s.rmem 1 ∧ sf.rmem 2 = 0 ∧ sf.rmem 3 = 0 ∧
      sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      sf.rmem 6 = s.rmem 1 - s.rmem 7 ∧ sf.rmem 7 = s.rmem 7 ∧
      sf.rmem 16 = g_re / fact' ∧ sf.rmem 17 = g_im / fact' ∧
      sf.rmem (base + 2) = g_re / fact' ∧ sf.rmem (base + 3) = g_im / fact' ∧
      (∀ addr ≥ 20, addr ≠ base + 2 → addr ≠ base + 3 → sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = l ∧ sf.imem 3 = 1 ∧
      sf.imem 5 = s.imem 5 ∧ sf.imem 6 = (if (1 : ℤ) < l then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = 8 ∧ sf.imem 9 = 20 + 8 * l ∧
      sf.imem 12 = 20 ∧ sf.imem 13 = 2 ∧ sf.imem 14 = s.imem 14 ∧ sf.imem 15 = s.imem 15 ∧
      sf.writtenR ⊆ s.writtenR ∪ {0, 2, 3, 6, 14, 15, 16, 17, base + 2, base + 3} ∧
      sf.writtenI ⊆ s.writtenI ∪ {3, 6, 9, 10, 11} := by
  dsimp only
  refine ⟨execList triLogPreInner s,
    by simpa [triLogPreInner] using
      exitsAt_of_isStraightLine isStraightLine_triLogPreInner hs hh, ?_⟩
  let s1 := execList [ .rMul 0 0 1, .iMul 9 2 8, .iAdd 9 9 12,
    .rLoad 14 9, .iAdd 11 9 1, .rLoad 15 11 ] s
  let s2 := execList [ .rDiv 16 14 0, .rDiv 17 15 0,
    .iAdd 10 9 13, .rStore 10 16, .iAdd 11 10 1, .rStore 11 17 ] s1
  let s3 := execList [ .rConst 2 0, .rConst 3 0, .iConst 3 1, .rSub 6 1 7, .iLt 6 3 2 ] s2
  have hsplit : execList triLogPreInner s = s3 := by
    change execList (([ .rMul 0 0 1, .iMul 9 2 8, .iAdd 9 9 12,
      .rLoad 14 9, .iAdd 11 9 1, .rLoad 15 11 ] : List Instr) ++
      ([ .rDiv 16 14 0, .rDiv 17 15 0,
      .iAdd 10 9 13, .rStore 10 16, .iAdd 11 10 1, .rStore 11 17 ] : List Instr) ++
      ([ .rConst 2 0, .rConst 3 0, .iConst 3 1, .rSub 6 1 7, .iLt 6 3 2 ] : List Instr)) s = s3
    rw [execList_append, execList_append]
  rw [hsplit]
  have hb : (s.imem 2 * 8 + 20).natAbs = (20 + 8 * s.imem 2).natAbs := by omega
  have hb1 : (s.imem 2 * 8 + 20 + 1).natAbs = (20 + 8 * s.imem 2).natAbs + 1 := by omega
  have hb2 : (20 + 8 * s.imem 2 + 2).natAbs = (20 + 8 * s.imem 2).natAbs + 2 := by omega
  have hb3 : (20 + 8 * s.imem 2 + 2 + 1).natAbs = (20 + 8 * s.imem 2).natAbs + 3 := by omega
  have hge28 : 28 ≤ (20 + 8 * s.imem 2).natAbs := by omega
  have hs1 : s1.rmem 0 = s.rmem 0 * s.rmem 1 ∧ s1.rmem 1 = s.rmem 1 ∧ s1.rmem 4 = s.rmem 4 ∧
      s1.rmem 5 = s.rmem 5 ∧ s1.rmem 7 = s.rmem 7 ∧
      s1.rmem 14 = s.rmem (20 + 8 * s.imem 2).natAbs ∧
      s1.rmem 15 = s.rmem ((20 + 8 * s.imem 2).natAbs + 1) ∧
      (∀ addr ≥ 20, s1.rmem addr = s.rmem addr) ∧
      s1.imem 0 = s.imem 0 ∧ s1.imem 1 = 1 ∧ s1.imem 2 = s.imem 2 ∧
      s1.imem 5 = s.imem 5 ∧ s1.imem 7 = s.imem 7 ∧ s1.imem 8 = 8 ∧
      s1.imem 9 = 20 + 8 * s.imem 2 ∧ s1.imem 12 = 20 ∧ s1.imem 13 = 2 ∧
      s1.imem 14 = s.imem 14 ∧ s1.imem 15 = s.imem 15 ∧
      s1.writtenR ⊆ s.writtenR ∪ {0, 14, 15} ∧
      s1.writtenI ⊆ s.writtenI ∪ {9, 11} := by
    simp only [s1, execList, execInstr_rMul, execInstr_iMul, execInstr_iAdd, execInstr_rLoad,
      State.writeR, State.writeI, Function.update_apply, hi1, hi8, hi12, Nat.reduceEqDiff,
      ↓reduceIte]
    rw [hb, hb1]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_,
      fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
      trivial, trivial, trivial, trivial, trivial, trivial, by ring, trivial,
      hi13, trivial, trivial,
      by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto,
      by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto⟩
    · simp [show (20 + 8 * s.imem 2).natAbs ≠ 0 by omega]
    · simp [show (20 + 8 * s.imem 2).natAbs + 1 ≠ 14 by omega]
  rcases hs1 with ⟨hs1_0, hs1_1, hs1_4, hs1_5, hs1_7, hs1_14, hs1_15, hs1_20,
    hs1_i0, hs1_i1, hs1_i2, hs1_i5, hs1_i7, hs1_i8, hs1_i9, hs1_i12, hs1_i13, hs1_i14, hs1_i15,
    hs1_wR, hs1_wI⟩
  have hs2 : s2.rmem 0 = s1.rmem 0 ∧ s2.rmem 1 = s1.rmem 1 ∧ s2.rmem 4 = s1.rmem 4 ∧
      s2.rmem 5 = s1.rmem 5 ∧ s2.rmem 7 = s1.rmem 7 ∧
      s2.rmem 16 = s1.rmem 14 / s1.rmem 0 ∧ s2.rmem 17 = s1.rmem 15 / s1.rmem 0 ∧
      s2.rmem ((20 + 8 * s.imem 2).natAbs + 2) = s1.rmem 14 / s1.rmem 0 ∧
      s2.rmem ((20 + 8 * s.imem 2).natAbs + 3) = s1.rmem 15 / s1.rmem 0 ∧
      (∀ addr ≥ 20, addr ≠ (20 + 8 * s.imem 2).natAbs + 2 →
        addr ≠ (20 + 8 * s.imem 2).natAbs + 3 → s2.rmem addr = s1.rmem addr) ∧
      s2.imem 0 = s1.imem 0 ∧ s2.imem 1 = 1 ∧ s2.imem 2 = s1.imem 2 ∧
      s2.imem 5 = s1.imem 5 ∧ s2.imem 7 = s1.imem 7 ∧ s2.imem 8 = 8 ∧
      s2.imem 9 = 20 + 8 * s.imem 2 ∧ s2.imem 12 = 20 ∧ s2.imem 13 = 2 ∧
      s2.imem 14 = s1.imem 14 ∧ s2.imem 15 = s1.imem 15 ∧
      s2.writtenR ⊆ s1.writtenR ∪ {16, 17, (20 + 8 * s.imem 2).natAbs + 2,
        (20 + 8 * s.imem 2).natAbs + 3} ∧
      s2.writtenI ⊆ s1.writtenI ∪ {10, 11} := by
    simp only [s2, execList, execInstr_rDiv, execInstr_iAdd, execInstr_rStore,
      State.writeR, State.writeI, Function.update_apply, hs1_i1, hs1_i9, hs1_i13,
      hb2, hb3, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      trivial, trivial, trivial, trivial, trivial, hs1_i8, trivial, hs1_i12, trivial,
      trivial, trivial,
      by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto,
      by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto⟩
    all_goals (try intro addr haddr hna hnb); split_ifs <;> first | rfl | omega
  rcases hs2 with ⟨hs2_0, hs2_1, hs2_4, hs2_5, hs2_7, hs2_16, hs2_17, hs2_b2, hs2_b3, hs2_20,
    hs2_i0, hs2_i1, hs2_i2, hs2_i5, hs2_i7, hs2_i8, hs2_i9, hs2_i12, hs2_i13, hs2_i14, hs2_i15,
    hs2_wR, hs2_wI⟩
  have hs3 : s3.rmem 0 = s2.rmem 0 ∧ s3.rmem 1 = s2.rmem 1 ∧ s3.rmem 2 = 0 ∧ s3.rmem 3 = 0 ∧
      s3.rmem 4 = s2.rmem 4 ∧ s3.rmem 5 = s2.rmem 5 ∧ s3.rmem 6 = s2.rmem 1 - s2.rmem 7 ∧
      s3.rmem 7 = s2.rmem 7 ∧ s3.rmem 16 = s2.rmem 16 ∧ s3.rmem 17 = s2.rmem 17 ∧
      (∀ addr ≥ 20, s3.rmem addr = s2.rmem addr) ∧
      s3.imem 0 = s2.imem 0 ∧ s3.imem 1 = s2.imem 1 ∧ s3.imem 2 = s2.imem 2 ∧ s3.imem 3 = 1 ∧
      s3.imem 5 = s2.imem 5 ∧ s3.imem 6 = (if (1 : ℤ) < s2.imem 2 then 1 else 0) ∧
      s3.imem 7 = s2.imem 7 ∧ s3.imem 8 = s2.imem 8 ∧ s3.imem 9 = s2.imem 9 ∧
      s3.imem 12 = s2.imem 12 ∧ s3.imem 13 = s2.imem 13 ∧ s3.imem 14 = s2.imem 14 ∧
      s3.imem 15 = s2.imem 15 ∧
      s3.writtenR ⊆ s2.writtenR ∪ {2, 3, 6} ∧
      s3.writtenI ⊆ s2.writtenI ∪ {3, 6} := by
    simp only [s3, execList, execInstr_rConst, execInstr_iConst, execInstr_rSub, execInstr_iLt,
      State.writeR, State.writeI, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial,
      by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto,
      by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto⟩
  refine ⟨hs3.1.trans (hs2_0.trans hs1_0), hs3.2.1.trans (hs2_1.trans hs1_1), hs3.2.2.1,
    hs3.2.2.2.1, hs3.2.2.2.2.1.trans (hs2_4.trans hs1_4),
    hs3.2.2.2.2.2.1.trans (hs2_5.trans hs1_5),
    by rw [hs3.2.2.2.2.2.2.1, hs2_1, hs2_7, hs1_1, hs1_7],
    hs3.2.2.2.2.2.2.2.1.trans (hs2_7.trans hs1_7),
    by rw [hs3.2.2.2.2.2.2.2.2.1, hs2_16, hs1_14, hs1_0],
    by rw [hs3.2.2.2.2.2.2.2.2.2.1, hs2_17, hs1_15, hs1_0],
    by rw [hs3.2.2.2.2.2.2.2.2.2.2.1 _ (by omega), hs2_b2, hs1_14, hs1_0],
    by rw [hs3.2.2.2.2.2.2.2.2.2.2.1 _ (by omega), hs2_b3, hs1_15, hs1_0],
    fun addr haddr hna hnb ↦
      (hs3.2.2.2.2.2.2.2.2.2.2.1 addr haddr).trans
        ((hs2_20 addr haddr hna hnb).trans (hs1_20 addr haddr)),
    hs3.2.2.2.2.2.2.2.2.2.2.2.1.trans (hs2_i0.trans hs1_i0),
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs2_i1,
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hs2_i2.trans hs1_i2),
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hs2_i5.trans hs1_i5),
    by rw [hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs2_i2, hs1_i2],
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hs2_i7.trans hs1_i7),
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs2_i8,
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs2_i9,
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs2_i12,
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs2_i13,
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hs2_i14.trans hs1_i14),
    hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hs2_i15.trans hs1_i15),
    Finset.Subset.trans hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.union_subset
      (Finset.Subset.trans hs2_wR (Finset.union_subset
        (Finset.Subset.trans hs1_wR (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
        (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
      (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)),
    Finset.Subset.trans hs3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Finset.union_subset
      (Finset.Subset.trans hs2_wI (Finset.union_subset
        (Finset.Subset.trans hs1_wI (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
        (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
      (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right))⟩

private lemma triLogInner_stepA {s : State} (hi1 : s.imem 1 = 1) (_hi2 : 1 ≤ s.imem 2)
    (_hi3 : 1 ≤ s.imem 3) (_hi3_lt : s.imem 3 < s.imem 2)
    (hi8 : s.imem 8 = 8) (hi12 : s.imem 12 = 20) (hi14 : s.imem 14 = 4) :
    let addrA := (20 + 8 * (s.imem 2 - s.imem 3)).natAbs + 4
    ∃ sf, execList [ .iSub 4 2 3, .iMul 10 4 8, .iAdd 10 10 12, .iAdd 10 10 14,
        .rLoad 8 10, .iAdd 11 10 1, .rLoad 9 11 ] s = sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 ∧ sf.rmem 2 = s.rmem 2 ∧
      sf.rmem 3 = s.rmem 3 ∧ sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      sf.rmem 6 = s.rmem 6 ∧ sf.rmem 7 = s.rmem 7 ∧
      sf.rmem 8 = s.rmem addrA ∧ sf.rmem 9 = s.rmem (addrA + 1) ∧
      sf.rmem 16 = s.rmem 16 ∧ sf.rmem 17 = s.rmem 17 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = s.imem 2 ∧ sf.imem 3 = s.imem 3 ∧
      sf.imem 5 = s.imem 5 ∧ sf.imem 7 = s.imem 7 ∧ sf.imem 8 = 8 ∧ sf.imem 9 = s.imem 9 ∧
      sf.imem 12 = 20 ∧ sf.imem 13 = s.imem 13 ∧ sf.imem 14 = 4 ∧ sf.imem 15 = s.imem 15 ∧
      sf.writtenR ⊆ s.writtenR ∪ {8, 9} ∧ sf.writtenI ⊆ s.writtenI ∪ {4, 10, 11} := by
  have hA0 : ((s.imem 2 - s.imem 3) * 8 + 20 + 4).natAbs =
      (20 + 8 * (s.imem 2 - s.imem 3)).natAbs + 4 := by omega
  have hA1 : ((s.imem 2 - s.imem 3) * 8 + 20 + 4 + 1).natAbs =
      (20 + 8 * (s.imem 2 - s.imem 3)).natAbs + 4 + 1 := by omega
  refine ⟨_, rfl, ?_⟩
  simp only [execList, execInstr_iSub, execInstr_iMul, execInstr_iAdd, execInstr_rLoad,
    State.writeR, State.writeI, Function.update_apply, hi1, hi8, hi12, hi14, hA0, hA1,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    by split_ifs <;> first | rfl | omega,
    trivial, trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma triLogInner_stepB {s : State} (hi1 : s.imem 1 = 1) (hi3 : 1 ≤ s.imem 3)
    (hi8 : s.imem 8 = 8) (hi12 : s.imem 12 = 20) (hi13 : s.imem 13 = 2) :
    let addrB := (20 + 8 * s.imem 3).natAbs + 2
    ∃ sf, execList [ .iMul 10 3 8, .iAdd 10 10 12, .iAdd 10 10 13,
        .rLoad 10 10, .iAdd 11 10 1, .rLoad 11 11 ] s = sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 ∧ sf.rmem 2 = s.rmem 2 ∧
      sf.rmem 3 = s.rmem 3 ∧ sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      sf.rmem 6 = s.rmem 6 ∧ sf.rmem 7 = s.rmem 7 ∧ sf.rmem 8 = s.rmem 8 ∧
      sf.rmem 9 = s.rmem 9 ∧
      sf.rmem 10 = s.rmem addrB ∧ sf.rmem 11 = s.rmem (addrB + 1) ∧
      sf.rmem 16 = s.rmem 16 ∧ sf.rmem 17 = s.rmem 17 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = s.imem 2 ∧ sf.imem 3 = s.imem 3 ∧
      sf.imem 5 = s.imem 5 ∧ sf.imem 7 = s.imem 7 ∧ sf.imem 8 = 8 ∧ sf.imem 9 = s.imem 9 ∧
      sf.imem 12 = 20 ∧ sf.imem 13 = 2 ∧ sf.imem 14 = s.imem 14 ∧ sf.imem 15 = s.imem 15 ∧
      sf.writtenR ⊆ s.writtenR ∪ {10, 11} ∧ sf.writtenI ⊆ s.writtenI ∪ {10, 11} := by
  have hB0 : (s.imem 3 * 8 + 20 + 2).natAbs = (20 + 8 * s.imem 3).natAbs + 2 := by omega
  have hB1 : (s.imem 3 * 8 + 20 + 2 + 1).natAbs = (20 + 8 * s.imem 3).natAbs + 2 + 1 := by omega
  refine ⟨_, rfl, ?_⟩
  simp only [execList, execInstr_iMul, execInstr_iAdd, execInstr_rLoad,
    State.writeR, State.writeI, Function.update_apply, hi1, hi8, hi12, hi13, hB0, hB1,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, by split_ifs <;> first | rfl | omega, trivial, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma triLogInner_stepC (s : State) :
    ∃ sf, execList [ .rMul 12 8 10, .rMul 14 9 11, .rSub 12 12 14,
        .rMul 13 8 11, .rMul 14 9 10, .rAdd 13 13 14 ] s = sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 ∧ sf.rmem 2 = s.rmem 2 ∧
      sf.rmem 3 = s.rmem 3 ∧ sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      sf.rmem 6 = s.rmem 6 ∧ sf.rmem 7 = s.rmem 7 ∧
      sf.rmem 12 = s.rmem 8 * s.rmem 10 - s.rmem 9 * s.rmem 11 ∧
      sf.rmem 13 = s.rmem 8 * s.rmem 11 + s.rmem 9 * s.rmem 10 ∧
      sf.rmem 16 = s.rmem 16 ∧ sf.rmem 17 = s.rmem 17 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧ sf.imem = s.imem ∧
      sf.writtenR ⊆ s.writtenR ∪ {12, 13, 14} ∧ sf.writtenI ⊆ s.writtenI := by
  refine ⟨_, rfl, ?_⟩
  simp only [execList, execInstr_rMul, execInstr_rSub, execInstr_rAdd, State.writeR,
    Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    subset_rfl⟩

private lemma triLogInner_stepD (s : State) :
    ∃ sf, execList [ .rMul 12 6 12, .rMul 13 6 13, .rAdd 2 2 12, .rAdd 3 3 13,
        .rSub 6 6 7, .iAdd 3 3 1, .iLt 6 3 2 ] s = sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 ∧
      sf.rmem 2 = s.rmem 2 + s.rmem 6 * s.rmem 12 ∧
      sf.rmem 3 = s.rmem 3 + s.rmem 6 * s.rmem 13 ∧
      sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      sf.rmem 6 = s.rmem 6 - s.rmem 7 ∧ sf.rmem 7 = s.rmem 7 ∧
      sf.rmem 16 = s.rmem 16 ∧ sf.rmem 17 = s.rmem 17 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = s.imem 1 ∧ sf.imem 2 = s.imem 2 ∧
      sf.imem 3 = s.imem 3 + s.imem 1 ∧ sf.imem 5 = s.imem 5 ∧
      sf.imem 6 = (if s.imem 3 + s.imem 1 < s.imem 2 then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = s.imem 8 ∧ sf.imem 9 = s.imem 9 ∧
      sf.imem 12 = s.imem 12 ∧ sf.imem 13 = s.imem 13 ∧
      sf.imem 14 = s.imem 14 ∧ sf.imem 15 = s.imem 15 ∧
      sf.writtenR ⊆ s.writtenR ∪ {2, 3, 6, 12, 13} ∧ sf.writtenI ⊆ s.writtenI ∪ {3, 6} := by
  refine ⟨_, rfl, ?_⟩
  simp only [execList, execInstr_rMul, execInstr_rAdd, execInstr_rSub, execInstr_iAdd,
    execInstr_iLt, State.writeR, State.writeI, Function.update_apply,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma triLogInnerBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hi1 : s.imem 1 = 1) (hi2 : 1 ≤ s.imem 2) (hi3 : 1 ≤ s.imem 3) (hi3_lt : s.imem 3 < s.imem 2)
    (hi8 : s.imem 8 = 8) (hi12 : s.imem 12 = 20) (hi13 : s.imem 13 = 2) (hi14 : s.imem 14 = 4) :
    let l := s.imem 2
    let i := s.imem 3
    let addrA := (20 + 8 * (l - i)).natAbs + 4
    let addrB := (20 + 8 * i).natAbs + 2
    let a_re := s.rmem addrA
    let a_im := s.rmem (addrA + 1)
    let b_re := s.rmem addrB
    let b_im := s.rmem (addrB + 1)
    let prod_re := a_re * b_re - a_im * b_im
    let prod_im := a_re * b_im + a_im * b_re
    ∃ sf, ExitsAt triLogInnerBody s 26 sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 ∧
      sf.rmem 2 = s.rmem 2 + s.rmem 6 * prod_re ∧
      sf.rmem 3 = s.rmem 3 + s.rmem 6 * prod_im ∧
      sf.rmem 4 = s.rmem 4 ∧ sf.rmem 5 = s.rmem 5 ∧
      sf.rmem 6 = s.rmem 6 - s.rmem 7 ∧ sf.rmem 7 = s.rmem 7 ∧
      sf.rmem 16 = s.rmem 16 ∧ sf.rmem 17 = s.rmem 17 ∧
      (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = l ∧ sf.imem 3 = i + 1 ∧
      sf.imem 5 = s.imem 5 ∧ sf.imem 6 = (if i + 1 < l then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = 8 ∧ sf.imem 9 = s.imem 9 ∧
      sf.imem 12 = 20 ∧ sf.imem 13 = 2 ∧ sf.imem 14 = 4 ∧ sf.imem 15 = s.imem 15 ∧
      sf.writtenR ⊆ s.writtenR ∪ {2, 3, 6, 8, 9, 10, 11, 12, 13, 14} ∧
      sf.writtenI ⊆ s.writtenI ∪ {3, 4, 6, 10, 11} := by
  dsimp only
  obtain ⟨sA, hA_eq, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha16, ha17, ha20,
    hai0, hai1, hai2, hai3, hai5, hai7, hai8, hai9, hai12, hai13, hai14, hai15, hawR, hawI⟩ :=
    triLogInner_stepA hi1 hi2 hi3 hi3_lt hi8 hi12 hi14
  obtain ⟨sB, hB_eq, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb16, hb17,
    hb20, hbi0, hbi1, hbi2, hbi3, hbi5, hbi7, hbi8, hbi9, hbi12, hbi13, hbi14, hbi15, hbwR,
    hbwI⟩ := triLogInner_stepB hai1 (by omega) hai8 hai12 (hai13.trans hi13)
  obtain ⟨sC, hC_eq, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc12, hc13, hc16, hc17, hc20, hcim,
    hcwR, hcwI⟩ := triLogInner_stepC sB
  obtain ⟨sD, hD_eq, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd16, hd17, hd20,
    hdi0, hdi1, hdi2, hdi3, hdi5, hdi6, hdi7, hdi8, hdi9, hdi12, hdi13, hdi14, hdi15,
    hdwR, hdwI⟩ := triLogInner_stepD sC
  have hEx := exitsAt_of_isStraightLine isStraightLine_triLogInnerBody hs hh
  have hlen : triLogInnerBody.length = 26 := rfl
  have hcomb : execList triLogInnerBody s = sD := by
    change execList (([ .iSub 4 2 3, .iMul 10 4 8, .iAdd 10 10 12, .iAdd 10 10 14,
        .rLoad 8 10, .iAdd 11 10 1, .rLoad 9 11 ] : List Instr) ++
      ([ .iMul 10 3 8, .iAdd 10 10 12, .iAdd 10 10 13,
        .rLoad 10 10, .iAdd 11 10 1, .rLoad 11 11 ] : List Instr) ++
      ([ .rMul 12 8 10, .rMul 14 9 11, .rSub 12 12 14,
        .rMul 13 8 11, .rMul 14 9 10, .rAdd 13 13 14 ] : List Instr) ++
      ([ .rMul 12 6 12, .rMul 13 6 13, .rAdd 2 2 12, .rAdd 3 3 13,
        .rSub 6 6 7, .iAdd 3 3 1, .iLt 6 3 2 ] : List Instr)) s = sD
    rw [execList_append, execList_append, execList_append, hA_eq, hB_eq, hC_eq, hD_eq]
  rw [hlen, hcomb] at hEx
  refine ⟨sD, hEx, hd0.trans (hc0.trans (hb0.trans ha0)),
    hd1.trans (hc1.trans (hb1.trans ha1)),
    by rw [hd2, hc2, hc6, hc12, hb2, hb6, hb8, hb9, hb10, hb11, ha2, ha6, ha8, ha9,
        ha20 _ (by omega), ha20 _ (by omega), hai3],
    by rw [hd3, hc3, hc6, hc13, hb3, hb6, hb8, hb9, hb10, hb11, ha3, ha6, ha8, ha9,
        ha20 _ (by omega), ha20 _ (by omega), hai3],
    hd4.trans (hc4.trans (hb4.trans ha4)),
    hd5.trans (hc5.trans (hb5.trans ha5)),
    by rw [hd6, hc6, hc7, hb6, hb7, ha6, ha7],
    hd7.trans (hc7.trans (hb7.trans ha7)),
    hd16.trans (hc16.trans (hb16.trans ha16)),
    hd17.trans (hc17.trans (hb17.trans ha17)),
    fun addr haddr ↦ (hd20 addr haddr).trans ((hc20 addr haddr).trans
      ((hb20 addr haddr).trans (ha20 addr haddr))),
    by rw [hdi0, hcim, hbi0, hai0],
    by rw [hdi1, hcim, hbi1],
    by rw [hdi2, hcim, hbi2, hai2],
    by rw [hdi3, hcim, hbi3, hbi1, hai3],
    by rw [hdi5, hcim, hbi5, hai5],
    by rw [hdi6, hcim, hbi3, hbi1, hbi2, hai3, hai2],
    by rw [hdi7, hcim, hbi7, hai7],
    by rw [hdi8, hcim, hbi8],
    by rw [hdi9, hcim, hbi9, hai9],
    by rw [hdi12, hcim, hbi12],
    by rw [hdi13, hcim, hbi13],
    by rw [hdi14, hcim, hbi14, hai14],
    by rw [hdi15, hcim, hbi15, hai15],
    Finset.Subset.trans hdwR (Finset.union_subset
      (Finset.Subset.trans hcwR (Finset.union_subset
        (Finset.Subset.trans hbwR (Finset.union_subset
          (Finset.Subset.trans hawR (Finset.union_subset Finset.subset_union_left
            (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
          (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
        (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
      (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)),
    Finset.Subset.trans hdwI (Finset.union_subset
      (Finset.Subset.trans hcwI (Finset.Subset.trans hbwI (Finset.union_subset
        (Finset.Subset.trans hawI (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
        (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right))))
      (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right))⟩

private lemma triLogPost_stepA {s : State} (hi1 : s.imem 1 = 1) (hi2 : 1 ≤ s.imem 2)
    (hi9 : s.imem 9 = 20 + 8 * s.imem 2) (hi14 : s.imem 14 = 4) :
    let base := (20 + 8 * s.imem 2).natAbs
    let al_re := s.rmem 16 - s.rmem 2 / s.rmem 1
    let al_im := s.rmem 17 - s.rmem 3 / s.rmem 1
    ∃ sf, execList [ .rDiv 14 2 1, .rDiv 15 3 1, .rSub 18 16 14, .rSub 19 17 15,
        .iAdd 10 9 14, .rStore 10 18, .iAdd 11 10 1, .rStore 11 19 ] s = sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 ∧ sf.rmem 4 = s.rmem 4 ∧
      sf.rmem 5 = s.rmem 5 ∧ sf.rmem 7 = s.rmem 7 ∧
      sf.rmem 18 = al_re ∧ sf.rmem 19 = al_im ∧
      sf.rmem (base + 4) = al_re ∧ sf.rmem (base + 5) = al_im ∧
      (∀ addr ≥ 20, addr ≠ base + 4 → addr ≠ base + 5 → sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = s.imem 2 ∧ sf.imem 7 = s.imem 7 ∧
      sf.imem 8 = s.imem 8 ∧ sf.imem 9 = s.imem 9 ∧ sf.imem 12 = s.imem 12 ∧
      sf.imem 13 = s.imem 13 ∧ sf.imem 14 = 4 ∧ sf.imem 15 = s.imem 15 ∧
      sf.writtenR ⊆ s.writtenR ∪ {14, 15, 18, 19, base + 4, base + 5} ∧
      sf.writtenI ⊆ s.writtenI ∪ {10, 11} := by
  have h4 : (s.imem 9 + 4).natAbs = (20 + 8 * s.imem 2).natAbs + 4 := by omega
  have h5 : (s.imem 9 + 4 + 1).natAbs = (20 + 8 * s.imem 2).natAbs + 5 := by omega
  refine ⟨_, rfl, ?_⟩
  simp only [execList, execInstr_rDiv, execInstr_rSub, execInstr_iAdd, execInstr_rStore,
    State.writeR, State.writeI, Function.update_apply, hi1, hi14, h4, h5,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩
  all_goals (try intro addr haddr hna hnb); split_ifs <;> first | rfl | omega

private lemma triLogPost_stepB {s : State} {l : ℤ} (hl : 1 ≤ l) (hi1 : s.imem 1 = 1)
    (hi9 : s.imem 9 = 20 + 8 * l) (hi15 : s.imem 15 = 6) :
    let base := (20 + 8 * l).natAbs
    ∃ sf, execList [ .rMul 14 0 18, .rMul 15 0 19,
        .iAdd 10 9 15, .rStore 10 14, .iAdd 11 10 1, .rStore 11 15 ] s = sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 ∧ sf.rmem 4 = s.rmem 4 ∧
      sf.rmem 5 = s.rmem 5 ∧ sf.rmem 7 = s.rmem 7 ∧
      sf.rmem 18 = s.rmem 18 ∧ sf.rmem 19 = s.rmem 19 ∧
      sf.rmem (base + 6) = s.rmem 0 * s.rmem 18 ∧
      sf.rmem (base + 7) = s.rmem 0 * s.rmem 19 ∧
      (∀ addr ≥ 20, addr ≠ base + 6 → addr ≠ base + 7 → sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = s.imem 2 ∧ sf.imem 7 = s.imem 7 ∧
      sf.imem 8 = s.imem 8 ∧ sf.imem 12 = s.imem 12 ∧ sf.imem 13 = s.imem 13 ∧
      sf.imem 14 = s.imem 14 ∧ sf.imem 15 = 6 ∧
      sf.writtenR ⊆ s.writtenR ∪ {14, 15, base + 6, base + 7} ∧
      sf.writtenI ⊆ s.writtenI ∪ {10, 11} := by
  have h6 : (s.imem 9 + 6).natAbs = (20 + 8 * l).natAbs + 6 := by omega
  have h7 : (s.imem 9 + 6 + 1).natAbs = (20 + 8 * l).natAbs + 7 := by omega
  refine ⟨_, rfl, ?_⟩
  simp only [execList, execInstr_rMul, execInstr_iAdd, execInstr_rStore,
    State.writeR, State.writeI, Function.update_apply, hi1, hi15, h6, h7,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩
  all_goals (try intro addr haddr hna hnb); split_ifs <;> first | rfl | omega

private lemma triLogPost_stepC (s : State) :
    ∃ sf, execList [ .rAdd 4 4 18, .rAdd 5 5 19, .rAdd 1 1 7, .iAdd 2 2 1, .iLt 5 2 7 ] s = sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 + s.rmem 7 ∧
      sf.rmem 4 = s.rmem 4 + s.rmem 18 ∧ sf.rmem 5 = s.rmem 5 + s.rmem 19 ∧
      sf.rmem 7 = s.rmem 7 ∧ (∀ addr ≥ 20, sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = s.imem 1 ∧ sf.imem 2 = s.imem 2 + s.imem 1 ∧
      sf.imem 5 = (if s.imem 2 + s.imem 1 < s.imem 7 then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = s.imem 8 ∧ sf.imem 12 = s.imem 12 ∧
      sf.imem 13 = s.imem 13 ∧ sf.imem 14 = s.imem 14 ∧ sf.imem 15 = s.imem 15 ∧
      sf.writtenR ⊆ s.writtenR ∪ {1, 4, 5} ∧ sf.writtenI ⊆ s.writtenI ∪ {2, 5} := by
  refine ⟨_, rfl, ?_⟩
  simp only [execList, execInstr_rAdd, execInstr_iAdd, execInstr_iLt,
    State.writeR, State.writeI, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial,
    fun addr haddr ↦ by split_ifs <;> first | rfl | omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto,
    by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto⟩

private lemma triLogPostInner_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hi1 : s.imem 1 = 1) (hi2 : 1 ≤ s.imem 2) (hi9 : s.imem 9 = 20 + 8 * s.imem 2)
    (hi14 : s.imem 14 = 4) (hi15 : s.imem 15 = 6) :
    let l := s.imem 2
    let base := (20 + 8 * l).natAbs
    let al_re := s.rmem 16 - s.rmem 2 / s.rmem 1
    let al_im := s.rmem 17 - s.rmem 3 / s.rmem 1
    let hl_re := s.rmem 0 * al_re
    let hl_im := s.rmem 0 * al_im
    ∃ sf, ExitsAt triLogPostInner s 19 sf ∧
      sf.rmem 0 = s.rmem 0 ∧ sf.rmem 1 = s.rmem 1 + s.rmem 7 ∧
      sf.rmem 4 = s.rmem 4 + al_re ∧ sf.rmem 5 = s.rmem 5 + al_im ∧
      sf.rmem 7 = s.rmem 7 ∧
      sf.rmem (base + 4) = al_re ∧ sf.rmem (base + 5) = al_im ∧
      sf.rmem (base + 6) = hl_re ∧ sf.rmem (base + 7) = hl_im ∧
      (∀ addr ≥ 20, addr ≠ base + 4 → addr ≠ base + 5 → addr ≠ base + 6 → addr ≠ base + 7 →
        sf.rmem addr = s.rmem addr) ∧
      sf.imem 0 = s.imem 0 ∧ sf.imem 1 = 1 ∧ sf.imem 2 = l + 1 ∧
      sf.imem 5 = (if l + 1 < s.imem 7 then 1 else 0) ∧
      sf.imem 7 = s.imem 7 ∧ sf.imem 8 = s.imem 8 ∧
      sf.imem 12 = s.imem 12 ∧ sf.imem 13 = s.imem 13 ∧ sf.imem 14 = 4 ∧ sf.imem 15 = 6 ∧
      sf.writtenR ⊆ s.writtenR ∪
        {1, 4, 5, 14, 15, 18, 19, base + 4, base + 5, base + 6, base + 7} ∧
      sf.writtenI ⊆ s.writtenI ∪ {2, 5, 10, 11} := by
  dsimp only
  obtain ⟨sA, hA_eq, ha0, ha1, ha4, ha5, ha7, ha18, ha19, hab4, hab5, ha20,
    hai0, hai1, hai2, hai7, hai8, hai9, hai12, hai13, hai14, hai15, hawR, hawI⟩ :=
    triLogPost_stepA hi1 hi2 hi9 hi14
  obtain ⟨sB, hB_eq, hb0, hb1, hb4, hb5, hb7, hb18, hb19, hbb6, hbb7, hb20,
    hbi0, hbi1, hbi2, hbi7, hbi8, hbi12, hbi13, hbi14, hbi15, hbwR, hbwI⟩ :=
    triLogPost_stepB hi2 hai1 (hai9.trans hi9) (hai15.trans hi15)
  obtain ⟨sC, hC_eq, hc0, hc1, hc4, hc5, hc7, hc20,
    hci0, hci1, hci2, hci5, hci7, hci8, hci12, hci13, hci14, hci15, hcwR, hcwI⟩ :=
    triLogPost_stepC sB
  have hEx := exitsAt_of_isStraightLine isStraightLine_triLogPostInner hs hh
  have hlen : triLogPostInner.length = 19 := rfl
  have hcomb : execList triLogPostInner s = sC := by
    change execList (([ .rDiv 14 2 1, .rDiv 15 3 1, .rSub 18 16 14, .rSub 19 17 15,
        .iAdd 10 9 14, .rStore 10 18, .iAdd 11 10 1, .rStore 11 19 ] : List Instr) ++
      ([ .rMul 14 0 18, .rMul 15 0 19,
        .iAdd 10 9 15, .rStore 10 14, .iAdd 11 10 1, .rStore 11 15 ] : List Instr) ++
      ([ .rAdd 4 4 18, .rAdd 5 5 19, .rAdd 1 1 7, .iAdd 2 2 1, .iLt 5 2 7 ] :
        List Instr)) s = sC
    rw [execList_append, execList_append, hA_eq, hB_eq, hC_eq]
  rw [hlen, hcomb] at hEx
  refine ⟨sC, hEx, hc0.trans (hb0.trans ha0),
    by rw [hc1, hb1, hb7, ha1, ha7],
    by rw [hc4, hb4, hb18, ha4, ha18],
    by rw [hc5, hb5, hb19, ha5, ha19],
    hc7.trans (hb7.trans ha7),
    by rw [hc20 _ (by omega), hb20 _ (by omega) (by omega) (by omega), hab4],
    by rw [hc20 _ (by omega), hb20 _ (by omega) (by omega) (by omega), hab5],
    by rw [hc20 _ (by omega), hbb6, ha0, ha18],
    by rw [hc20 _ (by omega), hbb7, ha0, ha19],
    fun addr haddr h4n h5n h6n h7n ↦
      (hc20 addr haddr).trans ((hb20 addr haddr h6n h7n).trans (ha20 addr haddr h4n h5n)),
    hci0.trans (hbi0.trans hai0),
    hci1.trans hbi1,
    by rw [hci2, hbi2, hbi1, hai2],
    by rw [hci5, hbi2, hbi1, hbi7, hai2, hai7],
    hci7.trans (hbi7.trans hai7),
    hci8.trans (hbi8.trans hai8),
    hci12.trans (hbi12.trans hai12),
    hci13.trans (hbi13.trans hai13),
    hci14.trans (hbi14.trans hai14),
    hci15.trans hbi15,
    Finset.Subset.trans hcwR (Finset.union_subset
      (Finset.Subset.trans hbwR (Finset.union_subset
        (Finset.Subset.trans hawR (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
        (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
      (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)),
    Finset.Subset.trans hcwI (Finset.union_subset
      (Finset.Subset.trans hbwI (Finset.union_subset
        (Finset.Subset.trans hawI (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
        (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right)))
      (Finset.Subset.trans (by simp [Finset.insert_subset_iff]) Finset.subset_union_right))⟩

private lemma natAbs_sub_succ_lt {k l : ℕ} (h : l ≤ k) :
    (k + 1 - ((l : ℤ) + 1)).natAbs < (k + 1 - (l : ℤ)).natAbs := by
  omega

private lemma wr1_subset_range {l k : ℕ} (hlk : l ≤ k) :
    ({0, 2, 3, 6, 14, 15, 16, 17, 20 + 8 * l + 2, 20 + 8 * l + 3} : Finset ℕ) ⊆
      Finset.range (28 + 8 * (k + 1)) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
  omega

private lemma wr2_subset_range {k : ℕ} :
    ({2, 3, 6, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ) ⊆
      Finset.range (28 + 8 * (k + 1)) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
  omega

private lemma wr3_subset_range {l k : ℕ} (hlk : l ≤ k) :
    ({1, 4, 5, 14, 15, 18, 19, 20 + 8 * l + 4, 20 + 8 * l + 5,
      20 + 8 * l + 6, 20 + 8 * l + 7} : Finset ℕ) ⊆
      Finset.range (28 + 8 * (k + 1)) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
  omega

/-- Core `ExitsAt` theorem for `triLogCore`: from any non-halted state `s` at `pc = 0` with
`s.imem 0 = k` and `gDeriv 1, ..., gDeriv k` in `s.rmem (20 + 8 * l, + 1)`, `triLogCore` exits
in at most `60 * k ^ 2 + 18` steps with `triLogSeq gDeriv l` at `rmem (20 + 8 * l + 6, + 7)`
and `∑ l ∈ Icc 1 k, normLogDerivSeq gDeriv l` at `(rmem 4, rmem 5)`. -/
private def triLogInvOut (k : ℕ) (gDeriv : ℕ → ℂ) (rm : ℕ → ℝ) (im : ℕ → ℤ) : Prop :=
  im 0 = k ∧ im 1 = 1 ∧ im 7 = (k : ℤ) + 1 ∧ im 8 = 8 ∧ im 12 = 20 ∧
  im 13 = 2 ∧ im 14 = 4 ∧ im 15 = 6 ∧ rm 7 = 1 ∧
  (∃ l : ℕ, 1 ≤ l ∧ l ≤ k + 1 ∧
    im 2 = l ∧
    im 5 = (if l < k + 1 then 1 else 0) ∧
    rm 0 = ((l - 1).factorial : ℝ) ∧
    rm 1 = (l : ℝ) ∧
    rm 4 = (∑ t ∈ Finset.Ico 1 l, normLogDerivSeq gDeriv t).re ∧
    rm 5 = (∑ t ∈ Finset.Ico 1 l, normLogDerivSeq gDeriv t).im ∧
    (∀ t, 1 ≤ t → t < l →
      rm (20 + 8 * t + 2) = (gDeriv t / ((t.factorial : ℝ) : ℂ)).re ∧
      rm (20 + 8 * t + 3) = (gDeriv t / ((t.factorial : ℝ) : ℂ)).im ∧
      rm (20 + 8 * t + 4) = (normLogDerivSeq gDeriv t).re ∧
      rm (20 + 8 * t + 5) = (normLogDerivSeq gDeriv t).im ∧
      rm (20 + 8 * t + 6) = (triLogSeq gDeriv t).re ∧
      rm (20 + 8 * t + 7) = (triLogSeq gDeriv t).im) ∧
    (∀ t, l ≤ t → t ≤ k →
      rm (20 + 8 * t) = (gDeriv t).re ∧ rm (20 + 8 * t + 1) = (gDeriv t).im))

private def triLogInvIn (k l : ℕ) (im5 : ℤ) (rm4 rm5 : ℝ) (gDeriv : ℕ → ℂ) (sPre : State)
    (rm : ℕ → ℝ) (im : ℕ → ℤ) : Prop :=
  im 0 = k ∧ im 1 = 1 ∧ im 2 = l ∧ im 5 = im5 ∧ im 7 = (k : ℤ) + 1 ∧
  im 8 = 8 ∧ im 9 = 20 + 8 * l ∧ im 12 = 20 ∧ im 13 = 2 ∧ im 14 = 4 ∧ im 15 = 6 ∧
  rm 0 = (l.factorial : ℝ) ∧ rm 1 = (l : ℝ) ∧ rm 4 = rm4 ∧ rm 5 = rm5 ∧
  rm 7 = 1 ∧ rm 16 = (gDeriv l / ((l.factorial : ℝ) : ℂ)).re ∧
  rm 17 = (gDeriv l / ((l.factorial : ℝ) : ℂ)).im ∧
  (∀ addr ≥ 20, rm addr = sPre.rmem addr) ∧
  (∃ i : ℕ, 1 ≤ i ∧ i ≤ l ∧
    im 3 = i ∧
    im 6 = (if i < l then 1 else 0) ∧
    rm 6 = ((l - i : ℕ) : ℝ) ∧
    rm 2 = (∑ j ∈ Finset.Ico 1 i, (((l - j : ℕ) : ℝ) : ℂ) *
      (normLogDerivSeq gDeriv (l - j) * (gDeriv j / ((j.factorial : ℝ) : ℂ)))).re ∧
    rm 3 = (∑ j ∈ Finset.Ico 1 i, (((l - j : ℕ) : ℝ) : ℂ) *
      (normLogDerivSeq gDeriv (l - j) * (gDeriv j / ((j.factorial : ℝ) : ℂ)))).im)

private lemma triLogInnerLoop_exitsAt (k l : ℕ) (im5 : ℤ) (rm4 rm5 : ℝ) (gDeriv : ℕ → ℂ)
    (sPre : State) (hhPre : sPre.halted = false)
    (hprev : ∀ t, 1 ≤ t → t < l →
      sPre.rmem (20 + 8 * t + 2) = (gDeriv t / ((t.factorial : ℝ) : ℂ)).re ∧
      sPre.rmem (20 + 8 * t + 3) = (gDeriv t / ((t.factorial : ℝ) : ℂ)).im ∧
      sPre.rmem (20 + 8 * t + 4) = (normLogDerivSeq gDeriv t).re ∧
      sPre.rmem (20 + 8 * t + 5) = (normLogDerivSeq gDeriv t).im)
    (hInv0 : triLogInvIn k l im5 rm4 rm5 gDeriv sPre sPre.rmem sPre.imem) :
    ∃ tIn sIn,
      ExitsAt (whileNZ 6 triLogInnerBody) { sPre with pc := 0 } tIn sIn ∧
      tIn ≤ (l - sPre.imem 3).natAbs * (26 + 2) + 1 ∧
      triLogInvIn k l im5 rm4 rm5 gDeriv sPre sIn.rmem sIn.imem ∧
      sIn.imem 6 = 0 ∧
      sIn.writtenR ⊆ sPre.writtenR ∪ {2, 3, 6, 8, 9, 10, 11, 12, 13, 14} ∧
      sIn.writtenI ⊆ sPre.writtenI ∪ {3, 4, 6, 10, 11} := by
  let InvIn := triLogInvIn k l im5 rm4 rm5 gDeriv sPre
  let varIn : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ (l - im 3).natAbs
  let WR_in : Finset ℕ := {2, 3, 6, 8, 9, 10, 11, 12, 13, 14}
  let WI_in : Finset ℕ := {3, 4, 6, 10, 11}
  apply whileNZ_exitsAt_of_variant 6 triLogInnerBody InvIn varIn 26 WR_in WI_in _
    (s := { sPre with pc := 0 }) rfl hhPre hInv0
  intro si _ hsih hInvSi hcondi
  rcases hInvSi with ⟨hii0, hii1, hii2, hii5, hii7, hii8, hii9, hii12, hii13, hii14, hii15,
    hir0, hir1, hir4, hir5, hir7, hir16, hir17, hir20,
    i, hi1_i, hil, hii3, hii6, hir6, hir2, hir3⟩
  have hil_lt : i < l := by
    by_contra hge
    have hnot : ¬ i < l := by omega
    simp only [hnot, ↓reduceIte] at hii6
    exact hcondi hii6
  obtain ⟨sb, hExB, hb_r0, hb_r1, hb_r2, hb_r3, hb_r4, hb_r5, hb_r6, hb_r7,
    hb_r16, hb_r17, hb_r20, hb_i0, hb_i1, hb_i2, hb_i3, hb_i5, hb_i6,
    hb_i7, hb_i8, hb_i9, hb_i12, hb_i13, hb_i14, hb_i15, hb_wR, hb_wI⟩ :=
    triLogInnerBody_exitsAt (s := { si with pc := 0, steps := si.steps + 1 })
      rfl hsih hii1 (by dsimp; rw [hii2]; omega) (by dsimp; rw [hii3]; omega)
      (by dsimp; rw [hii2, hii3]; omega) hii8 hii12 hii13 hii14
  dsimp only at hb_r0 hb_r1 hb_r2 hb_r3 hb_r4 hb_r5 hb_r6 hb_r7 hb_r16 hb_r17 hb_r20
  dsimp only at hb_i0 hb_i1 hb_i2 hb_i3 hb_i5 hb_i6 hb_i7 hb_i8 hb_i9 hb_i12 hb_i13 hb_i14
  dsimp only at hb_i15 hb_wR hb_wI
  have hA_eq : (20 + 8 * (si.imem 2 - si.imem 3)).natAbs + 4 = 20 + 8 * (l - i) + 4 := by
    rw [hii2, hii3]; omega
  have hB_eq : (20 + 8 * si.imem 3).natAbs + 2 = 20 + 8 * i + 2 := by rw [hii3]; omega
  rw [hA_eq, hB_eq] at hb_r2 hb_r3
  have ha_prev := hprev (l - i) (by omega) (by omega)
  have hb_prev := hprev i hi1_i hil_lt
  have hA_re : si.rmem (20 + 8 * (l - i) + 4) = (normLogDerivSeq gDeriv (l - i)).re := by
    rw [hir20 _ (by omega)]; exact ha_prev.2.2.1
  have hA_im : si.rmem (20 + 8 * (l - i) + 4 + 1) = (normLogDerivSeq gDeriv (l - i)).im := by
    rw [hir20 _ (by omega)]; exact ha_prev.2.2.2
  have hB_re : si.rmem (20 + 8 * i + 2) = (gDeriv i / ((i.factorial : ℝ) : ℂ)).re := by
    rw [hir20 _ (by omega)]; exact hb_prev.1
  have hB_im : si.rmem (20 + 8 * i + 2 + 1) = (gDeriv i / ((i.factorial : ℝ) : ℂ)).im := by
    rw [hir20 _ (by omega)]; exact hb_prev.2.1
  let term : ℂ := (((l - i : ℕ) : ℝ) : ℂ) *
    (normLogDerivSeq gDeriv (l - i) * (gDeriv i / ((i.factorial : ℝ) : ℂ)))
  have hprod_re : si.rmem 6 * (si.rmem (20 + 8 * (l - i) + 4) * si.rmem (20 + 8 * i + 2) -
      si.rmem (20 + 8 * (l - i) + 4 + 1) * si.rmem (20 + 8 * i + 2 + 1)) = term.re := by
    rw [hir6, hA_re, hA_im, hB_re, hB_im]; simp [term, Complex.mul_re]
  have hprod_im : si.rmem 6 * (si.rmem (20 + 8 * (l - i) + 4) * si.rmem (20 + 8 * i + 2 + 1) +
      si.rmem (20 + 8 * (l - i) + 4 + 1) * si.rmem (20 + 8 * i + 2)) = term.im := by
    rw [hir6, hA_re, hA_im, hB_re, hB_im]; simp [term, Complex.mul_im]
  have hIco_succ : Finset.Ico 1 (i + 1) = insert i (Finset.Ico 1 i) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot_i : i ∉ Finset.Ico 1 i := by simp
  refine ⟨26, sb, hExB, le_rfl, ?_, ?_, hb_wR, hb_wI⟩
  · refine ⟨hb_i0.trans hii0, hb_i1, hb_i2.trans hii2, hb_i5.trans hii5,
      hb_i7.trans hii7, hb_i8, hb_i9.trans hii9, hb_i12, hb_i13, hb_i14,
      hb_i15.trans hii15, hb_r0.trans hir0, hb_r1.trans hir1,
      hb_r4.trans hir4, hb_r5.trans hir5, hb_r7.trans hir7,
      hb_r16.trans hir16, hb_r17.trans hir17,
      fun addr haddr ↦ (hb_r20 addr haddr).trans (hir20 addr haddr),
      i + 1, by omega, hil_lt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb_i3, hii3]; omega
    · rw [hb_i6, hii3, hii2]; split_ifs <;> omega
    · rw [hb_r6, hir6, hir7, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    · rw [hb_r2, hprod_re, hIco_succ, Finset.sum_insert hnot_i, Complex.add_re,
        add_comm term.re, hir2]
    · rw [hb_r3, hprod_im, hIco_succ, Finset.sum_insert hnot_i, Complex.add_im,
        add_comm term.im, hir3]
  · dsimp [varIn]; rw [hb_i3, hii3]; omega

private lemma sub_mul_add_le {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (l - 1) * (26 + 2) + 28 ≤ 28 * k := by
  have h1 : (l - 1) + 1 = l := by omega
  nlinarith

private lemma triLogOuterBody_step (k : ℕ) (gDeriv : ℕ → ℂ) :
    ∀ s : State, s.pc = 0 → s.halted = false → triLogInvOut k gDeriv s.rmem s.imem →
      s.imem 5 ≠ 0 →
      ∃ tBody s',
        ExitsAt triLogOuterBody { s with pc := 0, steps := s.steps + 1 } tBody s' ∧
        tBody ≤ 28 * k + 9 ∧
        triLogInvOut k gDeriv s'.rmem s'.imem ∧
        (k + 1 - s'.imem 2).natAbs < (k + 1 - s.imem 2).natAbs ∧
        s'.writtenR ⊆ s.writtenR ∪ Finset.range (28 + 8 * (k + 1)) ∧
        s'.writtenI ⊆ s.writtenI ∪ Finset.range 16 := by
  intro s _ hsh hInv hcond
  rcases hInv with ⟨hi0, hi1, hi7, hi8, hi12, hi13, hi14, hi15, hr7,
    l, hl1, hlk1, hi2, hi5, hr0, hr1, hr4, hr5, hprev, htail⟩
  have hlk : l ≤ k := by
    by_contra hgt
    rw [show (if l < k + 1 then (1 : ℤ) else 0) = 0 from by split_ifs <;> omega] at hi5
    exact hcond hi5
  obtain ⟨sPre, hExPre, hp_r0, hp_r1, hp_r2, hp_r3, hp_r4, hp_r5, hp_r6, hp_r7,
    hp_r16, hp_r17, hp_b2, hp_b3, hp_r20, hp_i0, hp_i1, hp_i2, hp_i3, hp_i5, hp_i6,
    hp_i7, hp_i8, hp_i9, hp_i12, hp_i13, hp_i14, hp_i15, hp_wR, hp_wI⟩ :=
    triLogPreInner_exitsAt (s := { s with pc := 0, steps := s.steps + 1 })
      rfl hsh hi1 (by dsimp only; omega) hi8 hi12 hi13
  dsimp only at hp_r0 hp_r1 hp_r2 hp_r3 hp_r4 hp_r5 hp_r6 hp_r7 hp_r16 hp_r17 hp_b2 hp_b3
  dsimp only at hp_r20 hp_i0 hp_i1 hp_i2 hp_i3 hp_i5 hp_i6 hp_i7 hp_i8 hp_i9 hp_i12
  dsimp only at hp_i13 hp_i14 hp_i15 hp_wR hp_wI
  have hbase_eq : (20 + 8 * s.imem 2).natAbs = 20 + 8 * l := by rw [hi2]; omega
  rw [hbase_eq] at hp_r16 hp_r17 hp_b2 hp_b3 hp_r20 hp_wR
  have hfact_eq : sPre.rmem 0 = (l.factorial : ℝ) := by
    rw [hp_r0, hr0, hr1]
    have hl_succ : l = (l - 1) + 1 := by omega
    conv_rhs => rw [hl_succ, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hl1, Nat.cast_one]
    ring
  have hgl_eq := htail l le_rfl hlk
  have hbl_re : sPre.rmem 16 = (gDeriv l / ((l.factorial : ℝ) : ℂ)).re := by
    rw [hp_r16, ← hp_r0, hgl_eq.1, hfact_eq, Complex.div_ofReal_re]
  have hbl_im : sPre.rmem 17 = (gDeriv l / ((l.factorial : ℝ) : ℂ)).im := by
    rw [hp_r17, ← hp_r0, hgl_eq.2, hfact_eq, Complex.div_ofReal_im]
  have hInvIn0 :
      triLogInvIn k l (s.imem 5) (s.rmem 4) (s.rmem 5) gDeriv sPre sPre.rmem sPre.imem := by
    refine ⟨hp_i0.trans hi0, hp_i1, hp_i2.trans hi2, hp_i5, hp_i7.trans hi7, hp_i8,
      hp_i9.trans (by rw [hi2]), hp_i12, hp_i13, hp_i14.trans hi14, hp_i15.trans hi15,
      hfact_eq, hp_r1.trans hr1, hp_r4, hp_r5, hp_r7.trans hr7,
      hbl_re, hbl_im, fun _ _ ↦ rfl, 1, le_rfl, hl1, hp_i3, ?_, ?_, ?_, ?_⟩
    · rw [hp_i6, hi2]; split_ifs <;> omega
    · rw [hp_r6, hr1, hr7, Nat.cast_sub hl1, Nat.cast_one]
    · simp [hp_r2]
    · simp [hp_r3]
  have hprevPre : ∀ t, 1 ≤ t → t < l →
      sPre.rmem (20 + 8 * t + 2) = (gDeriv t / ((t.factorial : ℝ) : ℂ)).re ∧
      sPre.rmem (20 + 8 * t + 3) = (gDeriv t / ((t.factorial : ℝ) : ℂ)).im ∧
      sPre.rmem (20 + 8 * t + 4) = (normLogDerivSeq gDeriv t).re ∧
      sPre.rmem (20 + 8 * t + 5) = (normLogDerivSeq gDeriv t).im := by
    intro t ht1 htl
    have htp := hprev t ht1 htl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hp_r20 _ (by omega) (by omega) (by omega)]
      simp [htp]
  obtain ⟨tIn, sIn, hExIn, htIn_le, hInvIn, _, hsIn_wR, hsIn_wI⟩ :=
    triLogInnerLoop_exitsAt k l (s.imem 5) (s.rmem 4) (s.rmem 5) gDeriv sPre hExPre.2.2.2
      hprevPre hInvIn0
  rcases hInvIn with ⟨hin_i0, hin_i1, hin_i2, hin_i5, hin_i7, hin_i8, hin_i9, hin_i12,
    hin_i13, hin_i14, hin_i15, hin_r0, hin_r1, hin_r4, hin_r5, hin_r7, hin_r16, hin_r17,
    hin_r20, iEnd, hiEnd1, hiEnd_le, hin_i3, hin_i6, hin_r6, hin_r2, hin_r3⟩
  have hiEnd_eq : iEnd = l := by
    by_contra hne
    have hlt : iEnd < l := by omega
    simp only [hlt, ↓reduceIte] at hin_i6
    omega
  rw [hiEnd_eq] at hin_r2 hin_r3
  obtain ⟨sPost, hExPost, ho_r0, ho_r1, ho_r4, ho_r5, ho_r7, ho_b4, ho_b5, ho_b6, ho_b7,
    ho_r20, ho_i0, ho_i1, ho_i2, ho_i5, ho_i7, ho_i8, ho_i12, ho_i13, ho_i14, ho_i15,
    ho_wR, ho_wI⟩ :=
    triLogPostInner_exitsAt (s := { sIn with pc := 0 }) rfl hExIn.2.2.2 hin_i1
      (by dsimp; rw [hin_i2]; omega) (by dsimp; rw [hin_i2]; exact hin_i9) hin_i14 hin_i15
  dsimp only at ho_r0 ho_r1 ho_r4 ho_r5 ho_r7 ho_b4 ho_b5 ho_b6 ho_b7 ho_r20
  dsimp only at ho_i0 ho_i1 ho_i2 ho_i5 ho_i7 ho_i8 ho_i12 ho_i13 ho_i14 ho_i15 ho_wR ho_wI
  have hbase_post : (20 + 8 * sIn.imem 2).natAbs = 20 + 8 * l := by rw [hin_i2]; omega
  rw [hbase_post] at ho_b4 ho_b5 ho_b6 ho_b7 ho_r20 ho_wR
  have hal_eq : ((sIn.rmem 16 - sIn.rmem 2 / sIn.rmem 1 : ℝ),
      (sIn.rmem 17 - sIn.rmem 3 / sIn.rmem 1 : ℝ)) =
      ((normLogDerivSeq gDeriv l).re, (normLogDerivSeq gDeriv l).im) := by
    have hl_succ : l = (l - 1) + 1 := by omega
    have ha_def := normLogDerivSeq_succ gDeriv (l - 1)
    rw [← hl_succ] at ha_def
    rw [hin_r16, hin_r17, hin_r2, hin_r3, hin_r1, ha_def]
    simp [Complex.sub_re, Complex.sub_im]
  have hal_re : sIn.rmem 16 - sIn.rmem 2 / sIn.rmem 1 = (normLogDerivSeq gDeriv l).re :=
    congrArg Prod.fst hal_eq
  have hal_im : sIn.rmem 17 - sIn.rmem 3 / sIn.rmem 1 = (normLogDerivSeq gDeriv l).im :=
    congrArg Prod.snd hal_eq
  have hhl_re : sIn.rmem 0 * (sIn.rmem 16 - sIn.rmem 2 / sIn.rmem 1) =
      (triLogSeq gDeriv l).re := by
    rw [hal_re, hin_r0, ← factorial_mul_normLogDerivSeq_eq_triLogSeq gDeriv l,
      Complex.re_ofReal_mul]
  have hhl_im : sIn.rmem 0 * (sIn.rmem 17 - sIn.rmem 3 / sIn.rmem 1) =
      (triLogSeq gDeriv l).im := by
    rw [hal_im, hin_r0, ← factorial_mul_normLogDerivSeq_eq_triLogSeq gDeriv l,
      Complex.im_ofReal_mul]
  have htIn_var : (l - sPre.imem 3).natAbs = l - 1 := by rw [hp_i3]; omega
  have htIn_bound : tIn + 28 ≤ 28 * k + 1 := by
    have hmul := sub_mul_add_le hl1 hlk
    rw [htIn_var] at htIn_le
    omega
  have hIco_l : Finset.Ico 1 (l + 1) = insert l (Finset.Ico 1 l) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot_l : l ∉ Finset.Ico 1 l := by simp
  have hExComb : ExitsAt triLogOuterBody { s with pc := 0, steps := s.steps + 1 }
      (17 + (tIn + 19)) { sPost with pc := triLogOuterBody.length } := by
    have h1 := seq_exitsAt rfl hExPre (seq_exitsAt rfl hExIn hExPost)
    have hpc_eq : ({ { sPost with
        pc := (seq (whileNZ 6 triLogInnerBody) triLogPostInner).length } with
        pc := (seq triLogPreInner (seq (whileNZ 6 triLogInnerBody) triLogPostInner)).length } :
        State) = { sPost with pc := triLogOuterBody.length } := by
      ext <;> rfl
    exact hpc_eq ▸ h1
  refine ⟨17 + (tIn + 19), { sPost with pc := triLogOuterBody.length }, hExComb, by omega,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨ho_i0.trans hin_i0, ho_i1, ho_i7.trans hin_i7, ho_i8.trans hin_i8,
      ho_i12.trans hin_i12, ho_i13.trans hin_i13, ho_i14, ho_i15, ho_r7.trans hin_r7,
      l + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ho_i2, hin_i2]; omega
    · rw [ho_i5, hin_i2, hin_i7]; split_ifs <;> omega
    · rw [ho_r0, hin_r0]; simp
    · rw [ho_r1, hin_r1, hin_r7]; push_cast; ring
    · rw [ho_r4, hal_re, hIco_l, Finset.sum_insert hnot_l, Complex.add_re,
        add_comm (normLogDerivSeq gDeriv l).re, hin_r4, hr4]
    · rw [ho_r5, hal_im, hIco_l, Finset.sum_insert hnot_l, Complex.add_im,
        add_comm (normLogDerivSeq gDeriv l).im, hin_r5, hr5]
    · intro t ht1 htl
      by_cases hte : t = l
      · subst hte
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ho_r20 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hin_r20 _ (by omega), hp_b2, ← hp_r0, hfact_eq, hgl_eq.1, Complex.div_ofReal_re]
        · rw [ho_r20 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hin_r20 _ (by omega), hp_b3, ← hp_r0, hfact_eq, hgl_eq.2, Complex.div_ofReal_im]
        · rw [ho_b4, hal_re]
        · rw [ho_b5, hal_im]
        · rw [ho_b6, hhl_re]
        · rw [ho_b7, hhl_im]
      · have ht_lt : t < l := by omega
        have htp := hprev t ht1 ht_lt
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · rw [ho_r20 _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hin_r20 _ (by omega), hp_r20 _ (by omega) (by omega) (by omega)]
          simp [htp]
    · intro t htl htk
      have htg := htail t (by omega) htk
      refine ⟨?_, ?_⟩ <;>
      · rw [ho_r20 _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hin_r20 _ (by omega), hp_r20 _ (by omega) (by omega) (by omega)]
        simp [htg]
  · rw [show ({ sPost with pc := triLogOuterBody.length } : State).imem 2 = (l : ℤ) + 1 from
      ho_i2.trans (congrArg (· + 1) hin_i2), hi2]
    exact natAbs_sub_succ_lt hlk
  · exact Finset.Subset.trans ho_wR (Finset.union_subset
      (Finset.Subset.trans hsIn_wR (Finset.union_subset
        (Finset.Subset.trans hp_wR (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans (wr1_subset_range hlk) Finset.subset_union_right)))
        (Finset.Subset.trans wr2_subset_range Finset.subset_union_right)))
      (Finset.Subset.trans (wr3_subset_range hlk) Finset.subset_union_right))
  · have hWI1 : ({3, 6, 9, 10, 11} : Finset ℕ) ⊆ Finset.range 16 := by decide
    have hWI2 : ({3, 4, 6, 10, 11} : Finset ℕ) ⊆ Finset.range 16 := by decide
    have hWI3 : ({2, 5, 10, 11} : Finset ℕ) ⊆ Finset.range 16 := by decide
    exact Finset.Subset.trans ho_wI (Finset.union_subset
      (Finset.Subset.trans hsIn_wI (Finset.union_subset
        (Finset.Subset.trans hp_wI (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans hWI1 Finset.subset_union_right)))
        (Finset.Subset.trans hWI2 Finset.subset_union_right)))
      (Finset.Subset.trans hWI3 Finset.subset_union_right))

private lemma triLogCore_time_le {k tOut : ℕ} (ht : tOut ≤ k * (28 * k + 11) + 1) :
    14 + tOut ≤ 60 * k ^ 2 + 18 := by
  have hmul : k * (28 * k + 11) = 28 * k ^ 2 + 11 * k := by ring
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  · have hk1 : k ≤ k ^ 2 := by nlinarith
    nlinarith

theorem triLogCore_exitsAt (s0 : State) (hpc : s0.pc = 0) (hh : s0.halted = false)
    (k : ℕ) (hk : s0.imem 0 = k) (gDeriv : ℕ → ℂ)
    (hg : ∀ l, 1 ≤ l → l ≤ k →
      s0.rmem (20 + 8 * l) = (gDeriv l).re ∧ s0.rmem (20 + 8 * l + 1) = (gDeriv l).im) :
    ∃ t sOut, ExitsAt triLogCore s0 t sOut ∧
      t ≤ 60 * k ^ 2 + 18 ∧
      (∀ l, 1 ≤ l → l ≤ k →
        sOut.rmem (20 + 8 * l + 6) = (triLogSeq gDeriv l).re ∧
        sOut.rmem (20 + 8 * l + 7) = (triLogSeq gDeriv l).im) ∧
      sOut.rmem 4 = (∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l).re ∧
      sOut.rmem 5 = (∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l).im := by
  obtain ⟨s1, hExit1, hs1_r0, hs1_r1, hs1_r4, hs1_r5, hs1_r7, hs1_r20, hs1_i0, hs1_i1, hs1_i2,
    hs1_i5, hs1_i7, hs1_i8, hs1_i12, hs1_i13, hs1_i14, hs1_i15, _, _⟩ :=
    triLogInit_exitsAt hpc hh
  let varOut : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ (k + 1 - im 2).natAbs
  let WR_all : Finset ℕ := Finset.range (28 + 8 * (k + 1))
  let WI_all : Finset ℕ := Finset.range 16
  have hInv1 : triLogInvOut k gDeriv s1.rmem s1.imem := by
    refine ⟨hs1_i0.trans hk, hs1_i1, by rw [hs1_i7, hk],
      hs1_i8, hs1_i12, hs1_i13, hs1_i14, hs1_i15, hs1_r7,
      1, le_rfl, by omega, hs1_i2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1_i5, hk]; split_ifs <;> omega
    · simp [hs1_r0]
    · simp [hs1_r1]
    · simp [hs1_r4]
    · simp [hs1_r5]
    · intro t ht1 hlt; omega
    · intro t ht1 htk
      have hg0 := hg t ht1 htk
      exact ⟨(hs1_r20 _ (by omega)).trans hg0.1, (hs1_r20 _ (by omega)).trans hg0.2⟩
  obtain ⟨tOut, sOut, hExOut, htOut_le, hInvOut, _, _, _⟩ :=
    whileNZ_exitsAt_of_variant 5 triLogOuterBody (triLogInvOut k gDeriv) varOut (28 * k + 9)
      WR_all WI_all (triLogOuterBody_step k gDeriv) (s := { s1 with pc := 0 })
      rfl hExit1.2.2.2 hInv1
  rcases hInvOut with ⟨_, _, _, _, _, _, _, _, _, lEnd, _, hlEnd_le, _, hlEnd_cond, _, _,
    hr4End, hr5End, hprevEnd, _⟩
  have hlEnd_eq : lEnd = k + 1 := by
    by_contra hne
    have hlt : lEnd < k + 1 := by omega
    simp only [hlt, ↓reduceIte] at hlEnd_cond
    omega
  rw [hlEnd_eq] at hr4End hr5End hprevEnd
  have hvar1 : varOut s1.rmem s1.imem = k := by dsimp [varOut]; rw [hs1_i2]; omega
  have htOut_bound : tOut ≤ k * (28 * k + 11) + 1 := by simpa [hvar1] using htOut_le
  have hIco_Icc : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  refine ⟨14 + tOut, { sOut with pc := triLogCore.length },
    seq_exitsAt hpc hExit1 hExOut, triLogCore_time_le htOut_bound, ?_, ?_, ?_⟩
  · intro l hl1 hlk
    exact ⟨(hprevEnd l hl1 (Nat.lt_succ_of_le hlk)).2.2.2.2.1,
      (hprevEnd l hl1 (Nat.lt_succ_of_le hlk)).2.2.2.2.2⟩
  · rw [hr4End, hIco_Icc]
  · rw [hr5End, hIco_Icc]

/-- Correctness and `O(k^2)` step bound for `triLogDerivProg` (`Lemma (2.1)`,
`fields.tex:236, 254-255`). -/
theorem triLogDerivProg_correct (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (k : ℕ) (hk : i0 0 = k)
    (gDeriv : ℕ → ℂ)
    (hg : ∀ l, 1 ≤ l → l ≤ k →
      r0 (20 + 8 * l) = (gDeriv l).re ∧ r0 (20 + 8 * l + 1) = (gDeriv l).im) :
    let sf := run triLogDerivProg (60 * k ^ 2 + 20) (State.init r0 i0)
    sf.halted = true ∧
    sf.steps ≤ 60 * k ^ 2 + 20 ∧
    (∀ l, 1 ≤ l → l ≤ k →
      sf.rmem (20 + 8 * l + 6) = (triLogSeq gDeriv l).re ∧
      sf.rmem (20 + 8 * l + 7) = (triLogSeq gDeriv l).im) ∧
    sf.rmem 4 = (∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l).re ∧
    sf.rmem 5 = (∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l).im := by
  set s0 := State.init r0 i0
  obtain ⟨tCore, sc, hExCore, htCore_le, houts, hr4, hr5⟩ :=
    triLogCore_exitsAt s0 rfl rfl k hk gDeriv hg
  have hEmbCore : EmbedsAt triLogDerivProg 0 triLogCore := by
    rw [triLogDerivProg_def, seq_def]; exact embedsAt_progConcat_left triLogCore [.halt]
  have hEmbHalt : EmbedsAt triLogDerivProg triLogCore.length [.halt] := by
    rw [triLogDerivProg_def, seq_def]; exact embedsAt_progConcat_right triLogCore [.halt]
  have hrun_core : run triLogDerivProg tCore s0 = sc := by
    have hs0_pc : ({ s0 with pc := 0 + s0.pc } : State) = s0 := by ext <;> simp [s0]
    have hr := run_embedsAt_of_exitsAt hEmbCore hExCore
    rw [hs0_pc] at hr
    have hsc : State.mk (0 + triLogCore.length) sc.rmem sc.imem sc.steps
        sc.writtenR sc.writtenI sc.halted = sc := by
      ext <;> simp [hExCore.2.2.1]
    exact hr.trans hsc
  have hget_halt : triLogDerivProg[triLogCore.length]? = some .halt := by
    have hg := hEmbHalt 0 (by simp); simpa [Instr.shiftTarget] using hg
  have hrun_halt : run triLogDerivProg (tCore + 1) s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [run_add, hrun_core, run_succ, run_zero]
    rw [step_of_getElem?_some hExCore.2.2.2 (by rw [hExCore.2.2.1]; exact hget_halt)]
    simp [execInstr]
  have ht_le : tCore + 1 ≤ 60 * k ^ 2 + 20 := by omega
  have hHalts : HaltsIn triLogDerivProg s0 (tCore + 1) := by rw [haltsIn_def, hrun_halt]
  have hsf_eq : run triLogDerivProg (60 * k ^ 2 + 20) s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [hHalts.run_eq_of_le ht_le, hrun_halt]
  refine ⟨by rw [hsf_eq], ?_, ?_, ?_, ?_⟩
  · simpa only [s0, State.init_steps, Nat.zero_add] using
      steps_run_le triLogDerivProg (60 * k ^ 2 + 20) s0
  · intro l hl1 hlk; rw [hsf_eq]; exact houts l hl1 hlk
  · rw [hsf_eq]; exact hr4
  · rw [hsf_eq]; exact hr5

/-- Canonical Real-RAM input encoding of `xs = [g^{(1)}(0), ..., g^{(k)}(0)] : List ℂ`. -/
noncomputable def encodeComplexDerivList (xs : List ℂ) : (ℕ → ℝ) × (ℕ → ℤ) :=
  (fun addr ↦
      if 28 ≤ addr then
        let l := (addr - 20) / 8
        let off := (addr - 20) % 8
        if hl : 1 ≤ l ∧ l ≤ xs.length then
          if off = 0 then (xs[l - 1]'(by omega)).re
          else if off = 1 then (xs[l - 1]'(by omega)).im
          else 0
        else 0
      else 0,
    fun idx ↦ if idx = 0 then (xs.length : ℤ) else 0)

theorem encodeComplexDerivList_def (xs : List ℂ) :
    encodeComplexDerivList xs =
      (fun addr ↦
          if 28 ≤ addr then
            let l := (addr - 20) / 8
            let off := (addr - 20) % 8
            if hl : 1 ≤ l ∧ l ≤ xs.length then
              if off = 0 then (xs[l - 1]'(by omega)).re
              else if off = 1 then (xs[l - 1]'(by omega)).im
              else 0
            else 0
          else 0,
        fun idx ↦ if idx = 0 then (xs.length : ℤ) else 0) := by
  rfl

/-- Integer-memory readback `imem 0 = xs.length` for `encodeComplexDerivList`. -/
@[simp]
theorem encodeComplexDerivList_imem_zero (xs : List ℂ) :
    (encodeComplexDerivList xs).2 0 = xs.length := by
  simp [encodeComplexDerivList]

/-- Real-memory readback `(rmem (20 + 8 * l), rmem (20 + 8 * l + 1))` for
`encodeComplexDerivList`. -/
theorem encodeComplexDerivList_rmem_pair (xs : List ℂ) {l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ xs.length) :
    (encodeComplexDerivList xs).1 (20 + 8 * l) =
      (xs[l - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hl1 Nat.zero_lt_one) hlk)).re ∧
    (encodeComplexDerivList xs).1 (20 + 8 * l + 1) =
      (xs[l - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hl1 Nat.zero_lt_one) hlk)).im := by
  have h28 : 28 ≤ 20 + 8 * l := by omega
  have h29 : 28 ≤ 20 + 8 * l + 1 := by omega
  have hq0 : (20 + 8 * l - 20) / 8 = l := by omega
  have hr0 : (20 + 8 * l - 20) % 8 = 0 := by omega
  have hq1 : (20 + 8 * l + 1 - 20) / 8 = l := by omega
  have hr1 : (20 + 8 * l + 1 - 20) % 8 = 1 := by omega
  have hhl : 1 ≤ l ∧ l ≤ xs.length := ⟨hl1, hlk⟩
  simp only [encodeComplexDerivList, h28, h29, hq0, hr0, hq1, hr1, ↓reduceIte, hhl]
  exact ⟨rfl, rfl⟩

/-- Output specification for `triLogDerivProg`: reads `(h^{(1)}(0), ..., h^{(k)}(0))` from
`rmem (20 + 8 * l + 6, + 7)` and `T_k(h; 1)` from `(rmem 4, rmem 5)`. -/
def triLogOutputSpec (s : State) (out : List ℂ × ℂ) : Prop :=
  (∀ (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ out.1.length),
    s.rmem (20 + 8 * l + 6) =
      (out.1[l - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hl1 Nat.zero_lt_one) hl2)).re ∧
    s.rmem (20 + 8 * l + 7) =
      (out.1[l - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hl1 Nat.zero_lt_one) hl2)).im) ∧
  s.rmem 4 = out.2.re ∧ s.rmem 5 = out.2.im

theorem triLogOutputSpec_iff (s : State) (out : List ℂ × ℂ) :
    triLogOutputSpec s out ↔
      (∀ (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ out.1.length),
        s.rmem (20 + 8 * l + 6) =
          (out.1[l - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hl1 Nat.zero_lt_one) hl2)).re ∧
        s.rmem (20 + 8 * l + 7) =
          (out.1[l - 1]'(Nat.lt_of_lt_of_le (Nat.sub_lt hl1 Nat.zero_lt_one) hl2)).im) ∧
      s.rmem 4 = out.2.re ∧ s.rmem 5 = out.2.im := by
  rfl

/-- **Formal Real-RAM `O(k^2)` time complexity (`Lemma (2.1)`, `fields.tex:236, 254-255`)**:
`triLogDerivProg` computes `[triLogSeq gDeriv 1, ..., triLogSeq gDeriv k]` and
`∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l` from `[gDeriv 1, ..., gDeriv k]` in
`RealRAM.ComputableInTime` with quadratic step bound `k ↦ k ^ 2`. -/
theorem triLogDeriv_computableInTime :
    ComputableInTime encodeComplexDerivList triLogOutputSpec (fun xs ↦ xs.length ^ 2)
      (fun xs out ↦
        let gDeriv : ℕ → ℂ := fun l ↦
          if hl : 1 ≤ l ∧ l ≤ xs.length then xs[l - 1]'(by omega) else 0
        out.1 = List.ofFn (fun j : Fin xs.length ↦ triLogSeq gDeriv (j.1 + 1)) ∧
        out.2 = ∑ l ∈ Finset.Icc 1 xs.length, normLogDerivSeq gDeriv l) := by
  rw [computableInTime_iff]
  refine ⟨triLogDerivProg, 60, by norm_num, fun xs ↦ ?_⟩
  let gDeriv : ℕ → ℂ := fun l ↦
    if hl : 1 ≤ l ∧ l ≤ xs.length then xs[l - 1]'(by omega) else 0
  have hg : ∀ l, 1 ≤ l → l ≤ xs.length →
      (encodeComplexDerivList xs).1 (20 + 8 * l) = (gDeriv l).re ∧
      (encodeComplexDerivList xs).1 (20 + 8 * l + 1) = (gDeriv l).im := by
    intro l hl1 hlk
    have hr := encodeComplexDerivList_rmem_pair xs hl1 hlk
    simpa only [gDeriv, dite_eq_left (⟨hl1, hlk⟩ : 1 ≤ l ∧ l ≤ xs.length)] using hr
  obtain ⟨hhalted, -, houts, hr4, hr5⟩ :=
    triLogDerivProg_correct (encodeComplexDerivList xs).1 (encodeComplexDerivList xs).2
      xs.length (encodeComplexDerivList_imem_zero xs) gDeriv hg
  refine ⟨60 * xs.length ^ 2 + 20, by omega, ?_,
    (List.ofFn (fun j : Fin xs.length ↦ triLogSeq gDeriv (j.1 + 1)),
      ∑ l ∈ Finset.Icc 1 xs.length, normLogDerivSeq gDeriv l), ⟨rfl, rfl⟩, ?_⟩
  · rw [haltsIn_def]; exact hhalted
  · refine ⟨fun l hl1 hlen ↦ ?_, hr4, hr5⟩
    have hlen' : l ≤ xs.length := by simpa using hlen
    have hl_out := houts l hl1 hlen'
    have hidx : (List.ofFn (fun j : Fin xs.length ↦ triLogSeq gDeriv (j.1 + 1)))[l - 1] =
        triLogSeq gDeriv l := by
      simp [show l - 1 + 1 = l by omega]
    simpa [hidx] using hl_out

end TriangularSolverProg

end Papers.arxiv_2608_03687
