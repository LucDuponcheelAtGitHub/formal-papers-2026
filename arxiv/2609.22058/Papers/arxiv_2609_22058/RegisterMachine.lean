module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.RE
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import PaperLib.Computability.InfiniteTime.Primrec
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Computability.Halting

/-!
# Minsky Register Machines, Restarting Machine, and Real Extension

Formalization of the discrete computability skeleton and its piecewise-affine real extension
from the register-machine section of Milan Korda, *Lyapunov stability of polynomial vector fields
is undecidable* (`arXiv:2609.22058v2`).

## Main declarations

- **Piecewise-linear primitives**: `posPart`, `sat`, `bump`, `zeroTest`, together with their
  half-sum/difference algebraic forms (`posPart_eq_half`, `sat_eq_half`, `bump_eq_half`,
  `zeroTest_eq_half`), support/flatness lemmas, and global Lipschitz bounds.
- **Minsky register machines and undecidability**: `initReg`, `RegInstr`, `RegInstr.evalStep`,
  `RegMachine`, `RegMachine.step`, `RegMachine.HaltsIn`, `RegMachine.HaltsOn`, and
  `exists_universal_regMachine` (proved under standard Lean axioms by compiling `RegProg`
  from `PaperLib.Computability.InfiniteTime.Primrec` and reducing from
  `ComputablePred.halting_problem`).
- **Restarting machine on `Fin (k + 3) → ℝ`**: `idxH`, `idxC`, `idxR`, `idxQ`, `mkState`,
  `initRestartState`, `IsRegular`, `IsIntegerState`, `restartInstrStep`, `restartStep`,
  `restartStep_iterate_budget`, `restartStep_restarts_card_le`, and
  `haltsOn_iff_finite_restarts`.
- **Real extension `H` and robustness**: `branchInstrMap`, `branchMap`, `realStepH`,
  `realStepH_idxH`, `realStepH_eq_branchZero_of_abs_le`, `lipschitzWith_branchZero`,
  `exists_lipschitzWith_one_near_isRegular`, `realStepH_eq_restartStep_of_isRegular`, and
  `locallyLipschitz_realStepH`.
- **Concrete sanity witnesses**: `toyMachine`, `toyMachine_haltsOn_one`,
  `toyMachine_not_haltsOn_zero`, and `realStepH_toyMachine_zero_ne`.

## Source correspondence

- `arnold_arxiv_v2.tex`:
  - Conventions (`pos`, `sat`): `posPart`, `sat`.
  - Section `\label{sec:machine}` (Register machines, `\label{fact:minsky}`): `RegInstr`,
    `RegMachine`, `RegMachine.step`, `RegMachine.HaltsOn`, `exists_universal_regMachine`.
  - Restarting with growing budgets (`\label{eq:restarts}`): `restartStep`,
    `restartStep_iterate_budget`, `restartStep_restarts_card_le`,
    `haltsOn_iff_finite_restarts`.
  - Extension to real states (`\label{eq:H}`, `\label{lem:H}`): `bump`, `zeroTest`, `branchMap`,
    `realStepH`, `realStepH_idxH`, `realStepH_eq_branchZero_of_abs_le`,
    `lipschitzWith_branchZero`, `exists_lipschitzWith_one_near_isRegular`.

-/

@[expose] public section

open Filter Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2609_22058

/-! ### 1. Piecewise-Linear Primitives (`posPart`, `sat`, `bump`, `zeroTest`) -/

section PiecewiseLinear

/-- Positive part `[x]_+ = max x 0` of a real number. -/
def posPart (x : ℝ) : ℝ := max x 0

lemma posPart_def (x : ℝ) : posPart x = max x 0 := rfl
@[grind =] lemma posPart_eq_max (x : ℝ) : posPart x = max x 0 := rfl
lemma posPart_eq_half (x : ℝ) : posPart x = (x + |x|) / 2 := by
  unfold posPart; rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, abs_of_nonpos hx]; linarith
  · rw [max_eq_left hx, abs_of_nonneg hx]; linarith
@[simp] lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0
lemma le_posPart (x : ℝ) : x ≤ posPart x := le_max_left x 0
@[simp] lemma posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx
@[simp] lemma posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx
lemma posPart_sub_self (x : ℝ) : posPart x - x = posPart (-x) := by
  unfold posPart; rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
lemma lipschitzWith_posPart : LipschitzWith 1 posPart := LipschitzWith.id.max_const 0
lemma locallyLipschitz_posPart : LocallyLipschitz posPart := lipschitzWith_posPart.locallyLipschitz
lemma continuous_posPart : Continuous posPart := lipschitzWith_posPart.continuous

/-- Saturation clamp `sat x = min (max x 0) 1` onto `[0, 1]`. -/
def sat (x : ℝ) : ℝ := min (max x 0) 1

lemma sat_def (x : ℝ) : sat x = min (max x 0) 1 := rfl
lemma sat_eq_half (x : ℝ) : sat x = (|x| - |x - 1| + 1) / 2 := by
  unfold sat; by_cases h0 : 0 ≤ x <;> by_cases h1 : x ≤ 1
  · rw [max_eq_left h0, min_eq_left h1, abs_of_nonneg h0, abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left h0, min_eq_right (le_of_not_ge h1), abs_of_nonneg h0,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_right (le_of_not_ge h0), min_eq_left zero_le_one, abs_of_nonpos (le_of_not_ge h0),
      abs_of_nonpos (by linarith)]; linarith
  · exfalso; linarith
@[simp] lemma sat_nonneg (x : ℝ) : 0 ≤ sat x := le_min (le_max_right x 0) zero_le_one
@[simp] lemma sat_le_one (x : ℝ) : sat x ≤ 1 := min_le_right _ _
lemma sat_mem_Icc (x : ℝ) : sat x ∈ Icc 0 1 := ⟨sat_nonneg x, sat_le_one x⟩
@[simp] lemma sat_of_le_zero {x : ℝ} (hx : x ≤ 0) : sat x = 0 := by
  unfold sat; rw [max_eq_right hx, min_eq_left zero_le_one]
@[simp] lemma sat_of_one_le {x : ℝ} (hx : 1 ≤ x) : sat x = 1 := by
  unfold sat; rw [max_eq_left (zero_le_one.trans hx), min_eq_right hx]
lemma sat_of_mem_Icc {x : ℝ} (hx : x ∈ Icc 0 1) : sat x = x := by
  unfold sat; rw [max_eq_left hx.1, min_eq_left hx.2]
lemma lipschitzWith_sat : LipschitzWith 1 sat := (LipschitzWith.id.max_const 0).min_const 1
lemma locallyLipschitz_sat : LocallyLipschitz sat := lipschitzWith_sat.locallyLipschitz
lemma continuous_sat : Continuous sat := lipschitzWith_sat.continuous

/-- Bump function `χ(t) = sat (2 - 8 |t|)` equal to `1` on `[-1/8, 1/8]` and `0` outside
`(-1/4, 1/4)`. -/
def bump (t : ℝ) : ℝ := sat (2 - 8 * |t|)

lemma bump_def (t : ℝ) : bump t = sat (2 - 8 * |t|) := rfl
lemma bump_eq_half (t : ℝ) : bump t = (abs (2 - 8 * |t|) - abs (1 - 8 * |t|) + 1) / 2 := by
  rw [bump_def, sat_eq_half]; ring_nf
@[simp] lemma bump_nonneg (t : ℝ) : 0 ≤ bump t := sat_nonneg _
@[simp] lemma bump_le_one (t : ℝ) : bump t ≤ 1 := sat_le_one _
lemma bump_mem_Icc (t : ℝ) : bump t ∈ Icc 0 1 := sat_mem_Icc _
@[simp] lemma bump_neg (t : ℝ) : bump (-t) = bump t := by simp [bump_def]
lemma bump_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) : bump t = 1 := sat_of_one_le (by linarith)
lemma bump_eq_zero_of_le_abs {t : ℝ} (ht : 1 / 4 ≤ |t|) : bump t = 0 := sat_of_le_zero (by linarith)
lemma bump_pos_iff {t : ℝ} : 0 < bump t ↔ |t| < 1 / 4 := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge; linarith [bump_eq_zero_of_le_abs (not_lt.mp hge)]
  · unfold bump sat; have hgt : 0 < 2 - 8 * |t| := by linarith
    rcases le_total (2 - 8 * |t|) 1 with hle | hge
    · rw [max_eq_left hgt.le, min_eq_left hle]; exact hgt
    · rw [max_eq_left hgt.le, min_eq_right hge]; norm_num
lemma lipschitzWith_bump : LipschitzWith 8 bump := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsat := lipschitzWith_sat.dist_le_mul (2 - 8 * |x|) (2 - 8 * |y|)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsat
  calc dist (bump x) (bump y)
      ≤ 8 * abs (|x| - |y|) := by
        simpa [Real.dist_eq, bump_def, show (2 - 8 * |x|) - (2 - 8 * |y|) = -(8 * (|x| - |y|))
          by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] using hsat
    _ ≤ ((8 : ℝ≥0) : ℝ) * dist x y := by
        simpa [Real.dist_eq] using
          mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by norm_num : (0 : ℝ) ≤ 8)
lemma locallyLipschitz_bump : LocallyLipschitz bump := lipschitzWith_bump.locallyLipschitz
lemma continuous_bump : Continuous bump := lipschitzWith_bump.continuous

/-- Zero-test function `Z(t) = sat (3/2 - 2 t)` equal to `1` for `t ≤ 1/4` and `0` for
`t ≥ 3/4`. -/
noncomputable def zeroTest (t : ℝ) : ℝ := sat (3 / 2 - 2 * t)

lemma zeroTest_def (t : ℝ) : zeroTest t = sat (3 / 2 - 2 * t) := rfl
lemma zeroTest_eq_half (t : ℝ) : zeroTest t = (|3 / 2 - 2 * t| - |1 / 2 - 2 * t| + 1) / 2 := by
  rw [zeroTest_def, sat_eq_half]; ring_nf
@[simp] lemma zeroTest_nonneg (t : ℝ) : 0 ≤ zeroTest t := sat_nonneg _
@[simp] lemma zeroTest_le_one (t : ℝ) : zeroTest t ≤ 1 := sat_le_one _
lemma zeroTest_mem_Icc (t : ℝ) : zeroTest t ∈ Icc 0 1 := sat_mem_Icc _
lemma zeroTest_eq_one_of_le {t : ℝ} (ht : t ≤ 1 / 4) : zeroTest t = 1 := sat_of_one_le (by linarith)
lemma zeroTest_eq_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : zeroTest t = 0 :=
  sat_of_le_zero (by linarith)
lemma lipschitzWith_zeroTest : LipschitzWith 2 zeroTest := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsat := lipschitzWith_sat.dist_le_mul (3 / 2 - 2 * x) (3 / 2 - 2 * y)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hsat
  simpa [Real.dist_eq, zeroTest_def, show (3 / 2 - 2 * x) - (3 / 2 - 2 * y) = -(2 * (x - y))
    by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hsat
lemma locallyLipschitz_zeroTest : LocallyLipschitz zeroTest :=
  lipschitzWith_zeroTest.locallyLipschitz
lemma continuous_zeroTest : Continuous zeroTest := lipschitzWith_zeroTest.continuous

end PiecewiseLinear

/-! ### 2. Minsky Register Machines and Undecidable Halting (`fact:minsky`) -/

section RegisterMachine

/-- Canonical initial register configuration placing `n` in register `0` (when `k > 0`) and `0`
in all remaining registers. -/
def initReg (k n : ℕ) : Fin k → ℕ := fun ν ↦ if ν.val = 0 then n else 0

lemma initReg_def (k n : ℕ) : initReg k n = fun ν ↦ if ν.val = 0 then n else 0 := rfl
lemma initReg_apply (k n : ℕ) (ν : Fin k) : initReg k n ν = if ν.val = 0 then n else 0 := rfl
@[simp, grind =] lemma initReg_zero {k : ℕ} [NeZero k] (n : ℕ) : initReg k n 0 = n := rfl
@[simp, grind =] lemma initReg_of_ne_zero {k : ℕ} [NeZero k] (n : ℕ) {ν : Fin k}
    (hν : ν ≠ 0) : initReg k n ν = 0 := ite_eq_right fun h ↦ hν (Fin.ext h)

/-- Single instruction of a `k`-register machine with `S` active labels (`0..S-1` representing
labels `1..S`) and halting label `Fin.last S` (representing `S + 1`). -/
inductive RegInstr (k S : ℕ) : Type
  /-- `INC(ν; q')`: increments register `reg` and jumps to `next`. -/
  | inc (reg : Fin k) (next : Fin (S + 1)) : RegInstr k S
  /-- `DEC(ν; q₀, q₊)`: jumps to `onZero` if `r_reg = 0`, else decrements and jumps to `onPos`. -/
  | dec (reg : Fin k) (onZero onPos : Fin (S + 1)) : RegInstr k S
  deriving DecidableEq, Repr

instance RegInstr.instInhabited (k S : ℕ) [NeZero k] : Inhabited (RegInstr k S) := ⟨.inc 0 0⟩
/-- Every register-machine instruction type with at least one register is nontrivial. -/
theorem RegInstr.nontrivial (k S : ℕ) [NeZero k] : Nontrivial (RegInstr k S) :=
  ⟨⟨.inc 0 0, .dec 0 0 0, nofun⟩⟩

/-- Execute one instruction `instr` on register valuation `r`. -/
def RegInstr.evalStep {k S : ℕ} (instr : RegInstr k S) (r : Fin k → ℕ) :
    (Fin k → ℕ) × Fin (S + 1) :=
  match instr with
  | .inc ν q' => (Function.update r ν (r ν + 1), q')
  | .dec ν q0 qpos => if r ν = 0 then (r, q0) else (Function.update r ν (r ν - 1), qpos)

lemma RegInstr.evalStep_def {k S : ℕ} (instr : RegInstr k S) (r : Fin k → ℕ) :
    instr.evalStep r = match instr with
      | .inc ν q' => (Function.update r ν (r ν + 1), q')
      | .dec ν q0 qpos => if r ν = 0 then (r, q0) else (Function.update r ν (r ν - 1), qpos) := rfl
@[simp, grind =] lemma RegInstr.evalStep_inc {k S : ℕ} (ν : Fin k) (q' : Fin (S + 1))
    (r : Fin k → ℕ) : (RegInstr.inc ν q').evalStep r = (Function.update r ν (r ν + 1), q') := rfl
@[simp, grind =] lemma RegInstr.evalStep_dec {k S : ℕ} (ν : Fin k) (q0 qpos : Fin (S + 1))
    (r : Fin k → ℕ) : (RegInstr.dec ν q0 qpos).evalStep r =
      if r ν = 0 then (r, q0) else (Function.update r ν (r ν - 1), qpos) := rfl

/-- Minsky register machine with `k` registers and `S` instruction labels. -/
@[ext]
structure RegMachine (k S : ℕ) : Type where
  /-- Program assigning an instruction to each active label `0..S-1` (labels `1..S`). -/
  prog : Fin S → RegInstr k S
  deriving DecidableEq

instance RegMachine.instInhabited (k S : ℕ) [NeZero k] : Inhabited (RegMachine k S) :=
  ⟨⟨fun _ ↦ .inc 0 0⟩⟩
/-- Every register-machine space with positive register and label counts is nontrivial. -/
theorem RegMachine.nontrivial (k S : ℕ) [NeZero k] [NeZero S] : Nontrivial (RegMachine k S) := by
  refine ⟨⟨⟨fun _ ↦ .inc 0 0⟩, ⟨fun _ ↦ .dec 0 0 0⟩, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg RegMachine.prog h) 0; nomatch h0

/-- One step of `U : RegMachine k S` on `(r, q) : (Fin k → ℕ) × Fin (S + 1)`, fixing the
halting label `Fin.last S`. -/
def RegMachine.step {k S : ℕ} (U : RegMachine k S) (st : (Fin k → ℕ) × Fin (S + 1)) :
    (Fin k → ℕ) × Fin (S + 1) :=
  Fin.lastCases (st.1, Fin.last S) (fun i ↦ (U.prog i).evalStep st.1) st.2

lemma RegMachine.step_def {k S : ℕ} (U : RegMachine k S) (st : (Fin k → ℕ) × Fin (S + 1)) :
    U.step st = Fin.lastCases (st.1, Fin.last S) (fun i ↦ (U.prog i).evalStep st.1) st.2 := rfl
@[simp, grind =] lemma RegMachine.step_castSucc {k S : ℕ} (U : RegMachine k S)
    (r : Fin k → ℕ) (i : Fin S) : U.step (r, Fin.castSucc i) = (U.prog i).evalStep r :=
  Fin.lastCases_castSucc i
@[simp, grind =] lemma RegMachine.step_last {k S : ℕ} (U : RegMachine k S) (r : Fin k → ℕ) :
    U.step (r, Fin.last S) = (r, Fin.last S) := Fin.lastCases_last
@[simp] lemma RegMachine.step_iterate_last {k S : ℕ} (U : RegMachine k S) (r : Fin k → ℕ)
    (t : ℕ) : U.step^[t] (r, Fin.last S) = (r, Fin.last S) := by
  induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply', ih, U.step_last]
lemma RegMachine.step_iterate_eq_of_last {k S : ℕ} (U : RegMachine k S)
    {st : (Fin k → ℕ) × Fin (S + 1)} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hlast : (U.step^[t₁] st).2 = Fin.last S) : U.step^[t₂] st = U.step^[t₁] st := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm t₁ d, Function.iterate_add_apply]
  have hst : U.step^[t₁] st = ((U.step^[t₁] st).1, Fin.last S) := Prod.ext rfl hlast
  conv_lhs => rw [hst]; rw [U.step_iterate_last, ← hst]

/-- `U` reaches the halting label from input `n` in `T` steps. -/
def RegMachine.HaltsIn {k S : ℕ} (U : RegMachine k S) (n T : ℕ) : Prop :=
  (U.step^[T] (initReg k n, 0)).2 = Fin.last S

lemma RegMachine.haltsIn_def {k S : ℕ} (U : RegMachine k S) (n T : ℕ) :
    U.HaltsIn n T = ((U.step^[T] (initReg k n, 0)).2 = Fin.last S) := rfl
lemma RegMachine.HaltsIn.mono {k S : ℕ} {U : RegMachine k S} {n T₁ T₂ : ℕ}
    (h : U.HaltsIn n T₁) (hle : T₁ ≤ T₂) : U.HaltsIn n T₂ := by
  unfold RegMachine.HaltsIn at h ⊢; rw [U.step_iterate_eq_of_last hle h, h]

/-- `U` halts on input `n` if it reaches the halting label in finitely many steps. -/
def RegMachine.HaltsOn {k S : ℕ} (U : RegMachine k S) (n : ℕ) : Prop := ∃ T : ℕ, U.HaltsIn n T

lemma RegMachine.haltsOn_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    U.HaltsOn n = ∃ T : ℕ, U.HaltsIn n T := rfl
@[grind =] lemma RegMachine.haltsOn_iff {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    U.HaltsOn n ↔ ∃ T : ℕ, (U.step^[T] (initReg k n, 0)).2 = Fin.last S := Iff.rfl

section UniversalMachineProof

private def entryNode {K : ℕ} : (p : RegProg K) → Option p.State
  | .skip => none
  | .inc _ => some ()
  | .dec _ _ _ => some (.inl ())
  | .seq p₁ p₂ => match entryNode p₁ with
    | some s₁ => some (.inl s₁) | none => (entryNode p₂).map Sum.inr
  | .whileDec _ _ => some (.inl ())

private lemma entryTarget_eq_entryNode {K : ℕ} {Q : Type} (exitQ : Q) :
    ∀ (p : RegProg K) (ι : p.State → Q),
      RegProg.entryTarget exitQ p ι = match entryNode p with | none => exitQ | some s => ι s
  | .skip, _ | .inc _, _ | .dec _ _ _, _ | .whileDec _ _, _ => rfl
  | .seq p₁ p₂, ι => by
    rw [RegProg.entryTarget_seq, entryTarget_eq_entryNode _ p₁ (ι ∘ Sum.inl)]
    cases he₁ : entryNode p₁ with
    | some s₁ => simp [entryNode, he₁]; rfl
    | none =>
      rw [entryTarget_eq_entryNode exitQ p₂ (ι ∘ Sum.inr)]
      cases he₂ : entryNode p₂ <;> simp [entryNode, he₁, he₂] <;> rfl

private lemma entryNode_eq_none_iff_isEmpty {K : ℕ} :
    ∀ (p : RegProg K), entryNode p = none ↔ IsEmpty p.State
  | .skip => ⟨fun _ ↦ inferInstanceAs (IsEmpty Empty), fun _ ↦ rfl⟩
  | .inc _ => ⟨nofun, fun h ↦ False.elim (h.false ())⟩
  | .dec _ _ _ | .whileDec _ _ => ⟨nofun, fun h ↦ False.elim (h.false (.inl ()))⟩
  | .seq p₁ p₂ => by
    change (match entryNode p₁ with
      | some s₁ => some (Sum.inl s₁) | none => (entryNode p₂).map Sum.inr) = none ↔
      IsEmpty (p₁.State ⊕ p₂.State)
    cases he₁ : entryNode p₁ with
    | some s₁ => exact ⟨nofun, fun h ↦ False.elim (h.false (.inl s₁))⟩
    | none =>
      have h1 := (entryNode_eq_none_iff_isEmpty p₁).mp he₁
      cases he₂ : entryNode p₂ with
      | some s₂ => exact ⟨nofun, fun h ↦ False.elim (h.false (.inr s₂))⟩
      | none => exact ⟨fun _ ↦ have := (entryNode_eq_none_iff_isEmpty p₂).mp he₂
          inferInstanceAs (IsEmpty (p₁.State ⊕ p₂.State)), fun _ ↦ rfl⟩

private lemma eval_of_isEmpty_state {K : ℕ} :
    ∀ {p : RegProg K}, IsEmpty p.State →
      ∀ {regs regs' : Fin K → ℕ}, p.Eval regs regs' ↔ regs' = regs
  | .skip, _, _, _ => RegProg.eval_skip_iff
  | .inc _, h, _, _ => False.elim (h.false ())
  | .dec _ _ _, h, _, _ | .whileDec _ _, h, _, _ => False.elim (h.false (.inl ()))
  | .seq p₁ p₂, h, regs, regs' => by
    have h1 : IsEmpty p₁.State := ⟨fun s ↦ h.false (.inl s)⟩
    have h2 : IsEmpty p₂.State := ⟨fun s ↦ h.false (.inr s)⟩
    rw [RegProg.eval_seq_iff]; simp [eval_of_isEmpty_state h1, eval_of_isEmpty_state h2]

private def compileFlatInstr {K S : ℕ} (exitQ : Fin (S + 1)) :
    (p : RegProg K) → (p.State → Fin (S + 1)) → p.State → RegInstr K S
  | .skip, _, s => Empty.elim s
  | .inc r, _, () => .inc r exitQ
  | .dec r onPos onZero, ι, .inl () =>
    .dec r (RegProg.entryTarget exitQ onZero (fun x ↦ ι (.inr (.inr x))))
      (RegProg.entryTarget exitQ onPos (fun x ↦ ι (.inr (.inl x))))
  | .dec _ onPos _, ι, .inr (.inl s) => compileFlatInstr exitQ onPos (fun x ↦ ι (.inr (.inl x))) s
  | .dec _ _ onZero, ι, .inr (.inr s) =>
    compileFlatInstr exitQ onZero (fun x ↦ ι (.inr (.inr x))) s
  | .seq p₁ p₂, ι, .inl s =>
    compileFlatInstr (RegProg.entryTarget exitQ p₂ (ι ∘ Sum.inr)) p₁ (ι ∘ Sum.inl) s
  | .seq _ p₂, ι, .inr s => compileFlatInstr exitQ p₂ (ι ∘ Sum.inr) s
  | .whileDec r body, ι, .inl () =>
    .dec r exitQ (RegProg.entryTarget (ι (.inl ())) body (ι ∘ Sum.inr))
  | .whileDec _ body, ι, .inr s => compileFlatInstr (ι (.inl ())) body (ι ∘ Sum.inr) s

private lemma entryTarget_inc_comp {K S : ℕ} (exitQ : Fin (S + 1)) (r : Fin K)
    (j : (RegProg.inc r).State → Fin S) :
    RegProg.entryTarget exitQ (.inc r) (Fin.castSucc ∘ j) = Fin.castSucc (j ()) := rfl
private lemma entryTarget_dec_comp {K S : ℕ} (exitQ : Fin (S + 1)) (r : Fin K)
    (onPos onZero : RegProg K) (j : (RegProg.dec r onPos onZero).State → Fin S) :
    RegProg.entryTarget exitQ (.dec r onPos onZero) (Fin.castSucc ∘ j) =
      Fin.castSucc (j (.inl ())) := rfl
private lemma entryTarget_seq_comp {K S : ℕ} (exitQ : Fin (S + 1)) (p₁ p₂ : RegProg K)
    (j : (RegProg.seq p₁ p₂).State → Fin S) :
    RegProg.entryTarget exitQ (.seq p₁ p₂) (Fin.castSucc ∘ j) =
      RegProg.entryTarget (RegProg.entryTarget exitQ p₂ (Fin.castSucc ∘ fun s ↦ j (.inr s)))
        p₁ (Fin.castSucc ∘ fun s ↦ j (.inl s)) :=
  RegProg.entryTarget_seq exitQ p₁ p₂ (Fin.castSucc ∘ j)
private lemma entryTarget_while_comp {K S : ℕ} (exitQ : Fin (S + 1)) (r : Fin K)
    (body : RegProg K) (j : (RegProg.whileDec r body).State → Fin S) :
    RegProg.entryTarget exitQ (.whileDec r body) (Fin.castSucc ∘ j) =
      Fin.castSucc (j (.inl ())) := rfl

private lemma step_dec_pos_aux {K S : ℕ} {U : RegMachine K S} {i : Fin S} {r : Fin K}
    {q0 qpos : Fin (S + 1)} (hprog : U.prog i = .dec r q0 qpos) {regs : Fin K → ℕ} {v : ℕ}
    (hr : regs r = v + 1) : U.step (regs, Fin.castSucc i) = (Function.update regs r v, qpos) := by
  rw [U.step_castSucc, hprog, RegInstr.evalStep_dec, ite_eq_right (by omega), hr,
    Nat.add_sub_cancel]

private lemma step_dec_zero_aux {K S : ℕ} {U : RegMachine K S} {i : Fin S} {r : Fin K}
    {q0 qpos : Fin (S + 1)} (hprog : U.prog i = .dec r q0 qpos) {regs : Fin K → ℕ}
    (hr : regs r = 0) : U.step (regs, Fin.castSucc i) = (regs, q0) := by
  rw [U.step_castSucc, hprog, RegInstr.evalStep_dec, ite_eq_left hr]

private lemma eval_compileFlatInstr {K S : ℕ} {U : RegMachine K S}
    {p : RegProg K} {exitQ : Fin (S + 1)} {j : p.State → Fin S}
    (hemb : ∀ s : p.State, U.prog (j s) = compileFlatInstr exitQ p (Fin.castSucc ∘ j) s)
    {regs regs' : Fin K → ℕ} (heval : p.Eval regs regs') :
    ∃ t : ℕ, U.step^[t] (regs, RegProg.entryTarget exitQ p (Fin.castSucc ∘ j)) = (regs', exitQ) ∧
      ∀ m < t, ∃ s : p.State,
        (U.step^[m] (regs, RegProg.entryTarget exitQ p (Fin.castSucc ∘ j))).2 =
          Fin.castSucc (j s) := by
  induction heval generalizing exitQ with
  | skip _ => exact ⟨0, rfl, fun _ hm ↦ by omega⟩
  | inc r regs =>
    refine ⟨1, by rw [entryTarget_inc_comp, Function.iterate_one, U.step_castSucc, hemb (),
      compileFlatInstr, RegInstr.evalStep_inc], fun m hm ↦ ⟨(), ?_⟩⟩
    obtain rfl : m = 0 := by omega
    rw [entryTarget_inc_comp]; rfl
  | @decPos r onPos onZero regs _ v hr _ ih =>
    obtain ⟨t', ht', hm'⟩ := ih (fun s ↦ hemb (.inr (.inl s)))
    have h1 := step_dec_pos_aux (hemb (.inl ())) hr
    refine ⟨t' + 1, by rw [entryTarget_dec_comp, Function.iterate_succ_apply, h1]; exact ht',
      fun m hm ↦ ?_⟩
    cases m with
    | zero => rw [entryTarget_dec_comp]; exact ⟨.inl (), rfl⟩
    | succ m' => rw [entryTarget_dec_comp, Function.iterate_succ_apply, h1]
                 obtain ⟨s, hs⟩ := hm' m' (by omega); exact ⟨.inr (.inl s), hs⟩
  | @decZero r onPos onZero regs _ hr _ ih =>
    obtain ⟨t', ht', hm'⟩ := ih (fun s ↦ hemb (.inr (.inr s)))
    have h1 := step_dec_zero_aux (hemb (.inl ())) hr
    refine ⟨t' + 1, by rw [entryTarget_dec_comp, Function.iterate_succ_apply, h1]; exact ht',
      fun m hm ↦ ?_⟩
    cases m with
    | zero => rw [entryTarget_dec_comp]; exact ⟨.inl (), rfl⟩
    | succ m' => rw [entryTarget_dec_comp, Function.iterate_succ_apply, h1]
                 obtain ⟨s, hs⟩ := hm' m' (by omega); exact ⟨.inr (.inr s), hs⟩
  | @seq p₁ p₂ regs₁ regs₂ regs₃ _ _ ih₁ ih₂ =>
    obtain ⟨t₁, ht₁, hm₁⟩ := ih₁ (fun s ↦ hemb (.inl s))
    obtain ⟨t₂, ht₂, hm₂⟩ := ih₂ (fun s ↦ hemb (.inr s))
    let q₂ := RegProg.entryTarget exitQ p₂ (Fin.castSucc ∘ fun s ↦ j (.inr s))
    have ht₁' : U.step^[t₁] (regs₁, RegProg.entryTarget q₂ p₁
        (Fin.castSucc ∘ fun s ↦ j (.inl s))) = (regs₂, q₂) := ht₁
    refine ⟨t₁ + t₂, ?_, fun m hm ↦ ?_⟩
    · rw [entryTarget_seq_comp, add_comm t₁ t₂, Function.iterate_add_apply, ht₁']; exact ht₂
    · by_cases hm1 : m < t₁
      · rw [entryTarget_seq_comp]; obtain ⟨s, hs⟩ := hm₁ m hm1; exact ⟨.inl s, hs⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm1)
        rw [entryTarget_seq_comp, add_comm t₁ d, Function.iterate_add_apply, ht₁']
        obtain ⟨s, hs⟩ := hm₂ d (by omega); exact ⟨.inr s, hs⟩
  | @whileZero r body regs hr =>
    refine ⟨1, ?_, fun m hm ↦ ⟨.inl (), ?_⟩⟩
    · rw [entryTarget_while_comp, Function.iterate_one]
      exact step_dec_zero_aux (hemb (.inl ())) hr
    · obtain rfl : m = 0 := by omega
      rw [entryTarget_while_comp]; rfl
  | @whilePos r body regs₁ regs₂ regs₃ v hr _ _ ihB ihL =>
    obtain ⟨tB, htB, hmB⟩ := ihB (fun s ↦ hemb (.inr s))
    obtain ⟨tL, htL, hmL⟩ := ihL hemb
    have hstep1 : U.step (regs₁, Fin.castSucc (j (.inl ()))) = (Function.update regs₁ r v,
        RegProg.entryTarget (Fin.castSucc (j (.inl ()))) body
          (Fin.castSucc ∘ fun s ↦ j (.inr s))) := step_dec_pos_aux (hemb (.inl ())) hr
    have htB' : U.step^[tB] (Function.update regs₁ r v,
        RegProg.entryTarget (Fin.castSucc (j (.inl ()))) body
          (Fin.castSucc ∘ fun s ↦ j (.inr s))) = (regs₂, Fin.castSucc (j (.inl ()))) := htB
    refine ⟨1 + tB + tL, ?_, fun m hm ↦ ?_⟩
    · rw [entryTarget_while_comp, add_comm (1 + tB) tL, Function.iterate_add_apply,
        add_comm 1 tB, Function.iterate_add_apply, Function.iterate_one, hstep1, htB',
        ← entryTarget_while_comp exitQ r body j]; exact htL
    · cases m with
      | zero => rw [entryTarget_while_comp]; exact ⟨.inl (), rfl⟩
      | succ m' =>
        by_cases hmB' : m' < tB
        · rw [entryTarget_while_comp, Function.iterate_succ_apply, hstep1]
          obtain ⟨s, hs⟩ := hmB m' hmB'; exact ⟨.inr s, hs⟩
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hmB')
          rw [entryTarget_while_comp, Function.iterate_succ_apply, add_comm tB d,
            Function.iterate_add_apply, hstep1, htB', ← entryTarget_while_comp exitQ r body j]
          exact hmL d (by omega)

private lemma not_eval_compileFlatInstr {K S : ℕ} {U : RegMachine K S} :
    ∀ {p : RegProg K} {exitQ : Fin (S + 1)} {j : p.State → Fin S},
      (∀ s : p.State, U.prog (j s) = compileFlatInstr exitQ p (Fin.castSucc ∘ j) s) →
      ∀ {regs : Fin K → ℕ}, (¬ ∃ regs', p.Eval regs regs') → ∀ t : ℕ, ∃ s : p.State,
        (U.step^[t] (regs, RegProg.entryTarget exitQ p (Fin.castSucc ∘ j))).2 = Fin.castSucc (j s)
  | .skip, _, _, _, regs, hdiv, _ => False.elim (hdiv ⟨regs, RegProg.Eval.skip regs⟩)
  | .inc r, _, _, _, regs, hdiv, _ => False.elim (hdiv ⟨_, RegProg.Eval.inc r regs⟩)
  | .dec r onPos onZero, exitQ, j, hemb, regs, hdiv, t => by
    cases t with
    | zero => rw [entryTarget_dec_comp]; exact ⟨.inl (), rfl⟩
    | succ t' =>
      rw [entryTarget_dec_comp, Function.iterate_succ_apply]; cases hv : regs r with
      | zero => rw [step_dec_zero_aux (hemb (.inl ())) hv]
                obtain ⟨s, hs⟩ := not_eval_compileFlatInstr (fun x ↦ hemb (.inr (.inr x)))
                  (fun ⟨regs', hev⟩ ↦ hdiv ⟨regs', RegProg.Eval.decZero onPos hv hev⟩) t'
                exact ⟨.inr (.inr s), hs⟩
      | succ v => rw [step_dec_pos_aux (hemb (.inl ())) hv]
                  obtain ⟨s, hs⟩ := not_eval_compileFlatInstr (fun x ↦ hemb (.inr (.inl x)))
                    (fun ⟨regs', hev⟩ ↦ hdiv ⟨regs', RegProg.Eval.decPos onZero hv hev⟩) t'
                  exact ⟨.inr (.inl s), hs⟩
  | .seq p₁ p₂, exitQ, j, hemb, regs, hdiv, t => by
    classical
    by_cases hev₁ : ∃ mid, p₁.Eval regs mid
    · obtain ⟨mid, hmid⟩ := hev₁
      obtain ⟨t₁, ht₁, hm₁⟩ := eval_compileFlatInstr (fun s ↦ hemb (.inl s)) hmid
      let q₂ := RegProg.entryTarget exitQ p₂ (Fin.castSucc ∘ fun s ↦ j (.inr s))
      have ht₁' : U.step^[t₁] (regs, RegProg.entryTarget q₂ p₁
          (Fin.castSucc ∘ fun s ↦ j (.inl s))) = (mid, q₂) := ht₁
      by_cases ht : t < t₁
      · rw [entryTarget_seq_comp]; obtain ⟨s, hs⟩ := hm₁ t ht; exact ⟨.inl s, hs⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ht)
        rw [entryTarget_seq_comp, add_comm t₁ d, Function.iterate_add_apply, ht₁']
        obtain ⟨s, hs⟩ := not_eval_compileFlatInstr (fun x ↦ hemb (.inr x))
          (fun ⟨regs', hev⟩ ↦ hdiv ⟨regs', RegProg.Eval.seq hmid hev⟩) d
        exact ⟨.inr s, hs⟩
    · rw [entryTarget_seq_comp]
      obtain ⟨s, hs⟩ := not_eval_compileFlatInstr (fun x ↦ hemb (.inl x)) hev₁ t; exact ⟨.inl s, hs⟩
  | .whileDec r body, exitQ, j, hemb, regs, hdiv, t => by
    have hloop : ∀ (m : ℕ) {regs₀ : Fin K → ℕ},
        (¬ ∃ regs', (RegProg.whileDec r body).Eval regs₀ regs') →
        ∃ s : (RegProg.whileDec r body).State,
          (U.step^[m] (regs₀, Fin.castSucc (j (.inl ())))).2 = Fin.castSucc (j s) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro regs₀ hdiv₀; cases m with
        | zero => exact ⟨.inl (), rfl⟩
        | succ m' =>
          cases hv : regs₀ r with
          | zero => exact False.elim (hdiv₀ ⟨regs₀, RegProg.Eval.whileZero body hv⟩)
          | succ v =>
            have hstep1 : U.step (regs₀, Fin.castSucc (j (.inl ()))) = (Function.update regs₀ r v,
                RegProg.entryTarget (Fin.castSucc (j (.inl ()))) body
                  (Fin.castSucc ∘ fun s ↦ j (.inr s))) := step_dec_pos_aux (hemb (.inl ())) hv
            rw [Function.iterate_succ_apply, hstep1]; classical
            by_cases hevB : ∃ mid, body.Eval (Function.update regs₀ r v) mid
            · obtain ⟨mid, hmid⟩ := hevB
              obtain ⟨tB, htB, hmB⟩ := eval_compileFlatInstr (fun s ↦ hemb (.inr s)) hmid
              have htB' : U.step^[tB] (Function.update regs₀ r v,
                  RegProg.entryTarget (Fin.castSucc (j (.inl ()))) body
                    (Fin.castSucc ∘ fun s ↦ j (.inr s))) = (mid, Fin.castSucc (j (.inl ()))) := htB
              by_cases hm' : m' < tB
              · obtain ⟨s, hs⟩ := hmB m' hm'; exact ⟨.inr s, hs⟩
              · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm')
                rw [add_comm tB d, Function.iterate_add_apply, htB']
                exact ihm d (by omega)
                  fun ⟨regs', hevL⟩ ↦ hdiv₀ ⟨regs', RegProg.Eval.whilePos hv hmid hevL⟩
            · obtain ⟨s, hs⟩ := not_eval_compileFlatInstr (fun x ↦ hemb (.inr x)) hevB m'
              exact ⟨.inr s, hs⟩
    rw [entryTarget_while_comp]; exact hloop t hdiv

private lemma exists_regMachine_of_regProg {K : ℕ} [NeZero K] (p : RegProg K) :
    ∃ (S : ℕ) (_ : NeZero S) (U : RegMachine K S),
      ∀ n : ℕ, U.HaltsOn n ↔ ∃ regs' : Fin K → ℕ, p.Eval (initReg K n) regs' := by
  by_cases hempty : IsEmpty p.State
  · refine ⟨2, ⟨by decide⟩, ⟨fun i ↦ if i.val = 0 then .inc 0 1 else .dec 0 2 2⟩, fun n ↦
      ⟨fun _ ↦ ⟨initReg K n, (eval_of_isEmpty_state hempty).mpr rfl⟩, fun _ ↦ ⟨2, ?_⟩⟩⟩
    rw [RegMachine.HaltsIn, show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply,
      Function.iterate_one, show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl,
      RegMachine.step_castSucc]
    simp only [Fin.val_zero, ↓reduceIte, RegInstr.evalStep_inc]
    rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, RegMachine.step_castSucc]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, RegInstr.evalStep_dec,
      Function.update_self, Nat.add_eq_zero_iff, and_false]; rfl
  · have hne : Nonempty p.State := not_isEmpty_iff.mp hempty
    let S := Fintype.card p.State; have hSpos : 0 < S := Fintype.card_pos
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : p.State, entryNode p = some s₀ := by
      cases he : entryNode p with
      | none => exact False.elim (hempty ((entryNode_eq_none_iff_isEmpty p).mp he))
      | some s₀ => exact ⟨s₀, rfl⟩
    let e₀ := Fintype.equivFin p.State
    let e : p.State ≃ Fin S := e₀.trans (Equiv.swap (e₀ s₀) ⟨0, hSpos⟩)
    let ι : p.State → Fin (S + 1) := Fin.castSucc ∘ e
    have hentry : RegProg.entryTarget (Fin.last S) p ι = 0 := by
      rw [entryTarget_eq_entryNode, hs₀]; simp [ι, e]
    let U : RegMachine K S := ⟨fun i ↦ compileFlatInstr (Fin.last S) p ι (e.symm i)⟩
    have hemb : ∀ s, U.prog (e s) = compileFlatInstr (Fin.last S) p ι s := fun s ↦ by simp [U]
    refine ⟨S, ⟨Nat.ne_of_gt hSpos⟩, U, fun n ↦ ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨regs', heval⟩ ↦ ?_⟩⟩
    · by_contra hdiv; obtain ⟨s, hs⟩ := not_eval_compileFlatInstr hemb hdiv t
      rw [hentry, ht] at hs; exact Fin.castSucc_ne_last (e s) hs.symm
    · obtain ⟨t, ht, _⟩ := eval_compileFlatInstr hemb heval
      rw [hentry] at ht; exact ⟨t, by rw [RegMachine.HaltsIn, ht]⟩

end UniversalMachineProof

/-- **Undecidability of register-machine halting**: there exists a fixed register machine `U`
with `k > 0` registers and `S > 0` instruction labels whose halting problem `U.HaltsOn` is not
computable. -/
theorem exists_universal_regMachine :
    ∃ k S : ℕ, 0 < k ∧ 0 < S ∧ ∃ U : RegMachine k S, ¬ ComputablePred U.HaltsOn := by
  let f : ℕ →. ℕ := fun n ↦ (Denumerable.ofNat Nat.Partrec.Code n).eval 0
  have hf_part : Partrec f :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)
  obtain ⟨K, _, p, _, hp_dom, _⟩ := exists_regProg_of_natPartrec (Partrec.nat_iff.mp hf_part)
  obtain ⟨S, _, U, hU⟩ := exists_regMachine_of_regProg p
  refine ⟨K, S, Nat.pos_of_ne_zero (NeZero.ne K), Nat.pos_of_ne_zero (NeZero.ne S), U, ?_⟩
  intro hcomp; obtain ⟨g, hg, hEq⟩ := ComputablePred.computable_iff.mp hcomp
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr
    ⟨fun c ↦ g (Encodable.encode c), hg.comp Computable.encode, funext fun c ↦ propext ?_⟩)
  have hc : (c.eval 0).Dom ↔ U.HaltsOn (Encodable.encode c) := by
    rw [hU, show initReg K = initRegs K from rfl, ← hp_dom (Encodable.encode c)]; simp [f]
  rw [hc]; exact (congrFun hEq (Encodable.encode c)).to_iff

end RegisterMachine

/-! ### 3. Machine Vector Coordinates, Regular States, and Restarting Machine `M` -/

section RestartMachine

section StateCoordinates

/-- Coordinate index `0` storing the budget `h`. -/
def idxH {k : ℕ} : Fin (k + 3) := ⟨0, by omega⟩
/-- Coordinate index `1` storing the countdown `c`. -/
def idxC {k : ℕ} : Fin (k + 3) := ⟨1, by omega⟩
/-- Coordinate index `ν.val + 2` storing register `r_ν`. -/
def idxR {k : ℕ} (ν : Fin k) : Fin (k + 3) := ⟨ν.val + 2, by omega⟩
/-- Coordinate index `k + 2` storing the label `q`. -/
def idxQ {k : ℕ} : Fin (k + 3) := ⟨k + 2, by omega⟩

@[simp] lemma idxH_val {k : ℕ} : (idxH : Fin (k + 3)).val = 0 := rfl
@[simp] lemma idxC_val {k : ℕ} : (idxC : Fin (k + 3)).val = 1 := rfl
@[simp] lemma idxR_val {k : ℕ} (ν : Fin k) : (idxR ν : Fin (k + 3)).val = ν.val + 2 := rfl
@[simp] lemma idxQ_val {k : ℕ} : (idxQ : Fin (k + 3)).val = k + 2 := rfl
@[simp] lemma idxH_ne_idxC {k : ℕ} : (idxH : Fin (k + 3)) ≠ idxC := by simp [Fin.ext_iff]
@[simp] lemma idxC_ne_idxH {k : ℕ} : (idxC : Fin (k + 3)) ≠ idxH := idxH_ne_idxC.symm
@[simp] lemma idxH_ne_idxR {k} (ν : Fin k) : (idxH : Fin (k + 3)) ≠ idxR ν := by simp [Fin.ext_iff]
@[simp] lemma idxR_ne_idxH {k} (ν : Fin k) : idxR ν ≠ (idxH : Fin (k + 3)) := (idxH_ne_idxR ν).symm
@[simp] lemma idxH_ne_idxQ {k : ℕ} : (idxH : Fin (k + 3)) ≠ idxQ := by simp [Fin.ext_iff]
@[simp] lemma idxQ_ne_idxH {k : ℕ} : (idxQ : Fin (k + 3)) ≠ idxH := idxH_ne_idxQ.symm
@[simp] lemma idxC_ne_idxR {k} (ν : Fin k) : (idxC : Fin (k + 3)) ≠ idxR ν := by simp [Fin.ext_iff]
@[simp] lemma idxR_ne_idxC {k} (ν : Fin k) : idxR ν ≠ (idxC : Fin (k + 3)) := (idxC_ne_idxR ν).symm
@[simp] lemma idxC_ne_idxQ {k : ℕ} : (idxC : Fin (k + 3)) ≠ idxQ := by simp [Fin.ext_iff]
@[simp] lemma idxQ_ne_idxC {k : ℕ} : (idxQ : Fin (k + 3)) ≠ idxC := idxC_ne_idxQ.symm
@[simp] lemma idxR_ne_idxQ {k : ℕ} (ν : Fin k) : idxR ν ≠ (idxQ : Fin (k + 3)) :=
  fun h ↦ by have hv := congrArg Fin.val h; simp only [idxR_val, idxQ_val] at hv; omega
@[simp] lemma idxQ_ne_idxR {k} (ν : Fin k) : (idxQ : Fin (k + 3)) ≠ idxR ν := (idxR_ne_idxQ ν).symm
@[simp] lemma idxR_inj {k : ℕ} {μ ν : Fin k} : (idxR μ : Fin (k + 3)) = idxR ν ↔ μ = ν :=
  ⟨fun h ↦ Fin.ext (by have hv := congrArg Fin.val h; simp only [idxR_val] at hv; omega),
   fun h ↦ by subst h; rfl⟩

lemma forall_state_idx {k : ℕ} {P : Fin (k + 3) → Prop}
    (hH : P idxH) (hC : P idxC) (hR : ∀ ν : Fin k, P (idxR ν)) (hQ : P idxQ) :
    ∀ i : Fin (k + 3), P i
  | ⟨0, _⟩ => hH
  | ⟨1, _⟩ => hC
  | ⟨i + 2, hi⟩ =>
    if hlt : i < k then (Fin.ext rfl : (⟨i + 2, hi⟩ : Fin (k + 3)) = idxR ⟨i, hlt⟩) ▸ hR ⟨i, hlt⟩
    else (Fin.ext (by dsimp [idxQ]; omega) : (⟨i + 2, hi⟩ : Fin (k + 3)) = idxQ) ▸ hQ

lemma state_ext {k : ℕ} {a b : Fin (k + 3) → ℝ}
    (hH : a idxH = b idxH) (hC : a idxC = b idxC)
    (hR : ∀ ν : Fin k, a (idxR ν) = b (idxR ν)) (hQ : a idxQ = b idxQ) :
    a = b := funext (forall_state_idx hH hC hR hQ)

/-- Construct a real machine state `(h, c, r, q) ∈ Fin (k + 3) → ℝ`. -/
def mkState {k : ℕ} (h c : ℝ) (r : Fin k → ℝ) (q : ℝ) : Fin (k + 3) → ℝ
  | ⟨0, _⟩ => h
  | ⟨1, _⟩ => c
  | ⟨i + 2, _⟩ => if hlt : i < k then r ⟨i, hlt⟩ else q

lemma mkState_def {k : ℕ} (h c : ℝ) (r : Fin k → ℝ) (q : ℝ) :
    mkState h c r q = fun
      | ⟨0, _⟩ => h | ⟨1, _⟩ => c | ⟨i + 2, _⟩ => if hlt : i < k then r ⟨i, hlt⟩ else q := rfl
@[simp, grind =] lemma mkState_idxH {k : ℕ} (h c : ℝ) (r : Fin k → ℝ) (q : ℝ) :
    mkState h c r q idxH = h := rfl
@[simp, grind =] lemma mkState_idxC {k : ℕ} (h c : ℝ) (r : Fin k → ℝ) (q : ℝ) :
    mkState h c r q idxC = c := rfl
@[simp, grind =] lemma mkState_idxR {k : ℕ} (h c : ℝ) (r : Fin k → ℝ) (q : ℝ) (ν : Fin k) :
    mkState h c r q (idxR ν) = r ν := by simp [mkState, idxR, ν.isLt]
@[simp, grind =] lemma mkState_idxQ {k : ℕ} (h c : ℝ) (r : Fin k → ℝ) (q : ℝ) :
    mkState h c r q idxQ = q := by simp [mkState, idxQ]
lemma mkState_self {k : ℕ} (a : Fin (k + 3) → ℝ) :
    mkState (a idxH) (a idxC) (fun ν ↦ a (idxR ν)) (a idxQ) = a :=
  state_ext (mkState_idxH _ _ _ _) (mkState_idxC _ _ _ _)
    (fun ν ↦ mkState_idxR _ _ _ _ ν) (mkState_idxQ _ _ _ _)

/-- Initial restart state `a_n^* = (0, 0, r_n, 0)`. -/
def initRestartState (k n : ℕ) : Fin (k + 3) → ℝ :=
  mkState 0 0 (fun ν ↦ (initReg k n ν : ℝ)) 0

lemma initRestartState_def (k n : ℕ) :
    initRestartState k n = mkState 0 0 (fun ν ↦ (initReg k n ν : ℝ)) 0 := rfl
@[simp, grind =] lemma initRestartState_idxH (k n : ℕ) : initRestartState k n idxH = 0 := rfl
@[simp, grind =] lemma initRestartState_idxC (k n : ℕ) : initRestartState k n idxC = 0 := rfl
@[simp, grind =] lemma initRestartState_idxR (k n : ℕ) (ν : Fin k) :
    initRestartState k n (idxR ν) = (initReg k n ν : ℝ) := mkState_idxR _ _ _ _ ν
@[simp, grind =] lemma initRestartState_idxQ (k n : ℕ) :
    initRestartState k n idxQ = 0 := mkState_idxQ _ _ _ _

end StateCoordinates

section RegularAndRestart

/-- A real machine state `a^* = (h^*, c^*, r^*, q^*)` is **regular** if `q^* ∈ {0, ..., S + 1}`,
`r^* ∈ ℕ^k`, and `c^* ∈ (-∞, 0] ∪ [1, ∞)` whenever `1 ≤ q^* ≤ S`. -/
def IsRegular (k S : ℕ) (a : Fin (k + 3) → ℝ) : Prop :=
  (∃ q : Fin (S + 2), a idxQ = (q.val : ℝ)) ∧
  (∀ ν : Fin k, ∃ rν : ℕ, a (idxR ν) = (rν : ℝ)) ∧
  ((1 ≤ a idxQ ∧ a idxQ ≤ (S : ℝ)) → a idxC ≤ 0 ∨ 1 ≤ a idxC)

lemma isRegular_def (k S : ℕ) (a : Fin (k + 3) → ℝ) :
    IsRegular k S a =
      ((∃ q : Fin (S + 2), a idxQ = (q.val : ℝ)) ∧
       (∀ ν : Fin k, ∃ rν : ℕ, a (idxR ν) = (rν : ℝ)) ∧
       ((1 ≤ a idxQ ∧ a idxQ ≤ (S : ℝ)) → a idxC ≤ 0 ∨ 1 ≤ a idxC)) := rfl
@[grind =] lemma isRegular_iff (k S : ℕ) (a : Fin (k + 3) → ℝ) :
    IsRegular k S a ↔
      (∃ q : Fin (S + 2), a idxQ = (q.val : ℝ)) ∧
      (∀ ν : Fin k, ∃ rν : ℕ, a (idxR ν) = (rν : ℝ)) ∧
      ((1 ≤ a idxQ ∧ a idxQ ≤ (S : ℝ)) → a idxC ≤ 0 ∨ 1 ≤ a idxC) := Iff.rfl

/-- Integer machine state: `h, c ∈ ℤ`, `r ∈ ℕ^k`, `q ∈ {0, ..., S + 1}`. -/
def IsIntegerState (k S : ℕ) (a : Fin (k + 3) → ℝ) : Prop :=
  (∃ h : ℤ, a idxH = (h : ℝ)) ∧ (∃ c : ℤ, a idxC = (c : ℝ)) ∧
  (∀ ν : Fin k, ∃ rν : ℕ, a (idxR ν) = (rν : ℝ)) ∧ (∃ q : Fin (S + 2), a idxQ = (q.val : ℝ))

lemma isIntegerState_def (k S : ℕ) (a : Fin (k + 3) → ℝ) :
    IsIntegerState k S a =
      ((∃ h : ℤ, a idxH = (h : ℝ)) ∧ (∃ c : ℤ, a idxC = (c : ℝ)) ∧
       (∀ ν : Fin k, ∃ rν : ℕ, a (idxR ν) = (rν : ℝ)) ∧
       (∃ q : Fin (S + 2), a idxQ = (q.val : ℝ))) := rfl
lemma IsIntegerState.isRegular {k S : ℕ} {a : Fin (k + 3) → ℝ}
    (ha : IsIntegerState k S a) : IsRegular k S a := by
  refine ⟨ha.2.2.2, ha.2.2.1, fun _ ↦ ?_⟩
  obtain ⟨c, hc⟩ := ha.2.1; rw [hc]
  rcases le_or_gt c 0 with hc0 | hc1
  · exact Or.inl (by exact_mod_cast hc0)
  · exact Or.inr (by exact_mod_cast (by omega : (1 : ℤ) ≤ c))
lemma isIntegerState_initRestartState (k S n : ℕ) : IsIntegerState k S (initRestartState k n) :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩, fun ν ↦ ⟨initReg k n ν, by simp⟩, ⟨0, by simp⟩⟩
lemma isRegular_initRestartState (k S n : ℕ) : IsRegular k S (initRestartState k n) :=
  (isIntegerState_initRestartState k S n).isRegular

/-- Active-instruction step of the restarting machine `M` on real state `a` when `c > 0`. -/
noncomputable def restartInstrStep {k S : ℕ} (instr : RegInstr k S)
    (a : Fin (k + 3) → ℝ) : Fin (k + 3) → ℝ :=
  match instr with
  | .inc ν q' =>
    mkState (a idxH) (a idxC - 1)
      (fun μ ↦ if μ = ν then a (idxR μ) + 1 else a (idxR μ)) ((q'.val + 1 : ℕ) : ℝ)
  | .dec ν q0 qpos =>
    if a (idxR ν) = 0 then mkState (a idxH) (a idxC - 1) (fun μ ↦ a (idxR μ)) ((q0.val + 1 : ℕ) : ℝ)
    else mkState (a idxH) (a idxC - 1)
      (fun μ ↦ if μ = ν then a (idxR μ) - 1 else a (idxR μ)) ((qpos.val + 1 : ℕ) : ℝ)

/-- One step of the restarting machine `M` on `Fin (k + 3) → ℝ`. -/
noncomputable def restartStep {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (a : Fin (k + 3) → ℝ) : Fin (k + 3) → ℝ :=
  if a idxQ = 0 then
    mkState (posPart (a idxH) + 1) (posPart (a idxH) + 1) (fun ν ↦ (initReg k n ν : ℝ)) 1
  else
    let qNat := Nat.floor (a idxQ)
    if hq : 1 ≤ qNat ∧ qNat ≤ S ∧ a idxQ = (qNat : ℝ) then
      if a idxC ≤ 0 then mkState (a idxH) (a idxC - 1) (fun ν ↦ a (idxR ν)) 0
      else restartInstrStep (U.prog ⟨qNat - 1, by omega⟩) a
    else a

lemma restartStep_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    restartStep U n a =
      if a idxQ = 0 then
        mkState (posPart (a idxH) + 1) (posPart (a idxH) + 1) (fun ν ↦ (initReg k n ν : ℝ)) 1
      else
        let qNat := Nat.floor (a idxQ)
        if hq : 1 ≤ qNat ∧ qNat ≤ S ∧ a idxQ = (qNat : ℝ) then
          if a idxC ≤ 0 then mkState (a idxH) (a idxC - 1) (fun ν ↦ a (idxR ν)) 0
          else restartInstrStep (U.prog ⟨qNat - 1, by omega⟩) a
        else a := rfl

lemma restartStep_zero {k S : ℕ} (U : RegMachine k S) (n : ℕ) {a : Fin (k + 3) → ℝ}
    (hq : a idxQ = 0) : restartStep U n a =
      mkState (posPart (a idxH) + 1) (posPart (a idxH) + 1) (fun ν ↦ (initReg k n ν : ℝ)) 1 := by
  unfold restartStep; simp [hq]

private lemma restartStep_pos_instr {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} {i₀ : Fin S} (hq : a idxQ = ((i₀.val + 1 : ℕ) : ℝ))
    (hc : 0 < a idxC) : restartStep U n a = restartInstrStep (U.prog i₀) a := by
  have hfl : Nat.floor (a idxQ) = i₀.val + 1 := by rw [hq, Nat.floor_natCast]
  have heq : (⟨Nat.floor (a idxQ) - 1, by rw [hfl]; omega⟩ : Fin S) = i₀ := Fin.ext (by simp [hfl])
  unfold restartStep; rw [ite_eq_right (by rw [hq]; positivity)]; dsimp only
  rw [dite_eq_left ⟨by omega, by omega, by rw [hfl, hq]⟩, ite_eq_right (not_le.mpr hc), heq]

lemma restartStep_instr_le_zero {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} {i₀ : Fin S} (hq : a idxQ = ((i₀.val + 1 : ℕ) : ℝ)) (hc : a idxC ≤ 0) :
    restartStep U n a = mkState (a idxH) (a idxC - 1) (fun ν ↦ a (idxR ν)) 0 := by
  have hfl : Nat.floor (a idxQ) = i₀.val + 1 := by rw [hq, Nat.floor_natCast]
  unfold restartStep; rw [ite_eq_right (by rw [hq]; positivity)]; dsimp only
  rw [dite_eq_left ⟨by omega, by omega, by rw [hfl, hq]⟩, ite_eq_left hc]

lemma restartStep_instr_inc {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} {i₀ : Fin S} (hq : a idxQ = ((i₀.val + 1 : ℕ) : ℝ))
    (hc : 0 < a idxC) {ν : Fin k} {q' : Fin (S + 1)} (hprog : U.prog i₀ = .inc ν q') :
    restartStep U n a = mkState (a idxH) (a idxC - 1)
      (fun μ ↦ if μ = ν then a (idxR μ) + 1 else a (idxR μ)) ((q'.val + 1 : ℕ) : ℝ) := by
  rw [restartStep_pos_instr U n hq hc, hprog]; rfl

lemma restartStep_instr_dec_zero {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} {i₀ : Fin S} (hq : a idxQ = ((i₀.val + 1 : ℕ) : ℝ))
    (hc : 0 < a idxC) {ν : Fin k} {q0 qpos : Fin (S + 1)}
    (hprog : U.prog i₀ = .dec ν q0 qpos) (hν : a (idxR ν) = 0) :
    restartStep U n a =
      mkState (a idxH) (a idxC - 1) (fun μ ↦ a (idxR μ)) ((q0.val + 1 : ℕ) : ℝ) := by
  rw [restartStep_pos_instr U n hq hc, hprog]; simp [restartInstrStep, hν]

lemma restartStep_instr_dec_pos {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} {i₀ : Fin S} (hq : a idxQ = ((i₀.val + 1 : ℕ) : ℝ))
    (hc : 0 < a idxC) {ν : Fin k} {q0 qpos : Fin (S + 1)}
    (hprog : U.prog i₀ = .dec ν q0 qpos) (hν : a (idxR ν) ≠ 0) :
    restartStep U n a = mkState (a idxH) (a idxC - 1)
      (fun μ ↦ if μ = ν then a (idxR μ) - 1 else a (idxR μ)) ((qpos.val + 1 : ℕ) : ℝ) := by
  rw [restartStep_pos_instr U n hq hc, hprog]; simp [restartInstrStep, hν]

lemma restartStep_halt {k S : ℕ} (U : RegMachine k S) (n : ℕ) {a : Fin (k + 3) → ℝ}
    (hq : a idxQ = ((S + 1 : ℕ) : ℝ)) : restartStep U n a = a := by
  have hfl : Nat.floor (a idxQ) = S + 1 := by rw [hq, Nat.floor_natCast]
  unfold restartStep; rw [ite_eq_right (by rw [hq]; positivity), dite_eq_right (by omega)]

lemma restartStep_idxH_ge {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    a idxH ≤ restartStep U n a idxH := by
  unfold restartStep; by_cases h0 : a idxQ = 0
  · rw [ite_eq_left h0, mkState_idxH]; linarith [le_posPart (a idxH)]
  · rw [ite_eq_right h0]; by_cases hq :
        1 ≤ Nat.floor (a idxQ) ∧ Nat.floor (a idxQ) ≤ S ∧ a idxQ = (Nat.floor (a idxQ) : ℝ)
    · rw [dite_eq_left hq]; by_cases hc : a idxC ≤ 0
      · rw [ite_eq_left hc, mkState_idxH]
      · rw [ite_eq_right hc]; cases U.prog ⟨Nat.floor (a idxQ) - 1, by omega⟩ with
        | inc _ _ => simp [restartInstrStep]
        | dec _ _ _ => simp only [restartInstrStep]; split_ifs <;> simp
    · rw [dite_eq_right hq]

lemma restartStep_iterate_idxH_mono {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (a : Fin (k + 3) → ℝ) {i j : ℕ} (hij : i ≤ j) :
    ((restartStep U n)^[i] a) idxH ≤ ((restartStep U n)^[j] a) idxH := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right i d)).trans (restartStep_idxH_ge U n _)

lemma IsIntegerState.restartStep {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    {a : Fin (k + 3) → ℝ} (ha : IsIntegerState k S a) :
    IsIntegerState k S (restartStep U n a) := by
  obtain ⟨⟨h, hh⟩, ⟨c, hc⟩, hr, ⟨q, hq⟩⟩ := ha
  rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
  · rw [restartStep_zero U n (by rw [hq, hq0]; simp)]
    refine ⟨⟨max h 0 + 1, ?_⟩, ⟨max h 0 + 1, ?_⟩, fun ν ↦ ⟨initReg k n ν, by simp⟩,
      ⟨⟨1, by omega⟩, by simp⟩⟩
    all_goals simp only [mkState_idxH, mkState_idxC, hh, posPart_eq_max]; push_cast; rfl
  · by_cases hqS : q.val ≤ S
    · let i₀ : Fin S := ⟨q.val - 1, by omega⟩
      have hqi : a idxQ = ((i₀.val + 1 : ℕ) : ℝ) := by
        rw [hq]; exact congrArg Nat.cast
          (show q.val = (⟨q.val - 1, by omega⟩ : Fin S).val + 1 by simp; omega)
      rcases le_or_gt (a idxC) 0 with hc0 | hc1
      · rw [restartStep_instr_le_zero U n hqi hc0]
        exact ⟨⟨h, hh⟩, ⟨c - 1, by simp [hc]⟩, fun ν ↦ by simpa using hr ν, ⟨0, by simp⟩⟩
      · cases hprog : U.prog i₀ with
        | inc ν q' =>
          rw [restartStep_instr_inc U n hqi hc1 hprog]
          refine ⟨⟨h, hh⟩, ⟨c - 1, by simp [hc]⟩, fun μ ↦ ?_, ⟨q'.succ, by simp⟩⟩
          obtain ⟨rμ, hrμ⟩ := hr μ; by_cases hμ : μ = ν
          · subst hμ; exact ⟨rμ + 1, by simp [hrμ]⟩
          · exact ⟨rμ, by simp [hμ, hrμ]⟩
        | dec ν q0 qpos =>
          by_cases hν : a (idxR ν) = 0
          · rw [restartStep_instr_dec_zero U n hqi hc1 hprog hν]
            exact ⟨⟨h, hh⟩, ⟨c - 1, by simp [hc]⟩, fun μ ↦ by simpa using hr μ, ⟨q0.succ, by simp⟩⟩
          · rw [restartStep_instr_dec_pos U n hqi hc1 hprog hν]
            refine ⟨⟨h, hh⟩, ⟨c - 1, by simp [hc]⟩, fun μ ↦ ?_, ⟨qpos.succ, by simp⟩⟩
            obtain ⟨rμ, hrμ⟩ := hr μ; by_cases hμ : μ = ν
            · subst hμ
              have hpos : 0 < rμ := Nat.pos_of_ne_zero fun hz ↦ hν (by rw [hrμ, hz]; simp)
              exact ⟨rμ - 1, by simp [hrμ, Nat.cast_sub hpos]⟩
            · exact ⟨rμ, by simp [hμ, hrμ]⟩
    · have hql : a idxQ = ((S + 1 : ℕ) : ℝ) := by
        have := q.isLt; rw [hq, show q.val = S + 1 by omega]
      rw [restartStep_halt U n hql]; exact ⟨⟨h, hh⟩, ⟨c, hc⟩, hr, ⟨q, hq⟩⟩

lemma restartStep_iterate_isIntegerState {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} (ha : IsIntegerState k S a) (i : ℕ) :
    IsIntegerState k S ((restartStep U n)^[i] a) := by
  induction i with
  | zero => exact ha
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.restartStep

private lemma restartStep_stepU_match {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {h c : ℝ} (hc : 1 ≤ c) {r : Fin k → ℕ} {q : Fin (S + 1)} (hq : q ≠ Fin.last S) :
    restartStep U n (mkState h c (fun ν ↦ (r ν : ℝ)) ((q.val + 1 : ℕ) : ℝ)) =
      mkState h (c - 1) (fun ν ↦ ((U.step (r, q)).1 ν : ℝ))
        (((U.step (r, q)).2.val + 1 : ℕ) : ℝ) := by
  let i₀ : Fin S := ⟨q.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp q.isLt) fun h ↦ hq (Fin.ext h)⟩
  have hqi : (mkState h c (fun ν ↦ (r ν : ℝ)) ((q.val + 1 : ℕ) : ℝ)) idxQ =
      ((i₀.val + 1 : ℕ) : ℝ) := by simp [i₀]
  have hcpos : 0 < (mkState h c (fun ν ↦ (r ν : ℝ)) ((q.val + 1 : ℕ) : ℝ)) idxC := by
    simpa using lt_of_lt_of_le zero_lt_one hc
  rw [show U.step (r, q) = (U.prog i₀).evalStep r from
    (show q = Fin.castSucc i₀ from Fin.ext rfl) ▸ U.step_castSucc r i₀]
  cases hprog : U.prog i₀ with
  | inc ν q' =>
    rw [restartStep_instr_inc U n hqi hcpos hprog, RegInstr.evalStep_inc]
    exact state_ext (by simp) (by simp) (fun μ ↦ by by_cases hμ : μ = ν <;> simp [hμ]) (by simp)
  | dec ν q0 qpos =>
    rw [RegInstr.evalStep_dec]; by_cases hrν : r ν = 0
    · rw [restartStep_instr_dec_zero U n hqi hcpos hprog (by simp [hrν]), ite_eq_left hrν]
      exact state_ext (by simp) (by simp) (fun _ ↦ by simp) (by simp)
    · rw [restartStep_instr_dec_pos U n hqi hcpos hprog (by simp [hrν]), ite_eq_right hrν]
      refine state_ext (by simp) (by simp) (fun μ ↦ ?_) (by simp)
      by_cases hμ : μ = ν
      · subst hμ; simp [Nat.cast_sub (Nat.pos_of_ne_zero hrν)]
      · simp [hμ]

private lemma restartStep_trace_aux {k S : ℕ} (U : RegMachine k S) (n : ℕ) {h_bar : ℝ}
    {N : ℕ} (hh : (N : ℝ) ≤ h_bar)
    (hno : ∀ i < N, (U.step^[i] (initReg k n, 0)).2 ≠ Fin.last S) :
    ∀ i ≤ N,
      (restartStep U n)^[i] (mkState h_bar h_bar (fun ν ↦ (initReg k n ν : ℝ)) 1) =
        mkState h_bar (h_bar - (i : ℝ)) (fun ν ↦ ((U.step^[i] (initReg k n, 0)).1 ν : ℝ))
          (((U.step^[i] (initReg k n, 0)).2.val + 1 : ℕ) : ℝ) := by
  intro i; induction i with
  | zero => intro _; simp [initReg]
  | succ i ih =>
    intro hi; have hiN : i < N := by omega
    rw [Function.iterate_succ_apply', ih hiN.le, Function.iterate_succ_apply']
    have hit : (i + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    rw [restartStep_stepU_match U n (by linarith) (hno i hiN)]
    exact state_ext (by simp) (by simp; ring) (fun _ ↦ by simp) (by simp)

/-- Executing the restarting machine `M` from `a₀ = (h̄, h̄, r_n, 1)` with budget `h̄ ≥ T` when
`U` halts on `n` in `T` steps: every iterate is regular, never restarts (`q ≥ 1`), and reaches
`q = S + 1` by step `T`. -/
theorem restartStep_iterate_budget {k S : ℕ} (U : RegMachine k S) (n T : ℕ)
    (hT : U.HaltsIn n T) {h_bar : ℝ} (hh : (T : ℝ) ≤ h_bar) :
    let a₀ := mkState h_bar h_bar (fun ν ↦ (initReg k n ν : ℝ)) 1
    (∀ i : ℕ, IsRegular k S ((restartStep U n)^[i] a₀)) ∧
    (∀ i : ℕ, 1 ≤ ((restartStep U n)^[i] a₀) idxQ) ∧
    (∀ i : ℕ, T ≤ i → ((restartStep U n)^[i] a₀) idxQ = ((S + 1 : ℕ) : ℝ)) := by
  classical
  let T₀ := Nat.find ⟨T, hT⟩
  have hT₀ : (U.step^[T₀] (initReg k n, 0)).2 = Fin.last S := Nat.find_spec ⟨T, hT⟩
  have hT₀_le : T₀ ≤ T := Nat.find_min' ⟨T, hT⟩ hT
  have hmin : ∀ i < T₀, (U.step^[i] (initReg k n, 0)).2 ≠ Fin.last S :=
    fun _ hi ↦ Nat.find_min ⟨T, hT⟩ hi
  let a₀ := mkState h_bar h_bar (fun ν ↦ (initReg k n ν : ℝ)) 1
  have htrace := restartStep_trace_aux U n ((by exact_mod_cast hT₀_le : (T₀ : ℝ) ≤ T).trans hh) hmin
  have hhalt_T₀ : ((restartStep U n)^[T₀] a₀) idxQ = ((S + 1 : ℕ) : ℝ) := by
    rw [htrace T₀ le_rfl, mkState_idxQ, hT₀, Fin.val_last]
  have hfix : ∀ i ≥ T₀, (restartStep U n)^[i] a₀ = (restartStep U n)^[T₀] a₀ := by
    intro i hi; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi; clear hi
    rw [add_comm T₀ d, Function.iterate_add_apply]
    induction d with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', ih, restartStep_halt U n hhalt_T₀]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rcases le_or_gt i T₀ with hit | hit
    · rw [htrace i hit]
      refine ⟨⟨(U.step^[i] (initReg k n, 0)).2.succ, by simp⟩,
        fun ν ↦ ⟨(U.step^[i] (initReg k n, 0)).1 ν, by simp⟩, fun hqband ↦ Or.inr ?_⟩
      simp only [mkState_idxQ] at hqband
      have hqlt : (U.step^[i] (initReg k n, 0)).2 ≠ Fin.last S := fun heq ↦ by
        have hle := hqband.2; rw [congrArg Fin.val heq] at hle; push_cast at hle; linarith
      have hi_lt : i < T₀ := lt_of_le_of_ne hit fun heq ↦ hqlt (by subst heq; exact hT₀)
      have hit_le : (i + 1 : ℝ) ≤ T := by exact_mod_cast (by omega : i + 1 ≤ T)
      simp only [mkState_idxC]; linarith
    · rw [hfix i hit.le, htrace T₀ le_rfl]
      refine ⟨⟨Fin.last (S + 1), by simp [hT₀]⟩,
        fun ν ↦ ⟨(U.step^[T₀] (initReg k n, 0)).1 ν, by simp⟩, fun hqband ↦ ?_⟩
      simp only [mkState_idxQ, hT₀, Fin.val_last] at hqband
      exfalso; have hle := hqband.2; push_cast at hle; linarith
  · rcases le_or_gt i T₀ with hit | hit
    · rw [htrace i hit, mkState_idxQ]; exact_mod_cast Nat.succ_pos _
    · rw [hfix i hit.le, hhalt_T₀]; exact_mod_cast Nat.succ_pos S
  · rw [hfix i (hT₀_le.trans hi), hhalt_T₀]

/-- When `U` halts on `n` in `T` steps, from every real initial state `a` the restarting machine
`M` restarts at most `T + 1` times. -/
theorem restartStep_restarts_card_le {k S : ℕ} (U : RegMachine k S) (n T : ℕ)
    (hT : U.HaltsIn n T) (a : Fin (k + 3) → ℝ) (I : Finset ℕ)
    (hI : ∀ i ∈ I, ((restartStep U n)^[i] a) idxQ = 0) : I.card ≤ T + 1 := by
  by_contra hcard; let s := I.sort (· ≤ ·)
  have hlen : T + 1 < s.length := by simpa [s] using Nat.lt_of_not_ge hcard
  have hsort_mono : ∀ ⦃p q : ℕ⦄ (hp : p < s.length) (hq : q < s.length), p < q → s[p] < s[q] :=
    fun p q hp hq hpq ↦ lt_of_le_of_ne
      ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort I (· ≤ ·))) p q hp hq hpq)
      ((Finset.sort_nodup _ _).getElem_inj_iff.ne.mpr hpq.ne)
  have hs_mem : ∀ p (hp : p < s.length), s[p] ∈ I :=
    fun p hp ↦ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hp)
  have hbudget_step : ∀ p (hp : p < s.length),
      ((p + 1 : ℕ) : ℝ) ≤ ((restartStep U n)^[s[p] + 1] a) idxH := by
    intro p; induction p with
    | zero =>
      intro hp; rw [Function.iterate_succ_apply', restartStep_zero U n (hI _ (hs_mem 0 hp))]
      have := posPart_nonneg (((restartStep U n)^[s[0]] a) idxH)
      simp only [mkState_idxH, zero_add, Nat.cast_one]; linarith
    | succ p ih =>
      intro hp; have hp' : p < s.length := Nat.lt_of_succ_lt hp
      have hmono := restartStep_iterate_idxH_mono U n a (hsort_mono hp' hp (Nat.lt_succ_self p))
      rw [Function.iterate_succ_apply', restartStep_zero U n (hI _ (hs_mem (p + 1) hp)),
        mkState_idxH]
      have h1 : ((p + 1 : ℕ) : ℝ) ≤ ((restartStep U n)^[s[p + 1]] a) idxH := (ih hp').trans hmono
      have := le_posPart (((restartStep U n)^[s[p + 1]] a) idxH); push_cast at h1 ⊢; linarith
  have hT_lt : T < s.length := by omega
  have hstepT : (restartStep U n)^[s[T] + 1] a =
      mkState (((restartStep U n)^[s[T] + 1] a) idxH) (((restartStep U n)^[s[T] + 1] a) idxH)
        (fun ν ↦ (initReg k n ν : ℝ)) 1 := by
    rw [Function.iterate_succ_apply', restartStep_zero U n (hI _ (hs_mem T hT_lt))]; simp
  have hgeT : (T : ℝ) ≤ ((restartStep U n)^[s[T] + 1] a) idxH :=
    (by exact_mod_cast Nat.le_succ T : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ)).trans (hbudget_step T hT_lt)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hsort_mono hT_lt hlen (Nat.lt_succ_self T))
  have hbud := (restartStep_iterate_budget U n T hT hgeT).2.1 d
  rw [← hstepT, ← Function.iterate_add_apply, add_comm d (s[T] + 1), ← hd,
    hI _ (hs_mem (T + 1) hlen)] at hbud; linarith

private lemma restartStep_reaches_zero_of_not_halts {k S : ℕ} {U : RegMachine k S} {n : ℕ}
    (hdiv : ¬ U.HaltsOn n) (h_bar : ℕ) :
    let a₀ := mkState (h_bar : ℝ) (h_bar : ℝ) (fun ν ↦ (initReg k n ν : ℝ)) 1
    ((restartStep U n)^[h_bar + 1] a₀) idxQ = 0 ∧
      ((restartStep U n)^[h_bar + 1] a₀) idxH = (h_bar : ℝ) := by
  dsimp only; let a₀ := mkState (h_bar : ℝ) (h_bar : ℝ) (fun ν ↦ (initReg k n ν : ℝ)) 1
  have htrace := restartStep_trace_aux U n (le_refl (h_bar : ℝ)) fun i _ heq ↦ hdiv ⟨i, heq⟩
  have hnot_fin : (U.step^[h_bar] (initReg k n, 0)).2 ≠ Fin.last S := fun heq ↦ hdiv ⟨h_bar, heq⟩
  let i₀ : Fin S := ⟨(U.step^[h_bar] (initReg k n, 0)).2.val,
    lt_of_le_of_ne (Nat.lt_succ_iff.mp (U.step^[h_bar] (initReg k n, 0)).2.isLt)
      (fun h ↦ hnot_fin (Fin.ext h))⟩
  have hqi : ((restartStep U n)^[h_bar] a₀) idxQ = ((i₀.val + 1 : ℕ) : ℝ) := by
    rw [htrace h_bar le_rfl, mkState_idxQ]
  have hc0 : ((restartStep U n)^[h_bar] a₀) idxC ≤ 0 := by
    rw [htrace h_bar le_rfl, mkState_idxC]; linarith
  rw [Function.iterate_succ_apply', restartStep_instr_le_zero U n hqi hc0, mkState_idxQ,
    mkState_idxH, htrace h_bar le_rfl, mkState_idxH]; exact ⟨rfl, rfl⟩

/-- When `U` does not halt on `n`, the restarting machine `M` starting from `a_n^* = (0, 0, r_n, 0)`
restarts (`q = 0`) infinitely often. -/
theorem restartStep_restarts_infinite_of_not_halts {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (hdiv : ¬ U.HaltsOn n) :
    ∀ m : ℕ, ∃ i ≥ m, ((restartStep U n)^[i] (initRestartState k n)) idxQ = 0 := by
  have hblock : ∀ j : ℕ, ∃ t : ℕ, j ≤ t ∧
      ((restartStep U n)^[t] (initRestartState k n)) idxQ = 0 ∧
      ((restartStep U n)^[t] (initRestartState k n)) idxH = (j : ℝ) := by
    intro j; induction j with
    | zero => exact ⟨0, le_rfl, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨t, hjt, hqt, hht⟩ := ih
      have hnext : (restartStep U n)^[t + 1] (initRestartState k n) =
          mkState ((j + 1 : ℕ) : ℝ) ((j + 1 : ℕ) : ℝ) (fun ν ↦ (initReg k n ν : ℝ)) 1 := by
        rw [Function.iterate_succ_apply', restartStep_zero U n hqt, hht,
          posPart_of_nonneg (Nat.cast_nonneg j)]; push_cast; rfl
      obtain ⟨hq_end, hh_end⟩ := restartStep_reaches_zero_of_not_halts hdiv (j + 1)
      refine ⟨t + 1 + (j + 2), by omega, ?_, ?_⟩
      all_goals rwa [add_comm (t + 1) (j + 2), Function.iterate_add_apply, hnext]
  intro m; obtain ⟨t, hmt, hqt, _⟩ := hblock m; exact ⟨t, hmt, hqt⟩

/-- **Discrete restart characterization**: `U` halts on `n` iff the restarting machine `M`
starting from `a_n^* = (0, 0, r_n, 0)` restarts only finitely often. -/
theorem haltsOn_iff_finite_restarts {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    U.HaltsOn n ↔ {i : ℕ | ((restartStep U n)^[i] (initRestartState k n)) idxQ = 0}.Finite := by
  constructor
  · rintro ⟨T, hT⟩; by_contra hinf
    have hInf : {i : ℕ | ((restartStep U n)^[i] (initRestartState k n)) idxQ = 0}.Infinite := hinf
    obtain ⟨I, hIsub, hIcard⟩ := hInf.exists_subset_card_eq (T + 2)
    have := restartStep_restarts_card_le U n T hT (initRestartState k n) I fun _ hi ↦ hIsub hi
    omega
  · intro hfin; by_contra hdiv; obtain ⟨N, _, hN⟩ := hfin.bddAbove.exists_ge 0
    obtain ⟨i, hi, hq⟩ := restartStep_restarts_infinite_of_not_halts U n hdiv (N + 1)
    have := hN i hq; omega

end RegularAndRestart
end RestartMachine

/-! ### 4. Real Extension `H`, Robustness Lemma, and Local Lipschitz Continuity -/

section RealExtension
/-- Continuous branch map for an active instruction `instr : RegInstr k S` on real state `a`. -/
noncomputable def branchInstrMap {k S : ℕ} (instr : RegInstr k S)
    (a : Fin (k + 3) → ℝ) : Fin (k + 3) → ℝ :=
  let ζ := zeroTest (a idxC)
  match instr with
  | .inc ν q' =>
    mkState (a idxH) (a idxC - 1)
      (fun μ ↦ a (idxR μ) + if μ = ν then 1 - ζ else 0) ((1 - ζ) * ((q'.val + 1 : ℕ) : ℝ))
  | .dec ν q0 qpos =>
    let ζν := zeroTest (a (idxR ν))
    mkState (a idxH) (a idxC - 1)
      (fun μ ↦ a (idxR μ) - if μ = ν then (1 - ζ) * (1 - ζν) else 0)
      ((1 - ζ) * (ζν * ((q0.val + 1 : ℕ) : ℝ) + (1 - ζν) * ((qpos.val + 1 : ℕ) : ℝ)))

lemma branchInstrMap_def {k S : ℕ} (instr : RegInstr k S) (a : Fin (k + 3) → ℝ) :
    branchInstrMap instr a = match instr with
      | .inc ν q' => mkState (a idxH) (a idxC - 1)
          (fun μ ↦ a (idxR μ) + if μ = ν then 1 - zeroTest (a idxC) else 0)
          ((1 - zeroTest (a idxC)) * ((q'.val + 1 : ℕ) : ℝ))
      | .dec ν q0 qpos => mkState (a idxH) (a idxC - 1) (fun μ ↦ a (idxR μ) -
            if μ = ν then (1 - zeroTest (a idxC)) * (1 - zeroTest (a (idxR ν))) else 0)
          ((1 - zeroTest (a idxC)) * (zeroTest (a (idxR ν)) * ((q0.val + 1 : ℕ) : ℝ) +
            (1 - zeroTest (a (idxR ν))) * ((qpos.val + 1 : ℕ) : ℝ))) := rfl
/-- Branch map `M_i : (Fin (k + 3) → ℝ) → (Fin (k + 3) → ℝ)` for label `i : Fin (S + 2)`. -/
noncomputable def branchMap {k S : ℕ} (U : RegMachine k S) (n : ℕ) (i : Fin (S + 2))
    (a : Fin (k + 3) → ℝ) : Fin (k + 3) → ℝ :=
  if h0 : i.val = 0 then
    mkState (posPart (a idxH) + 1) (posPart (a idxH) + 1) (fun ν ↦ (initReg k n ν : ℝ)) 1
  else if hle : i.val ≤ S then branchInstrMap (U.prog ⟨i.val - 1, by omega⟩) a
  else mkState (a idxH) (a idxC) (fun μ ↦ a (idxR μ)) ((S + 1 : ℕ) : ℝ)
lemma branchMap_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) (i : Fin (S + 2))
    (a : Fin (k + 3) → ℝ) : branchMap U n i a = if h0 : i.val = 0 then
      mkState (posPart (a idxH) + 1) (posPart (a idxH) + 1) (fun ν ↦ (initReg k n ν : ℝ)) 1
    else if hle : i.val ≤ S then branchInstrMap (U.prog ⟨i.val - 1, by omega⟩) a
    else mkState (a idxH) (a idxC) (fun μ ↦ a (idxR μ)) ((S + 1 : ℕ) : ℝ) := rfl
lemma branchMap_zero {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    branchMap U n 0 a =
      mkState (posPart (a idxH) + 1) (posPart (a idxH) + 1) (fun ν ↦ (initReg k n ν : ℝ)) 1 := by
  unfold branchMap; simp
lemma branchMap_last {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    branchMap U n (Fin.last (S + 1)) a =
      mkState (a idxH) (a idxC) (fun μ ↦ a (idxR μ)) ((S + 1 : ℕ) : ℝ) := by
  unfold branchMap; rw [dite_eq_right (by simp), dite_eq_right (by simp)]
private lemma branchMap_succ {k S : ℕ} (U : RegMachine k S) (n : ℕ) (i₀ : Fin S)
    (a : Fin (k + 3) → ℝ) :
    branchMap U n ⟨i₀.val + 1, by omega⟩ a = branchInstrMap (U.prog i₀) a := by
  unfold branchMap; rw [dite_eq_right (by simp), dite_eq_left (by exact i₀.isLt)]; congr 2
lemma branchMap_instr_inc {k S : ℕ} (U : RegMachine k S) (n : ℕ) (i₀ : Fin S)
    {ν : Fin k} {q' : Fin (S + 1)} (hprog : U.prog i₀ = .inc ν q') (a : Fin (k + 3) → ℝ) :
    branchMap U n ⟨i₀.val + 1, by omega⟩ a = mkState (a idxH) (a idxC - 1)
      (fun μ ↦ a (idxR μ) + if μ = ν then 1 - zeroTest (a idxC) else 0)
      ((1 - zeroTest (a idxC)) * ((q'.val + 1 : ℕ) : ℝ)) := by rw [branchMap_succ, hprog]; rfl
lemma branchMap_instr_dec {k S : ℕ} (U : RegMachine k S) (n : ℕ) (i₀ : Fin S)
    {ν : Fin k} {q0 qpos : Fin (S + 1)} (hprog : U.prog i₀ = .dec ν q0 qpos)
    (a : Fin (k + 3) → ℝ) : branchMap U n ⟨i₀.val + 1, by omega⟩ a = mkState (a idxH) (a idxC - 1)
      (fun μ ↦ a (idxR μ) -
        if μ = ν then (1 - zeroTest (a idxC)) * (1 - zeroTest (a (idxR ν))) else 0)
      ((1 - zeroTest (a idxC)) * (zeroTest (a (idxR ν)) * ((q0.val + 1 : ℕ) : ℝ) +
        (1 - zeroTest (a (idxR ν))) * ((qpos.val + 1 : ℕ) : ℝ))) := by
  rw [branchMap_succ, hprog]; rfl
@[simp] lemma branchMap_idxH_of_pos {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {i : Fin (S + 2)} (hi : 0 < i.val) (a : Fin (k + 3) → ℝ) :
    branchMap U n i a idxH = a idxH := by
  unfold branchMap; rw [dite_eq_right (Nat.ne_of_gt hi)]
  split_ifs
  · cases U.prog ⟨i.val - 1, by omega⟩ <;> simp [branchInstrMap]
  · simp
/-- Real extension `H : (Fin (k + 3) → ℝ) → (Fin (k + 3) → ℝ)` of the restarting machine `M`. -/
noncomputable def realStepH {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    Fin (k + 3) → ℝ :=
  branchMap U n (Fin.last (S + 1)) a + ∑ i : Fin (S + 1),
    bump (a idxQ - (i.val : ℝ)) •
      (branchMap U n (Fin.castSucc i) a - branchMap U n (Fin.last (S + 1)) a)
lemma realStepH_def {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    realStepH U n a = branchMap U n (Fin.last (S + 1)) a + ∑ i : Fin (S + 1),
      bump (a idxQ - (i.val : ℝ)) •
        (branchMap U n (Fin.castSucc i) a - branchMap U n (Fin.last (S + 1)) a) := rfl

/-- **Budget never decreases**: exact formula for the `h`-component of `H(a)`. -/
theorem realStepH_idxH {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    realStepH U n a idxH = a idxH + bump (a idxQ) * (1 + posPart (-a idxH)) := by
  rw [realStepH_def]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [branchMap_last, mkState_idxH]; refine congrArg (a idxH + ·) ?_; rw [Fin.sum_univ_succ]
  have hzero : bump (a idxQ - ((0 : Fin (S + 1)).val : ℝ)) *
      (branchMap U n (Fin.castSucc 0) a idxH - a idxH) =
      bump (a idxQ) * (1 + posPart (-a idxH)) := by
    rw [show Fin.castSucc (0 : Fin (S + 1)) = (0 : Fin (S + 2)) from Fin.ext rfl, branchMap_zero,
      mkState_idxH]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero]; rw [← posPart_sub_self (a idxH)]; ring
  have hrest : (∑ x : Fin S, bump (a idxQ - ((x.succ : Fin (S + 1)).val : ℝ)) *
      (branchMap U n (Fin.castSucc x.succ) a idxH - a idxH)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [branchMap_idxH_of_pos U n (by simp)]; ring
  rw [hzero, hrest, add_zero]

/-- Monotonicity of the budget coordinate under `realStepH`. -/
theorem le_realStepH_idxH {k S : ℕ} (U : RegMachine k S) (n : ℕ) (a : Fin (k + 3) → ℝ) :
    a idxH ≤ realStepH U n a idxH := by
  rw [realStepH_idxH]
  have h1 : 0 ≤ bump (a idxQ) * (1 + posPart (-a idxH)) :=
    mul_nonneg (bump_nonneg _) (by linarith [posPart_nonneg (-a idxH)])
  linarith

private lemma bump_sub_nat_eq_zero_of_abs_sub_le {q : ℝ} {j i : ℕ} (hne : i ≠ j)
    (hq : |q - (j : ℝ)| ≤ 1 / 8) : bump (q - (i : ℝ)) = 0 := by
  refine bump_eq_zero_of_le_abs ?_
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      rw [abs_of_nonneg (by linarith)]; linarith
    · exact False.elim (hne rfl)
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      rw [abs_of_nonpos (by linarith)]; linarith
  have htri : |(j : ℝ) - (i : ℝ)| ≤ |q - j| + |q - i| := by
    calc |(j : ℝ) - i| = |(j - q) + (q - i)| := by ring_nf
      _ ≤ |j - q| + |q - i| := abs_add_le _ _
      _ = |q - j| + |q - i| := by rw [abs_sub_comm]
  linarith

private lemma realStepH_eq_branchMap_of_abs_sub_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} (j : Fin (S + 1)) (hq : |a idxQ - (j.val : ℝ)| ≤ 1 / 8) :
    realStepH U n a = branchMap U n (Fin.castSucc j) a := by
  rw [realStepH_def]
  have hsum : (∑ i : Fin (S + 1), bump (a idxQ - (i.val : ℝ)) •
      (branchMap U n (Fin.castSucc i) a - branchMap U n (Fin.last (S + 1)) a)) =
      branchMap U n (Fin.castSucc j) a - branchMap U n (Fin.last (S + 1)) a := by
    rw [Finset.sum_eq_single j]
    · rw [bump_eq_one_of_abs_le hq, one_smul]
    · intro i _ hij; rw [bump_sub_nat_eq_zero_of_abs_sub_le (fun h ↦ hij (Fin.ext h)) hq, zero_smul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hsum, add_sub_cancel]

/-- **Restarts are clean**: when `|a idxQ| ≤ 1/8`, `H(a) = M₀(a)`. -/
theorem realStepH_eq_branchZero_of_abs_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a : Fin (k + 3) → ℝ} (hq : |a idxQ| ≤ 1 / 8) : realStepH U n a = branchMap U n 0 a :=
  realStepH_eq_branchMap_of_abs_sub_le U n 0 (by simpa using hq)

/-- `M₀` is `1`-Lipschitz on `Fin (k + 3) → ℝ` with respect to the sup norm. -/
theorem lipschitzWith_branchZero {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    LipschitzWith 1 (branchMap U n 0) := by
  refine LipschitzWith.mk_one fun a b ↦ (dist_pi_le_iff dist_nonneg).mpr ?_
  have hl : |posPart (a idxH) - posPart (b idxH)| ≤ dist a b := by
    have h := lipschitzWith_posPart.dist_le_mul (a idxH) (b idxH)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans (dist_le_pi_dist a b idxH)
  refine forall_state_idx (by simpa [branchMap_zero, Real.dist_eq] using hl)
    (by simpa [branchMap_zero, Real.dist_eq] using hl)
    (fun _ ↦ by simp only [branchMap_zero, mkState_idxR, dist_self, dist_nonneg])
    (by simp only [branchMap_zero, mkState_idxQ, dist_self, dist_nonneg])

private lemma lipschitzWith_one_branchLast {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    LipschitzWith 1 (branchMap U n (Fin.last (S + 1))) :=
  LipschitzWith.mk_one fun a b ↦ (dist_pi_le_iff dist_nonneg).mpr (forall_state_idx
    (by simp only [branchMap_last, mkState_idxH]; exact dist_le_pi_dist a b idxH)
    (by simp only [branchMap_last, mkState_idxC]; exact dist_le_pi_dist a b idxC)
    (fun ν ↦ by simp only [branchMap_last, mkState_idxR]; exact dist_le_pi_dist a b (idxR ν))
    (by simp only [branchMap_last, mkState_idxQ, dist_self, dist_nonneg]))

private lemma lipschitzWith_one_shiftMap {k : ℕ} (δ : Fin k → ℝ) (q_next : ℝ) :
    LipschitzWith 1 (fun a : Fin (k + 3) → ℝ ↦
      mkState (a idxH) (a idxC - 1) (fun μ ↦ a (idxR μ) + δ μ) q_next) :=
  LipschitzWith.mk_one fun a b ↦ (dist_pi_le_iff dist_nonneg).mpr (forall_state_idx
    (by simp only [mkState_idxH]; exact dist_le_pi_dist a b idxH)
    (by simp only [mkState_idxC, dist_sub_eq_dist_add_right, sub_add_cancel]
        exact dist_le_pi_dist a b idxC)
    (fun ν ↦ by simp only [mkState_idxR, dist_add_right]; exact dist_le_pi_dist a b (idxR ν))
    (by simp only [mkState_idxQ, dist_self, dist_nonneg]))

private lemma branchInstrMap_of_zeroTest_one {k S : ℕ} (instr : RegInstr k S)
    {a : Fin (k + 3) → ℝ} (hζ : zeroTest (a idxC) = 1) :
    branchInstrMap instr a = mkState (a idxH) (a idxC - 1) (fun μ ↦ a (idxR μ)) 0 := by
  cases instr <;> simp [branchInstrMap, hζ]

/-- **Exactness near regular states**: for every regular state `a^*`, there is a `1`-Lipschitz map
`F` with `F(a^*) = M(a^*)` and `H(a) = F(a)` on the closed sup-norm ball `‖a - a^*‖ ≤ 1/8`. -/
theorem exists_lipschitzWith_one_near_isRegular {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a_star : Fin (k + 3) → ℝ} (ha : IsRegular k S a_star) :
    ∃ F : (Fin (k + 3) → ℝ) → (Fin (k + 3) → ℝ),
      LipschitzWith 1 F ∧ F a_star = restartStep U n a_star ∧
        ∀ a : Fin (k + 3) → ℝ, ‖a - a_star‖ ≤ 1 / 8 → realStepH U n a = F a := by
  obtain ⟨⟨q, hq⟩, hr, hc⟩ := ha
  rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
  · refine ⟨branchMap U n 0, lipschitzWith_branchZero U n, ?_, fun a ha_ball ↦ ?_⟩
    · have hq' : a_star idxQ = 0 := by rw [hq, hq0]; simp
      rw [branchMap_zero, restartStep_zero U n hq']
    · have hcoord : ‖(a - a_star) idxQ‖ ≤ ‖a - a_star‖ := norm_le_pi_norm (a - a_star) idxQ
      have h0 : a_star idxQ = 0 := by rw [hq, hq0]; simp
      simp only [Pi.sub_apply, Real.norm_eq_abs, h0, sub_zero] at hcoord
      exact realStepH_eq_branchZero_of_abs_le U n (hcoord.trans ha_ball)
  · by_cases hqS : q.val ≤ S
    · let i₀ : Fin S := ⟨q.val - 1, by omega⟩
      have hqi : a_star idxQ = ((i₀.val + 1 : ℕ) : ℝ) := by
        rw [hq]; exact congrArg Nat.cast (show q.val = i₀.val + 1 by dsimp [i₀]; omega)
      let r_step := restartStep U n a_star
      let δ : Fin k → ℝ := fun μ ↦ r_step (idxR μ) - a_star (idxR μ)
      let F : (Fin (k + 3) → ℝ) → (Fin (k + 3) → ℝ) :=
        fun a ↦ mkState (a idxH) (a idxC - 1) (fun μ ↦ a (idxR μ) + δ μ) (r_step idxQ)
      refine ⟨F, lipschitzWith_one_shiftMap δ (r_step idxQ), ?_, fun a ha_ball ↦ ?_⟩
      · have hr_hc : r_step idxH = a_star idxH ∧ r_step idxC = a_star idxC - 1 := by
          rcases le_or_gt (a_star idxC) 0 with hc0 | hc1
          · simp [r_step, restartStep_instr_le_zero U n hqi hc0]
          · cases hprog : U.prog i₀ with
            | inc ν q' => simp [r_step, restartStep_instr_inc U n hqi hc1 hprog]
            | dec ν q0 qpos =>
              by_cases hν : a_star (idxR ν) = 0
              · simp [r_step, restartStep_instr_dec_zero U n hqi hc1 hprog hν]
              · simp [r_step, restartStep_instr_dec_pos U n hqi hc1 hprog hν]
        change F a_star = r_step
        exact state_ext (by simp [F, hr_hc.1]) (by simp [F, hr_hc.2])
          (fun μ ↦ by simp [F, δ]) (by simp [F])
      · have hball : ∀ idx : Fin (k + 3), |a idx - a_star idx| ≤ 1 / 8 := fun idx ↦ by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (a - a_star) idx).trans ha_ball
        have hq_close : |a idxQ - ((⟨i₀.val + 1, by omega⟩ : Fin (S + 1)).val : ℝ)| ≤ 1 / 8 := by
          simpa [← hqi] using hball idxQ
        rw [realStepH_eq_branchMap_of_abs_sub_le U n ⟨i₀.val + 1, by omega⟩ hq_close]
        change branchMap U n ⟨i₀.val + 1, by omega⟩ a = F a
        have hc_band : 1 ≤ a_star idxQ ∧ a_star idxQ ≤ (S : ℝ) := by
          rw [hqi]; exact ⟨by exact_mod_cast (by omega : 1 ≤ i₀.val + 1),
            by exact_mod_cast (by omega : i₀.val + 1 ≤ S)⟩
        rcases hc hc_band with hc0 | hc1
        · have hζ : zeroTest (a idxC) = 1 :=
            zeroTest_eq_one_of_le (by linarith [(abs_le.mp (hball idxC)).2])
          have hr_step := restartStep_instr_le_zero U n hqi hc0
          rw [branchMap_succ, branchInstrMap_of_zeroTest_one (U.prog i₀) hζ]
          exact state_ext (by simp [F]) (by simp [F])
            (fun μ ↦ by simp [F, δ, r_step, hr_step]) (by simp [F, r_step, hr_step])
        · have hcpos : 0 < a_star idxC := lt_of_lt_of_le zero_lt_one hc1
          have hζ : zeroTest (a idxC) = 0 :=
            zeroTest_eq_zero_of_ge (by linarith [(abs_le.mp (hball idxC)).1])
          cases hprog : U.prog i₀ with
          | inc ν q' =>
            rw [branchMap_instr_inc U n i₀ hprog]
            have hr_step := restartStep_instr_inc U n hqi hcpos hprog
            refine state_ext (by simp [F]) (by simp [F]) (fun μ ↦ ?_)
              (by simp [F, r_step, hr_step, hζ])
            dsimp only [F, δ, r_step]; rw [hr_step]; simp only [mkState_idxR, hζ, sub_zero]
            by_cases hμ : μ = ν <;> simp [hμ]
          | dec ν q0 qpos =>
            rw [branchMap_instr_dec U n i₀ hprog]; obtain ⟨rν, hrν⟩ := hr ν
            rcases Nat.eq_zero_or_pos rν with hr0 | hrpos
            · have haν0 : a_star (idxR ν) = 0 := by rw [hrν, hr0]; simp
              have hζν : zeroTest (a (idxR ν)) = 1 :=
                zeroTest_eq_one_of_le (by linarith [(abs_le.mp (hball (idxR ν))).2])
              have hr_step := restartStep_instr_dec_zero U n hqi hcpos hprog haν0
              exact state_ext (by simp [F]) (by simp [F])
                (fun μ ↦ by simp [F, δ, r_step, hr_step, hζ, hζν])
                (by simp [F, r_step, hr_step, hζ, hζν])
            · have haνpos : a_star (idxR ν) ≠ 0 := by rw [hrν]; exact_mod_cast hrpos.ne'
              have h1r : (1 : ℝ) ≤ a_star (idxR ν) := by rw [hrν]; exact_mod_cast hrpos
              have hζν : zeroTest (a (idxR ν)) = 0 :=
                zeroTest_eq_zero_of_ge (by linarith [(abs_le.mp (hball (idxR ν))).1])
              have hr_step := restartStep_instr_dec_pos U n hqi hcpos hprog haνpos
              refine state_ext (by simp [F]) (by simp [F]) (fun μ ↦ ?_)
                (by simp [F, r_step, hr_step, hζ, hζν])
              dsimp only [F, δ, r_step]; rw [hr_step]
              simp only [mkState_idxR, hζ, hζν, sub_zero, mul_one]
              by_cases hμ : μ = ν
              · simp [hμ]; ring
              · simp [hμ]
    · have hql : a_star idxQ = ((S + 1 : ℕ) : ℝ) := by
        have := q.isLt; rw [hq, show q.val = S + 1 by omega]
      refine ⟨branchMap U n (Fin.last (S + 1)), lipschitzWith_one_branchLast U n,
        by rw [branchMap_last, restartStep_halt U n hql, ← hql, mkState_self], fun a ha_ball ↦ ?_⟩
      have hq_ball : |a idxQ - ((S + 1 : ℕ) : ℝ)| ≤ 1 / 8 := by
        simpa [Real.norm_eq_abs, hql] using (norm_le_pi_norm (a - a_star) idxQ).trans ha_ball
      rw [realStepH_def]
      have hsum : (∑ i : Fin (S + 1), bump (a idxQ - (i.val : ℝ)) •
          (branchMap U n (Fin.castSucc i) a - branchMap U n (Fin.last (S + 1)) a)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [bump_sub_nat_eq_zero_of_abs_sub_le (by omega) hq_ball, zero_smul]
      rw [hsum, add_zero]

/-- On every regular state `a^*`, the real extension `H` agrees with `restartStep`. -/
theorem realStepH_eq_restartStep_of_isRegular {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    {a_star : Fin (k + 3) → ℝ} (ha : IsRegular k S a_star) :
    realStepH U n a_star = restartStep U n a_star := by
  obtain ⟨F, _, hFa, hFeq⟩ := exists_lipschitzWith_one_near_isRegular U n ha
  rw [hFeq a_star (by simp), hFa]

private lemma locallyLipschitz_pi {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ∀ j : Fin m, LocallyLipschitz (fun a ↦ f a j)) : LocallyLipschitz f := by
  intro a; choose K t ht hK using fun j ↦ hf j a
  refine ⟨Finset.univ.sup K, ⋂ j, t j, Filter.iInter_mem.mpr ht, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [dist_pi_le_iff (mul_nonneg (Finset.univ.sup K).coe_nonneg dist_nonneg)]; intro j
  calc dist (f x j) (f y j)
      ≤ (K j : ℝ) * dist x y := (lipschitzOnWith_iff_dist_le_mul.mp (hK j))
        x ((Set.mem_iInter.mp hx) j) y ((Set.mem_iInter.mp hy) j)
    _ ≤ ((Finset.univ.sup K : ℝ≥0) : ℝ) * dist x y := by
        gcongr; exact Finset.le_sup (Finset.mem_univ j)

private lemma locallyLipschitz_mul_real {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz fun x ↦ f x * g x := by
  intro x; obtain ⟨Kf, tf, htf, hLf⟩ := hf x; obtain ⟨Kg, tg, htg, hLg⟩ := hg x
  obtain ⟨r, hr0, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem htf htg)
  let Mf : ℝ≥0 := ⟨|f x| + (Kf : ℝ) * r, by positivity⟩
  let Mg : ℝ≥0 := ⟨|g x| + (Kg : ℝ) * r, by positivity⟩
  refine ⟨Mf * Kg + Mg * Kf, Metric.ball x r, Metric.ball_mem_nhds x hr0, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro y hy z hz
  have hy' := hr_sub hy; have hz' := hr_sub hz; have hx' := hr_sub (Metric.mem_ball_self hr0)
  have hdf : |f y - f z| ≤ (Kf : ℝ) * dist y z := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLf) y hy'.1 z hz'.1
  have hdg : |g y - g z| ≤ (Kg : ℝ) * dist y z := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLg) y hy'.2 z hz'.2
  have hfy : |f y| ≤ (Mf : ℝ) := by
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLf) y hy'.1 x hx'.1
    have h2 : (Kf : ℝ) * dist y x ≤ (Kf : ℝ) * r := by gcongr; exact (Metric.mem_ball.mp hy).le
    rw [Real.dist_eq] at h1; have := abs_sub_abs_le_abs_sub (f y) (f x)
    change |f y| ≤ |f x| + (Kf : ℝ) * r; linarith
  have hgz : |g z| ≤ (Mg : ℝ) := by
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLg) z hz'.2 x hx'.2
    have h2 : (Kg : ℝ) * dist z x ≤ (Kg : ℝ) * r := by gcongr; exact (Metric.mem_ball.mp hz).le
    rw [Real.dist_eq] at h1; have := abs_sub_abs_le_abs_sub (g z) (g x)
    change |g z| ≤ |g x| + (Kg : ℝ) * r; linarith
  calc dist (f y * g y) (f z * g z)
      = |f y * (g y - g z) + (f y - f z) * g z| := by rw [Real.dist_eq]; ring_nf
    _ ≤ |f y| * |g y - g z| + |f y - f z| * |g z| := by grw [abs_add_le, abs_mul, abs_mul]
    _ ≤ (Mf : ℝ) * ((Kg : ℝ) * dist y z) + ((Kf : ℝ) * dist y z) * (Mg : ℝ) := by gcongr
    _ = ((Mf * Kg + Mg * Kf : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

private lemma locallyLipschitz_sum {α ι : Type*} [PseudoEMetricSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, LocallyLipschitz (g i)) :
    LocallyLipschitz (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (0 : ℝ)
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma locallyLipschitz_coord {k : ℕ} (idx : Fin (k + 3)) :
    LocallyLipschitz (fun a : Fin (k + 3) → ℝ ↦ a idx) :=
  (LipschitzWith.mk_one fun x y ↦ dist_le_pi_dist x y idx).locallyLipschitz

private lemma locallyLipschitz_branchInstrMap {k S : ℕ} (instr : RegInstr k S)
    (j : Fin (k + 3)) : LocallyLipschitz (fun a ↦ branchInstrMap instr a j) := by
  have hζ := locallyLipschitz_zeroTest.comp (locallyLipschitz_coord (k := k) idxC)
  cases instr with
  | inc ν q' =>
    revert j; refine forall_state_idx
      (by simpa [branchInstrMap] using locallyLipschitz_coord idxH)
      (by simpa [branchInstrMap] using (locallyLipschitz_coord idxC).sub (LocallyLipschitz.const 1))
      (fun μ ↦ by
        simp only [branchInstrMap, mkState_idxR]; by_cases hμ : μ = ν
        · simp only [hμ, ↓reduceIte]
          exact (locallyLipschitz_coord (idxR ν)).add ((LocallyLipschitz.const 1).sub hζ)
        · simp only [hμ, ↓reduceIte, add_zero]; exact locallyLipschitz_coord (idxR μ))
      (by simp only [branchInstrMap, mkState_idxQ, Nat.cast_add, Nat.cast_one]
          exact locallyLipschitz_mul_real
            ((LocallyLipschitz.const 1).sub hζ) (LocallyLipschitz.const _))
  | dec ν q0 qpos =>
    have hζν := locallyLipschitz_zeroTest.comp (locallyLipschitz_coord (k := k) (idxR ν))
    revert j; refine forall_state_idx
      (by simpa [branchInstrMap] using locallyLipschitz_coord idxH)
      (by simpa [branchInstrMap] using (locallyLipschitz_coord idxC).sub (LocallyLipschitz.const 1))
      (fun μ ↦ by
        simp only [branchInstrMap, mkState_idxR]; by_cases hμ : μ = ν
        · simp only [hμ, ↓reduceIte]; exact (locallyLipschitz_coord (idxR ν)).sub
            (locallyLipschitz_mul_real ((LocallyLipschitz.const 1).sub hζ)
              ((LocallyLipschitz.const 1).sub hζν))
        · simp only [hμ, ↓reduceIte, sub_zero]; exact locallyLipschitz_coord (idxR μ))
      (by simp only [branchInstrMap, mkState_idxQ, Nat.cast_add, Nat.cast_one]
          exact locallyLipschitz_mul_real ((LocallyLipschitz.const 1).sub hζ)
            ((locallyLipschitz_mul_real hζν (LocallyLipschitz.const _)).add
              (locallyLipschitz_mul_real ((LocallyLipschitz.const 1).sub hζν)
                (LocallyLipschitz.const _))))

private lemma locallyLipschitz_branchMap {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (i : Fin (S + 2)) (j : Fin (k + 3)) : LocallyLipschitz (fun a ↦ branchMap U n i a j) := by
  by_cases h0 : i.val = 0
  · obtain rfl : i = 0 := Fin.ext h0
    have hpos := (locallyLipschitz_posPart.comp (locallyLipschitz_coord (k := k) idxH)).add
      (LocallyLipschitz.const (1 : ℝ))
    revert j; refine forall_state_idx
      (by simpa [branchMap_zero] using hpos) (by simpa [branchMap_zero] using hpos)
      (fun ν ↦ by simpa [branchMap_zero] using LocallyLipschitz.const _)
      (by simpa [branchMap_zero] using LocallyLipschitz.const _)
  · by_cases hle : i.val ≤ S
    · simp only [branchMap_def, dite_eq_right h0, dite_eq_left hle]
      exact locallyLipschitz_branchInstrMap (U.prog ⟨i.val - 1, by omega⟩) j
    · obtain rfl : i = Fin.last (S + 1) := Fin.ext (by simp; have := i.isLt; omega)
      revert j; refine forall_state_idx
        (by simpa [branchMap_last] using locallyLipschitz_coord idxH)
        (by simpa [branchMap_last] using locallyLipschitz_coord idxC)
        (fun μ ↦ by simpa [branchMap_last] using locallyLipschitz_coord (idxR μ))
        (by simpa [branchMap_last] using LocallyLipschitz.const _)

/-- The real extension `H` is locally Lipschitz on `Fin (k + 3) → ℝ`. -/
theorem locallyLipschitz_realStepH {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    LocallyLipschitz (realStepH U n) := by
  refine locallyLipschitz_pi fun j ↦ ?_
  simp only [realStepH_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  refine (locallyLipschitz_branchMap U n (Fin.last (S + 1)) j).add
    (locallyLipschitz_sum Finset.univ fun i _ ↦ locallyLipschitz_mul_real
      (locallyLipschitz_bump.comp ((locallyLipschitz_coord (k := k) idxQ).sub
        (LocallyLipschitz.const (i.val : ℝ))))
      ((locallyLipschitz_branchMap U n (Fin.castSucc i) j).sub
        (locallyLipschitz_branchMap U n (Fin.last (S + 1)) j)))

/-- The real extension `H` is continuous on `Fin (k + 3) → ℝ`. -/
theorem continuous_realStepH {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    Continuous (realStepH U n) := (locallyLipschitz_realStepH U n).continuous

end RealExtension

/-! ### 5. Concrete Sanity Witnesses -/

section Witnesses

/-- Minimal 1-register, 1-instruction machine: `DEC(0; 1, 2)` (loops on `0`, halts on `> 0`). -/
def toyMachine : RegMachine 1 1 := ⟨fun _ ↦ .dec 0 0 1⟩

/-- `toyMachine` halts on positive input `1`. -/
theorem toyMachine_haltsOn_one : toyMachine.HaltsOn 1 := ⟨1, by
  rw [RegMachine.HaltsIn, Function.iterate_one,
    show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, RegMachine.step_castSucc]
  simp [toyMachine, initReg]⟩

/-- `toyMachine` diverges on input `0`. -/
theorem toyMachine_not_haltsOn_zero : ¬ toyMachine.HaltsOn 0 := by
  rintro ⟨T, hT⟩
  have hfix : ∀ t : ℕ, toyMachine.step^[t] (initReg 1 0, 0) = (initReg 1 0, 0) := by
    intro t; induction t with | zero => rfl | succ _ ih =>
      rw [Function.iterate_succ_apply', ih, show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl,
        RegMachine.step_castSucc]; simp [toyMachine, initReg]
  rw [RegMachine.HaltsIn, hfix T] at hT; exact Fin.castSucc_ne_last (0 : Fin 1) hT

/-- `realStepH toyMachine 0` advances `initRestartState 1 0` to a distinct state. -/
theorem realStepH_toyMachine_zero_ne :
    realStepH toyMachine 0 (initRestartState 1 0) ≠ initRestartState 1 0 := by
  intro h; have hq := congrFun h idxQ
  rw [realStepH_eq_restartStep_of_isRegular toyMachine 0 (isRegular_initRestartState 1 1 0),
    restartStep_zero toyMachine 0 (by simp)] at hq
  simp at hq

end Witnesses

end Papers.arxiv_2609_22058
