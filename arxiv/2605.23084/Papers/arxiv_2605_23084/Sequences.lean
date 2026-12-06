module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Eric F. Bravo, Florian Luca,
   "Cullen and Woodall numbers in Padovan and Perrin sequences", arXiv:2605.23084v1,
   https://arxiv.org/abs/2605.23084v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cullen, Woodall, Padovan, and Perrin Sequences (`arXiv:2605.23084v1`)

Foundational sequence definitions, monotonicity lemmas, Mathlib `LinearRecurrence` linkage,
companion matrix representation, and fast modular matrix exponentiation for Herbert Batte,
Eric F. Bravo, and Florian Luca, *Cullen and Woodall numbers in Padovan and Perrin sequences*
(`arXiv:2605.23084v1`, 2026-05-21).

## Main declarations

- `Papers.arxiv_2605_23084.cullen`, `Papers.arxiv_2605_23084.woodall`,
  `Papers.arxiv_2605_23084.IsCullen`, `Papers.arxiv_2605_23084.IsWoodall`,
  `Papers.arxiv_2605_23084.IsCullenInt`, `Papers.arxiv_2605_23084.IsWoodallInt`,
  `Papers.arxiv_2605_23084.sq_le_two_pow`.
- `Papers.arxiv_2605_23084.recTriple`, `Papers.arxiv_2605_23084.recSeq`,
  `Papers.arxiv_2605_23084.eq_recSeq_of_recurrence`,
  `Papers.arxiv_2605_23084.padovan`, `Papers.arxiv_2605_23084.perrin`,
  `Papers.arxiv_2605_23084.padovanRecurrence`.
- `Papers.arxiv_2605_23084.padovanMatrix`, `Papers.arxiv_2605_23084.padovanMatrix_pow_mulVec`,
  `Papers.arxiv_2605_23084.mat3MulMod`, `Papers.arxiv_2605_23084.fastMatPowMod`,
  `Papers.arxiv_2605_23084.toZModMatrix`,
  `Papers.arxiv_2605_23084.padovan_zmod_eq_fastMatPowMod`,
  `Papers.arxiv_2605_23084.perrin_zmod_eq_fastMatPowMod`.

## Source correspondence

- `Cullen_and_Woodall_numbers_in_Padovan_and_Perrin_sequences.tex`
  (Abstract, §1, §2.1, §3, §4, Appendix `\label{app1}`): Cullen and Woodall numbers, Padovan
  and Perrin recurrences, $m^2 \le 2^m$ ($m \ge 4$), and modular companion matrix
  exponentiation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23084

/-! ### Cullen and Woodall Numbers -/

/-- The $m$-th Cullen number $C_m = m \cdot 2^m + 1$. -/
@[expose] def cullen (m : ℕ) : ℕ := m * 2 ^ m + 1

/-- Defining formula for `cullen`. -/
theorem cullen_def (m : ℕ) : cullen m = m * 2 ^ m + 1 := rfl

/-- Evaluation lemma for `cullen`. -/
@[simp, grind =]
theorem cullen_eq (m : ℕ) : cullen m = m * 2 ^ m + 1 := rfl

/-- The $m$-th Woodall number $W_m = m \cdot 2^m - 1$. -/
@[expose] def woodall (m : ℕ) : ℕ := m * 2 ^ m - 1

/-- Defining formula for `woodall`. -/
theorem woodall_def (m : ℕ) : woodall m = m * 2 ^ m - 1 := rfl

/-- For $m \ge 1$, $W_m + 1 = m \cdot 2^m$. -/
theorem woodall_add_one {m : ℕ} (hm : 1 ≤ m) : woodall m + 1 = m * 2 ^ m := by
  have h1 : 1 ≤ m * 2 ^ m := Nat.succ_le_of_lt (Nat.mul_pos hm (by positivity))
  rw [woodall_def, Nat.sub_add_cancel h1]

/-- Integer cast of `woodall m` for $m \ge 1$. -/
theorem woodall_cast_int {m : ℕ} (hm : 1 ≤ m) :
    (woodall m : ℤ) = (m : ℤ) * 2 ^ m - 1 := by
  have h1 : 1 ≤ m * 2 ^ m := Nat.succ_le_of_lt (Nat.mul_pos hm (by positivity))
  rw [woodall_def, Nat.cast_sub h1]
  push_cast
  rfl

/-- `cullen` is strictly increasing on $\mathbb{N}$. -/
theorem cullen_strictMono : StrictMono cullen := by
  intro a b hab
  simp only [cullen_def]
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  nlinarith [Nat.one_le_two_pow (n := a)]

/-- `woodall` is strictly increasing on $\{m \in \mathbb{N} \mid 1 \le m\}$. -/
theorem woodall_strictMonoOn : StrictMonoOn woodall {m | 1 ≤ m} := by
  intro a ha b _ hab
  have ha1 : 1 ≤ a * 2 ^ a := Nat.succ_le_of_lt (Nat.mul_pos ha (by positivity))
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  have hlt : a * 2 ^ a < b * 2 ^ b := by
    calc a * 2 ^ a < b * 2 ^ a := Nat.mul_lt_mul_of_pos_right hab (by positivity)
      _ ≤ b * 2 ^ b := Nat.mul_le_mul_left b hpow.le
  rw [woodall_def, woodall_def]
  omega

/-- Predicate asserting that `n : ℕ` is a Cullen number $m \cdot 2^m + 1$ ($m \ge 1$). -/
def IsCullen (n : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ n = cullen m

/-- Unfolding characterization of `IsCullen`. -/
@[simp, grind =]
theorem isCullen_iff (n : ℕ) : IsCullen n ↔ ∃ m : ℕ, 1 ≤ m ∧ n = cullen m := Iff.rfl

/-- Predicate asserting that `n : ℕ` is a Woodall number $m \cdot 2^m - 1$ ($m \ge 1$). -/
def IsWoodall (n : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ n = woodall m

/-- Unfolding characterization of `IsWoodall`. -/
@[simp, grind =]
theorem isWoodall_iff (n : ℕ) : IsWoodall n ↔ ∃ m : ℕ, 1 ≤ m ∧ n = woodall m := Iff.rfl

/-- Predicate asserting that `z : ℤ` is a Cullen number $m \cdot 2^m + 1$ ($m \ge 1$). -/
def IsCullenInt (z : ℤ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ z = (cullen m : ℤ)

/-- Unfolding characterization of `IsCullenInt`. -/
@[simp, grind =]
theorem isCullenInt_iff (z : ℤ) : IsCullenInt z ↔ ∃ m : ℕ, 1 ≤ m ∧ z = (cullen m : ℤ) := Iff.rfl

/-- Predicate asserting that `z : ℤ` is a Woodall number $m \cdot 2^m - 1$ ($m \ge 1$). -/
def IsWoodallInt (z : ℤ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ z = (woodall m : ℤ)

/-- Unfolding characterization of `IsWoodallInt`. -/
@[simp, grind =]
theorem isWoodallInt_iff (z : ℤ) : IsWoodallInt z ↔ ∃ m : ℕ, 1 ≤ m ∧ z = (woodall m : ℤ) := Iff.rfl

/-- $m^2 \le 2^m$ for all integers $m \ge 4$. -/
theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := by gcongr
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := by gcongr
      _ = 2 ^ (k + 1) := by ring

/-! ### Bilateral Padovan and Perrin Sequences -/

/-- Forward shift on triples `(U_n, U_{n+1}, U_{n+2}) ↦ (U_{n+1}, U_{n+2}, U_{n+1} + U_n)`. -/
@[expose] def padovanStep (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (v.2.1, v.2.2, v.1 + v.2.1)

/-- Backward shift on triples
`(U_{n+1}, U_{n+2}, U_{n+3}) ↦ (U_{n+3} - U_{n+1}, U_{n+1}, U_{n+2})`. -/
@[expose] def padovanBack (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (v.2.2 - v.1, v.1, v.2.1)

/-- Defining formula for `padovanStep`. -/
theorem padovanStep_def (v : ℤ × ℤ × ℤ) : padovanStep v = (v.2.1, v.2.2, v.1 + v.2.1) := rfl

/-- Defining formula for `padovanBack`. -/
theorem padovanBack_def (v : ℤ × ℤ × ℤ) : padovanBack v = (v.2.2 - v.1, v.1, v.2.1) := rfl

@[simp]
theorem padovanBack_padovanStep (v : ℤ × ℤ × ℤ) : padovanBack (padovanStep v) = v := by
  rcases v with ⟨a, b, c⟩
  simp [padovanStep, padovanBack]

@[simp]
theorem padovanStep_padovanBack (v : ℤ × ℤ × ℤ) : padovanStep (padovanBack v) = v := by
  rcases v with ⟨a, b, c⟩
  simp [padovanStep, padovanBack]

/-- Bilateral state triple `(U_n, U_{n+1}, U_{n+2})` for a sequence satisfying
$U_{n+3} = U_{n+1} + U_n$ with initial values `init = (U_0, U_1, U_2)`. -/
@[expose] def recTriple (init : ℤ × ℤ × ℤ) : ℤ → ℤ × ℤ × ℤ
  | Int.ofNat k => padovanStep^[k] init
  | Int.negSucc k => padovanBack^[k + 1] init

@[simp]
theorem recTriple_zero (init : ℤ × ℤ × ℤ) : recTriple init 0 = init := rfl

/-- Forward one-step transition for `recTriple`. -/
theorem recTriple_add_one (init : ℤ × ℤ × ℤ) (n : ℤ) :
    recTriple init (n + 1) = padovanStep (recTriple init n) := by
  cases n with
  | ofNat k =>
    change padovanStep^[k + 1] init = padovanStep (padovanStep^[k] init)
    exact Function.iterate_succ_apply' padovanStep k init
  | negSucc k =>
    cases k with
    | zero =>
      change init = padovanStep (padovanBack^[1] init)
      simp
    | succ m =>
      have hsub : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsub]
      change padovanBack^[m + 1] init = padovanStep (padovanBack^[m + 2] init)
      rw [Function.iterate_succ_apply' padovanBack (m + 1) init, padovanStep_padovanBack]

/-- Backward one-step transition for `recTriple`. -/
theorem recTriple_sub_one (init : ℤ × ℤ × ℤ) (n : ℤ) :
    recTriple init (n - 1) = padovanBack (recTriple init n) := by
  have h := congrArg padovanBack (recTriple_add_one init (n - 1))
  simpa [sub_add_cancel] using h.symm

/-- Bilateral recurrence sequence $U_n$ with $U_{n+3} = U_{n+1} + U_n$ and initial triple `init`.
-/
@[expose] def recSeq (init : ℤ × ℤ × ℤ) (n : ℤ) : ℤ := (recTriple init n).1

/-- Defining formula for `recSeq`. -/
theorem recSeq_def (init : ℤ × ℤ × ℤ) (n : ℤ) : recSeq init n = (recTriple init n).1 := rfl

/-- Explicit triple form of `recTriple init n`. -/
theorem recTriple_eq (init : ℤ × ℤ × ℤ) (n : ℤ) :
    recTriple init n = (recSeq init n, recSeq init (n + 1), recSeq init (n + 2)) := by
  have h1 : (recTriple init n).2.1 = recSeq init (n + 1) := by
    rw [recSeq_def, recTriple_add_one]
    rfl
  have h2 : (recTriple init n).2.2 = recSeq init (n + 2) := by
    rw [recSeq_def, show n + 2 = (n + 1) + 1 by ring, recTriple_add_one, recTriple_add_one]
    rfl
  exact Prod.ext rfl (Prod.ext h1 h2)

/-- Fundamental recurrence $U_{n+3} = U_{n+1} + U_n$ for `recSeq`. -/
theorem recSeq_add_three (init : ℤ × ℤ × ℤ) (n : ℤ) :
    recSeq init (n + 3) = recSeq init (n + 1) + recSeq init n := by
  rw [recSeq_def, show n + 3 = (n + 2) + 1 by ring, recTriple_add_one, padovanStep,
    show n + 2 = (n + 1) + 1 by ring, recTriple_add_one, padovanStep, recTriple_add_one,
    padovanStep, recTriple_eq]
  ring

/-- Backward recurrence $U_n = U_{n+3} - U_{n+1}$ for `recSeq`. -/
theorem recSeq_sub (init : ℤ × ℤ × ℤ) (n : ℤ) :
    recSeq init n = recSeq init (n + 3) - recSeq init (n + 1) := by
  linarith [recSeq_add_three init n]

/-- Difference identity $U_{n+5} - U_{n+4} = U_n$ for `recSeq`. -/
theorem recSeq_add_five_sub_add_four (init : ℤ × ℤ × ℤ) (n : ℤ) :
    recSeq init (n + 5) - recSeq init (n + 4) = recSeq init n := by
  have h0 := recSeq_add_three init n
  have h1 := recSeq_add_three init (n + 1)
  have h2 := recSeq_add_three init (n + 2)
  rw [show n + 2 + 3 = n + 5 by ring, show n + 2 + 1 = n + 3 by ring] at h2
  rw [show n + 1 + 3 = n + 4 by ring, show n + 1 + 1 = n + 2 by ring] at h1
  linarith

/-- Any sequence $U : \mathbb{Z} \to \mathbb{Z}$ satisfying $U_{n+3} = U_{n+1} + U_n$ for all
$n \in \mathbb{Z}$ coincides with `recSeq (U 0, U 1, U 2)` everywhere on $\mathbb{Z}$. -/
theorem eq_recSeq_of_recurrence {U : ℤ → ℤ}
    (hU : ∀ n : ℤ, U (n + 3) = U (n + 1) + U n) (n : ℤ) :
    U n = recSeq (U 0, U 1, U 2) n := by
  have htriple : ∀ k : ℕ,
      (U k, U (k + 1), U (k + 2)) = recTriple (U 0, U 1, U 2) k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, recTriple_add_one, ← ih, padovanStep]
      have hm := hU m
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [show (m : ℤ) + 1 + 1 = m + 2 by ring]
      · rw [show (m : ℤ) + 1 + 2 = m + 3 by ring]; linarith
  have hneg : ∀ k : ℕ,
      (U (-(k : ℤ)), U (-(k : ℤ) + 1), U (-(k : ℤ) + 2)) =
        recTriple (U 0, U 1, U 2) (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, neg_add', recTriple_sub_one, ← ih, padovanBack]
      have hm := hU (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 3 = -(m : ℤ) + 2 by ring,
        show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hm
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring,
        show -(m : ℤ) - 1 + 2 = -(m : ℤ) + 1 by ring]
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      dsimp only
      linarith
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact congrArg Prod.fst (htriple n)
  · lift (-n) to ℕ using (by omega) with k hk
    have hnk : n = -(k : ℤ) := by omega
    rw [hnk]
    exact congrArg Prod.fst (hneg k)

/-- A recurrence sequence with zero initial triple vanishes identically on $\mathbb{Z}$. -/
@[simp]
theorem recSeq_zero_init (n : ℤ) : recSeq (0, 0, 0) n = 0 := by
  simpa using (eq_recSeq_of_recurrence (U := fun _ ↦ 0) (fun _ ↦ by ring) n).symm

/-- The bilateral Padovan sequence $\{P_n\}_{n \in \mathbb{Z}}$ with $P_0 = P_1 = P_2 = 1$ and
$P_{n+3} = P_{n+1} + P_n$. -/
@[expose] def padovan (n : ℤ) : ℤ := recSeq (1, 1, 1) n

/-- Defining formula for `padovan`. -/
theorem padovan_def (n : ℤ) : padovan n = recSeq (1, 1, 1) n := rfl

@[simp, grind =] theorem padovan_zero : padovan 0 = 1 := rfl
@[simp, grind =] theorem padovan_one : padovan 1 = 1 := rfl
@[simp, grind =] theorem padovan_two : padovan 2 = 1 := rfl

/-- Forward recurrence $P_{n+3} = P_{n+1} + P_n$. -/
theorem padovan_add_three (n : ℤ) : padovan (n + 3) = padovan (n + 1) + padovan n :=
  recSeq_add_three (1, 1, 1) n

/-- Backward recurrence $P_n = P_{n+3} - P_{n+1}$. -/
theorem padovan_sub (n : ℤ) : padovan n = padovan (n + 3) - padovan (n + 1) := by
  linarith [padovan_add_three n]

/-- The bilateral Perrin sequence $\{R_n\}_{n \in \mathbb{Z}}$ with $R_0 = 3$, $R_1 = 0$,
$R_2 = 2$, and $R_{n+3} = R_{n+1} + R_n$. -/
@[expose] def perrin (n : ℤ) : ℤ := recSeq (3, 0, 2) n

/-- Defining formula for `perrin`. -/
theorem perrin_def (n : ℤ) : perrin n = recSeq (3, 0, 2) n := rfl

@[simp, grind =] theorem perrin_zero : perrin 0 = 3 := rfl
@[simp, grind =] theorem perrin_one : perrin 1 = 0 := rfl
@[simp, grind =] theorem perrin_two : perrin 2 = 2 := rfl

/-- Forward recurrence $R_{n+3} = R_{n+1} + R_n$. -/
theorem perrin_add_three (n : ℤ) : perrin (n + 3) = perrin (n + 1) + perrin n :=
  recSeq_add_three (3, 0, 2) n

/-- Backward recurrence $R_n = R_{n+3} - R_{n+1}$. -/
theorem perrin_sub (n : ℤ) : perrin n = perrin (n + 3) - perrin (n + 1) := by
  linarith [perrin_add_three n]

/-- Every nonnegative-indexed Padovan number satisfies $P_n \ge 1$. -/
theorem padovan_pos_of_nat (n : ℕ) : 1 ≤ padovan n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · rw [show ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 by push_cast; ring, padovan_add_three]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      push_cast at h1
      omega

/-- Every nonnegative-indexed Perrin number satisfies $R_n \ge 0$. -/
theorem perrin_nonneg_of_nat (n : ℕ) : 0 ≤ perrin n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · rw [show ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 by push_cast; ring, perrin_add_three]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      push_cast at h1
      omega

/-- Every Perrin number with $n \ge 2$ satisfies $R_n \ge 1$. -/
theorem perrin_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ perrin n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · omega
    · omega
    · decide
    · rcases k with _ | _ | k
      · decide
      · decide
      · rw [show ((k + 5 : ℕ) : ℤ) = (k + 2 : ℤ) + 3 by push_cast; ring, perrin_add_three]
        have h1 := ih (k + 3) (by omega) (by omega)
        have h0 := ih (k + 2) (by omega) (by omega)
        rw [show ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 2 + 1 by push_cast; ring] at h1
        rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring] at h0
        omega

/-- Strict monotonicity of `padovan` on `n ≥ 4`. -/
theorem padovan_strictMono_from_four {m n : ℕ} (hm : 4 ≤ m) (hmn : m < n) :
    padovan m < padovan n := by
  have hstep : ∀ k : ℕ, 4 ≤ k → padovan k < padovan (k + 1) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have hdiff : padovan (j + 5 : ℕ) - padovan (j + 4 : ℕ) = padovan j := by
      simpa [padovan_def, Nat.cast_add] using recSeq_add_five_sub_add_four (1, 1, 1) j
    have hp := padovan_pos_of_nat j
    rw [show ((j + 4 : ℕ) : ℤ) + 1 = ((j + 5 : ℕ) : ℤ) by push_cast; ring]
    linarith
  have hinc : ∀ d : ℕ, 1 ≤ d → padovan m < padovan (m + d) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact hstep m hm
    | succ d hd ih => exact ih.trans (hstep (m + d) (by omega))
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  exact hinc d (by omega)

/-- Strict monotonicity of `perrin` on `n ≥ 6`. -/
theorem perrin_strictMono_from_six {m n : ℕ} (hm : 6 ≤ m) (hmn : m < n) :
    perrin m < perrin n := by
  have hstep : ∀ k : ℕ, 6 ≤ k → perrin k < perrin (k + 1) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    have hdiff : perrin (j + 7 : ℕ) - perrin (j + 6 : ℕ) = perrin (j + 2 : ℕ) := by
      simpa [perrin_def, Nat.cast_add, add_assoc] using
        recSeq_add_five_sub_add_four (3, 0, 2) (j + 2 : ℕ)
    have hp := perrin_pos_of_two_le (n := j + 2) (by omega)
    rw [show ((j + 6 : ℕ) : ℤ) + 1 = ((j + 7 : ℕ) : ℤ) by push_cast; ring]
    linarith
  have hinc : ∀ d : ℕ, 1 ≤ d → perrin m < perrin (m + d) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact hstep m hm
    | succ d hd ih => exact ih.trans (hstep (m + d) (by omega))
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  exact hinc d (by omega)

/-- For all $n \in \mathbb{N}$, $R_n - 1 \ne 0$. -/
theorem perrin_sub_one_ne_zero_of_nat (n : ℕ) : perrin n - 1 ≠ 0 := by
  have hcases :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hn
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have h6 : perrin (6 : ℕ) = 5 := by decide
    have hlt := perrin_strictMono_from_six (m := 6) (n := n) le_rfl (by omega)
    omega

/-! ### Canonical Mathlib `LinearRecurrence` Bridge -/

/-- Canonical Mathlib `LinearRecurrence ℤ` for $U_{n+3} = U_{n+1} + U_n$. -/
@[expose] def padovanRecurrence : LinearRecurrence ℤ :=
  { order := 3
    coeffs := ![1, 1, 0] }

/-- Defining specification of `padovanRecurrence`. -/
theorem padovanRecurrence_def :
    padovanRecurrence = { order := 3, coeffs := ![1, 1, 0] } := by rfl

/-- Any bilateral sequence `recSeq init` restricts on $\mathbb{N}$ to a solution of
`padovanRecurrence`. -/
theorem isSolution_recSeq_nat (init : ℤ × ℤ × ℤ) :
    padovanRecurrence.IsSolution (fun n : ℕ ↦ recSeq init n) := by
  intro n
  rw [padovanRecurrence_def]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Fin.val_zero, add_zero, one_mul, Fin.val_one, Fin.val_two, zero_mul, Nat.cast_add]
  simpa [Nat.cast_ofNat, add_comm] using recSeq_add_three init n

/-- The Padovan sequence on $\mathbb{N}$ is `padovanRecurrence.mkSol ![1, 1, 1]`. -/
theorem padovan_nat_eq_mkSol (n : ℕ) :
    padovan n = padovanRecurrence.mkSol ![(1 : ℤ), 1, 1] n := by
  have h := padovanRecurrence.eq_mk_of_is_sol_of_eq_init (isSolution_recSeq_nat (1, 1, 1))
    (init := ![(1 : ℤ), 1, 1]) (fun i ↦ by fin_cases i <;> rfl) n
  simpa [padovan_def] using h

/-- The Perrin sequence on $\mathbb{N}$ is `padovanRecurrence.mkSol ![3, 0, 2]`. -/
theorem perrin_nat_eq_mkSol (n : ℕ) :
    perrin n = padovanRecurrence.mkSol ![(3 : ℤ), 0, 2] n := by
  have h := padovanRecurrence.eq_mk_of_is_sol_of_eq_init (isSolution_recSeq_nat (3, 0, 2))
    (init := ![(3 : ℤ), 0, 2]) (fun i ↦ by fin_cases i <;> rfl) n
  simpa [perrin_def] using h

/-! ### Companion Matrix and Fast Modular Exponentiation -/

/-- Companion matrix $M_{\mathrm{pad}} = \begin{pmatrix}0&1&0\\0&0&1\\1&1&0\end{pmatrix}$ for
sequences satisfying $U_{n+3} = U_{n+1} + U_n$. -/
@[expose] def padovanMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Applying `padovanMatrix` to `![a, b, c]` shifts the state triple forward by one step. -/
theorem padovanMatrix_mulVec_triple (a b c : ℤ) :
    padovanMatrix.mulVec ![a, b, c] = ![b, c, a + b] := by
  ext i
  fin_cases i <;> simp [padovanMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Companion matrix powers advance `recSeq` from `0` by `n` steps. -/
theorem padovanMatrix_pow_mulVec (init : ℤ × ℤ × ℤ) (n : ℕ) :
    (padovanMatrix ^ n).mulVec ![init.1, init.2.1, init.2.2] =
      ![recSeq init n, recSeq init (n + 1), recSeq init (n + 2)] := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    ext i
    fin_cases i
    · rfl
    · simp only [Nat.cast_zero, zero_add, recSeq_def]
      rw [show (1 : ℤ) = 0 + 1 by ring, recTriple_add_one]
      rfl
    · simp only [Nat.cast_zero, zero_add, recSeq_def]
      rw [show (2 : ℤ) = 1 + 1 by ring, recTriple_add_one,
        show (1 : ℤ) = 0 + 1 by ring, recTriple_add_one]
      rfl
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, padovanMatrix_mulVec_triple]
    have h0 : recSeq init (k + 3 : ℤ) = recSeq init (k + 1) + recSeq init k :=
      recSeq_add_three init k
    ext i
    fin_cases i
    · simp [Nat.cast_succ]
    · simp [Nat.cast_succ, add_assoc]
    · simp [Nat.cast_succ, add_assoc]
      linarith

/-- Companion matrix powers advance `recSeq` from any bilateral offset `j : ℤ` by `n : ℕ`. -/
theorem padovanMatrix_pow_mulVec_shift (init : ℤ × ℤ × ℤ) (j : ℤ) (n : ℕ) :
    (padovanMatrix ^ n).mulVec ![recSeq init j, recSeq init (j + 1), recSeq init (j + 2)] =
      ![recSeq init (j + n), recSeq init (j + n + 1), recSeq init (j + n + 2)] := by
  let V : ℤ → ℤ := fun k ↦ recSeq init (j + k)
  have hV : ∀ k : ℤ, V (k + 3) = V (k + 1) + V k := fun k ↦ by
    dsimp [V]
    rw [show j + (k + 3) = (j + k) + 3 by ring, show j + (k + 1) = (j + k) + 1 by ring]
    exact recSeq_add_three init (j + k)
  have hVeq : ∀ k : ℤ, V k = recSeq (V 0, V 1, V 2) k := eq_recSeq_of_recurrence hV
  have hinit : (V 0, V 1, V 2) = (recSeq init j, recSeq init (j + 1), recSeq init (j + 2)) := by
    simp [V]
  have h := padovanMatrix_pow_mulVec (V 0, V 1, V 2) n
  rw [hinit] at h
  rw [h]
  ext i
  fin_cases i
  · simpa [V, ← hinit] using (hVeq n).symm
  · simpa [V, ← hinit, add_assoc] using (hVeq (n + 1)).symm
  · simpa [V, ← hinit, add_assoc] using (hVeq (n + 2)).symm

/-- Explicit 9-tuple representation of $3 \times 3$ matrices over $\mathbb{N}$ reduced modulo $M$
for fast $O(\log n)$ kernel evaluation. -/
@[expose] def mat3MulMod (M : ℕ)
    (A B : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (a00, a01, a02, a10, a11, a12, a20, a21, a22) := A
  let (b00, b01, b02, b10, b11, b12, b20, b21, b22) := B
  ( (a00 * b00 + a01 * b10 + a02 * b20) % M,
    (a00 * b01 + a01 * b11 + a02 * b21) % M,
    (a00 * b02 + a01 * b12 + a02 * b22) % M,
    (a10 * b00 + a11 * b10 + a12 * b20) % M,
    (a10 * b01 + a11 * b11 + a12 * b21) % M,
    (a10 * b02 + a11 * b12 + a12 * b22) % M,
    (a20 * b00 + a21 * b10 + a22 * b20) % M,
    (a20 * b01 + a21 * b11 + a22 * b21) % M,
    (a20 * b02 + a21 * b12 + a22 * b22) % M )

/-- Fast binary modular exponentiation of $3 \times 3$ integer matrices in $O(\log n)$ steps. -/
@[expose] def fastMatPowMod (M : ℕ) (A : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  if n = 0 then (1 % M, 0, 0, 0, 1 % M, 0, 0, 0, 1 % M)
  else
    let half := fastMatPowMod M (mat3MulMod M A A) (n / 2)
    if n % 2 = 0 then half else mat3MulMod M A half
termination_by n

/-- Conversion from a 9-tuple modular matrix to `Matrix (Fin 3) (Fin 3) (ZMod M)`. -/
@[expose] def toZModMatrix (M : ℕ) (A : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    Matrix (Fin 3) (Fin 3) (ZMod M) :=
  let (a00, a01, a02, a10, a11, a12, a20, a21, a22) := A
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

/-- Compatibility of `toZModMatrix` with modular $3 \times 3$ multiplication. -/
theorem toZModMatrix_mat3MulMod (M : ℕ)
    (A B : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    toZModMatrix M (mat3MulMod M A B) = toZModMatrix M A * toZModMatrix M B := by
  rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
  rcases B with ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat3MulMod, toZModMatrix, Matrix.mul_apply, Fin.sum_univ_three, ZMod.natCast_mod]

/-- Compatibility of `toZModMatrix` with fast binary modular exponentiation. -/
theorem toZModMatrix_fastMatPowMod (M : ℕ) (A : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) :
    toZModMatrix M (fastMatPowMod M A n) = toZModMatrix M A ^ n := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rw [fastMatPowMod]
    split_ifs with hn0 hn2
    · subst hn0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toZModMatrix, ZMod.natCast_mod]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      rw [ih (n / 2) hlt, toZModMatrix_mat3MulMod, ← pow_two, ← pow_mul, mul_comm 2,
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn2)]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      rw [toZModMatrix_mat3MulMod, ih (n / 2) hlt, toZModMatrix_mat3MulMod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 1
      omega

/-- Fast modular matrix evaluation of `padovan n` in `ZMod M` via `fastMatPowMod`. -/
theorem padovan_zmod_eq_fastMatPowMod (M n : ℕ) :
    (padovan n : ZMod M) =
      let (a00, a01, a02, _, _, _, _, _, _) :=
        fastMatPowMod M (0, 1, 0, 0, 0, 1, 1, 1, 0) n
      ((a00 + a01 + a02 : ℕ) : ZMod M) := by
  have hmat : padovanMatrix.map (Int.castRingHom (ZMod M)) =
      toZModMatrix M (0, 1, 0, 0, 0, 1, 1, 1, 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [padovanMatrix, toZModMatrix]
  have h0 := RingHom.map_mulVec (Int.castRingHom (ZMod M)) (padovanMatrix ^ n) ![1, 1, 1] 0
  rw [padovanMatrix_pow_mulVec (1, 1, 1) n, Matrix.map_pow, hmat,
    ← toZModMatrix_fastMatPowMod] at h0
  have hvec : (Int.castRingHom (ZMod M) ∘ ![1, 1, 1]) = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp
  rw [hvec] at h0
  simp only [Matrix.cons_val_zero, Int.coe_castRingHom, ← padovan_def] at h0
  rcases hstep : fastMatPowMod M (0, 1, 0, 0, 0, 1, 1, 1, 0) n with
    ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
  rw [hstep] at h0
  rw [h0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toZModMatrix, add_assoc]

/-- Fast modular matrix evaluation of `perrin n` in `ZMod M` via `fastMatPowMod`. -/
theorem perrin_zmod_eq_fastMatPowMod (M n : ℕ) :
    (perrin n : ZMod M) =
      let (a00, _, a02, _, _, _, _, _, _) :=
        fastMatPowMod M (0, 1, 0, 0, 0, 1, 1, 1, 0) n
      ((3 * a00 + 2 * a02 : ℕ) : ZMod M) := by
  have hmat : padovanMatrix.map (Int.castRingHom (ZMod M)) =
      toZModMatrix M (0, 1, 0, 0, 0, 1, 1, 1, 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [padovanMatrix, toZModMatrix]
  have h0 := RingHom.map_mulVec (Int.castRingHom (ZMod M)) (padovanMatrix ^ n) ![3, 0, 2] 0
  rw [padovanMatrix_pow_mulVec (3, 0, 2) n, Matrix.map_pow, hmat,
    ← toZModMatrix_fastMatPowMod] at h0
  have hvec : (Int.castRingHom (ZMod M) ∘ ![3, 0, 2]) = ![3, 0, 2] := by
    ext i; fin_cases i <;> simp
  rw [hvec] at h0
  simp only [Matrix.cons_val_zero, Int.coe_castRingHom, ← perrin_def] at h0
  rcases hstep : fastMatPowMod M (0, 1, 0, 0, 0, 1, 1, 1, 0) n with
    ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
  rw [hstep] at h0
  rw [h0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, toZModMatrix, mul_comm]

end Papers.arxiv_2605_23084
