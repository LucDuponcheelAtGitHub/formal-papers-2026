module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_23517.ConstraintTesting
public import Papers.arxiv_2605_23517.TesterComposition

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Real `[1/2, 2]` Assignment Tester and Step 3 Alphabet Reduction (Sections 3, 8, 9)

This module constructs the 5-component real `[1/2, 2]` assignment tester for
`𝒫(C(q)_{[1/2, 2]}^{2n})` (`buildEdgeTest`, `cqAssignmentTester`) and proves its soundness
(**Lemma 23 / `lem:edgetest`**), the main assignment-tester existence theorem
(**Lemma 7 / `lem:main`**), Step 3 alphabet reduction (**Corollary 8 / `cor:step3`**), and Step 3
bounded-degree algebraic soundness (**Lemma 24**).
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.PCP PaperLib PaperLib.InformationTheory
open scoped BigOperators

/-! ### Section 8: Consistency Test, Lemma 23 (`lem:edgetest`), and Lemma 7 (`lem:main`) -/

/-- Concatenate two `n`-tuples `x, y : Fin n → A` into a `(2 * n)`-tuple `Fin (2 * n) → A`. -/
@[expose]
def appendTwo {A : Type*} {n : ℕ} (x y : Fin n → A) (j : Fin (2 * n)) : A :=
  if h : j.1 < n then x ⟨j.1, h⟩ else y ⟨j.1 - n, by omega⟩

@[simp]
theorem appendTwo_left {A : Type*} {n : ℕ} (x y : Fin n → A) (i : Fin n) :
    appendTwo x y ⟨i.1, by omega⟩ = x i := by
  simp [appendTwo, i.2]

@[simp]
theorem appendTwo_right {A : Type*} {n : ℕ} (x y : Fin n → A) (i : Fin n) :
    appendTwo x y ⟨n + i.1, by omega⟩ = y i := by
  have hn : ¬ n + i.1 < n := by omega
  simp [appendTwo, hn]

/-- Total dimension `N(n) = 2n + m = 2n + (1 + 44n)` of Lemma 13 on `2n`-ary constraints. -/
abbrev atThreeDim (n : ℕ) : ℕ := 2 * n + threeConvAux (2 * n)

/-- Uniform auxiliary variable count `m_AT(n) = |u| + |A₁| + |A₂| + |L₁| + |L₂|` depending only on
`n` (`main.tex` L1028–1035). -/
def atAux (n : ℕ) : ℕ := ctTotalVars (atThreeDim n) + 2 * linTestAux n n

/-- Total proof window size `2 · 2^n + atAux n` for an edge test on `[1/2, 2]^n × [1/2, 2]^n`. -/
abbrev atWin (n : ℕ) : ℕ := 2 * 2 ^ n + atAux n

/-- Per-branch randomness budget divisible by the input linear-test size, the constraint-test size,
and the consistency-test size `2^{N(n)} · 3^n`. -/
def atBranchR (n : ℕ) : ℕ :=
  2 * linTestHalfR (2 ^ n) n n * ctRand (atThreeDim n) * (2 ^ atThreeDim n * 3 ^ n)

theorem atBranchR_pos (n : ℕ) : 0 < atBranchR n :=
  Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) (linTestHalfR_pos (Nat.pow_pos (by decide)) n n))
    (ctRand_pos _))
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- Total randomness budget `R(n) = 5 · atBranchR n` of the 5-way assignment test. -/
def atRand (n : ℕ) : ℕ := 5 * atBranchR n

theorem atRand_pos (n : ℕ) : 0 < atRand n :=
  Nat.mul_pos (by decide) (atBranchR_pos n)

/-- Explicit dyadic `q`-threshold `assignmentTesterQ0 n = 2^{-(20 + 6 N(n) + 2·2^{N(n)})}` for
Lemma 7 and Corollary 8, depending **only on `n`**. -/
noncomputable def assignmentTesterQ0 (n : ℕ) : ℝ :=
  constraintTestQ0 (2 * n)

/-- Explicit positive integer exponent `K₀(n)` with `assignmentTesterQ0 n = 2^{-K₀(n)}`. -/
def assignmentTesterK0 (n : ℕ) : ℕ :=
  20 + 6 * atThreeDim n + 2 * 2 ^ atThreeDim n

theorem twenty_le_assignmentTesterK0 (n : ℕ) : 20 ≤ assignmentTesterK0 n := by
  unfold assignmentTesterK0; omega

theorem assignmentTesterQ0_eq (n : ℕ) :
    assignmentTesterQ0 n = (2 : ℝ) ^ (-(assignmentTesterK0 n : ℤ)) := by
  unfold assignmentTesterQ0 assignmentTesterK0
  rw [constraintTestQ0_eq, constraintTestQ0N_eq_zpow]

theorem assignmentTesterQ0_pos (n : ℕ) : 0 < assignmentTesterQ0 n :=
  constraintTestQ0_pos (2 * n)

theorem assignmentTesterQ0_eight_n_le (n : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq : q ≤ assignmentTesterQ0 n) :
    8 * (n : ℝ) * q ≤ 1 ∧ q ≤ 1 / 2 ∧
      (n : ℝ) * (linTestK1 n n : ℝ) * (4 * q) ≤ 1 / 2 := by
  let N := atThreeDim n
  have hn_le : n ≤ N := by dsimp [N, atThreeDim]; omega
  rcases constraintTestQ0N_bounds N hq0 hq with ⟨h1, h2, _⟩
  have hnR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by simp only [N, atThreeDim, threeConvAux_eq]; omega
    exact_mod_cast this
  have h8 : 8 * (n : ℝ) * q ≤ 1 := by nlinarith
  have hhalf : q ≤ 1 / 2 := by nlinarith
  have hk1_le : (linTestK1 n n : ℝ) ≤ (linTestK1 N (ctR1 N) : ℝ) := by
    have hnat : linTestK1 n n ≤ linTestK1 N (ctR1 N) := by
      simp only [linTestK1, linTestK2_eq_mul, ctR1_eq]
      have h3 : 1 ≤ 3 ^ N := Nat.one_le_pow _ _ (by decide)
      have hr : n ≤ ctR1 N := calc
        n ≤ N := hn_le
        _ ≤ N * N := Nat.le_mul_self N
        _ = N ^ 2 * 1 := by ring
        _ ≤ N ^ 2 * 3 ^ N := Nat.mul_le_mul_left _ h3
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 hn_le) (Nat.mul_le_mul_left 16 hr)
    exact_mod_cast hnat
  have hL : (n : ℝ) * (linTestK1 n n : ℝ) * (4 * q) ≤ 1 / 2 := by
    have hprod : (n : ℝ) * (linTestK1 n n : ℝ) ≤ (N : ℝ) * (linTestK1 N (ctR1 N) : ℝ) :=
      mul_le_mul hnR hk1_le (by positivity) (by positivity)
    calc (n : ℝ) * (linTestK1 n n : ℝ) * (4 * q)
        ≤ (N : ℝ) * (linTestK1 N (ctR1 N) : ℝ) * (12 * q) :=
          mul_le_mul hprod (by linarith) (by positivity) (by positivity)
      _ ≤ 1 / 2 := h2
  exact ⟨h8, hhalf, hL⟩

/-- Pack auxiliary components `(u, A₁, A₂, L₁, L₂)` into `Fin (atAux n) → RealBox`. -/
@[expose]
def packAtAux {n : ℕ} (ctBuf : Fin (ctTotalVars (atThreeDim n)) → RealBox)
    (L₁ L₂ : Fin (linTestAux n n) → RealBox) (i : Fin (atAux n)) : RealBox :=
  if h1 : i.1 < ctTotalVars (atThreeDim n) then ctBuf ⟨i.1, h1⟩
  else if h2 : i.1 < ctTotalVars (atThreeDim n) + linTestAux n n then
    L₁ ⟨i.1 - ctTotalVars (atThreeDim n), by omega⟩
  else L₂ ⟨i.1 - (ctTotalVars (atThreeDim n) + linTestAux n n),
    by have hi := i.2; unfold atAux at hi; omega⟩

private def atAPos (n : ℕ) (s : Fin (2 ^ n)) : Fin (atWin n) :=
  ⟨s.1, by have := s.2; unfold atWin; omega⟩

private def atBPos (n : ℕ) (s : Fin (2 ^ n)) : Fin (atWin n) :=
  ⟨2 ^ n + s.1, by have := s.2; unfold atWin; omega⟩

private def atCtPos (n : ℕ) (s : Fin (ctTotalVars (atThreeDim n))) : Fin (atWin n) :=
  ⟨2 * 2 ^ n + s.1, by have := s.2; unfold atWin atAux; omega⟩

private def atUPos (n : ℕ) (s : Fin (2 ^ atThreeDim n)) : Fin (atWin n) :=
  atCtPos n ⟨s.1, by have := s.2; rw [ctTotalVars_eq]; omega⟩

private def atL1Pos (n : ℕ) (s : Fin (linTestAux n n)) : Fin (atWin n) :=
  ⟨2 * 2 ^ n + ctTotalVars (atThreeDim n) + s.1, by have := s.2; unfold atWin atAux; omega⟩

private def atL2Pos (n : ℕ) (s : Fin (linTestAux n n)) : Fin (atWin n) :=
  ⟨2 * 2 ^ n + ctTotalVars (atThreeDim n) + linTestAux n n + s.1,
    by have := s.2; unfold atWin atAux; omega⟩

@[simp]
private lemma concatThree_atAPos {n : ℕ} (a b : Fin (2 ^ n) → RealBox)
    (γ : Fin (atAux n) → RealBox) (s : Fin (2 ^ n)) :
    concatThree a b γ (atAPos n s) = a s := by
  simp [concatThree_eq_dite, atAPos, s.2]

@[simp]
private lemma concatThree_atBPos {n : ℕ} (a b : Fin (2 ^ n) → RealBox)
    (γ : Fin (atAux n) → RealBox) (s : Fin (2 ^ n)) :
    concatThree a b γ (atBPos n s) = b s := by
  have hn : ¬ 2 ^ n + s.1 < 2 ^ n := by omega
  have hl : 2 ^ n + s.1 < 2 * 2 ^ n := by have := s.2; omega
  simp [concatThree_eq_dite, atBPos, hn, hl]

private def unpackCt {n : ℕ} (γ : Fin (atAux n) → RealBox)
    (s : Fin (ctTotalVars (atThreeDim n))) : RealBox :=
  γ ⟨s.1, by have := s.2; unfold atAux; omega⟩

private def unpackU {n : ℕ} (γ : Fin (atAux n) → RealBox)
    (s : Fin (2 ^ atThreeDim n)) : RealBox :=
  γ ⟨s.1, by have := s.2; unfold atAux; rw [ctTotalVars_eq]; omega⟩

private def unpackA1 {n : ℕ} (γ : Fin (atAux n) → RealBox)
    (s : Fin (ctAux1 (atThreeDim n))) : RealBox :=
  γ ⟨2 ^ atThreeDim n + s.1, by have := s.2; unfold atAux; rw [ctTotalVars_eq]; omega⟩

private def unpackA2 {n : ℕ} (γ : Fin (atAux n) → RealBox)
    (s : Fin (ctAux2 (atThreeDim n))) : RealBox :=
  γ ⟨2 ^ atThreeDim n + ctAux1 (atThreeDim n) + s.1,
    by have := s.2; unfold atAux; rw [ctTotalVars_eq]; omega⟩

private def unpackL1 {n : ℕ} (γ : Fin (atAux n) → RealBox)
    (s : Fin (linTestAux n n)) : RealBox :=
  γ ⟨ctTotalVars (atThreeDim n) + s.1, by have := s.2; unfold atAux; omega⟩

private def unpackL2 {n : ℕ} (γ : Fin (atAux n) → RealBox)
    (s : Fin (linTestAux n n)) : RealBox :=
  γ ⟨ctTotalVars (atThreeDim n) + linTestAux n n + s.1, by have := s.2; unfold atAux; omega⟩

private lemma unpackCt_eq_pack {n : ℕ} (γ : Fin (atAux n) → RealBox) :
    unpackCt γ = packConstraintBuf (unpackU γ) (unpackA1 γ) (unpackA2 γ) := by
  funext i; rw [packConstraintBuf_eq_dite]; unfold unpackCt unpackU unpackA1 unpackA2
  split_ifs with h1 h2
  · rfl
  · congr 1; ext; dsimp; omega
  · congr 1; ext; dsimp; omega

@[simp]
private lemma concatThree_atCtPos {n : ℕ} (a b : Fin (2 ^ n) → RealBox)
    (γ : Fin (atAux n) → RealBox) (s : Fin (ctTotalVars (atThreeDim n))) :
    concatThree a b γ (atCtPos n s) = unpackCt γ s := by
  have h1 : ¬ 2 * 2 ^ n + s.1 < 2 ^ n := by omega
  have h2 : ¬ 2 * 2 ^ n + s.1 < 2 * 2 ^ n := by omega
  simp only [concatThree_eq_dite, atCtPos, h1, h2, ↓reduceDIte, unpackCt]
  congr 1; ext; dsimp; omega

@[simp]
private lemma concatThree_atUPos {n : ℕ} (a b : Fin (2 ^ n) → RealBox)
    (γ : Fin (atAux n) → RealBox) (s : Fin (2 ^ atThreeDim n)) :
    concatThree a b γ (atUPos n s) = unpackU γ s := by
  rw [atUPos, concatThree_atCtPos]; rfl

@[simp]
private lemma concatThree_atL1Pos {n : ℕ} (a b : Fin (2 ^ n) → RealBox)
    (γ : Fin (atAux n) → RealBox) (s : Fin (linTestAux n n)) :
    concatThree a b γ (atL1Pos n s) = unpackL1 γ s := by
  have h1 : ¬ 2 * 2 ^ n + ctTotalVars (atThreeDim n) + s.1 < 2 ^ n := by omega
  have h2 : ¬ 2 * 2 ^ n + ctTotalVars (atThreeDim n) + s.1 < 2 * 2 ^ n := by omega
  simp only [concatThree_eq_dite, atL1Pos, h1, h2, ↓reduceDIte, unpackL1]
  congr 1; ext; dsimp; omega

@[simp]
private lemma concatThree_atL2Pos {n : ℕ} (a b : Fin (2 ^ n) → RealBox)
    (γ : Fin (atAux n) → RealBox) (s : Fin (linTestAux n n)) :
    concatThree a b γ (atL2Pos n s) = unpackL2 γ s := by
  have h1 : ¬ 2 * 2 ^ n + ctTotalVars (atThreeDim n) + linTestAux n n + s.1 < 2 ^ n := by omega
  have h2 : ¬ 2 * 2 ^ n + ctTotalVars (atThreeDim n) + linTestAux n n + s.1 < 2 * 2 ^ n := by omega
  simp only [concatThree_eq_dite, atL2Pos, h1, h2, ↓reduceDIte, unpackL2]
  congr 1; ext; dsimp; omega

@[simp]
private lemma unpackCt_packAtAux {n : ℕ} (ctBuf : Fin (ctTotalVars (atThreeDim n)) → RealBox)
    (L₁ L₂ : Fin (linTestAux n n) → RealBox) :
    unpackCt (packAtAux ctBuf L₁ L₂) = ctBuf := by
  funext s; simp [unpackCt, packAtAux, s.2]

@[simp]
private lemma unpackL1_packAtAux {n : ℕ} (ctBuf : Fin (ctTotalVars (atThreeDim n)) → RealBox)
    (L₁ L₂ : Fin (linTestAux n n) → RealBox) :
    unpackL1 (packAtAux ctBuf L₁ L₂) = L₁ := by
  funext s
  have h1 : ¬ ctTotalVars (atThreeDim n) + s.1 < ctTotalVars (atThreeDim n) := by omega
  have h2 : ctTotalVars (atThreeDim n) + s.1 < ctTotalVars (atThreeDim n) + linTestAux n n := by
    omega
  simp [unpackL1, packAtAux, h1, h2]

@[simp]
private lemma unpackL2_packAtAux {n : ℕ} (ctBuf : Fin (ctTotalVars (atThreeDim n)) → RealBox)
    (L₁ L₂ : Fin (linTestAux n n) → RealBox) :
    unpackL2 (packAtAux ctBuf L₁ L₂) = L₂ := by
  funext s
  have h1 : ¬ ctTotalVars (atThreeDim n) + linTestAux n n + s.1 <
      ctTotalVars (atThreeDim n) := by omega
  have h2 : ¬ ctTotalVars (atThreeDim n) + linTestAux n n + s.1 <
      ctTotalVars (atThreeDim n) + linTestAux n n := by omega
  simp [unpackL2, packAtAux, h1, h2]

/-- Boolean-cube indicator matrix `M_{s, i} = 1` if `σ_i = true` else `0` for input linear tests. -/
private noncomputable def inputCodeMatrix (n : ℕ) : _root_.Matrix (Fin (2 ^ n)) (Fin n) ℤ :=
  fun s i ↦ if (cubeEquiv n).symm s i then 1 else 0

private lemma inputCodeMatrix_rowL1_le (n : ℕ) (s : Fin (2 ^ n)) :
    vecL1 (inputCodeMatrix n s) ≤ (n : ℤ) := by
  calc vecL1 (inputCodeMatrix n s)
      ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by
          dsimp [inputCodeMatrix]; split_ifs <;> decide
    _ = (n : ℤ) := by simp

/-- Anti-correlated second query `σ₂` in the consistency test (`main.tex` L1055): keeps `σ₁` with
probability `1/3` (`c = 0`) and flips `σ₁` with probability `2/3` (`c ∈ {1, 2}`) on the `n` active
coordinates (`[0, n)` if `isRight = false`, `[n, 2n)` if `isRight = true`). -/
private def consPartner {n : ℕ} (isRight : Bool) (σ₁ : Fin (atThreeDim n) → Bool)
    (c : Fin n → Fin 3) (l : Fin (atThreeDim n)) : Bool :=
  if isRight then
    if h : n ≤ l.1 ∧ l.1 < 2 * n then
      if (c ⟨l.1 - n, by omega⟩).1 = 0 then σ₁ l else !σ₁ l
    else σ₁ l
  else
    if h : l.1 < n then
      if (c ⟨l.1, h⟩).1 = 0 then σ₁ l else !σ₁ l
    else σ₁ l

private lemma consPartner_invol {n : ℕ} (isRight : Bool) (c : Fin n → Fin 3)
    (σ : Fin (atThreeDim n) → Bool) :
    consPartner isRight (consPartner isRight σ c) c = σ := by
  funext l; unfold consPartner
  cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · split_ifs <;> simp
  · split_ifs <;> simp

private def consSlice {n : ℕ} (isRight : Bool) (σ : Fin (atThreeDim n) → Bool)
    (i : Fin n) : Bool :=
  if isRight then σ ⟨n + i.1, by unfold atThreeDim; omega⟩
  else σ ⟨i.1, by unfold atThreeDim; omega⟩

/-- Single-coordinate difference `(b₁ - b₂) + 1 ∈ Fin 3` (`0 ↦ -1`, `1 ↦ 0`, `2 ↦ +1`). -/
private def consBitDiff (b : Bool) (t : Fin 3) : Fin 3 :=
  if t.1 = 0 then 1 else if b then 2 else 0

private lemma consBitDiff_eq (b : Bool) (t : Fin 3) :
    ((consBitDiff b t : ℤ) - 1) =
      (if b then (1 : ℤ) else 0) - (if (if t.1 = 0 then b else !b) then (1 : ℤ) else 0) := by
  cases b <;> fin_cases t <;> decide

/-- Exact uniformizing bijection on `Bool × Fin 3` whose second coordinate is `consBitDiff`. -/
private def consBitEquiv : Bool × Fin 3 ≃ Bool × Fin 3 where
  toFun
    | (false, ⟨1, _⟩) => (false, 0)
    | (false, ⟨2, _⟩) => (true, 0)
    | (false, ⟨0, _⟩) => (false, 1)
    | (true, ⟨0, _⟩) => (true, 1)
    | (true, ⟨1, _⟩) => (false, 2)
    | (true, ⟨2, _⟩) => (true, 2)
  invFun
    | (false, ⟨0, _⟩) => (false, 1)
    | (true, ⟨0, _⟩) => (false, 2)
    | (false, ⟨1, _⟩) => (false, 0)
    | (true, ⟨1, _⟩) => (true, 0)
    | (false, ⟨2, _⟩) => (true, 1)
    | (true, ⟨2, _⟩) => (true, 2)
  left_inv := by rintro ⟨b, t⟩; cases b <;> fin_cases t <;> rfl
  right_inv := by rintro ⟨b, t⟩; cases b <;> fin_cases t <;> rfl

private lemma consBitEquiv_snd (b : Bool) (t : Fin 3) :
    (consBitEquiv (b, t)).2 = consBitDiff b t := by
  cases b <;> fin_cases t <;> rfl

/-- Exact uniformity of `i ↦ consBitDiff (consSlice isRight σ₁ i) (c i)` on `Fin n → Fin 3`. -/
private lemma card_consDiff_filter {n : ℕ} (isRight : Bool) (P : (Fin n → Fin 3) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun p : (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3) ↦
      P (fun i ↦ consBitDiff (consSlice isRight p.1 i) (p.2 i))).card =
    2 ^ atThreeDim n * (Finset.univ.filter P).card := by
  classical
  let e : (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3) ≃
      (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3) :=
    { toFun := fun ⟨σ, c⟩ ↦
        (fun l ↦
          if isRight then
            if h : n ≤ l.1 ∧ l.1 < 2 * n then (consBitEquiv (σ l, c ⟨l.1 - n, by omega⟩)).1
            else σ l
          else
            if h : l.1 < n then (consBitEquiv (σ l, c ⟨l.1, h⟩)).1 else σ l,
         fun i ↦ (consBitEquiv (consSlice isRight σ i, c i)).2)
      invFun := fun ⟨τ, μ⟩ ↦
        (fun l ↦
          if isRight then
            if h : n ≤ l.1 ∧ l.1 < 2 * n then (consBitEquiv.symm (τ l, μ ⟨l.1 - n, by omega⟩)).1
            else τ l
          else
            if h : l.1 < n then (consBitEquiv.symm (τ l, μ ⟨l.1, h⟩)).1 else τ l,
         fun i ↦ (consBitEquiv.symm (consSlice isRight τ i, μ i)).2)
      left_inv := fun ⟨σ, c⟩ ↦ by
        cases isRight <;> apply Prod.ext
        · funext l; simp only [Bool.false_eq_true, ↓reduceIte, consSlice]
          split_ifs with h
          · exact congrArg Prod.fst (consBitEquiv.left_inv (σ l, c ⟨l.1, h⟩))
          · rfl
        · funext i; simp only [Bool.false_eq_true, ↓reduceIte, consSlice, i.2, Fin.eta]
          exact congrArg Prod.snd (consBitEquiv.left_inv (σ ⟨i.1, _⟩, c i))
        · funext l; simp only [↓reduceIte, consSlice]
          split_ifs with h
          · have hidx : (⟨n + (l.1 - n), by unfold atThreeDim; omega⟩ : Fin (atThreeDim n)) = l :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact congrArg Prod.fst (consBitEquiv.left_inv (σ l, c ⟨l.1 - n, by omega⟩))
          · rfl
        · funext i
          have hr : n ≤ n + i.1 ∧ n + i.1 < 2 * n := by omega
          have hsub : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          simp only [↓reduceIte, consSlice, hr, hsub]
          exact congrArg Prod.snd (consBitEquiv.left_inv (σ ⟨n + i.1, _⟩, c i))
      right_inv := fun ⟨τ, μ⟩ ↦ by
        cases isRight <;> apply Prod.ext
        · funext l; simp only [Bool.false_eq_true, ↓reduceIte, consSlice]
          split_ifs with h
          · exact congrArg Prod.fst (consBitEquiv.right_inv (τ l, μ ⟨l.1, h⟩))
          · rfl
        · funext i; simp only [Bool.false_eq_true, ↓reduceIte, consSlice, i.2, Fin.eta]
          exact congrArg Prod.snd (consBitEquiv.right_inv (τ ⟨i.1, _⟩, μ i))
        · funext l; simp only [↓reduceIte, consSlice]
          split_ifs with h
          · have hidx : (⟨n + (l.1 - n), by unfold atThreeDim; omega⟩ : Fin (atThreeDim n)) = l :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact congrArg Prod.fst (consBitEquiv.right_inv (τ l, μ ⟨l.1 - n, by omega⟩))
          · rfl
        · funext i
          have hr : n ≤ n + i.1 ∧ n + i.1 < 2 * n := by omega
          have hsub : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          simp only [↓reduceIte, consSlice, hr, hsub]
          exact congrArg Prod.snd (consBitEquiv.right_inv (τ ⟨n + i.1, _⟩, μ i)) }
  have hsnd (p : (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)) :
      (e p).2 = fun i ↦ consBitDiff (consSlice isRight p.1 i) (p.2 i) :=
    funext fun i ↦ consBitEquiv_snd _ _
  have hbij : (Finset.univ.filter fun p : (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3) ↦
      P (fun i ↦ consBitDiff (consSlice isRight p.1 i) (p.2 i))).card =
      (Finset.univ.filter fun q : (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3) ↦ P q.2).card :=
    Finset.card_bij (fun p _ ↦ e p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hsnd]; exact (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun q hq ↦ ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hsnd, e.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2⟩,
        e.apply_symm_apply q⟩)
  have hprod : (Finset.univ.filter fun q : (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3) ↦
      P q.2) = (Finset.univ : Finset (Fin (atThreeDim n) → Bool)) ×ˢ (Finset.univ.filter P) := by
    ext ⟨τ, μ⟩; simp
  rw [hbij, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma encodeShifted_cons_cross {n : ℕ} (isRight : Bool)
    (α : Fin n → ℝ) (z : Fin (atThreeDim n) → ℝ)
    (hα : ∀ i : Fin n, -1 < α i) (hz : ∀ l : Fin (atThreeDim n), -1 < z l)
    (σ₁ : Fin (atThreeDim n) → Bool) (c : Fin n → Fin 3) :
    let σ₂ := consPartner isRight σ₁ c
    let μ₁ := consSlice isRight σ₁
    let μ₂ := consSlice isRight σ₂
    let zSlice : Fin n → ℝ := fun i ↦
      if isRight then z ⟨n + i.1, by unfold atThreeDim; omega⟩
      else z ⟨i.1, by unfold atThreeDim; omega⟩
    (encodeShifted α μ₁ * encodeShifted z σ₂ = encodeShifted α μ₂ * encodeShifted z σ₁) ↔
      (∏ i : Fin n, (1 + α i) ^ ((consBitDiff (μ₁ i) (c i) : ℤ) - 1)) =
      (∏ i : Fin n, (1 + zSlice i) ^ ((consBitDiff (μ₁ i) (c i) : ℤ) - 1)) := by
  intro σ₂ μ₁ μ₂ zSlice
  have hbit_div (u : ℝ) (hu : -1 < u) (b : Bool) (t : Fin 3) :
      (if b then 1 + u else 1) / (if (if t.1 = 0 then b else !b) then 1 + u else 1) =
        (1 + u) ^ ((consBitDiff b t : ℤ) - 1) := by
    have hpos : (1 + u) ≠ 0 := by linarith
    rw [consBitDiff_eq b t, zpow_sub₀ hpos]
    cases b <;> fin_cases t <;> simp [div_eq_mul_inv]
  have hμ₂ (i : Fin n) : μ₂ i = (if (c i).1 = 0 then μ₁ i else !μ₁ i) := by
    cases isRight
    · simp [μ₂, μ₁, consSlice, σ₂, consPartner, i.2]
    · have hr : n ≤ n + i.1 ∧ n + i.1 < 2 * n := by omega
      simp [μ₂, μ₁, consSlice, σ₂, consPartner, hr]
  have hdiv_α : encodeShifted α μ₁ / encodeShifted α μ₂ =
      ∏ i : Fin n, (1 + α i) ^ ((consBitDiff (μ₁ i) (c i) : ℤ) - 1) := by
    rw [encodeShifted_eq_prod, encodeShifted_eq_prod, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hμ₂ i, hbit_div (α i) (hα i)]
  have hdiv_z : encodeShifted z σ₁ / encodeShifted z σ₂ =
      ∏ i : Fin n, (1 + zSlice i) ^ ((consBitDiff (μ₁ i) (c i) : ℤ) - 1) := by
    rw [encodeShifted_eq_prod, encodeShifted_eq_prod, ← Finset.prod_div_distrib]
    let emb : Fin n ↪ Fin (atThreeDim n) :=
      ⟨fun i ↦ if isRight then ⟨n + i.1, by unfold atThreeDim; omega⟩
               else ⟨i.1, by unfold atThreeDim; omega⟩,
       fun i₁ i₂ h ↦ by
         have hv := congrArg Fin.val h
         cases isRight <;> simp at hv <;> exact Fin.ext (by omega)⟩
    have hout : ∀ l : Fin (atThreeDim n), l ∉ (Finset.univ.map emb) →
        (if σ₁ l then 1 + z l else 1) / (if σ₂ l then 1 + z l else 1) = 1 := by
      intro l hl
      have heq : σ₂ l = σ₁ l := by
        cases isRight
        · have hnl : ¬ l.1 < n := fun hlt ↦
            hl (Finset.mem_map.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, by simp [emb]⟩)
          simp [σ₂, consPartner, hnl]
        · have hnl : ¬ (n ≤ l.1 ∧ l.1 < 2 * n) := fun hr ↦
            hl (Finset.mem_map.mpr ⟨⟨l.1 - n, by omega⟩, Finset.mem_univ _,
              Fin.ext (by simp [emb]; omega)⟩)
          simp [σ₂, consPartner, hnl]
      have hnz : (if σ₁ l then 1 + z l else 1) ≠ 0 := by
        cases σ₁ l
        · norm_num
        · rw [ite_eq_left rfl]; linarith [hz l]
      rw [heq, div_self hnz]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb)) (fun l _ hl ↦ hout l hl),
      Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hs1 : σ₁ (emb i) = μ₁ i := by cases isRight <;> rfl
    have hs2 : σ₂ (emb i) = μ₂ i := by cases isRight <;> rfl
    have hzs : z (emb i) = zSlice i := by cases isRight <;> rfl
    rw [hs1, hs2, hzs, hμ₂ i, hbit_div (zSlice i) (by rw [← hzs]; exact hz (emb i))]
  have ha2 : 0 < encodeShifted α μ₂ := encodeShifted_pos hα μ₂
  have hz2 : 0 < encodeShifted z σ₂ := encodeShifted_pos hz σ₂
  rw [← hdiv_α, ← hdiv_z, div_eq_div_iff ha2.ne' hz2.ne', mul_comm (encodeShifted z σ₁)]

/-- Base consistency test family on `ConsDom n = (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)`
(`main.tex` L1055–1063). -/
private noncomputable def buildConsistencyTest (n : ℕ) (isRight : Bool) :
    let ConsDom := (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)
    Fin (Fintype.card ConsDom) → LocalCqTest (atWin n) := fun r ↦
  let p := (Fintype.equivFin ((Fin (atThreeDim n) → Bool) × (Fin n → Fin 3))).symm r
  let σ₁ := p.1
  let σ₂ := consPartner isRight σ₁ p.2
  let μ₁ := consSlice isRight σ₁
  let μ₂ := consSlice isRight σ₂
  let abPos := if isRight then atBPos n else atAPos n
  ⟨.mul4, ![abPos (cubeEquiv n μ₁), atUPos n (cubeEquiv (atThreeDim n) σ₂),
            abPos (cubeEquiv n μ₂), atUPos n (cubeEquiv (atThreeDim n) σ₁)]⟩

/-- The 5-way assignment test (`main.tex` L1041–1065) for a `ThreeConstraintSystem (atThreeDim n)`:
linear test on `a`, linear test on `b`, constraint test on `u`, consistency test `(a, u)`, and
consistency test `(b, u)`, chosen uniformly over `Fin (atRand n)`. -/
noncomputable def buildEdgeTest {n : ℕ} (sys : ThreeConstraintSystem (atThreeDim n)) :
    Fin (atRand n) → LocalCqTest (atWin n) :=
  let hm : 0 < 2 ^ n := Nat.pow_pos (by decide)
  let hRL : 0 < 2 * linTestHalfR (2 ^ n) n n := Nat.mul_pos (by decide) (linTestHalfR_pos hm n n)
  let hRC : 0 < ctRand (atThreeDim n) := ctRand_pos _
  let ConsDom := (Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)
  have hRCons : 0 < Fintype.card ConsDom := by
    simp only [ConsDom, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; positivity
  let t0 := liftLocalTests (atBranchR n) hRL
    (mkUnifLinearTest hm le_rfl true (cubeZeroIdx n) (atAPos n) (atL1Pos n) (inputCodeMatrix n))
  let t1 := liftLocalTests (atBranchR n) hRL
    (mkUnifLinearTest hm le_rfl true (cubeZeroIdx n) (atBPos n) (atL2Pos n) (inputCodeMatrix n))
  let t2 := liftLocalTests (atBranchR n) hRC
    (fun r ↦ (buildConstraintTest sys r).map (atCtPos n))
  let t3 := liftLocalTests (atBranchR n) hRCons (buildConsistencyTest n false)
  let t4 := liftLocalTests (atBranchR n) hRCons (buildConsistencyTest n true)
  mixLocalTests (by decide : 0 < 5) fun b ↦
    if b.1 = 0 then t0
    else if b.1 = 1 then t1
    else if b.1 = 2 then t2
    else if b.1 = 3 then t3
    else t4

private lemma rl_dvd_atBranchR (n : ℕ) : 2 * linTestHalfR (2 ^ n) n n ∣ atBranchR n :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma rc_dvd_atBranchR (n : ℕ) : ctRand (atThreeDim n) ∣ atBranchR n :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private lemma rcons_dvd_atBranchR (n : ℕ) :
    Fintype.card ((Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)) ∣ atBranchR n := by
  have hc : Fintype.card ((Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)) =
      2 ^ atThreeDim n * 3 ^ n := by
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [hc]; exact dvd_mul_left _ _

private lemma consistency_forces_eq {n : ℕ} (isRight : Bool) {q : ℝ}
    (ab : Fin (2 ^ n) → RealBox) (u : Fin (2 ^ atThreeDim n) → RealBox)
    (a b : Fin (2 ^ n) → RealBox) (γ : Fin (atAux n) → RealBox)
    (hab_eq : ∀ s, concatThree a b γ ((if isRight then atBPos n else atAPos n) s) = ab s)
    (hu_eq : ∀ s, unpackU γ s = u s)
    {α : Fin n → ℝ} (hα : ∀ i, -1 < α i)
    {z : Fin (atThreeDim n) → ℝ} (hz : ∀ l, -1 < z l)
    (hab_close : (49 / 50 : ℝ) * (2 ^ n : ℝ) ≤
      ((Finset.univ.filter fun μ : Fin n → Bool ↦
        (ab (cubeEquiv n μ)).1 = encodeShifted α μ).card : ℝ))
    (hu_close : (188 / 200 : ℝ) * (2 ^ atThreeDim n : ℝ) ≤
      ((Finset.univ.filter fun σ : Fin (atThreeDim n) → Bool ↦
        (u (cubeEquiv (atThreeDim n) σ)).1 = encodeShifted z σ).card : ℝ))
    (hcons : 199 / 200 ≤
      LocalCqTest.passProb q (buildConsistencyTest n isRight) (concatThree a b γ)) :
    α = fun i ↦ if isRight then z ⟨n + i.1, by unfold atThreeDim; omega⟩
                else z ⟨i.1, by unfold atThreeDim; omega⟩ := by
  classical
  let N := atThreeDim n
  let Dom := (Fin N → Bool) × (Fin n → Fin 3)
  have hDom_card : (Fintype.card Dom : ℝ) = (2 ^ N : ℝ) * (3 ^ n : ℝ) := by
    simp [Dom, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hDom_pos : (0 : ℝ) < (Fintype.card Dom : ℝ) := by rw [hDom_card]; positivity
  let BadU : Finset (Fin N → Bool) :=
    Finset.univ.filter fun σ ↦ (u (cubeEquiv N σ)).1 ≠ encodeShifted z σ
  have hBadU : (BadU.card : ℝ) ≤ (12 / 200 : ℝ) * (2 ^ N : ℝ) := by
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N → Bool)))
      (p := fun σ ↦ (u (cubeEquiv N σ)).1 = encodeShifted z σ)
    simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
      Fintype.card_fin] at hp
    have hpR : ((Finset.univ.filter fun σ : Fin N → Bool ↦
        (u (cubeEquiv N σ)).1 = encodeShifted z σ).card : ℝ) + (BadU.card : ℝ) = (2 ^ N : ℝ) := by
      exact_mod_cast hp
    have hu' : (188 / 200 : ℝ) * (2 ^ N : ℝ) ≤
        ((Finset.univ.filter fun σ : Fin N → Bool ↦
          (u (cubeEquiv N σ)).1 = encodeShifted z σ).card : ℝ) := hu_close
    linarith
  let BadA : Finset (Fin n → Bool) :=
    Finset.univ.filter fun μ ↦ (ab (cubeEquiv n μ)).1 ≠ encodeShifted α μ
  have hBadA : (BadA.card : ℝ) ≤ (4 / 200 : ℝ) * (2 ^ n : ℝ) := by
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun μ ↦ (ab (cubeEquiv n μ)).1 = encodeShifted α μ)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hp
    have hpR : ((Finset.univ.filter fun μ : Fin n → Bool ↦
        (ab (cubeEquiv n μ)).1 = encodeShifted α μ).card : ℝ) + (BadA.card : ℝ) = (2 ^ n : ℝ) := by
      exact_mod_cast hp
    linarith
  -- Uniform marginal over `σ₁` and over `σ₂` (via `consPartner_invol`).
  have hmargU (f : Dom → (Fin N → Bool))
      (hinv : ∀ c : Fin n → Fin 3, Function.Bijective (fun σ ↦ f (σ, c))) :
      ((Finset.univ.filter fun p : Dom ↦ f p ∈ BadU).card : ℝ) ≤
        (12 / 200 : ℝ) * (Fintype.card Dom : ℝ) := by
    have heq : (Finset.univ.filter fun p : Dom ↦ f p ∈ BadU).card = 3 ^ n * BadU.card := by
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
      have hcol (c : Fin n → Fin 3) :
          (∑ σ : Fin N → Bool, if f (σ, c) ∈ BadU then (1 : ℕ) else 0) = BadU.card := by
        rw [← Finset.card_filter]
        exact Finset.card_bij (fun σ _ ↦ f (σ, c))
          (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)
          (fun _ _ _ _ h ↦ (hinv c).1 h)
          (fun τ hτ ↦ let ⟨σ, hσ⟩ := (hinv c).2 τ
            ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only at hσ; rwa [hσ]⟩, hσ⟩)
      simp [hcol]
    rw [heq, hDom_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [show (0 : ℝ) < (3 ^ n : ℝ) by positivity]
  have hslice_card (T : Finset (Fin n → Bool)) :
      ((Finset.univ.filter fun σ : Fin N → Bool ↦ consSlice isRight σ ∈ T).card : ℝ) =
        (T.card : ℝ) * ((2 ^ (N - n) : ℕ) : ℝ) := by
    let emb : Fin n ↪ Fin N :=
      ⟨fun i ↦ if isRight then ⟨n + i.1, by dsimp [N, atThreeDim]; omega⟩
               else ⟨i.1, by dsimp [N, atThreeDim]; omega⟩,
       fun i₁ i₂ h ↦ by
         have hv := congrArg Fin.val h
         cases isRight <;> simp at hv <;> exact Fin.ext (by omega)⟩
    let Rest := {l : Fin N // l ∉ Finset.univ.map emb}
    have hRest_card : Fintype.card Rest = N - n := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    let e : (Fin N → Bool) ≃ (Fin n → Bool) × (Rest → Bool) :=
      { toFun := fun σ ↦ (consSlice isRight σ, fun l ↦ σ l.1)
        invFun := fun ⟨μ, r⟩ l ↦
          if h : l ∈ Finset.univ.map emb then
            μ (Finset.mem_map.mp h).choose
          else r ⟨l, h⟩
        left_inv := fun σ ↦ funext fun l ↦ by
          dsimp only
          split_ifs with h
          · set i := (Finset.mem_map.mp h).choose
            have heq : emb i = l := (Finset.mem_map.mp h).choose_spec.2
            change consSlice isRight σ i = σ l
            rw [← heq]; cases isRight <;> rfl
          · rfl
        right_inv := fun ⟨μ, r⟩ ↦ Prod.ext
          (funext fun i ↦ by
            have hm : emb i ∈ Finset.univ.map emb := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
            have hch : (Finset.mem_map.mp hm).choose = i :=
              emb.injective (Finset.mem_map.mp hm).choose_spec.2
            have heval : (if h : emb i ∈ Finset.univ.map emb then
                μ (Finset.mem_map.mp h).choose else r ⟨emb i, h⟩) = μ i := by
              rw [dite_eq_left hm, hch]
            cases isRight <;> exact heval)
          (funext fun ⟨l, hl⟩ ↦ by simp [hl]) }
    have hbij : (Finset.univ.filter fun σ : Fin N → Bool ↦ consSlice isRight σ ∈ T).card =
        (T ×ˢ (Finset.univ : Finset (Rest → Bool))).card :=
      Finset.card_bij (fun σ _ ↦ e σ)
        (fun σ hσ ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hσ).2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun q hq ↦ ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (e (e.symm q)).1 ∈ T; rw [e.apply_symm_apply]
          exact (Finset.mem_product.mp hq).1⟩, e.apply_symm_apply q⟩)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      hRest_card, Nat.cast_mul]
  have h2N_split : (2 ^ N : ℝ) = (2 ^ n : ℝ) * ((2 ^ (N - n) : ℕ) : ℝ) := by
    have hnN : n ≤ N := by dsimp [N, atThreeDim]; omega
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show n + (N - n) = N by omega]
  have hmargA (f : Dom → (Fin N → Bool))
      (hinv : ∀ c : Fin n → Fin 3, Function.Bijective (fun σ ↦ f (σ, c))) :
      ((Finset.univ.filter fun p : Dom ↦ consSlice isRight (f p) ∈ BadA).card : ℝ) ≤
        (4 / 200 : ℝ) * (Fintype.card Dom : ℝ) := by
    let BadASlice : Finset (Fin N → Bool) :=
      Finset.univ.filter fun σ ↦ consSlice isRight σ ∈ BadA
    have heq : (Finset.univ.filter fun p : Dom ↦ consSlice isRight (f p) ∈ BadA).card =
        3 ^ n * BadASlice.card := by
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
      have hcol (c : Fin n → Fin 3) :
          (∑ σ : Fin N → Bool, if consSlice isRight (f (σ, c)) ∈ BadA then (1 : ℕ) else 0) =
            BadASlice.card := by
        rw [← Finset.card_filter]
        exact Finset.card_bij (fun σ _ ↦ f (σ, c))
          (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
          (fun _ _ _ _ h ↦ (hinv c).1 h)
          (fun τ hτ ↦ let ⟨σ, hσ⟩ := (hinv c).2 τ
            ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hτ' : consSlice isRight τ ∈ BadA := (Finset.mem_filter.mp hτ).2
              dsimp only at hσ; rwa [hσ]⟩, hσ⟩)
      simp [hcol]
    rw [heq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hslice_card BadA, hDom_card, h2N_split]
    have hmul := mul_le_mul_of_nonneg_right hBadA (by positivity : (0 : ℝ) ≤
      ((2 ^ (N - n) : ℕ) : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (3 ^ n : ℝ))
    linarith
  have hbij1 : ∀ c : Fin n → Fin 3, Function.Bijective (fun σ : Fin N → Bool ↦ σ) :=
    fun _ ↦ Function.bijective_id
  have hbij2 : ∀ c : Fin n → Fin 3,
      Function.Bijective (fun σ : Fin N → Bool ↦ consPartner isRight σ c) :=
    fun c ↦ Function.Involutive.bijective (consPartner_invol isRight c)
  let B1 := Finset.univ.filter fun p : Dom ↦ p.1 ∈ BadU
  let B2 := Finset.univ.filter fun p : Dom ↦ consPartner isRight p.1 p.2 ∈ BadU
  let B3 := Finset.univ.filter fun p : Dom ↦ consSlice isRight p.1 ∈ BadA
  let B4 := Finset.univ.filter fun p : Dom ↦
    consSlice isRight (consPartner isRight p.1 p.2) ∈ BadA
  let B5 := Finset.univ.filter fun p : Dom ↦
    (ab (cubeEquiv n (consSlice isRight p.1))).1 *
      (u (cubeEquiv N (consPartner isRight p.1 p.2))).1 ≠
    (ab (cubeEquiv n (consSlice isRight (consPartner isRight p.1 p.2)))).1 *
      (u (cubeEquiv N p.1)).1
  have hB5 : (B5.card : ℝ) ≤ (1 / 200 : ℝ) * (Fintype.card Dom : ℝ) := by
    have hp := (le_div_iff₀ hDom_pos).mp hcons
    change (199 / 200 : ℝ) * _ ≤ (countFin _ : ℝ) at hp
    let eD := Fintype.equivFin Dom
    let PassP : Dom → Prop := fun p ↦
      (ab (cubeEquiv n (consSlice isRight p.1))).1 *
        (u (cubeEquiv N (consPartner isRight p.1 p.2))).1 =
      (ab (cubeEquiv n (consSlice isRight (consPartner isRight p.1 p.2)))).1 *
        (u (cubeEquiv N p.1)).1
    have hcnt : countFin (fun r ↦ (buildConsistencyTest n isRight r).Pass q (concatThree a b γ)) =
        (Finset.univ.filter PassP).card := by
      rw [← countFin_equiv eD PassP]
      simp only [countFin_eq_card_filter]; congr 1; ext r
      cases isRight
      · have ha' : ∀ s, a s = ab s := fun s ↦ by simpa using hab_eq s
        simp only [buildConsistencyTest, Bool.false_eq_true, ↓reduceIte, LocalCqTest.pass_iff,
          CqOp.eval4_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          concatThree_atAPos, concatThree_atUPos, ha', hu_eq, PassP]
        rfl
      · have hb' : ∀ s, b s = ab s := fun s ↦ by simpa using hab_eq s
        simp only [buildConsistencyTest, ↓reduceIte, LocalCqTest.pass_iff,
          CqOp.eval4_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          concatThree_atBPos, concatThree_atUPos, hb', hu_eq, PassP]
        rfl
    have hp' : (199 / 200 : ℝ) * (Fintype.card Dom : ℝ) ≤ ((Finset.univ.filter PassP).card : ℝ) :=
      hcnt ▸ hp
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Dom))
      (p := PassP)
    rw [Finset.card_univ] at hpart
    have hpartR : ((Finset.univ.filter PassP).card : ℝ) + (B5.card : ℝ) = (Fintype.card Dom : ℝ) :=
      by exact_mod_cast hpart
    linarith
  set zSlice : Fin n → ℝ := fun i ↦
    if isRight then z ⟨n + i.1, by dsimp [N, atThreeDim]; omega⟩
    else z ⟨i.1, by dsimp [N, atThreeDim]; omega⟩
  have hzS (i : Fin n) : -1 < zSlice i := by dsimp [zSlice]; split_ifs <;> exact hz _
  let Agree : (Fin n → Fin 3) → Prop := fun μ ↦
    (∏ i : Fin n, (1 + α i) ^ ((μ i : ℤ) - 1)) =
    (∏ i : Fin n, (1 + zSlice i) ^ ((μ i : ℤ) - 1))
  let GoodDom := Finset.univ.filter fun p : Dom ↦
    Agree (fun i ↦ consBitDiff (consSlice isRight p.1 i) (p.2 i))
  have hcover : (Finset.univ : Finset Dom) ⊆ ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ GoodDom := by
    intro p _
    simp only [Finset.mem_union]
    by_cases h1 : p ∈ B1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    by_cases h2 : p ∈ B2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    by_cases h3 : p ∈ B3
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    by_cases h4 : p ∈ B4
    · exact Or.inl (Or.inl (Or.inr h4))
    by_cases h5 : p ∈ B5
    · exact Or.inl (Or.inr h5)
    right
    have e1 : (u (cubeEquiv N p.1)).1 = encodeShifted z p.1 := by simpa [B1, BadU] using h1
    have e2 : (u (cubeEquiv N (consPartner isRight p.1 p.2))).1 =
        encodeShifted z (consPartner isRight p.1 p.2) := by simpa [B2, BadU] using h2
    have e3 : (ab (cubeEquiv n (consSlice isRight p.1))).1 =
        encodeShifted α (consSlice isRight p.1) := by simpa [B3, BadA] using h3
    have e4 : (ab (cubeEquiv n (consSlice isRight (consPartner isRight p.1 p.2)))).1 =
        encodeShifted α (consSlice isRight (consPartner isRight p.1 p.2)) := by
      simpa [B4, BadA] using h4
    have e5 : (ab (cubeEquiv n (consSlice isRight p.1))).1 *
        (u (cubeEquiv N (consPartner isRight p.1 p.2))).1 =
      (ab (cubeEquiv n (consSlice isRight (consPartner isRight p.1 p.2)))).1 *
        (u (cubeEquiv N p.1)).1 := by simpa [B5] using h5
    rw [e1, e2, e3, e4] at e5
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (encodeShifted_cons_cross isRight α z hα hz p.1 p.2).mp e5⟩
  have hsum_card : (Fintype.card Dom : ℝ) ≤
      (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) + (B5.card : ℝ) +
      (GoodDom.card : ℝ) := by
    have hnat : Fintype.card Dom ≤
        B1.card + B2.card + B3.card + B4.card + B5.card + GoodDom.card := by
      calc Fintype.card Dom = (Finset.univ : Finset Dom).card := (Finset.card_univ).symm
        _ ≤ (((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ GoodDom).card := Finset.card_le_card hcover
        _ ≤ ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5).card + GoodDom.card := Finset.card_union_le _ _
        _ ≤ (((B1 ∪ B2) ∪ B3) ∪ B4).card + B5.card + GoodDom.card := by
            linarith [Finset.card_union_le (((B1 ∪ B2) ∪ B3) ∪ B4) B5]
        _ ≤ ((B1 ∪ B2) ∪ B3).card + B4.card + B5.card + GoodDom.card := by
            linarith [Finset.card_union_le ((B1 ∪ B2) ∪ B3) B4]
        _ ≤ (B1 ∪ B2).card + B3.card + B4.card + B5.card + GoodDom.card := by
            linarith [Finset.card_union_le (B1 ∪ B2) B3]
        _ ≤ B1.card + B2.card + B3.card + B4.card + B5.card + GoodDom.card := by
            linarith [Finset.card_union_le B1 B2]
    exact_mod_cast hnat
  have hGood_ge : (167 / 200 : ℝ) * (Fintype.card Dom : ℝ) ≤ (GoodDom.card : ℝ) := by
    linarith [hmargU Prod.fst hbij1, hmargU (fun p ↦ consPartner isRight p.1 p.2) hbij2,
      hmargA Prod.fst hbij1, hmargA (fun p ↦ consPartner isRight p.1 p.2) hbij2, hB5]
  have hGood_eq : (GoodDom.card : ℝ) =
      (2 ^ N : ℝ) * ((Finset.univ.filter Agree).card : ℝ) := by
    have := card_consDiff_filter isRight Agree
    change GoodDom.card = 2 ^ N * _ at this
    rw [this]; push_cast; rfl
  have hAgree_ge : (167 / 200 : ℝ) * (3 ^ n : ℝ) ≤ ((Finset.univ.filter Agree).card : ℝ) := by
    rw [hGood_eq, hDom_card] at hGood_ge
    have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
    nlinarith
  by_contra hne
  have hAgree_le := trit_signed_prod_agree_le (α := α) (β := zSlice) hα hzS hne
  change ((Finset.univ.filter Agree).card : ℝ) ≤ (1 / 3 : ℝ) * (3 ^ n : ℝ) at hAgree_le
  have h3_pos : (0 : ℝ) < (3 ^ n : ℝ) := by positivity
  nlinarith

/-- **Lemma 23 (`lem:edgetest`, `main.tex` L1071–1091)**: for `0 < q ≤ 1 / 12` and any
`V ∈ 𝒫(C(q)_{[1/2, 2]}^{2n})` with Lemma-13 system `sys`, if `(a, b, γ)` takes values in
`[1/2, 2]` and passes the 5-way assignment test `buildEdgeTest sys` with probability at least
`999 / 1000`, then there exist `x, y ∈ [1/2, 2]^n` with `(x, y) ∈ V` such that `a` agrees with
`σ ↦ ∏_i (1 + q x_i)^{σ_i}` on at least `(49 / 50) · 2^n` (i.e., `1/50`-close) of `σ ∈ {0, 1}^n`
and `b` agrees with `σ ↦ ∏_i (1 + q y_i)^{σ_i}` on at least `(49 / 50) · 2^n` of `σ ∈ {0, 1}^n`. -/
theorem assignment_test_soundness {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq12 : q ≤ 1 / 12)
    {V : (Fin (2 * n) → RealBox) → Prop}
    {sys : ThreeConstraintSystem (atThreeDim n)}
    (hsys_sound : ∀ (w : Fin (2 * n) → ℝ) (y : Fin (threeConvAux (2 * n)) → ℝ),
      sys.SatisfiedBy q (appendFin w y) →
      ∃ hw : ∀ i : Fin (2 * n), inRealBox (q⁻¹ * w i), V (fun i ↦ ⟨q⁻¹ * w i, hw i⟩))
    (hsys_box : ∀ z : Fin (atThreeDim n) → ℝ, sys.SatisfiedBy q z → ∀ l, |z l| ≤ 6 * q)
    (a b : Fin (2 ^ n) → RealBox) (γ : Fin (atAux n) → RealBox)
    (hpass : 999 / 1000 ≤
      LocalCqTest.passProb q (buildEdgeTest sys) (concatThree a b γ)) :
    ∃ x y : Fin n → RealBox, V (appendTwo x y) ∧
      (49 / 50 : ℝ) * (2 ^ n : ℝ) ≤
        ((Finset.univ.filter fun μ : Fin n → Bool ↦
          (a (cubeEquiv n μ)).1 = encodeShifted (fun i ↦ q * (x i).1) μ).card : ℝ) ∧
      (49 / 50 : ℝ) * (2 ^ n : ℝ) ≤
        ((Finset.univ.filter fun μ : Fin n → Bool ↦
          (b (cubeEquiv n μ)).1 = encodeShifted (fun i ↦ q * (y i).1) μ).card : ℝ) := by
  classical
  set buf : Fin (atWin n) → RealBox := concatThree a b γ
  have hm : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hRL : 0 < 2 * linTestHalfR (2 ^ n) n n := Nat.mul_pos (by decide) (linTestHalfR_pos hm n n)
  have hRC : 0 < ctRand (atThreeDim n) := ctRand_pos _
  have hRCons : 0 < Fintype.card ((Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)) := by
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  set b0 := mkUnifLinearTest hm le_rfl true (cubeZeroIdx n) (atAPos n) (atL1Pos n)
    (inputCodeMatrix n)
  set b1 := mkUnifLinearTest hm le_rfl true (cubeZeroIdx n) (atBPos n) (atL2Pos n)
    (inputCodeMatrix n)
  set b2 : Fin (ctRand (atThreeDim n)) → LocalCqTest (atWin n) :=
    fun r ↦ (buildConstraintTest sys r).map (atCtPos n)
  set b3 := buildConsistencyTest n false
  set b4 := buildConsistencyTest n true
  have hmix : LocalCqTest.passProb q (buildEdgeTest sys) buf =
      (LocalCqTest.passProb q b0 buf + LocalCqTest.passProb q b1 buf +
       LocalCqTest.passProb q b2 buf + LocalCqTest.passProb q b3 buf +
       LocalCqTest.passProb q b4 buf) / 5 := by
    change LocalCqTest.passProb q (mixLocalTests (by decide : 0 < 5) _) buf = _
    rw [passProb_mixLocalTests (W := atWin n) (b := 5) (L := atBranchR n)
      (by decide) (atBranchR_pos n)]
    have hsum5 : ∀ f : Fin 5 → ℝ, ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f ↦ by
      simp [Fin.sum_univ_succ]; ring
    rw [hsum5]
    simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, Fin.val_two]
    have v3 : (3 : Fin 5).1 = 3 := rfl
    have v4 : (4 : Fin 5).1 = 4 := rfl
    simp only [v3, v4, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0),
      (by decide : (2 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1),
      (by decide : (3 : ℕ) ≠ 2), (by decide : (4 : ℕ) ≠ 0), (by decide : (4 : ℕ) ≠ 1),
      (by decide : (4 : ℕ) ≠ 2), (by decide : (4 : ℕ) ≠ 3)]
    rw [passProb_liftLocalTests (atBranchR_pos n) hRL (rl_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRL (rl_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRC (rc_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRCons (rcons_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRCons (rcons_dvd_atBranchR n)]
    norm_num; rfl
  have l0 := LocalCqTest.passProb_le_one q b0 buf
  have l1 := LocalCqTest.passProb_le_one q b1 buf
  have l2 := LocalCqTest.passProb_le_one q b2 buf
  have l3 := LocalCqTest.passProb_le_one q b3 buf
  have l4 := LocalCqTest.passProb_le_one q b4 buf
  rw [hmix] at hpass
  have p0 : 1 - (1 / 200 : ℝ) ≤ LocalCqTest.passProb q b0 buf := by linarith
  have p1 : 1 - (1 / 200 : ℝ) ≤ LocalCqTest.passProb q b1 buf := by linarith
  have p2 : 1 - (1 / 200 : ℝ) ≤ LocalCqTest.passProb q b2 buf := by linarith
  have p3 : 199 / 200 ≤ LocalCqTest.passProb q b3 buf := by linarith
  have p4 : 199 / 200 ≤ LocalCqTest.passProb q b4 buf := by linarith
  -- Decode `a` and `b` via Lemma 18.
  have hdec_input (ab : Fin (2 ^ n) → RealBox) (L : Fin (linTestAux n n) → RealBox)
      (hp : 1 - (1 / 200 : ℝ) ≤ linearTestPassProb (linTestK2 n) (inputCodeMatrix n)
        (fun s ↦ Real.log (ab s).1) (fun x ↦ Real.log (L (gridEmbed le_rfl x)).1)) :
      ∃ α : Fin n → ℝ, (∀ i, -1 < α i) ∧
        (49 / 50 : ℝ) * (2 ^ n : ℝ) ≤
          ((Finset.univ.filter fun μ : Fin n → Bool ↦
            (ab (cubeEquiv n μ)).1 = encodeShifted α μ).card : ℝ) := by
    obtain ⟨g, hg⟩ := linear_test_soundness le_rfl le_rfl (inputCodeMatrix n)
      (fun s ↦ Real.log (ab s).1) (fun x ↦ Real.log (L (gridEmbed le_rfl x)).1)
      (inputCodeMatrix_rowL1_le n) (by norm_num) (by norm_num) hp
    let α : Fin n → ℝ := fun i ↦ Real.exp (g i) - 1
    have hα (i : Fin n) : -1 < α i := by dsimp [α]; linarith [Real.exp_pos (g i)]
    refine ⟨α, hα, ?_⟩
    have hsum_eq (μ : Fin n → Bool) :
        (∑ i : Fin n, inputCodeMatrix n (cubeEquiv n μ) i • g i) =
          Real.log (encodeShifted α μ) := by
      rw [log_encodeShifted hα]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [inputCodeMatrix, Equiv.symm_apply_apply, α, add_sub_cancel, Real.log_exp]
      split_ifs <;> simp
    have hbij : (Finset.univ.filter fun s : Fin (2 ^ n) ↦
        Real.log (ab s).1 = ∑ i : Fin n, inputCodeMatrix n s i • g i).card =
        (Finset.univ.filter fun μ : Fin n → Bool ↦
          (ab (cubeEquiv n μ)).1 = encodeShifted α μ).card :=
      Finset.card_bij (fun s _ ↦ (cubeEquiv n).symm s)
        (fun s hs ↦ by
          have heq := (Finset.mem_filter.mp hs).2
          set μ := (cubeEquiv n).symm s
          rw [show s = cubeEquiv n μ from (Equiv.apply_symm_apply _ s).symm, hsum_eq μ] at heq
          have hexp := congrArg Real.exp heq
          rw [Real.exp_log (ab (cubeEquiv n μ)).pos,
              Real.exp_log (encodeShifted_pos hα μ)] at hexp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexp⟩)
        (fun _ _ _ _ h ↦ (cubeEquiv n).symm.injective h)
        (fun μ hμ ↦ ⟨cubeEquiv n μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hsum_eq μ, (Finset.mem_filter.mp hμ).2]⟩, Equiv.symm_apply_apply _ μ⟩)
    rw [← hbij]
    have hg' : (1 - 4 * (1 / 200 : ℝ)) * (2 ^ n : ℝ) ≤
        ((Finset.univ.filter fun s : Fin (2 ^ n) ↦
          Real.log (ab s).1 = ∑ j : Fin n, inputCodeMatrix n s j • g j).card : ℝ) := by
      simpa using hg
    linarith
  rw [passProb_mkUnifLinearTest_mul] at p0 p1
  simp only [buf, concatThree_atAPos, concatThree_atBPos, concatThree_atL1Pos,
    concatThree_atL2Pos] at p0 p1
  obtain ⟨α, hα, ha_close⟩ := hdec_input a (unpackL1 γ) p0
  obtain ⟨β, hβ, hb_close⟩ := hdec_input b (unpackL2 γ) p1
  -- Decode `u` via Lemma 20 (`constraint_test_soundness`).
  rw [LocalCqTest.passProb_map] at p2
  have hct_eq : (fun i ↦ buf (atCtPos n i)) =
      packConstraintBuf (unpackU γ) (unpackA1 γ) (unpackA2 γ) := by
    rw [← unpackCt_eq_pack]; funext i; exact concatThree_atCtPos a b γ i
  rw [hct_eq] at p2
  obtain ⟨z, hz_sat, hu_close⟩ := constraint_test_soundness sys (by linarith)
    (unpackU γ) (unpackA1 γ) (unpackA2 γ) (ε := 1 / 200) (by norm_num) p2
  have hz_gt (l : Fin (atThreeDim n)) : -1 < z l := by
    have := (abs_le.mp (hsys_box z hz_sat l)).1; linarith
  have hu_close' : (188 / 200 : ℝ) * (2 ^ atThreeDim n : ℝ) ≤
      ((Finset.univ.filter fun σ : Fin (atThreeDim n) → Bool ↦
        (unpackU γ (cubeEquiv (atThreeDim n) σ)).1 = encodeShifted z σ).card : ℝ) := by
    linarith
  -- Consistency tests force `α = z[0..n)` and `β = z[n..2n)`.
  have hα_eq : α = fun i : Fin n ↦ z ⟨i.1, by unfold atThreeDim; omega⟩ := by
    simpa using consistency_forces_eq false a (unpackU γ) a b γ
      (fun s ↦ concatThree_atAPos a b γ s) (fun _ ↦ rfl) hα hz_gt ha_close hu_close' p3
  have hβ_eq : β = fun i : Fin n ↦ z ⟨n + i.1, by unfold atThreeDim; omega⟩ := by
    simpa using consistency_forces_eq true b (unpackU γ) a b γ
      (fun s ↦ concatThree_atBPos a b γ s) (fun _ ↦ rfl) hβ hz_gt hb_close hu_close' p4
  -- Project `z ∈ V'` back to `(x, y) ∈ V` via Lemma 13 soundness.
  let w : Fin (2 * n) → ℝ := fun i ↦ z ⟨i.1, by unfold atThreeDim; omega⟩
  let zAux : Fin (threeConvAux (2 * n)) → ℝ :=
    fun j ↦ z ⟨2 * n + j.1, by unfold atThreeDim; omega⟩
  have hz_app : appendFin w zAux = z := by
    funext l; rw [appendFin_eq_dite]; unfold w zAux
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  obtain ⟨hw_box, hVw⟩ := hsys_sound w zAux (hz_app.symm ▸ hz_sat)
  let x : Fin n → RealBox := fun i ↦ ⟨q⁻¹ * w ⟨i.1, by omega⟩, hw_box ⟨i.1, by omega⟩⟩
  let y : Fin n → RealBox := fun i ↦ ⟨q⁻¹ * w ⟨n + i.1, by omega⟩, hw_box ⟨n + i.1, by omega⟩⟩
  have hxy_eq : appendTwo x y = fun i : Fin (2 * n) ↦ ⟨q⁻¹ * w i, hw_box i⟩ := by
    funext i; unfold appendTwo x y
    split_ifs with h
    · rfl
    · apply Subtype.ext; dsimp; congr 2; ext; dsimp; omega
  have hqx : (fun i : Fin n ↦ q * (x i).1) = α := by
    rw [hα_eq]; funext i; dsimp [x, w]; rw [mul_inv_cancel_left₀ hq0.ne']
  have hqy : (fun i : Fin n ↦ q * (y i).1) = β := by
    rw [hβ_eq]; funext i; dsimp [y, w]; rw [mul_inv_cancel_left₀ hq0.ne']
  exact ⟨x, y, hxy_eq.symm ▸ hVw, hqx.symm ▸ ha_close, hqy.symm ▸ hb_close⟩

/-- Concrete uniform `LocalCqTest`-valued assignment tester for ANY index family `CIdx` whose
constraints belong to `conjClosure (liftConstraintSet (constraintSetCq q) (2 * n))`, for every
`0 < q ≤ assignmentTesterQ0 n` (`main.tex`, **Lemma 7 / `lem:main`**). -/
noncomputable def cqEdgeTests {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq : q ≤ assignmentTesterQ0 n)
    {CIdx : Type*} (evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop)
    (hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)))
    (c : CIdx) : Fin (atRand n) → LocalCqTest (atWin n) :=
  have hhalf : q ≤ 1 / 2 := (assignmentTesterQ0_eight_n_le n hq0 hq).2.1
  buildEdgeTest (three_constraint_conversion (2 * n) hq0 hhalf (hmem c)).choose

/-- Canonical `AssignmentTester` instance proving **Lemma 7 (`lem:main`, `main.tex` L408 & L1010)**:
length `ℓ = 4`, error threshold `ζ = 1 / 1000`, code distance `δ = 1 / 2`, blow-up `k = 2^n`,
uniform auxiliary size `atAux n` and randomness `atRand n` depending **only on `n`**, output
alphabet `RealBox = [1/2, 2]`, and output constraint set `liftConstraintSet (constraintSetCq q) 4`.
Every local test is directly `op.eval4 q` for `op = (cqEdgeTests ... c r).op`. -/
@[expose]
noncomputable def cqAssignmentTester (n : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq : q ≤ assignmentTesterQ0 n) {CIdx : Type*}
    (evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop)
    (hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n))) :
    AssignmentTester (Fin n → RealBox) RealBox CIdx (ℓ := 4) evalC
      (liftConstraintSet (constraintSetCq q) 4) where
  k := 2 ^ n
  hk := Nat.one_le_pow _ _ (by decide)
  m := atAux n
  R := atRand n
  hR := atRand_pos n
  hℓ := by decide
  ζ := 1 / 1000
  hζ := by norm_num
  δ := 1 / 2
  hδ := by norm_num
  encode := encodeRealTuple q
  dist_encode _ _ hxy := by
    simpa using dist_encodeRealTuple hq0 (assignmentTesterQ0_eight_n_le n hq0 hq).1 hxy
  query c r := (cqEdgeTests hq0 hq evalC hmem c r).idx
  testSet c r := {v : Fin 4 → RealBox | (cqEdgeTests hq0 hq evalC hmem c r).op.eval4 q v}
  testSet_mem c r := CqOp.eval4_mem_lift4 q _
  complete c x y hxy := by
    classical
    rcases assignmentTesterQ0_eight_n_le n hq0 hq with ⟨h8, hhalf, hL_bd⟩
    have hconv := (three_constraint_conversion (2 * n) hq0 hhalf (hmem c)).choose_spec
    set sys := (three_constraint_conversion (2 * n) hq0 hhalf (hmem c)).choose
    have hVxy : evalC c (fun i ↦ appendTwo x y ⟨i.1, by omega⟩)
        (fun i ↦ appendTwo x y ⟨n + i.1, by omega⟩) := by
      simpa using hxy
    obtain ⟨yAux, _, hz_sat⟩ := hconv.1 (appendTwo x y) hVxy
    let z : Fin (atThreeDim n) → ℝ :=
      appendFin (fun i : Fin (2 * n) ↦ q * (appendTwo x y i).1) yAux
    obtain ⟨hu, A₁, A₂, _, hct_prob⟩ :=
      constraint_test_satisfying sys hq0 hq hz_sat (hconv.2.2 z hz_sat)
    let u : Fin (2 ^ atThreeDim n) → RealBox :=
      fun s ↦ ⟨encodeShifted z ((cubeEquiv _).symm s), hu _⟩
    let ctBuf := packConstraintBuf u A₁ A₂
    -- Build auxiliary grid tables `L₁` for `x` and `L₂` for `y`.
    have hq_le12 : q ≤ 1 / 12 := by
      calc q ≤ assignmentTesterQ0 n := hq
        _ = (2 : ℝ) ^ (-(assignmentTesterK0 n : ℤ)) := assignmentTesterQ0_eq n
        _ ≤ (2 : ℝ) ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num)
            (by have := twenty_le_assignmentTesterK0 n; omega)
        _ ≤ 1 / 12 := by norm_num
    have hmkL (v : Fin n → RealBox) :
        ∃ L : Fin (linTestAux n n) → RealBox,
          linearTestPassProb (linTestK2 n) (inputCodeMatrix n)
            (fun s ↦ Real.log (encodeRealTuple q v s).1)
            (fun p ↦ Real.log (L (gridEmbed le_rfl p)).1) = 1 := by
      let g : Fin n → ℝ := fun i ↦ Real.log (1 + q * (v i).1)
      have hg_abs (i : Fin n) : |g i| ≤ 4 * q := by
        have hqv : |q * (v i).1| ≤ 2 * q := by
          rw [abs_of_nonneg (mul_nonneg hq0.le (v i).pos.le)]
          have := (v i).2.2; nlinarith
        exact (abs_log_one_add_le (hqv.trans (by linarith))).trans (by linarith)
      have hbox (p : Grid n (linTestK1 n n)) :
          inRealBox (Real.exp (affineCodeword (linTestK1 n n) g 0 p)) := by
        refine inRealBox_exp_of_abs_le ?_
        change |(0 : ℝ) + ∑ i : Fin n, ((p i : ℕ) : ℤ) • g i| ≤ 1 / 2
        simp only [zero_add, zsmul_eq_mul, Int.cast_natCast]
        calc |∑ i : Fin n, (p i : ℝ) * g i|
            ≤ ∑ i : Fin n, |(p i : ℝ) * g i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (linTestK1 n n : ℝ) * (4 * q) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hpi : ((p i : ℕ) : ℝ) ≤ (linTestK1 n n : ℝ) := by
                exact_mod_cast Nat.le_of_lt_succ (p i).2
              exact mul_le_mul hpi (hg_abs i) (abs_nonneg _) (by positivity)
          _ = (n : ℝ) * (linTestK1 n n : ℝ) * (4 * q) := by simp [mul_assoc]
          _ ≤ 1 / 2 := hL_bd
      let L : Fin (linTestAux n n) → RealBox :=
        packGridTable le_rfl (fun p ↦ ⟨Real.exp (affineCodeword _ g 0 p), hbox p⟩)
      refine ⟨L, ?_⟩
      have hu_eq : (fun s ↦ Real.log (encodeRealTuple q v s).1) =
          fun s ↦ ∑ i : Fin n, inputCodeMatrix n s i • g i := funext fun s ↦ by
        rw [encodeRealTuple_val hq0.le h8,
          log_encodeShifted (fun i ↦ by linarith [mul_pos hq0 (v i).pos])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [inputCodeMatrix, g]; split_ifs <;> simp
      have hL_eq : (fun p ↦ Real.log (L (gridEmbed le_rfl p)).1) =
          affineCodeword (linTestK1 n n) g 0 := funext fun p ↦ by simp [L, Real.log_exp]
      rw [hu_eq, hL_eq]
      exact linearTestPassProb_eq_one_of_affine _ _ g 0
    obtain ⟨L₁, hL₁⟩ := hmkL x
    obtain ⟨L₂, hL₂⟩ := hmkL y
    let γ := packAtAux ctBuf L₁ L₂
    refine ⟨γ, ?_⟩
    set buf : Fin (atWin n) → RealBox := concatThree (encodeRealTuple q x) (encodeRealTuple q y) γ
    refine LocalCqTest.forall_pass_of_passProb_eq_one (atRand_pos n) (q := q)
      (tests := cqEdgeTests hq0 hq evalC hmem c) (buf := buf) ?_
    have hz_gt (l : Fin (atThreeDim n)) : -1 < z l := by
      have := (abs_le.mp (hconv.2.2 z hz_sat l)).1; linarith
    have hz_left (i : Fin n) : z ⟨i.1, by unfold atThreeDim; omega⟩ = q * (x i).1 := by
      have h1 : i.1 < 2 * n := by omega
      simp [z, appendFin_eq_dite, appendTwo, h1, i.2]
    have hz_right (i : Fin n) : z ⟨n + i.1, by unfold atThreeDim; omega⟩ = q * (y i).1 := by
      have h1 : n + i.1 < 2 * n := by omega
      have hn : ¬ n + i.1 < n := by omega
      simp [z, appendFin_eq_dite, appendTwo, h1, hn]
    have hcons_one (isRight : Bool) :
        LocalCqTest.passProb q (buildConsistencyTest n isRight) buf = 1 := by
      have hpos : 1 ≤ Fintype.card ((Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)) := by
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      refine LocalCqTest.passProb_eq_one_of_forall hpos _ _ _ fun r ↦ ?_
      set p := (Fintype.equivFin ((Fin (atThreeDim n) → Bool) × (Fin n → Fin 3))).symm r
      have hu_val (σ : Fin (atThreeDim n) → Bool) :
          (buf (atUPos n (cubeEquiv (atThreeDim n) σ))).1 = encodeShifted z σ := by
        simp only [buf, concatThree_atUPos]
        have hlt : (cubeEquiv (atThreeDim n) σ).1 < ctTotalVars (atThreeDim n) := by
          have := (cubeEquiv (atThreeDim n) σ).2; rw [ctTotalVars_eq]; omega
        simp [unpackU, γ, packAtAux, hlt, ctBuf, packConstraintBuf_eq_dite,
          (cubeEquiv (atThreeDim n) σ).2, u]
      cases isRight
      · simp only [buildConsistencyTest, Bool.false_eq_true, ↓reduceIte, LocalCqTest.pass_iff,
          CqOp.eval4_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show (Fintype.equivFin _).symm r = p from rfl, hu_val,
          buf, concatThree_atAPos, encodeRealTuple_val hq0.le h8, Equiv.symm_apply_apply]
        exact (encodeShifted_cons_cross false (fun i ↦ q * (x i).1) z
          (fun i ↦ by linarith [mul_pos hq0 (x i).pos]) hz_gt p.1 p.2).mpr
          (Finset.prod_congr rfl fun i _ ↦ by simp [hz_left i])
      · simp only [buildConsistencyTest, ↓reduceIte, LocalCqTest.pass_iff,
          CqOp.eval4_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show (Fintype.equivFin _).symm r = p from rfl, hu_val,
          buf, concatThree_atBPos, encodeRealTuple_val hq0.le h8, Equiv.symm_apply_apply]
        exact (encodeShifted_cons_cross true (fun i ↦ q * (y i).1) z
          (fun i ↦ by linarith [mul_pos hq0 (y i).pos]) hz_gt p.1 p.2).mpr
          (Finset.prod_congr rfl fun i _ ↦ by simp [hz_right i])
    have hm : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hRL : 0 < 2 * linTestHalfR (2 ^ n) n n := Nat.mul_pos (by decide) (linTestHalfR_pos hm n n)
    have hRC : 0 < ctRand (atThreeDim n) := ctRand_pos _
    have hRCons : 0 < Fintype.card ((Fin (atThreeDim n) → Bool) × (Fin n → Fin 3)) := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    change LocalCqTest.passProb q (mixLocalTests (by decide : 0 < 5) _) buf = 1
    rw [passProb_mixLocalTests (W := atWin n) (b := 5) (L := atBranchR n)
      (by decide) (atBranchR_pos n)]
    have hsum5 : ∀ f : Fin 5 → ℝ, ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f ↦ by
      simp [Fin.sum_univ_succ]; ring
    rw [hsum5]
    have v3 : (3 : Fin 5).1 = 3 := rfl
    have v4 : (4 : Fin 5).1 = 4 := rfl
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, v3, v4, ↓reduceIte,
      (by decide : (1 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
      (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2),
      (by decide : (4 : ℕ) ≠ 0), (by decide : (4 : ℕ) ≠ 1), (by decide : (4 : ℕ) ≠ 2),
      (by decide : (4 : ℕ) ≠ 3)]
    rw [passProb_liftLocalTests (atBranchR_pos n) hRL (rl_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRL (rl_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRC (rc_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRCons (rcons_dvd_atBranchR n),
        passProb_liftLocalTests (atBranchR_pos n) hRCons (rcons_dvd_atBranchR n),
        passProb_mkUnifLinearTest_mul, passProb_mkUnifLinearTest_mul,
        LocalCqTest.passProb_map, hcons_one false, hcons_one true]
    simp only [buf, concatThree_atAPos, concatThree_atBPos, concatThree_atL1Pos,
      concatThree_atL2Pos, concatThree_atCtPos, γ, unpackL1_packAtAux, unpackL2_packAtAux,
      unpackCt_packAtAux]
    have hct' : LocalCqTest.passProb q
        (buildConstraintTest (three_constraint_conversion (2 * n) hq0 hhalf (hmem c)).choose)
        (fun i ↦ ctBuf i) = 1 := hct_prob
    rw [hL₁, hL₂, hct']; norm_num
  sound c a b γ hcnt := by
    classical
    rcases assignmentTesterQ0_eight_n_le n hq0 hq with ⟨h8, hhalf, _⟩
    have hq12 : q ≤ 1 / 12 := by
      calc q ≤ assignmentTesterQ0 n := hq
        _ = (2 : ℝ) ^ (-(assignmentTesterK0 n : ℤ)) := assignmentTesterQ0_eq n
        _ ≤ (2 : ℝ) ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num)
            (by have := twenty_le_assignmentTesterK0 n; omega)
        _ ≤ 1 / 12 := by norm_num
    have hconv := (three_constraint_conversion (2 * n) hq0 hhalf (hmem c)).choose_spec
    set sys := (three_constraint_conversion (2 * n) hq0 hhalf (hmem c)).choose
    have hpass : 999 / 1000 ≤
        LocalCqTest.passProb q (buildEdgeTest sys) (concatThree a b γ) := by
      have hRpos : (0 : ℝ) < (atRand n : ℝ) := Nat.cast_pos.mpr (atRand_pos n)
      rw [LocalCqTest.passProb_eq_countFin_div]
      rw [le_div_iff₀ hRpos]
      have hcnt' : (1 - (1 / 1000 : ℝ)) * (atRand n : ℝ) ≤
          (countFin (fun r ↦ (buildEdgeTest sys r).Pass q (concatThree a b γ)) : ℝ) := hcnt
      linarith
    obtain ⟨x, y, hVxy, ha_cl, hb_cl⟩ := assignment_test_soundness
      (V := fun w ↦ evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩))
      hq0 hq12 hconv.2.1 hconv.2.2 a b γ hpass
    have heval : evalC c x y := by simpa using hVxy
    have hdiff_lt (ab : Fin (2 ^ n) → RealBox) (v : Fin n → RealBox)
        (hcl : (49 / 50 : ℝ) * (2 ^ n : ℝ) ≤
          ((Finset.univ.filter fun μ : Fin n → Bool ↦
            (ab (cubeEquiv n μ)).1 = encodeShifted (fun i ↦ q * (v i).1) μ).card : ℝ)) :
        (tupleDiffCount ab (encodeRealTuple q v) : ℝ) < ((1 / 2 : ℝ) / 2) * ((2 ^ n : ℕ) : ℝ) := by
      rw [tupleDiffCount_eq_card_filter]
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ n)))) (p := fun s ↦ ab s = encodeRealTuple q v s)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      have heq_card : (Finset.univ.filter fun s ↦ ab s = encodeRealTuple q v s).card =
          (Finset.univ.filter fun μ : Fin n → Bool ↦
            (ab (cubeEquiv n μ)).1 = encodeShifted (fun i ↦ q * (v i).1) μ).card :=
        Finset.card_bij (fun s _ ↦ (cubeEquiv n).symm s)
          (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have he := congrArg Subtype.val (Finset.mem_filter.mp hs).2
            rw [encodeRealTuple_val hq0.le h8] at he
            simpa using he⟩)
          (fun _ _ _ _ h ↦ (cubeEquiv n).symm.injective h)
          (fun μ hμ ↦ ⟨cubeEquiv n μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
            rw [encodeRealTuple_val hq0.le h8, Equiv.symm_apply_apply]
            exact (Finset.mem_filter.mp hμ).2)⟩, Equiv.symm_apply_apply _ μ⟩)
      rw [heq_card] at hp
      have hpR : ((Finset.univ.filter fun μ : Fin n → Bool ↦
          (ab (cubeEquiv n μ)).1 = encodeShifted (fun i ↦ q * (v i).1) μ).card : ℝ) +
          ((Finset.univ.filter fun s ↦ ab s ≠ encodeRealTuple q v s).card : ℝ) = (2 ^ n : ℝ) := by
        exact_mod_cast hp
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      push_cast; nlinarith
    exact ⟨x, y, heval, hdiff_lt a x ha_cl, hdiff_lt b y hb_cl⟩

private lemma appendTwo_eta {n : ℕ} (w : Fin (2 * n) → RealBox) :
    appendTwo (fun i : Fin n ↦ w ⟨i.1, by omega⟩) (fun i : Fin n ↦ w ⟨n + i.1, by omega⟩) = w := by
  funext j; unfold appendTwo
  split_ifs with h
  · rfl
  · exact congrArg w (Fin.ext (by dsimp; omega))

/-- **Lemma 7 (`lem:main`, `main.tex` L408–410 & L1010–1095)**: for each `n : ℕ` and all
sufficiently small `q > 0` (`0 < q ≤ assignmentTesterQ0 n`), there is an assignment tester for
`𝒫(C(q)_{[1/2, 2]}^{2n})` over `[1/2, 2]^n` with query length `ℓ = 4`, error threshold
`ζ = 1 / 1000`, relative code distance `δ = 1 / 2`, output alphabet `Γ = [1/2, 2]`, output
constraint set `D = C(q)_{[1/2, 2]}^4`, and randomness `atRand n` depending only on `n`. -/
theorem cq_assignment_tester (n : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ {q : ℝ}, (hq0 : 0 < q) → (hq : q ≤ q₀) →
      let CIdx := {V : (Fin (2 * n) → RealBox) → Prop //
        V ∈ conjClosure (liftConstraintSet (constraintSetCq q) (2 * n))}
      let evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop :=
        fun c x y ↦ c.1 (appendTwo x y)
      ∃ T : AssignmentTester (Fin n → RealBox) RealBox CIdx (ℓ := 4) evalC
          (liftConstraintSet (constraintSetCq q) 4),
        T.ζ = 1 / 1000 ∧ T.δ = 1 / 2 ∧ T.k = 2 ^ n ∧ T.m = atAux n ∧ T.R = atRand n := by
  refine ⟨assignmentTesterQ0 n, assignmentTesterQ0_pos n, fun hq0 hq ↦ ?_⟩
  refine ⟨cqAssignmentTester n hq0 hq _ (fun c ↦ ?_), rfl, rfl, rfl, rfl, rfl⟩
  simpa only [appendTwo_eta] using c.2

/-- Algebraic-subfield subset decoding for `cqAssignmentTester` (`main.tex` L1114–1119): whenever
`q ∈ A(d)` (in particular for every rational `q ∈ ℚ`), `cqAssignmentTester` subset-decodes
`(RealBoxAlg d)^n` from `RealBoxAlg d`. -/
theorem cqAssignmentTester_subsetDecoding (n d : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq : q ≤ assignmentTesterQ0 n) (hq_alg : q ∈ algebraicSubfield d)
    {CIdx : Type*} (evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop)
    (hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n))) :
    (cqAssignmentTester n hq0 hq evalC hmem).SubsetDecoding
      {x : Fin n → RealBox | ∀ i, x i ∈ RealBoxAlg d} (RealBoxAlg d) := by
  intro b x hb hclose
  have h8 := (assignmentTesterQ0_eight_n_le n hq0 hq).1
  have hlt : (tupleDiffCount b (encodeRealTuple q x) : ℝ) < (1 / 2 : ℝ) * (2 ^ n : ℝ) := by
    change (tupleDiffCount b (encodeRealTuple q x) : ℝ) <
      ((1 / 2 : ℝ) / 2) * ((2 ^ n : ℕ) : ℝ) at hclose
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    push_cast at hclose; linarith
  exact subsetDecoding_encodeRealTuple hq0 h8 hq_alg hb hlt

/-! ### Corollary 8 (`cor:step3`) and Lemma 24: Step 3 Alphabet Reduction -/

/-- Step 3 soundness constant `η₃ = 1 / 5000 = (1 / 1000) / (4 + 1)` (`main.tex` L420). -/
@[expose]
noncomputable def step3Eta : ℝ := 1 / 5000

theorem step3Eta_pos : 0 < step3Eta := by unfold step3Eta; norm_num

/-- Every edge of `composeGraph G₂ cEdge (cqAssignmentTester ...)` is directly described by a
single `(op : CqOp, idx : Fin 4 → Fin 8)` atom in `C(q)_{[1/2, 2]}^8`. -/
noncomputable def composedCqAtom {E CIdx : Type*} {n : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ assignmentTesterQ0 n)
    (evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop)
    (hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)))
    (cEdge : E → CIdx) (er : ComposedEdge E (atRand n) 4) : CqOp × (Fin 4 → Fin 8) :=
  match er.2.2 with
  | none => ((cqEdgeTests hq0 hq evalC hmem (cEdge er.1) er.2.1).op, fun j ↦ ⟨j.1, by omega⟩)
  | some j => (.eqxy, ![⟨j.1, by omega⟩, 4, 0, 0])

theorem composeGraph_cq_constraints {V E CIdx : Type*} {n : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ assignmentTesterQ0 n)
    (G₂ : ConstraintGraph V E (Fin n → RealBox))
    (evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop)
    (hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)))
    (cEdge : E → CIdx) :
    TupleGraphHasConstraintsIn (composeGraph G₂ cEdge (cqAssignmentTester n hq0 hq evalC hmem))
      (liftConstraintSet (constraintSetCq q) 8) := by
  intro ⟨e, r, o⟩
  cases o with
  | none =>
    exact ⟨(cqEdgeTests hq0 hq evalC hmem (cEdge e) r).op.eval4 q,
      CqOp.eval4_mem_constraintSetCq q _, fun j ↦ ⟨j.1, by omega⟩, fun _ ↦ Iff.rfl⟩
  | some j =>
    exact ⟨CqOp.eqxy.eval4 q, CqOp.eval4_mem_constraintSetCq q .eqxy,
      ![⟨j.1, by omega⟩, 4, 0, 0], fun _ ↦ Subtype.ext_iff⟩

/-- Concrete Step 3 alphabet-reduction operator mapping `G₂` on `[1/2, 2]^n` with constraints in
`𝒫(C(q)_{[1/2, 2]}^{2n})` to `G₃` on `[1/2, 2]^4` with constraints in `C(q)_{[1/2, 2]}^8`. -/
noncomputable def step3Graph {V E : Type*} {n : ℕ} {q : ℝ} (hq0 : 0 < q)
    (hq : q ≤ assignmentTesterQ0 n)
    (G₂ : ConstraintGraph V E (Fin n → RealBox))
    (hG₂ : TupleGraphHasConstraintsIn G₂
      (conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)))) :
    ConstraintGraph (ComposedVertex V E (2 ^ n) (atAux n) (atRand n))
      (ComposedEdge E (atRand n) 4) (Fin 4 → RealBox) :=
  let CIdx := {W : (Fin (2 * n) → RealBox) → Prop //
    W ∈ conjClosure (liftConstraintSet (constraintSetCq q) (2 * n))}
  let evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop :=
    fun c x y ↦ c.1 (appendTwo x y)
  have hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)) := fun c ↦ by
    simpa only [evalC, appendTwo_eta] using c.2
  let cEdge : E → CIdx := fun e ↦ ⟨_, hG₂ e⟩
  composeGraph G₂ cEdge (cqAssignmentTester n hq0 hq evalC hmem)

/-- **Corollary 8 (Step 3 / `cor:step3`, `main.tex` L414–426)**: for every `n : ℕ` and all
`0 < q ≤ assignmentTesterQ0 n`, any constraint graph `G₂` on `[1/2, 2]^n` with constraints in
`𝒫(C(q)_{[1/2, 2]}^{2n})` transforms into `G₃ = step3Graph hq0 hq G₂ hG₂` on `[1/2, 2]^4` with
constraints in `C(q)_{[1/2, 2]}^8` such that:
1. `|E(G₃)| = (5 · atRand n) · |E(G₂)| = O_n(|E(G₂)|)`,
2. `G₂.unsatVal = 0 → G₃.unsatVal = 0`, and
3. `step3Eta · G₂.unsatVal ≤ G₃.unsatVal` where `step3Eta = 1 / 5000`. -/
theorem step3_alphabet_reduction {V E : Type*} [Fintype E] {n : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ assignmentTesterQ0 n)
    (G₂ : ConstraintGraph V E (Fin n → RealBox))
    (hG₂ : TupleGraphHasConstraintsIn G₂
      (conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)))) :
    let G₃ := step3Graph hq0 hq G₂ hG₂
    TupleGraphHasConstraintsIn G₃ (liftConstraintSet (constraintSetCq q) 8) ∧
    Fintype.card (ComposedEdge E (atRand n) 4) = 5 * atRand n * Fintype.card E ∧
    (G₂.unsatVal = 0 → G₃.unsatVal = 0) ∧
    step3Eta * G₂.unsatVal ≤ G₃.unsatVal := by
  let CIdx := {W : (Fin (2 * n) → RealBox) → Prop //
    W ∈ conjClosure (liftConstraintSet (constraintSetCq q) (2 * n))}
  let evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop :=
    fun c x y ↦ c.1 (appendTwo x y)
  have hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)) := fun c ↦ by
    simpa only [evalC, appendTwo_eta] using c.2
  let cEdge : E → CIdx := fun e ↦ ⟨_, hG₂ e⟩
  have hc : ∀ e : E, ∀ x y : Fin n → RealBox, G₂.rel e x y ↔ evalC (cEdge e) x y := fun e x y ↦ by
    change G₂.rel e x y ↔
      G₂.rel e (fun i ↦ appendTwo x y ⟨i.1, by omega⟩) (fun i ↦ appendTwo x y ⟨n + i.1, by omega⟩)
    simp
  have hcomp := assignment_tester_composition G₂ cEdge hc
    (cqAssignmentTester n hq0 hq evalC hmem)
  have hη : ((1 / 1000 : ℝ) / ((4 : ℝ) + 1)) = step3Eta := by unfold step3Eta; norm_num
  exact ⟨composeGraph_cq_constraints hq0 hq G₂ evalC hmem cEdge, card_composedEdge E (atRand n) 4,
    hcomp.2.1, hη ▸ hcomp.2.2.1⟩

/-- **Lemma 24 (`main.tex` L1107–1119)**: for every `d : ℕ` and every `0 < q ≤ assignmentTesterQ0 n`
with `q ∈ A(d)` (in particular every rational `q ∈ ℚ`), the Step 3 graph `G₃` satisfies
`(1 / 5000) · UNSAT_d(G₂) ≤ UNSAT_d(G₃)`. -/
theorem step3_unsatValDeg {V E : Type*} [Fintype E] {n : ℕ} (d : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ assignmentTesterQ0 n) (hq_alg : q ∈ algebraicSubfield d)
    (G₂ : ConstraintGraph V E (Fin n → RealBox))
    (hG₂ : TupleGraphHasConstraintsIn G₂
      (conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)))) :
    step3Eta * unsatValRestricted G₂ {x : Fin n → RealBox | ∀ i, x i ∈ RealBoxAlg d} ≤
      unsatValRestricted (step3Graph hq0 hq G₂ hG₂)
        {v : Fin 4 → RealBox | ∀ j, v j ∈ RealBoxAlg d} := by
  let CIdx := {W : (Fin (2 * n) → RealBox) → Prop //
    W ∈ conjClosure (liftConstraintSet (constraintSetCq q) (2 * n))}
  let evalC : CIdx → (Fin n → RealBox) → (Fin n → RealBox) → Prop :=
    fun c x y ↦ c.1 (appendTwo x y)
  have hmem : ∀ c : CIdx,
      (fun w : Fin (2 * n) → RealBox ↦
        evalC c (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ w ⟨n + i.1, by omega⟩)) ∈
      conjClosure (liftConstraintSet (constraintSetCq q) (2 * n)) := fun c ↦ by
    simpa only [evalC, appendTwo_eta] using c.2
  let cEdge : E → CIdx := fun e ↦ ⟨_, hG₂ e⟩
  have hc : ∀ e : E, ∀ x y : Fin n → RealBox, G₂.rel e x y ↔ evalC (cEdge e) x y := fun e x y ↦ by
    change G₂.rel e x y ↔
      G₂.rel e (fun i ↦ appendTwo x y ⟨i.1, by omega⟩) (fun i ↦ appendTwo x y ⟨n + i.1, by omega⟩)
    simp
  have hSn : ({x : Fin n → RealBox | ∀ i, x i ∈ RealBoxAlg d}).Nonempty :=
    ⟨fun _ ↦ oneRealBox, fun _ ↦ oneRealBox_mem_RealBoxAlg d⟩
  have hres := assignment_tester_composition_restricted G₂ cEdge hc
    (cqAssignmentTester n hq0 hq evalC hmem) hSn (RealBoxAlg_nonempty d)
    (cqAssignmentTester_subsetDecoding n d hq0 hq hq_alg evalC hmem)
  have hη : ((1 / 1000 : ℝ) / ((4 : ℝ) + 1)) = step3Eta := by unfold step3Eta; norm_num
  exact hη ▸ hres

theorem appendTwo_of_lt {α : Type*} {n : ℕ} (x y : Fin n → α) {i : Fin (2 * n)} (h : i.1 < n) :
    appendTwo x y i = x ⟨i.1, h⟩ := dite_eq_left h

theorem appendTwo_of_not_lt {α : Type*} {n : ℕ} (x y : Fin n → α)
    {i : Fin (2 * n)} (h : ¬ i.1 < n) :
    appendTwo x y i = y ⟨i.1 - n, by omega⟩ := dite_eq_right h

theorem step3Eta_eq : step3Eta = (1 : ℝ) / 5000 := rfl

theorem appendTwo_eq_dite {α : Type*} {n : ℕ} (x y : Fin n → α) (i : Fin (2 * n)) :
    appendTwo x y i = if h : i.1 < n then x ⟨i.1, h⟩ else y ⟨i.1 - n, by omega⟩ := rfl

end Papers.arxiv_2605_23517
