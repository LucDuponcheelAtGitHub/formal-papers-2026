module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Demmel, Greg Henry, Igor Kozachenko,
   Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover, "How to grade the accuracy of
   the BLAS", arXiv:2609.12307 (v1), https://arxiv.org/abs/2609.12307. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12307.Tests

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reference-GEMM Uncertainty, Mixed Disjoint-Block Tests, and Quadratic `f_B` Separation

Formalization of:
1. Reference-GEMM grading uncertainty (`±n` for sequential floating-point GEMM and `±(log₂ n + 1)`
   for binary-tree GEMM, Section 3);
2. Mixed disjoint-block subtest insertion and grade-preservation / refutation under Grade `A` and
   Grade `B` (Section 4);
3. Exact Grade `A` (`O(n)`) versus Grade `B` (`Ω(n²)`) separation for the binary64 sequential
   dot-product family `quadratic_fB_seqRnDot53` (Section 4.1);

proved under standard Lean axioms.

## Main declarations

- **Reference-GEMM uncertainty**: `gemmGradeA_shift_of_ref`, `gemmGradeA_of_ref_diff`,
  `gemmGradeB_shift_of_ref`, `gemmGradeC_shift_of_ref`, `isGemmGradeA_flMatMul_linear`,
  `treeFlSum`, `treeFlDot`, `treeFlMatMul`, `treeFlDot_eq_sum_one_add`,
  `isGemmGradeA_treeFlMatMul`, and `isGemmGradeA_treeFlMatMul_log`.
- **Mixed disjoint-block tests**: `mixedBlockLeft`, `mixedBlockRight`,
  `mixedBlock_submatrix_gradeA`, `mixedBlock_submatrix_gradeB`, `assembleMixedLeft`,
  `assembleMixedRight`, and `assembleMixed_subblock_grades`.
- **Quadratic `f_B` vs linear `f_A` separation**: `quadratic_fB_gradeA_vs_gradeB`.

## Source correspondence

- `main_v3_long-version.tex` (`arXiv:2609.12307v1`):
  - Section 3 (`\label{sec:grading}`), lines 679–685: reference-GEMM `±n` and `± log₂ n`
    uncertainty.
  - Section 4 (`\label{sec:testing}`), lines 1192–1212: mixed nonoverlapping sub-block test
    construction.
  - Section 4.1, lines 1314–1347: quadratic `f_B(n)` versus linear `f_A(n)` on
    `seqRnDot53`.

-/

public section

namespace Papers.arxiv_2609_12307

open scoped Matrix

/-! ### Private arithmetic and `2 ^ k` splitting helpers -/

section Helpers

private theorem one_add_pow_sub_one_le_two_mul_aux {u : ℝ} (hu : 0 ≤ u) :
    ∀ {n : ℕ}, (n : ℝ) * u ≤ 1 / 2 → (1 + u) ^ n - 1 ≤ 2 * (n : ℝ) * u
  | 0, _ => by simp
  | n + 1, hnu => by
    have hn_le : (n : ℝ) * u ≤ 1 / 2 := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have ih := one_add_pow_sub_one_le_two_mul_aux hu hn_le
    have hu1 : (2 * (n : ℝ) * u) * u ≤ u := by
      have : 2 * (n : ℝ) * u ≤ 1 := by linarith
      nlinarith
    have hpow_eq : (1 + u) ^ (n + 1) - 1 = (1 + u) * ((1 + u) ^ n - 1) + u := by
      rw [pow_succ']; ring
    rw [hpow_eq]
    have hmul : (1 + u) * ((1 + u) ^ n - 1) ≤ (1 + u) * (2 * (n : ℝ) * u) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    push_cast; nlinarith

private theorem sum_fin_pow_two_succ {k : ℕ} (v : Fin (2 ^ (k + 1)) → ℝ) :
    ∑ i : Fin (2 ^ (k + 1)), v i =
      (∑ i : Fin (2 ^ k), v ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩) +
        (∑ i : Fin (2 ^ k), v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩) := by
  have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  rw [Fintype.sum_equiv (finCongr hp) _ (fun i ↦ v ((finCongr hp).symm i)) fun _ ↦ by simp,
    Fin.sum_univ_add]; rfl

end Helpers

/-! ### Section 3: Reference-GEMM Uncertainty (`±n` and `±(log₂ n + 1)`) -/

section ReferenceUncertainty

variable {I J K : Type*}

/-- Grade `A` triangle uncertainty: comparing `Chat` against a Grade `A` reference `Chat_ref`
shifts the bound by `f_ref`. -/
theorem gemmGradeA_shift_of_ref [Fintype J] {f f_ref u : ℝ}
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat Chat_ref : Matrix I K ℝ}
    (hRef : IsGemmGradeA f_ref u A B Chat_ref) (hChat : IsGemmGradeA f u A B Chat) :
    ∀ i k, |Chat i k - Chat_ref i k| ≤
      (f + f_ref) * u * (Matrix.entryAbs A * Matrix.entryAbs B) i k := fun i k ↦ by
  have h1 := (isGemmGradeA_iff f u A B Chat).mp hChat i k
  have h2 := (isGemmGradeA_iff f_ref u A B Chat_ref).mp hRef i k
  rw [gemmError_apply] at h1 h2
  have htri : |Chat i k - Chat_ref i k| ≤
      |Chat i k - (A * B) i k| + |Chat_ref i k - (A * B) i k| := by
    rw [show Chat i k - Chat_ref i k =
      (Chat i k - (A * B) i k) - (Chat_ref i k - (A * B) i k) by ring]
    exact abs_sub _ _
  linarith

/-- Conversely, closeness to a Grade `A` reference `Chat_ref` yields
`IsGemmGradeA (f_meas + f_ref)`. -/
theorem gemmGradeA_of_ref_diff [Fintype J] {f_meas f_ref u : ℝ}
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat Chat_ref : Matrix I K ℝ}
    (hRef : IsGemmGradeA f_ref u A B Chat_ref)
    (hDiff : ∀ i k, |Chat i k - Chat_ref i k| ≤
      f_meas * u * (Matrix.entryAbs A * Matrix.entryAbs B) i k) :
    IsGemmGradeA (f_meas + f_ref) u A B Chat := by
  rw [isGemmGradeA_iff]; intro i k; rw [gemmError_apply]
  have h2 := (isGemmGradeA_iff f_ref u A B Chat_ref).mp hRef i k; rw [gemmError_apply] at h2
  have htri : |Chat i k - (A * B) i k| ≤
      |Chat i k - Chat_ref i k| + |Chat_ref i k - (A * B) i k| := by
    rw [show Chat i k - (A * B) i k =
      (Chat i k - Chat_ref i k) + (Chat_ref i k - (A * B) i k) by ring]
    exact abs_add_le _ _
  linarith [hDiff i k]

/-- Reference uncertainty for Grade `B`: against a Grade `A` reference `Chat_ref` (`f_ref ≥ 0`),
relative residual against `Chat_ref` shifts `f_B` by at most `(Fintype.card J : ℝ) * f_ref`. -/
theorem gemmGradeB_shift_of_ref [Fintype J] [Nonempty J] {f f_ref u : ℝ}
    (hf_ref : 0 ≤ f_ref) (hu : 0 ≤ u)
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat Chat_ref : Matrix I K ℝ}
    (hRef : IsGemmGradeA f_ref u A B Chat_ref) :
    (IsGemmGradeB f u A B Chat → ∀ i k, |Chat i k - Chat_ref i k| ≤
      (f + (Fintype.card J : ℝ) * f_ref) * u *
        (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k)) ∧
    ((∀ i k, |Chat i k - Chat_ref i k| ≤
        f * u * (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) k)) →
      IsGemmGradeB (f + (Fintype.card J : ℝ) * f_ref) u A B Chat) := by
  have hRefB := hRef.isGemmGradeB hf_ref hu
  refine ⟨fun hB i k ↦ ?_, fun hDiff ↦ ?_⟩
  · have h1 := (isGemmGradeB_iff f u A B Chat).mp hB i k
    have h2 := (isGemmGradeB_iff ((Fintype.card J : ℝ) * f_ref) u A B Chat_ref).mp hRefB i k
    rw [gemmError_apply] at h1 h2
    have htri : |Chat i k - Chat_ref i k| ≤
        |Chat i k - (A * B) i k| + |Chat_ref i k - (A * B) i k| := by
      rw [show Chat i k - Chat_ref i k =
        (Chat i k - (A * B) i k) - (Chat_ref i k - (A * B) i k) by ring]
      exact abs_sub _ _
    linarith
  · rw [isGemmGradeB_iff]; intro i k; rw [gemmError_apply]
    have h2 := (isGemmGradeB_iff ((Fintype.card J : ℝ) * f_ref) u A B Chat_ref).mp hRefB i k
    rw [gemmError_apply] at h2
    have htri : |Chat i k - (A * B) i k| ≤
        |Chat i k - Chat_ref i k| + |Chat_ref i k - (A * B) i k| := by
      rw [show Chat i k - (A * B) i k =
        (Chat i k - Chat_ref i k) + (Chat_ref i k - (A * B) i k) by ring]
      exact abs_add_le _ _
    linarith [hDiff i k]

/-- Reference uncertainty for Grade `C`: against a Grade `A` reference `Chat_ref` (`f_ref ≥ 0`),
max-norm deviation against `Chat_ref` shifts `f_C` by at most `(Fintype.card J : ℝ) * f_ref`. -/
theorem gemmGradeC_shift_of_ref [Fintype I] [Fintype J] [Fintype K]
    {f f_ref u : ℝ} (hf : 0 ≤ f) (hf_ref : 0 ≤ f_ref) (hu : 0 ≤ u)
    {A : Matrix I J ℝ} {B : Matrix J K ℝ} {Chat Chat_ref : Matrix I K ℝ}
    (hRef : IsGemmGradeA f_ref u A B Chat_ref) :
    (IsGemmGradeC f u A B Chat → Matrix.maxNorm (Chat - Chat_ref) ≤
      (f + (Fintype.card J : ℝ) * f_ref) * u * (Matrix.maxNorm A * Matrix.maxNorm B)) ∧
    (Matrix.maxNorm (Chat - Chat_ref) ≤
        f * u * (Matrix.maxNorm A * Matrix.maxNorm B) →
      IsGemmGradeC (f + (Fintype.card J : ℝ) * f_ref) u A B Chat) := by
  have hRefC := hRef.isGemmGradeC hf_ref hu
  have hnm : 0 ≤ Matrix.maxNorm A * Matrix.maxNorm B :=
    mul_nonneg (Matrix.maxNorm_nonneg A) (Matrix.maxNorm_nonneg B)
  have hRef_all := (isGemmGradeC_iff_forall (mul_nonneg (Nat.cast_nonneg _) hf_ref) hu A B
    Chat_ref).mp hRefC
  refine ⟨fun hC ↦ ?_, fun hDiff ↦ ?_⟩
  · have hC_all := (isGemmGradeC_iff_forall hf hu A B Chat).mp hC
    refine (Matrix.maxNorm_le_iff (mul_nonneg (mul_nonneg (add_nonneg hf
      (mul_nonneg (Nat.cast_nonneg _) hf_ref)) hu) hnm)).mpr fun i k ↦ ?_
    have h1 := hC_all i k; have h2 := hRef_all i k; rw [gemmError_apply] at h1 h2
    have htri : |(Chat - Chat_ref) i k| ≤
        |Chat i k - (A * B) i k| + |Chat_ref i k - (A * B) i k| := by
      rw [Matrix.sub_apply, show Chat i k - Chat_ref i k =
        (Chat i k - (A * B) i k) - (Chat_ref i k - (A * B) i k) by ring]
      exact abs_sub _ _
    linarith
  · rw [isGemmGradeC_iff_forall (add_nonneg hf (mul_nonneg (Nat.cast_nonneg _) hf_ref)) hu]
    intro i k; rw [gemmError_apply]
    have h1 := (Matrix.abs_apply_le_maxNorm (Chat - Chat_ref) i k).trans hDiff
    have h2 := hRef_all i k; rw [Matrix.sub_apply] at h1; rw [gemmError_apply] at h2
    have htri : |Chat i k - (A * B) i k| ≤
        |Chat i k - Chat_ref i k| + |Chat_ref i k - (A * B) i k| := by
      rw [show Chat i k - (A * B) i k =
        (Chat i k - Chat_ref i k) + (Chat_ref i k - (A * B) i k) by ring]
      exact abs_add_le _ _
    linarith

/-- Classical floating-point GEMM `FloatingPoint.flMatMul` satisfies `IsGemmGradeA (2 * n) u`
whenever `0 < u` and `(n : ℝ) * u ≤ 1 / 2`. -/
theorem isGemmGradeA_flMatMul_linear {I K : Type*} {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ)
    (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 < u) (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u) :
    IsGemmGradeA (2 * (n : ℝ)) u A B (FloatingPoint.flMatMul A B δ η) := by
  have hG := isGemmGradeA_flMatMul A B δ η hu hδ hη
  have hle : ((1 + u) ^ n - 1) / u ≤ 2 * (n : ℝ) :=
    (div_le_iff₀ hu).mpr (one_add_pow_sub_one_le_two_mul_aux hu.le hnu)
  exact hG.mono hle hu.le

/-- Binary-tree summation using an arbitrary floating-point addition `flAdd` on length `2 ^ k`. -/
def treeFlSum (flAdd : ℝ → ℝ → ℝ) : {k : ℕ} → (Fin (2 ^ k) → ℝ) → ℝ
  | 0, v => v 0
  | k + 1, v => flAdd
      (treeFlSum flAdd (fun i : Fin (2 ^ k) ↦
        v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩))
      (treeFlSum flAdd (fun i : Fin (2 ^ k) ↦
        v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩))

/-- Base case `k = 0` of `treeFlSum`. -/
@[simp, grind =] theorem treeFlSum_zero (flAdd : ℝ → ℝ → ℝ) (v : Fin (2 ^ 0) → ℝ) :
    treeFlSum flAdd v = v 0 := by rfl

/-- Recursive step `k + 1` of `treeFlSum`. -/
theorem treeFlSum_succ (flAdd : ℝ → ℝ → ℝ) {k : ℕ} (v : Fin (2 ^ (k + 1)) → ℝ) :
    treeFlSum flAdd v = flAdd
      (treeFlSum flAdd (fun i : Fin (2 ^ k) ↦
        v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩))
      (treeFlSum flAdd (fun i : Fin (2 ^ k) ↦
        v ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩)) := by rfl

/-- Binary-tree dot product using `flAdd` and `flMul` on length `2 ^ k`. -/
def treeFlDot (flAdd flMul : ℝ → ℝ → ℝ) {k : ℕ} (x y : Fin (2 ^ k) → ℝ) : ℝ :=
  treeFlSum flAdd (fun i ↦ flMul (x i) (y i))

/-- Definitional expansion of `treeFlDot`. -/
theorem treeFlDot_def (flAdd flMul : ℝ → ℝ → ℝ) {k : ℕ} (x y : Fin (2 ^ k) → ℝ) :
    treeFlDot flAdd flMul x y = treeFlSum flAdd (fun i ↦ flMul (x i) (y i)) := by rfl

/-- Binary-tree matrix multiplication using `treeFlDot` on inner dimension `2 ^ k`. -/
def treeFlMatMul {I K : Type*} {k : ℕ} (flAdd flMul : ℝ → ℝ → ℝ)
    (A : Matrix I (Fin (2 ^ k)) ℝ) (B : Matrix (Fin (2 ^ k)) K ℝ) : Matrix I K ℝ :=
  Matrix.of fun i l ↦ treeFlDot flAdd flMul (fun j ↦ A i j) (fun j ↦ B j l)

/-- Entrywise expansion of `treeFlMatMul`. -/
@[simp, grind =] theorem treeFlMatMul_apply {I K : Type*} {k : ℕ} (flAdd flMul : ℝ → ℝ → ℝ)
    (A : Matrix I (Fin (2 ^ k)) ℝ) (B : Matrix (Fin (2 ^ k)) K ℝ) (i : I) (l : K) :
    treeFlMatMul flAdd flMul A B i l = treeFlDot flAdd flMul (fun j ↦ A i j) (fun j ↦ B j l) := by
  rfl

/-- Backward error representation of `treeFlDot`: each summand receives relative perturbation
`1 + θ i` with `|θ i| ≤ (1 + u) ^ (k + 1) - 1`. -/
theorem treeFlDot_eq_sum_one_add (flAdd flMul : ℝ → ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hflAdd : ∀ a b, FloatingPoint.IsFloatRound u (a + b) (flAdd a b))
    (hflMul : ∀ a b, FloatingPoint.IsFloatRound u (a * b) (flMul a b)) :
    ∀ {k : ℕ} (x y : Fin (2 ^ k) → ℝ), ∃ θ : Fin (2 ^ k) → ℝ,
      (∀ i, |θ i| ≤ (1 + u) ^ (k + 1) - 1) ∧
      treeFlDot flAdd flMul x y = ∑ i : Fin (2 ^ k), x i * y i * (1 + θ i)
  | 0, x, y => by
    obtain ⟨δ, hδ, hmul⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp (hflMul (x 0) (y 0))
    refine ⟨fun _ ↦ δ, fun _ ↦ by simpa using hδ, ?_⟩
    rw [treeFlDot_def, treeFlSum_zero, hmul]
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by
      ext i; fin_cases i; simp
    rw [huniv, Finset.sum_singleton]
  | k + 1, x, y => by
    let xL : Fin (2 ^ k) → ℝ := fun i ↦
      x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩
    let yL : Fin (2 ^ k) → ℝ := fun i ↦
      y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩
    let xR : Fin (2 ^ k) → ℝ := fun i ↦
      x ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩
    let yR : Fin (2 ^ k) → ℝ := fun i ↦
      y ⟨2 ^ k + i.val, by rw [pow_succ, mul_two]; omega⟩
    obtain ⟨θL, hθL, hdotL⟩ := treeFlDot_eq_sum_one_add flAdd flMul hu hflAdd hflMul xL yL
    obtain ⟨θR, hθR, hdotR⟩ := treeFlDot_eq_sum_one_add flAdd flMul hu hflAdd hflMul xR yR
    obtain ⟨η, hη, hadd⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
      (hflAdd (treeFlDot flAdd flMul xL yL) (treeFlDot flAdd flMul xR yR))
    let θ : Fin (2 ^ (k + 1)) → ℝ := fun i ↦
      if h : i.val < 2 ^ k then (1 + θL ⟨i.val, h⟩) * (1 + η) - 1
      else (1 + θR ⟨i.val - 2 ^ k, by
        have hi : i.val < 2 ^ (k + 1) := i.isLt
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        omega⟩) * (1 + η) - 1
    have h1η : |1 + η| ≤ 1 + u := (abs_add_le 1 η).trans (by rw [abs_one]; linarith)
    have hpow_nn : 0 ≤ (1 + u) ^ (k + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    refine ⟨θ, fun i ↦ ?_, ?_⟩
    · dsimp only [θ]; split_ifs with hlt
      · rw [show (1 + θL ⟨i.val, hlt⟩) * (1 + η) - 1 = θL ⟨i.val, hlt⟩ * (1 + η) + η by ring]
        calc |θL ⟨i.val, hlt⟩ * (1 + η) + η|
            ≤ |θL ⟨i.val, hlt⟩| * |1 + η| + |η| := (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ ((1 + u) ^ (k + 1) - 1) * (1 + u) + u := by
              have hL := hθL ⟨i.val, hlt⟩; gcongr
          _ = (1 + u) ^ (k + 2) - 1 := by rw [pow_succ]; ring
      · have hR := hθR ⟨i.val - 2 ^ k, by
          have hi : i.val < 2 ^ (k + 1) := i.isLt
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
          omega⟩
        rw [show (1 + θR ⟨i.val - 2 ^ k, _⟩) * (1 + η) - 1 =
          θR ⟨i.val - 2 ^ k, _⟩ * (1 + η) + η by ring]
        calc |θR ⟨i.val - 2 ^ k, _⟩ * (1 + η) + η|
            ≤ |θR ⟨i.val - 2 ^ k, _⟩| * |1 + η| + |η| := (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ ((1 + u) ^ (k + 1) - 1) * (1 + u) + u := by gcongr
          _ = (1 + u) ^ (k + 2) - 1 := by rw [pow_succ]; ring
    · change flAdd (treeFlDot flAdd flMul xL yL) (treeFlDot flAdd flMul xR yR) = _
      rw [hadd, hdotL, hdotR, add_mul, sum_fin_pow_two_succ]
      congr 1 <;> rw [Finset.sum_mul] <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · simp only [θ, j.isLt, ↓reduceDIte, xL, yL]; ring
      · have hnot : ¬ (2 ^ k + j.val < 2 ^ k) := by omega
        simp only [θ, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, xR, yR]; ring

/-- Binary-tree GEMM `treeFlMatMul` satisfies `IsGemmGradeA (((1 + u) ^ (k + 1) - 1) / u) u`. -/
theorem isGemmGradeA_treeFlMatMul {I K : Type*} {k : ℕ} (flAdd flMul : ℝ → ℝ → ℝ)
    (A : Matrix I (Fin (2 ^ k)) ℝ) (B : Matrix (Fin (2 ^ k)) K ℝ)
    {u : ℝ} (hu : 0 < u)
    (hflAdd : ∀ a b, FloatingPoint.IsFloatRound u (a + b) (flAdd a b))
    (hflMul : ∀ a b, FloatingPoint.IsFloatRound u (a * b) (flMul a b)) :
    IsGemmGradeA (((1 + u) ^ (k + 1) - 1) / u) u A B (treeFlMatMul flAdd flMul A B) := by
  rw [isGemmGradeA_iff]; intro i l
  obtain ⟨θ, hθ, hdot⟩ := treeFlDot_eq_sum_one_add flAdd flMul hu.le hflAdd hflMul
    (fun j ↦ A i j) (fun j ↦ B j l)
  rw [gemmError_apply, treeFlMatMul_apply, hdot, Matrix.mul_apply, Matrix.mul_apply,
    div_mul_cancel₀ _ hu.ne']
  have hdiff : (∑ j : Fin (2 ^ k), A i j * B j l * (1 + θ j)) - ∑ j : Fin (2 ^ k), A i j * B j l =
      ∑ j : Fin (2 ^ k), A i j * B j l * θ j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc |∑ j : Fin (2 ^ k), A i j * B j l * θ j|
      ≤ ∑ j : Fin (2 ^ k), |A i j * B j l * θ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (2 ^ k), ((1 + u) ^ (k + 1) - 1) *
          (Matrix.entryAbs A i j * Matrix.entryAbs B j l) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul, Matrix.entryAbs_apply, Matrix.entryAbs_apply, mul_comm _ |θ j|]
          exact mul_le_mul_of_nonneg_right (hθ j) (by positivity)
    _ = ((1 + u) ^ (k + 1) - 1) * ∑ j : Fin (2 ^ k),
          Matrix.entryAbs A i j * Matrix.entryAbs B j l := (Finset.mul_sum _ _ _).symm

/-- Binary-tree GEMM `treeFlMatMul` satisfies `IsGemmGradeA (2 * (k + 1)) u` whenever
`((k + 1 : ℕ) : ℝ) * u ≤ 1 / 2`. -/
theorem isGemmGradeA_treeFlMatMul_log {I K : Type*} {k : ℕ} (flAdd flMul : ℝ → ℝ → ℝ)
    (A : Matrix I (Fin (2 ^ k)) ℝ) (B : Matrix (Fin (2 ^ k)) K ℝ)
    {u : ℝ} (hu : 0 < u) (hku : ((k + 1 : ℕ) : ℝ) * u ≤ 1 / 2)
    (hflAdd : ∀ a b, FloatingPoint.IsFloatRound u (a + b) (flAdd a b))
    (hflMul : ∀ a b, FloatingPoint.IsFloatRound u (a * b) (flMul a b)) :
    IsGemmGradeA (2 * ((k + 1 : ℕ) : ℝ)) u A B (treeFlMatMul flAdd flMul A B) :=
  (isGemmGradeA_treeFlMatMul flAdd flMul A B hu hflAdd hflMul).mono
    ((div_le_iff₀ hu).mpr (one_add_pow_sub_one_le_two_mul_aux hu.le hku)) hu.le

end ReferenceUncertainty

/-! ### Section 4: Mixed Disjoint-Block Tests -/

section MixedTests

variable {I J K I₀ J₀ K₀ : Type*}

private theorem submatrix_mul_eq_of_off_zero [Fintype J] [Fintype J₀]
    (r : I₀ → I) (s : J₀ → J) (c : K₀ → K) (hs : Function.Injective s)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (A₀ : Matrix I₀ J₀ ℝ) (B₀ : Matrix J₀ K₀ ℝ)
    (hA_sub : ∀ i j, A (r i) (s j) = A₀ i j)
    (hB_sub : ∀ j k, B (s j) (c k) = B₀ j k)
    (hOff : ∀ i k, ∀ j, j ∉ Set.range s → A (r i) j = 0 ∨ B j (c k) = 0) (i : I₀) (k : K₀) :
    (A * B) (r i) (c k) = (A₀ * B₀) i k := by
  classical
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image s)) fun j _ hj ↦ by
      rw [Finset.mem_image] at hj
      have hj_range : j ∉ Set.range s := fun ⟨j₀, hj₀⟩ ↦ hj ⟨j₀, Finset.mem_univ _, hj₀⟩
      rcases hOff i k j hj_range with h0 | h0 <;> simp [h0],
    Finset.sum_image fun a _ b _ hab ↦ hs hab]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hA_sub i j, hB_sub j k]

private theorem submatrix_entryAbs_mul_eq_of_off_zero [Fintype J] [Fintype J₀]
    (r : I₀ → I) (s : J₀ → J) (c : K₀ → K) (hs : Function.Injective s)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (A₀ : Matrix I₀ J₀ ℝ) (B₀ : Matrix J₀ K₀ ℝ)
    (hA_sub : ∀ i j, A (r i) (s j) = A₀ i j)
    (hB_sub : ∀ j k, B (s j) (c k) = B₀ j k)
    (hOff : ∀ i k, ∀ j, j ∉ Set.range s → A (r i) j = 0 ∨ B j (c k) = 0) (i : I₀) (k : K₀) :
    (Matrix.entryAbs A * Matrix.entryAbs B) (r i) (c k) =
      (Matrix.entryAbs A₀ * Matrix.entryAbs B₀) i k := by
  classical
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image s)) fun j _ hj ↦ by
      rw [Finset.mem_image] at hj
      have hj_range : j ∉ Set.range s := fun ⟨j₀, hj₀⟩ ↦ hj ⟨j₀, Finset.mem_univ _, hj₀⟩
      rcases hOff i k j hj_range with h0 | h0 <;> simp [Matrix.entryAbs_apply, h0],
    Finset.sum_image fun a _ b _ hab ↦ hs hab]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.entryAbs_apply, hA_sub i j, hB_sub j k]

/-- Mixed disjoint-block embedding preserves Grade `A` onto every embedded subtest `(A₀, B₀)`. -/
theorem mixedBlock_submatrix_gradeA [Fintype J] [Fintype J₀]
    (r : I₀ → I) (s : J₀ → J) (c : K₀ → K) (hs : Function.Injective s)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ)
    (A₀ : Matrix I₀ J₀ ℝ) (B₀ : Matrix J₀ K₀ ℝ)
    (hA_sub : ∀ i j, A (r i) (s j) = A₀ i j)
    (hB_sub : ∀ j k, B (s j) (c k) = B₀ j k)
    (hOff : ∀ i k, ∀ j, j ∉ Set.range s → A (r i) j = 0 ∨ B j (c k) = 0)
    {f eps : ℝ} (hGA : IsGemmGradeA f eps A B Chat) :
    IsGemmGradeA f eps A₀ B₀ (Chat.submatrix r c) := by
  rw [isGemmGradeA_iff]; intro i k
  have h := (isGemmGradeA_iff f eps A B Chat).mp hGA (r i) (c k)
  rw [gemmError_apply, submatrix_mul_eq_of_off_zero r s c hs A B A₀ B₀ hA_sub hB_sub hOff,
    submatrix_entryAbs_mul_eq_of_off_zero r s c hs A B A₀ B₀ hA_sub hB_sub hOff] at h
  simpa [gemmError_apply] using h

private theorem abs_submatrix_rowmax_eq [Fintype J] [Nonempty J] [Fintype J₀] [Nonempty J₀]
    (r : I₀ → I) (s : J₀ → J) (A : Matrix I J ℝ) (A₀ : Matrix I₀ J₀ ℝ)
    (hA_sub : ∀ i j, A (r i) (s j) = A₀ i j)
    (hA_zero : ∀ i, ∀ j, j ∉ Set.range s → A (r i) j = 0) (i : I₀) :
    rowmax (Matrix.entryAbs A) (r i) = rowmax (Matrix.entryAbs A₀) i := by
  refine le_antisymm (rowmax_le_iff.mpr fun j ↦ ?_) (rowmax_le_iff.mpr fun j₀ ↦ ?_)
  · by_cases hj : j ∈ Set.range s
    · obtain ⟨j₀, rfl⟩ := hj; rw [Matrix.entryAbs_apply, hA_sub, ← Matrix.entryAbs_apply]
      exact le_rowmax _ i j₀
    · rw [Matrix.entryAbs_apply, hA_zero i j hj, abs_zero]
      exact rowmax_entryAbs_nonneg A₀ i
  · rw [Matrix.entryAbs_apply, ← hA_sub i j₀, ← Matrix.entryAbs_apply]; exact le_rowmax _ (r i) _

private theorem abs_submatrix_colmax_eq [Fintype J] [Nonempty J] [Fintype J₀] [Nonempty J₀]
    (s : J₀ → J) (c : K₀ → K) (B : Matrix J K ℝ) (B₀ : Matrix J₀ K₀ ℝ)
    (hB_sub : ∀ j k, B (s j) (c k) = B₀ j k)
    (hB_zero : ∀ k, ∀ j, j ∉ Set.range s → B j (c k) = 0) (k : K₀) :
    colmax (Matrix.entryAbs B) (c k) = colmax (Matrix.entryAbs B₀) k := by
  refine le_antisymm (colmax_le_iff.mpr fun j ↦ ?_) (colmax_le_iff.mpr fun j₀ ↦ ?_)
  · by_cases hj : j ∈ Set.range s
    · obtain ⟨j₀, rfl⟩ := hj; rw [Matrix.entryAbs_apply, hB_sub, ← Matrix.entryAbs_apply]
      exact le_colmax _ j₀ k
    · rw [Matrix.entryAbs_apply, hB_zero k j hj, abs_zero]
      exact colmax_entryAbs_nonneg B₀ k
  · rw [Matrix.entryAbs_apply, ← hB_sub j₀ k, ← Matrix.entryAbs_apply]; exact le_colmax _ _ (c k)

/-- Mixed disjoint-block embedding preserves Grade `B` onto every embedded subtest `(A₀, B₀)`
whose embedded rows and columns vanish outside `Set.range s`. -/
theorem mixedBlock_submatrix_gradeB [Fintype J] [Nonempty J] [Fintype J₀] [Nonempty J₀]
    (r : I₀ → I) (s : J₀ → J) (c : K₀ → K) (hs : Function.Injective s)
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (Chat : Matrix I K ℝ)
    (A₀ : Matrix I₀ J₀ ℝ) (B₀ : Matrix J₀ K₀ ℝ)
    (hA_sub : ∀ i j, A (r i) (s j) = A₀ i j)
    (hB_sub : ∀ j k, B (s j) (c k) = B₀ j k)
    (hA_zero : ∀ i, ∀ j, j ∉ Set.range s → A (r i) j = 0)
    (hB_zero : ∀ k, ∀ j, j ∉ Set.range s → B j (c k) = 0)
    {f eps : ℝ} (hGB : IsGemmGradeB f eps A B Chat) :
    IsGemmGradeB f eps A₀ B₀ (Chat.submatrix r c) := by
  rw [isGemmGradeB_iff]; intro i k
  have h := (isGemmGradeB_iff f eps A B Chat).mp hGB (r i) (c k)
  rw [gemmError_apply, submatrix_mul_eq_of_off_zero r s c hs A B A₀ B₀ hA_sub hB_sub
      (fun i _ j hj ↦ Or.inl (hA_zero i j hj)),
    abs_submatrix_rowmax_eq r s A A₀ hA_sub hA_zero i,
    abs_submatrix_colmax_eq s c B B₀ hB_sub hB_zero k] at h
  simpa [gemmError_apply] using h

/-- Embed a single test left factor `A₀` into rows `r` and inner columns `s` of `A_bg`, zeroing
out entries in rows `Set.range r` outside `Set.range s`. -/
noncomputable def mixedBlockLeft (A_bg : Matrix I J ℝ)
    (r : I₀ ↪ I) (s : J₀ ↪ J) (A₀ : Matrix I₀ J₀ ℝ) : Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if hi : ∃ i₀, r i₀ = i then
      if hj : ∃ j₀, s j₀ = j then A₀ hi.choose hj.choose else 0
    else A_bg i j

/-- Embed a single test right factor `B₀` into inner rows `s` and columns `c` of `B_bg`, zeroing
out entries in columns `Set.range c` outside `Set.range s`. -/
noncomputable def mixedBlockRight (B_bg : Matrix J K ℝ)
    (s : J₀ ↪ J) (c : K₀ ↪ K) (B₀ : Matrix J₀ K₀ ℝ) : Matrix J K ℝ := by
  classical
  exact Matrix.of fun j k ↦
    if hk : ∃ k₀, c k₀ = k then
      if hj : ∃ j₀, s j₀ = j then B₀ hj.choose hk.choose else 0
    else B_bg j k

/-- Submatrix recovery on `mixedBlockLeft`. -/
theorem mixedBlockLeft_apply_sub (A_bg : Matrix I J ℝ) (r : I₀ ↪ I) (s : J₀ ↪ J)
    (A₀ : Matrix I₀ J₀ ℝ) (i₀ : I₀) (j₀ : J₀) :
    mixedBlockLeft A_bg r s A₀ (r i₀) (s j₀) = A₀ i₀ j₀ := by
  classical
  dsimp only [mixedBlockLeft, Matrix.of_apply]
  have hi : ∃ x, r x = r i₀ := ⟨i₀, rfl⟩
  have hj : ∃ y, s y = s j₀ := ⟨j₀, rfl⟩
  rw [dite_eq_left hi, dite_eq_left hj, r.injective hi.choose_spec, s.injective hj.choose_spec]

/-- Off-support rows of `mixedBlockLeft` vanish outside `Set.range s`. -/
theorem mixedBlockLeft_apply_off (A_bg : Matrix I J ℝ) (r : I₀ ↪ I) (s : J₀ ↪ J)
    (A₀ : Matrix I₀ J₀ ℝ) (i₀ : I₀) {j : J} (hj : j ∉ Set.range s) :
    mixedBlockLeft A_bg r s A₀ (r i₀) j = 0 := by
  classical
  dsimp only [mixedBlockLeft, Matrix.of_apply]
  have hi : ∃ x, r x = r i₀ := ⟨i₀, rfl⟩
  rw [dite_eq_left hi, dite_eq_right fun ⟨y, hy⟩ ↦ hj ⟨y, hy⟩]

/-- Submatrix recovery on `mixedBlockRight`. -/
theorem mixedBlockRight_apply_sub (B_bg : Matrix J K ℝ) (s : J₀ ↪ J) (c : K₀ ↪ K)
    (B₀ : Matrix J₀ K₀ ℝ) (j₀ : J₀) (k₀ : K₀) :
    mixedBlockRight B_bg s c B₀ (s j₀) (c k₀) = B₀ j₀ k₀ := by
  classical
  dsimp only [mixedBlockRight, Matrix.of_apply]
  have hk : ∃ z, c z = c k₀ := ⟨k₀, rfl⟩
  have hj : ∃ y, s y = s j₀ := ⟨j₀, rfl⟩
  rw [dite_eq_left hk, dite_eq_left hj, s.injective hj.choose_spec, c.injective hk.choose_spec]

/-- Off-support columns of `mixedBlockRight` vanish outside `Set.range s`. -/
theorem mixedBlockRight_apply_off (B_bg : Matrix J K ℝ) (s : J₀ ↪ J) (c : K₀ ↪ K)
    (B₀ : Matrix J₀ K₀ ℝ) (k₀ : K₀) {j : J} (hj : j ∉ Set.range s) :
    mixedBlockRight B_bg s c B₀ j (c k₀) = 0 := by
  classical
  dsimp only [mixedBlockRight, Matrix.of_apply]
  have hk : ∃ z, c z = c k₀ := ⟨k₀, rfl⟩
  rw [dite_eq_left hk, dite_eq_right fun ⟨y, hy⟩ ↦ hj ⟨y, hy⟩]

/-- Embed a family of nonoverlapping left subtest blocks `A₀ t` into rows `Set.range (r t)` and
inner columns `Set.range (s t)` of `A_bg`, zeroing rows `Set.range (r t)` outside
`Set.range (s t)`. -/
noncomputable def assembleMixedLeft {ι : Type*} {I₀ J₀ : ι → Type*}
    (A_bg : Matrix I J ℝ) (r : ∀ t, I₀ t ↪ I) (s : ∀ t, J₀ t ↪ J)
    (A₀ : ∀ t, Matrix (I₀ t) (J₀ t) ℝ) : Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if hi : ∃ p : Σ t, I₀ t, r p.1 p.2 = i then
      if hj : ∃ j₀ : J₀ hi.choose.1, s hi.choose.1 j₀ = j then
        A₀ hi.choose.1 hi.choose.2 hj.choose
      else 0
    else A_bg i j

/-- Embed a family of nonoverlapping right subtest blocks `B₀ t` into inner rows
`Set.range (s t)` and columns `Set.range (c t)` of `B_bg`, zeroing columns `Set.range (c t)`
outside `Set.range (s t)`. -/
noncomputable def assembleMixedRight {ι : Type*} {J₀ K₀ : ι → Type*}
    (B_bg : Matrix J K ℝ) (s : ∀ t, J₀ t ↪ J) (c : ∀ t, K₀ t ↪ K)
    (B₀ : ∀ t, Matrix (J₀ t) (K₀ t) ℝ) : Matrix J K ℝ := by
  classical
  exact Matrix.of fun j k ↦
    if hk : ∃ p : Σ t, K₀ t, c p.1 p.2 = k then
      if hj : ∃ j₀ : J₀ hk.choose.1, s hk.choose.1 j₀ = j then
        B₀ hk.choose.1 hj.choose hk.choose.2
      else 0
    else B_bg j k

private theorem assembleMixedLeft_sub_aux {ι : Type*} {I₀ J₀ : ι → Type*}
    (s : ∀ t, J₀ t ↪ J) (A₀ : ∀ t, Matrix (I₀ t) (J₀ t) ℝ)
    {t : ι} {i₀ : I₀ t} {j₀ : J₀ t} {j : J}
    (p : Σ t', I₀ t') [Decidable (∃ y : J₀ p.1, s p.1 y = j)]
    (hp : p = ⟨t, i₀⟩) (hj_eq : j = s t j₀) :
    (if hj : ∃ y : J₀ p.1, s p.1 y = j then A₀ p.1 p.2 hj.choose else 0) = A₀ t i₀ j₀ := by
  subst hp hj_eq
  have hj : ∃ y : J₀ t, s t y = s t j₀ := ⟨j₀, rfl⟩
  rw [dite_eq_left hj, (s t).injective hj.choose_spec]

private theorem assembleMixedLeft_off_aux {ι : Type*} {I₀ J₀ : ι → Type*}
    (s : ∀ t, J₀ t ↪ J) (A₀ : ∀ t, Matrix (I₀ t) (J₀ t) ℝ)
    {t : ι} {i₀ : I₀ t} {j : J}
    (p : Σ t', I₀ t') [Decidable (∃ y : J₀ p.1, s p.1 y = j)]
    (hp : p = ⟨t, i₀⟩) (hj : j ∉ Set.range (s t)) :
    (if hj' : ∃ y : J₀ p.1, s p.1 y = j then A₀ p.1 p.2 hj'.choose else 0) = 0 := by
  subst hp
  rw [dite_eq_right fun ⟨y, hy⟩ ↦ hj ⟨y, hy⟩]

private theorem assembleMixedRight_sub_aux {ι : Type*} {J₀ K₀ : ι → Type*}
    (s : ∀ t, J₀ t ↪ J) (B₀ : ∀ t, Matrix (J₀ t) (K₀ t) ℝ)
    {t : ι} {j₀ : J₀ t} {k₀ : K₀ t} {j : J}
    (p : Σ t', K₀ t') [Decidable (∃ y : J₀ p.1, s p.1 y = j)]
    (hp : p = ⟨t, k₀⟩) (hj_eq : j = s t j₀) :
    (if hj : ∃ y : J₀ p.1, s p.1 y = j then B₀ p.1 hj.choose p.2 else 0) = B₀ t j₀ k₀ := by
  subst hp hj_eq
  have hj : ∃ y : J₀ t, s t y = s t j₀ := ⟨j₀, rfl⟩
  rw [dite_eq_left hj, (s t).injective hj.choose_spec]

private theorem assembleMixedRight_off_aux {ι : Type*} {J₀ K₀ : ι → Type*}
    (s : ∀ t, J₀ t ↪ J) (B₀ : ∀ t, Matrix (J₀ t) (K₀ t) ℝ)
    {t : ι} {k₀ : K₀ t} {j : J}
    (p : Σ t', K₀ t') [Decidable (∃ y : J₀ p.1, s p.1 y = j)]
    (hp : p = ⟨t, k₀⟩) (hj : j ∉ Set.range (s t)) :
    (if hj' : ∃ y : J₀ p.1, s p.1 y = j then B₀ p.1 hj'.choose p.2 else 0) = 0 := by
  subst hp
  rw [dite_eq_right fun ⟨y, hy⟩ ↦ hj ⟨y, hy⟩]

private theorem choose_sigma_eq_of_disj {ι : Type*} {X₀ : ι → Type*} {X : Type*}
    (f : ∀ t, X₀ t ↪ X)
    (hf_disj : Pairwise fun t₁ t₂ ↦ Disjoint (Set.range (f t₁)) (Set.range (f t₂)))
    {t : ι} {x₀ : X₀ t} (p : Σ t', X₀ t') (hp : f p.1 p.2 = f t x₀) :
    p = ⟨t, x₀⟩ := by
  rcases p with ⟨t', x'⟩
  have ht : t' = t := by
    by_contra hne
    exact Set.disjoint_left.mp (hf_disj hne) ⟨x', rfl⟩ ⟨x₀, hp.symm⟩
  rcases ht with rfl
  rcases (f t').injective hp with rfl
  rfl

/-- Submatrix recovery on `assembleMixedLeft` when test row embeddings are pairwise disjoint. -/
theorem assembleMixedLeft_apply_sub {ι : Type*} {I₀ J₀ : ι → Type*}
    (A_bg : Matrix I J ℝ) (r : ∀ t, I₀ t ↪ I) (s : ∀ t, J₀ t ↪ J)
    (hr_disj : Pairwise fun t₁ t₂ ↦ Disjoint (Set.range (r t₁)) (Set.range (r t₂)))
    (A₀ : ∀ t, Matrix (I₀ t) (J₀ t) ℝ) (t : ι) (i₀ : I₀ t) (j₀ : J₀ t) :
    assembleMixedLeft A_bg r s A₀ (r t i₀) (s t j₀) = A₀ t i₀ j₀ := by
  classical
  dsimp only [assembleMixedLeft, Matrix.of_apply]
  have hi : ∃ p : Σ t', I₀ t', r p.1 p.2 = r t i₀ := ⟨⟨t, i₀⟩, rfl⟩
  rw [dite_eq_left hi]
  exact assembleMixedLeft_sub_aux s A₀ hi.choose
    (choose_sigma_eq_of_disj r hr_disj hi.choose hi.choose_spec) rfl

/-- Off-support rows of `assembleMixedLeft` vanish outside `Set.range (s t)`. -/
theorem assembleMixedLeft_apply_off {ι : Type*} {I₀ J₀ : ι → Type*}
    (A_bg : Matrix I J ℝ) (r : ∀ t, I₀ t ↪ I) (s : ∀ t, J₀ t ↪ J)
    (hr_disj : Pairwise fun t₁ t₂ ↦ Disjoint (Set.range (r t₁)) (Set.range (r t₂)))
    (A₀ : ∀ t, Matrix (I₀ t) (J₀ t) ℝ) (t : ι) (i₀ : I₀ t) {j : J}
    (hj : j ∉ Set.range (s t)) :
    assembleMixedLeft A_bg r s A₀ (r t i₀) j = 0 := by
  classical
  dsimp only [assembleMixedLeft, Matrix.of_apply]
  have hi : ∃ p : Σ t', I₀ t', r p.1 p.2 = r t i₀ := ⟨⟨t, i₀⟩, rfl⟩
  rw [dite_eq_left hi]
  exact assembleMixedLeft_off_aux s A₀ hi.choose
    (choose_sigma_eq_of_disj r hr_disj hi.choose hi.choose_spec) hj

/-- Submatrix recovery on `assembleMixedRight` when test column embeddings are pairwise disjoint. -/
theorem assembleMixedRight_apply_sub {ι : Type*} {J₀ K₀ : ι → Type*}
    (B_bg : Matrix J K ℝ) (s : ∀ t, J₀ t ↪ J) (c : ∀ t, K₀ t ↪ K)
    (hc_disj : Pairwise fun t₁ t₂ ↦ Disjoint (Set.range (c t₁)) (Set.range (c t₂)))
    (B₀ : ∀ t, Matrix (J₀ t) (K₀ t) ℝ) (t : ι) (j₀ : J₀ t) (k₀ : K₀ t) :
    assembleMixedRight B_bg s c B₀ (s t j₀) (c t k₀) = B₀ t j₀ k₀ := by
  classical
  dsimp only [assembleMixedRight, Matrix.of_apply]
  have hk : ∃ p : Σ t', K₀ t', c p.1 p.2 = c t k₀ := ⟨⟨t, k₀⟩, rfl⟩
  rw [dite_eq_left hk]
  exact assembleMixedRight_sub_aux s B₀ hk.choose
    (choose_sigma_eq_of_disj c hc_disj hk.choose hk.choose_spec) rfl

/-- Off-support columns of `assembleMixedRight` vanish outside `Set.range (s t)`. -/
theorem assembleMixedRight_apply_off {ι : Type*} {J₀ K₀ : ι → Type*}
    (B_bg : Matrix J K ℝ) (s : ∀ t, J₀ t ↪ J) (c : ∀ t, K₀ t ↪ K)
    (hc_disj : Pairwise fun t₁ t₂ ↦ Disjoint (Set.range (c t₁)) (Set.range (c t₂)))
    (B₀ : ∀ t, Matrix (J₀ t) (K₀ t) ℝ) (t : ι) (k₀ : K₀ t) {j : J}
    (hj : j ∉ Set.range (s t)) :
    assembleMixedRight B_bg s c B₀ j (c t k₀) = 0 := by
  classical
  dsimp only [assembleMixedRight, Matrix.of_apply]
  have hk : ∃ p : Σ t', K₀ t', c p.1 p.2 = c t k₀ := ⟨⟨t, k₀⟩, rfl⟩
  rw [dite_eq_left hk]
  exact assembleMixedRight_off_aux s B₀ hk.choose
    (choose_sigma_eq_of_disj c hc_disj hk.choose hk.choose_spec) hj

/-- Assembling a mixed test matrix from nonoverlapping subtests preserves Grade `A` and Grade `B`
on every embedded subblock `(r t, c t)` of `Chat`. -/
theorem assembleMixed_subblock_grades [Fintype J]
    {ι : Type*} {I₀ J₀ K₀ : ι → Type*} [∀ t, Fintype (J₀ t)]
    (A_bg : Matrix I J ℝ) (B_bg : Matrix J K ℝ)
    (r : ∀ t, I₀ t ↪ I) (s : ∀ t, J₀ t ↪ J) (c : ∀ t, K₀ t ↪ K)
    (hr_disj : Pairwise fun t₁ t₂ ↦ Disjoint (Set.range (r t₁)) (Set.range (r t₂)))
    (hc_disj : Pairwise fun t₁ t₂ ↦ Disjoint (Set.range (c t₁)) (Set.range (c t₂)))
    (A₀ : ∀ t, Matrix (I₀ t) (J₀ t) ℝ) (B₀ : ∀ t, Matrix (J₀ t) (K₀ t) ℝ)
    (Chat : Matrix I K ℝ) {f eps : ℝ} :
    (IsGemmGradeA f eps (assembleMixedLeft A_bg r s A₀) (assembleMixedRight B_bg s c B₀) Chat →
      ∀ t, IsGemmGradeA f eps (A₀ t) (B₀ t) (Chat.submatrix (r t) (c t))) ∧
    (∀ [Nonempty J] [∀ t, Nonempty (J₀ t)],
      IsGemmGradeB f eps (assembleMixedLeft A_bg r s A₀) (assembleMixedRight B_bg s c B₀) Chat →
        ∀ t, IsGemmGradeB f eps (A₀ t) (B₀ t) (Chat.submatrix (r t) (c t))) := by
  refine ⟨fun hGA t ↦ mixedBlock_submatrix_gradeA (r t) (s t) (c t) (s t).injective _ _ Chat
      (A₀ t) (B₀ t) (assembleMixedLeft_apply_sub A_bg r s hr_disj A₀ t)
      (assembleMixedRight_apply_sub B_bg s c hc_disj B₀ t)
      (fun i _ j hj ↦ Or.inl (assembleMixedLeft_apply_off A_bg r s hr_disj A₀ t i hj)) hGA,
    fun [Nonempty J] [∀ t, Nonempty (J₀ t)] hGB t ↦ mixedBlock_submatrix_gradeB (r t) (s t) (c t)
      (s t).injective _ _ Chat (A₀ t) (B₀ t)
      (assembleMixedLeft_apply_sub A_bg r s hr_disj A₀ t)
      (assembleMixedRight_apply_sub B_bg s c hc_disj B₀ t)
      (assembleMixedLeft_apply_off A_bg r s hr_disj A₀ t)
      (assembleMixedRight_apply_off B_bg s c hc_disj B₀ t) hGB⟩

end MixedTests

/-! ### Section 4.1: Quadratic `f_B(n)` vs Linear `f_A(n)` Grade Separation -/

section QuadraticFB

private theorem sum_range_two_mul_add_one_mul_sq_le : ∀ K : ℕ,
    ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 / 2
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_range_two_mul_add_one_mul_sq_le K
    push_cast
    nlinarith [sq_nonneg (K : ℝ)]

/-- Grade `A` (`O(n)`) versus Grade `B` (`Ω(n²)`) separation on the binary64 `seqRnDot53` example
with `n = K ^ 2` (`1 ≤ K ≤ 2 ^ 26`). -/
theorem quadratic_fB_gradeA_vs_gradeB {I J' : Type*} [Nonempty I] [Nonempty J']
    {K : ℕ} [NeZero K] (hK2 : K ≤ 2 ^ 26) :
    let x : Fin (K ^ 2) → ℝ := fun i ↦ 1 - (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)
    let y : Fin (K ^ 2) → ℝ := fun i ↦ 1 + (Nat.sqrt i.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ)
    let A : Matrix I (Fin (K ^ 2)) ℝ := Matrix.of fun _ j ↦ x j
    let B : Matrix (Fin (K ^ 2)) J' ℝ := Matrix.of fun j _ ↦ y j
    let Chat : Matrix I J' ℝ := Matrix.of fun i l ↦ seqRnDot53 (fun j ↦ A i j) (fun j ↦ B j l)
    IsGemmGradeA ((1 / 2) * (K ^ 2 : ℝ)) FloatingPoint.binary64UnitRoundoff A B Chat ∧
      ∀ f : ℝ, IsGemmGradeB f FloatingPoint.binary64UnitRoundoff A B Chat →
        (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 6 ≤ f := by
  intro x y A B Chat
  obtain ⟨hrn, hexact, herr_lb, hrm_cm⟩ := quadratic_fB_seqRnDot53 (I := I) (J' := J') hK2
  have hu_eq : FloatingPoint.binary64UnitRoundoff = (2 : ℝ) ^ (-53 : ℤ) :=
    FloatingPoint.binary64UnitRoundoff_eq
  have hu_pos : 0 < FloatingPoint.binary64UnitRoundoff := by
    rw [FloatingPoint.binary64UnitRoundoff_def]; exact FloatingPoint.unitRoundoff_pos 53
  have hz54 : (2 : ℝ) ^ (-54 : ℤ) = FloatingPoint.binary64UnitRoundoff / 2 := by
    rw [hu_eq, show (-53 : ℤ) = -54 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one]; ring
  have hKpos : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast NeZero.one_le
  have hK26 : (K : ℝ) ≤ (2 ^ 26 : ℕ) := by exact_mod_cast hK2
  have hsum_ub : ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 / 2 :=
    sum_range_two_mul_add_one_mul_sq_le K
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  have hx_nn : ∀ j : Fin (K ^ 2), 0 ≤ x j := fun j ↦ by
    have hsq : (Nat.sqrt j.val : ℝ) ≤ ((2 ^ 26 : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Nat.sqrt_lt'.mpr j.isLt).le hK2
    have hhalf : ((2 ^ 26 : ℕ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 := by norm_num
    have hmul : (Nat.sqrt j.val : ℝ) * (2 : ℝ) ^ (-27 : ℤ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (2 : ℝ) ^ (-27 : ℤ))).trans_eq hhalf
    dsimp only [x]; exact sub_nonneg.mpr (hmul.trans (by norm_num))
  have hy_nn : ∀ j : Fin (K ^ 2), 0 ≤ y j := fun j ↦ by dsimp only [y]; positivity
  refine ⟨?_, fun f hGB ↦ ?_⟩
  · rw [isGemmGradeA_iff]; intro i l; rw [gemmError_apply]
    have hChat : Chat i l = (K ^ 2 : ℝ) := hrn
    have hAB_eq : (A * B) i l = ∑ j : Fin (K ^ 2), x j * y j := Matrix.mul_apply
    have hAbs_eq : (Matrix.entryAbs A * Matrix.entryAbs B) i l = ∑ j : Fin (K ^ 2), x j * y j := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.entryAbs_apply, A, B, Matrix.of_apply,
          abs_of_nonneg (hx_nn j), abs_of_nonneg (hy_nn j)]
    have herr_ub : |Chat i l - (A * B) i l| ≤
        (1 / 4) * (K : ℝ) ^ 4 * FloatingPoint.binary64UnitRoundoff := by
      rw [hChat, hAB_eq, hexact, sub_sub_cancel, abs_of_nonneg (by positivity), hz54]
      calc (∑ m ∈ Finset.range K, (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2) *
            (FloatingPoint.binary64UnitRoundoff / 2)
          ≤ ((K : ℝ) ^ 4 / 2) * (FloatingPoint.binary64UnitRoundoff / 2) :=
            mul_le_mul_of_nonneg_right hsum_ub (by positivity)
        _ = (1 / 4) * (K : ℝ) ^ 4 * FloatingPoint.binary64UnitRoundoff := by ring
    have hAB_lb : (1 / 2) * (K : ℝ) ^ 2 ≤ (Matrix.entryAbs A * Matrix.entryAbs B) i l := by
      rw [hAbs_eq, hexact]
      have hK4 : (K : ℝ) ^ 4 * (2 : ℝ) ^ (-54 : ℤ) ≤ (K : ℝ) ^ 2 / 4 := by
        have hsq26 : (K : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ) ≤ 1 / 4 := by
          have hpow : (K : ℝ) ^ 2 ≤ ((2 ^ 26 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg K) hK26 2
          have hquarter : ((2 ^ 26 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ) = 1 / 4 := by norm_num
          exact (mul_le_mul_of_nonneg_right hpow
            (by positivity : 0 ≤ (2 : ℝ) ^ (-54 : ℤ))).trans_eq hquarter
        calc (K : ℝ) ^ 4 * (2 : ℝ) ^ (-54 : ℤ)
            = (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 * (2 : ℝ) ^ (-54 : ℤ)) := by ring
          _ ≤ (K : ℝ) ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hsq26 (sq_nonneg _)
          _ = (K : ℝ) ^ 2 / 4 := by ring
      have hterm_ub := mul_le_mul_of_nonneg_right hsum_ub (by positivity : 0 ≤ (2 : ℝ) ^ (-54 : ℤ))
      linarith
    have hprod_lb : (1 / 4) * (K : ℝ) ^ 4 * FloatingPoint.binary64UnitRoundoff ≤
        ((1 / 2) * (K ^ 2 : ℝ)) * FloatingPoint.binary64UnitRoundoff *
          (Matrix.entryAbs A * Matrix.entryAbs B) i l := by
      calc (1 / 4) * (K : ℝ) ^ 4 * FloatingPoint.binary64UnitRoundoff
          = ((1 / 2) * (K ^ 2 : ℝ)) * FloatingPoint.binary64UnitRoundoff *
              ((1 / 2) * (K : ℝ) ^ 2) := by ring
        _ ≤ ((1 / 2) * (K ^ 2 : ℝ)) * FloatingPoint.binary64UnitRoundoff *
              (Matrix.entryAbs A * Matrix.entryAbs B) i l :=
            mul_le_mul_of_nonneg_left hAB_lb (by positivity)
    exact herr_ub.trans hprod_lb
  · rcases ‹Nonempty I› with ⟨i⟩; rcases ‹Nonempty J'› with ⟨l⟩
    have hb := (isGemmGradeB_iff f FloatingPoint.binary64UnitRoundoff A B Chat).mp hGB i l
    have hChat_eq : gemmError A B Chat i l = seqRnDot53 x y - ∑ j : Fin (K ^ 2), x j * y j := by
      rw [gemmError_apply, Matrix.mul_apply]; rfl
    rw [hChat_eq] at hb
    let z0 : Fin (K ^ 2) := ⟨0, pow_pos (NeZero.pos K) 2⟩
    have hx0 : x z0 = 1 := by simp [x, z0]
    have hy0 : y z0 = 1 := by simp [y, z0]
    have hrm_ge : 1 ≤ rowmax (Matrix.entryAbs A) i := by
      simpa [Matrix.entryAbs_apply, A, hx0] using le_rowmax (Matrix.entryAbs A) i z0
    have hcm_ge : 1 ≤ colmax (Matrix.entryAbs B) l := by
      simpa [Matrix.entryAbs_apply, B, hy0] using le_colmax (Matrix.entryAbs B) z0 l
    have hrc_pos : 0 < rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) l := by
      nlinarith
    have hrc_ub : rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) l ≤ 3 / 2 := by
      have hK1 : ((K - 1 : ℕ) : ℝ) ≤ ((2 ^ 26 : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Nat.sub_le K 1) hK2
      have hhalf : ((2 ^ 26 : ℕ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 := by norm_num
      have hmul : ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ (2 : ℝ) ^ (-27 : ℤ))).trans_eq hhalf
      have hrm_il : rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) l ≤
          1 + ((K - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-27 : ℤ) := hrm_cm i l
      exact hrm_il.trans (by linarith only [hmul])
    have hf_nn : 0 ≤ f := by
      have h0 : 0 ≤ f * FloatingPoint.binary64UnitRoundoff *
          (rowmax (Matrix.entryAbs A) i * colmax (Matrix.entryAbs B) l) :=
        le_trans (mul_nonneg (by positivity) hu_pos.le) (herr_lb.trans hb)
      exact nonneg_of_mul_nonneg_left
        (nonneg_of_mul_nonneg_left h0 hrc_pos) hu_pos
    have hcomb : (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 4 * FloatingPoint.binary64UnitRoundoff ≤
        f * FloatingPoint.binary64UnitRoundoff * (3 / 2) :=
      (herr_lb.trans hb).trans (mul_le_mul_of_nonneg_left hrc_ub (mul_nonneg hf_nn hu_pos.le))
    have hdiv : (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / 4 ≤ f * (3 / 2) :=
      le_of_mul_le_mul_right (hcomb.trans_eq (by ring)) hu_pos
    linarith

end QuadraticFB

end Papers.arxiv_2609_12307
