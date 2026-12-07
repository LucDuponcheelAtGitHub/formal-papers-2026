module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_23217.MatrixInequalities

/-!
# Schur Complement Reductions for the Combined LMIs of Theorem 1

This module establishes the Schur-complement equivalence between the jointly feasible combined
LMIs `Papers.«arxiv-2604.23217».lmiCombined1`, `Papers.«arxiv-2604.23217».lmiCombined2` and the
combined Lyapunov-Krasovskii quadratic inequalities `(Q₁ - Q₂) + (R₁ + T̄ R₂) < 0` and
`(Q₁ - Q₂) + (R₁ + T̄ R₃) < 0`, together with the combined perturbed convex combination bound
in Theorem 1 / Appendix A of Gootzen and Chong (2026) (`arXiv:2604.23217v1`).

## Main declarations

- `Papers.«arxiv-2604.23217».q1_sub_q2_add_r1_add_r2_negDef`:
  `(-lmiCombined1 ...).PosDef` implies `(-(q1Mat - q2Mat + (r1Mat + T̄ r2Mat))).PosDef`.
- `Papers.«arxiv-2604.23217».q1_sub_q2_add_r1_add_r3_negDef`:
  `(-lmiCombined2 ...).PosDef` implies `(-(q1Mat - q2Mat + (r1Mat + T̄ r3Mat))).PosDef`.
- `Papers.«arxiv-2604.23217».exists_eps_kappa_convex_neg_combined`:
  joint feasibility of `lmiCombined1` and `lmiCombined2` yields `ε ∈ (0, 1)` and `κ > 0`
  uniformly bounding `(Q₁ - Q₂) + R₁ + (τ / (1 - ε)) R₂ + (T̄ - τ) R₃` below `-κ I`.

## Source correspondence

- `main-v1.tex`, Theorem 1 (`main-v1.tex:337-359`) and Appendix A
  (`main-v1.tex:868-872`, Eq. `(38)`).
- Combined LMIs `lmiCombined1` and `lmiCombined2` repair the infeasible separated conditions
  Eq. `(38)`.
-/

public section

open Matrix WithLp Set
open scoped ComplexOrder

namespace Papers.arxiv_2604_23217

section CombinedLMISchur

variable {ι μ : Type*} [Fintype ι] [Fintype μ]

private noncomputable def lmi1Grid [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    Fin 9 → Fin 9 → Matrix ι ι ℝ := ![
  ![P1 * A + Aᵀ * P1 + ν • 1 - P3 + N 0 + (N 0)ᵀ,
    P1 * L * CStar + P3 - N 0 + (N 1)ᵀ,
    P1 * B + Cᵀ * U + (N 2)ᵀ, P1 * B + CStarᵀ * Kᵀ * U + (N 3)ᵀ,
    P1 + (N 4)ᵀ, P1 + (N 5)ᵀ, 0, Aᵀ * P2, N 0],
  ![CStarᵀ * Lᵀ * P1 + P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ,
    -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ, -(CStarᵀ * Kᵀ * U), CStarᵀ * Lᵀ * P2, N 1],
  ![Bᵀ * P1 + U * C + N 2, -(N 2), (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0, Bᵀ * P2, N 2],
  ![Bᵀ * P1 + U * K * CStar + N 3, -(N 3), 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, Bᵀ * P2, N 3],
  ![P1 + N 4, -(N 4), 0, 0, (-μd) • 1, 0, 0, P2, N 4],
  ![P1 + N 5, -(N 5), 0, 0, 0, (-μw) • 1, 0, P2, N 5],
  ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹), 0, 0],
  ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, 0, (-Tmax⁻¹) • P2, 0],
  ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, 0, (-Tmax⁻¹) • P2]
]

private noncomputable def lmi2Grid [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    Fin 8 → Fin 8 → Matrix ι ι ℝ := ![
  ![P1 * A + Aᵀ * P1 + ν • 1 + Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
    P1 * L * CStar + Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
    P1 * B + Cᵀ * U + Tmax • (P3 * B) + (N 2)ᵀ,
    P1 * B + CStarᵀ * Kᵀ * U + Tmax • (P3 * B) + (N 3)ᵀ,
    P1 + Tmax • P3 + (N 4)ᵀ, P1 + Tmax • P3 + (N 5)ᵀ, 0, Aᵀ * P2],
  ![CStarᵀ * Lᵀ * P1 + Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
    -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
    -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
    -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ,
    -(CStarᵀ * Kᵀ * U), CStarᵀ * Lᵀ * P2],
  ![Bᵀ * P1 + U * C + Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2,
    (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0, Bᵀ * P2],
  ![Bᵀ * P1 + U * K * CStar + Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3,
    0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, Bᵀ * P2],
  ![P1 + Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, (-μd) • 1, 0, 0, P2],
  ![P1 + Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, (-μw) • 1, 0, P2],
  ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹), 0],
  ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, 0, (-Tmax⁻¹) • P2]
]

private lemma blockMat_neg_lmiCombined1_symm [DecidableEq ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K L : Matrix ι μ ℝ} {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax : ℝ}
    (hζ : ∀ i, 0 < ζ i) (hP1 : P1.IsHermitian) (hP2 : P2.IsHermitian) (hP3 : P3.IsHermitian) :
    let U := diagonal u
    let EBar := diagonal ζ
    let M := lmi1Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
    ∀ a b : Fin 9, (-M a b)ᵀ = -M b a := by
  intro U EBar M a b
  have hP1t : P1ᵀ = P1 := hP1.eq
  have hP2t : P2ᵀ = P2 := hP2.eq
  have hP3t : P3ᵀ = P3 := hP3.eq
  have hUt : Uᵀ = U := diagonal_transpose u
  have hUEt : (U * EBar⁻¹)ᵀ = U * EBar⁻¹ := by
    rw [diagonal_inv_of_pos hζ, diagonal_mul_diagonal, diagonal_transpose]
  rw [Matrix.transpose_neg]
  congr 1
  fin_cases a <;> fin_cases b <;>
    simp only [M, lmi1Grid, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.transpose_add,
      Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      hP1t, hP2t, hP3t, hUt, hUEt, Matrix.mul_assoc] <;>
    abel

private lemma lmi1Grid_top_eq [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ)
    (a b : Fin 6) (i j : ι) :
    (-lmi1Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
        a.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc -
      (if a = 1 ∧ b = 1 then CStarᵀ * Kᵀ * U * EBar * K * CStar else 0)) i j =
      -((q1Mat A B CStar L P1 - q2Mat C EBar U CStar K ν μd μw) (a, i) (b, j) +
        (q5Mat N + q6Mat P3) (a, i) (b, j)) := by
  rw [q1Mat_def, q2Mat_def, q5Mat_def, q6Mat_def]
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, blockMat_apply]
  suffices hmat :
      (-lmi1Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
          a.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc -
        (if a = 1 ∧ b = 1 then CStarᵀ * Kᵀ * U * EBar * K * CStar else 0)) =
        -((![![P1 * A + Aᵀ * P1, P1 * L * CStar, P1 * B, P1 * B, P1, P1],
            ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0], ![Bᵀ * P1, 0, 0, 0, 0, 0],
            ![Bᵀ * P1, 0, 0, 0, 0, 0], ![P1, 0, 0, 0, 0, 0],
            ![P1, 0, 0, 0, 0, 0]] a b -
          ![![(-ν) • 1, 0, -(Cᵀ * U), -(CStarᵀ * Kᵀ * U), 0, 0],
            ![0, -(CStarᵀ * Kᵀ * U * EBar * K * CStar), 0, 0, 0, 0],
            ![-(U * C), 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
            ![-(U * K * CStar), 0, 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0],
            ![0, 0, 0, 0, μd • 1, 0], ![0, 0, 0, 0, 0, μw • 1]] a b) +
          (![![N 0 + (N 0)ᵀ, -N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ],
            ![N 1 - (N 0)ᵀ, -N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ],
            ![N 2, -N 2, 0, 0, 0, 0], ![N 3, -N 3, 0, 0, 0, 0],
            ![N 4, -N 4, 0, 0, 0, 0], ![N 5, -N 5, 0, 0, 0, 0]] a b +
          ![![-P3, P3, 0, 0, 0, 0], ![P3, -P3, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] a b)) by
    exact congrArg (fun X : Matrix ι ι ℝ ↦ X i j) hmat
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    simp only [and_self, ↓reduceIte]
    rw [show (1 : Fin 6).castSucc.castSucc.castSucc = ⟨1, by omega⟩ from rfl]
    dsimp only [lmi1Grid]
    repeat first | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg,
      neg_add_rev, neg_neg, zero_add, Matrix.mul_assoc]
    abel
  · simp only [h11, ↓reduceIte, sub_zero]
    rw [show a.castSucc.castSucc.castSucc = ⟨a.1, by omega⟩ from rfl,
      show b.castSucc.castSucc.castSucc = ⟨b.1, by omega⟩ from rfl]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b
    all_goals
      first
      | exact absurd ⟨rfl, rfl⟩ h11
      | (dsimp only [lmi1Grid]
         repeat first | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
         simp only [sub_eq_add_neg, neg_add_rev, neg_neg, neg_zero, add_zero, zero_add,
           neg_smul, Matrix.mul_assoc])
    all_goals abel

/-- Schur complement of `lmiCombined1`: if `(-lmiCombined1 ...).PosDef`, `0 < Tmax`, `u > 0`,
`ζ > 0`, `P1, P3` Hermitian, and `P2.PosDef`, then
`(-((q1Mat - q2Mat) + (r1Mat + Tmax • r2Mat))).PosDef`. -/
theorem q1_sub_q2_add_r1_add_r2_negDef [DecidableEq ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K L : Matrix ι μ ℝ} {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax : ℝ}
    (hT : 0 < Tmax) (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i)
    (hP1 : P1.IsHermitian) (hP2 : P2.PosDef) (hP3 : P3.IsHermitian)
    (hlmi : (-lmiCombined1 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
      ν μd μw Tmax).PosDef) :
    (-((q1Mat A B CStar L P1 - q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw) +
      (r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N))).PosDef := by
  let U := diagonal u
  let EBar := diagonal ζ
  let M := lmi1Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
  have hUE_pos : (U * EBar⁻¹).PosDef := diagonal_mul_inv_posDef hu hζ
  have hUE_comm : U * (U * EBar⁻¹)⁻¹ * U = U * EBar := diagonal_mul_inv_cancel_comm hu hζ
  have hSym := blockMat_neg_lmiCombined1_symm (A := A) (B := B) (C := C) (CStar := CStar)
    (K := K) (L := L) (N := N) (u := u) (ν := ν) (μd := μd) (μw := μw) (Tmax := Tmax)
    hζ hP1 hP2.1 hP3
  have hD_pos : (Tmax⁻¹ • P2).PosDef := hP2.smul (inv_pos.mpr hT)
  have hD8 : (-M (Fin.last 8) (Fin.last 8)).PosDef := by
    have hdiag : -M (Fin.last 8) (Fin.last 8) = Tmax⁻¹ • P2 := by simp [M, lmi1Grid]
    rwa [hdiag]
  have hNeg :
      (-lmiCombined1 A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax) =
        blockMat (fun a b ↦ -M a b) := by
    rw [lmiCombined1_def]
    ext ⟨a, i⟩ ⟨b, j⟩; rfl
  rw [hNeg, blockMat_schur_posDef_iff (fun a b ↦ -M a b) hSym hD8] at hlmi
  let M8 : Fin 8 → Fin 8 → Matrix ι ι ℝ := fun a b ↦
    -M a.castSucc b.castSucc -
      (-M a.castSucc (Fin.last 8)) * (-M (Fin.last 8) (Fin.last 8))⁻¹ *
        (-M (Fin.last 8) b.castSucc)
  have hSym8 : ∀ a b : Fin 8, (M8 a b)ᵀ = M8 b a := fun a b ↦ schur_step_symm hSym a b
  have hD7 : (M8 (Fin.last 7) (Fin.last 7)).PosDef := by
    have h77 : M8 (Fin.last 7) (Fin.last 7) = Tmax⁻¹ • P2 := by simp [M8, M, lmi1Grid]
    rw [h77]; exact hD_pos
  rw [blockMat_schur_posDef_iff M8 hSym8 hD7] at hlmi
  let M7 : Fin 7 → Fin 7 → Matrix ι ι ℝ := fun a b ↦
    M8 a.castSucc b.castSucc -
      M8 a.castSucc (Fin.last 7) * (M8 (Fin.last 7) (Fin.last 7))⁻¹ *
        M8 (Fin.last 7) b.castSucc
  have hSym7 : ∀ a b : Fin 7, (M7 a b)ᵀ = M7 b a := fun a b ↦ schur_step_symm hSym8 a b
  have hD6 : (M7 (Fin.last 6) (Fin.last 6)).PosDef := by
    have h66 : M7 (Fin.last 6) (Fin.last 6) = U * EBar⁻¹ := by simp [M7, M8, M, lmi1Grid]
    rw [h66]; exact hUE_pos
  rw [blockMat_schur_posDef_iff M7 hSym7 hD6] at hlmi
  have hP2_det : IsUnit P2.det := IsUnit.mk0 P2.det hP2.det_pos.ne'
  have hP2_mul_inv : P2 * P2⁻¹ = 1 := Matrix.mul_nonsing_inv P2 hP2_det
  have hP2_left : ∀ X : Matrix ι ι ℝ, P2 * (P2⁻¹ * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hP2_mul_inv, Matrix.one_mul]
  have hInv : (Tmax⁻¹ • P2)⁻¹ = Tmax • P2⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, hP2_mul_inv]
  have hD8_inv : (-M (Fin.last 8) (Fin.last 8))⁻¹ = Tmax • P2⁻¹ := by
    have : -M (Fin.last 8) (Fin.last 8) = Tmax⁻¹ • P2 := by simp [M, lmi1Grid]
    rw [this, hInv]
  have hD7_inv : (M8 (Fin.last 7) (Fin.last 7))⁻¹ = Tmax • P2⁻¹ := by
    have : M8 (Fin.last 7) (Fin.last 7) = Tmax⁻¹ • P2 := by simp [M8, M, lmi1Grid]
    rw [this, hInv]
  have hD6_inv : (M7 (Fin.last 6) (Fin.last 6))⁻¹ = (U * EBar⁻¹)⁻¹ := by
    simp [M7, M8, M, lmi1Grid]
  let Mcol : Fin 6 → Matrix ι ι ℝ := ![A, L * CStar, B, B, 1, 1]
  have h_a8 (a : Fin 6) : -M a.castSucc.castSucc.castSucc (Fin.last 8) = -N a := by
    fin_cases a <;> simp [M, lmi1Grid]
  have h_8b (b : Fin 6) : -M (Fin.last 8) b.castSucc.castSucc.castSucc = -(N b)ᵀ := by
    fin_cases b <;> simp [M, lmi1Grid]
  have h_a7 (a : Fin 6) :
      -M a.castSucc.castSucc.castSucc (Fin.last 7).castSucc = -(Mcol a)ᵀ * P2 := by
    fin_cases a <;> simp [M, Mcol, lmi1Grid]
  have h_7b (b : Fin 6) :
      -M (Fin.last 7).castSucc b.castSucc.castSucc.castSucc = -P2 * Mcol b := by
    fin_cases b <;> simp [M, Mcol, lmi1Grid, Matrix.mul_assoc]
  have h_a6 (a : Fin 6) :
      -M a.castSucc.castSucc.castSucc (Fin.last 6).castSucc.castSucc =
        if a = 1 then CStarᵀ * Kᵀ * U else 0 := by
    fin_cases a <;> simp [M, lmi1Grid]
  have h_6b (b : Fin 6) :
      -M (Fin.last 6).castSucc.castSucc b.castSucc.castSucc.castSucc =
        if b = 1 then U * K * CStar else 0 := by
    fin_cases b <;> simp [M, lmi1Grid]
  have h_68 : -M (Fin.last 6).castSucc.castSucc (Fin.last 8) = 0 := by simp [M, lmi1Grid]
  have h_86 : -M (Fin.last 8) (Fin.last 6).castSucc.castSucc = 0 := by simp [M, lmi1Grid]
  have h_78 : -M (Fin.last 7).castSucc (Fin.last 8) = 0 := by simp [M, lmi1Grid]
  have h_87 : -M (Fin.last 8) (Fin.last 7).castSucc = 0 := by simp [M, lmi1Grid]
  have h_67 : -M (Fin.last 6).castSucc.castSucc (Fin.last 7).castSucc = 0 := by
    simp [M, lmi1Grid]
  have h_76 : -M (Fin.last 7).castSucc (Fin.last 6).castSucc.castSucc = 0 := by
    simp [M, lmi1Grid]
  have h_M8_a7 (a : Fin 6) : M8 a.castSucc.castSucc (Fin.last 7) = -(Mcol a)ᵀ * P2 := by
    change -M a.castSucc.castSucc.castSucc (Fin.last 7).castSucc -
        (-M a.castSucc.castSucc.castSucc (Fin.last 8)) * (-M (Fin.last 8) (Fin.last 8))⁻¹ *
          (-M (Fin.last 8) (Fin.last 7).castSucc) = -(Mcol a)ᵀ * P2
    rw [h_87, mul_zero, sub_zero, h_a7]
  have h_M8_7b (b : Fin 6) : M8 (Fin.last 7) b.castSucc.castSucc = -P2 * Mcol b := by
    change -M (Fin.last 7).castSucc b.castSucc.castSucc.castSucc -
        (-M (Fin.last 7).castSucc (Fin.last 8)) * (-M (Fin.last 8) (Fin.last 8))⁻¹ *
          (-M (Fin.last 8) b.castSucc.castSucc.castSucc) = -P2 * Mcol b
    rw [h_78, zero_mul, zero_mul, sub_zero, h_7b]
  have h_M7_a6 (a : Fin 6) :
      M7 a.castSucc (Fin.last 6) = if a = 1 then CStarᵀ * Kᵀ * U else 0 := by
    change (-M a.castSucc.castSucc.castSucc (Fin.last 6).castSucc.castSucc -
        (-M a.castSucc.castSucc.castSucc (Fin.last 8)) * (-M (Fin.last 8) (Fin.last 8))⁻¹ *
          (-M (Fin.last 8) (Fin.last 6).castSucc.castSucc)) -
        M8 a.castSucc.castSucc (Fin.last 7) * (M8 (Fin.last 7) (Fin.last 7))⁻¹ *
          (-M (Fin.last 6).castSucc.castSucc (Fin.last 7).castSucc -
            (-M (Fin.last 6).castSucc.castSucc (Fin.last 8)) *
              (-M (Fin.last 8) (Fin.last 8))⁻¹ *
              (-M (Fin.last 8) (Fin.last 7).castSucc)) = _
    rw [h_86, h_67, h_87, h_a6]
    simp only [mul_zero, sub_zero]
  have h_M7_6b (b : Fin 6) :
      M7 (Fin.last 6) b.castSucc = if b = 1 then U * K * CStar else 0 := by
    change (-M (Fin.last 6).castSucc.castSucc b.castSucc.castSucc.castSucc -
        (-M (Fin.last 6).castSucc.castSucc (Fin.last 8)) * (-M (Fin.last 8) (Fin.last 8))⁻¹ *
          (-M (Fin.last 8) b.castSucc.castSucc.castSucc)) -
        (-M (Fin.last 7).castSucc (Fin.last 6).castSucc.castSucc -
          (-M (Fin.last 7).castSucc (Fin.last 8)) * (-M (Fin.last 8) (Fin.last 8))⁻¹ *
            (-M (Fin.last 8) (Fin.last 6).castSucc.castSucc)) *
            (M8 (Fin.last 7) (Fin.last 7))⁻¹ *
          M8 (Fin.last 7) b.castSucc.castSucc = _
    rw [h_68, h_76, h_78, h_6b]
    simp only [zero_mul, sub_zero]
  have hM16 :
      CStarᵀ * Kᵀ * U * (U * EBar⁻¹)⁻¹ * (U * K * CStar) =
        CStarᵀ * Kᵀ * U * EBar * K * CStar := by
    calc
      CStarᵀ * Kᵀ * U * (U * EBar⁻¹)⁻¹ * (U * K * CStar)
        = CStarᵀ * Kᵀ * (U * (U * EBar⁻¹)⁻¹ * U) * K * CStar := by simp only [Matrix.mul_assoc]
      _ = CStarᵀ * Kᵀ * (U * EBar) * K * CStar := by rw [hUE_comm]
      _ = CStarᵀ * Kᵀ * U * EBar * K * CStar := by simp only [Matrix.mul_assoc]
  have hBlock (a b : Fin 6) :
      M7 a.castSucc b.castSucc -
          M7 a.castSucc (Fin.last 6) * (M7 (Fin.last 6) (Fin.last 6))⁻¹ *
            M7 (Fin.last 6) b.castSucc =
        -M a.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc -
          Tmax • (N a * P2⁻¹ * (N b)ᵀ) -
          Tmax • ((Mcol a)ᵀ * P2 * Mcol b) -
          (if a = 1 ∧ b = 1 then CStarᵀ * Kᵀ * U * EBar * K * CStar else 0) := by
    have hM8_ab : M8 a.castSucc.castSucc b.castSucc.castSucc =
        -M a.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc -
          Tmax • (N a * P2⁻¹ * (N b)ᵀ) := by
      change -M a.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc -
          (-M a.castSucc.castSucc.castSucc (Fin.last 8)) * (-M (Fin.last 8) (Fin.last 8))⁻¹ *
            (-M (Fin.last 8) b.castSucc.castSucc.castSucc) = _
      rw [hD8_inv, h_a8, h_8b]
      simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul]
    have hM7_ab : M7 a.castSucc b.castSucc =
        M8 a.castSucc.castSucc b.castSucc.castSucc - Tmax • ((Mcol a)ᵀ * P2 * Mcol b) := by
      change M8 a.castSucc.castSucc b.castSucc.castSucc -
          M8 a.castSucc.castSucc (Fin.last 7) * (M8 (Fin.last 7) (Fin.last 7))⁻¹ *
            M8 (Fin.last 7) b.castSucc.castSucc = _
      rw [hD7_inv, h_M8_a7, h_M8_7b]
      congr 1
      calc
        (-(Mcol a)ᵀ * P2) * (Tmax • P2⁻¹) * (-P2 * Mcol b)
          = Tmax • ((Mcol a)ᵀ * (P2 * (P2⁻¹ * (P2 * Mcol b)))) := by
              simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
        _ = Tmax • ((Mcol a)ᵀ * (P2 * Mcol b)) := by rw [hP2_left (P2 * Mcol b)]
        _ = Tmax • ((Mcol a)ᵀ * P2 * Mcol b) := by simp only [Matrix.mul_assoc]
    rw [hM7_ab, hM8_ab, h_M7_a6, h_M7_6b, hD6_inv]
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb, hM16]
  have hEq :
      blockMat (fun a b : Fin 6 ↦
        M7 a.castSucc b.castSucc -
          M7 a.castSucc (Fin.last 6) * (M7 (Fin.last 6) (Fin.last 6))⁻¹ *
            M7 (Fin.last 6) b.castSucc) =
      -((q1Mat A B CStar L P1 - q2Mat C EBar U CStar K ν μd μw) +
        (r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N)) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [blockMat_apply, hBlock a b]
    have htop := lmi1Grid_top_eq A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax a b i j
    have hq3 : (Tmax • ((Mcol a)ᵀ * P2 * Mcol b)) i j =
        (Tmax • q3Mat A B CStar L P2) (a, i) (b, j) := by
      rw [q3Mat_def]; rfl
    have hq4 : (Tmax • (N a * P2⁻¹ * (N b)ᵀ)) i j =
        (Tmax • r2Mat P2 N) (a, i) (b, j) := by
      rw [r2Mat_def, q4Mat_def]; rfl
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply] at htop ⊢
    rw [hq3, hq4, r1Mat_def]
    simp only [Matrix.add_apply]
    dsimp only [M]
    linarith [htop]
  rwa [hEq] at hlmi

private lemma blockMat_neg_lmiCombined2_symm [DecidableEq ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K L : Matrix ι μ ℝ} {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax : ℝ}
    (hζ : ∀ i, 0 < ζ i) (hP1 : P1.IsHermitian) (hP2 : P2.IsHermitian) (hP3 : P3.IsHermitian) :
    let U := diagonal u
    let EBar := diagonal ζ
    let M := lmi2Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
    ∀ a b : Fin 8, (-M a b)ᵀ = -M b a := by
  intro U EBar M a b
  have hP1t : P1ᵀ = P1 := hP1.eq
  have hP2t : P2ᵀ = P2 := hP2.eq
  have hP3t : P3ᵀ = P3 := hP3.eq
  have hUt : Uᵀ = U := diagonal_transpose u
  have hUEt : (U * EBar⁻¹)ᵀ = U * EBar⁻¹ := by
    rw [diagonal_inv_of_pos hζ, diagonal_mul_diagonal, diagonal_transpose]
  rw [Matrix.transpose_neg]
  congr 1
  fin_cases a <;> fin_cases b <;>
    (dsimp only [M, lmi2Grid]
     repeat first | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
     simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
       Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
       Matrix.transpose_one, Matrix.transpose_zero, hP1t, hP2t, hP3t, hUt, hUEt,
       smul_add, smul_sub, Matrix.mul_assoc]) <;>
    abel

private lemma lmi2Grid_top_eq [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ)
    (a b : Fin 6) (i j : ι) :
    (-lmi2Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
        a.castSucc.castSucc b.castSucc.castSucc -
      (if a = 1 ∧ b = 1 then CStarᵀ * Kᵀ * U * EBar * K * CStar else 0)) i j =
      -((q1Mat A B CStar L P1 - q2Mat C EBar U CStar K ν μd μw) (a, i) (b, j) +
        (q5Mat N + q6Mat P3 + Tmax • q7Mat A B CStar L P3) (a, i) (b, j)) := by
  rw [q1Mat_def, q2Mat_def, q5Mat_def, q6Mat_def, q7Mat_def]
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    blockMat_apply, smul_eq_mul]
  suffices hmat :
      (-lmi2Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
          a.castSucc.castSucc b.castSucc.castSucc -
        (if a = 1 ∧ b = 1 then CStarᵀ * Kᵀ * U * EBar * K * CStar else 0)) =
        -((![![P1 * A + Aᵀ * P1, P1 * L * CStar, P1 * B, P1 * B, P1, P1],
            ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0], ![Bᵀ * P1, 0, 0, 0, 0, 0],
            ![Bᵀ * P1, 0, 0, 0, 0, 0], ![P1, 0, 0, 0, 0, 0],
            ![P1, 0, 0, 0, 0, 0]] a b -
          ![![(-ν) • 1, 0, -(Cᵀ * U), -(CStarᵀ * Kᵀ * U), 0, 0],
            ![0, -(CStarᵀ * Kᵀ * U * EBar * K * CStar), 0, 0, 0, 0],
            ![-(U * C), 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
            ![-(U * K * CStar), 0, 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0],
            ![0, 0, 0, 0, μd • 1, 0], ![0, 0, 0, 0, 0, μw • 1]] a b) +
          (![![N 0 + (N 0)ᵀ, -N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ],
            ![N 1 - (N 0)ᵀ, -N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ],
            ![N 2, -N 2, 0, 0, 0, 0], ![N 3, -N 3, 0, 0, 0, 0],
            ![N 4, -N 4, 0, 0, 0, 0], ![N 5, -N 5, 0, 0, 0, 0]] a b +
          ![![-P3, P3, 0, 0, 0, 0], ![P3, -P3, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] a b +
          Tmax • ![![P3 * A + Aᵀ * P3, P3 * L * CStar - Aᵀ * P3, P3 * B, P3 * B, P3, P3],
            ![CStarᵀ * Lᵀ * P3 - P3 * A, -(P3 * L * CStar + CStarᵀ * Lᵀ * P3),
              -(P3 * B), -(P3 * B), -P3, -P3],
            ![Bᵀ * P3, -(Bᵀ * P3), 0, 0, 0, 0], ![Bᵀ * P3, -(Bᵀ * P3), 0, 0, 0, 0],
            ![P3, -P3, 0, 0, 0, 0], ![P3, -P3, 0, 0, 0, 0]] a b)) by
    exact congrArg (fun X : Matrix ι ι ℝ ↦ X i j) hmat
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    simp only [and_self, ↓reduceIte]
    rw [show (1 : Fin 6).castSucc.castSucc = ⟨1, by omega⟩ from rfl]
    dsimp only [lmi2Grid]
    repeat first | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg,
      neg_add_rev, neg_neg, zero_add, neg_smul, smul_add, smul_neg, Matrix.mul_assoc]
    abel
  · simp only [h11, ↓reduceIte, sub_zero]
    rw [show a.castSucc.castSucc = ⟨a.1, by omega⟩ from rfl,
      show b.castSucc.castSucc = ⟨b.1, by omega⟩ from rfl]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b
    all_goals
      first
      | exact absurd ⟨rfl, rfl⟩ h11
      | (dsimp only [lmi2Grid]
         repeat first | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
         simp only [sub_eq_add_neg, neg_add_rev, neg_neg, neg_zero, add_zero, zero_add,
           neg_smul, smul_add, smul_neg, smul_zero, Matrix.mul_assoc])
    all_goals abel

/-- Schur complement of `lmiCombined2`: if `(-lmiCombined2 ...).PosDef`, `0 < Tmax`, `u > 0`,
`ζ > 0`, `P1, P3` Hermitian, and `P2.PosDef`, then
`(-((q1Mat - q2Mat) + (r1Mat + Tmax • r3Mat))).PosDef`. -/
theorem q1_sub_q2_add_r1_add_r3_negDef [DecidableEq ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K L : Matrix ι μ ℝ} {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax : ℝ}
    (hT : 0 < Tmax) (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i)
    (hP1 : P1.IsHermitian) (hP2 : P2.PosDef) (hP3 : P3.IsHermitian)
    (hlmi : (-lmiCombined2 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
      ν μd μw Tmax).PosDef) :
    (-((q1Mat A B CStar L P1 - q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw) +
      (r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3))).PosDef := by
  let U := diagonal u
  let EBar := diagonal ζ
  let M := lmi2Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax
  have hUE_pos : (U * EBar⁻¹).PosDef := diagonal_mul_inv_posDef hu hζ
  have hUE_comm : U * (U * EBar⁻¹)⁻¹ * U = U * EBar := diagonal_mul_inv_cancel_comm hu hζ
  have hSym := blockMat_neg_lmiCombined2_symm (A := A) (B := B) (C := C) (CStar := CStar)
    (K := K) (L := L) (N := N) (u := u) (ν := ν) (μd := μd) (μw := μw) (Tmax := Tmax)
    hζ hP1 hP2.1 hP3
  have hD_pos : (Tmax⁻¹ • P2).PosDef := hP2.smul (inv_pos.mpr hT)
  have hD7 : (-M (Fin.last 7) (Fin.last 7)).PosDef := by
    have hdiag : -M (Fin.last 7) (Fin.last 7) = Tmax⁻¹ • P2 := by simp [M, lmi2Grid]
    rwa [hdiag]
  have hNeg :
      (-lmiCombined2 A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax) =
        blockMat (fun a b ↦ -M a b) := by
    rw [lmiCombined2_def]
    ext ⟨a, i⟩ ⟨b, j⟩; rfl
  rw [hNeg, blockMat_schur_posDef_iff (fun a b ↦ -M a b) hSym hD7] at hlmi
  let M7 : Fin 7 → Fin 7 → Matrix ι ι ℝ := fun a b ↦
    -M a.castSucc b.castSucc -
      (-M a.castSucc (Fin.last 7)) * (-M (Fin.last 7) (Fin.last 7))⁻¹ *
        (-M (Fin.last 7) b.castSucc)
  have hSym7 : ∀ a b : Fin 7, (M7 a b)ᵀ = M7 b a := fun a b ↦ schur_step_symm hSym a b
  have hD6 : (M7 (Fin.last 6) (Fin.last 6)).PosDef := by
    have h66 : M7 (Fin.last 6) (Fin.last 6) = U * EBar⁻¹ := by simp [M7, M, lmi2Grid]
    rw [h66]; exact hUE_pos
  rw [blockMat_schur_posDef_iff M7 hSym7 hD6] at hlmi
  have hP2_det : IsUnit P2.det := IsUnit.mk0 P2.det hP2.det_pos.ne'
  have hP2_mul_inv : P2 * P2⁻¹ = 1 := Matrix.mul_nonsing_inv P2 hP2_det
  have hP2_left : ∀ X : Matrix ι ι ℝ, P2 * (P2⁻¹ * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hP2_mul_inv, Matrix.one_mul]
  have hInv : (Tmax⁻¹ • P2)⁻¹ = Tmax • P2⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, hP2_mul_inv]
  have hD7_inv : (-M (Fin.last 7) (Fin.last 7))⁻¹ = Tmax • P2⁻¹ := by
    have : -M (Fin.last 7) (Fin.last 7) = Tmax⁻¹ • P2 := by simp [M, lmi2Grid]
    rw [this, hInv]
  have hD6_inv : (M7 (Fin.last 6) (Fin.last 6))⁻¹ = (U * EBar⁻¹)⁻¹ := by simp [M7, M, lmi2Grid]
  let Mcol : Fin 6 → Matrix ι ι ℝ := ![A, L * CStar, B, B, 1, 1]
  have h_a7 (a : Fin 6) : -M a.castSucc.castSucc (Fin.last 7) = -(Mcol a)ᵀ * P2 := by
    fin_cases a <;> simp [M, Mcol, lmi2Grid]
  have h_7b (b : Fin 6) : -M (Fin.last 7) b.castSucc.castSucc = -P2 * Mcol b := by
    fin_cases b <;> simp [M, Mcol, lmi2Grid, Matrix.mul_assoc]
  have h_a6 (a : Fin 6) :
      -M a.castSucc.castSucc (Fin.last 6).castSucc =
        if a = 1 then CStarᵀ * Kᵀ * U else 0 := by
    fin_cases a <;> simp [M, lmi2Grid]
  have h_6b (b : Fin 6) :
      -M (Fin.last 6).castSucc b.castSucc.castSucc =
        if b = 1 then U * K * CStar else 0 := by
    fin_cases b <;> simp [M, lmi2Grid]
  have h_67 : -M (Fin.last 6).castSucc (Fin.last 7) = 0 := by simp [M, lmi2Grid]
  have h_76 : -M (Fin.last 7) (Fin.last 6).castSucc = 0 := by simp [M, lmi2Grid]
  have h_M7_a6 (a : Fin 6) :
      M7 a.castSucc (Fin.last 6) = if a = 1 then CStarᵀ * Kᵀ * U else 0 := by
    change -M a.castSucc.castSucc (Fin.last 6).castSucc -
        (-M a.castSucc.castSucc (Fin.last 7)) * (-M (Fin.last 7) (Fin.last 7))⁻¹ *
          (-M (Fin.last 7) (Fin.last 6).castSucc) = _
    rw [h_76, h_a6]
    simp only [mul_zero, sub_zero]
  have h_M7_6b (b : Fin 6) :
      M7 (Fin.last 6) b.castSucc = if b = 1 then U * K * CStar else 0 := by
    change -M (Fin.last 6).castSucc b.castSucc.castSucc -
        (-M (Fin.last 6).castSucc (Fin.last 7)) * (-M (Fin.last 7) (Fin.last 7))⁻¹ *
          (-M (Fin.last 7) b.castSucc.castSucc) = _
    rw [h_67, h_6b]
    simp only [zero_mul, sub_zero]
  have hM16 :
      CStarᵀ * Kᵀ * U * (U * EBar⁻¹)⁻¹ * (U * K * CStar) =
        CStarᵀ * Kᵀ * U * EBar * K * CStar := by
    calc
      CStarᵀ * Kᵀ * U * (U * EBar⁻¹)⁻¹ * (U * K * CStar)
        = CStarᵀ * Kᵀ * (U * (U * EBar⁻¹)⁻¹ * U) * K * CStar := by simp only [Matrix.mul_assoc]
      _ = CStarᵀ * Kᵀ * (U * EBar) * K * CStar := by rw [hUE_comm]
      _ = CStarᵀ * Kᵀ * U * EBar * K * CStar := by simp only [Matrix.mul_assoc]
  have hBlock (a b : Fin 6) :
      M7 a.castSucc b.castSucc -
          M7 a.castSucc (Fin.last 6) * (M7 (Fin.last 6) (Fin.last 6))⁻¹ *
            M7 (Fin.last 6) b.castSucc =
        -M a.castSucc.castSucc b.castSucc.castSucc -
          Tmax • ((Mcol a)ᵀ * P2 * Mcol b) -
          (if a = 1 ∧ b = 1 then CStarᵀ * Kᵀ * U * EBar * K * CStar else 0) := by
    have hM7_ab : M7 a.castSucc b.castSucc =
        -M a.castSucc.castSucc b.castSucc.castSucc - Tmax • ((Mcol a)ᵀ * P2 * Mcol b) := by
      change -M a.castSucc.castSucc b.castSucc.castSucc -
          (-M a.castSucc.castSucc (Fin.last 7)) * (-M (Fin.last 7) (Fin.last 7))⁻¹ *
            (-M (Fin.last 7) b.castSucc.castSucc) = _
      rw [hD7_inv, h_a7, h_7b]
      congr 1
      calc
        (-(Mcol a)ᵀ * P2) * (Tmax • P2⁻¹) * (-P2 * Mcol b)
          = Tmax • ((Mcol a)ᵀ * (P2 * (P2⁻¹ * (P2 * Mcol b)))) := by
              simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
        _ = Tmax • ((Mcol a)ᵀ * (P2 * Mcol b)) := by rw [hP2_left (P2 * Mcol b)]
        _ = Tmax • ((Mcol a)ᵀ * P2 * Mcol b) := by simp only [Matrix.mul_assoc]
    rw [hM7_ab, h_M7_a6, h_M7_6b, hD6_inv]
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb, hM16]
  have hEq :
      blockMat (fun a b : Fin 6 ↦
        M7 a.castSucc b.castSucc -
          M7 a.castSucc (Fin.last 6) * (M7 (Fin.last 6) (Fin.last 6))⁻¹ *
            M7 (Fin.last 6) b.castSucc) =
      -((q1Mat A B CStar L P1 - q2Mat C EBar U CStar K ν μd μw) +
        (r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3)) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [blockMat_apply, hBlock a b]
    have htop := lmi2Grid_top_eq A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax a b i j
    have hq3 : (Tmax • ((Mcol a)ᵀ * P2 * Mcol b)) i j =
        (Tmax • q3Mat A B CStar L P2) (a, i) (b, j) := by
      rw [q3Mat_def]; rfl
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply] at htop ⊢
    rw [hq3, r1Mat_def, r3Mat_def]
    simp only [Matrix.add_apply]
    dsimp only [M]
    linarith [htop]
  rwa [hEq] at hlmi

/-- Convexity and $\varepsilon$-perturbation bound derived directly from joint feasibility of
`lmiCombined1` and `lmiCombined2`. -/
theorem exists_eps_kappa_convex_neg_combined [DecidableEq ι] [Nonempty ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K L : Matrix ι μ ℝ} {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax : ℝ}
    (hT : 0 < Tmax) (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i)
    (hP1 : P1.IsHermitian) (hP2 : P2.PosDef) (hP3 : P3.IsHermitian)
    (hlmi1 : (-lmiCombined1 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
      ν μd μw Tmax).PosDef)
    (hlmi2 : (-lmiCombined2 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
      ν μd μw Tmax).PosDef) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ κ > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) Tmax,
      ∀ v : EuclideanSpace ℝ (Fin 6 × ι),
        ofLp v ⬝ᵥ
          (((q1Mat A B CStar L P1 - q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw) +
            (r1Mat A B CStar L P2 P3 N Tmax + (τ / (1 - ε)) • r2Mat P2 N +
              (Tmax - τ) • r3Mat A B CStar L P3)) *ᵥ ofLp v) ≤
          -(κ * ‖v‖ ^ 2) := by
  have h1 := q1_sub_q2_add_r1_add_r2_negDef hT hu hζ hP1 hP2 hP3 hlmi1
  have h2 := q1_sub_q2_add_r1_add_r3_negDef hT hu hζ hP1 hP2 hP3 hlmi2
  have hR2herm : (r2Mat P2 N).IsHermitian := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hP2inv : (P2⁻¹)ᵀ = P2⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        congrArg (fun X : Matrix ι ι ℝ ↦ X⁻¹) hP2.1.eq
    have hsub : (N b * P2⁻¹ * (N a)ᵀ)ᵀ = N a * P2⁻¹ * (N b)ᵀ := by
      simp [Matrix.mul_assoc, hP2inv]
    rw [Matrix.conjTranspose_apply, r2Mat_def, q4Mat_def, blockMat_apply, blockMat_apply]
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsub i) j
  let Q12 := q1Mat A B CStar L P1 - q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw
  have h1' : (-(Q12 + r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N)).PosDef := by
    simpa only [Q12, add_assoc] using h1
  have h2' : (-(Q12 + r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3)).PosDef := by
    simpa only [Q12, add_assoc] using h2
  obtain ⟨ε, hε, κ, hκ, hbound⟩ :=
    exists_eps_kappa_convex_neg_of_hermitian hT hR2herm h1' h2'
  refine ⟨ε, hε, κ, hκ, fun τ hτ v ↦ ?_⟩
  simpa only [Q12, add_assoc] using hbound τ hτ v

end CombinedLMISchur

end Papers.arxiv_2604_23217
