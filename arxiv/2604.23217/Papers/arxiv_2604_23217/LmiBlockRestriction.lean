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
public import Papers.arxiv_2604_23217.MultiObserver

/-!
# Block-Diagonal Single-Observer LMI Restriction and LMI Infeasibility Counterexamples

This module establishes:

1. **Principal-block restriction theorems** for Theorem 2 (`main-v1.tex:416-422`):
   `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined1_submatrix`,
   `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined2_submatrix`, and their stacked
   multi-observer specializations `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined1_single` and
   `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined2_single`, restricting the full stacked LMIs
   onto any single observer `o` without requiring block-diagonality of `P₁, P₂, P₃, N`.
2. **Formalized LMI infeasibility / discrepancy witnesses**:
   - `Papers.«arxiv-2604.23217».not_posSemidef_neg_lmiCond1Raw`: literally printed `(10)` has
     `(6, 6)` diagonal block `+U \bar{\bfE}^{-1} > 0`, making `-lmiCond1Raw` non-PSD.
   - `Papers.«arxiv-2604.23217».not_posSemidef_neg_lmiCond2` and
     `Papers.«arxiv-2604.23217».not_posSemidef_neg_lmiCond3`: literally printed/repaired `(11)`
     and `(12)` are never PSD when `0 < Tmax` and `P2.PosDef` because block `(4, 4) = 0` while block
     `(4, 6) = P2 ≠ 0`.
   - `Papers.«arxiv-2604.23217».not_posSemidef_neg_r1_add_r2` and
     `Papers.«arxiv-2604.23217».not_posSemidef_neg_r1_add_r3`: separated conditions
     Eq. `(38)` (`main-v1.tex:872`) have positive `(4, 4)` block `T̄ P₂ > 0`.
   - `Papers.«arxiv-2604.23217».not_eq_lmiCond2Raw_schur_example`: printed row/col 7 swap in
     Eq. `(11)` (`main-v1.tex:388-389`) gives `P₂ A P₂⁻¹ Aᵀ P₂ ≠ Aᵀ P₂ A`.

## Main declarations

- `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined1_submatrix`,
  `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined2_submatrix`,
  `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined1_single`,
  `Papers.«arxiv-2604.23217».posDef_neg_lmiCombined2_single`.
- `Papers.«arxiv-2604.23217».not_posSemidef_neg_lmiCond1Raw`,
  `Papers.«arxiv-2604.23217».not_posSemidef_neg_lmiCond2`,
  `Papers.«arxiv-2604.23217».not_posSemidef_neg_lmiCond3`,
  `Papers.«arxiv-2604.23217».not_posSemidef_neg_r1_add_r3`,
  `Papers.«arxiv-2604.23217».not_posSemidef_neg_r1_add_r2`,
  `Papers.«arxiv-2604.23217».not_eq_lmiCond2Raw_schur_example`.

## Source correspondence

- `main-v1.tex`, Eqs. `(10)`–`(12)` (`main-v1.tex:367-409`),
  Theorem 2 (`main-v1.tex:416-422`), and Appendix A (Eq. `(38)`, `main-v1.tex:872`).
- Includes infeasibility/discrepancy witnesses for Eqs. `(10)`, `(11)`, `(12)`, and `(38)`.
-/

public section

open Matrix WithLp Set
open scoped ComplexOrder

namespace Papers.arxiv_2604_23217

section BlockSubmatrixRestriction

private lemma submatrix_mul_eq_of_left_blockDiag {Ω ι₀ : Type*} [Fintype Ω] [Fintype ι₀]
    {M₁ M₂ : Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    (hdiag : ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j, M₁ (o₁, i) (o₂, j) = 0) (o : Ω) :
    (M₁ * M₂).submatrix (Prod.mk o) (Prod.mk o) =
      M₁.submatrix (Prod.mk o) (Prod.mk o) * M₂.submatrix (Prod.mk o) (Prod.mk o) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single o]
  · intro o' _ ho'
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hdiag o o' ho'.symm i k, zero_mul]
  · intro h; exact (h (Finset.mem_univ o)).elim

private lemma submatrix_mul_eq_of_right_blockDiag {Ω ι₀ : Type*} [Fintype Ω] [Fintype ι₀]
    {M₁ M₂ : Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    (hdiag : ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j, M₂ (o₁, i) (o₂, j) = 0) (o : Ω) :
    (M₁ * M₂).submatrix (Prod.mk o) (Prod.mk o) =
      M₁.submatrix (Prod.mk o) (Prod.mk o) * M₂.submatrix (Prod.mk o) (Prod.mk o) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single o]
  · intro o' _ ho'
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hdiag o' o ho' k j, mul_zero]
  · intro h; exact (h (Finset.mem_univ o)).elim

private lemma sigma_mul_blockDiag {Ω ι₀ : Type*} {S : Ω → Type*}
    [Fintype Ω] [∀ o, Fintype (S o)]
    {L : Matrix (Ω × ι₀) (Σ o, S o) ℝ} {CStar : Matrix (Σ o, S o) (Ω × ι₀) ℝ}
    (hL : ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0)
    (hC : ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0) :
    ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j, (L * CStar) (o₁, i) (o₂, j) = 0 := by
  intro o₁ o₂ hne i j
  simp only [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun o' _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases ho1 : o' = o₁
  · subst ho1; rw [hC o' o₂ hne s j, mul_zero]
  · rw [hL o₁ o' (Ne.symm ho1) i s, zero_mul]

private lemma submatrix_sigma_mul_eq_of_blockDiag {Ω ι₀ : Type*} {S : Ω → Type*}
    [Fintype Ω] [∀ o, Fintype (S o)]
    {L : Matrix (Ω × ι₀) (Σ o, S o) ℝ} {CStar : Matrix (Σ o, S o) (Ω × ι₀) ℝ}
    (hL : ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0) (o : Ω) :
    (L * CStar).submatrix (Prod.mk o) (Prod.mk o) =
      L.submatrix (Prod.mk o) (Sigma.mk o) * CStar.submatrix (Sigma.mk o) (Prod.mk o) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single o]
  · intro o' _ ho'
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hL o o' ho'.symm i s, zero_mul]
  · intro h; exact (h (Finset.mem_univ o)).elim

private lemma submatrix_transpose_prod {Ω ι₀ : Type*} {M : Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    (o : Ω) :
    Mᵀ.submatrix (Prod.mk o) (Prod.mk o) = (M.submatrix (Prod.mk o) (Prod.mk o))ᵀ := rfl

private lemma submatrix_diagonal_prod {Ω ι₀ : Type*} [DecidableEq Ω] [DecidableEq ι₀]
    (u : Ω × ι₀ → ℝ) (o : Ω) :
    (Matrix.diagonal u).submatrix (Prod.mk o) (Prod.mk o) = Matrix.diagonal (fun i ↦ u (o, i)) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

private lemma submatrix_inv_diagonal_prod {Ω ι₀ : Type*} [Fintype Ω] [Fintype ι₀]
    [DecidableEq Ω] [DecidableEq ι₀] {ζ : ι₀ → ℝ} (hζ : ∀ i, 0 < ζ i) (o : Ω) :
    ((Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))⁻¹).submatrix (Prod.mk o) (Prod.mk o) =
      (Matrix.diagonal ζ)⁻¹ := by
  have h1 : (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))⁻¹ =
      Matrix.diagonal (fun p : Ω × ι₀ ↦ (ζ p.2)⁻¹) :=
    diagonal_inv_of_pos (fun p ↦ hζ p.2)
  rw [h1, submatrix_diagonal_prod, diagonal_inv_of_pos hζ]

private lemma prod_blockDiag_symm {Ω ι₀ : Type*} {M : Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    (hM : ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j, M (o₁, i) (o₂, j) = 0) :
    ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j, Mᵀ (o₁, i) (o₂, j) = 0 :=
  fun o₁ o₂ hne i j ↦ hM o₂ o₁ hne.symm j i

private lemma diagonal_blockDiag {Ω ι₀ : Type*} [DecidableEq Ω] [DecidableEq ι₀]
    (u : Ω × ι₀ → ℝ) :
    ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j, Matrix.diagonal u (o₁, i) (o₂, j) = 0 := by
  intro o₁ o₂ hne i j
  have hp : (o₁, i) ≠ (o₂, j) := fun h ↦ hne (congrArg Prod.fst h)
  simp [Matrix.diagonal, hp]

private noncomputable def lmi1Grid {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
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

private noncomputable def lmi2Grid {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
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

section
variable {Ω ι₀ : Type*} {S : Ω → Type*} [Fintype Ω] [Fintype ι₀] [∀ o, Fintype (S o)]
  [DecidableEq Ω] [DecidableEq ι₀]
  {A_blk B_blk C_blk P P1 P2 P3 : Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
  {CStar : Matrix (Σ o, S o) (Ω × ι₀) ℝ}
  {K L : Matrix (Ω × ι₀) (Σ o, S o) ℝ}
  {N : Fin 6 → Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
  {u : Ω × ι₀ → ℝ} {ζ : ι₀ → ℝ} {ν μd μw Tmax : ℝ}

omit [Fintype Ω] [Fintype ι₀] in
private lemma sub_one_prod (o : Ω) :
    ((1 : Matrix (Ω × ι₀) (Ω × ι₀) ℝ)).submatrix (Prod.mk o) (Prod.mk o) = 1 := by
  ext r c; by_cases h : r = c <;> simp [Matrix.one_apply, h]

private lemma sub_diag_inv_prod (hζ : ∀ i, 0 < ζ i) (o : Ω) :
    (Matrix.diagonal u * (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))⁻¹).submatrix
      (Prod.mk o) (Prod.mk o) = Matrix.diagonal (fun i ↦ u (o, i)) * (Matrix.diagonal ζ)⁻¹ := by
  rw [submatrix_mul_eq_of_left_blockDiag (diagonal_blockDiag u) o, submatrix_diagonal_prod u o,
    submatrix_inv_diagonal_prod hζ o]

private lemma sub_mul_diag_right (hM : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, C_blk (o₁, i) (o₂, j) = 0)
    (o : Ω) :
    (C_blkᵀ * Matrix.diagonal u).submatrix (Prod.mk o) (Prod.mk o) =
      (C_blk.submatrix (Prod.mk o) (Prod.mk o))ᵀ * Matrix.diagonal (fun i ↦ u (o, i)) := by
  rw [submatrix_mul_eq_of_left_blockDiag (prod_blockDiag_symm hM) o, submatrix_diagonal_prod u o]
  rfl

private lemma sub_diag_mul_left (o : Ω) :
    (Matrix.diagonal u * C_blk).submatrix (Prod.mk o) (Prod.mk o) =
      Matrix.diagonal (fun i ↦ u (o, i)) * C_blk.submatrix (Prod.mk o) (Prod.mk o) := by
  rw [submatrix_mul_eq_of_left_blockDiag (diagonal_blockDiag u) o, submatrix_diagonal_prod u o]

omit [DecidableEq Ω] [DecidableEq ι₀] in
private lemma sub_mul_lc
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0) (o : Ω) :
    (P * L * CStar).submatrix (Prod.mk o) (Prod.mk o) =
      P.submatrix (Prod.mk o) (Prod.mk o) * L.submatrix (Prod.mk o) (Sigma.mk o) *
        CStar.submatrix (Sigma.mk o) (Prod.mk o) := by
  rw [Matrix.mul_assoc, submatrix_mul_eq_of_right_blockDiag (sigma_mul_blockDiag hL hCs) o,
    submatrix_sigma_mul_eq_of_blockDiag hL o, Matrix.mul_assoc]

omit [DecidableEq Ω] [DecidableEq ι₀] in
private lemma sub_cl_mul
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0) (o : Ω) :
    (CStarᵀ * Lᵀ * P).submatrix (Prod.mk o) (Prod.mk o) =
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))ᵀ *
        (L.submatrix (Prod.mk o) (Sigma.mk o))ᵀ * P.submatrix (Prod.mk o) (Prod.mk o) := by
  rw [← Matrix.transpose_mul,
    submatrix_mul_eq_of_left_blockDiag (prod_blockDiag_symm (sigma_mul_blockDiag hL hCs)) o,
    submatrix_transpose_prod, submatrix_sigma_mul_eq_of_blockDiag hL o, Matrix.transpose_mul,
    Matrix.mul_assoc]

private lemma sub_diag_kc
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0) (o : Ω) :
    (Matrix.diagonal u * K * CStar).submatrix (Prod.mk o) (Prod.mk o) =
      Matrix.diagonal (fun i ↦ u (o, i)) * K.submatrix (Prod.mk o) (Sigma.mk o) *
        CStar.submatrix (Sigma.mk o) (Prod.mk o) := by
  rw [Matrix.mul_assoc, submatrix_mul_eq_of_left_blockDiag (diagonal_blockDiag u) o,
    submatrix_diagonal_prod u o, submatrix_sigma_mul_eq_of_blockDiag hK o, Matrix.mul_assoc]

private lemma sub_ck_diag
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0) (o : Ω) :
    (CStarᵀ * Kᵀ * Matrix.diagonal u).submatrix (Prod.mk o) (Prod.mk o) =
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))ᵀ *
        (K.submatrix (Prod.mk o) (Sigma.mk o))ᵀ * Matrix.diagonal (fun i ↦ u (o, i)) := by
  rw [← Matrix.transpose_mul,
    submatrix_mul_eq_of_right_blockDiag (diagonal_blockDiag u) o, submatrix_transpose_prod,
    submatrix_sigma_mul_eq_of_blockDiag hK o, Matrix.transpose_mul,
    submatrix_diagonal_prod u o, Matrix.mul_assoc]

private lemma sub_add' {m n l r α : Type*} [Add α] (A B : Matrix m n α)
    (f : l → m) (g : r → n) :
    (A + B).submatrix f g = A.submatrix f g + B.submatrix f g := rfl

private lemma sub_sub' {m n l r α : Type*} [Sub α] (A B : Matrix m n α)
    (f : l → m) (g : r → n) :
    (A - B).submatrix f g = A.submatrix f g - B.submatrix f g := rfl

private lemma sub_neg' {m n l r α : Type*} [Neg α] (A : Matrix m n α)
    (f : l → m) (g : r → n) :
    (-A).submatrix f g = -(A.submatrix f g) := rfl

private lemma sub_smul' {m n l r R α : Type*} [SMul R α] (k : R) (A : Matrix m n α)
    (f : l → m) (g : r → n) :
    (k • A).submatrix f g = k • A.submatrix f g := rfl

private lemma sub_zero' {m n l r α : Type*} [Zero α] (f : l → m) (g : r → n) :
    ((0 : Matrix m n α).submatrix f g) = 0 := rfl

private lemma lmi1Grid_sub_top (hζ : ∀ i, 0 < ζ i)
    (hA : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, A_blk (o₁, i) (o₂, j) = 0)
    (hB : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, B_blk (o₁, i) (o₂, j) = 0)
    (hC : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, C_blk (o₁, i) (o₂, j) = 0)
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0)
    (o : Ω) (a : Fin 4) (b : Fin 9) :
    lmi1Grid (A_blk.submatrix (Prod.mk o) (Prod.mk o))
      (B_blk.submatrix (Prod.mk o) (Prod.mk o))
      (C_blk.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))
      (K.submatrix (Prod.mk o) (Sigma.mk o))
      (L.submatrix (Prod.mk o) (Sigma.mk o))
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax ⟨a.1, by omega⟩ b =
      (lmi1Grid A_blk B_blk C_blk (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))
        P1 P2 P3 (Matrix.diagonal u) CStar K L N ν μd μw Tmax
        ⟨a.1, by omega⟩ b).submatrix
        (Prod.mk o) (Prod.mk o) := by
  have h1s := sub_one_prod (ι₀ := ι₀) o
  have hUE := sub_diag_inv_prod (u := u) hζ o
  have hCU := sub_mul_diag_right (u := u) hC o
  have hUC := sub_diag_mul_left (C_blk := C_blk) (u := u) o
  have hP1A := submatrix_mul_eq_of_right_blockDiag (M₁ := P1) hA o
  have hAP1 := submatrix_mul_eq_of_left_blockDiag (M₂ := P1) (prod_blockDiag_symm hA) o
  have hP1B := submatrix_mul_eq_of_right_blockDiag (M₁ := P1) hB o
  have hBP1 := submatrix_mul_eq_of_left_blockDiag (M₂ := P1) (prod_blockDiag_symm hB) o
  have hAP2 := submatrix_mul_eq_of_left_blockDiag (M₂ := P2) (prod_blockDiag_symm hA) o
  have hBP2 := submatrix_mul_eq_of_left_blockDiag (M₂ := P2) (prod_blockDiag_symm hB) o
  have hP1LC := sub_mul_lc (P := P1) hCs hL o
  have hCLP1 := sub_cl_mul (P := P1) hCs hL o
  have hCLP2 := sub_cl_mul (P := P2) hCs hL o
  have hUKC := sub_diag_kc (CStar := CStar) (u := u) hK o
  have hCKU := sub_ck_diag (CStar := CStar) (u := u) hK o
  fin_cases a <;> fin_cases b <;>
    (dsimp only [lmi1Grid];
     repeat first
       | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
       | rw [sub_add'] | rw [sub_sub'] | rw [sub_neg'] | rw [sub_smul'] | rw [sub_zero']
       | rw [← Matrix.transpose_submatrix]
       | rw [h1s] | rw [hUE] | rw [hCU] | rw [hUC] | rw [hP1A] | rw [hAP1]
       | rw [hP1B] | rw [hBP1] | rw [hAP2] | rw [hBP2] | rw [hP1LC] | rw [hCLP1]
       | rw [hCLP2] | rw [hUKC] | rw [hCKU])

private lemma lmi1Grid_sub_bot (hζ : ∀ i, 0 < ζ i)
    (hA : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, A_blk (o₁, i) (o₂, j) = 0)
    (hB : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, B_blk (o₁, i) (o₂, j) = 0)
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0)
    (o : Ω) (a : Fin 5) (b : Fin 9) :
    lmi1Grid (A_blk.submatrix (Prod.mk o) (Prod.mk o))
      (B_blk.submatrix (Prod.mk o) (Prod.mk o))
      (C_blk.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))
      (K.submatrix (Prod.mk o) (Sigma.mk o))
      (L.submatrix (Prod.mk o) (Sigma.mk o))
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax ⟨a.1 + 4, by omega⟩ b =
      (lmi1Grid A_blk B_blk C_blk (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))
        P1 P2 P3 (Matrix.diagonal u) CStar K L N ν μd μw Tmax
        ⟨a.1 + 4, by omega⟩ b).submatrix
        (Prod.mk o) (Prod.mk o) := by
  have h1s := sub_one_prod (ι₀ := ι₀) o
  have hUE := sub_diag_inv_prod (u := u) hζ o
  have hP2A := submatrix_mul_eq_of_right_blockDiag (M₁ := P2) hA o
  have hP2B := submatrix_mul_eq_of_right_blockDiag (M₁ := P2) hB o
  have hP2LC := sub_mul_lc (P := P2) hCs hL o
  have hUKC := sub_diag_kc (CStar := CStar) (u := u) hK o
  fin_cases a <;> fin_cases b <;>
    (dsimp only [lmi1Grid];
     repeat first
       | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
       | rw [sub_add'] | rw [sub_neg'] | rw [sub_smul'] | rw [sub_zero']
       | rw [← Matrix.transpose_submatrix]
       | rw [h1s] | rw [hUE] | rw [hP2A] | rw [hP2B] | rw [hP2LC] | rw [hUKC])

private lemma lmi2Grid_sub_top (hζ : ∀ i, 0 < ζ i)
    (hA : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, A_blk (o₁, i) (o₂, j) = 0)
    (hB : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, B_blk (o₁, i) (o₂, j) = 0)
    (hC : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, C_blk (o₁, i) (o₂, j) = 0)
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0)
    (o : Ω) (a : Fin 4) (b : Fin 8) :
    lmi2Grid (A_blk.submatrix (Prod.mk o) (Prod.mk o))
      (B_blk.submatrix (Prod.mk o) (Prod.mk o))
      (C_blk.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))
      (K.submatrix (Prod.mk o) (Sigma.mk o))
      (L.submatrix (Prod.mk o) (Sigma.mk o))
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax ⟨a.1, by omega⟩ b =
      (lmi2Grid A_blk B_blk C_blk (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))
        P1 P2 P3 (Matrix.diagonal u) CStar K L N ν μd μw Tmax
        ⟨a.1, by omega⟩ b).submatrix
        (Prod.mk o) (Prod.mk o) := by
  have h1s := sub_one_prod (ι₀ := ι₀) o
  have hUE := sub_diag_inv_prod (u := u) hζ o
  have hCU := sub_mul_diag_right (u := u) hC o
  have hUC := sub_diag_mul_left (C_blk := C_blk) (u := u) o
  have hP1A := submatrix_mul_eq_of_right_blockDiag (M₁ := P1) hA o
  have hAP1 := submatrix_mul_eq_of_left_blockDiag (M₂ := P1) (prod_blockDiag_symm hA) o
  have hP1B := submatrix_mul_eq_of_right_blockDiag (M₁ := P1) hB o
  have hBP1 := submatrix_mul_eq_of_left_blockDiag (M₂ := P1) (prod_blockDiag_symm hB) o
  have hAP2 := submatrix_mul_eq_of_left_blockDiag (M₂ := P2) (prod_blockDiag_symm hA) o
  have hBP2 := submatrix_mul_eq_of_left_blockDiag (M₂ := P2) (prod_blockDiag_symm hB) o
  have hP3A := submatrix_mul_eq_of_right_blockDiag (M₁ := P3) hA o
  have hAP3 := submatrix_mul_eq_of_left_blockDiag (M₂ := P3) (prod_blockDiag_symm hA) o
  have hP3B := submatrix_mul_eq_of_right_blockDiag (M₁ := P3) hB o
  have hBP3 := submatrix_mul_eq_of_left_blockDiag (M₂ := P3) (prod_blockDiag_symm hB) o
  have hP1LC := sub_mul_lc (P := P1) hCs hL o
  have hCLP1 := sub_cl_mul (P := P1) hCs hL o
  have hCLP2 := sub_cl_mul (P := P2) hCs hL o
  have hP3LC := sub_mul_lc (P := P3) hCs hL o
  have hCLP3 := sub_cl_mul (P := P3) hCs hL o
  have hUKC := sub_diag_kc (CStar := CStar) (u := u) hK o
  have hCKU := sub_ck_diag (CStar := CStar) (u := u) hK o
  fin_cases a <;> fin_cases b <;>
    (dsimp only [lmi2Grid];
     repeat first
       | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
       | rw [sub_add'] | rw [sub_sub'] | rw [sub_neg'] | rw [sub_smul'] | rw [sub_zero']
       | rw [← Matrix.transpose_submatrix]
       | rw [h1s] | rw [hUE] | rw [hCU] | rw [hUC] | rw [hP1A] | rw [hAP1]
       | rw [hP1B] | rw [hBP1] | rw [hAP2] | rw [hBP2] | rw [hP3A] | rw [hAP3]
       | rw [hP3B] | rw [hBP3] | rw [hP1LC] | rw [hCLP1] | rw [hCLP2]
       | rw [hP3LC] | rw [hCLP3] | rw [hUKC] | rw [hCKU])

private lemma lmi2Grid_sub_bot (hζ : ∀ i, 0 < ζ i)
    (hA : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, A_blk (o₁, i) (o₂, j) = 0)
    (hB : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, B_blk (o₁, i) (o₂, j) = 0)
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0)
    (o : Ω) (a : Fin 4) (b : Fin 8) :
    lmi2Grid (A_blk.submatrix (Prod.mk o) (Prod.mk o))
      (B_blk.submatrix (Prod.mk o) (Prod.mk o))
      (C_blk.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))
      (K.submatrix (Prod.mk o) (Sigma.mk o))
      (L.submatrix (Prod.mk o) (Sigma.mk o))
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax ⟨a.1 + 4, by omega⟩ b =
      (lmi2Grid A_blk B_blk C_blk (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))
        P1 P2 P3 (Matrix.diagonal u) CStar K L N ν μd μw Tmax
        ⟨a.1 + 4, by omega⟩ b).submatrix
        (Prod.mk o) (Prod.mk o) := by
  have h1s := sub_one_prod (ι₀ := ι₀) o
  have hUE := sub_diag_inv_prod (u := u) hζ o
  have hP2A := submatrix_mul_eq_of_right_blockDiag (M₁ := P2) hA o
  have hP2B := submatrix_mul_eq_of_right_blockDiag (M₁ := P2) hB o
  have hP2LC := sub_mul_lc (P := P2) hCs hL o
  have hUKC := sub_diag_kc (CStar := CStar) (u := u) hK o
  fin_cases a <;> fin_cases b <;>
    (dsimp only [lmi2Grid];
     repeat first
       | rw [Matrix.cons_val_zero'] | rw [Matrix.cons_val_succ']
       | rw [sub_add'] | rw [sub_sub'] | rw [sub_neg'] | rw [sub_smul'] | rw [sub_zero']
       | rw [h1s] | rw [hUE] | rw [hP2A] | rw [hP2B] | rw [hP2LC] | rw [hUKC])

end

private lemma lmiCombined1_eq_grid {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    lmiCombined1 A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax =
      blockMat (lmi1Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax) := rfl

private lemma lmiCombined2_eq_grid {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    lmiCombined2 A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax =
      blockMat (lmi2Grid A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax) := rfl

/-- Principal-block restriction of `lmiCombined1` onto a single observer `o : Ω` when the system
matrices `A, B, C, EBar` and observer gains `CStar, K, L` are block-diagonal across `Ω`.
No block-diagonality hypothesis is needed on the Lyapunov/slack matrices `P1, P2, P3, N`. -/
theorem posDef_neg_lmiCombined1_submatrix
    {Ω ι₀ : Type*} {S : Ω → Type*} [Fintype Ω] [Fintype ι₀] [∀ o, Fintype (S o)]
    [DecidableEq Ω] [DecidableEq ι₀]
    {A_blk B_blk C_blk P1 P2 P3 : Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    {CStar : Matrix (Σ o, S o) (Ω × ι₀) ℝ}
    {K L : Matrix (Ω × ι₀) (Σ o, S o) ℝ}
    {N : Fin 6 → Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    {u : Ω × ι₀ → ℝ} {ζ : ι₀ → ℝ} {ν μd μw Tmax : ℝ}
    (hζ : ∀ i, 0 < ζ i)
    (hA : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, A_blk (o₁, i) (o₂, j) = 0)
    (hB : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, B_blk (o₁, i) (o₂, j) = 0)
    (hC : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, C_blk (o₁, i) (o₂, j) = 0)
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0)
    (hlmi : (-lmiCombined1 A_blk B_blk C_blk (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))
      P1 P2 P3 (Matrix.diagonal u) CStar K L N ν μd μw Tmax).PosDef) (o : Ω) :
    (-lmiCombined1 (A_blk.submatrix (Prod.mk o) (Prod.mk o))
      (B_blk.submatrix (Prod.mk o) (Prod.mk o))
      (C_blk.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))
      (K.submatrix (Prod.mk o) (Sigma.mk o))
      (L.submatrix (Prod.mk o) (Sigma.mk o))
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax).PosDef := by
  have hsub := hlmi.submatrix (blockSubIdx_injective (Ω := Ω) (ι₀ := ι₀) 9 o)
  convert hsub using 1
  rw [lmiCombined1_eq_grid, lmiCombined1_eq_grid, Matrix.submatrix_neg]
  dsimp only [Pi.neg_apply]
  rw [blockMat_submatrix_blockSubIdx]
  congr 2
  funext a b
  by_cases ha : a.1 < 4
  · have htop := lmi1Grid_sub_top (C_blk := C_blk) (P1 := P1) (P2 := P2) (P3 := P3)
      (N := N) (u := u) (ν := ν) (μd := μd) (μw := μw) (Tmax := Tmax)
      hζ hA hB hC hCs hK hL o ⟨a.1, ha⟩ b
    exact htop
  · have ha4 : a.1 - 4 < 5 := by omega
    have hbot := lmi1Grid_sub_bot (C_blk := C_blk) (P1 := P1) (P2 := P2) (P3 := P3)
      (N := N) (u := u) (ν := ν) (μd := μd) (μw := μw) (Tmax := Tmax)
      hζ hA hB hCs hK hL o ⟨a.1 - 4, ha4⟩ b
    have hidx : (⟨(⟨a.1 - 4, ha4⟩ : Fin 5).1 + 4, by omega⟩ : Fin 9) = a :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at hbot

/-- Principal-block restriction of `lmiCombined2` onto a single observer `o : Ω` when the system
matrices `A, B, C, EBar` and observer gains `CStar, K, L` are block-diagonal across `Ω`. -/
theorem posDef_neg_lmiCombined2_submatrix
    {Ω ι₀ : Type*} {S : Ω → Type*} [Fintype Ω] [Fintype ι₀] [∀ o, Fintype (S o)]
    [DecidableEq Ω] [DecidableEq ι₀]
    {A_blk B_blk C_blk P1 P2 P3 : Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    {CStar : Matrix (Σ o, S o) (Ω × ι₀) ℝ}
    {K L : Matrix (Ω × ι₀) (Σ o, S o) ℝ}
    {N : Fin 6 → Matrix (Ω × ι₀) (Ω × ι₀) ℝ}
    {u : Ω × ι₀ → ℝ} {ζ : ι₀ → ℝ} {ν μd μw Tmax : ℝ}
    (hζ : ∀ i, 0 < ζ i)
    (hA : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, A_blk (o₁, i) (o₂, j) = 0)
    (hB : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, B_blk (o₁, i) (o₂, j) = 0)
    (hC : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i j, C_blk (o₁, i) (o₂, j) = 0)
    (hCs : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ (s : S o₁) j, CStar ⟨o₁, s⟩ (o₂, j) = 0)
    (hK : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), K (o₁, i) ⟨o₂, s⟩ = 0)
    (hL : ∀ o₁ o₂, o₁ ≠ o₂ → ∀ i (s : S o₂), L (o₁, i) ⟨o₂, s⟩ = 0)
    (hlmi : (-lmiCombined2 A_blk B_blk C_blk (Matrix.diagonal (fun p : Ω × ι₀ ↦ ζ p.2))
      P1 P2 P3 (Matrix.diagonal u) CStar K L N ν μd μw Tmax).PosDef) (o : Ω) :
    (-lmiCombined2 (A_blk.submatrix (Prod.mk o) (Prod.mk o))
      (B_blk.submatrix (Prod.mk o) (Prod.mk o))
      (C_blk.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (CStar.submatrix (Sigma.mk o) (Prod.mk o))
      (K.submatrix (Prod.mk o) (Sigma.mk o))
      (L.submatrix (Prod.mk o) (Sigma.mk o))
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax).PosDef := by
  have hsub := hlmi.submatrix (blockSubIdx_injective (Ω := Ω) (ι₀ := ι₀) 8 o)
  convert hsub using 1
  rw [lmiCombined2_eq_grid, lmiCombined2_eq_grid, Matrix.submatrix_neg]
  dsimp only [Pi.neg_apply]
  rw [blockMat_submatrix_blockSubIdx]
  congr 2
  funext a b
  by_cases ha : a.1 < 4
  · have htop := lmi2Grid_sub_top (C_blk := C_blk) (P1 := P1) (P2 := P2) (P3 := P3)
      (N := N) (u := u) (ν := ν) (μd := μd) (μw := μw) (Tmax := Tmax)
      hζ hA hB hC hCs hK hL o ⟨a.1, ha⟩ b
    exact htop
  · have ha4 : a.1 - 4 < 4 := by omega
    have hbot := lmi2Grid_sub_bot (C_blk := C_blk) (P1 := P1) (P2 := P2) (P3 := P3)
      (N := N) (u := u) (ν := ν) (μd := μd) (μw := μw) (Tmax := Tmax)
      hζ hA hB hCs hK hL o ⟨a.1 - 4, ha4⟩ b
    have hidx : (⟨(⟨a.1 - 4, ha4⟩ : Fin 4).1 + 4, by omega⟩ : Fin 8) = a :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at hbot

/-- Specialization of `posDef_neg_lmiCombined1_submatrix` to the canonical stacked multi-observer
matrices (`stackedMat`, `stackedEBar`, `stackedCStar`, `stackedGain`). -/
theorem posDef_neg_lmiCombined1_single {Nc Na : ℕ}
    {A B C : Matrix (Fin Nc) (Fin Nc) ℝ}
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {P1 P2 P3 : Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    {N : Fin 6 → Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    {u : ObserverIdx Nc Na × Fin Nc → ℝ} {ζ : Fin Nc → ℝ} {ν μd μw Tmax : ℝ}
    (hζ : ∀ i, 0 < ζ i)
    (hlmi : (-lmiCombined1 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef)
    (o : ObserverIdx Nc Na) :
    (-lmiCombined1 A B C (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (submatrixRows C (observerSensors o)) (K o) (L o)
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax).PosDef := by
  have hlmi' : (-lmiCombined1 (stackedMat A) (stackedMat B) (stackedMat C)
      (Matrix.diagonal (fun p : ObserverIdx Nc Na × Fin Nc ↦ ζ p.2)) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef := by
    rwa [← stackedEBar_def]
  have hsub := posDef_neg_lmiCombined1_submatrix hζ
    (stackedMat_blockDiag A) (stackedMat_blockDiag B) (stackedMat_blockDiag C)
    (stackedCStar_blockDiag C) (stackedGain_blockDiag K) (stackedGain_blockDiag L) hlmi' o
  rwa [stackedMat_submatrix, stackedMat_submatrix, stackedMat_submatrix,
    stackedCStar_submatrix, stackedGain_submatrix, stackedGain_submatrix] at hsub

/-- Specialization of `posDef_neg_lmiCombined2_submatrix` to the canonical stacked multi-observer
matrices (`stackedMat`, `stackedEBar`, `stackedCStar`, `stackedGain`). -/
theorem posDef_neg_lmiCombined2_single {Nc Na : ℕ}
    {A B C : Matrix (Fin Nc) (Fin Nc) ℝ}
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {P1 P2 P3 : Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    {N : Fin 6 → Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    {u : ObserverIdx Nc Na × Fin Nc → ℝ} {ζ : Fin Nc → ℝ} {ν μd μw Tmax : ℝ}
    (hζ : ∀ i, 0 < ζ i)
    (hlmi : (-lmiCombined2 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef)
    (o : ObserverIdx Nc Na) :
    (-lmiCombined2 A B C (Matrix.diagonal ζ)
      (P1.submatrix (Prod.mk o) (Prod.mk o))
      (P2.submatrix (Prod.mk o) (Prod.mk o))
      (P3.submatrix (Prod.mk o) (Prod.mk o))
      (Matrix.diagonal (fun i ↦ u (o, i)))
      (submatrixRows C (observerSensors o)) (K o) (L o)
      (fun m ↦ (N m).submatrix (Prod.mk o) (Prod.mk o))
      ν μd μw Tmax).PosDef := by
  have hlmi' : (-lmiCombined2 (stackedMat A) (stackedMat B) (stackedMat C)
      (Matrix.diagonal (fun p : ObserverIdx Nc Na × Fin Nc ↦ ζ p.2)) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef := by
    rwa [← stackedEBar_def]
  have hsub := posDef_neg_lmiCombined2_submatrix hζ
    (stackedMat_blockDiag A) (stackedMat_blockDiag B) (stackedMat_blockDiag C)
    (stackedCStar_blockDiag C) (stackedGain_blockDiag K) (stackedGain_blockDiag L) hlmi' o
  rwa [stackedMat_submatrix, stackedMat_submatrix, stackedMat_submatrix,
    stackedCStar_submatrix, stackedGain_submatrix, stackedGain_submatrix] at hsub

end BlockSubmatrixRestriction

section Counterexamples

variable {ι μ : Type*} [Fintype ι] [Fintype μ]

/-- Literally printed Eq. (10) (`main-v1.tex:367`) with `+U * EBar⁻¹` in block `(6, 6)` is
never negative semidefinite when `Nonempty ι`, `u > 0`, and `ζ > 0`. -/
theorem not_posSemidef_neg_lmiCond1Raw [DecidableEq ι] [Nonempty ι]
    (A B C P1 : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) {u ζ : ι → ℝ} (ν μd μw : ℝ)
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i) :
    ¬ (-lmiCond1Raw A B C (Matrix.diagonal ζ) P1 (Matrix.diagonal u) CStar K L
      ν μd μw).PosSemidef := by
  intro hps
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w : ι → ℝ := Pi.single i₀ 1
  let v : Fin 7 × ι → ℝ := fun (b, i) ↦ if b = 6 then w i else 0
  have hnn := hps.dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnn
  have hform :
      v ⬝ᵥ (lmiCond1Raw A B C (Matrix.diagonal ζ) P1 (Matrix.diagonal u) CStar K L ν μd μw *ᵥ v) =
        u i₀ * (ζ i₀)⁻¹ := by
    rw [lmiCond1Raw_def, singleBlockQuad]
    simp [diagonal_inv_of_pos hζ, diagonal_mul_diagonal, w]
  have hpos : 0 < u i₀ * (ζ i₀)⁻¹ := mul_pos (hu i₀) (inv_pos.mpr (hζ i₀))
  simp only [star_trivial] at hnn
  linarith

omit [Fintype μ] in
private lemma single_basis_posDef_quad [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (i₀ : ι) :
    0 < (Pi.single i₀ (1 : ℝ) : ι → ℝ) ⬝ᵥ (P *ᵥ (Pi.single i₀ (1 : ℝ) : ι → ℝ)) := by
  have hw : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ≠ 0 := by
    intro h0
    have hpt := congr_fun h0 i₀
    simp at hpt
  simpa [star_trivial] using hP.dotProduct_mulVec_pos hw

omit [Fintype μ] in
private lemma twoBlockQuad {k : ℕ} (M : Fin k → Fin k → Matrix ι ι ℝ)
    {a b : Fin k} (hab : a ≠ b) (u₁ u₂ : ι → ℝ) :
    let v : Fin k × ι → ℝ := fun (c, i) ↦ if c = a then u₁ i else if c = b then u₂ i else 0
    v ⬝ᵥ (blockMat M *ᵥ v) =
      u₁ ⬝ᵥ (M a a *ᵥ u₁) + u₁ ⬝ᵥ (M a b *ᵥ u₂) +
        u₂ ⬝ᵥ (M b a *ᵥ u₁) + u₂ ⬝ᵥ (M b b *ᵥ u₂) := by
  intro v
  rw [dotProduct_blockMat_mulVec]
  have row_sum (f : Fin k → ℝ) (hf : ∀ c, c ≠ a → c ≠ b → f c = 0) :
      ∑ c : Fin k, f c = f a + f b := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ f hb_mem, Finset.sum_eq_zero]
    · ring
    · intro c hc
      rw [Finset.mem_erase, Finset.mem_erase] at hc
      exact hf c hc.2.1 hc.1
  have hv_zero : ∀ c, c ≠ a → c ≠ b → (fun i ↦ v (c, i)) = 0 := fun c hca hcb ↦ by
    ext i; simp [v, hca, hcb]
  have hva : (fun i ↦ v (a, i)) = u₁ := by ext i; simp [v]
  have hvb : (fun i ↦ v (b, i)) = u₂ := by ext i; simp [v, hab.symm]
  rw [row_sum _ (fun c hca hcb ↦ by simp [hv_zero c hca hcb])]
  rw [row_sum (fun d ↦ (fun i ↦ v (a, i)) ⬝ᵥ (M a d *ᵥ fun j ↦ v (d, j)))
    (fun d hda hdb ↦ by simp [hv_zero d hda hdb])]
  rw [row_sum (fun d ↦ (fun i ↦ v (b, i)) ⬝ᵥ (M b d *ᵥ fun j ↦ v (d, j)))
    (fun d hda hdb ↦ by simp [hv_zero d hda hdb])]
  simp only [hva, hvb]
  ring

/-- Separated Eq. (11) (`main-v1.tex:380`, `lmiCond2 < 0`) is never negative semidefinite
whenever `Nonempty ι`, `0 < Tmax`, and `P2.PosDef` because block `(4, 4)` vanishes while block
`(4, 6)` is `P2`. -/
theorem not_posSemidef_neg_lmiCond2 [Nonempty ι]
    (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    {P2 P3 : Matrix ι ι ℝ} (N : Fin 6 → Matrix ι ι ℝ) {Tmax : ℝ}
    (hT : 0 < Tmax) (hP2 : P2.PosDef) :
    ¬ (-lmiCond2 A B CStar L P2 P3 N Tmax).PosSemidef := by
  classical
  intro hps
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w : ι → ℝ := Pi.single i₀ 1
  have hP2w := single_basis_posDef_quad hP2 i₀
  let v : Fin 8 × ι → ℝ := fun (c, i) ↦
    if c = 4 then (Tmax⁻¹ • w) i else if c = 6 then w i else 0
  have hnn := hps.dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnn
  have hform :
      v ⬝ᵥ (lmiCond2 A B CStar L P2 P3 N Tmax *ᵥ v) = Tmax⁻¹ * (w ⬝ᵥ (P2 *ᵥ w)) := by
    let G : Fin 8 → Fin 8 → Matrix ι ι ℝ := ![
      ![-P3 + N 0 + (N 0)ᵀ, P3 - N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, Aᵀ * P2, N 0],
      ![P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ,
        CStarᵀ * Lᵀ * P2, N 1],
      ![N 2, -(N 2), 0, 0, 0, 0, Bᵀ * P2, N 2],
      ![N 3, -(N 3), 0, 0, 0, 0, Bᵀ * P2, N 3],
      ![N 4, -(N 4), 0, 0, 0, 0, P2, N 4],
      ![N 5, -(N 5), 0, 0, 0, 0, P2, N 5],
      ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2, 0],
      ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, (-Tmax⁻¹) • P2]
    ]
    change v ⬝ᵥ (blockMat G *ᵥ v) = _
    dsimp only [v]
    rw [twoBlockQuad G (a := (4 : Fin 8)) (b := (6 : Fin 8)) (by decide) (Tmax⁻¹ • w) w]
    have h44 : G 4 4 = 0 := rfl
    have h46 : G 4 6 = P2 := rfl
    have h64 : G 6 4 = P2 := rfl
    have h66 : G 6 6 = (-Tmax⁻¹) • P2 := rfl
    rw [h44, h46, h64, h66]
    simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec,
      dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul]
    ring
  have hpos : 0 < Tmax⁻¹ * (w ⬝ᵥ (P2 *ᵥ w)) := mul_pos (inv_pos.mpr hT) hP2w
  simp only [star_trivial] at hnn
  linarith

/-- Separated Eq. (12) (`main-v1.tex:392`, `lmiCond3 < 0`) is never negative semidefinite
whenever `Nonempty ι`, `0 < Tmax`, and `P2.PosDef` because block `(4, 4)` vanishes while block
`(4, 6)` is `P2`. -/
theorem not_posSemidef_neg_lmiCond3 [Nonempty ι]
    (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    {P2 P3 : Matrix ι ι ℝ} (N : Fin 6 → Matrix ι ι ℝ) {Tmax : ℝ}
    (hT : 0 < Tmax) (hP2 : P2.PosDef) :
    ¬ (-lmiCond3 A B CStar L P2 P3 N Tmax).PosSemidef := by
  classical
  intro hps
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w : ι → ℝ := Pi.single i₀ 1
  have hP2w := single_basis_posDef_quad hP2 i₀
  let v : Fin 7 × ι → ℝ := fun (c, i) ↦
    if c = 4 then (Tmax⁻¹ • w) i else if c = 6 then w i else 0
  have hnn := hps.dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnn
  have hform :
      v ⬝ᵥ (lmiCond3 A B CStar L P2 P3 N Tmax *ᵥ v) = Tmax⁻¹ * (w ⬝ᵥ (P2 *ᵥ w)) := by
    let G : Fin 7 → Fin 7 → Matrix ι ι ℝ := ![
      ![Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
        Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
        Tmax • (P3 * B) + (N 2)ᵀ, Tmax • (P3 * B) + (N 3)ᵀ,
        Tmax • P3 + (N 4)ᵀ, Tmax • P3 + (N 5)ᵀ, Aᵀ * P2],
      ![Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
        -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
        -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
        -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ, CStarᵀ * Lᵀ * P2],
      ![Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2, 0, 0, 0, 0, Bᵀ * P2],
      ![Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3, 0, 0, 0, 0, Bᵀ * P2],
      ![Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, 0, 0, P2],
      ![Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, 0, P2],
      ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2]
    ]
    change v ⬝ᵥ (blockMat G *ᵥ v) = _
    dsimp only [v]
    rw [twoBlockQuad G (a := (4 : Fin 7)) (b := (6 : Fin 7)) (by decide) (Tmax⁻¹ • w) w]
    have h44 : G 4 4 = 0 := rfl
    have h46 : G 4 6 = P2 := rfl
    have h64 : G 6 4 = P2 := rfl
    have h66 : G 6 6 = (-Tmax⁻¹) • P2 := rfl
    rw [h44, h46, h64, h66]
    simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.smul_mulVec,
      dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul]
    ring
  have hpos : 0 < Tmax⁻¹ * (w ⬝ᵥ (P2 *ᵥ w)) := mul_pos (inv_pos.mpr hT) hP2w
  simp only [star_trivial] at hnn
  linarith

/-- Separated condition `R₁ + T̄ R₃ < 0` (Eq. (38), `main-v1.tex:871`) is never negative
semidefinite whenever `Nonempty ι`, `0 < Tmax`, and `P2.PosDef`, because its `(4, 4)` block is
`Tmax • P2 > 0`. -/
theorem not_posSemidef_neg_r1_add_r3 [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    {P2 P3 : Matrix ι ι ℝ} (N : Fin 6 → Matrix ι ι ℝ) {Tmax : ℝ}
    (hT : 0 < Tmax) (hP2 : P2.PosDef) :
    ¬ (-(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3)).PosSemidef := by
  intro hps
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w : ι → ℝ := Pi.single i₀ 1
  have hP2w := single_basis_posDef_quad hP2 i₀
  let v : Fin 6 × ι → ℝ := fun (b, i) ↦ if b = 4 then w i else 0
  have hnn := hps.dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnn
  have hmat :
      r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3 =
        blockMat fun a b : Fin 6 ↦
          Tmax • ((![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] a)ᵀ * P2 *
              ![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] b) +
            Matrix.of (fun i j ↦ q5Mat N (a, i) (b, j)) +
            Matrix.of (fun i j ↦ q6Mat P3 (a, i) (b, j)) +
            Tmax • Matrix.of (fun i j ↦ q7Mat A B CStar L P3 (a, i) (b, j)) := by
    rw [r1Mat_def, r3Mat_def, q3Mat_def]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [blockMat_apply]
  have hform :
      v ⬝ᵥ ((r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3) *ᵥ v) =
        Tmax * (w ⬝ᵥ (P2 *ᵥ w)) := by
    rw [hmat, singleBlockQuad]
    have h44 : (Tmax • ((![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] 4)ᵀ * P2 *
            ![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] 4) +
          Matrix.of (fun i j ↦ q5Mat N (4, i) (4, j)) +
          Matrix.of (fun i j ↦ q6Mat P3 (4, i) (4, j)) +
          Tmax • Matrix.of (fun i j ↦ q7Mat A B CStar L P3 (4, i) (4, j))) = Tmax • P2 := by
      rw [q5Mat_def, q6Mat_def, q7Mat_def]
      ext i j; simp [blockMat_apply]
    rw [h44, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hpos : 0 < Tmax * (w ⬝ᵥ (P2 *ᵥ w)) := mul_pos hT hP2w
  simp only [star_trivial] at hnn
  linarith

/-- Separated condition `R₁ + T̄ R₂ < 0` (Eq. (38), `main-v1.tex:871`) is also never negative
semidefinite whenever `Nonempty ι`, `0 < Tmax`, and `P2.PosDef` (e.g. `N 4 = 0`, or because
the `(4, 4)` block is `Tmax • (P2 + N 4 * P2⁻¹ * (N 4)ᵀ) > 0`). -/
theorem not_posSemidef_neg_r1_add_r2 [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    {P2 P3 : Matrix ι ι ℝ} (N : Fin 6 → Matrix ι ι ℝ) {Tmax : ℝ}
    (hT : 0 < Tmax) (hP2 : P2.PosDef) :
    ¬ (-(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N)).PosSemidef := by
  intro hps
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w : ι → ℝ := Pi.single i₀ 1
  have hP2w := single_basis_posDef_quad hP2 i₀
  let v : Fin 6 × ι → ℝ := fun (b, i) ↦ if b = 4 then w i else 0
  have hnn := hps.dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnn
  have hmat :
      r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N =
        blockMat fun a b : Fin 6 ↦
          Tmax • ((![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] a)ᵀ * P2 *
              ![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] b) +
            Matrix.of (fun i j ↦ q5Mat N (a, i) (b, j)) +
            Matrix.of (fun i j ↦ q6Mat P3 (a, i) (b, j)) +
            Tmax • (N a * P2⁻¹ * (N b)ᵀ) := by
    rw [r1Mat_def, r2Mat_def, q3Mat_def, q4Mat_def]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [blockMat_apply]
  have hform :
      v ⬝ᵥ ((r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N) *ᵥ v) =
        Tmax * (w ⬝ᵥ (P2 *ᵥ w)) + Tmax * (((N 4)ᵀ *ᵥ w) ⬝ᵥ (P2⁻¹ *ᵥ ((N 4)ᵀ *ᵥ w))) := by
    rw [hmat, singleBlockQuad]
    have h44 : (Tmax • ((![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] 4)ᵀ * P2 *
            ![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] 4) +
          Matrix.of (fun i j ↦ q5Mat N (4, i) (4, j)) +
          Matrix.of (fun i j ↦ q6Mat P3 (4, i) (4, j)) +
          Tmax • (N 4 * P2⁻¹ * (N 4)ᵀ)) = Tmax • P2 + Tmax • (N 4 * P2⁻¹ * (N 4)ᵀ) := by
      rw [q5Mat_def, q6Mat_def]
      ext i j; simp [blockMat_apply]
    rw [h44, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hP2inv_nn : 0 ≤ ((N 4)ᵀ *ᵥ w) ⬝ᵥ (P2⁻¹ *ᵥ ((N 4)ᵀ *ᵥ w)) := by
    have hP2inv_pd : P2⁻¹.PosDef := hP2.inv
    simpa [star_trivial] using hP2inv_pd.posSemidef.dotProduct_mulVec_nonneg ((N 4)ᵀ *ᵥ w)
  have hpos : 0 < Tmax * (w ⬝ᵥ (P2 *ᵥ w)) +
      Tmax * (((N 4)ᵀ *ᵥ w) ⬝ᵥ (P2⁻¹ *ᵥ ((N 4)ᵀ *ᵥ w))) := by
    nlinarith
  simp only [star_trivial] at hnn
  linarith

/-- Witness showing that literally printed `lmiCond2Raw` (Eq. (11), `main-v1.tex:380`) does not
match its intended Lyapunov quadratic term because row 6 and column 6 are transposed relative to
`P₂`: its `(0, 0)` Schur term is `P₂ * A * P₂⁻¹ * Aᵀ * P₂` instead of `Aᵀ * P₂ * A`. -/
theorem not_eq_lmiCond2Raw_schur_example :
    let P2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    P2 * A * P2⁻¹ * Aᵀ * P2 ≠ Aᵀ * P2 * A := by
  intro P2 A h
  have hinv : P2⁻¹ = Matrix.diagonal (fun i ↦ (![(1 : ℝ), 2] i)⁻¹) :=
    diagonal_inv_of_pos (ζ := ![(1 : ℝ), 2]) (fun i ↦ by fin_cases i <;> norm_num)
  have h11 := congr_fun (congr_fun h 0) 0
  simp only [P2, A, hinv] at h11
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h11

end Counterexamples

end Papers.arxiv_2604_23217
