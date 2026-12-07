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

public import Papers.arxiv_2604_23217.PowerGridCaseStudy

/-!
# Joint LMI Feasibility and Non-Vacuity Witness on the Radial DistFlow System

This module establishes that the combined LMI hypotheses of Theorem 1
(`Papers.«arxiv-2604.23217».thm_coupled_system`), Theorem 2
(`Papers.«arxiv-2604.23217».thm_multi_observer`), and the DistFlow voltage estimation bound
(`Papers.«arxiv-2604.23217».distFlowVoltageSq_estimate_iss`) are jointly consistent and
inhabited on a non-degenerate multi-observer radial distribution network:

- **Block-diagonal spectral norm lifting** (`Papers.«arxiv-2604.23217».l2_opNorm_le_of_blockDiag`):
  bounds the operator norm of any block-diagonal matrix by the uniform bound on its diagonal
  blocks, independently of the number of observers.
- **Dimension-independent joint LMI feasibility criterion**
  (`Papers.«arxiv-2604.23217».joint_lmiCombined_posDef`): shows that whenever `2 I ≤ (-A)ₛ`,
  `‖A‖, ‖B‖ ≤ 5 / 2`, `‖C‖ ≤ 1 / 10`, and `‖K C*‖, ‖L C*‖ ≤ 1 / 100`, both
  `(-lmiCombined1 ...).PosDef` and `(-lmiCombined2 ...).PosDef` hold simultaneously for
  `T̄ = 1`, `ν = 1 / 10`, `μ_d = μ_w = 20`, `ζ = 1`, `u = 20`, `P₁ = I`, `P₂ = 10⁻³ I`,
  `P₃ = 10⁻¹ I`, `N = 0`.
- **Concrete `Nc = 3, Na = 1` DistFlow non-vacuity witness**
  (`Papers.«arxiv-2604.23217».distFlow_witness_voltage_iss`): instantiates all hypotheses of
  `distFlowVoltageSq_estimate_iss` with nonzero `C`, nonzero gains `K, L`, nonlinear saturated
  dead-zone droop controller `droopNonlinearity`, and 8-step periodic schedule
  `periodic8Schedule 1`, plus a bridge (`Papers.«arxiv-2604.23217».distFlow_table1_system_ready`)
  connecting the Table 1 (`Nc = 5`) plant parameters and `downstreamDisturbanceO`.

## Main declarations

- `Papers.«arxiv-2604.23217».l2_opNorm_le_of_blockDiag`.
- `Papers.«arxiv-2604.23217».joint_lmiCombined_posDef`.
- `Papers.«arxiv-2604.23217».distFlow_witness_voltage_iss`.
- `Papers.«arxiv-2604.23217».distFlow_table1_system_ready`.

## Source correspondence

- `main-v1.tex`, Theorems 1–2 (`main-v1.tex:337-359, 416-422`) and
  Section 5 (`main-v1.tex:428-575`, Table 1).
-/

public section

open Filter Matrix Set WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace ComplexOrder

namespace Papers.arxiv_2604_23217

section OperatorNormHelpers

/-- Operator norm of a block-diagonal matrix `M` over `Ω × ι₀` is bounded by any uniform bound `R`
on its diagonal blocks `M.submatrix (Prod.mk o) (Prod.mk o)`. -/
theorem l2_opNorm_le_of_blockDiag {Ω ι₀ : Type*} [Fintype Ω] [Fintype ι₀]
    [DecidableEq Ω] [DecidableEq ι₀] (M : Matrix (Ω × ι₀) (Ω × ι₀) ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hdiag : ∀ o₁ o₂ : Ω, o₁ ≠ o₂ → ∀ i j : ι₀, M (o₁, i) (o₂, j) = 0)
    (hblk : ∀ o : Ω, ‖M.submatrix (Prod.mk o) (Prod.mk o)‖ ≤ R) :
    ‖M‖ ≤ R := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hR (norm_nonneg x))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  let xo : EuclideanSpace ℝ ι₀ := toLp 2 fun j ↦ x (o, j)
  let yo : EuclideanSpace ℝ ι₀ := Matrix.toEuclideanLin (M.submatrix (Prod.mk o) (Prod.mk o)) xo
  have hyo : ∀ i : ι₀, (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) (o, i) = yo i := fun i ↦ by
    change (M *ᵥ ofLp x) (o, i) = yo i
    simp only [yo, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.submatrix_apply, xo, PiLp.toLp_apply]
    rw [Finset.sum_eq_single o]
    · intro o' _ ho'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hdiag o o' ho'.symm i j, zero_mul]
    · intro h; exact (h (Finset.mem_univ o)).elim
  have hnorm_row : ∑ i : ι₀, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M x) (o, i)‖ ^ 2 = ‖yo‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hyo i]
  have hyo_le : ‖yo‖ ≤ R * ‖xo‖ :=
    (Matrix.l2_opNorm_mulVec _ xo).trans (mul_le_mul_of_nonneg_right (hblk o) (norm_nonneg _))
  have hyo_sq : ‖yo‖ ^ 2 ≤ (R * ‖xo‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyo_le 2
  have hxo_sq : ‖xo‖ ^ 2 = ∑ j : ι₀, ‖x (o, j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [hnorm_row]
  calc ‖yo‖ ^ 2 ≤ (R * ‖xo‖) ^ 2 := hyo_sq
    _ = R ^ 2 * ‖xo‖ ^ 2 := by ring
    _ = R ^ 2 * ∑ j : ι₀, ‖x (o, j)‖ ^ 2 := by rw [hxo_sq]

end OperatorNormHelpers

section JointLmiCriterion

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x = ‖toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma abs_dotProduct_le_norm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  have h := abs_real_inner_le_norm (toLp 2 x) (toLp 2 y)
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h

private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ * ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  have h1 : x ⬝ᵥ (M *ᵥ y) = ⟪toLp 2 x, Matrix.toEuclideanLin M (toLp 2 y)⟫_ℝ :=
    (Matrix.inner_toEuclideanCLM M (toLp 2 x) (toLp 2 y)).symm
  have h2 : |x ⬝ᵥ (M *ᵥ y)| ≤ ‖toLp 2 x‖ * ‖Matrix.toEuclideanLin M (toLp 2 y)‖ := by
    rw [h1]
    exact abs_real_inner_le_norm _ _
  have h3 : ‖Matrix.toEuclideanLin M (toLp 2 y)‖ ≤ ‖M‖ * ‖toLp 2 y‖ :=
    Matrix.l2_opNorm_mulVec M (toLp 2 y)
  nlinarith [norm_nonneg (toLp 2 x)]

private lemma abs_const_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c b : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι ℝ} (hM : ‖M‖ ≤ b) (x y : ι → ℝ) :
    |c * (x ⬝ᵥ (M *ᵥ y))| ≤ (c * b) * ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  rw [abs_mul, abs_of_nonneg hc]
  have h := abs_dotProduct_mulVec_le M x y
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM (norm_nonneg (toLp 2 x))) (norm_nonneg (toLp 2 y))
  nlinarith

private lemma abs_const_dotProduct_le {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (x y : ι → ℝ) :
    |c * (x ⬝ᵥ y)| ≤ c * ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  rw [abs_mul, abs_of_nonneg hc]
  nlinarith [abs_dotProduct_le_norm x y]

private lemma dotProduct_transpose_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

private lemma fin8_sum {α : Type*} [AddCommMonoid α] (f : Fin 8 → α) :
    ∑ a : Fin 8, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_eight]

private lemma fin9_sum {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ a : Fin 9, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, fin8_sum]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]
  rfl

private lemma diagonal_one_eq {ι : Type*} [DecidableEq ι] :
    Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]

private lemma diagonal_const_eq {ι : Type*} [DecidableEq ι] (c : ℝ) :
    Matrix.diagonal (fun _ : ι ↦ c) = c • 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]

private def blk {k : ℕ} {ι : Type*} (x : Fin k × ι → ℝ) (a : Fin k) (i : ι) : ℝ := x (a, i)

private lemma blk_eq {k : ℕ} {ι : Type*} (x : Fin k × ι → ℝ) (a : Fin k) :
    (fun i ↦ x (a, i)) = blk x a := rfl

private lemma neg_lmiCombined1_quadForm {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (K L : Matrix ι μ ℝ) (x : Fin 9 × ι → ℝ) :
    x ⬝ᵥ ((-lmiCombined1 A B C (diagonal (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1)
      ((1 / 10 : ℝ) • 1) (diagonal (fun _ ↦ 20)) CStar K L (fun _ ↦ 0)
      (1 / 10) 20 20 1) *ᵥ x) =
      2 * (blk x 0 ⬝ᵥ ((-A) *ᵥ blk x 0)) - (1 / 5) * (blk x 0 ⬝ᵥ blk x 1) +
        (1 / 10) * (blk x 1 ⬝ᵥ blk x 1) +
        40 * (blk x 2 ⬝ᵥ blk x 2) + 40 * (blk x 3 ⬝ᵥ blk x 3) + 20 * (blk x 4 ⬝ᵥ blk x 4) +
        20 * (blk x 5 ⬝ᵥ blk x 5) + 20 * (blk x 6 ⬝ᵥ blk x 6) +
        (1 / 1000) * (blk x 7 ⬝ᵥ blk x 7) + (1 / 1000) * (blk x 8 ⬝ᵥ blk x 8) -
        2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
        2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
        2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 2)) - 40 * (blk x 2 ⬝ᵥ (C *ᵥ blk x 0)) -
        2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 3)) - 40 * (blk x 3 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
        2 * (blk x 0 ⬝ᵥ blk x 4) - 2 * (blk x 0 ⬝ᵥ blk x 5) +
        40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
        40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ (blk x 0 - blk x 1))) -
        (1 / 500) * (blk x 7 ⬝ᵥ (A *ᵥ blk x 0)) -
        (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
        (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
        (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 2)) - (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 3)) -
        (1 / 500) * (blk x 4 ⬝ᵥ blk x 7) - (1 / 500) * (blk x 5 ⬝ᵥ blk x 7) := by
  rw [lmiCombined1_def, diagonal_one_eq, diagonal_const_eq 20, inv_one,
    Matrix.neg_mulVec, dotProduct_neg, dotProduct_blockMat_mulVec]
  have hsum : ∀ F : Fin 9 → Fin 9 → ℝ,
      -(∑ a : Fin 9, ∑ b : Fin 9, F a b) =
        -(F 0 0 + F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 0 7 + F 0 8 +
          (F 1 0 + F 1 1 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 1 7 + F 1 8) +
          (F 2 0 + F 2 1 + F 2 2 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 2 7 + F 2 8) +
          (F 3 0 + F 3 1 + F 3 2 + F 3 3 + F 3 4 + F 3 5 + F 3 6 + F 3 7 + F 3 8) +
          (F 4 0 + F 4 1 + F 4 2 + F 4 3 + F 4 4 + F 4 5 + F 4 6 + F 4 7 + F 4 8) +
          (F 5 0 + F 5 1 + F 5 2 + F 5 3 + F 5 4 + F 5 5 + F 5 6 + F 5 7 + F 5 8) +
          (F 6 0 + F 6 1 + F 6 2 + F 6 3 + F 6 4 + F 6 5 + F 6 6 + F 6 7 + F 6 8) +
          (F 7 0 + F 7 1 + F 7 2 + F 7 3 + F 7 4 + F 7 5 + F 7 6 + F 7 7 + F 7 8) +
          (F 8 0 + F 8 1 + F 8 2 + F 8 3 + F 8 4 + F 8 5 + F 8 6 + F 8 7 + F 8 8)) := by
    intro F; simp_rw [fin9_sum]
  rw [hsum]
  simp only [blk_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_neg, dotProduct_smul, dotProduct_zero, smul_eq_mul, inv_one,
    add_zero, zero_add, sub_zero]
  set v0 := blk x 0; set v1 := blk x 1; set v2 := blk x 2; set v3 := blk x 3
  set v4 := blk x 4; set v5 := blk x 5; set v6 := blk x 6; set v7 := blk x 7
  set δ := v0 - v1
  have hv1 : v1 = v0 - δ := by ext i; simp [δ]
  have hAT0 : v0 ⬝ᵥ (Aᵀ *ᵥ v0) = -(v0 ⬝ᵥ ((-A) *ᵥ v0)) := by
    rw [dotProduct_transpose_mulVec, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  have hA0 : v0 ⬝ᵥ (A *ᵥ v0) = -(v0 ⬝ᵥ ((-A) *ᵥ v0)) := by
    rw [← dotProduct_neg, ← Matrix.neg_mulVec]; simp
  have hCL0 : v1 ⬝ᵥ ((CStarᵀ * Lᵀ) *ᵥ v0) = v0 ⬝ᵥ ((L * CStar) *ᵥ v1) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hBT2 : v2 ⬝ᵥ (Bᵀ *ᵥ v0) = v0 ⬝ᵥ (B *ᵥ v2) := dotProduct_transpose_mulVec B _ _
  have hCT2 : v0 ⬝ᵥ (Cᵀ *ᵥ v2) = v2 ⬝ᵥ (C *ᵥ v0) := dotProduct_transpose_mulVec C _ _
  have hBT3 : v3 ⬝ᵥ (Bᵀ *ᵥ v0) = v0 ⬝ᵥ (B *ᵥ v3) := dotProduct_transpose_mulVec B _ _
  have hCK0 : v0 ⬝ᵥ ((CStarᵀ * Kᵀ) *ᵥ v3) = v3 ⬝ᵥ ((K * CStar) *ᵥ v0) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hCK6 : v1 ⬝ᵥ ((CStarᵀ * Kᵀ) *ᵥ v6) = v6 ⬝ᵥ ((K * CStar) *ᵥ v1) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hA7 : v0 ⬝ᵥ (Aᵀ *ᵥ v7) = v7 ⬝ᵥ (A *ᵥ v0) := dotProduct_transpose_mulVec A _ _
  have hCL7 : v1 ⬝ᵥ ((CStarᵀ * Lᵀ) *ᵥ v7) = v7 ⬝ᵥ ((L * CStar) *ᵥ v1) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hB72 : v2 ⬝ᵥ (Bᵀ *ᵥ v7) = v7 ⬝ᵥ (B *ᵥ v2) := dotProduct_transpose_mulVec B _ _
  have hB73 : v3 ⬝ᵥ (Bᵀ *ᵥ v7) = v7 ⬝ᵥ (B *ᵥ v3) := dotProduct_transpose_mulVec B _ _
  have h04 : v4 ⬝ᵥ v0 = v0 ⬝ᵥ v4 := dotProduct_comm _ _
  have h05 : v5 ⬝ᵥ v0 = v0 ⬝ᵥ v5 := dotProduct_comm _ _
  have h47 : v7 ⬝ᵥ v4 = v4 ⬝ᵥ v7 := dotProduct_comm _ _
  have h57 : v7 ⬝ᵥ v5 = v5 ⬝ᵥ v7 := dotProduct_comm _ _
  have h01 : v1 ⬝ᵥ v0 = v0 ⬝ᵥ v1 := dotProduct_comm _ _
  have hLC1 : v0 ⬝ᵥ ((L * CStar) *ᵥ v1) =
      v0 ⬝ᵥ ((L * CStar) *ᵥ v0) - v0 ⬝ᵥ ((L * CStar) *ᵥ δ) := by
    rw [hv1, Matrix.mulVec_sub, dotProduct_sub]
  have hKC1 : v6 ⬝ᵥ ((K * CStar) *ᵥ v1) =
      v6 ⬝ᵥ ((K * CStar) *ᵥ v0) - v6 ⬝ᵥ ((K * CStar) *ᵥ δ) := by
    rw [hv1, Matrix.mulVec_sub, dotProduct_sub]
  have hLC7 : v7 ⬝ᵥ ((L * CStar) *ᵥ v1) =
      v7 ⬝ᵥ ((L * CStar) *ᵥ v0) - v7 ⬝ᵥ ((L * CStar) *ᵥ δ) := by
    rw [hv1, Matrix.mulVec_sub, dotProduct_sub]
  rw [hAT0, hA0, hCL0, hBT2, hCT2, hBT3, hCK0, hCK6, hA7, hCL7, hB72, hB73,
    h04, h05, h47, h57, h01, hLC1, hKC1, hLC7]
  norm_num
  ring

private lemma neg_lmiCombined2_quadForm {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (K L : Matrix ι μ ℝ) (x : Fin 8 × ι → ℝ) :
    x ⬝ᵥ ((-lmiCombined2 A B C (diagonal (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1)
      ((1 / 10 : ℝ) • 1) (diagonal (fun _ ↦ 20)) CStar K L (fun _ ↦ 0)
      (1 / 10) 20 20 1) *ᵥ x) =
      2 * (blk x 0 ⬝ᵥ ((-A) *ᵥ blk x 0)) - (1 / 5) * (blk x 0 ⬝ᵥ blk x 1) +
        (1 / 10) * (blk x 1 ⬝ᵥ blk x 1) +
        40 * (blk x 2 ⬝ᵥ blk x 2) + 40 * (blk x 3 ⬝ᵥ blk x 3) + 20 * (blk x 4 ⬝ᵥ blk x 4) +
        20 * (blk x 5 ⬝ᵥ blk x 5) + 20 * (blk x 6 ⬝ᵥ blk x 6) +
        (1 / 1000) * (blk x 7 ⬝ᵥ blk x 7) -
        (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ (A *ᵥ blk x 0)) -
        2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
        2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
        (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
        (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
        2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 2)) -
        (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ (B *ᵥ blk x 2)) -
        40 * (blk x 2 ⬝ᵥ (C *ᵥ blk x 0)) -
        2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 3)) -
        (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ (B *ᵥ blk x 3)) -
        40 * (blk x 3 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
        2 * (blk x 0 ⬝ᵥ blk x 4) - (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ blk x 4) -
        2 * (blk x 0 ⬝ᵥ blk x 5) - (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ blk x 5) +
        40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
        40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ (blk x 0 - blk x 1))) -
        (1 / 500) * (blk x 7 ⬝ᵥ (A *ᵥ blk x 0)) -
        (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
        (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
        (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 2)) - (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 3)) -
        (1 / 500) * (blk x 4 ⬝ᵥ blk x 7) - (1 / 500) * (blk x 5 ⬝ᵥ blk x 7) := by
  rw [lmiCombined2_def, diagonal_one_eq, diagonal_const_eq 20, inv_one,
    Matrix.neg_mulVec, dotProduct_neg, dotProduct_blockMat_mulVec]
  have hsum : ∀ F : Fin 8 → Fin 8 → ℝ,
      -(∑ a : Fin 8, ∑ b : Fin 8, F a b) =
        -(F 0 0 + F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 0 7 +
          (F 1 0 + F 1 1 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 1 7) +
          (F 2 0 + F 2 1 + F 2 2 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 2 7) +
          (F 3 0 + F 3 1 + F 3 2 + F 3 3 + F 3 4 + F 3 5 + F 3 6 + F 3 7) +
          (F 4 0 + F 4 1 + F 4 2 + F 4 3 + F 4 4 + F 4 5 + F 4 6 + F 4 7) +
          (F 5 0 + F 5 1 + F 5 2 + F 5 3 + F 5 4 + F 5 5 + F 5 6 + F 5 7) +
          (F 6 0 + F 6 1 + F 6 2 + F 6 3 + F 6 4 + F 6 5 + F 6 6 + F 6 7) +
          (F 7 0 + F 7 1 + F 7 2 + F 7 3 + F 7 4 + F 7 5 + F 7 6 + F 7 7)) := by
    intro F; simp_rw [fin8_sum]
  rw [hsum]
  simp only [blk_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_neg, dotProduct_smul, dotProduct_zero, smul_eq_mul, inv_one,
    add_zero, zero_add, sub_zero, one_smul]
  set v0 := blk x 0; set v1 := blk x 1; set v2 := blk x 2; set v3 := blk x 3
  set v4 := blk x 4; set v5 := blk x 5; set v6 := blk x 6; set v7 := blk x 7
  set δ := v0 - v1
  have hv1 : v1 = v0 - δ := by ext i; simp [δ]
  have hAT0 : v0 ⬝ᵥ (Aᵀ *ᵥ v0) = -(v0 ⬝ᵥ ((-A) *ᵥ v0)) := by
    rw [dotProduct_transpose_mulVec, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  have hA0 : v0 ⬝ᵥ (A *ᵥ v0) = -(v0 ⬝ᵥ ((-A) *ᵥ v0)) := by
    rw [← dotProduct_neg, ← Matrix.neg_mulVec]; simp
  have hA01 : v0 ⬝ᵥ (Aᵀ *ᵥ v1) = v1 ⬝ᵥ (A *ᵥ v0) := dotProduct_transpose_mulVec A _ _
  have hCL0 : v1 ⬝ᵥ ((CStarᵀ * Lᵀ) *ᵥ v0) = v0 ⬝ᵥ ((L * CStar) *ᵥ v1) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hCL11 : v1 ⬝ᵥ ((CStarᵀ * Lᵀ) *ᵥ v1) = v1 ⬝ᵥ ((L * CStar) *ᵥ v1) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hBT2 : v2 ⬝ᵥ (Bᵀ *ᵥ v0) = v0 ⬝ᵥ (B *ᵥ v2) := dotProduct_transpose_mulVec B _ _
  have hBT12 : v2 ⬝ᵥ (Bᵀ *ᵥ v1) = v1 ⬝ᵥ (B *ᵥ v2) := dotProduct_transpose_mulVec B _ _
  have hCT2 : v0 ⬝ᵥ (Cᵀ *ᵥ v2) = v2 ⬝ᵥ (C *ᵥ v0) := dotProduct_transpose_mulVec C _ _
  have hBT3 : v3 ⬝ᵥ (Bᵀ *ᵥ v0) = v0 ⬝ᵥ (B *ᵥ v3) := dotProduct_transpose_mulVec B _ _
  have hBT13 : v3 ⬝ᵥ (Bᵀ *ᵥ v1) = v1 ⬝ᵥ (B *ᵥ v3) := dotProduct_transpose_mulVec B _ _
  have hCK0 : v0 ⬝ᵥ ((CStarᵀ * Kᵀ) *ᵥ v3) = v3 ⬝ᵥ ((K * CStar) *ᵥ v0) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hCK6 : v1 ⬝ᵥ ((CStarᵀ * Kᵀ) *ᵥ v6) = v6 ⬝ᵥ ((K * CStar) *ᵥ v1) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hA7 : v0 ⬝ᵥ (Aᵀ *ᵥ v7) = v7 ⬝ᵥ (A *ᵥ v0) := dotProduct_transpose_mulVec A _ _
  have hCL7 : v1 ⬝ᵥ ((CStarᵀ * Lᵀ) *ᵥ v7) = v7 ⬝ᵥ ((L * CStar) *ᵥ v1) := by
    rw [← Matrix.transpose_mul, dotProduct_transpose_mulVec]
  have hB72 : v2 ⬝ᵥ (Bᵀ *ᵥ v7) = v7 ⬝ᵥ (B *ᵥ v2) := dotProduct_transpose_mulVec B _ _
  have hB73 : v3 ⬝ᵥ (Bᵀ *ᵥ v7) = v7 ⬝ᵥ (B *ᵥ v3) := dotProduct_transpose_mulVec B _ _
  have h04 : v4 ⬝ᵥ v0 = v0 ⬝ᵥ v4 := dotProduct_comm _ _
  have h14 : v4 ⬝ᵥ v1 = v1 ⬝ᵥ v4 := dotProduct_comm _ _
  have h05 : v5 ⬝ᵥ v0 = v0 ⬝ᵥ v5 := dotProduct_comm _ _
  have h15 : v5 ⬝ᵥ v1 = v1 ⬝ᵥ v5 := dotProduct_comm _ _
  have h47 : v7 ⬝ᵥ v4 = v4 ⬝ᵥ v7 := dotProduct_comm _ _
  have h57 : v7 ⬝ᵥ v5 = v5 ⬝ᵥ v7 := dotProduct_comm _ _
  have h01 : v1 ⬝ᵥ v0 = v0 ⬝ᵥ v1 := dotProduct_comm _ _
  have hA1_exp : v1 ⬝ᵥ (A *ᵥ v0) = -(v0 ⬝ᵥ ((-A) *ᵥ v0)) - δ ⬝ᵥ (A *ᵥ v0) := by
    rw [hv1, sub_dotProduct, hA0]
  have hLC01 : v0 ⬝ᵥ ((L * CStar) *ᵥ v1) =
      v0 ⬝ᵥ ((L * CStar) *ᵥ v0) - v0 ⬝ᵥ ((L * CStar) *ᵥ δ) := by
    rw [hv1, Matrix.mulVec_sub, dotProduct_sub]
  have hLC11' : v1 ⬝ᵥ ((L * CStar) *ᵥ v1) =
      v0 ⬝ᵥ ((L * CStar) *ᵥ v0) - v0 ⬝ᵥ ((L * CStar) *ᵥ δ) -
        δ ⬝ᵥ ((L * CStar) *ᵥ v0) + δ ⬝ᵥ ((L * CStar) *ᵥ δ) := by
    rw [hv1, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have hB12' : v1 ⬝ᵥ (B *ᵥ v2) = v0 ⬝ᵥ (B *ᵥ v2) - δ ⬝ᵥ (B *ᵥ v2) := by
    rw [hv1, sub_dotProduct]
  have hB13' : v1 ⬝ᵥ (B *ᵥ v3) = v0 ⬝ᵥ (B *ᵥ v3) - δ ⬝ᵥ (B *ᵥ v3) := by
    rw [hv1, sub_dotProduct]
  have h14' : v1 ⬝ᵥ v4 = v0 ⬝ᵥ v4 - δ ⬝ᵥ v4 := by rw [hv1, sub_dotProduct]
  have h15' : v1 ⬝ᵥ v5 = v0 ⬝ᵥ v5 - δ ⬝ᵥ v5 := by rw [hv1, sub_dotProduct]
  have hKC1 : v6 ⬝ᵥ ((K * CStar) *ᵥ v1) =
      v6 ⬝ᵥ ((K * CStar) *ᵥ v0) - v6 ⬝ᵥ ((K * CStar) *ᵥ δ) := by
    rw [hv1, Matrix.mulVec_sub, dotProduct_sub]
  have hLC7 : v7 ⬝ᵥ ((L * CStar) *ᵥ v1) =
      v7 ⬝ᵥ ((L * CStar) *ᵥ v0) - v7 ⬝ᵥ ((L * CStar) *ᵥ δ) := by
    rw [hv1, Matrix.mulVec_sub, dotProduct_sub]
  rw [hAT0, hA0, hA01, hCL0, hCL11, hBT2, hBT12, hCT2, hBT3, hBT13, hCK0, hCK6,
    hA7, hCL7, hB72, hB73, h04, h14, h05, h15, h47, h57, h01,
    hA1_exp, hLC01, hLC11', hB12', hB13', h14', h15', hKC1, hLC7]
  norm_num
  ring

private lemma v01_delta_identity {ι : Type*} [Fintype ι] (v0 v1 : ι → ℝ) :
    4 * (v0 ⬝ᵥ v0) - (1 / 5) * (v0 ⬝ᵥ v1) + (1 / 10) * (v1 ⬝ᵥ v1) =
      (39 / 10) * ‖toLp 2 v0‖ ^ 2 + (1 / 10) * ‖toLp 2 (v0 - v1)‖ ^ 2 := by
  set δ := v0 - v1
  have h1 : v1 = v0 - δ := by ext i; simp [δ]
  simp_rw [h1, dotProduct_sub, sub_dotProduct, dotProduct_comm δ v0,
    dotProduct_self_eq_norm_sq]
  ring

private lemma amgm_weighted (a b c α β : ℝ) (hα : 0 < α) (h4 : c ^ 2 ≤ 4 * α * β) :
    c * a * b ≤ α * a ^ 2 + β * b ^ 2 := by
  nlinarith [sq_nonneg (2 * α * a - c * b), mul_le_mul_of_nonneg_right h4 (sq_nonneg b)]

private lemma neg_lmiCombined1_isHermitian {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (K L : Matrix ι μ ℝ) :
    (-lmiCombined1 A B C (diagonal (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1)
      ((1 / 10 : ℝ) • 1) (diagonal (fun _ ↦ 20)) CStar K L (fun _ ↦ 0)
      (1 / 10) 20 20 1).IsHermitian := by
  rw [lmiCombined1_def, blockMat_neg]
  refine blockMat_isHermitian _ fun a b ↦ ?_
  rw [diagonal_one_eq, diagonal_const_eq 20]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_one, add_zero, sub_zero, neg_zero, neg_smul]
  abel

private lemma neg_lmiCombined2_isHermitian {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (K L : Matrix ι μ ℝ) :
    (-lmiCombined2 A B C (diagonal (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1)
      ((1 / 10 : ℝ) • 1) (diagonal (fun _ ↦ 20)) CStar K L (fun _ ↦ 0)
      (1 / 10) 20 20 1).IsHermitian := by
  rw [lmiCombined2_def, blockMat_neg]
  refine blockMat_isHermitian _ fun a b ↦ ?_
  rw [diagonal_one_eq, diagonal_const_eq 20]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_one, add_zero, sub_zero, neg_zero, neg_smul, smul_add, smul_sub]
  all_goals abel

private lemma abs_const_dotProduct_mulVec_le' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c b d : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι ℝ} (hM : ‖M‖ ≤ b) (hcb : c * b = d)
    (x y : ι → ℝ) :
    |c * (x ⬝ᵥ (M *ᵥ y))| ≤ d * ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  subst hcb
  exact abs_const_dotProduct_mulVec_le hc hM x y

private lemma abs_const_dotProduct_mulVec_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c b d : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι ℝ} (hM : ‖M‖ ≤ b) (hcb : c * b = d)
    (x : ι → ℝ) :
    |c * (x ⬝ᵥ (M *ᵥ x))| ≤ d * ‖toLp 2 x‖ ^ 2 := by
  simpa only [mul_assoc, sq] using abs_const_dotProduct_mulVec_le' hc hM hcb x x

private lemma abs_const_dotProduct_mulVec_swap_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c b d : ℝ} (hc : 0 ≤ c) {M : Matrix ι ι ℝ} (hM : ‖M‖ ≤ b) (hcb : c * b = d)
    (y x : ι → ℝ) :
    |c * (y ⬝ᵥ (M *ᵥ x))| ≤ d * ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  simpa only [mul_right_comm] using abs_const_dotProduct_mulVec_le' hc hM hcb y x

private lemma lmi1_scalar_bound
    {q n0 nd n2 n3 n4 n5 n6 n7 n8 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 :
      ℝ}
    (hq : (39 / 10) * n0 ^ 2 + (1 / 10) * nd ^ 2 + 40 * n2 ^ 2 + 40 * n3 ^ 2 +
        20 * n4 ^ 2 + 20 * n5 ^ 2 + 20 * n6 ^ 2 + (1 / 1000) * n7 ^ 2 + (1 / 1000) * n8 ^ 2 -
        c1 + c2 - c3 - c4 - c5 - c6 - c7 - c8 + c9 - c10 - c11 - c12 + c13 - c14 - c15 - c16 -
        c17 ≤ q)
    (hc1 : |c1| ≤ (1 / 50) * n0 ^ 2) (hc2 : |c2| ≤ (2 / 100) * n0 * nd)
    (hc3 : |c3| ≤ 5 * n0 * n2) (hc4 : |c4| ≤ 4 * n0 * n2)
    (hc5 : |c5| ≤ 5 * n0 * n3) (hc6 : |c6| ≤ (2 / 5) * n0 * n3)
    (hc7 : |c7| ≤ 2 * n0 * n4) (hc8 : |c8| ≤ 2 * n0 * n5)
    (hc9 : |c9| ≤ (2 / 5) * n0 * n6) (hc10 : |c10| ≤ (2 / 5) * nd * n6)
    (hc11 : |c11| ≤ (1 / 200) * n0 * n7) (hc12 : |c12| ≤ (1 / 50000) * n0 * n7)
    (hc13 : |c13| ≤ (1 / 50000) * nd * n7) (hc14 : |c14| ≤ (1 / 200) * n2 * n7)
    (hc15 : |c15| ≤ (1 / 200) * n3 * n7) (hc16 : |c16| ≤ (1 / 500) * n4 * n7)
    (hc17 : |c17| ≤ (1 / 500) * n5 * n7) :
    (1 / 10000 : ℝ) *
        (n0 ^ 2 + nd ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2 + n8 ^ 2) ≤
      q := by
  have hb2 := amgm_weighted n0 nd (2 / 100) (1 / 250) (1 / 40) (by norm_num) (by norm_num)
  have hb3 := amgm_weighted n0 n2 5 (32 / 100) 20 (by norm_num) (by norm_num)
  have hb4 := amgm_weighted n0 n2 4 (4 / 10) 10 (by norm_num) (by norm_num)
  have hb5 := amgm_weighted n0 n3 5 (32 / 100) 20 (by norm_num) (by norm_num)
  have hb6 := amgm_weighted n0 n3 (2 / 5) (4 / 100) 1 (by norm_num) (by norm_num)
  have hb7 := amgm_weighted n0 n4 2 (1 / 10) 10 (by norm_num) (by norm_num)
  have hb8 := amgm_weighted n0 n5 2 (1 / 10) 10 (by norm_num) (by norm_num)
  have hb9 := amgm_weighted n0 n6 (2 / 5) (1 / 100) 4 (by norm_num) (by norm_num)
  have hb10 := amgm_weighted nd n6 (2 / 5) (1 / 100) 4 (by norm_num) (by norm_num)
  have hb11 := amgm_weighted n0 n7 (1 / 200) (5 / 100) (1 / 8000) (by norm_num) (by norm_num)
  have hb12 := amgm_weighted n0 n7 (1 / 50000) (1 / 1000) (1 / 10000000)
    (by norm_num) (by norm_num)
  have hb13 := amgm_weighted nd n7 (1 / 50000) (1 / 1000) (1 / 10000000)
    (by norm_num) (by norm_num)
  have hb14 := amgm_weighted n2 n7 (1 / 200) (1 / 10) (1 / 16000) (by norm_num) (by norm_num)
  have hb15 := amgm_weighted n3 n7 (1 / 200) (1 / 10) (1 / 16000) (by norm_num) (by norm_num)
  have hb16 := amgm_weighted n4 n7 (1 / 500) (2 / 100) (1 / 20000) (by norm_num) (by norm_num)
  have hb17 := amgm_weighted n5 n7 (1 / 500) (2 / 100) (1 / 20000) (by norm_num) (by norm_num)
  have hc1' := (abs_le.mp hc1).2
  have hc2' := (abs_le.mp hc2).1
  have hc3' := (abs_le.mp hc3).2
  have hc4' := (abs_le.mp hc4).2
  have hc5' := (abs_le.mp hc5).2
  have hc6' := (abs_le.mp hc6).2
  have hc7' := (abs_le.mp hc7).2
  have hc8' := (abs_le.mp hc8).2
  have hc9' := (abs_le.mp hc9).1
  have hc10' := (abs_le.mp hc10).2
  have hc11' := (abs_le.mp hc11).2
  have hc12' := (abs_le.mp hc12).2
  have hc13' := (abs_le.mp hc13).1
  have hc14' := (abs_le.mp hc14).2
  have hc15' := (abs_le.mp hc15).2
  have hc16' := (abs_le.mp hc16).2
  have hc17' := (abs_le.mp hc17).2
  have h1 : (1 / 10000 : ℝ) *
      (n0 ^ 2 + nd ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2 + n8 ^ 2) ≤
      (39 / 10) * n0 ^ 2 + (1 / 10) * nd ^ 2 + 40 * n2 ^ 2 + 40 * n3 ^ 2 +
        20 * n4 ^ 2 + 20 * n5 ^ 2 + 20 * n6 ^ 2 + (1 / 1000) * n7 ^ 2 + (1 / 1000) * n8 ^ 2 -
        (1 / 50) * n0 ^ 2 -
        ((1 / 250) * n0 ^ 2 + (1 / 40) * nd ^ 2) -
        ((32 / 100) * n0 ^ 2 + 20 * n2 ^ 2) -
        ((4 / 10) * n0 ^ 2 + 10 * n2 ^ 2) -
        ((32 / 100) * n0 ^ 2 + 20 * n3 ^ 2) -
        ((4 / 100) * n0 ^ 2 + 1 * n3 ^ 2) -
        ((1 / 10) * n0 ^ 2 + 10 * n4 ^ 2) -
        ((1 / 10) * n0 ^ 2 + 10 * n5 ^ 2) -
        ((1 / 100) * n0 ^ 2 + 4 * n6 ^ 2) -
        ((1 / 100) * nd ^ 2 + 4 * n6 ^ 2) -
        ((5 / 100) * n0 ^ 2 + (1 / 8000) * n7 ^ 2) -
        ((1 / 1000) * n0 ^ 2 + (1 / 10000000) * n7 ^ 2) -
        ((1 / 1000) * nd ^ 2 + (1 / 10000000) * n7 ^ 2) -
        ((1 / 10) * n2 ^ 2 + (1 / 16000) * n7 ^ 2) -
        ((1 / 10) * n3 ^ 2 + (1 / 16000) * n7 ^ 2) -
        ((2 / 100) * n4 ^ 2 + (1 / 20000) * n7 ^ 2) -
        ((2 / 100) * n5 ^ 2 + (1 / 20000) * n7 ^ 2) := by
    linarith [sq_nonneg n0, sq_nonneg nd, sq_nonneg n2, sq_nonneg n3, sq_nonneg n4,
      sq_nonneg n5, sq_nonneg n6, sq_nonneg n7, sq_nonneg n8]
  linarith

private lemma lmi2_scalar_bound
    {q n0 nd n2 n3 n4 n5 n6 n7 c1 c2 cl1 cl2 cad c3 cd2 c4 c5 cd3 c6 c7 cd4 c8 cd5
      c9 c10 c11 c12 c13 c14 c15 c16 c17 : ℝ}
    (hq : (39 / 10) * n0 ^ 2 + (1 / 10) * nd ^ 2 + 40 * n2 ^ 2 + 40 * n3 ^ 2 +
        20 * n4 ^ 2 + 20 * n5 ^ 2 + 20 * n6 ^ 2 + (1 / 1000) * n7 ^ 2 -
        cad - c1 + c2 - cl1 + cl2 - c3 - cd2 - c4 - c5 - cd3 - c6 - c7 - cd4 - c8 - cd5 +
        c9 - c10 - c11 - c12 + c13 - c14 - c15 - c16 - c17 ≤ q)
    (hc1 : |c1| ≤ (1 / 50) * n0 ^ 2) (hc2 : |c2| ≤ (1 / 50) * n0 * nd)
    (hcl1 : |cl1| ≤ (1 / 500) * n0 * nd) (hcl2 : |cl2| ≤ (1 / 500) * nd ^ 2)
    (hcad : |cad| ≤ (1 / 2) * n0 * nd) (hc3 : |c3| ≤ 5 * n0 * n2)
    (hcd2 : |cd2| ≤ (1 / 2) * nd * n2) (hc4 : |c4| ≤ 4 * n0 * n2)
    (hc5 : |c5| ≤ 5 * n0 * n3) (hcd3 : |cd3| ≤ (1 / 2) * nd * n3)
    (hc6 : |c6| ≤ (2 / 5) * n0 * n3) (hc7 : |c7| ≤ 2 * n0 * n4)
    (hcd4 : |cd4| ≤ (1 / 5) * nd * n4) (hc8 : |c8| ≤ 2 * n0 * n5)
    (hcd5 : |cd5| ≤ (1 / 5) * nd * n5) (hc9 : |c9| ≤ (2 / 5) * n0 * n6)
    (hc10 : |c10| ≤ (2 / 5) * nd * n6) (hc11 : |c11| ≤ (1 / 200) * n0 * n7)
    (hc12 : |c12| ≤ (1 / 50000) * n0 * n7) (hc13 : |c13| ≤ (1 / 50000) * nd * n7)
    (hc14 : |c14| ≤ (1 / 200) * n2 * n7) (hc15 : |c15| ≤ (1 / 200) * n3 * n7)
    (hc16 : |c16| ≤ (1 / 500) * n4 * n7) (hc17 : |c17| ≤ (1 / 500) * n5 * n7) :
    (1 / 10000 : ℝ) *
        (n0 ^ 2 + nd ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2) ≤
      q := by
  have hb2 := amgm_weighted n0 nd (1 / 50) (1 / 100) (1 / 100) (by norm_num) (by norm_num)
  have hb_l1 := amgm_weighted n0 nd (1 / 500) (1 / 1000) (1 / 1000) (by norm_num) (by norm_num)
  have hb_ad := amgm_weighted n0 nd (1 / 2) (18 / 10) (35 / 1000) (by norm_num) (by norm_num)
  have hb3 := amgm_weighted n0 n2 5 (32 / 100) 20 (by norm_num) (by norm_num)
  have hb_d2 := amgm_weighted nd n2 (1 / 2) (125 / 10000) 5 (by norm_num) (by norm_num)
  have hb4 := amgm_weighted n0 n2 4 (4 / 10) 10 (by norm_num) (by norm_num)
  have hb5 := amgm_weighted n0 n3 5 (32 / 100) 20 (by norm_num) (by norm_num)
  have hb_d3 := amgm_weighted nd n3 (1 / 2) (125 / 10000) 5 (by norm_num) (by norm_num)
  have hb6 := amgm_weighted n0 n3 (2 / 5) (4 / 100) 1 (by norm_num) (by norm_num)
  have hb7 := amgm_weighted n0 n4 2 (1 / 10) 10 (by norm_num) (by norm_num)
  have hb_d4 := amgm_weighted nd n4 (1 / 5) (5 / 1000) 2 (by norm_num) (by norm_num)
  have hb8 := amgm_weighted n0 n5 2 (1 / 10) 10 (by norm_num) (by norm_num)
  have hb_d5 := amgm_weighted nd n5 (1 / 5) (5 / 1000) 2 (by norm_num) (by norm_num)
  have hb9 := amgm_weighted n0 n6 (2 / 5) (1 / 100) 4 (by norm_num) (by norm_num)
  have hb10 := amgm_weighted nd n6 (2 / 5) (1 / 100) 4 (by norm_num) (by norm_num)
  have hb11 := amgm_weighted n0 n7 (1 / 200) (5 / 100) (1 / 8000) (by norm_num) (by norm_num)
  have hb12 := amgm_weighted n0 n7 (1 / 50000) (1 / 1000) (1 / 10000000)
    (by norm_num) (by norm_num)
  have hb13 := amgm_weighted nd n7 (1 / 50000) (1 / 1000) (1 / 10000000)
    (by norm_num) (by norm_num)
  have hb14 := amgm_weighted n2 n7 (1 / 200) (1 / 10) (1 / 16000) (by norm_num) (by norm_num)
  have hb15 := amgm_weighted n3 n7 (1 / 200) (1 / 10) (1 / 16000) (by norm_num) (by norm_num)
  have hb16 := amgm_weighted n4 n7 (1 / 500) (2 / 100) (1 / 20000) (by norm_num) (by norm_num)
  have hb17 := amgm_weighted n5 n7 (1 / 500) (2 / 100) (1 / 20000) (by norm_num) (by norm_num)
  have h1 : (1 / 10000 : ℝ) *
      (n0 ^ 2 + nd ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 + n5 ^ 2 + n6 ^ 2 + n7 ^ 2) ≤
      (39 / 10) * n0 ^ 2 + (1 / 10) * nd ^ 2 + 40 * n2 ^ 2 + 40 * n3 ^ 2 +
        20 * n4 ^ 2 + 20 * n5 ^ 2 + 20 * n6 ^ 2 + (1 / 1000) * n7 ^ 2 -
        ((18 / 10) * n0 ^ 2 + (35 / 1000) * nd ^ 2) -
        (1 / 50) * n0 ^ 2 -
        ((1 / 100) * n0 ^ 2 + (1 / 100) * nd ^ 2) -
        ((1 / 1000) * n0 ^ 2 + (1 / 1000) * nd ^ 2) -
        (1 / 500) * nd ^ 2 -
        ((32 / 100) * n0 ^ 2 + 20 * n2 ^ 2) -
        ((125 / 10000) * nd ^ 2 + 5 * n2 ^ 2) -
        ((4 / 10) * n0 ^ 2 + 10 * n2 ^ 2) -
        ((32 / 100) * n0 ^ 2 + 20 * n3 ^ 2) -
        ((125 / 10000) * nd ^ 2 + 5 * n3 ^ 2) -
        ((4 / 100) * n0 ^ 2 + 1 * n3 ^ 2) -
        ((1 / 10) * n0 ^ 2 + 10 * n4 ^ 2) -
        ((5 / 1000) * nd ^ 2 + 2 * n4 ^ 2) -
        ((1 / 10) * n0 ^ 2 + 10 * n5 ^ 2) -
        ((5 / 1000) * nd ^ 2 + 2 * n5 ^ 2) -
        ((1 / 100) * n0 ^ 2 + 4 * n6 ^ 2) -
        ((1 / 100) * nd ^ 2 + 4 * n6 ^ 2) -
        ((5 / 100) * n0 ^ 2 + (1 / 8000) * n7 ^ 2) -
        ((1 / 1000) * n0 ^ 2 + (1 / 10000000) * n7 ^ 2) -
        ((1 / 1000) * nd ^ 2 + (1 / 10000000) * n7 ^ 2) -
        ((1 / 10) * n2 ^ 2 + (1 / 16000) * n7 ^ 2) -
        ((1 / 10) * n3 ^ 2 + (1 / 16000) * n7 ^ 2) -
        ((2 / 100) * n4 ^ 2 + (1 / 20000) * n7 ^ 2) -
        ((2 / 100) * n5 ^ 2 + (1 / 20000) * n7 ^ 2) := by
    linarith [sq_nonneg n0, sq_nonneg nd, sq_nonneg n2, sq_nonneg n3, sq_nonneg n4,
      sq_nonneg n5, sq_nonneg n6, sq_nonneg n7]
  have h2 : (39 / 10) * n0 ^ 2 + (1 / 10) * nd ^ 2 + 40 * n2 ^ 2 + 40 * n3 ^ 2 +
      20 * n4 ^ 2 + 20 * n5 ^ 2 + 20 * n6 ^ 2 + (1 / 1000) * n7 ^ 2 -
      ((18 / 10) * n0 ^ 2 + (35 / 1000) * nd ^ 2) -
      (1 / 50) * n0 ^ 2 -
      ((1 / 100) * n0 ^ 2 + (1 / 100) * nd ^ 2) -
      ((1 / 1000) * n0 ^ 2 + (1 / 1000) * nd ^ 2) -
      (1 / 500) * nd ^ 2 -
      ((32 / 100) * n0 ^ 2 + 20 * n2 ^ 2) -
      ((125 / 10000) * nd ^ 2 + 5 * n2 ^ 2) -
      ((4 / 10) * n0 ^ 2 + 10 * n2 ^ 2) -
      ((32 / 100) * n0 ^ 2 + 20 * n3 ^ 2) -
      ((125 / 10000) * nd ^ 2 + 5 * n3 ^ 2) -
      ((4 / 100) * n0 ^ 2 + 1 * n3 ^ 2) -
      ((1 / 10) * n0 ^ 2 + 10 * n4 ^ 2) -
      ((5 / 1000) * nd ^ 2 + 2 * n4 ^ 2) -
      ((1 / 10) * n0 ^ 2 + 10 * n5 ^ 2) -
      ((5 / 1000) * nd ^ 2 + 2 * n5 ^ 2) -
      ((1 / 100) * n0 ^ 2 + 4 * n6 ^ 2) -
      ((1 / 100) * nd ^ 2 + 4 * n6 ^ 2) -
      ((5 / 100) * n0 ^ 2 + (1 / 8000) * n7 ^ 2) -
      ((1 / 1000) * n0 ^ 2 + (1 / 10000000) * n7 ^ 2) -
      ((1 / 1000) * nd ^ 2 + (1 / 10000000) * n7 ^ 2) -
      ((1 / 10) * n2 ^ 2 + (1 / 16000) * n7 ^ 2) -
      ((1 / 10) * n3 ^ 2 + (1 / 16000) * n7 ^ 2) -
      ((2 / 100) * n4 ^ 2 + (1 / 20000) * n7 ^ 2) -
      ((2 / 100) * n5 ^ 2 + (1 / 20000) * n7 ^ 2) ≤
      (39 / 10) * n0 ^ 2 + (1 / 10) * nd ^ 2 + 40 * n2 ^ 2 + 40 * n3 ^ 2 +
        20 * n4 ^ 2 + 20 * n5 ^ 2 + 20 * n6 ^ 2 + (1 / 1000) * n7 ^ 2 -
        cad - c1 + c2 - cl1 + cl2 - c3 - cd2 - c4 - c5 - cd3 - c6 - c7 - cd4 - c8 - cd5 +
        c9 - c10 - c11 - c12 + c13 - c14 - c15 - c16 - c17 := by
    have hcad' := (abs_le.mp hcad).2
    have hc1' := (abs_le.mp hc1).2
    have hc2' := (abs_le.mp hc2).1
    have hcl1' := (abs_le.mp hcl1).2
    have hcl2' := (abs_le.mp hcl2).1
    have hc3' := (abs_le.mp hc3).2
    have hcd2' := (abs_le.mp hcd2).2
    have hc4' := (abs_le.mp hc4).2
    have hc5' := (abs_le.mp hc5).2
    have hcd3' := (abs_le.mp hcd3).2
    have hc6' := (abs_le.mp hc6).2
    have hc7' := (abs_le.mp hc7).2
    have hcd4' := (abs_le.mp hcd4).2
    have hc8' := (abs_le.mp hc8).2
    have hcd5' := (abs_le.mp hcd5).2
    have hc9' := (abs_le.mp hc9).1
    have hc10' := (abs_le.mp hc10).2
    have hc11' := (abs_le.mp hc11).2
    have hc12' := (abs_le.mp hc12).2
    have hc13' := (abs_le.mp hc13).1
    have hc14' := (abs_le.mp hc14).2
    have hc15' := (abs_le.mp hc15).2
    have hc16' := (abs_le.mp hc16).2
    have hc17' := (abs_le.mp hc17).2
    linarith
  linarith

private lemma norm_sub_sq_le_two_sum {ι : Type*} [Fintype ι] (v0 v1 : ι → ℝ) :
    ‖toLp 2 v1‖ ^ 2 ≤ 2 * (‖toLp 2 v0‖ ^ 2 + ‖toLp 2 (v0 - v1)‖ ^ 2) := by
  have heq : toLp 2 v1 = toLp 2 v0 - toLp 2 (v0 - v1) := by
    ext i; simp
  have hle : ‖toLp 2 v1‖ ≤ ‖toLp 2 v0‖ + ‖toLp 2 (v0 - v1)‖ := by
    rw [heq]; exact norm_sub_le _ _
  have hsq : ‖toLp 2 v1‖ ^ 2 ≤ (‖toLp 2 v0‖ + ‖toLp 2 (v0 - v1)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [sq_nonneg (‖toLp 2 v0‖ - ‖toLp 2 (v0 - v1)‖)]

/-- Dimension-independent joint LMI feasibility criterion: for any finite `(ι, μ)`, if
`2 (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x)`, `‖A‖, ‖B‖ ≤ 5 / 2`, `‖C‖ ≤ 1 / 10`, and
`‖K * CStar‖, ‖L * CStar‖ ≤ 1 / 100`, then both `(-lmiCombined1 ...).PosDef` and
`(-lmiCombined2 ...).PosDef` hold simultaneously for `ζ = 1, u = 20, P₁ = 1, P₂ = 10⁻³ • 1,
P₃ = 10⁻¹ • 1, N = 0, ν = 1 / 10, μd = 20, μw = 20, Tmax = 1`. -/
theorem joint_lmiCombined_posDef {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    {A B C : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ} {K L : Matrix ι μ ℝ}
    (hA_diss : ∀ x : ι → ℝ, 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-A) *ᵥ x))
    (hAnorm : ‖A‖ ≤ 5 / 2) (hBnorm : ‖B‖ ≤ 5 / 2) (hCnorm : ‖C‖ ≤ 1 / 10)
    (hKCnorm : ‖K * CStar‖ ≤ 1 / 100) (hLCnorm : ‖L * CStar‖ ≤ 1 / 100) :
    let ζ : ι → ℝ := fun _ ↦ 1
    let u : ι → ℝ := fun _ ↦ 20
    let P1 : Matrix ι ι ℝ := 1
    let P2 : Matrix ι ι ℝ := (1 / 1000 : ℝ) • 1
    let P3 : Matrix ι ι ℝ := (1 / 10 : ℝ) • 1
    let N : Fin 6 → Matrix ι ι ℝ := fun _ ↦ 0
    (-lmiCombined1 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
        (1 / 10) 20 20 1).PosDef ∧
    (-lmiCombined2 A B C (diagonal ζ) P1 P2 P3 (diagonal u) CStar K L N
        (1 / 10) 20 20 1).PosDef := by
  intro ζ u P1 P2 P3 N
  dsimp only [ζ, u, P1, P2, P3, N]
  have h1_herm := neg_lmiCombined1_isHermitian A B C CStar K L
  have h2_herm := neg_lmiCombined2_isHermitian A B C CStar K L
  have hnorm_sum_pos {k : ℕ} (v : Fin k → ι → ℝ) (hx : ∃ a : Fin k, v a ≠ 0) :
      0 < ∑ a : Fin k, ‖toLp 2 (v a)‖ ^ 2 := by
    obtain ⟨a₀, ha₀⟩ := hx
    have hpos : 0 < ‖toLp 2 (v a₀)‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
      intro h0
      exact ha₀ (congrArg ofLp h0)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun a ↦ ‖toLp 2 (v a)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ a₀))
  refine ⟨PosDef.of_dotProduct_mulVec_pos h1_herm fun x hx ↦ ?_,
    PosDef.of_dotProduct_mulVec_pos h2_herm fun x hx ↦ ?_⟩
  · have hnz : ∃ a : Fin 9, blk x a ≠ 0 := by
      by_contra h
      push Not at h
      apply hx; ext ⟨a, i⟩; exact congr_fun (h a) i
    have hpos_v : 0 < ∑ a : Fin 9, ‖toLp 2 (blk x a)‖ ^ 2 := hnorm_sum_pos (blk x) hnz
    have hpos_all : 0 < ‖toLp 2 (blk x 0)‖ ^ 2 + ‖toLp 2 (blk x 0 - blk x 1)‖ ^ 2 +
        ‖toLp 2 (blk x 2)‖ ^ 2 + ‖toLp 2 (blk x 3)‖ ^ 2 + ‖toLp 2 (blk x 4)‖ ^ 2 +
        ‖toLp 2 (blk x 5)‖ ^ 2 + ‖toLp 2 (blk x 6)‖ ^ 2 + ‖toLp 2 (blk x 7)‖ ^ 2 +
        ‖toLp 2 (blk x 8)‖ ^ 2 := by
      rw [fin9_sum] at hpos_v
      have hv1_le := norm_sub_sq_le_two_sum (blk x 0) (blk x 1)
      linarith [sq_nonneg ‖toLp 2 (blk x 0 - blk x 1)‖, sq_nonneg ‖toLp 2 (blk x 2)‖,
        sq_nonneg ‖toLp 2 (blk x 3)‖, sq_nonneg ‖toLp 2 (blk x 4)‖,
        sq_nonneg ‖toLp 2 (blk x 5)‖, sq_nonneg ‖toLp 2 (blk x 6)‖,
        sq_nonneg ‖toLp 2 (blk x 7)‖, sq_nonneg ‖toLp 2 (blk x 8)‖]
    have hquad := neg_lmiCombined1_quadForm A B C CStar K L x
    have hv01 := v01_delta_identity (blk x 0) (blk x 1)
    have hAd := hA_diss (blk x 0)
    have hdiag : (39 / 10) * ‖toLp 2 (blk x 0)‖ ^ 2 +
          (1 / 10) * ‖toLp 2 (blk x 0 - blk x 1)‖ ^ 2 ≤
        2 * (blk x 0 ⬝ᵥ ((-A) *ᵥ blk x 0)) - (1 / 5) * (blk x 0 ⬝ᵥ blk x 1) +
          (1 / 10) * (blk x 1 ⬝ᵥ blk x 1) := by
      linarith [hAd, hv01]
    have hq_le :
        (39 / 10) * ‖toLp 2 (blk x 0)‖ ^ 2 + (1 / 10) * ‖toLp 2 (blk x 0 - blk x 1)‖ ^ 2 +
          40 * ‖toLp 2 (blk x 2)‖ ^ 2 + 40 * ‖toLp 2 (blk x 3)‖ ^ 2 +
          20 * ‖toLp 2 (blk x 4)‖ ^ 2 + 20 * ‖toLp 2 (blk x 5)‖ ^ 2 +
          20 * ‖toLp 2 (blk x 6)‖ ^ 2 + (1 / 1000) * ‖toLp 2 (blk x 7)‖ ^ 2 +
          (1 / 1000) * ‖toLp 2 (blk x 8)‖ ^ 2 -
          2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
          2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
          2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 2)) - 40 * (blk x 2 ⬝ᵥ (C *ᵥ blk x 0)) -
          2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 3)) - 40 * (blk x 3 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
          2 * (blk x 0 ⬝ᵥ blk x 4) - 2 * (blk x 0 ⬝ᵥ blk x 5) +
          40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
          40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ (blk x 0 - blk x 1))) -
          (1 / 500) * (blk x 7 ⬝ᵥ (A *ᵥ blk x 0)) -
          (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
          (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
          (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 2)) - (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 3)) -
          (1 / 500) * (blk x 4 ⬝ᵥ blk x 7) - (1 / 500) * (blk x 5 ⬝ᵥ blk x 7) ≤
        x ⬝ᵥ ((-lmiCombined1 A B C (diagonal (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1)
          ((1 / 10 : ℝ) • 1) (diagonal (fun _ ↦ 20)) CStar K L (fun _ ↦ 0)
          (1 / 10) 20 20 1) *ᵥ x) := by
      rw [hquad]
      simp only [dotProduct_self_eq_norm_sq]
      linarith [hdiag, dotProduct_self_eq_norm_sq (blk x 1)]
    have hc1 := abs_const_dotProduct_mulVec_sq_le (by norm_num) hLCnorm
      (by norm_num : (2 : ℝ) * (1 / 100) = 1 / 50) (blk x 0)
    have hc2 := abs_const_dotProduct_mulVec_le' (by norm_num) hLCnorm
      (by norm_num : (2 : ℝ) * (1 / 100) = 2 / 100) (blk x 0) (blk x 0 - blk x 1)
    have hc3 := abs_const_dotProduct_mulVec_le' (by norm_num) hBnorm
      (by norm_num : (2 : ℝ) * (5 / 2) = 5) (blk x 0) (blk x 2)
    have hc4 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hCnorm
      (by norm_num : (40 : ℝ) * (1 / 10) = 4) (blk x 2) (blk x 0)
    have hc5 := abs_const_dotProduct_mulVec_le' (by norm_num) hBnorm
      (by norm_num : (2 : ℝ) * (5 / 2) = 5) (blk x 0) (blk x 3)
    have hc6 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hKCnorm
      (by norm_num : (40 : ℝ) * (1 / 100) = 2 / 5) (blk x 3) (blk x 0)
    have hc7 := abs_const_dotProduct_le (c := (2 : ℝ)) (by norm_num) (blk x 0) (blk x 4)
    have hc8 := abs_const_dotProduct_le (c := (2 : ℝ)) (by norm_num) (blk x 0) (blk x 5)
    have hc9 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hKCnorm
      (by norm_num : (40 : ℝ) * (1 / 100) = 2 / 5) (blk x 6) (blk x 0)
    have hc10 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hKCnorm
      (by norm_num : (40 : ℝ) * (1 / 100) = 2 / 5) (blk x 6) (blk x 0 - blk x 1)
    have hc11 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hAnorm
      (by norm_num : (1 / 500 : ℝ) * (5 / 2) = 1 / 200) (blk x 7) (blk x 0)
    have hc12 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hLCnorm
      (by norm_num : (1 / 500 : ℝ) * (1 / 100) = 1 / 50000) (blk x 7) (blk x 0)
    have hc13 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hLCnorm
      (by norm_num : (1 / 500 : ℝ) * (1 / 100) = 1 / 50000) (blk x 7) (blk x 0 - blk x 1)
    have hc14 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hBnorm
      (by norm_num : (1 / 500 : ℝ) * (5 / 2) = 1 / 200) (blk x 7) (blk x 2)
    have hc15 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hBnorm
      (by norm_num : (1 / 500 : ℝ) * (5 / 2) = 1 / 200) (blk x 7) (blk x 3)
    have hc16 := abs_const_dotProduct_le (c := (1 / 500 : ℝ)) (by norm_num) (blk x 4) (blk x 7)
    have hc17 := abs_const_dotProduct_le (c := (1 / 500 : ℝ)) (by norm_num) (blk x 5) (blk x 7)
    have hlow := lmi1_scalar_bound hq_le hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
      hc12 hc13 hc14 hc15 hc16 hc17
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos (by norm_num) hpos_all) hlow
  · have hnz : ∃ a : Fin 8, blk x a ≠ 0 := by
      by_contra h
      push Not at h
      apply hx; ext ⟨a, i⟩; exact congr_fun (h a) i
    have hpos_v : 0 < ∑ a : Fin 8, ‖toLp 2 (blk x a)‖ ^ 2 := hnorm_sum_pos (blk x) hnz
    have hpos_all : 0 < ‖toLp 2 (blk x 0)‖ ^ 2 + ‖toLp 2 (blk x 0 - blk x 1)‖ ^ 2 +
        ‖toLp 2 (blk x 2)‖ ^ 2 + ‖toLp 2 (blk x 3)‖ ^ 2 + ‖toLp 2 (blk x 4)‖ ^ 2 +
        ‖toLp 2 (blk x 5)‖ ^ 2 + ‖toLp 2 (blk x 6)‖ ^ 2 + ‖toLp 2 (blk x 7)‖ ^ 2 := by
      rw [fin8_sum] at hpos_v
      have hv1_le := norm_sub_sq_le_two_sum (blk x 0) (blk x 1)
      linarith [sq_nonneg ‖toLp 2 (blk x 0 - blk x 1)‖, sq_nonneg ‖toLp 2 (blk x 2)‖,
        sq_nonneg ‖toLp 2 (blk x 3)‖, sq_nonneg ‖toLp 2 (blk x 4)‖,
        sq_nonneg ‖toLp 2 (blk x 5)‖, sq_nonneg ‖toLp 2 (blk x 6)‖,
        sq_nonneg ‖toLp 2 (blk x 7)‖]
    have hquad := neg_lmiCombined2_quadForm A B C CStar K L x
    have hv01 := v01_delta_identity (blk x 0) (blk x 1)
    have hAd := hA_diss (blk x 0)
    have hdiag : (39 / 10) * ‖toLp 2 (blk x 0)‖ ^ 2 +
          (1 / 10) * ‖toLp 2 (blk x 0 - blk x 1)‖ ^ 2 ≤
        2 * (blk x 0 ⬝ᵥ ((-A) *ᵥ blk x 0)) - (1 / 5) * (blk x 0 ⬝ᵥ blk x 1) +
          (1 / 10) * (blk x 1 ⬝ᵥ blk x 1) := by
      linarith [hAd, hv01]
    have hq_le :
        (39 / 10) * ‖toLp 2 (blk x 0)‖ ^ 2 + (1 / 10) * ‖toLp 2 (blk x 0 - blk x 1)‖ ^ 2 +
          40 * ‖toLp 2 (blk x 2)‖ ^ 2 + 40 * ‖toLp 2 (blk x 3)‖ ^ 2 +
          20 * ‖toLp 2 (blk x 4)‖ ^ 2 + 20 * ‖toLp 2 (blk x 5)‖ ^ 2 +
          20 * ‖toLp 2 (blk x 6)‖ ^ 2 + (1 / 1000) * ‖toLp 2 (blk x 7)‖ ^ 2 -
          (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ (A *ᵥ blk x 0)) -
          2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
          2 * (blk x 0 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
          (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
          (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
          2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 2)) -
          (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ (B *ᵥ blk x 2)) -
          40 * (blk x 2 ⬝ᵥ (C *ᵥ blk x 0)) -
          2 * (blk x 0 ⬝ᵥ (B *ᵥ blk x 3)) -
          (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ (B *ᵥ blk x 3)) -
          40 * (blk x 3 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
          2 * (blk x 0 ⬝ᵥ blk x 4) - (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ blk x 4) -
          2 * (blk x 0 ⬝ᵥ blk x 5) - (1 / 5) * ((blk x 0 - blk x 1) ⬝ᵥ blk x 5) +
          40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ blk x 0)) -
          40 * (blk x 6 ⬝ᵥ ((K * CStar) *ᵥ (blk x 0 - blk x 1))) -
          (1 / 500) * (blk x 7 ⬝ᵥ (A *ᵥ blk x 0)) -
          (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ blk x 0)) +
          (1 / 500) * (blk x 7 ⬝ᵥ ((L * CStar) *ᵥ (blk x 0 - blk x 1))) -
          (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 2)) - (1 / 500) * (blk x 7 ⬝ᵥ (B *ᵥ blk x 3)) -
          (1 / 500) * (blk x 4 ⬝ᵥ blk x 7) - (1 / 500) * (blk x 5 ⬝ᵥ blk x 7) ≤
        x ⬝ᵥ ((-lmiCombined2 A B C (diagonal (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1)
          ((1 / 10 : ℝ) • 1) (diagonal (fun _ ↦ 20)) CStar K L (fun _ ↦ 0)
          (1 / 10) 20 20 1) *ᵥ x) := by
      rw [hquad]
      simp only [dotProduct_self_eq_norm_sq]
      linarith [hdiag, dotProduct_self_eq_norm_sq (blk x 1)]
    have hc1 := abs_const_dotProduct_mulVec_sq_le (by norm_num) hLCnorm
      (by norm_num : (2 : ℝ) * (1 / 100) = 1 / 50) (blk x 0)
    have hc2 := abs_const_dotProduct_mulVec_le' (by norm_num) hLCnorm
      (by norm_num : (2 : ℝ) * (1 / 100) = 1 / 50) (blk x 0) (blk x 0 - blk x 1)
    have hcl1 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hLCnorm
      (by norm_num : (1 / 5 : ℝ) * (1 / 100) = 1 / 500) (blk x 0 - blk x 1) (blk x 0)
    have hcl2 := abs_const_dotProduct_mulVec_sq_le (by norm_num) hLCnorm
      (by norm_num : (1 / 5 : ℝ) * (1 / 100) = 1 / 500) (blk x 0 - blk x 1)
    have hcad := abs_const_dotProduct_mulVec_swap_le (by norm_num) hAnorm
      (by norm_num : (1 / 5 : ℝ) * (5 / 2) = 1 / 2) (blk x 0 - blk x 1) (blk x 0)
    have hc3 := abs_const_dotProduct_mulVec_le' (by norm_num) hBnorm
      (by norm_num : (2 : ℝ) * (5 / 2) = 5) (blk x 0) (blk x 2)
    have hcd2 := abs_const_dotProduct_mulVec_le' (by norm_num) hBnorm
      (by norm_num : (1 / 5 : ℝ) * (5 / 2) = 1 / 2) (blk x 0 - blk x 1) (blk x 2)
    have hc4 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hCnorm
      (by norm_num : (40 : ℝ) * (1 / 10) = 4) (blk x 2) (blk x 0)
    have hc5 := abs_const_dotProduct_mulVec_le' (by norm_num) hBnorm
      (by norm_num : (2 : ℝ) * (5 / 2) = 5) (blk x 0) (blk x 3)
    have hcd3 := abs_const_dotProduct_mulVec_le' (by norm_num) hBnorm
      (by norm_num : (1 / 5 : ℝ) * (5 / 2) = 1 / 2) (blk x 0 - blk x 1) (blk x 3)
    have hc6 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hKCnorm
      (by norm_num : (40 : ℝ) * (1 / 100) = 2 / 5) (blk x 3) (blk x 0)
    have hc7 := abs_const_dotProduct_le (c := (2 : ℝ)) (by norm_num) (blk x 0) (blk x 4)
    have hcd4 := abs_const_dotProduct_le (c := (1 / 5 : ℝ)) (by norm_num)
      (blk x 0 - blk x 1) (blk x 4)
    have hc8 := abs_const_dotProduct_le (c := (2 : ℝ)) (by norm_num) (blk x 0) (blk x 5)
    have hcd5 := abs_const_dotProduct_le (c := (1 / 5 : ℝ)) (by norm_num)
      (blk x 0 - blk x 1) (blk x 5)
    have hc9 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hKCnorm
      (by norm_num : (40 : ℝ) * (1 / 100) = 2 / 5) (blk x 6) (blk x 0)
    have hc10 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hKCnorm
      (by norm_num : (40 : ℝ) * (1 / 100) = 2 / 5) (blk x 6) (blk x 0 - blk x 1)
    have hc11 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hAnorm
      (by norm_num : (1 / 500 : ℝ) * (5 / 2) = 1 / 200) (blk x 7) (blk x 0)
    have hc12 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hLCnorm
      (by norm_num : (1 / 500 : ℝ) * (1 / 100) = 1 / 50000) (blk x 7) (blk x 0)
    have hc13 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hLCnorm
      (by norm_num : (1 / 500 : ℝ) * (1 / 100) = 1 / 50000) (blk x 7) (blk x 0 - blk x 1)
    have hc14 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hBnorm
      (by norm_num : (1 / 500 : ℝ) * (5 / 2) = 1 / 200) (blk x 7) (blk x 2)
    have hc15 := abs_const_dotProduct_mulVec_swap_le (by norm_num) hBnorm
      (by norm_num : (1 / 500 : ℝ) * (5 / 2) = 1 / 200) (blk x 7) (blk x 3)
    have hc16 := abs_const_dotProduct_le (c := (1 / 500 : ℝ)) (by norm_num) (blk x 4) (blk x 7)
    have hc17 := abs_const_dotProduct_le (c := (1 / 500 : ℝ)) (by norm_num) (blk x 5) (blk x 7)
    have hlow := lmi2_scalar_bound hq_le hc1 hc2 hcl1 hcl2 hcad hc3 hcd2 hc4 hc5 hcd3 hc6
      hc7 hcd4 hc8 hcd5 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos (by norm_num) hpos_all) hlow

end JointLmiCriterion

section ConcreteWitness

/-- Inverter parameters `a_{g} = (2, 5/2, 2)` for the concrete `Nc = 3, Na = 1` witness. -/
@[expose] noncomputable def witnessAg : Fin 3 → ℝ := ![2, 5 / 2, 2]

/-- Line reactances `X = (1/300, 1/300, 1/300)` for the concrete `Nc = 3, Na = 1` witness. -/
@[expose] noncomputable def witnessX : Fin 3 → ℝ := ![1 / 300, 1 / 300, 1 / 300]

/-- Drop reactances `X' = (1/200, 1/200, 1/200)` for the concrete `Nc = 3, Na = 1` witness. -/
@[expose] noncomputable def witnessXp : Fin 3 → ℝ := ![1 / 200, 1 / 200, 1 / 200]

/-- DistFlow plant state matrix `A` on `Fin 3` for the concrete witness. -/
@[expose] noncomputable def witnessA : Matrix (Fin 3) (Fin 3) ℝ := distFlowAMatrix witnessAg

/-- DistFlow plant input matrix `B` on `Fin 3` for the concrete witness. -/
@[expose] noncomputable def witnessB : Matrix (Fin 3) (Fin 3) ℝ := distFlowBMatrix witnessAg

/-- DistFlow plant output matrix `C` on `Fin 3` for the concrete witness. -/
@[expose] noncomputable def witnessC : Matrix (Fin 3) (Fin 3) ℝ :=
  distFlowCMatrix witnessX witnessXp

/-- Nonzero sensor-injection gains `K^o` (`+0.1` on monitored sensors). -/
@[expose] noncomputable def witnessK (o : ObserverIdx 3 1) :
    Matrix (Fin 3) (observerSensorIdx o) ℝ :=
  Matrix.of fun i s ↦ if i = s.1 then 1 / 10 else 0

/-- Nonzero output-injection gains `L^o` (`-0.1` on monitored sensors). -/
@[expose] noncomputable def witnessL (o : ObserverIdx 3 1) :
    Matrix (Fin 3) (observerSensorIdx o) ℝ :=
  Matrix.of fun i s ↦ if i = s.1 then -(1 / 10) else 0

/-- Saturated dead-zone droop nonlinearity on `Fin 3` with `q̄ = 1`, `w_min = -2`, `w_max = 2`. -/
@[expose] noncomputable def witnessDroopPhi : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  droopNonlinearity (fun _ ↦ 1) (fun _ ↦ -2) 0 0 (fun _ ↦ 2)

lemma witnessDroopPhi_sector_one :
    IsIncrementalSectorBounded witnessDroopPhi (fun _ ↦ 1) := by
  rw [witnessDroopPhi, droopNonlinearity_sector_one_iff]
  · intro i; simp
  · intro _; norm_num
  · intro _; norm_num
  · intro _; exact le_rfl
  · intro _; norm_num

lemma witnessC_ne_zero : witnessC ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [witnessC, distFlowCMatrix_apply, witnessX, witnessXp, Matrix.zero_apply,
    Finset.sum_filter, Fin.sum_univ_three] at h00
  norm_num at h00

private lemma witnessC_entry_abs_le (i j : Fin 3) : |witnessC i j| ≤ 3 / 100 := by
  rw [witnessC, distFlowCMatrix_apply]
  have hsum : (Finset.univ.filter fun k : Fin 3 ↦ k.1 ≤ min i.1 j.1).sum witnessX ≤ 1 / 100 := by
    calc (Finset.univ.filter fun k : Fin 3 ↦ k.1 ≤ min i.1 j.1).sum witnessX
        ≤ (Finset.univ : Finset (Fin 3)).sum witnessX := by
          refine Finset.sum_le_univ_sum_of_nonneg fun k ↦ ?_
          fin_cases k <;> norm_num [witnessX]
      _ = 1 / 100 := by norm_num [Fin.sum_univ_three, witnessX]
  have hsum_nn : 0 ≤ (Finset.univ.filter fun k : Fin 3 ↦ k.1 ≤ min i.1 j.1).sum witnessX := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    fin_cases k <;> norm_num [witnessX]
  have hxp : witnessXp i = 1 / 200 := by fin_cases i <;> norm_num [witnessXp]
  split_ifs <;> rw [abs_of_nonpos (by linarith)] <;> linarith

lemma witnessC_opNorm_le : ‖witnessC‖ ≤ 1 / 10 := by
  have h := Matrix.l2_opNorm_le_card_mul_of_entry_le (A := witnessC) (ε := (3 / 100 : ℝ))
    (by norm_num) fun i j ↦ by simpa only [Real.norm_eq_abs] using witnessC_entry_abs_le i j
  rw [Fintype.card_fin] at h
  linarith

private lemma stackedGain_mul_stackedCStar_submatrix (G : ∀ o : ObserverIdx 3 1,
    Matrix (Fin 3) (observerSensorIdx o) ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (o : ObserverIdx 3 1) :
    (stackedGain G * stackedCStar C).submatrix (Prod.mk o) (Prod.mk o) =
      G o * submatrixRows C (observerSensors o) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sigma,
    stackedGain_apply, stackedCStar_apply, submatrixRows_apply]
  rw [Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [ho'.symm]
  · intro h; exact (h (Finset.mem_univ o)).elim

private lemma stackedGain_mul_stackedCStar_blockDiag (G : ∀ o : ObserverIdx 3 1,
    Matrix (Fin 3) (observerSensorIdx o) ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ o₁ o₂ : ObserverIdx 3 1, o₁ ≠ o₂ → ∀ i j : Fin 3,
      (stackedGain G * stackedCStar (Na := 1) C) (o₁, i) (o₂, j) = 0 := by
  intro o₁ o₂ hne i j
  simp only [Matrix.mul_apply, Fintype.sum_sigma, stackedGain_apply, stackedCStar_apply]
  refine Finset.sum_eq_zero fun o' _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases ho1 : o' = o₁
  · subst ho1; simp [hne]
  · simp [Ne.symm ho1]

/-- Joint feasibility of both `lmiCombined1` and `lmiCombined2` for the concrete `Nc = 3, Na = 1`
radial DistFlow system. -/
theorem witness_joint_lmi_posDef :
    (-lmiCombined1 (stackedMat witnessA) (stackedMat witnessB) (stackedMat witnessC)
      (stackedEBar (ObserverIdx 3 1) (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1) ((1 / 10 : ℝ) • 1)
      (diagonal (fun _ ↦ 20)) (stackedCStar witnessC) (stackedGain witnessK)
      (stackedGain witnessL) (fun _ ↦ 0) (1 / 10) 20 20 1).PosDef ∧
    (-lmiCombined2 (stackedMat witnessA) (stackedMat witnessB) (stackedMat witnessC)
      (stackedEBar (ObserverIdx 3 1) (fun _ ↦ 1)) 1 ((1 / 1000 : ℝ) • 1) ((1 / 10 : ℝ) • 1)
      (diagonal (fun _ ↦ 20)) (stackedCStar witnessC) (stackedGain witnessK)
      (stackedGain witnessL) (fun _ ↦ 0) (1 / 10) 20 20 1).PosDef := by
  have hA_diss : ∀ x : ObserverIdx 3 1 × Fin 3 → ℝ,
      2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-stackedMat witnessA) *ᵥ x) := by
    intro x
    rw [Matrix.neg_mulVec, dotProduct_neg]
    simp only [dotProduct, Matrix.mulVec, stackedMat_apply, witnessA, distFlowAMatrix_def,
      Matrix.diagonal_apply, Fintype.sum_prod_type, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun o _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Pi.neg_apply]
        have hag : 2 ≤ witnessAg i := by fin_cases i <;> norm_num [witnessAg]
        nlinarith [sq_nonneg (x (o, i))]
      · intro j _ hij; simp [hij.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro o' _ ho'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [ho'.symm]
    · intro h; exact (h (Finset.mem_univ o)).elim
  have hAnorm : ‖stackedMat (Ω := ObserverIdx 3 1) witnessA‖ ≤ 5 / 2 := by
    refine l2_opNorm_le_of_blockDiag _ (by norm_num) (stackedMat_blockDiag _) fun o ↦ ?_
    rw [stackedMat_submatrix, witnessA, distFlowAMatrix_def, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i <;> norm_num [witnessAg]
  have hBnorm : ‖stackedMat (Ω := ObserverIdx 3 1) witnessB‖ ≤ 5 / 2 := by
    refine l2_opNorm_le_of_blockDiag _ (by norm_num) (stackedMat_blockDiag _) fun o ↦ ?_
    rw [stackedMat_submatrix, witnessB, distFlowBMatrix_def, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i <;> norm_num [witnessAg]
  have hCnorm : ‖stackedMat (Ω := ObserverIdx 3 1) witnessC‖ ≤ 1 / 10 := by
    refine l2_opNorm_le_of_blockDiag _ (by norm_num) (stackedMat_blockDiag _) fun o ↦ ?_
    rw [stackedMat_submatrix]
    exact witnessC_opNorm_le
  have hKCnorm : ‖stackedGain witnessK * stackedCStar (Na := 1) witnessC‖ ≤ 1 / 100 := by
    refine l2_opNorm_le_of_blockDiag _ (by norm_num)
      (stackedGain_mul_stackedCStar_blockDiag _ _) fun o ↦ ?_
    rw [stackedGain_mul_stackedCStar_submatrix]
    have h := Matrix.l2_opNorm_le_card_mul_of_entry_le
      (A := witnessK o * submatrixRows witnessC (observerSensors o)) (ε := (3 / 1000 : ℝ))
      (by norm_num) fun i j ↦ ?_
    · rw [Fintype.card_fin] at h; linarith
    · rw [Matrix.mul_apply]
      have hsum : ∑ s : observerSensorIdx o,
            witnessK o i s * submatrixRows witnessC (observerSensors o) s j =
          if i ∈ observerSensors o then (1 / 10 : ℝ) * witnessC i j else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp [witnessK, submatrixRows_apply]
          · intro s _ hs
            have hne : i ≠ s.1 := fun heq ↦ hs (Subtype.ext heq.symm)
            simp [witnessK, hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hne : i ≠ s.1 := fun heq ↦ hi (heq ▸ s.2)
          simp [witnessK, hne]
      rw [hsum, Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [witnessC_entry_abs_le i j]
      · norm_num
  have hLCnorm : ‖stackedGain witnessL * stackedCStar (Na := 1) witnessC‖ ≤ 1 / 100 := by
    refine l2_opNorm_le_of_blockDiag _ (by norm_num)
      (stackedGain_mul_stackedCStar_blockDiag _ _) fun o ↦ ?_
    rw [stackedGain_mul_stackedCStar_submatrix]
    have h := Matrix.l2_opNorm_le_card_mul_of_entry_le
      (A := witnessL o * submatrixRows witnessC (observerSensors o)) (ε := (3 / 1000 : ℝ))
      (by norm_num) fun i j ↦ ?_
    · rw [Fintype.card_fin] at h; linarith
    · rw [Matrix.mul_apply]
      have hsum : ∑ s : observerSensorIdx o,
            witnessL o i s * submatrixRows witnessC (observerSensors o) s j =
          if i ∈ observerSensors o then -(1 / 10 : ℝ) * witnessC i j else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp [witnessL, submatrixRows_apply]
          · intro s _ hs
            have hne : i ≠ s.1 := fun heq ↦ hs (Subtype.ext heq.symm)
            simp [witnessL, hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hne : i ≠ s.1 := fun heq ↦ hi (heq ▸ s.2)
          simp [witnessL, hne]
      rw [hsum, Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
        linarith [witnessC_entry_abs_le i j]
      · norm_num
  simpa only [stackedEBar_def] using
    joint_lmiCombined_posDef hA_diss hAnorm hBnorm hCnorm hKCnorm hLCnorm

/-- Joint non-vacuity witness for Theorem 2 / DistFlow squared-voltage ISS (`Nc = 3, Na = 1`):
all LMI, sector, attack, and periodic-sampling hypotheses are simultaneously satisfied on a
concrete radial DistFlow network with nonzero `C`, nonzero gains `K, L`, nonlinear droop
controller `witnessDroopPhi`, and nonzero downstream load injections `downstreamDisturbanceO`. -/
theorem distFlow_witness_voltage_iss :
    ∃ (βv : ℝ → ℝ → ℝ) (γv : ℝ → ℝ),
      ODE.IsClassKL βv ∧ ODE.IsClassKInf γv ∧
      IsIncrementalSectorBounded witnessDroopPhi (fun _ ↦ 1) ∧
      IsBoundedSamplingSchedule (periodic8Schedule 1) (1 / 5) 1 ∧
      ∀ (R Rp : Fin 3 → ℝ) (rho qc : ℝ → Fin 3 → ℝ) (v0Sq : ℝ → ℝ)
        {d a η x : ℝ → EuclideanSpace ℝ (Fin 3)}
        {xhat : ObserverIdx 3 1 → ℝ → EuclideanSpace ℝ (Fin 3)}
        {xhat₀ : EuclideanSpace ℝ (Fin 3)},
        let o := fun r ↦ toLp 2 (downstreamDisturbanceO R witnessX Rp witnessXp (rho r) (qc r))
        let u_in := droopAuxiliaryInput 230 v0Sq o
        (∀ obs, xhat obs 0 = xhat₀) →
        IsAttackBounded 3 1 a →
        ContinuousOn u_in (Ici 0) → ContinuousOn d (Ici 0) →
        IsLurePlantTrajectory witnessA witnessB witnessC witnessDroopPhi u_in d x →
        IsMultiObserverTrajectory witnessA witnessB witnessC witnessDroopPhi witnessK witnessL
          u_in (lureOutput witnessC u_in d a η x) (periodic8Schedule 1) xhat →
        let tilde_z : ℝ → EuclideanSpace ℝ (ObserverIdx 3 1 × Fin 3) :=
          fun r ↦ stackVec (fun obs ↦ x r - xhat obs r)
        let δ : ℝ → EuclideanSpace ℝ (ObserverIdx 3 1 × Fin 3) :=
          fun r ↦ tilde_z r - tilde_z (sampleTime (periodic8Schedule 1) r)
        ∀ s : ℝ, 0 ≤ s →
          ‖distFlowVoltageSq witnessC v0Sq o x s -
              distFlowVoltageSq witnessC v0Sq o (selectedEstimate (by omega) xhat) s‖ ≤
            max (βv ‖x 0 - selectedEstimate (by omega) xhat 0‖ s)
              (γv (disturbanceSupNorm δ d (fun r ↦ η (sampleTime (periodic8Schedule 1) r)) s)) := by
  have hlmi := witness_joint_lmi_posDef
  have hP1 : (1 : Matrix (ObserverIdx 3 1 × Fin 3) (ObserverIdx 3 1 × Fin 3) ℝ).PosDef :=
    Matrix.PosDef.one
  have hP2 : ((1 / 1000 : ℝ) •
      (1 : Matrix (ObserverIdx 3 1 × Fin 3) (ObserverIdx 3 1 × Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hP3 : ((1 / 10 : ℝ) •
      (1 : Matrix (ObserverIdx 3 1 × Fin 3) (ObserverIdx 3 1 × Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  obtain ⟨βv, γv, hβv, hγv, hiss⟩ :=
    distFlowVoltageSq_estimate_iss (by omega : 2 * 1 < 3) witnessC_ne_zero
      (Tmax := 1) (ν := 1 / 10) (μd := 20) (μw := 20)
      one_pos (by norm_num) (by norm_num) (by norm_num)
      hP1 hP2 hP3 (fun _ ↦ 0) (fun _ ↦ by norm_num) (fun _ ↦ one_pos) hlmi.1 hlmi.2
  have hsched : IsBoundedSamplingSchedule (periodic8Schedule 1) (1 / 5) 1 := by
    simpa only [one_div] using isBoundedSamplingSchedule_periodic8 one_pos
  refine ⟨βv, γv, hβv, hγv, witnessDroopPhi_sector_one, hsched, ?_⟩
  intro R Rp rho qc v0Sq d a η x xhat xhat₀ o u_in hinit ha hu_cont hd_cont hx_traj hxhat_traj
    tilde_z δ s hs_nn
  exact hiss witnessDroopPhi_sector_one hsched v0Sq o hinit ha hu_cont hd_cont hx_traj
    hxhat_traj s hs_nn

/-- Section 5 Table 1 (`Nc = 5`) integration witness: confirms that the Table 1 radial line and
inverter parameters (`lvTableR`, `lvTableX`, `lvTableRp`, `lvTableXp`, `lvTablePg`, `lvTablePc`,
`lvTableQc`, `lvTableSBar`, `lvTableQBar`), periodic schedule (`periodic8Schedule 1`), and droop
controller form an `IsIncrementalSectorBounded` (`ζ = 1`) Lur'e plant trajectory via
`distFlow_droop_isLurePlantTrajectory` whenever `q_g` satisfies the droop ODE. -/
theorem distFlow_table1_system_ready (ag : Fin 5 → ℝ) (v0Sq : ℝ → ℝ)
    (qg : ℝ → EuclideanSpace ℝ (Fin 5)) (hcont : ContinuousOn qg (Ici 0))
    (hdyn : ∀ r : ℝ, 0 ≤ r →
      let o := toLp 2 (downstreamDisturbanceO lvTableR lvTableX lvTableRp lvTableXp
        lvTablePc lvTableQc)
      HasDerivWithinAt qg
        (toLp 2 fun i ↦ -ag i * qg r i +
          ag i * droopNonlinearity lvTableQBar lvDroopWMin 0 0 lvDroopWMax
            (toLp 2 fun j ↦
              230 ^ 2 - distFlowVoltageSq (distFlowCMatrix lvTableX lvTableXp)
                v0Sq (fun _ ↦ o) qg r j) i)
        (Ici r) r) :
    let o := fun _ : ℝ ↦
      toLp 2 (downstreamDisturbanceO lvTableR lvTableX lvTableRp lvTableXp lvTablePc lvTableQc)
    IsIncrementalSectorBounded (droopNonlinearity lvTableQBar lvDroopWMin 0 0 lvDroopWMax)
        (fun _ ↦ 1) ∧
      IsBoundedSamplingSchedule (periodic8Schedule 1) (1 / 5) 1 ∧
      IsLurePlantTrajectory (distFlowAMatrix ag) (distFlowBMatrix ag)
        (distFlowCMatrix lvTableX lvTableXp)
        (droopNonlinearity lvTableQBar lvDroopWMin 0 0 lvDroopWMax)
        (droopAuxiliaryInput 230 v0Sq o) (fun _ ↦ 0) qg := by
  intro o
  have hsched : IsBoundedSamplingSchedule (periodic8Schedule 1) (1 / 5) 1 := by
    simpa only [one_div] using isBoundedSamplingSchedule_periodic8 one_pos
  exact ⟨lvTable_droop_sector_one, hsched,
    (distFlow_droop_isLurePlantTrajectory ag (distFlowCMatrix lvTableX lvTableXp)
      (droopNonlinearity lvTableQBar lvDroopWMin 0 0 lvDroopWMax) 230 v0Sq o qg
      hcont hdyn).2⟩

end ConcreteWitness

end Papers.arxiv_2604_23217
