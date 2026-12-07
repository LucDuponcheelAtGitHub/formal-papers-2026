module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Ghaemi-Dizicheh, Shahram Dehdashti,
   Janis Nötzel, "Transport in spinful non-Hermitian gauge lattices", arXiv:2610.40317 (v2),
   https://arxiv.org/abs/2610.40317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2610_40317.SpinfulAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Spinful Constant-Basis Factorization and Transfer Matrices

This module formalizes the constant-basis two-site supercell factorization and one-site/two-site
transfer matrices from Section III of Ghaemi-Dizicheh, Dehdashti, and Nötzel, *Transport in
spinful non-Hermitian gauge lattices* (`arXiv:2610.40317v2`), using standard Lean axioms.

## Main definitions and results

* `hopL`, `hopR`: directed spinful hopping matrices `t₁ T_μ(θ)` and `t₂ T_ν(φ)`, with determinants
  `det_hopL`, `det_hopR`, invertibility `isUnit_hopL`, and inverse `hopL_inv`.
* `basisV₀`, `basisV₀_def`, `basisW₀`, `basisW₀_def`: constant orthonormal active-channel bases
  `V₀ = (0₂, I₂)ᵀ` and `W₀ = (I₂, 0₂)ᵀ`, with orthonormality and completeness
  `basisV₀_proj_add_basisW₀_proj`.
* `spinfulJL`, `spinfulJR`, `spinfulK`: supercell hopping and intracell matrices with exact
  constant-basis factorizations `spinfulJL_eq_factorization` and `spinfulJR_eq_factorization`,
  and projected blocks `spinfulK_vv`, `spinfulK_ww`, `spinfulK_wv`, `spinfulK_vw`, `spinfulG_vv`,
  `spinfulG_ww`.
* `oneSiteTransfer`, `spinfulSupercellTransfer`: exact one-site and two-site reduced transfer
  matrices, block expansion `spinfulSupercellTransfer_blocks`, factorization
  `spinfulSupercellTransfer_eq_oneSiteTransfer_mul`, determinants `det_oneSiteTransfer` and
  `det_spinfulSupercellTransfer`, and tight-binding recursion equivalences
  `oneSiteTransfer_mulVec_iff` and `spinfulSupercellTransfer_mulVec_iff`.
-/

public section

namespace Papers.arxiv_2610_40317

open Matrix Complex

/-! ### Hopping matrices and constant active bases -/

/-- Left-directed hopping matrix `t₁ T_μ(θ)`. -/
noncomputable def hopL (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  t₁ • gaugeMatrix μ θ

/-- Definitional equation for `hopL`. -/
theorem hopL_def :
    hopL = fun (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) => t₁ • gaugeMatrix μ θ := by
  unfold hopL; rfl

/-- Unfolding lemma for `hopL`. -/
theorem hopL_eq (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) : hopL t₁ μ θ = t₁ • gaugeMatrix μ θ := by
  unfold hopL; rfl

/-- Right-directed hopping matrix `t₂ T_ν(φ)`. -/
noncomputable def hopR (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  t₂ • gaugeMatrix ν φ

/-- Definitional equation for `hopR`. -/
theorem hopR_def :
    hopR = fun (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) => t₂ • gaugeMatrix ν φ := by
  unfold hopR; rfl

/-- Unfolding lemma for `hopR`. -/
theorem hopR_eq (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) : hopR t₂ ν φ = t₂ • gaugeMatrix ν φ := by
  unfold hopR; rfl

@[simp]
theorem det_hopL (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) : (hopL t₁ μ θ).det = t₁ ^ 2 := by
  simp [hopL_eq]

@[simp]
theorem det_hopR (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) : (hopR t₂ ν φ).det = t₂ ^ 2 := by
  simp [hopR_eq]

/-- Invertibility of `hopL t₁ μ θ` when `t₁ ≠ 0`. -/
theorem isUnit_hopL {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ : ℂ) : IsUnit (hopL t₁ μ θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_hopL]
  exact (pow_ne_zero 2 ht₁).isUnit

/-- Invertibility of `hopR t₂ ν φ` when `t₂ ≠ 0`. -/
theorem isUnit_hopR {t₂ : ℂ} (ht₂ : t₂ ≠ 0) (ν : SpinAxis) (φ : ℂ) : IsUnit (hopR t₂ ν φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_hopR]
  exact (pow_ne_zero 2 ht₂).isUnit

/-- Explicit inverse `(t₁ T_μ(θ))⁻¹ = t₁⁻¹ T_μ(-θ)` (valid for all `t₁` under `0⁻¹ = 0`). -/
@[simp]
theorem hopL_inv (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) :
    (hopL t₁ μ θ)⁻¹ = t₁⁻¹ • gaugeMatrix μ (-θ) := by
  by_cases ht₁ : t₁ = 0
  · simp [ht₁, hopL_eq]
  · apply Matrix.inv_eq_right_inv
    rw [hopL_eq, smul_mul_smul_comm, mul_inv_cancel₀ ht₁, one_smul, ← gaugeMatrix_inv,
      Matrix.mul_nonsing_inv _ (by simp)]

/-- Constant basis matrix `V₀ = (0₂, I₂)ᵀ : ℂ^{4×2}`. -/
def basisV₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.of (Sum.elim (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Constant basis matrix `W₀ = (I₂, 0₂)ᵀ : ℂ^{4×2}`. -/
def basisW₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.of (Sum.elim (1 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional equation for `basisV₀`. -/
theorem basisV₀_def :
    basisV₀ =
      Matrix.of (Sum.elim (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold basisV₀; rfl

/-- Definitional equation for `basisW₀`. -/
theorem basisW₀_def :
    basisW₀ =
      Matrix.of (Sum.elim (1 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold basisW₀; rfl

@[simp]
theorem basisV₀_apply_inl (i j : Fin 2) : basisV₀ (Sum.inl i) j = 0 := by
  unfold basisV₀; rfl

@[simp]
theorem basisV₀_apply_inr (i j : Fin 2) :
    basisV₀ (Sum.inr i) j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  unfold basisV₀; rfl

@[simp]
theorem basisW₀_apply_inl (i j : Fin 2) :
    basisW₀ (Sum.inl i) j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  unfold basisW₀; rfl

@[simp]
theorem basisW₀_apply_inr (i j : Fin 2) : basisW₀ (Sum.inr i) j = 0 := by
  unfold basisW₀; rfl

/-- Orthonormality `V₀ᴴ V₀ = I₂`. -/
@[simp]
theorem basisV₀_conjTranspose_mul_self : basisV₀ᴴ * basisV₀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;> simp

/-- Orthonormality `W₀ᴴ W₀ = I₂`. -/
@[simp]
theorem basisW₀_conjTranspose_mul_self : basisW₀ᴴ * basisW₀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;> simp

/-- Mutual orthogonality `V₀ᴴ W₀ = 0₂`. -/
@[simp]
theorem basisV₀_conjTranspose_mul_basisW₀ : basisV₀ᴴ * basisW₀ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;> simp

/-- Mutual orthogonality `W₀ᴴ V₀ = 0₂`. -/
@[simp]
theorem basisW₀_conjTranspose_mul_basisV₀ : basisW₀ᴴ * basisV₀ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;> simp

/-- Completeness `V₀ V₀ᴴ + W₀ W₀ᴴ = I₄` of the constant active bases. -/
theorem basisV₀_proj_add_basisW₀_proj : basisV₀ * basisV₀ᴴ + basisW₀ * basisW₀ᴴ = 1 := by
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Matrix.one_apply]

/-! ### Supercell constant-basis factorization and transfer matrices -/

/-- Supercell left-hopping matrix `J_L`. -/
noncomputable def spinfulJL (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks 0 0 (hopL t₁ μ θ) 0

/-- Supercell right-hopping matrix `J_R`. -/
noncomputable def spinfulJR (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks 0 (hopR t₂ ν φ) 0 0

/-- Supercell intracell matrix `K_n` with site onsite matrices `V_{n-1}` and `V_n`. -/
noncomputable def spinfulK (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks Vprev (hopL t₁ μ θ) (hopR t₂ ν φ) Vcurr

/-- Definitional equation for `spinfulJL`. -/
theorem spinfulJL_def :
    spinfulJL = fun (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) => fromBlocks 0 0 (hopL t₁ μ θ) 0 := by
  unfold spinfulJL; rfl

/-- Unfolding lemma for `spinfulJL`. -/
theorem spinfulJL_eq (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) :
    spinfulJL t₁ μ θ = fromBlocks 0 0 (hopL t₁ μ θ) 0 := by
  unfold spinfulJL; rfl

/-- Definitional equation for `spinfulJR`. -/
theorem spinfulJR_def :
    spinfulJR = fun (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) => fromBlocks 0 (hopR t₂ ν φ) 0 0 := by
  unfold spinfulJR; rfl

/-- Unfolding lemma for `spinfulJR`. -/
theorem spinfulJR_eq (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    spinfulJR t₂ ν φ = fromBlocks 0 (hopR t₂ ν φ) 0 0 := by
  unfold spinfulJR; rfl

/-- Definitional equation for `spinfulK`. -/
theorem spinfulK_def :
    spinfulK = fun (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
      (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) =>
        fromBlocks Vprev (hopL t₁ μ θ) (hopR t₂ ν φ) Vcurr := by
  unfold spinfulK; rfl

/-- Unfolding lemma for `spinfulK`. -/
theorem spinfulK_eq (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ = fromBlocks Vprev (hopL t₁ μ θ) (hopR t₂ ν φ) Vcurr := by
  unfold spinfulK; rfl

/-- Constant-basis factorization `J_L = V₀ X_L W₀ᴴ`. -/
theorem spinfulJL_eq_factorization (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) :
    spinfulJL t₁ μ θ = basisV₀ * hopL t₁ μ θ * basisW₀ᴴ := by
  ext (i | i) (j | j)
  · simp [spinfulJL_eq, Matrix.mul_apply]
  · simp [spinfulJL_eq, Matrix.mul_apply]
  · simp only [spinfulJL_eq, fromBlocks_apply₂₁, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two, basisV₀_apply_inr, basisW₀_apply_inl, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [spinfulJL_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Constant-basis factorization `J_R = W₀ X_R V₀ᴴ`. -/
theorem spinfulJR_eq_factorization (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    spinfulJR t₂ ν φ = basisW₀ * hopR t₂ ν φ * basisV₀ᴴ := by
  ext (i | i) (j | j)
  · simp [spinfulJR_eq, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [spinfulJR_eq, fromBlocks_apply₁₂, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two, basisW₀_apply_inl, basisV₀_apply_inr, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [spinfulJR_eq, Matrix.mul_apply]
  · simp [spinfulJR_eq, Matrix.mul_apply]

private theorem basisV₀_conjTranspose_mul_fromBlocks
    (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    basisV₀ᴴ * fromBlocks A B C D * basisV₀ = D ∧
      basisV₀ᴴ * fromBlocks A B C D * basisW₀ = C := by
  constructor <;> ext i j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private theorem basisW₀_conjTranspose_mul_fromBlocks
    (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    basisW₀ᴴ * fromBlocks A B C D * basisW₀ = A ∧
      basisW₀ᴴ * fromBlocks A B C D * basisV₀ = B := by
  constructor <;> ext i j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Projected block `K_{vv} = V₀ᴴ K_n V₀ = V_n`. -/
theorem spinfulK_vv (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisV₀ᴴ * spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ * basisV₀ = Vcurr := by
  rw [spinfulK_eq]
  exact (basisV₀_conjTranspose_mul_fromBlocks _ _ _ _).1

/-- Projected block `K_{ww} = W₀ᴴ K_n W₀ = V_{n-1}`. -/
theorem spinfulK_ww (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisW₀ᴴ * spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ * basisW₀ = Vprev := by
  rw [spinfulK_eq]
  exact (basisW₀_conjTranspose_mul_fromBlocks _ _ _ _).1

/-- Projected block `K_{wv} = W₀ᴴ K_n V₀ = t₁ T_μ(θ)`. -/
theorem spinfulK_wv (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisW₀ᴴ * spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ * basisV₀ = hopL t₁ μ θ := by
  rw [spinfulK_eq]
  exact (basisW₀_conjTranspose_mul_fromBlocks _ _ _ _).2

/-- Projected block `K_{vw} = V₀ᴴ K_n W₀ = t₂ T_ν(φ)`. -/
theorem spinfulK_vw (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisV₀ᴴ * spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ * basisW₀ = hopR t₂ ν φ := by
  rw [spinfulK_eq]
  exact (basisV₀_conjTranspose_mul_fromBlocks _ _ _ _).2

/-- Projected block `G_{vv} = V₀ᴴ (E I₄ - K_n) V₀ = E I₂ - V_n`. -/
theorem spinfulG_vv (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisV₀ᴴ * (E • 1 - spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ) * basisV₀ = E • 1 - Vcurr := by
  rw [Matrix.mul_sub, Matrix.sub_mul, spinfulK_vv, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, basisV₀_conjTranspose_mul_self]

/-- Projected block `G_{ww} = W₀ᴴ (E I₄ - K_n) W₀ = E I₂ - V_{n-1}`. -/
theorem spinfulG_ww (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisW₀ᴴ * (E • 1 - spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ) * basisW₀ = E • 1 - Vprev := by
  rw [Matrix.mul_sub, Matrix.sub_mul, spinfulK_ww, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, basisW₀_conjTranspose_mul_self]

/-- Projected block `G_{wv} = W₀ᴴ (E I₄ - K_n) V₀ = -t₁ T_μ(θ)`. -/
theorem spinfulG_wv (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisW₀ᴴ * (E • 1 - spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ) * basisV₀ = -hopL t₁ μ θ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, spinfulK_wv, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, basisW₀_conjTranspose_mul_basisV₀, smul_zero, zero_sub]

/-- Projected block `G_{vw} = V₀ᴴ (E I₄ - K_n) W₀ = -t₂ T_ν(φ)`. -/
theorem spinfulG_vw (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis)
    (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    basisV₀ᴴ * (E • 1 - spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ) * basisW₀ = -hopR t₂ ν φ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, spinfulK_vw, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, basisV₀_conjTranspose_mul_basisW₀, smul_zero, zero_sub]

/-- One-site spinful transfer matrix `M₁(V)` at energy `E`. -/
noncomputable def oneSiteTransfer (E t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ)
    (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks ((hopL t₁ μ θ)⁻¹ * (E • 1 - V)) (-((hopL t₁ μ θ)⁻¹ * hopR t₂ ν φ)) 1 0

/-- Definitional equation for `oneSiteTransfer`. -/
theorem oneSiteTransfer_def :
    oneSiteTransfer = fun (E t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis)
      (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) =>
        fromBlocks ((hopL t₁ μ θ)⁻¹ * (E • 1 - V)) (-((hopL t₁ μ θ)⁻¹ * hopR t₂ ν φ)) 1 0 := by
  unfold oneSiteTransfer; rfl

/-- Unfolding lemma for `oneSiteTransfer`. -/
theorem oneSiteTransfer_eq (E t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    oneSiteTransfer E t₁ μ θ t₂ ν φ V =
      fromBlocks ((hopL t₁ μ θ)⁻¹ * (E • 1 - V)) (-((hopL t₁ μ θ)⁻¹ * hopR t₂ ν φ)) 1 0 := by
  unfold oneSiteTransfer; rfl

/-- Reduced 2-site supercell transfer matrix `M_n` obtained from the projected blocks. -/
noncomputable def spinfulSupercellTransfer (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ)
    (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let XL := hopL t₁ μ θ
  let XR := hopR t₂ ν φ
  let K := spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ
  let G := E • 1 - K
  let Gvv := basisV₀ᴴ * G * basisV₀
  let Gww := basisW₀ᴴ * G * basisW₀
  let Kwv := basisW₀ᴴ * K * basisV₀
  let Kvw := basisV₀ᴴ * K * basisW₀
  fromBlocks (XL⁻¹ * (Gvv * Kwv⁻¹ * Gww - Kvw)) (-(XL⁻¹ * Gvv * Kwv⁻¹ * XR))
    (Kwv⁻¹ * Gww) (-(Kwv⁻¹ * XR))

/-- Definitional equation for `spinfulSupercellTransfer`. -/
theorem spinfulSupercellTransfer_def :
    spinfulSupercellTransfer = fun (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ)
      (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) =>
        let XL := hopL t₁ μ θ
        let XR := hopR t₂ ν φ
        let K := spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ
        let G := E • 1 - K
        let Gvv := basisV₀ᴴ * G * basisV₀
        let Gww := basisW₀ᴴ * G * basisW₀
        let Kwv := basisW₀ᴴ * K * basisV₀
        let Kvw := basisV₀ᴴ * K * basisW₀
        fromBlocks (XL⁻¹ * (Gvv * Kwv⁻¹ * Gww - Kvw)) (-(XL⁻¹ * Gvv * Kwv⁻¹ * XR))
          (Kwv⁻¹ * Gww) (-(Kwv⁻¹ * XR)) := by
  unfold spinfulSupercellTransfer; rfl

/-- Explicit ordered-product expressions for the four `2 × 2` blocks of `M_n`. -/
theorem spinfulSupercellTransfer_blocks (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ)
    (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    spinfulSupercellTransfer E Vprev Vcurr t₁ μ θ t₂ ν φ =
      fromBlocks
        ((1 / t₁ ^ 2) • (gaugeMatrix μ (-θ) * (E • 1 - Vcurr) * gaugeMatrix μ (-θ) *
            (E • 1 - Vprev)) - (t₂ / t₁) • (gaugeMatrix μ (-θ) * gaugeMatrix ν φ))
        (-(t₂ / t₁ ^ 2) • (gaugeMatrix μ (-θ) * (E • 1 - Vcurr) * gaugeMatrix μ (-θ) *
            gaugeMatrix ν φ))
        ((1 / t₁) • (gaugeMatrix μ (-θ) * (E • 1 - Vprev)))
        (-(t₂ / t₁) • (gaugeMatrix μ (-θ) * gaugeMatrix ν φ)) := by
  dsimp only [spinfulSupercellTransfer]
  rw [spinfulG_vv, spinfulG_ww, spinfulK_wv, spinfulK_vw, hopL_inv, hopR_eq]
  congr 1
  · rw [Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    · congr 1; simp [div_eq_mul_inv]; ring
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← neg_smul,
      div_eq_mul_inv, sq, mul_inv]
  · rw [Matrix.smul_mul, one_div]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← neg_smul, div_eq_mul_inv, mul_comm t₁⁻¹]

/-- The 2-site supercell transfer matrix factors exactly as `M₁(V_n) M₁(V_{n-1})`. -/
theorem spinfulSupercellTransfer_eq_oneSiteTransfer_mul (E : ℂ)
    (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ) (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ)
    (ν : SpinAxis) (φ : ℂ) :
    spinfulSupercellTransfer E Vprev Vcurr t₁ μ θ t₂ ν φ =
      oneSiteTransfer E t₁ μ θ t₂ ν φ Vcurr * oneSiteTransfer E t₁ μ θ t₂ ν φ Vprev := by
  dsimp only [spinfulSupercellTransfer]
  rw [spinfulG_vv, spinfulG_ww, spinfulK_wv, spinfulK_vw, oneSiteTransfer_eq,
    oneSiteTransfer_eq, fromBlocks_multiply]
  congr 1
  · rw [Matrix.mul_one, Matrix.mul_sub, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_zero, add_zero]
  · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
  · simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]

/-- Determinant of the one-site transfer matrix is `(t₂ / t₁)²`. -/
theorem det_oneSiteTransfer (E t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (oneSiteTransfer E t₁ μ θ t₂ ν φ V).det = (t₂ / t₁) ^ 2 := by
  rw [oneSiteTransfer_eq]
  set A := (hopL t₁ μ θ)⁻¹ * (E • 1 - V)
  set B := -((hopL t₁ μ θ)⁻¹ * hopR t₂ ν φ)
  have hfac : fromBlocks A B (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 =
      (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 A B := by
    rw [fromBlocks_multiply]
    simp
  have hswap : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).det = 1 := by
    have h0 : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
        (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).map
          (Int.castRingHom ℂ) := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    have h1 : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).det = 1 := by decide
    simpa [h0, RingHom.mapMatrix_apply, h1] using
      ((Int.castRingHom ℂ).map_det
        (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)).symm
  rw [hfac, det_mul, hswap, one_mul, det_fromBlocks_one₁₁]
  dsimp only [B]
  simp only [Matrix.mul_zero, sub_zero, det_neg, Fintype.card_fin, even_two, Even.neg_pow, one_pow,
    one_mul, det_mul, hopL_inv, det_smul, det_gaugeMatrix, mul_one, det_hopR, div_eq_mul_inv]
  ring

/-- Determinant of the 2-site supercell transfer matrix is `(t₂ / t₁)⁴`. -/
theorem det_spinfulSupercellTransfer (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ)
    (t₁ : ℂ) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) :
    (spinfulSupercellTransfer E Vprev Vcurr t₁ μ θ t₂ ν φ).det = (t₂ / t₁) ^ 4 := by
  rw [spinfulSupercellTransfer_eq_oneSiteTransfer_mul, det_mul, det_oneSiteTransfer,
    det_oneSiteTransfer]
  ring

/-- Equivalence between the one-site tight-binding recursion and `oneSiteTransfer`. -/
theorem oneSiteTransfer_mulVec_iff (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ : ℂ)
    (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (ψprev ψcurr ψnext : Fin 2 → ℂ) :
    E • ψcurr = V *ᵥ ψcurr + hopL t₁ μ θ *ᵥ ψnext + hopR t₂ ν φ *ᵥ ψprev ↔
      Sum.elim ψnext ψcurr =
        oneSiteTransfer E t₁ μ θ t₂ ν φ V *ᵥ Sum.elim ψcurr ψprev := by
  have hu : IsUnit (hopL t₁ μ θ) := isUnit_hopL ht₁ μ θ
  have hudet : IsUnit (hopL t₁ μ θ).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul :
      oneSiteTransfer E t₁ μ θ t₂ ν φ V *ᵥ Sum.elim ψcurr ψprev =
        Sum.elim ((hopL t₁ μ θ)⁻¹ *ᵥ ((E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev)) ψcurr := by
    rw [oneSiteTransfer_eq, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg,
      sub_eq_add_neg]
  rw [hmul]
  constructor
  · intro h
    have h' : hopL t₁ μ θ *ᵥ ψnext = (E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext k
      have hk := congrFun h k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hk ⊢
      linear_combination -hk
    have hinv : ψnext = (hopL t₁ μ θ)⁻¹ *ᵥ ((E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev) := by
      calc
        ψnext = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψnext := (Matrix.one_mulVec ψnext).symm
        _ = ((hopL t₁ μ θ)⁻¹ * hopL t₁ μ θ) *ᵥ ψnext := by
          rw [Matrix.nonsing_inv_mul _ hudet]
        _ = (hopL t₁ μ θ)⁻¹ *ᵥ (hopL t₁ μ θ *ᵥ ψnext) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (hopL t₁ μ θ)⁻¹ *ᵥ ((E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev) := by rw [h']
    rw [hinv]
  · intro h
    have h' : ψnext = (hopL t₁ μ θ)⁻¹ *ᵥ ((E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev) :=
      funext fun i => congrFun h (Sum.inl i)
    have hmul' : hopL t₁ μ θ *ᵥ ψnext = (E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev := by
      calc
        hopL t₁ μ θ *ᵥ ψnext =
            hopL t₁ μ θ *ᵥ ((hopL t₁ μ θ)⁻¹ *ᵥ ((E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev)) :=
          congrArg (hopL t₁ μ θ *ᵥ ·) h'
        _ = (hopL t₁ μ θ * (hopL t₁ μ θ)⁻¹) *ᵥ ((E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev) :=
          Matrix.mulVec_mulVec _ _ _
        _ = (E • 1 - V) *ᵥ ψcurr - hopR t₂ ν φ *ᵥ ψprev := by
          rw [Matrix.mul_nonsing_inv _ hudet, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul'
    ext k
    have hk := congrFun hmul' k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
    linear_combination -hk

/-- Equivalence between the 2-site supercell recursion and `spinfulSupercellTransfer`. -/
theorem spinfulSupercellTransfer_mulVec_iff (E : ℂ) (Vprev Vcurr : Matrix (Fin 2) (Fin 2) ℂ)
    {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ : ℂ) (t₂ : ℂ) (ν : SpinAxis) (φ : ℂ)
    (βprev αprev βcurr αcurr βnext αnext : Fin 2 → ℂ) :
    (E • 1 - spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ) *ᵥ Sum.elim βcurr αcurr =
      spinfulJR t₂ ν φ *ᵥ Sum.elim βprev αprev +
        spinfulJL t₁ μ θ *ᵥ Sum.elim βnext αnext ↔
      Sum.elim βnext αcurr =
        spinfulSupercellTransfer E Vprev Vcurr t₁ μ θ t₂ ν φ *ᵥ Sum.elim βcurr αprev := by
  have h1 := oneSiteTransfer_mulVec_iff E ht₁ μ θ t₂ ν φ Vprev αprev βcurr αcurr
  have h2 := oneSiteTransfer_mulVec_iff E ht₁ μ θ t₂ ν φ Vcurr βcurr αcurr βnext
  rw [spinfulSupercellTransfer_eq_oneSiteTransfer_mul, ← Matrix.mulVec_mulVec]
  have heq :
      (E • 1 - spinfulK Vprev Vcurr t₁ μ θ t₂ ν φ) *ᵥ Sum.elim βcurr αcurr =
        spinfulJR t₂ ν φ *ᵥ Sum.elim βprev αprev +
          spinfulJL t₁ μ θ *ᵥ Sum.elim βnext αnext ↔
        (E • βcurr = Vprev *ᵥ βcurr + hopL t₁ μ θ *ᵥ αcurr + hopR t₂ ν φ *ᵥ αprev) ∧
          (E • αcurr = Vcurr *ᵥ αcurr + hopL t₁ μ θ *ᵥ βnext + hopR t₂ ν φ *ᵥ βcurr) := by
    rw [spinfulK_eq, spinfulJR_eq, spinfulJL_eq, ← fromBlocks_one, fromBlocks_smul,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_mulVec, fromBlocks_mulVec,
      fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_zero, add_zero, zero_add,
      Matrix.zero_mulVec, zero_sub, Matrix.neg_mulVec, ← sub_eq_add_neg]
    constructor
    · intro h
      have hl : (E • 1 - Vprev) *ᵥ βcurr - hopL t₁ μ θ *ᵥ αcurr = hopR t₂ ν φ *ᵥ αprev :=
        funext fun i => by
          simpa only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply, add_zero] using
            congrFun h (Sum.inl i)
      have hr : -(hopR t₂ ν φ *ᵥ βcurr) + (E • 1 - Vcurr) *ᵥ αcurr = hopL t₁ μ θ *ᵥ βnext :=
        funext fun i => by
          simpa only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, zero_add] using
            congrFun h (Sum.inr i)
      constructor <;> ext i
      · have hi := congrFun hl i
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      · have hi := congrFun hr i
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
    · rintro ⟨hl, hr⟩
      ext (i | i)
      · have hi := congrFun hl i
        simp only [Sum.elim_inl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      · have hi := congrFun hr i
        simp only [Sum.elim_inr, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linear_combination hi
  rw [heq, h1, h2]
  constructor
  · rintro ⟨h1', h2'⟩
    rw [← h1', h2']
  · intro h
    set w := oneSiteTransfer E t₁ μ θ t₂ ν φ Vprev *ᵥ Sum.elim βcurr αprev
    have hw_inl : ∀ i, w (Sum.inl i) = αcurr i := by
      intro i
      have hi := congrFun h (Sum.inr i)
      rw [oneSiteTransfer_eq, fromBlocks_mulVec] at hi
      simp only [Sum.elim_inr, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hi
      exact hi.symm
    have hw_inr : ∀ i, w (Sum.inr i) = βcurr i := by
      intro i
      dsimp only [w]
      rw [oneSiteTransfer_eq, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_inr, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    have heval : w = Sum.elim αcurr βcurr := by
      ext (i | i) <;> simp [hw_inl, hw_inr]
    exact ⟨heval.symm, by simpa only [heval] using h⟩

end Papers.arxiv_2610_40317
