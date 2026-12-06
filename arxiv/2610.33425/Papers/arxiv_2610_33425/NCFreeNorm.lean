module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix $L^2$ Operator Norm and Block-Diagonal Estimates for the Free Topology

This helper module defines the $L^2$ operator norm `ncL2OpNorm` on rectangular complex matrices
$M_{m_1 \times m_2}(\mathbb{C})$ (without registering a global `Norm` instance on `Matrix`, so that
the ambient elementwise norm used elsewhere remains undisturbed) and proves its basic algebraic,
continuity, and block-diagonal operator-norm estimates used to define the Agler–McCarthy free
topology in `NCManifolds`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_33425

/-- The $L^2$ operator norm $\lVert A \rVert_{\mathrm{op}}$ of a complex matrix
$A \in M_{m_1 \times m_2}(\mathbb{C})$, induced by the identification with continuous linear maps
$\ell^2(m_2) \to \ell^2(m_1)$. -/
@[expose] noncomputable def ncL2OpNorm {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (A : Matrix m₁ m₂ ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

/-- Definitional expansion of `ncL2OpNorm`. -/
theorem ncL2OpNorm_def {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (A : Matrix m₁ m₂ ℂ) :
    ncL2OpNorm A = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ :=
  rfl

private lemma ncL2OpNorm_eq_l2OpNorm {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (A : Matrix m₁ m₂ ℂ) :
    ncL2OpNorm A = @norm (Matrix m₁ m₂ ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  classical
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m₁) (n := m₂)
  exact (Matrix.l2_opNorm_def A).symm

theorem ncL2OpNorm_nonneg {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (A : Matrix m₁ m₂ ℂ) :
    0 ≤ ncL2OpNorm A :=
  norm_nonneg _

theorem ncL2OpNorm_zero {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] :
    ncL2OpNorm (0 : Matrix m₁ m₂ ℂ) = 0 := by
  simp [ncL2OpNorm]

theorem ncL2OpNorm_add_le {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (A B : Matrix m₁ m₂ ℂ) :
    ncL2OpNorm (A + B) ≤ ncL2OpNorm A + ncL2OpNorm B := by
  simpa [ncL2OpNorm] using norm_add_le
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))

theorem ncL2OpNorm_smul {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (c : ℂ) (A : Matrix m₁ m₂ ℂ) :
    ncL2OpNorm (c • A) = ‖c‖ * ncL2OpNorm A := by
  simpa [ncL2OpNorm] using norm_smul c (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))

theorem ncL2OpNorm_mul_le {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₂] [DecidableEq m₃]
    (A : Matrix m₁ m₂ ℂ) (B : Matrix m₂ m₃ ℂ) :
    ncL2OpNorm (A * B) ≤ ncL2OpNorm A * ncL2OpNorm B := by
  classical
  rw [ncL2OpNorm_eq_l2OpNorm, ncL2OpNorm_eq_l2OpNorm, ncL2OpNorm_eq_l2OpNorm]
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m₁) (n := m₂)
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m₂) (n := m₃)
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m₁) (n := m₃)
  exact Matrix.l2_opNorm_mul A B

theorem ncL2OpNorm_one_le {d : ℕ+} :
    ncL2OpNorm (1 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 := by
  rw [ncL2OpNorm_eq_l2OpNorm]
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := Fin d) (n := Fin d)
  rw [show (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ ↦ (1 : ℂ)) by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]]
  rw [Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ ↦ norm_one.le

theorem entry_norm_le_ncL2OpNorm {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (A : Matrix m₁ m₂ ℂ) (i : m₁) (j : m₂) :
    ‖A i j‖ ≤ ncL2OpNorm A := by
  classical
  rw [ncL2OpNorm_eq_l2OpNorm]
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m₁) (n := m₂)
  let e : EuclideanSpace ℂ m₂ := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j]
    · simp [e]
    · intro k _ hk; simp [e, hk]
    · intro hm; exact False.elim (hm (Finset.mem_univ j))
  have hvec := Matrix.l2_opNorm_mulVec A e
  rw [he, mul_one] at hvec
  have hmul : ((EuclideanSpace.equiv m₁ ℂ).symm (A *ᵥ e)).ofLp i = A i j := by
    simp [e]
  rw [← hmul]
  exact (PiLp.norm_apply_le ((EuclideanSpace.equiv m₁ ℂ).symm (A *ᵥ e)) i).trans hvec

theorem continuous_ncL2OpNorm {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] :
    Continuous (ncL2OpNorm : Matrix m₁ m₂ ℂ → ℝ) := by
  let f : Matrix m₁ m₂ ℂ →ₗ[ℂ] (EuclideanSpace ℂ m₂ →L[ℂ] EuclideanSpace ℂ m₁) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp f.continuous_of_finiteDimensional

private lemma toL2OpCLM_blockDiag_apply {n : ℕ} {d : ℕ+}
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) (w : EuclideanSpace ℂ (Fin n × Fin d))
    (i : Fin n) (j : Fin d) :
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Matrix.of fun (p q : Fin n × Fin d) ↦
          if p.1 = q.1 then B p.1 p.2 q.2 else 0)) w).ofLp (i, j) =
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B i))
        (WithLp.toLp 2 fun l ↦ w.ofLp (i, l))).ofLp j := by
  change ((Matrix.of fun (p q : Fin n × Fin d) ↦
      if p.1 = q.1 then B p.1 p.2 q.2 else 0) *ᵥ w.ofLp) (i, j) =
    (B i *ᵥ (fun l ↦ w.ofLp (i, l))) j
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; exact Finset.sum_eq_zero fun l _ ↦ by simp [hi'.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ i))

theorem ncL2OpNorm_blockDiag_le {n : ℕ} {d : ℕ+}
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i : Fin n, ncL2OpNorm (B i) ≤ C) :
    ncL2OpNorm (Matrix.of fun (p q : Fin n × Fin d) ↦
        if p.1 = q.1 then B p.1 p.2 q.2 else 0) ≤ C := by
  let M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0
  let TM := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  change ‖TM‖ ≤ C
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun w ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  calc ∑ i : Fin n, ∑ j : Fin d, ‖(TM w).ofLp (i, j)‖ ^ 2
      = ∑ i : Fin n, ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B i))
          (WithLp.toLp 2 fun l ↦ w.ofLp (i, l))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [toL2OpCLM_blockDiag_apply B w i j]
    _ ≤ ∑ i : Fin n,
          (C * ‖WithLp.toLp 2 (fun l ↦ w.ofLp (i, l) : Fin d → ℂ)‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B i))).le_opNorm
          (WithLp.toLp 2 fun l ↦ w.ofLp (i, l))).trans
            (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr h1
    _ = C ^ 2 * ∑ i : Fin n, ∑ j : Fin d, ‖w.ofLp (i, j)‖ ^ 2 := by
        simp_rw [mul_pow, EuclideanSpace.norm_sq_eq, ← Finset.mul_sum]
    _ = (C * ‖w‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

theorem ncL2OpNorm_block_le_blockDiag {n : ℕ} {d : ℕ+}
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) (i : Fin n) :
    ncL2OpNorm (B i) ≤
      ncL2OpNorm (Matrix.of fun (p q : Fin n × Fin d) ↦
        if p.1 = q.1 then B p.1 p.2 q.2 else 0) := by
  let M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0
  let TM := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  let TB := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B i))
  change ‖TB‖ ≤ ‖TM‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℂ (Fin n × Fin d) :=
    WithLp.toLp 2 fun q ↦ if q.1 = i then v.ofLp q.2 else 0
  have hw_norm : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single i]
    · simp [w]
    · intro i' _ hi'; simp [w, hi']
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  have hv_le : ‖TB v‖ ≤ ‖TM w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans_eq' ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toL2OpCLM_blockDiag_apply B w i j]
    have hw_eq : (WithLp.toLp 2 fun l ↦ w.ofLp (i, l)) = v := by ext l; simp [w]
    rw [hw_eq]
  exact hv_le.trans ((TM.le_opNorm w).trans_eq (by rw [hw_norm]))

attribute [nolint defsWithUnderscore] ncL2OpNorm

end Papers.arxiv_2610_33425
