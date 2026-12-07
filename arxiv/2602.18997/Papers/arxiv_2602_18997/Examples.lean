module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danil Akhtiamov, Reza Ghane, Omead
   Pooladzandi, Babak Hassibi, "Implicit Bias and Convergence of Matrix Stochastic Mirror
   Descent", arXiv:2602.18997 (v2), https://arxiv.org/abs/2602.18997. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2602_18997.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Problem Examples and Joint Non-Vacuity Witness for Matrix SMD

Formalization of the concrete linear constraint systems (matrix completion and multi-class linear
classification), their Assumption 5 singular-value characterizations (Remark 2), and a joint
non-vacuity witness for Assumptions 1–6 in *Implicit Bias and Convergence of Matrix Stochastic
Mirror Descent* (`arXiv:2602.18997v2`).

## Main declarations

- **Matrix completion (Example 1 & Remark 2)**: `matrixCompletionSystem`,
  `matrixCompletionSystem_def`, `matrixCompletionSystem_op_apply`,
  `matrixCompletionSystem_isFeasible_iff`, `matrixCompletionSystem_sigma_p_eq_one`,
  `matrixCompletionSystem_sigma_p_pos`.
- **Multi-class linear classification (Example 2 & Remark 2)**:
  `multiclassClassificationSystem`, `multiclassClassificationSystem_def`,
  `multiclassClassificationSystem_op_apply`, `multiclassClassificationSystem_isFeasible_iff`,
  `multiclassClassificationSystem_rowMatrix_eq_kronecker`,
  `multiclassClassificationSystem_sigma_p_pos_iff`.
- **Joint non-vacuity witness**: `exists_joint_assumptions1To6_witness`.

## Source correspondence

- `matrix_mirror_descent.tex`:
  - Section II-A (`L102–112`) and Section III (`L226`):
    `matrixCompletionSystem` through `matrixCompletionSystem_sigma_p_pos`.
  - Section II-A (`L115–122`) and Section III (`L226–227`):
    `multiclassClassificationSystem` through `multiclassClassificationSystem_sigma_p_pos_iff`.
  - Section III (`L179–219`):
    `exists_joint_assumptions1To6_witness`.

## Formalization Notes

None; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Kronecker

namespace Papers.arxiv_2602_18997

/-! ### Example 1 & Remark 2 (Part 1): Matrix Completion -/

/-- Linear constraint system for **matrix completion**: observing `p`
entries `coords q = (i_q, j_q)` of an unknown `d × k` matrix `M`, so `𝒜(W)_q = W_{i_q, j_q}`
and `b_q = M_{i_q, j_q}`. -/
def matrixCompletionSystem {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (M : Matrix (Fin d) (Fin k) ℝ) : LinearConstraintSystem d k p where
  row q := Matrix.single (coords q).1 (coords q).2 1
  rhs q := M (coords q).1 (coords q).2

theorem matrixCompletionSystem_def {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (M : Matrix (Fin d) (Fin k) ℝ) :
    matrixCompletionSystem coords M =
      ⟨fun q ↦ Matrix.single (coords q).1 (coords q).2 1,
       fun q ↦ M (coords q).1 (coords q).2⟩ := by rfl

@[grind =]
theorem matrixCompletionSystem_op_apply {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (M W : Matrix (Fin d) (Fin k) ℝ) (q : Fin p) :
    (matrixCompletionSystem coords M).op W q = W (coords q).1 (coords q).2 := by
  rw [LinearConstraintSystem.op_apply, matrixCompletionSystem_def,
    Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_eq_single (coords q).1
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (coords q).2
    (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

@[grind =]
theorem matrixCompletionSystem_isFeasible_iff {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (M W : Matrix (Fin d) (Fin k) ℝ) :
    (matrixCompletionSystem coords M).IsFeasible W ↔
      ∀ q : Fin p, W (coords q).1 (coords q).2 = M (coords q).1 (coords q).2 := by
  rw [LinearConstraintSystem.isFeasible_iff, funext_iff]
  simp only [matrixCompletionSystem_op_apply]
  rfl

private lemma matrixCompletionSystem_matrixRep_mul_transpose {d k p : ℕ}
    (coords : Fin p → Fin d × Fin k) (h_inj : Function.Injective coords)
    (M : Matrix (Fin d) (Fin k) ℝ) :
    (matrixCompletionSystem coords M).matrixRep *
      (matrixCompletionSystem coords M).matrixRepᵀ = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearConstraintSystem.matrixRep_apply,
    matrixCompletionSystem_def, Matrix.single_apply, Matrix.one_apply]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ((coords q₁).2, (coords q₁).1)
      (fun jk _ hjk ↦ by
        by_cases h1 : (coords q₁).1 = jk.2 ∧ (coords q₁).2 = jk.1
        · exact (hjk (Prod.ext h1.2.symm h1.1.symm)).elim
        · simp [h1])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun jk _ ↦ ?_
    by_cases h1 : (coords q₁).1 = jk.2 ∧ (coords q₁).2 = jk.1
    · have h2 : ¬ ((coords q₂).1 = jk.2 ∧ (coords q₂).2 = jk.1) := by
        rintro ⟨ha, hb⟩
        exact hq (h_inj (Prod.ext (h1.1.trans ha.symm) (h1.2.trans hb.symm)))
      simp [h1, h2]
    · simp [h1]

/-- For matrix completion with `p > 0` distinct observed entries, the rows of the sensing matrix
`A` are orthonormal (`A * Aᵀ = 1`), so `σ_p(A) = 1`. -/
theorem matrixCompletionSystem_sigma_p_eq_one {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (h_inj : Function.Injective coords) (hp : 0 < p) (M : Matrix (Fin d) (Fin k) ℝ) :
    (matrixCompletionSystem coords M).matrixRep.toEuclideanLin.singularValues (p - 1) = 1 := by
  let A : Matrix (Fin p) (Fin k × Fin d) ℝ := (matrixCompletionSystem coords M).matrixRep
  have hAAt : A * Aᵀ = 1 := matrixCompletionSystem_matrixRep_mul_transpose coords h_inj M
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin p),
      ‖Aᵀ.toEuclideanLin x‖ = ‖(1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x‖ := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hleft :
        ∑ jk : Fin k × Fin d, ‖(Aᵀ.toEuclideanLin x) jk‖ ^ 2 = ∑ q : Fin p, x q ^ 2 := by
      have hsq : ∀ jk : Fin k × Fin d, ‖(Aᵀ.toEuclideanLin x) jk‖ ^ 2 =
          ∑ q₁ : Fin p, ∑ q₂ : Fin p, x q₁ * x q₂ * (A q₁ jk * A q₂ jk) := by
        intro jk
        rw [Real.norm_eq_abs, sq_abs]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          Matrix.transpose_apply, dotProduct, sq]
        rw [Fintype.sum_mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
        ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_comm]
      have hterm : ∀ q₂ : Fin p,
          (∑ jk : Fin k × Fin d, x q₁ * x q₂ * (A q₁ jk * A q₂ jk)) =
            x q₁ * x q₂ * (A * Aᵀ) q₁ q₂ := by
        intro q₂
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun jk _ ↦ ?_
        simp [Matrix.transpose_apply]
      simp_rw [hterm, hAAt, Matrix.one_apply]
      rw [Finset.sum_eq_single q₁
        (fun q₂ _ hne ↦ by simp [Ne.symm hne])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp [sq]
    have hright :
        ∑ q : Fin p, ‖((1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x) q‖ ^ 2 =
          ∑ q : Fin p, x q ^ 2 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, Real.norm_eq_abs, sq_abs]
    exact hleft.trans hright.symm
  have hsing_eq : A.toEuclideanLin.singularValues =
      (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin.singularValues := by
    have hadj : A.toEuclideanLin.singularValues = Aᵀ.toEuclideanLin.singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    exact hadj.trans (LinearMap.singularValues_eq_of_norm_apply_eq hnorm)
  rw [hsing_eq]
  have hlt : p - 1 < p := Nat.sub_lt hp zero_lt_one
  have hone : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin =
      Matrix.toLin (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (Matrix.diagonal (fun _ : Fin p ↦ (1 : ℝ))) := by
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    congr 1
  rw [hone]
  simpa only [Real.norm_of_nonneg zero_le_one] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin p) ℝ)
      (fun _ : Fin p ↦ (1 : ℝ)) (Equiv.refl _) antitone_const ⟨p - 1, hlt⟩

/-- Assumption 5 (`σ_p(A) > 0`) always holds for matrix completion with `p > 0` distinct observed
entries (Remark 2, Part 1). -/
theorem matrixCompletionSystem_sigma_p_pos {d k p : ℕ} (coords : Fin p → Fin d × Fin k)
    (h_inj : Function.Injective coords) (hp : 0 < p) (M : Matrix (Fin d) (Fin k) ℝ) :
    0 < (matrixCompletionSystem coords M).matrixRep.toEuclideanLin.singularValues (p - 1) := by
  rw [matrixCompletionSystem_sigma_p_eq_one coords h_inj hp M]
  exact zero_lt_one

/-! ### Example 2 & Remark 2 (Part 2): Multi-Class Linear Classification -/

/-- Linear constraint system for **multi-class linear classification**:
given `n` data points `X ∈ ℝ^{n × d}` and labels `c : Fin n → Fin k`, the `n * k` constraints
(indexed via `finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)`) enforce `x_iᵀ W^{(j)} = δ_{c(i), j}`.
-/
def multiclassClassificationSystem {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (c : Fin n → Fin k) : LinearConstraintSystem d k (n * k) where
  row q :=
    let ij := finProdFinEquiv.symm q
    Matrix.of fun r s ↦ if s = ij.2 then X ij.1 r else 0
  rhs q :=
    let ij := finProdFinEquiv.symm q
    if c ij.1 = ij.2 then 1 else 0

theorem multiclassClassificationSystem_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (c : Fin n → Fin k) :
    multiclassClassificationSystem X c =
      ⟨fun q ↦ let ij := finProdFinEquiv.symm q
        Matrix.of fun r s ↦ if s = ij.2 then X ij.1 r else 0,
       fun q ↦ let ij := finProdFinEquiv.symm q
        if c ij.1 = ij.2 then 1 else 0⟩ := by rfl

@[grind =]
theorem multiclassClassificationSystem_op_apply {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (c : Fin n → Fin k) (W : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    (multiclassClassificationSystem X c).op W (finProdFinEquiv (i, j)) =
      ∑ r : Fin d, X i r * W r j := by
  rw [LinearConstraintSystem.op_apply, multiclassClassificationSystem_def,
    Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single j
    (fun s _ hs ↦ by simp [Matrix.of_apply, hs])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

@[grind =]
theorem multiclassClassificationSystem_isFeasible_iff {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (c : Fin n → Fin k) (W : Matrix (Fin d) (Fin k) ℝ) :
    (multiclassClassificationSystem X c).IsFeasible W ↔
      ∀ (i : Fin n) (j : Fin k), ∑ r : Fin d, X i r * W r j = if c i = j then 1 else 0 := by
  rw [LinearConstraintSystem.isFeasible_iff, funext_iff]
  refine ⟨fun h i j ↦ ?_, fun h q ↦ ?_⟩
  · have hij := h (finProdFinEquiv (i, j))
    rw [multiclassClassificationSystem_op_apply] at hij
    simpa only [multiclassClassificationSystem_def, Equiv.symm_apply_apply] using hij
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [multiclassClassificationSystem_op_apply]
    simpa only [multiclassClassificationSystem_def, Equiv.symm_apply_apply] using h i j

/-- Under row-major vectorization reindexed by `finProdFinEquiv`, the constraint matrix of
multi-class linear classification equals `X ⊗ₖ I_k` (Remark 2, Part 2). -/
theorem multiclassClassificationSystem_rowMatrix_eq_kronecker {n d k : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (c : Fin n → Fin k) :
    (multiclassClassificationSystem X c).rowMatrix.submatrix finProdFinEquiv id =
      X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [Matrix.submatrix_apply, id_eq, LinearConstraintSystem.rowMatrix_apply,
    multiclassClassificationSystem_def, Equiv.symm_apply_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hjs : j = s
  · subst hjs; simp
  · simp [hjs, Ne.symm hjs]

private lemma finrank_range_toEuclideanLin_eq_rank_fin {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = M.rank := by
  let e₁ := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let e₂ := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hlin : M.toEuclideanLin = (e₁.toLinearMap ∘ₗ M.toLin') ∘ₗ e₂.toLinearMap := by
    ext x
    rfl
  rw [hlin, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e₂),
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  rfl

private lemma finrank_range_toEuclideanLin_eq_rank_prod {m k d : ℕ}
    (M : Matrix (Fin m) (Fin k × Fin d) ℝ) :
    Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = M.rank := by
  let e₁ := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let e₂ := WithLp.linearEquiv 2 ℝ (Fin k × Fin d → ℝ)
  have hlin : M.toEuclideanLin = (e₁.toLinearMap ∘ₗ M.toLin') ∘ₗ e₂.toLinearMap := by
    ext x
    rfl
  rw [hlin, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e₂),
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  rfl

private lemma rank_eq_fin_iff_vecMul_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank = m ↔ ∀ v : Fin m → ℝ, v ᵥ* M = 0 → v = 0 := by
  rw [← Matrix.rank_transpose, ← finrank_range_toEuclideanLin_eq_rank_fin Mᵀ]
  have hlin : LinearMap.ker Mᵀ.toEuclideanLin = ⊥ ↔ ∀ v : Fin m → ℝ, v ᵥ* M = 0 → v = 0 := by
    rw [Submodule.eq_bot_iff]
    refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmem : WithLp.toLp 2 v ∈ LinearMap.ker Mᵀ.toEuclideanLin := by
        rw [LinearMap.mem_ker]
        ext j
        have hvj := congr_fun hv j
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, mul_comm] using hvj
      have h0 := h _ hmem
      ext i
      exact congr_fun (congr_arg WithLp.ofLp h0) i
    · rw [LinearMap.mem_ker] at hx
      have hv : x.ofLp ᵥ* M = 0 := by
        ext j
        have hxj := congr_fun (congr_arg WithLp.ofLp hx) j
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, mul_comm] using hxj
      have h0 := h x.ofLp hv
      ext i
      exact congr_fun h0 i
  rw [← hlin]
  have hdim := LinearMap.finrank_range_add_finrank_ker Mᵀ.toEuclideanLin
  rw [finrank_euclideanSpace, Fintype.card_fin] at hdim
  constructor
  · intro hr
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro hk
    rw [hk, finrank_bot, add_zero] at hdim
    exact hdim

private lemma kronecker_one_rank_eq_iff {n d k : ℕ} (hk : 0 < k)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)).rank = n * k ↔ X.rank = n := by
  let K : Matrix (Fin (n * k)) (Fin (d * k)) ℝ :=
    (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hK_rank : K.rank = (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)).rank := by
    rw [Matrix.rank_submatrix]
  rw [← hK_rank, rank_eq_fin_iff_vecMul_eq_zero K, rank_eq_fin_iff_vecMul_eq_zero X]
  have hvec : ∀ w : Fin n × Fin k → ℝ,
      w ᵥ* (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) = 0 ↔
        ∀ s : Fin k, (fun i : Fin n ↦ w (i, s)) ᵥ* X = 0 := by
    intro w
    simp only [funext_iff, Matrix.vecMul, dotProduct, Pi.zero_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.forall]
    refine ⟨fun h s r ↦ ?_, fun h r s ↦ ?_⟩
    · have hrs := h r s
      rw [Fintype.sum_prod_type_right] at hrs
      have hsum : ∑ x : Fin k, ∑ x_1 : Fin n,
          w (x_1, x) * (X x_1 r * if x = s then (1 : ℝ) else 0) =
          ∑ x_1 : Fin n, w (x_1, s) * X x_1 r := by
        rw [Finset.sum_eq_single s
          (fun x _ hx ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hx])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
        simp
      rwa [hsum] at hrs
    · rw [Fintype.sum_prod_type_right, Finset.sum_eq_single s
        (fun x _ hx ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hx])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simpa using h s r
  have hK_iff : (∀ u : Fin (n * k) → ℝ, u ᵥ* K = 0 → u = 0) ↔
      ∀ w : Fin n × Fin k → ℝ, w ᵥ* (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) = 0 → w = 0 := by
    refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
    · let u : Fin (n * k) → ℝ := fun q ↦ w (finProdFinEquiv.symm q)
      have hu0 : u ᵥ* K = 0 := by
        ext p
        rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
        refine (Equiv.sum_comp finProdFinEquiv fun q ↦ u q * K q p).symm.trans ?_
        have hwp := congr_fun hw (finProdFinEquiv.symm p)
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hwp
        simpa only [u, K, Matrix.submatrix_apply, Equiv.apply_symm_apply,
          Equiv.symm_apply_apply] using hwp
      have hu_eq : u = 0 := h u hu0
      ext ij
      simpa only [u, Pi.zero_apply, Equiv.symm_apply_apply] using
        congr_fun hu_eq (finProdFinEquiv ij)
    · let w : Fin n × Fin k → ℝ := fun ij ↦ u (finProdFinEquiv ij)
      have hw0 : w ᵥ* (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) = 0 := by
        ext rs
        rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
        have hup := congr_fun hu (finProdFinEquiv rs)
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hup
        rw [← hup, ← Equiv.sum_comp finProdFinEquiv fun q ↦ u q * K q (finProdFinEquiv rs)]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        simp only [w, K, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      have hw_eq : w = 0 := h w hw0
      ext q
      simpa only [w, Pi.zero_apply, Equiv.apply_symm_apply] using
        congr_fun hw_eq (finProdFinEquiv.symm q)
  rw [hK_iff]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · let w : Fin n × Fin k → ℝ := fun ij ↦ v ij.1
    have hw0 : w = 0 := h w ((hvec w).mpr fun _ ↦ hv)
    ext i
    exact congr_fun hw0 (i, ⟨0, hk⟩)
  · have hall := (hvec w).mp hw
    ext ⟨i, s⟩
    exact congr_fun (h (fun j ↦ w (j, s)) (hall s)) i

/-- Assumption 5 (`σ_{nk}(A) > 0`) holds for multi-class linear classification if and only if
`σ_n(X) > 0` (Remark 2, Part 2). -/
theorem multiclassClassificationSystem_sigma_p_pos_iff {n d k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (X : Matrix (Fin n) (Fin d) ℝ) (c : Fin n → Fin k) :
    0 < (multiclassClassificationSystem X c).matrixRep.toEuclideanLin.singularValues
        (n * k - 1) ↔
      0 < X.toEuclideanLin.singularValues (n - 1) := by
  let A : Matrix (Fin (n * k)) (Fin k × Fin d) ℝ :=
    (multiclassClassificationSystem X c).matrixRep
  change 0 < A.toEuclideanLin.singularValues (n * k - 1) ↔ _
  have hnk : 0 < n * k := Nat.mul_pos hn hk
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    finrank_range_toEuclideanLin_eq_rank_prod,
    LinearMap.singularValues_pos_iff_lt_finrank_range,
    finrank_range_toEuclideanLin_eq_rank_fin]
  have hA_le : A.rank ≤ n * k := by
    simpa only [Fintype.card_fin] using A.rank_le_card_height
  have hX_le : X.rank ≤ n := by
    simpa only [Fintype.card_fin] using X.rank_le_card_height
  have hA_eq : A =
      (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)).submatrix
        finProdFinEquiv.symm (Equiv.prodComm (α := Fin k) (β := Fin d)) := by
    ext q ⟨s, r⟩
    simp only [A, LinearConstraintSystem.matrixRep_apply, multiclassClassificationSystem_def,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases hjs : q.modNat = s
    · subst hjs; simp
    · simp [hjs, Ne.symm hjs]
  have hrank_eq : A.rank = (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)).rank := by
    rw [hA_eq, Matrix.rank_submatrix]
  have hiff_rank : A.rank = n * k ↔ X.rank = n := by
    rw [hrank_eq]
    exact kronecker_one_rank_eq_iff hk X
  omega

/-! ### Joint Non-Vacuity Witness for Theorem 1 -/

private def toEuc2Linear : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) where
  toFun W := WithLp.toLp 2 (fun ij : Fin 2 × Fin 2 ↦ W ij.1 ij.2)
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  left_inv W := by ext i j; rfl
  right_inv x := by ext ⟨i, j⟩; rfl
  map_add' U V := by ext ⟨i, j⟩; rfl
  map_smul' r W := by ext ⟨i, j⟩; rfl

private lemma norm_toEuc2Linear (W : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖toEuc2Linear W‖ = ‖W‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toEuc2Linear, Real.norm_eq_abs, sq]

private def toEuc2CLE : Matrix (Fin 2) (Fin 2) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  { toEuc2Linear with
    continuous_toFun :=
      (toEuc2Linear.toLinearMap.mkContinuous 1 fun W ↦ by
        rw [one_mul]
        exact (norm_toEuc2Linear W).le).continuous
    continuous_invFun :=
      (toEuc2Linear.symm.toLinearMap.mkContinuous 1 fun x ↦ by
        rw [one_mul]
        exact (norm_toEuc2Linear (toEuc2Linear.symm x)).symm.trans_le
          (le_of_eq (congr_arg norm (toEuc2Linear.apply_symm_apply x)))).continuous }

private lemma inner_toEuc2CLE (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪toEuc2CLE U, toEuc2CLE V⟫_ℝ = ⟪U, V⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobenius_real_inner_eq_sum_mul,
    dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toEuc2CLE, toEuc2Linear, mul_comm]

private lemma frobenius_smul_eq {d k : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin k) ℝ) :
    @SMul.smul ℝ (Matrix (Fin d) (Fin k) ℝ)
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin d) (n := Fin k)).toModule.toSMul
      r A = r • A := by
  apply ext_inner_left ℝ
  intro B
  rw [real_inner_comm]
  exact (Matrix.frobeniusInnerProductSpace.smul_left A B r).trans
    ((Matrix.frobenius_inner_smul_left r A B).symm.trans (real_inner_comm (r • A) B).symm)

private lemma strongConvexOn_const_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : ℝ} (hν : 0 < ν) :
    StrongConvexOn Set.univ (2 * ν) (fun x : E ↦ ν * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm_id : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have ha' : a ^ 2 = a - a * b := by linear_combination a * hab
    have hb' : b ^ 2 = b - a * b := by linear_combination b * hab
    linear_combination ‖x‖ ^ 2 * ha' + ‖y‖ ^ 2 * hb'
  have hmul := mul_le_mul_of_nonneg_left (le_of_eq hnorm_id) hν.le
  dsimp only [smul_eq_mul] at *
  linarith

private lemma contDiff_const_mul_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : ℝ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun x : E ↦ ν * ‖x‖ ^ 2) := by
  have heq : (fun x : E ↦ ν * ‖x‖ ^ 2) = fun x : E ↦ ν * ⟪x, x⟫_ℝ := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id)

private lemma entry_abs_le_frobenius {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (i : Fin d) (j : Fin k) :
    |A i j| ≤ ‖A‖ := by
  have hsq : A i j ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hinner : ∑ b : Fin k, A i b * A i b ≤ ∑ a : Fin d, ∑ b : Fin k, A a b * A a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
    have hcell : A i j * A i j ≤ ∑ b : Fin k, A i b * A i b :=
      Finset.single_le_sum (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    linarith [sq (A i j)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)

/-- **Joint non-vacuity witness** for `Assumptions1To6`: a concrete overparameterized `2 × 2`
matrix completion problem (`p = 2 < 2 * 2 = 4`) observing `(0, 0)` and `(1, 1)` of
`diag(1, 2)` with quadratic mirror potential `ψ(W) = ‖W‖_F^2`, quadratic component losses
`ℓ_i(r) = (1 / 2) r^2`, step size `η = 1 / 2`, initialization `W₀ = 0`, and minimum-norm
interpolant `W_* = diag(1, 2)` satisfies all of `Assumptions1To6` with `ν = 2, μ = 1, C = 2`. -/
theorem exists_joint_assumptions1To6_witness :
    ∃ (S : LinearConstraintSystem 2 2 2)
      (ψ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (ℓ : Fin 2 → ℝ → ℝ)
      (W₀ W_star : Matrix (Fin 2) (Fin 2) ℝ)
      (ν μ η C : ℝ),
      S.IsOverparameterized ∧
      Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C := by
  let coords : Fin 2 → Fin 2 × Fin 2 := ![(0, 0), (1, 1)]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let S : LinearConstraintSystem 2 2 2 := matrixCompletionSystem coords M
  let ψ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦ ‖W‖ ^ 2
  let ℓ : Fin 2 → ℝ → ℝ := fun _ r ↦ (1 / 2 : ℝ) * r ^ 2
  have hinj : Function.Injective coords := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [coords] at hab ⊢
  have hψ_eq : ψ = fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 : ℝ) * ‖toEuc2CLE W‖ ^ 2 := by
    ext W
    simp only [ψ, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_toEuc2Linear W).symm
  have hψ_c2 : ContDiff ℝ (2 : ℕ∞) ψ := by
    rw [hψ_eq]
    exact (contDiff_const_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2 × Fin 2)) 1).comp
      toEuc2CLE.contDiff
  have hψ_diff : Differentiable ℝ ψ := hψ_c2.differentiable two_ne_zero
  have hψ_fderiv (W : Matrix (Fin 2) (Fin 2) ℝ) :
      HasFDerivAt ψ
        (((2 : ℝ) • innerSL ℝ (toEuc2CLE W)).comp toEuc2CLE.toContinuousLinearMap) W := by
    have h0 := HasFDerivAt.const_smul (hasFDerivAt_half_norm_sq (toEuc2CLE W)) (2 : ℝ)
    have hcomp := HasFDerivAt.comp W h0 toEuc2CLE.hasFDerivAt
    have hfun : ((2 : ℝ) • fun x : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘
        ⇑toEuc2CLE = ψ := by
      ext U
      simp only [ψ, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      have hnu : ‖toEuc2CLE U‖ = ‖U‖ := norm_toEuc2Linear U
      rw [hnu]; ring
    rwa [hfun] at hcomp
  have hgrad_eq : gradient ψ = fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ (2 : ℝ) • W := by
    refine funext fun W ↦ ?_
    apply ext_inner_right ℝ
    intro U
    have hfd_eq :
        fderiv ℝ ψ W =
          ((2 : ℝ) • innerSL ℝ (toEuc2CLE W)).comp toEuc2CLE.toContinuousLinearMap :=
      (hψ_fderiv W).fderiv
    have hdual : ⟪gradient ψ W, U⟫_ℝ = (fderiv ℝ ψ W) U := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      congr 2 <;> exact Module.ext (funext fun r ↦ funext fun A ↦ frobenius_smul_eq r A)
    have happly : (((2 : ℝ) • innerSL ℝ (toEuc2CLE W)).comp toEuc2CLE.toContinuousLinearMap) U =
        ((2 : ℝ) • innerSL ℝ (toEuc2CLE W)) (toEuc2CLE U) := rfl
    rw [hdual, hfd_eq, happly, smul_apply, innerSL_apply_apply,
      inner_toEuc2CLE, smul_eq_mul, Matrix.frobenius_inner_smul_left, conj_trivial]
  refine ⟨S, ψ, ℓ, 0, M, 2, 1, 1 / 2, 2, ?_, ?_⟩
  · rw [LinearConstraintSystem.isOverparameterized_iff]; norm_num
  · refine
      { nu_pos := by norm_num
        psi_differentiable := hψ_diff
        psi_strongConvex := by
          refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
          have hnorm_U : ‖a • U + b • V‖ ^ 2 =
              a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2 - a * b * ‖U - V‖ ^ 2 := by
            rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← inner_toEuc2CLE,
              map_smul, map_smul, inner_smul_left, inner_smul_right, inner_toEuc2CLE]
            simp only [conj_trivial]
            have ha' : a ^ 2 = a - a * b := by linear_combination a * hab
            have hb' : b ^ 2 = b - a * b := by linear_combination b * hab
            linear_combination ‖U‖ ^ 2 * ha' + ‖V‖ ^ 2 * hb'
          dsimp only [ψ, smul_eq_mul]
          nlinarith [mul_nonneg ha hb, sq_nonneg ‖U - V‖]
        loss :=
          { mu_pos := by norm_num
            nonneg := fun _ x ↦ by positivity
            zero_at_zero := fun _ ↦ by norm_num
            differentiable := fun _ ↦ by fun_prop
            continuousAt_deriv_zero := fun _ ↦ by
              have hd : deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun x : ℝ ↦ x := by
                ext x
                have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2) =
                    fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 := by
                  ext t; simp [Real.norm_eq_abs, sq_abs]
                have h1 := HasFDerivAt.hasDerivAt (hasFDerivAt_half_norm_sq x)
                rw [hfun] at h1
                simpa using HasDerivAt.deriv h1
              rw [hd]; exact continuous_id.continuousAt
            strongConvex := fun _ ↦ by
              dsimp only [ℓ]
              simpa using
                strongConvexOn_const_mul_norm_sq (E := ℝ) (by norm_num : (0 : ℝ) < 1 / 2) }
        feasible := ⟨M, (matrixCompletionSystem_isFeasible_iff coords M M).mpr fun _ ↦ rfl⟩
        eta_pos := by norm_num
        step_convex := fun {B} hB batch ↦ by
          refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
          have hnorm_U : ‖a • U + b • V‖ ^ 2 =
              a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2 - a * b * ‖U - V‖ ^ 2 := by
            rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← inner_toEuc2CLE,
              map_smul, map_smul, inner_smul_left, inner_smul_right, inner_toEuc2CLE]
            simp only [conj_trivial]
            have ha' : a ^ 2 = a - a * b := by linear_combination a * hab
            have hb' : b ^ 2 = b - a * b := by linear_combination b * hab
            linear_combination ‖U‖ ^ 2 * ha' + ‖V‖ ^ 2 * hb'
          have hterm (j : Fin B) :
              (S.op (a • U + b • V) (batch j) - S.rhs (batch j)) ^ 2 ≥
                a * (S.op U (batch j) - S.rhs (batch j)) ^ 2 +
                  b * (S.op V (batch j) - S.rhs (batch j)) ^ 2 -
                  a * b * ‖U - V‖ ^ 2 := by
            have hop_lin : S.op (a • U + b • V) (batch j) - S.rhs (batch j) =
                a * (S.op U (batch j) - S.rhs (batch j)) +
                  b * (S.op V (batch j) - S.rhs (batch j)) := by
              have hop1 : S.op (a • U + b • V) (batch j) =
                  a * S.op U (batch j) + b * S.op V (batch j) := by
                simp only [S, matrixCompletionSystem_op_apply, Matrix.add_apply,
                  Matrix.smul_apply, smul_eq_mul]
              rw [hop1]; linear_combination S.rhs (batch j) * hab
            have hdiff_le : (S.op U (batch j) - S.rhs (batch j) -
                (S.op V (batch j) - S.rhs (batch j))) ^ 2 ≤ ‖U - V‖ ^ 2 := by
              have hsub : S.op U (batch j) - S.rhs (batch j) -
                  (S.op V (batch j) - S.rhs (batch j)) =
                  (U - V) (coords (batch j)).1 (coords (batch j)).2 := by
                simp only [S, matrixCompletionSystem_op_apply, Matrix.sub_apply]; ring
              rw [hsub]
              have hentry :=
                entry_abs_le_frobenius (U - V) (coords (batch j)).1 (coords (batch j)).2
              nlinarith [sq_abs ((U - V) (coords (batch j)).1 (coords (batch j)).2),
                abs_nonneg ((U - V) (coords (batch j)).1 (coords (batch j)).2),
                norm_nonneg (U - V)]
            have hsq_id :
                (a * (S.op U (batch j) - S.rhs (batch j)) +
                  b * (S.op V (batch j) - S.rhs (batch j))) ^ 2 =
                a * (S.op U (batch j) - S.rhs (batch j)) ^ 2 +
                  b * (S.op V (batch j) - S.rhs (batch j)) ^ 2 -
                  a * b * (S.op U (batch j) - S.rhs (batch j) -
                    (S.op V (batch j) - S.rhs (batch j))) ^ 2 := by
              set x := S.op U (batch j) - S.rhs (batch j)
              set y := S.op V (batch j) - S.rhs (batch j)
              have ha' : a ^ 2 = a - a * b := by linear_combination a * hab
              have hb' : b ^ 2 = b - a * b := by linear_combination b * hab
              linear_combination x ^ 2 * ha' + y ^ 2 * hb'
            rw [hop_lin, hsq_id]; nlinarith [mul_nonneg ha hb]
          have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
          have hsum_ge :
              batchLoss S ℓ batch (a • U + b • V) ≥
                a * batchLoss S ℓ batch U + b * batchLoss S ℓ batch V -
                  (1 / 2 : ℝ) * (a * b * ‖U - V‖ ^ 2) := by
            simp only [batchLoss_apply, ℓ, ← Finset.mul_sum]
            have hsum_ineq :
                ∑ j : Fin B, (a * (S.op U (batch j) - S.rhs (batch j)) ^ 2 +
                  b * (S.op V (batch j) - S.rhs (batch j)) ^ 2 - a * b * ‖U - V‖ ^ 2) ≤
                ∑ j : Fin B, (S.op (a • U + b • V) (batch j) - S.rhs (batch j)) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hterm j
            have hsum_eval :
                ∑ j : Fin B, (a * (S.op U (batch j) - S.rhs (batch j)) ^ 2 +
                  b * (S.op V (batch j) - S.rhs (batch j)) ^ 2 - a * b * ‖U - V‖ ^ 2) =
                a * ∑ j : Fin B, (S.op U (batch j) - S.rhs (batch j)) ^ 2 +
                  b * ∑ j : Fin B, (S.op V (batch j) - S.rhs (batch j)) ^ 2 -
                  (B : ℝ) * (a * b * ‖U - V‖ ^ 2) := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            rw [hsum_eval] at hsum_ineq
            have hdiv := mul_le_mul_of_nonneg_left hsum_ineq
              (by positivity : (0 : ℝ) ≤ (1 / (B : ℝ)) * (1 / 2 : ℝ))
            have hcancel : (1 / (B : ℝ)) * (1 / 2 : ℝ) * ((B : ℝ) * (a * b * ‖U - V‖ ^ 2)) =
                (1 / 2 : ℝ) * (a * b * ‖U - V‖ ^ 2) := by field_simp [hB_pos.ne']
            linarith
          dsimp only [ψ, smul_eq_mul]; nlinarith [mul_nonneg ha hb, sq_nonneg ‖U - V‖]
        p_pos := by norm_num
        sigma_p_pos := matrixCompletionSystem_sigma_p_pos coords hinj (by norm_num) M
        w_star_min := by
          refine ⟨(matrixCompletionSystem_isFeasible_iff coords M M).mpr fun _ ↦ rfl, fun W hW ↦ ?_⟩
          have hfeas := (matrixCompletionSystem_isFeasible_iff coords M W).mp hW
          have h00 : W 0 0 = 1 := by simpa [coords, M] using hfeas 0
          have h11 : W 1 1 = 2 := by simpa [coords, M] using hfeas 1
          have hbreg (X : Matrix (Fin 2) (Fin 2) ℝ) : bregmanDivergence ψ X 0 = ‖X‖ ^ 2 := by
            rw [bregmanDivergence_matrix_eq_trace (hψ_diff 0) X, hgrad_eq]
            simp [ψ]
          rw [hbreg M, hbreg W]
          have hnorm_sq (X : Matrix (Fin 2) (Fin 2) ℝ) :
              ‖X‖ ^ 2 = X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
            simp [Fin.sum_univ_two]; ring
          rw [hnorm_sq M, hnorm_sq W, h00, h11]
          have hM00 : M 0 0 = 1 := rfl
          have hM01 : M 0 1 = 0 := rfl
          have hM10 : M 1 0 = 0 := rfl
          have hM11 : M 1 1 = 2 := rfl
          rw [hM00, hM01, hM10, hM11]
          nlinarith [sq_nonneg (W 0 1), sq_nonneg (W 1 0)]
        psi_contDiffAt := fun _ _ ↦ hψ_c2.contDiffAt
        hessian_bound_pos := by norm_num
        hessian_bound := fun W _ H ↦ by
          let L : EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
            (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2 × Fin 2))
          let LMat : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
            toEuc2CLE.symm.toContinuousLinearMap.comp (L.comp toEuc2CLE.toContinuousLinearMap)
          have hlin : gradient ψ = LMat := by
            refine funext fun X ↦ ?_
            rw [hgrad_eq]; ext i j; simp [LMat, L, toEuc2CLE, toEuc2Linear]
          rw [hlin, LMat.fderiv]
          have happly : LMat H = (2 : ℝ) • H := by
            ext i j; simp [LMat, L, toEuc2CLE, toEuc2Linear]
          have hnh : ‖toEuc2CLE H‖ = ‖H‖ := norm_toEuc2Linear H
          rw [happly, ← inner_toEuc2CLE, map_smul, inner_smul_right, real_inner_self_eq_norm_sq,
            hnh] }

end Papers.arxiv_2602_18997
