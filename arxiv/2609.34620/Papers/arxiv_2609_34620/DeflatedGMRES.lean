module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Outrata, Aman Rani, "Spectral
   analysis of a class of IRK stage preconditioners for linear wave equations",
   arXiv:2609.34620, https://arxiv.org/abs/2609.34620. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34620.PreconditionedGMRES

/-!
# Section 3 Invariant-Subspace Deflated Preconditioned GMRES Bounds

This module extends the Section 3 deflated-mode analysis of `PreconditionedGMRES.lean` directly
to the full preconditioned stage system $\mathcal{P}^{-1}\mathcal{T}$ for any diagonalizable
spatial pencil $\{M, E\}$ with mixed singular ($\lambda_k = 0$) and regular ($\lambda_k \neq 0$)
modes and full spatial eigenvector matrix $V$:

1. Defines the zero-padded regular-mode embedding `regularModeLift` mapping regular-mode
   coordinates $\sigma \times (\mathrm{Fin}\,2 \times \{k : n \mid \lambda_k \neq 0\})$ into the
   full product space $\sigma \times (\mathrm{Fin}\,2 \times n)$.
2. Proves `invariantSubspace_deflated_preconditioned_gmres_residual_div_le`: whenever the
   initial residual $r_0 = b - \mathcal{P}^{-1}\mathcal{T} x_0$ lies in the regular invariant
   subspace $\mathrm{range}(\mathcal{Q} J_{\mathrm{reg}})$ induced by
   $\{k : n \mid \lambda_k \neq 0\}$, ideal GMRES applied to the full preconditioned system
   $\mathcal{P}^{-1}\mathcal{T}$ satisfies the deflated minimax bound with constant
   $\kappa_2(V) \cdot \mathrm{modalScalingFactor}(\lambda|_{\mathrm{reg}}) \cdot
   (\sup_{k \in \mathrm{reg}} \max(\Vert S_{k,+}\Vert_2, \Vert S_{k,-}\Vert_2))
   (\sup_{k \in \mathrm{reg}} \max(\Vert S_{k,+}^{-1}\Vert_2, \Vert S_{k,-}^{-1}\Vert_2))$.

## Main declarations

* `Papers.arxiv_2609_34620.regularModeLift`: zero-padding coordinate embedding from regular
  spatial modes $\{k : n \mid \lambda_k \neq 0\}$ into $n$.
* `Papers.arxiv_2609_34620.invariantSubspace_deflated_preconditioned_gmres_residual_div_le`:
  Section 3 deflated GMRES residual bound directly on $\mathcal{P}^{-1}\mathcal{T}$ with mixed
  spectrum and general spatial eigenvector matrix $V$.

## Source correspondence

* Section 3 (`arXiv:2609.34620v1`, lines 441–465):
  `regularModeLift`, `invariantSubspace_deflated_preconditioned_gmres_residual_div_le`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_34620

/-- Coordinate zero-padding lift from the regular spatial modes $\{k : n \mid \lambda_k \neq 0\}$
to the full mode index space $n$. -/
noncomputable def regularModeLift {σ n : Type*} (lam : n → ℂ)
    (c : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ) : σ × (Fin 2 × n) → ℂ :=
  fun y ↦ if hy : lam y.2.2 ≠ 0 then c (y.1, (y.2.1, ⟨y.2.2, hy⟩)) else 0

theorem regularModeLift_def {σ n : Type*} (lam : n → ℂ)
    (c : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ) :
    regularModeLift lam c =
      fun y ↦ if hy : lam y.2.2 ≠ 0 then c (y.1, (y.2.1, ⟨y.2.2, hy⟩)) else 0 := by rfl

@[simp, grind =]
theorem regularModeLift_apply {σ n : Type*} (lam : n → ℂ)
    (c : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ) (y : σ × (Fin 2 × n)) :
    regularModeLift lam c y =
      if hy : lam y.2.2 ≠ 0 then c (y.1, (y.2.1, ⟨y.2.2, hy⟩)) else 0 := by rfl

private lemma l2_opNorm_mulVec_le {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₂ ℂ) (x : EuclideanSpace ℂ m₂) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm x
  rwa [← Matrix.l2_opNorm_def] at h

private lemma aeval_conj_matrix {m : Type*} [Fintype m] [DecidableEq m]
    {C B Q : Matrix m m ℂ} (hQ : IsUnit Q) (hCB : C = Q * B * Q⁻¹) (p : Polynomial ℂ) :
    Polynomial.aeval C p = Q * Polynomial.aeval B p * Q⁻¹ := by
  have hQinv : Q⁻¹ * Q = 1 :=
    Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  have hQQinv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  have hpow : ∀ k : ℕ, C ^ k = Q * B ^ k * Q⁻¹ := by
    intro k
    induction k with
    | zero => simp [hQQinv]
    | succ k ih =>
        calc
          C ^ (k + 1) = C ^ k * C := pow_succ C k
          _ = (Q * B ^ k * Q⁻¹) * (Q * B * Q⁻¹) := by rw [ih, hCB]
          _ = Q * B ^ k * (Q⁻¹ * Q) * B * Q⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Q * (B ^ k * B) * Q⁻¹ := by rw [hQinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q * B ^ (k + 1) * Q⁻¹ := by rw [pow_succ]
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ hp₁ hp₂
    simp only [map_add, hp₁, hp₂, Matrix.mul_add, Matrix.add_mul]
  · intro k a
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow k, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]

private lemma aeval_diagonal_matrix {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun y ↦ p.eval (d y)) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ hp₁ hp₂
    simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  · intro k a
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Polynomial.eval_monomial]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [Matrix.diagonal_pow]
    · simp [Matrix.diagonal_pow, hxy]

private lemma aeval_toEuclideanLin_ofLp {m : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix m m ℂ) (p : Polynomial ℂ) (v : EuclideanSpace ℂ m) :
    (Polynomial.aeval C.toEuclideanLin p v).ofLp = Polynomial.aeval C p *ᵥ v.ofLp := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ hp₁ hp₂
    rw [map_add, map_add, LinearMap.add_apply, WithLp.ofLp_add, hp₁, hp₂, Matrix.add_mulVec]
  · intro k a
    have hpow : ∀ r : ℕ, ((C.toEuclideanLin ^ r) v).ofLp = (C ^ r) *ᵥ v.ofLp := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
          rw [pow_succ', pow_succ']
          change (C.toEuclideanLin ((C.toEuclideanLin ^ r) v)).ofLp = (C * C ^ r) *ᵥ v.ofLp
          rw [← Matrix.mulVec_mulVec, ← ih]
          rfl
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one]
    change (a • ((C.toEuclideanLin ^ k) v)).ofLp = ((a • (1 : Matrix m m ℂ)) * C ^ k) *ᵥ v.ofLp
    rw [WithLp.ofLp_smul, hpow k, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]

private lemma blockDiagonal_modePrecond_mulVec_regularModeLift {σ n : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype n] [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ)
    (lam : n → ℂ) (c : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ) :
    let e := globalBlockEquiv σ n
    (Matrix.blockDiagonal (fun k : n ↦ modePrecondBlock A tildeA ht (lam k))).submatrix
        e.symm e.symm *ᵥ regularModeLift lam c =
      regularModeLift lam (regularModeBlockOperator A tildeA ht lam *ᵥ c) := by
  intro e
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, regularModeLift_apply,
    Matrix.blockDiagonal_apply]
  rw [Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type_right]
  by_cases hx : lam x.2.2 = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c' _ ↦
      Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hk : x.2.2 = k
    · subst hk
      simp [hx]
    · have hne : (e.symm x).2 ≠ (e.symm (i, (c', k))).2 := by simp [e, hk]
      simp [hne]
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceDIte, regularModeBlockOperator_apply]
    rw [Finset.sum_eq_single x.2.2]
    · rw [Finset.sum_eq_single (⟨x.2.2, hx⟩ : {k : n // lam k ≠ 0})]
      · refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag_eq :
            modePrecondBlock A tildeA ht (lam x.2.2) =
              Matrix.fromBlocks (paramSystemMatrix A tildeA (waveTheta ht (lam x.2.2))) 0 0
                (paramSystemMatrix A tildeA (-waveTheta ht (lam x.2.2))) :=
          modePrecondBlock_of_ne_zero A tildeA ht hx
        have heq_idx : (e.symm x).2 = (e.symm (i, (c', x.2.2))).2 := by simp [e]
        have hlam_ic : (e.symm (i, (c', x.2.2))).2 = x.2.2 := by simp [e]
        simp only [heq_idx, ↓reduceIte, hlam_ic, hx, ne_eq, not_false_eq_true, ↓reduceDIte]
        rw [hdiag_eq]
        simp only [e, globalBlockEquiv_symm_apply, Matrix.blockDiagonal_apply_eq]
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        have hne :
            ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm (x.1, (x.2.1, ⟨x.2.2, hx⟩))).2 ≠
              ((globalBlockEquiv σ {k : n // lam k ≠ 0}).symm (i, (c', k'))).2 := by
          simp [hk'.symm]
        rw [Matrix.blockDiagonal_apply_ne _ _ _ hne, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro k _ hk
      refine Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (e.symm x).2 ≠ (e.symm (i, (c', k))).2 := by simp [e, hk.symm]
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma aeval_blockDiagonal_modePrecond_mulVec_regularModeLift {σ n : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype n] [DecidableEq n] (A tildeA : Matrix σ σ ℂ) (ht : ℂ)
    (lam : n → ℂ) (c : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ) (p : Polynomial ℂ) :
    let e := globalBlockEquiv σ n
    let B := (Matrix.blockDiagonal (fun k : n ↦ modePrecondBlock A tildeA ht (lam k))).submatrix
      e.symm e.symm
    Polynomial.aeval B p *ᵥ regularModeLift lam c =
      regularModeLift lam (Polynomial.aeval (regularModeBlockOperator A tildeA ht lam) p *ᵥ c) := by
  intro e B
  have hpow : ∀ k : ℕ, (B ^ k) *ᵥ regularModeLift lam c =
      regularModeLift lam ((regularModeBlockOperator A tildeA ht lam ^ k) *ᵥ c) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
        exact blockDiagonal_modePrecond_mulVec_regularModeLift A tildeA ht lam _
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ hp₁ hp₂
    simp only [map_add, Matrix.add_mulVec, hp₁, hp₂]
    ext x
    by_cases hx : lam x.2.2 = 0 <;> simp [regularModeLift_apply, hx]
  · intro k a
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hpow k]
    ext x
    by_cases hx : lam x.2.2 = 0 <;> simp [regularModeLift_apply, hx]

private lemma norm_regularModeLift_sq {σ n : Type*} [Fintype σ] [Fintype n] (lam : n → ℂ)
    (w : EuclideanSpace ℂ (σ × (Fin 2 × {k : n // lam k ≠ 0}))) :
    ‖(WithLp.toLp 2 (regularModeLift lam w.ofLp) : EuclideanSpace ℂ (σ × (Fin 2 × n)))‖ ^ 2 =
      ‖w‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type_right]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : n ↦ lam k ≠ 0)]
  have hzero :
      ∑ k ∈ Finset.univ.filter (fun k : n ↦ ¬ lam k ≠ 0),
        ∑ c : Fin 2, ∑ i : σ,
          ‖(WithLp.toLp 2 (regularModeLift lam w.ofLp)).ofLp (i, (c, k))‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun c _ ↦
      Finset.sum_eq_zero fun i _ ↦ ?_
    have hk0 : lam k = 0 := by simpa using (Finset.mem_filter.mp hk).2
    simp [regularModeLift_apply, hk0]
  rw [hzero, add_zero]
  rw [Finset.sum_subtype (Finset.univ.filter fun k : n ↦ lam k ≠ 0) (p := fun k : n ↦ lam k ≠ 0)
    (fun k ↦ by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  simp [regularModeLift_apply, k.2]

private lemma modalScalingFactor_if_eq_zero {n : Type*} [Finite n] (lam : n → ℂ)
    [Nonempty {k : n // lam k ≠ 0}] :
    modalScalingFactor (fun k ↦ if lam k = 0 then (1 : ℂ) else lam k) =
      modalScalingFactor (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) := by
  let lamReg : n → ℂ := fun k ↦ if lam k = 0 then 1 else lam k
  have hReg : ∀ k : n, lamReg k ≠ 0 := fun k ↦ by by_cases hk : lam k = 0 <;> simp [lamReg, hk]
  obtain ⟨k₀⟩ := ‹Nonempty {k : n // lam k ≠ 0}›
  have : Nonempty n := ⟨k₀.1⟩
  have hsup1 :
      sSup (Set.range fun k : n ↦ ‖modeTransformTwo (lamReg k)‖) =
        sSup (Set.range fun k : {k : n // lam k ≠ 0} ↦ ‖modeTransformTwo (lam k.1)‖) := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
    · rintro _ ⟨k, rfl⟩
      dsimp only
      by_cases hk : lam k = 0
      · have hk0_pos : 0 < min 1 (Real.sqrt ‖lam k₀.1‖) :=
          lt_min zero_lt_one (Real.sqrt_pos.mpr (norm_pos_iff.mpr k₀.2))
        have hle1 : ‖modeTransformTwo (lamReg k)‖ ≤ ‖modeTransformTwo (lam k₀.1)‖ := by
          simp only [lamReg, hk, ↓reduceIte, l2_opNorm_modeTransformTwo one_ne_zero, norm_one,
            Real.sqrt_one, min_self, div_one, l2_opNorm_modeTransformTwo k₀.2]
          exact (le_div_iff₀ hk0_pos).mpr
            (mul_le_of_le_one_right (Real.sqrt_nonneg _) (min_le_left _ _))
        exact hle1.trans (le_csSup (Set.finite_range _).bddAbove ⟨k₀, rfl⟩)
      · have heq : ‖modeTransformTwo (lamReg k)‖ = ‖modeTransformTwo (lam k)‖ := by
          simp [lamReg, hk]
        rw [heq]
        exact le_csSup (Set.finite_range fun j : {k : n // lam k ≠ 0} ↦
          ‖modeTransformTwo (lam j.1)‖).bddAbove ⟨⟨k, hk⟩, rfl⟩
    · rintro _ ⟨k, rfl⟩
      dsimp only
      have heq : ‖modeTransformTwo (lam k.1)‖ = ‖modeTransformTwo (lamReg k.1)‖ := by
        simp [lamReg, k.2]
      rw [heq]
      exact le_csSup (Set.finite_range fun j : n ↦ ‖modeTransformTwo (lamReg j)‖).bddAbove
        ⟨k.1, rfl⟩
  have hsup2 :
      sSup (Set.range fun k : n ↦ ‖(modeTransformTwo (lamReg k))⁻¹‖) =
        sSup (Set.range fun k : {k : n // lam k ≠ 0} ↦ ‖(modeTransformTwo (lam k.1))⁻¹‖) := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
    · rintro _ ⟨k, rfl⟩
      dsimp only
      by_cases hk : lam k = 0
      · have hle2 : ‖(modeTransformTwo (lamReg k))⁻¹‖ ≤ ‖(modeTransformTwo (lam k₀.1))⁻¹‖ := by
          simp only [lamReg, hk, ↓reduceIte, l2_opNorm_inv_modeTransformTwo one_ne_zero, norm_one,
            Real.sqrt_one, max_self, mul_one, l2_opNorm_inv_modeTransformTwo k₀.2]
          exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
        exact hle2.trans (le_csSup (Set.finite_range _).bddAbove ⟨k₀, rfl⟩)
      · have heq : ‖(modeTransformTwo (lamReg k))⁻¹‖ = ‖(modeTransformTwo (lam k))⁻¹‖ := by
          simp [lamReg, hk]
        rw [heq]
        exact le_csSup (Set.finite_range fun j : {k : n // lam k ≠ 0} ↦
          ‖(modeTransformTwo (lam j.1))⁻¹‖).bddAbove ⟨⟨k, hk⟩, rfl⟩
    · rintro _ ⟨k, rfl⟩
      dsimp only
      have heq : ‖(modeTransformTwo (lam k.1))⁻¹‖ = ‖(modeTransformTwo (lamReg k.1))⁻¹‖ := by
        simp [lamReg, k.2]
      rw [heq]
      exact le_csSup (Set.finite_range fun j : n ↦ ‖(modeTransformTwo (lamReg j))⁻¹‖).bddAbove
        ⟨k.1, rfl⟩
  rw [← mul_sup_modeTransformTwo_eq_modalScalingFactor hReg,
    ← mul_sup_modeTransformTwo_eq_modalScalingFactor (fun k : {k : n // lam k ≠ 0} ↦ k.2),
    hsup1, hsup2]

private lemma globalSimilarityMatrix_mulVec_regularModeLift_eq {σ n : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) (lam : n → ℂ)
    (c : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ) :
    let lamReg : n → ℂ := fun k ↦ if lam k = 0 then 1 else lam k
    globalSimilarityMatrix (σ := σ) V lam *ᵥ regularModeLift lam c =
      globalSimilarityMatrix (σ := σ) V lamReg *ᵥ regularModeLift lam c := by
  intro lamReg
  let G : Matrix (σ × (Fin 2 × n)) ((σ ⊕ σ) × n) ℂ :=
    (1 : Matrix ((σ ⊕ σ) × n) ((σ ⊕ σ) × n) ℂ).submatrix (globalBlockEquiv σ n).symm id
  have hz : ∀ k : n, lam k = 0 → ∀ i : σ ⊕ σ, (Gᵀ *ᵥ regularModeLift lam c) (i, k) = 0 := by
    intro k hk i
    simp only [G, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : (globalBlockEquiv σ n).symm y = (i, k)
    · have hy2 : y.2.2 = k := by simpa using congr_arg Prod.snd hy
      simp [regularModeLift_apply, hy2, hk]
    · simp only [hy, ↓reduceIte, zero_mul]
  have hblock : ∀ (D : n → Matrix (σ × Fin 2) (σ ⊕ σ) ℂ) (v : (σ ⊕ σ) × n → ℂ)
      (i : σ × Fin 2) (k : n),
      (Matrix.blockDiagonal D *ᵥ v) (i, k) = ∑ j : σ ⊕ σ, D k i j * v (j, k) := by
    intro D v i k
    simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk'.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [globalSimilarityMatrix_def, globalSimilarityMatrix_def]
  change (stageWaveBlockLift σ V * modePermMatrix ℂ σ n *
      Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (σ := σ) (lam k)) * Gᵀ) *ᵥ
        regularModeLift lam c =
    (stageWaveBlockLift σ V * modePermMatrix ℂ σ n *
      Matrix.blockDiagonal (fun k : n ↦ localModeSimilarity (σ := σ) (lamReg k)) * Gᵀ) *ᵥ
        regularModeLift lam c
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  congr 2
  ext ⟨i, k⟩
  rw [hblock, hblock]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h0 : lam k = 0
  · simp [hz k h0 j]
  · simp [lamReg, h0]

/-- **Section 3 invariant-subspace deflated GMRES residual bound on $\mathcal{P}^{-1}\mathcal{T}$**:
for any diagonalizable spatial pencil $\{M, E\}$ with spatial eigenvector matrix $V$ (including
mixed singular $\lambda_k = 0$ and regular $\lambda_k \neq 0$ modes), whenever the initial residual
$r_0 = b - \mathcal{P}^{-1}\mathcal{T} x_0$ lies in the regular invariant subspace
$\mathrm{range}(\mathcal{Q} J_{\mathrm{reg}})$ induced by $\{k : n \mid \lambda_k \neq 0\}$, the
relative GMRES residual of the full preconditioned operator $\mathcal{P}^{-1}\mathcal{T}$
satisfies the deflated minimax bound with constant
$\kappa_2(V) \cdot \mathrm{modalScalingFactor}(\lambda|_{\mathrm{reg}}) \cdot
(\sup_{k \in \mathrm{reg}} \max(\Vert S_{k,+} \Vert_2, \Vert S_{k,-} \Vert_2))
(\sup_{k \in \mathrm{reg}} \max(\Vert S_{k,+}^{-1} \Vert_2, \Vert S_{k,-}^{-1} \Vert_2))$. -/
theorem invariantSubspace_deflated_preconditioned_gmres_residual_div_le {σ n : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype n] [DecidableEq n]
    {M E U V : Matrix n n ℂ} {lamM lamE : n → ℂ} {ht : ℂ} {A tildeA : Matrix σ σ ℂ}
    (h : IsPencilDiagonalization M E U V lamM lamE) (hM : ∀ k, lamM k ≠ 0)
    (hP : IsUnit (irkPreconditioner M E ht tildeA))
    (hT : IsUnit (irkStageMatrix M E ht A))
    [Nonempty {k : n // genEigenvalue lamM lamE k ≠ 0}]
    {Spos Sneg : {k : n // genEigenvalue lamM lamE k ≠ 0} → Matrix σ σ ℂ}
    {dpos dneg : {k : n // genEigenvalue lamM lamE k ≠ 0} → σ → ℂ}
    (hS : ∀ k, IsUnit (Spos k) ∧ IsUnit (Sneg k))
    (hdiagPos : ∀ k : {k : n // genEigenvalue lamM lamE k ≠ 0},
      paramSystemMatrix A tildeA (waveTheta ht (genEigenvalue lamM lamE k.1)) =
        Spos k * Matrix.diagonal (dpos k) * (Spos k)⁻¹)
    (hdiagNeg : ∀ k : {k : n // genEigenvalue lamM lamE k ≠ 0},
      paramSystemMatrix A tildeA (-waveTheta ht (genEigenvalue lamM lamE k.1)) =
        Sneg k * Matrix.diagonal (dneg k) * (Sneg k)⁻¹)
    (b x₀ : EuclideanSpace ℂ (σ × (Fin 2 × n)))
    (hr₀ : ((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b x₀ ≠ 0)
    (hr₀_mem : ∃ c₀, (((irkPreconditioner M E ht tildeA)⁻¹ *
        irkStageMatrix M E ht A).linearResidual b x₀).ofLp =
      globalSimilarityMatrix V (genEigenvalue lamM lamE) *ᵥ
        regularModeLift (genEigenvalue lamM lamE) c₀)
    (ℓ : ℕ) :
    ‖((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b
        (((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).gmresIterate b x₀ ℓ)‖ /
      ‖((irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A).linearResidual b x₀‖ ≤
      (V.l2CondNumber *
          modalScalingFactor (fun k : {k : n // genEigenvalue lamM lamE k ≠ 0} ↦
            genEigenvalue lamM lamE k.1) *
          (sSup (Set.range fun k ↦ max ‖Spos k‖ ‖Sneg k‖) *
            sSup (Set.range fun k ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖))) *
        discreteMinimaxValue
          (fun y : σ × (Fin 2 × {k : n // genEigenvalue lamM lamE k ≠ 0}) ↦
            Sum.elim (dpos ((globalBlockEquiv σ {k : n // genEigenvalue lamM lamE k ≠ 0}).symm y).2)
              (dneg ((globalBlockEquiv σ {k : n // genEigenvalue lamM lamE k ≠ 0}).symm y).2)
              ((globalBlockEquiv σ {k : n // genEigenvalue lamM lamE k ≠ 0}).symm y).1) ℓ := by
  let lam := genEigenvalue lamM lamE
  let C := (irkPreconditioner M E ht tildeA)⁻¹ * irkStageMatrix M E ht A
  let e := globalBlockEquiv σ {k : n // lam k ≠ 0}
  let dreg : σ × (Fin 2 × {k : n // lam k ≠ 0}) → ℂ := fun y ↦
    Sum.elim (dpos (e.symm y).2) (dneg (e.symm y).2) (e.symm y).1
  have hC : IsUnit C := isUnit_irkPreconditioner_inv_mul hP hT
  obtain ⟨⟨p, hp_mem, hp_eq⟩, -⟩ := isLeast_discreteMinimaxValue dreg ℓ
  have hgmres_opt := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hC b x₀ ℓ).2
    ⟨p, hp_mem, rfl⟩
  rw [← C.linearResidual_def b (C.gmresIterate b x₀ ℓ), ← C.linearResidual_def b x₀] at hgmres_opt
  set r₀ := C.linearResidual b x₀
  obtain ⟨c₀, hc₀⟩ := hr₀_mem
  let Q := globalSimilarityMatrix (σ := σ) V lam
  have hQ : IsUnit Q := isUnit_globalSimilarityMatrix h.isUnit_right lam
  let B := (Matrix.blockDiagonal (fun k : n ↦ modePrecondBlock A tildeA ht (lam k))).submatrix
    (globalBlockEquiv σ n).symm (globalBlockEquiv σ n).symm
  have hCB : C = Q * B * Q⁻¹ := irkPreconditioner_inv_mul_irkStageMatrix_mixed_eq_conj h hM hP
  let Creg_blk := regularModeBlockOperator A tildeA ht lam
  let Sstg := globalStageEigenvectorMatrix Spos Sneg
  have hSstg : IsUnit Sstg := isUnit_globalStageEigenvectorMatrix hS
  have hCreg_diag : Creg_blk = Sstg * Matrix.diagonal dreg * Sstg⁻¹ :=
    regularModeBlockOperator_eq_diag hS hdiagPos hdiagNeg
  let v_diag : EuclideanSpace ℂ (σ × (Fin 2 × {k : n // lam k ≠ 0})) :=
    WithLp.toLp 2 (Sstg *ᵥ (Matrix.diagonal (fun y ↦ p.eval (dreg y)) *ᵥ (Sstg⁻¹ *ᵥ c₀)))
  have haeval_r₀ : (Polynomial.aeval C.toEuclideanLin p r₀).ofLp =
      Q *ᵥ regularModeLift lam v_diag.ofLp := by
    rw [aeval_toEuclideanLin_ofLp, aeval_conj_matrix hQ hCB p, hc₀]
    have hQinv_Q : Q⁻¹ * Q = 1 :=
      Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
    calc
      (Q * Polynomial.aeval B p * Q⁻¹) *ᵥ (Q *ᵥ regularModeLift lam c₀)
        = Q *ᵥ (Polynomial.aeval B p *ᵥ ((Q⁻¹ * Q) *ᵥ regularModeLift lam c₀)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Q *ᵥ (Polynomial.aeval B p *ᵥ regularModeLift lam c₀) := by
          rw [hQinv_Q, Matrix.one_mulVec]
      _ = Q *ᵥ regularModeLift lam (Polynomial.aeval Creg_blk p *ᵥ c₀) := by
          rw [aeval_blockDiagonal_modePrecond_mulVec_regularModeLift]
      _ = Q *ᵥ regularModeLift lam v_diag.ofLp := by
          rw [aeval_conj_matrix hSstg hCreg_diag p, aeval_diagonal_matrix]
          simp only [v_diag, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rfl
  let w_in : EuclideanSpace ℂ (σ × (Fin 2 × {k : n // lam k ≠ 0})) := WithLp.toLp 2 c₀
  let u_diag : EuclideanSpace ℂ (σ × (Fin 2 × {k : n // lam k ≠ 0})) :=
    WithLp.toLp 2 (Matrix.diagonal (fun y ↦ p.eval (dreg y)) *ᵥ (Sstg⁻¹ *ᵥ w_in.ofLp))
  have hv_norm : ‖v_diag‖ ≤ ‖Sstg‖ * ‖u_diag‖ := l2_opNorm_mulVec_le Sstg u_diag
  have hmin_nonneg : 0 ≤ discreteMinimaxValue dreg ℓ := discreteMinimaxValue_nonneg dreg ℓ
  have hu_norm : ‖u_diag‖ ≤ discreteMinimaxValue dreg ℓ * ‖Sstg⁻¹‖ * ‖w_in‖ := by
    have hSinv_norm : ‖WithLp.toLp 2 (Sstg⁻¹ *ᵥ w_in.ofLp)‖ ≤ ‖Sstg⁻¹‖ * ‖w_in‖ :=
      l2_opNorm_mulVec_le Sstg⁻¹ w_in
    have hdiag_norm : ‖u_diag‖ ≤
        discreteMinimaxValue dreg ℓ * ‖WithLp.toLp 2 (Sstg⁻¹ *ᵥ w_in.ofLp)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmin_nonneg (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hentry : u_diag.ofLp y = p.eval (dreg y) * (Sstg⁻¹ *ᵥ w_in.ofLp) y := by
        simp [u_diag, Matrix.mulVec_diagonal]
      have heval_le : ‖p.eval (dreg y)‖ ≤ discreteMinimaxValue dreg ℓ := by
        rw [← hp_eq, polyMaxOnDiscrete_def]
        exact le_csSup (Set.finite_range _).bddAbove ⟨y, rfl⟩
      rw [hentry, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) heval_le 2) (sq_nonneg _)
    calc
      ‖u_diag‖ ≤ discreteMinimaxValue dreg ℓ * ‖WithLp.toLp 2 (Sstg⁻¹ *ᵥ w_in.ofLp)‖ := hdiag_norm
      _ ≤ discreteMinimaxValue dreg ℓ * (‖Sstg⁻¹‖ * ‖w_in‖) :=
          mul_le_mul_of_nonneg_left hSinv_norm hmin_nonneg
      _ = discreteMinimaxValue dreg ℓ * ‖Sstg⁻¹‖ * ‖w_in‖ := by ring
  let lamReg : n → ℂ := fun k ↦ if lam k = 0 then 1 else lam k
  have hlamReg : ∀ k : n, lamReg k ≠ 0 := fun k ↦ by by_cases hk : lam k = 0 <;> simp [lamReg, hk]
  let Qreg := globalSimilarityMatrix (σ := σ) V lamReg
  have hQreg : IsUnit Qreg := isUnit_globalSimilarityMatrix h.isUnit_right lamReg
  obtain ⟨k₀⟩ := ‹Nonempty {k : n // lam k ≠ 0}›
  have : Nonempty n := ⟨k₀.1⟩
  have hQreg_cond : Qreg.l2CondNumber ≤ V.l2CondNumber * modalScalingFactor lamReg :=
    l2CondNumber_globalSimilarityMatrix_le V hlamReg
  have hQreg_modal : modalScalingFactor lamReg =
      modalScalingFactor (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) :=
    modalScalingFactor_if_eq_zero lam
  have hw_in_norm : ‖w_in‖ ≤ ‖Qreg⁻¹‖ * ‖r₀‖ := by
    have hlift_eq : regularModeLift lam c₀ = Qreg⁻¹ *ᵥ r₀.ofLp := by
      have hr₀' : r₀.ofLp = Qreg *ᵥ regularModeLift lam c₀ :=
        hc₀.trans (globalSimilarityMatrix_mulVec_regularModeLift_eq V lam c₀)
      have hinv_mul : Qreg⁻¹ * Qreg = 1 :=
        Matrix.nonsing_inv_mul Qreg ((Matrix.isUnit_iff_isUnit_det Qreg).mp hQreg)
      calc
        regularModeLift lam c₀ = (Qreg⁻¹ * Qreg) *ᵥ regularModeLift lam c₀ := by
            rw [hinv_mul, Matrix.one_mulVec]
        _ = Qreg⁻¹ *ᵥ r₀.ofLp := by rw [← Matrix.mulVec_mulVec, ← hr₀']
    have hnorm_lift : ‖(WithLp.toLp 2 (regularModeLift lam w_in.ofLp) :
        EuclideanSpace ℂ (σ × (Fin 2 × n)))‖ = ‖w_in‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_regularModeLift_sq lam w_in)
    have hlift_vec : Qreg⁻¹.toEuclideanLin r₀ =
        WithLp.toLp 2 (regularModeLift lam w_in.ofLp) :=
      WithLp.ofLp_injective 2 hlift_eq.symm
    have hle := l2_opNorm_mulVec_le Qreg⁻¹ r₀
    rwa [hlift_vec, hnorm_lift] at hle
  have haeval_norm : ‖Polynomial.aeval C.toEuclideanLin p r₀‖ ≤ ‖Qreg‖ * ‖v_diag‖ := by
    have hJ : ‖(WithLp.toLp 2 (regularModeLift lam v_diag.ofLp) :
        EuclideanSpace ℂ (σ × (Fin 2 × n)))‖ = ‖v_diag‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_regularModeLift_sq lam v_diag)
    have haeval' : Polynomial.aeval C.toEuclideanLin p r₀ =
        Qreg.toEuclideanLin (WithLp.toLp 2 (regularModeLift lam v_diag.ofLp)) := by
      apply WithLp.ofLp_injective 2
      exact haeval_r₀.trans (globalSimilarityMatrix_mulVec_regularModeLift_eq V lam v_diag.ofLp)
    have hle := l2_opNorm_mulVec_le Qreg (WithLp.toLp 2 (regularModeLift lam v_diag.ofLp))
    rwa [← haeval', hJ] at hle
  have hSstg_cond := l2CondNumber_globalStageEigenvectorMatrix hS
  have hr₀_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀
  refine (div_le_iff₀ hr₀_pos).mpr ?_
  calc
    ‖C.linearResidual b (C.gmresIterate b x₀ ℓ)‖
      ≤ ‖Polynomial.aeval C.toEuclideanLin p r₀‖ := hgmres_opt
    _ ≤ ‖Qreg‖ * ‖v_diag‖ := haeval_norm
    _ ≤ ‖Qreg‖ * (‖Sstg‖ * ‖u_diag‖) :=
        mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
    _ ≤ ‖Qreg‖ * (‖Sstg‖ * (discreteMinimaxValue dreg ℓ * ‖Sstg⁻¹‖ * (‖Qreg⁻¹‖ * ‖r₀‖))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          (norm_nonneg _)
        exact hu_norm.trans (mul_le_mul_of_nonneg_left hw_in_norm (by positivity))
    _ = Qreg.l2CondNumber * Sstg.l2CondNumber * discreteMinimaxValue dreg ℓ * ‖r₀‖ := by
        rw [Matrix.l2CondNumber_def Qreg, Matrix.l2CondNumber_def Sstg]; ring
    _ ≤ (V.l2CondNumber * modalScalingFactor (fun k : {k : n // lam k ≠ 0} ↦ lam k.1) *
          (sSup (Set.range fun k ↦ max ‖Spos k‖ ‖Sneg k‖) *
            sSup (Set.range fun k ↦ max ‖(Spos k)⁻¹‖ ‖(Sneg k)⁻¹‖))) *
          discreteMinimaxValue dreg ℓ * ‖r₀‖ := by
        rw [← hSstg_cond, ← hQreg_modal]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hQreg_cond (Matrix.l2CondNumber_nonneg _))
          hmin_nonneg) (norm_nonneg _)

end Papers.arxiv_2609_34620
