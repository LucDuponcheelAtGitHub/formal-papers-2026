module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2604_23436.AcceleratedSketching

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Matrix Perturbation Bounds and Acceleration Parameter Lipschitz Estimates

This module formalizes the deterministic matrix-analytic perturbation bounds and Lipschitz
continuity estimates for online Newton methods with Nesterov's accelerated sketching
(`arXiv:2604.23436v2`), proved under standard Lean axioms:

1. **Sketch projection matrix continuity (Appendix B.1, Lemma B.1)**: equal-rank orthogonal
   projector norm symmetry `‖(1 - Q) * P‖ = ‖(1 - P) * Q‖`, the inverse-norm perturbation bound
   `‖(B₁ * S).rangeProjector - (B₂ * S).rangeProjector‖ ≤
     2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖`,
   the identity `‖B₂⁻¹‖ = 1 / B₂.minSingularValue`, and the minimum-singular-value form for
   `sketchProj B₁ S - sketchProj B₂ S`.
2. **Matrix inverse and square-root Lipschitz bounds (Appendix B.1–B.2, Lemma B.2)**: for symmetric
   matrices `Z₁, Z₂` satisfying `γ_S • 1 ≤ Zᵢ` with `0 < γ_S`,
   - `‖Z₁⁻¹ - Z₂⁻¹‖ ≤ (1 / γ_S ^ 2) * ‖Z₁ - Z₂‖`,
   - `‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖ ≤ (1 / (2 * Real.sqrt γ_S)) * ‖Z₁ - Z₂‖`, and
   - `‖(CFC.sqrt Z₁)⁻¹ - (CFC.sqrt Z₂)⁻¹‖ ≤ (1 / (2 * γ_S ^ ((3 : ℝ) / 2))) * ‖Z₁ - Z₂‖`.
3. **Lipschitz continuity of acceleration parameters (Appendix B.1)**: Weyl's perturbation bound
   `|λ_min(Z₁) - λ_min(Z₂)| ≤ ‖Z₁ - Z₂‖`, perturbation bound for `paramNu`, and explicit Lipschitz
   constants for `(μ, ν) ↦ (paramAlpha, paramBeta, paramGamma)` on `[γ_S, 1] × [1, 1 / γ_S]`.

## Source correspondence

- Appendix B.1 (`appendix.tex`, lines 567–652): `norm_rangeProjector_mul_sub_le`,
  `norm_sketchProj_sub_le`, `abs_minEigenvalue_sub_le_norm`, `abs_paramNu_sub_le`,
  `abs_paramGamma_sub_le`, `abs_paramBeta_sub_le`, `abs_paramAlpha_sub_le`.
- Appendix B.2 (`appendix.tex`, lines 608–738): `norm_inv_sub_inv_le`,
  `norm_cfcSqrt_sub_cfcSqrt_le`, `norm_inv_cfcSqrt_sub_inv_cfcSqrt_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Sketch Projection Matrix Continuity (Appendix B.1, Lemma B.1) -/

section SketchProjectionContinuity

variable {d s : ℕ}

/-- For any rectangular real matrix `A`, `(Aᵀ * A).pinv * Aᵀ` is a least-squares `{1,3}`-inverse
of `A`. -/
private lemma isLeastSquaresInverse_pinv_transpose_mul_self (A : Matrix (Fin d) (Fin s) ℝ) :
    A.IsLeastSquaresInverse ((Aᵀ * A).pinv * Aᵀ) := by
  set G : Matrix (Fin s) (Fin d) ℝ := (Aᵀ * A).pinv * Aᵀ
  have hAtA_symm : (Aᵀ * A).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A
  have hpinv_symm : (Aᵀ * A).pinv.IsHermitian := by
    rw [IsHermitian, ← pinv_conjTranspose, hAtA_symm.eq]
  have hAG_symm : (A * G).IsHermitian := by
    dsimp [G]
    rw [← Matrix.mul_assoc, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_mul_conjTranspose A hpinv_symm
  have hAt_AGA : Aᵀ * (A * G * A - A) = 0 := by
    dsimp [G]
    calc Aᵀ * (A * ((Aᵀ * A).pinv * Aᵀ) * A - A)
        = (Aᵀ * A) * (Aᵀ * A).pinv * (Aᵀ * A) - Aᵀ * A := by
            rw [Matrix.mul_sub]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [mul_pinv_mul_self (Aᵀ * A), sub_self]
  have hAGA_fac : A * G * A - A = A * (G * A - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hAGA_sq : (A * G * A - A)ᴴ * (A * G * A - A) = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    calc (A * G * A - A)ᵀ * (A * G * A - A)
        = (A * (G * A - 1))ᵀ * (A * G * A - A) := by rw [← hAGA_fac]
      _ = (G * A - 1)ᵀ * (Aᵀ * (A * G * A - A)) := by
            rw [transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hAt_AGA, Matrix.mul_zero]
  exact ⟨sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hAGA_sq), hAG_symm⟩

/-- Normal-equation representation of the orthogonal range projector: for any rectangular real
matrix `A`, `A * (Aᵀ * A).pinv * Aᵀ = A.rangeProjector`. -/
theorem mul_pinv_transpose_mul_self_mul_transpose (A : Matrix (Fin d) (Fin s) ℝ) :
    A * (Aᵀ * A).pinv * Aᵀ = A.rangeProjector := by
  rw [rangeProjector_def, Matrix.mul_assoc]
  exact (isLeastSquaresInverse_pinv_transpose_mul_self A).mul_eq (isLeastSquaresInverse_pinv A)

/-- Every real symmetric idempotent matrix `P` is positive semidefinite and satisfies `‖P‖ ≤ 1`. -/
private lemma l2_opNorm_le_one_of_isSymm_idempotent {P : Matrix (Fin d) (Fin d) ℝ}
    (hP_symm : P.IsSymm) (hP_idem : P * P = P) : ‖P‖ ≤ 1 := by
  have hPh : Pᴴ * P = P := by
    rw [conjTranspose_eq_transpose_of_trivial, hP_symm.eq, hP_idem]
  have hsq : ‖P‖ ^ 2 = ‖P‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hPh]
  nlinarith [norm_nonneg P]

/-- The orthogonal range projector `A.rangeProjector` has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_rangeProjector_le_one (A : Matrix (Fin d) (Fin s) ℝ) :
    ‖A.rangeProjector‖ ≤ 1 :=
  l2_opNorm_le_one_of_isSymm_idempotent (isSymm_rangeProjector A) (rangeProjector_mul_self A)

/-- The complementary orthogonal range projector `A.complRangeProjector` has Euclidean operator
norm at most `1`. -/
theorem l2_opNorm_complRangeProjector_le_one (A : Matrix (Fin d) (Fin s) ℝ) :
    ‖A.complRangeProjector‖ ≤ 1 :=
  l2_opNorm_le_one_of_isSymm_idempotent (isSymm_complRangeProjector A)
    (complRangeProjector_mul_self A)

/-- Left multiplication by an invertible matrix preserves matrix rank. -/
private lemma rank_mul_of_isUnit_left {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B)
    (S : Matrix (Fin d) (Fin s) ℝ) : (B * S).rank = S.rank := by
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  refine le_antisymm (rank_mul_le_right B S) ?_
  have hS : B⁻¹ * (B * S) = S := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul B hdet, Matrix.one_mul]
  simpa only [hS] using rank_mul_le_right B⁻¹ (B * S)

/-- The rank of `A.rangeProjector` equals the rank of `A`. -/
private lemma rank_rangeProjector (A : Matrix (Fin d) (Fin s) ℝ) :
    A.rangeProjector.rank = A.rank := by
  rw [rangeProjector_def]
  exact (isMoorePenroseInverse_pinv A).isInnerInverse.rank_mul_left

private lemma dotProduct_mulVec_of_isSymm {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (x y : Fin d → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (M *ᵥ y) := by
  rw [← hM.eq, ← vecMul_transpose, ← dotProduct_mulVec, transpose_transpose, hM.eq]

/-- For symmetric idempotent matrices `P, Q : Matrix (Fin d) (Fin d) ℝ` with `P.rank ≤ Q.rank`,
`‖(1 - Q) * P‖ ≤ ‖(1 - P) * Q‖`. -/
private lemma opNorm_one_sub_mul_le_of_rank_le {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) (hQs : Q.IsSymm) (hQi : Q * Q = Q)
    (hrank : P.rank ≤ Q.rank) :
    ‖(1 - Q) * P‖ ≤ ‖(1 - P) * Q‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : (1 - Q) * P = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact norm_nonneg _
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  set A : Matrix (Fin d) (Fin d) ℝ := (1 - Q) * P
  set B : Matrix (Fin d) (Fin d) ℝ := (1 - P) * Q
  have h1Qs : (1 - Q).IsSymm := isSymm_one.sub hQs
  have h1Qi : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hQi, sub_self, sub_zero]
  have h1Ps : (1 - P).IsSymm := isSymm_one.sub hPs
  have h1Pi : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hPi, sub_self, sub_zero]
  have hAtA : Aᴴ * A = P - P * Q * P := by
    dsimp [A]
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hPs.eq, h1Qs.eq]
    calc P * (1 - Q) * ((1 - Q) * P)
        = P * ((1 - Q) * (1 - Q)) * P := by simp only [Matrix.mul_assoc]
      _ = P * (1 - Q) * P := by rw [h1Qi]
      _ = P - P * Q * P := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPi]
  have hBtB : Bᴴ * B = Q - Q * P * Q := by
    dsimp [B]
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hQs.eq, h1Ps.eq]
    calc Q * (1 - P) * ((1 - P) * Q)
        = Q * ((1 - P) * (1 - P)) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (1 - P) * Q := by rw [h1Pi]
      _ = Q - Q * P * Q := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hQi]
  obtain ⟨v, hv1, heig, hAv⟩ := exists_unit_eigenvector_conjTranspose_mul_self A
  set lam : ℝ := ‖A‖ ^ 2
  by_cases hlam0 : ‖A‖ = 0
  · rw [hlam0]; exact norm_nonneg _
  have hlam_pos : 0 < lam := sq_pos_of_ne_zero hlam0
  have hA_le_one : ‖A‖ ≤ 1 := by
    calc ‖(1 - Q) * P‖ ≤ ‖1 - Q‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (l2_opNorm_le_one_of_isSymm_idempotent h1Qs h1Qi)
          (l2_opNorm_le_one_of_isSymm_idempotent hPs hPi) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hlam_le_one : lam ≤ 1 := by
    dsimp [lam]; nlinarith [norm_nonneg A]
  have heig_vec : (P - P * Q * P) *ᵥ v.ofLp = lam • v.ofLp := by
    have h1 := congrArg (WithLp.ofLp (p := 2)) heig
    rw [hAtA] at h1
    exact h1
  have hPv : P *ᵥ v.ofLp = v.ofLp := by
    have hP_mul : P * (P - P * Q * P) = P - P * Q * P := by
      rw [Matrix.mul_sub, hPi, ← Matrix.mul_assoc P (P * Q) P, ← Matrix.mul_assoc P P Q, hPi]
    have h1 := congrArg (P *ᵥ ·) heig_vec
    rw [mulVec_mulVec, hP_mul, mulVec_smul, heig_vec] at h1
    exact (smul_right_injective _ hlam_pos.ne' h1).symm
  have hPQv : (P * Q) *ᵥ v.ofLp = (1 - lam) • v.ofLp := by
    have h1 : P *ᵥ v.ofLp - (P * Q) *ᵥ (P *ᵥ v.ofLp) = lam • v.ofLp := by
      simpa only [sub_mulVec, mulVec_mulVec, Matrix.mul_assoc] using heig_vec
    rw [hPv] at h1
    calc (P * Q) *ᵥ v.ofLp = v.ofLp - lam • v.ofLp :=
            eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
      _ = (1 - lam) • v.ofLp := by rw [sub_smul, one_smul]
  rcases lt_or_eq_of_le hlam_le_one with hlam_lt | hlam_eq
  · set w : EuclideanSpace ℝ (Fin d) := Q.toEuclideanLin v
    have hBtB_w : (Bᴴ * B) *ᵥ w.ofLp = lam • w.ofLp := by
      rw [hBtB]
      have hQ1 : (Q - Q * P * Q) * Q = Q - Q * (P * Q) := by
        rw [Matrix.sub_mul, hQi, Matrix.mul_assoc Q P Q, Matrix.mul_assoc Q (P * Q) Q,
          Matrix.mul_assoc P Q Q, hQi]
      change (Q - Q * P * Q) *ᵥ (Q *ᵥ v.ofLp) = lam • (Q *ᵥ v.ofLp)
      rw [mulVec_mulVec, hQ1, sub_mulVec, ← mulVec_mulVec v.ofLp Q (P * Q), hPQv, mulVec_smul]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hw_sq : ‖w‖ ^ 2 = 1 - lam := by
      calc ‖w‖ ^ 2 = dotProduct (Q *ᵥ v.ofLp) (Q *ᵥ v.ofLp) := by
              rw [EuclideanSpace.real_norm_sq_eq]; simp [w, dotProduct, sq]
        _ = dotProduct v.ofLp (Q *ᵥ v.ofLp) := by
              rw [dotProduct_mulVec_of_isSymm hQs, mulVec_mulVec, hQi]
        _ = dotProduct (P *ᵥ v.ofLp) (Q *ᵥ v.ofLp) := by rw [hPv]
        _ = dotProduct v.ofLp ((P * Q) *ᵥ v.ofLp) := by
              rw [dotProduct_mulVec_of_isSymm hPs, mulVec_mulVec]
        _ = (1 - lam) * dotProduct v.ofLp v.ofLp := by
              rw [hPQv, dotProduct_smul, smul_eq_mul]
        _ = 1 - lam := by
              have hv_dot : dotProduct v.ofLp v.ofLp = 1 := by
                calc dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
                      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
                  _ = 1 := by rw [hv1, one_pow]
              rw [hv_dot, mul_one]
    have hBw_sq : ‖B.toEuclideanLin w‖ ^ 2 = lam * ‖w‖ ^ 2 := by
      have hB_dot : dotProduct (B *ᵥ w.ofLp) (B *ᵥ w.ofLp) =
          dotProduct w.ofLp ((Bᴴ * B) *ᵥ w.ofLp) := by
        calc dotProduct (B *ᵥ w.ofLp) (B *ᵥ w.ofLp)
            = dotProduct (w.ofLp ᵥ* Bᵀ) (B *ᵥ w.ofLp) := by rw [vecMul_transpose]
          _ = dotProduct w.ofLp (Bᵀ *ᵥ (B *ᵥ w.ofLp)) := (dotProduct_mulVec _ _ _).symm
          _ = dotProduct w.ofLp ((Bᴴ * B) *ᵥ w.ofLp) := by
              rw [mulVec_mulVec, conjTranspose_eq_transpose_of_trivial]
      calc ‖B.toEuclideanLin w‖ ^ 2 = dotProduct (B *ᵥ w.ofLp) (B *ᵥ w.ofLp) := by
              rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
        _ = dotProduct w.ofLp ((Bᴴ * B) *ᵥ w.ofLp) := hB_dot
        _ = dotProduct w.ofLp (lam • w.ofLp) := by rw [hBtB_w]
        _ = lam * dotProduct w.ofLp w.ofLp := by rw [dotProduct_smul, smul_eq_mul]
        _ = lam * ‖w‖ ^ 2 := by
              congr 1; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := by linarith
    have hle_sq : ‖B.toEuclideanLin w‖ ^ 2 ≤ (‖B‖ * ‖w‖) ^ 2 := by
      have h1 : ‖B.toEuclideanLin w‖ ≤ ‖B‖ * ‖w‖ := B.l2_opNorm_mulVec w
      exact sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h1
    rw [hBw_sq, mul_pow] at hle_sq
    have hlam_le_Bsq : lam ≤ ‖B‖ ^ 2 := le_of_mul_le_mul_right hle_sq hw_sq_pos
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlam_le_Bsq
  · have hA1 : ‖A‖ = 1 := by
      have : ‖A‖ ^ 2 = 1 ^ 2 := by simpa [lam] using hlam_eq
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp this
    have hPQv0 : (P * Q) *ᵥ v.ofLp = 0 := by
      rw [hPQv, hlam_eq, sub_self, zero_smul]
    have hQv0 : Q *ᵥ v.ofLp = 0 := by
      have hdot : dotProduct (Q *ᵥ v.ofLp) (Q *ᵥ v.ofLp) = 0 := by
        calc dotProduct (Q *ᵥ v.ofLp) (Q *ᵥ v.ofLp)
            = dotProduct v.ofLp (Q *ᵥ v.ofLp) := by
                rw [dotProduct_mulVec_of_isSymm hQs, mulVec_mulVec, hQi]
          _ = dotProduct (P *ᵥ v.ofLp) (Q *ᵥ v.ofLp) := by rw [hPv]
          _ = dotProduct v.ofLp ((P * Q) *ᵥ v.ofLp) := by
                rw [dotProduct_mulVec_of_isSymm hPs, mulVec_mulVec]
          _ = 0 := by rw [hPQv0, dotProduct_zero]
      exact dotProduct_self_eq_zero.mp hdot
    let U : Submodule ℝ (Fin d → ℝ) := LinearMap.range P.mulVecLin
    let f : U →ₗ[ℝ] (Fin d → ℝ) := Q.mulVecLin.domRestrict U
    have hrf : Module.finrank ℝ (LinearMap.range f) = (Q * P).rank := by
      have hrange : LinearMap.range f = LinearMap.range (Q * P).mulVecLin := by
        ext y
        simp only [f, U, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
          mulVecLin_apply]
        refine ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, by rwa [← mulVec_mulVec]⟩,
          fun ⟨x, hx⟩ ↦ ⟨P *ᵥ x, ⟨x, rfl⟩, by rwa [mulVec_mulVec]⟩⟩
      rw [hrange, Matrix.rank]
    have hvU : v.ofLp ∈ U := ⟨v.ofLp, hPv⟩
    have hv_ne : (⟨v.ofLp, hvU⟩ : U) ≠ 0 := fun h0 ↦ by
      have hv0 : v = 0 := WithLp.ofLp_injective 2 (congrArg Subtype.val h0)
      simp [hv0] at hv1
    have hv_ker : (⟨v.ofLp, hvU⟩ : U) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, mulVecLin_apply]
      exact hQv0
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨⟨v.ofLp, hvU⟩, hv_ker⟩, fun h0 ↦ hv_ne (congrArg Subtype.val h0)⟩
    have hsum_f := f.finrank_range_add_finrank_ker
    have hU_rank : Module.finrank ℝ U = P.rank := rfl
    have hQP_lt : (Q * P).rank < Q.rank := by omega
    have hPQ_rank : (P * Q).rank = (Q * P).rank := by
      have htr : (Q * P)ᵀ = P * Q := by rw [transpose_mul, hPs.eq, hQs.eq]
      rw [← htr, rank_transpose]
    let V : Submodule ℝ (Fin d → ℝ) := LinearMap.range Q.mulVecLin
    let g : V →ₗ[ℝ] (Fin d → ℝ) := P.mulVecLin.domRestrict V
    have hrg : Module.finrank ℝ (LinearMap.range g) = (P * Q).rank := by
      have hrange : LinearMap.range g = LinearMap.range (P * Q).mulVecLin := by
        ext y
        simp only [g, V, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
          mulVecLin_apply]
        refine ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, by rwa [← mulVec_mulVec]⟩,
          fun ⟨x, hx⟩ ↦ ⟨Q *ᵥ x, ⟨x, rfl⟩, by rwa [mulVec_mulVec]⟩⟩
      rw [hrange, Matrix.rank]
    have hsum_g := g.finrank_range_add_finrank_ker
    have hV_rank : Module.finrank ℝ V = Q.rank := rfl
    have hker_g_pos : 0 < Module.finrank ℝ (LinearMap.ker g) := by omega
    obtain ⟨⟨⟨u, huV⟩, hu_ker⟩, hu_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_g_pos
    have hu_vec_ne : u ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext (Subtype.ext h0))
    have hQu : Q *ᵥ u = u := by
      rcases huV with ⟨x, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, hQi]
    have hPu : P *ᵥ u = 0 := by
      simpa only [g, LinearMap.mem_ker, LinearMap.domRestrict_apply, mulVecLin_apply] using hu_ker
    let uL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
    have huL_pos : 0 < ‖uL‖ := norm_pos_iff.mpr fun h0 ↦ hu_vec_ne (congrArg WithLp.ofLp h0)
    have hBuL : B.toEuclideanLin uL = uL := by
      apply WithLp.ofLp_injective 2
      change ((1 - P) * Q) *ᵥ u = u
      rw [← mulVec_mulVec, hQu, sub_mulVec, one_mulVec, hPu, sub_zero]
    have hle : ‖uL‖ ≤ ‖B‖ * ‖uL‖ := by
      have h := B.l2_opNorm_mulVec uL
      change ‖B.toEuclideanLin uL‖ ≤ ‖B‖ * ‖uL‖ at h
      rwa [hBuL] at h
    have h1_le_B : 1 ≤ ‖B‖ := (le_mul_iff_one_le_left huL_pos).mp hle
    rwa [hA1]

/-- For symmetric idempotent matrices `P, Q : Matrix (Fin d) (Fin d) ℝ` of equal rank,
`‖(1 - Q) * P‖ = ‖(1 - P) * Q‖`. -/
theorem opNorm_one_sub_mul_eq_of_rank_eq {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) (hQs : Q.IsSymm) (hQi : Q * Q = Q)
    (hrank : P.rank = Q.rank) :
    ‖(1 - Q) * P‖ = ‖(1 - P) * Q‖ :=
  le_antisymm
    (opNorm_one_sub_mul_le_of_rank_le hPs hPi hQs hQi hrank.le)
    (opNorm_one_sub_mul_le_of_rank_le hQs hQi hPs hPi hrank.symm.le)

/-- **Sketch projection perturbation bound in terms of `‖B₂⁻¹‖` (Lemma B.1)**: for invertible
`B₁, B₂ : Matrix (Fin d) (Fin d) ℝ` and any sketching matrix `S : Matrix (Fin d) (Fin s) ℝ`,
`‖(B₁ * S).rangeProjector - (B₂ * S).rangeProjector‖ ≤
  2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖`. -/
theorem norm_rangeProjector_mul_sub_le_mul_norm_inv
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    ‖(B₁ * S).rangeProjector - (B₂ * S).rangeProjector‖ ≤
      2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖ := by
  set P := (B₁ * S).rangeProjector
  set Q := (B₂ * S).rangeProjector
  have hB₂_det : IsUnit B₂.det := (isUnit_iff_isUnit_det B₂).mp hB₂
  have hPs : P.IsSymm := isSymm_rangeProjector (B₁ * S)
  have hPi : P * P = P := rangeProjector_mul_self (B₁ * S)
  have hQs : Q.IsSymm := isSymm_rangeProjector (B₂ * S)
  have hQi : Q * Q = Q := rangeProjector_mul_self (B₂ * S)
  have hrank : P.rank = Q.rank := by
    dsimp [P, Q]
    rw [rank_rangeProjector, rank_rangeProjector, rank_mul_of_isUnit_left hB₁,
      rank_mul_of_isUnit_left hB₂]
  have hQ_id : (B₂ * S) * S.pinv * B₂⁻¹ * Q = Q := by
    dsimp [Q]
    rw [rangeProjector_def]
    calc (B₂ * S) * S.pinv * B₂⁻¹ * ((B₂ * S) * (B₂ * S).pinv)
        = B₂ * S * S.pinv * (B₂⁻¹ * B₂) * S * (B₂ * S).pinv := by
            simp only [Matrix.mul_assoc]
      _ = B₂ * (S * S.pinv * S) * (B₂ * S).pinv := by
            rw [nonsing_inv_mul B₂ hB₂_det, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (B₂ * S) * (B₂ * S).pinv := by rw [mul_pinv_mul_self S]
  have h1P_B₁S : (1 - P) * (B₁ * S) = 0 := by
    dsimp [P]
    rw [← complRangeProjector_eq_one_sub]
    exact complRangeProjector_mul_eq_zero (B₁ * S)
  have h1P_B₂S : (1 - P) * (B₂ * S) = (1 - P) * (B₂ - B₁) * S := by
    calc (1 - P) * (B₂ * S)
        = (1 - P) * (B₂ * S) - (1 - P) * (B₁ * S) := by rw [h1P_B₁S, sub_zero]
      _ = (1 - P) * (B₂ - B₁) * S := by
            rw [← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.mul_assoc]
  have h1PQ_eq : (1 - P) * Q = (1 - P) * (B₂ - B₁) * S * S.pinv * B₂⁻¹ * Q := by
    calc (1 - P) * Q
        = (1 - P) * ((B₂ * S) * S.pinv * B₂⁻¹ * Q) := by rw [hQ_id]
      _ = ((1 - P) * (B₂ * S)) * S.pinv * B₂⁻¹ * Q := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * (B₂ - B₁) * S * S.pinv * B₂⁻¹ * Q := by rw [h1P_B₂S]
  have h1P_norm : ‖1 - P‖ ≤ 1 := by
    dsimp [P]
    rw [← complRangeProjector_eq_one_sub]
    exact l2_opNorm_complRangeProjector_le_one (B₁ * S)
  have hQ_norm : ‖Q‖ ≤ 1 := l2_opNorm_rangeProjector_le_one (B₂ * S)
  have h1PQ_le : ‖(1 - P) * Q‖ ≤ ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖ := by
    rw [h1PQ_eq]
    calc ‖(1 - P) * (B₂ - B₁) * S * S.pinv * B₂⁻¹ * Q‖
        ≤ ‖(1 - P) * (B₂ - B₁) * S * S.pinv * B₂⁻¹‖ * ‖Q‖ := l2_opNorm_mul _ _
      _ ≤ ‖(1 - P) * (B₂ - B₁) * S * S.pinv * B₂⁻¹‖ * 1 :=
          mul_le_mul_of_nonneg_left hQ_norm (norm_nonneg _)
      _ = ‖(1 - P) * (B₂ - B₁) * S * S.pinv * B₂⁻¹‖ := mul_one _
      _ ≤ ‖(1 - P) * (B₂ - B₁) * S * S.pinv‖ * ‖B₂⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ (‖(1 - P) * (B₂ - B₁) * S‖ * ‖S.pinv‖) * ‖B₂⁻¹‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖(1 - P) * (B₂ - B₁)‖ * ‖S‖) * ‖S.pinv‖) * ‖B₂⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (((‖1 - P‖ * ‖B₂ - B₁‖) * ‖S‖) * ‖S.pinv‖) * ‖B₂⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
              (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ (((1 * ‖B₂ - B₁‖) * ‖S‖) * ‖S.pinv‖) * ‖B₂⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1P_norm (norm_nonneg _))
                (norm_nonneg _))
              (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖ := by
          rw [norm_sub_rev B₂ B₁]; ring
  have hP1Q_norm : ‖P * (1 - Q)‖ = ‖(1 - P) * Q‖ := by
    have hstar : star (P * (1 - Q)) = (1 - Q) * P := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        transpose_sub, transpose_one, hPs.eq, hQs.eq]
    rw [← norm_star (P * (1 - Q)), hstar, opNorm_one_sub_mul_eq_of_rank_eq hPs hPi hQs hQi hrank]
  have hdiff : P - Q = P * (1 - Q) - (1 - P) * Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, sub_sub_sub_cancel_right]
  calc ‖P - Q‖ = ‖P * (1 - Q) - (1 - P) * Q‖ := by rw [hdiff]
    _ ≤ ‖P * (1 - Q)‖ + ‖(1 - P) * Q‖ := norm_sub_le _ _
    _ = 2 * ‖(1 - P) * Q‖ := by rw [hP1Q_norm]; ring
    _ ≤ 2 * (‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖) :=
        mul_le_mul_of_nonneg_left h1PQ_le zero_le_two
    _ = 2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖ := by ring

/-- Explicit pseudoinverse form of Lemma B.1 with `‖B₂⁻¹‖`:
`‖(B₁ * S) * (B₁ * S).pinv - (B₂ * S) * (B₂ * S).pinv‖ ≤
  2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖`. -/
theorem norm_mul_pinv_sub_le_mul_norm_inv
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    ‖(B₁ * S) * (B₁ * S).pinv - (B₂ * S) * (B₂ * S).pinv‖ ≤
      2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖ := by
  rw [← rangeProjector_def, ← rangeProjector_def]
  exact norm_rangeProjector_mul_sub_le_mul_norm_inv hB₁ hB₂ S

/-- When `B : Matrix (Fin d) (Fin d) ℝ` is invertible and `[NeZero d]`, the Euclidean operator norm
of `B⁻¹` equals `1 / B.minSingularValue`. -/
theorem l2_opNorm_inv_eq_one_div_minSingularValue [NeZero d]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B) :
    ‖B⁻¹‖ = 1 / B.minSingularValue := by
  rw [l2_opNorm_inv_eq_inv_singularValues_pred hB, minSingularValue_def, Fintype.card_fin,
    one_div]

/-- **Continuity of the sketch projection matrix (Lemma B.1)**:
for invertible matrices `B₁, B₂ : Matrix (Fin d) (Fin d) ℝ` and any sketching matrix
`S : Matrix (Fin d) (Fin s) ℝ`,
`‖(B₁ * S).rangeProjector - (B₂ * S).rangeProjector‖ ≤
  (2 * ‖B₁ - B₂‖ / B₂.minSingularValue) * ‖S‖ * ‖S.pinv‖`. -/
theorem norm_rangeProjector_mul_sub_le
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} (hB₁ : IsUnit B₁) (hB₂ : IsUnit B₂)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    ‖(B₁ * S).rangeProjector - (B₂ * S).rangeProjector‖ ≤
      (2 * ‖B₁ - B₂‖ / B₂.minSingularValue) * ‖S‖ * ‖S.pinv‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : (B₁ * S).rangeProjector - (B₂ * S).rangeProjector = 0 := Subsingleton.elim _ _
    have hmin : 0 ≤ B₂.minSingularValue := B₂.minSingularValue_nonneg
    rw [h0, norm_zero]
    positivity
  · have _ : NeZero d := ⟨hd_pos.ne'⟩
    calc ‖(B₁ * S).rangeProjector - (B₂ * S).rangeProjector‖
        ≤ 2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖ :=
          norm_rangeProjector_mul_sub_le_mul_norm_inv hB₁ hB₂ S
      _ = (2 * ‖B₁ - B₂‖ / B₂.minSingularValue) * ‖S‖ * ‖S.pinv‖ := by
          rw [l2_opNorm_inv_eq_one_div_minSingularValue hB₂]
          ring

/-- **Continuity of `sketchProj` (Lemma B.1, `\label{lem:continuity_projection_matrix}`)**:
for symmetric invertible `B₁, B₂ : Matrix (Fin d) (Fin d) ℝ` and any `S : Matrix (Fin d) (Fin s) ℝ`,
`‖sketchProj B₁ S - sketchProj B₂ S‖ ≤ (2 * ‖B₁ - B₂‖ / B₂.minSingularValue) * ‖S‖ * ‖S.pinv‖`. -/
theorem norm_sketchProj_sub_le
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} (hB₁s : B₁.IsSymm) (hB₁u : IsUnit B₁)
    (hB₂s : B₂.IsSymm) (hB₂u : IsUnit B₂) (S : Matrix (Fin d) (Fin s) ℝ) :
    ‖sketchProj B₁ S - sketchProj B₂ S‖ ≤
      (2 * ‖B₁ - B₂‖ / B₂.minSingularValue) * ‖S‖ * ‖S.pinv‖ := by
  rw [sketchProj_eq_rangeProjector_mul hB₁s, sketchProj_eq_rangeProjector_mul hB₂s]
  exact norm_rangeProjector_mul_sub_le hB₁u hB₂u S

/-- Inverse-norm form of Lemma B.1 for `sketchProj`:
`‖sketchProj B₁ S - sketchProj B₂ S‖ ≤ 2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖`. -/
theorem norm_sketchProj_sub_le_mul_norm_inv
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} (hB₁s : B₁.IsSymm) (hB₁u : IsUnit B₁)
    (hB₂s : B₂.IsSymm) (hB₂u : IsUnit B₂) (S : Matrix (Fin d) (Fin s) ℝ) :
    ‖sketchProj B₁ S - sketchProj B₂ S‖ ≤
      2 * ‖B₁ - B₂‖ * ‖B₂⁻¹‖ * ‖S‖ * ‖S.pinv‖ := by
  rw [sketchProj_eq_rangeProjector_mul hB₁s, sketchProj_eq_rangeProjector_mul hB₂s]
  exact norm_rangeProjector_mul_sub_le_mul_norm_inv hB₁u hB₂u S

end SketchProjectionContinuity

/-! ### 2. Matrix Inverse and Square-Root Lipschitz Bounds (Appendix B.1–B.2, Lemma B.2) -/

section MatrixSquareRootLipschitz

variable {d : ℕ}

/-- If `Z : Matrix (Fin d) (Fin d) ℝ` satisfies `γ_S • 1 ≤ Z` with `0 < γ_S`, then `Z` is
positive definite. -/
theorem posDef_of_smul_one_le {Z : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S) (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) :
    Z.PosDef := by
  have heq : Z = γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) + (Z - γ_S • 1) :=
    (add_sub_cancel _ _).symm
  rw [heq]
  exact (PosDef.one.smul hγ).add_posSemidef (Matrix.le_iff.mp hZ)

/-- For `Z : Matrix (Fin d) (Fin d) ℝ` satisfying `γ_S • 1 ≤ Z` with `0 < γ_S`, every vector
`c : Fin d → ℝ` satisfies `γ_S * (c ⬝ᵥ c) ≤ c ⬝ᵥ (Z *ᵥ c)`. -/
theorem smul_dotProduct_le_of_smul_one_le {Z : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) (c : Fin d → ℝ) :
    γ_S * dotProduct c c ≤ dotProduct c (Z *ᵥ c) := by
  have h := (Matrix.le_iff.mp hZ).dotProduct_mulVec_nonneg c
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h
  exact h

/-- On a nonempty dimension `[NeZero d]`, if `γ_S • 1 ≤ Z` with `0 < γ_S`, then
`γ_S ≤ (posDef_of_smul_one_le hγ hZ).isHermitian.isSymm.minEigenvalue`. -/
theorem le_minEigenvalue_of_smul_one_le [NeZero d] {Z : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S) (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) :
    γ_S ≤ (posDef_of_smul_one_le hγ hZ).isHermitian.isSymm.minEigenvalue :=
  (posDef_of_smul_one_le hγ hZ).isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le
    (smul_dotProduct_le_of_smul_one_le hZ)

/-- If `γ_S • 1 ≤ Z` with `0 < γ_S`, then `‖Z⁻¹‖ ≤ 1 / γ_S`. -/
theorem norm_inv_le_of_smul_one_le {Z : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S) (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) :
    ‖Z⁻¹‖ ≤ 1 / γ_S := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : Z⁻¹ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact div_nonneg zero_le_one hγ.le
  · have _ : NeZero d := ⟨hd_pos.ne'⟩
    have hZ_pd : Z.PosDef := posDef_of_smul_one_le hγ hZ
    have hnorm : ‖Z⁻¹‖ = hZ_pd.inv.isHermitian.isSymm.maxEigenvalue :=
      hZ_pd.inv.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
    rw [hnorm, hZ_pd.maxEigenvalue_inv, one_div]
    exact inv_anti₀ hγ (le_minEigenvalue_of_smul_one_le hγ hZ)

/-- **Matrix inverse Lipschitz bound (Lemma B.2(1))**: for matrices
`Z₁, Z₂ : Matrix (Fin d) (Fin d) ℝ` satisfying `γ_S • 1 ≤ Z₁` and `γ_S • 1 ≤ Z₂` with `0 < γ_S`,
`‖Z₁⁻¹ - Z₂⁻¹‖ ≤ (1 / γ_S ^ 2) * ‖Z₁ - Z₂‖`. -/
theorem norm_inv_sub_inv_le {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S)
    (hZ₁ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₁)
    (hZ₂ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₂) :
    ‖Z₁⁻¹ - Z₂⁻¹‖ ≤ (1 / γ_S ^ 2) * ‖Z₁ - Z₂‖ := by
  have hZ₁_det : IsUnit Z₁.det :=
    (isUnit_iff_isUnit_det Z₁).mp (posDef_of_smul_one_le hγ hZ₁).isUnit
  have hZ₂_det : IsUnit Z₂.det :=
    (isUnit_iff_isUnit_det Z₂).mp (posDef_of_smul_one_le hγ hZ₂).isUnit
  have hid : Z₁⁻¹ - Z₂⁻¹ = Z₁⁻¹ * (Z₂ - Z₁) * Z₂⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Z₁⁻¹ Z₂ Z₂⁻¹,
      mul_nonsing_inv Z₂ hZ₂_det, Matrix.mul_one, nonsing_inv_mul Z₁ hZ₁_det, Matrix.one_mul]
  have h1 : ‖Z₁⁻¹‖ ≤ 1 / γ_S := norm_inv_le_of_smul_one_le hγ hZ₁
  have h2 : ‖Z₂⁻¹‖ ≤ 1 / γ_S := norm_inv_le_of_smul_one_le hγ hZ₂
  calc ‖Z₁⁻¹ - Z₂⁻¹‖ = ‖Z₁⁻¹ * (Z₂ - Z₁) * Z₂⁻¹‖ := by rw [hid]
    _ ≤ ‖Z₁⁻¹ * (Z₂ - Z₁)‖ * ‖Z₂⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖Z₁⁻¹‖ * ‖Z₂ - Z₁‖) * ‖Z₂⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((1 / γ_S) * ‖Z₂ - Z₁‖) * (1 / γ_S) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          h2 (norm_nonneg _) (by positivity)
    _ = (1 / γ_S ^ 2) * ‖Z₁ - Z₂‖ := by rw [norm_sub_rev Z₂ Z₁]; ring

/-- If `γ_S • 1 ≤ Z` with `0 < γ_S`, then `CFC.sqrt Z` is positive definite and satisfies
`Real.sqrt γ_S • 1 ≤ CFC.sqrt Z`. -/
theorem sqrt_smul_one_le_cfcSqrt {Z : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S) (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) :
    (CFC.sqrt Z).PosDef ∧
      Real.sqrt γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ CFC.sqrt Z := by
  have hZ_pd : Z.PosDef := posDef_of_smul_one_le hγ hZ
  have hA_psd : (CFC.sqrt Z).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)
  have hA_unit : IsUnit (CFC.sqrt Z) := hZ_pd.isStrictlyPositive.isUnit_cfcSqrt Z
  have hA_pd : (CFC.sqrt Z).PosDef := hA_psd.posDef_iff_isUnit.mpr hA_unit
  refine ⟨hA_pd, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact le_of_eq (Subsingleton.elim _ _)
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hA_symm : (CFC.sqrt Z).IsSymm := hA_pd.isHermitian.isSymm
  obtain ⟨v, hv1, heig⟩ := hA_symm.exists_unit_eigenvector_minEigenvalue
  set mu : ℝ := hA_symm.minEigenvalue
  have hmu_pos : 0 < mu := hA_pd.isSymm_minEigenvalue_pos
  have hsq : CFC.sqrt Z * CFC.sqrt Z = Z := CFC.sqrt_mul_sqrt_self Z hZ_pd.posSemidef.nonneg
  have hZv : Z *ᵥ v = (mu ^ 2) • v := by
    rw [← hsq, ← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul, sq]
  have hγ_le_mu2 : γ_S ≤ mu ^ 2 := by
    have hle := smul_dotProduct_le_of_smul_one_le hZ v
    rwa [hZv, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hle
  have hsqrt_le_mu : Real.sqrt γ_S ≤ mu := by
    calc Real.sqrt γ_S ≤ Real.sqrt (mu ^ 2) := Real.sqrt_le_sqrt hγ_le_mu2
      _ = mu := Real.sqrt_sq hmu_pos.le
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hA_pd.isHermitian.sub (PosDef.one.smul (Real.sqrt_pos.mpr hγ)).isHermitian) fun c ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  calc Real.sqrt γ_S * dotProduct c c
      ≤ mu * dotProduct c c := mul_le_mul_of_nonneg_right hsqrt_le_mu
          (by simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i))
    _ ≤ dotProduct c (CFC.sqrt Z *ᵥ c) := hA_symm.minEigenvalue_mul_dotProduct_le c

/-- If `γ_S • 1 ≤ Z` with `0 < γ_S`, then `‖(CFC.sqrt Z)⁻¹‖ ≤ 1 / Real.sqrt γ_S`. -/
theorem norm_inv_cfcSqrt_le_of_smul_one_le {Z : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S) (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) :
    ‖(CFC.sqrt Z)⁻¹‖ ≤ 1 / Real.sqrt γ_S :=
  norm_inv_le_of_smul_one_le (Real.sqrt_pos.mpr hγ) (sqrt_smul_one_le_cfcSqrt hγ hZ).2

/-- For any square real matrix `M` and vector `c : Fin d → ℝ`,
`|c ⬝ᵥ (M *ᵥ c)| ≤ ‖M‖ * (c ⬝ᵥ c)`. -/
theorem abs_dotProduct_mulVec_le_norm_mul (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    |dotProduct c (M *ᵥ c)| ≤ ‖M‖ * dotProduct c c := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (M.toEuclideanLin u) =
      dotProduct c (M *ᵥ c) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hnorm_sq : ‖u‖ ^ 2 = dotProduct c c := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u, dotProduct, sq]
  calc |dotProduct c (M *ᵥ c)|
      = |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (M.toEuclideanLin u)| := by rw [hinner]
    _ ≤ ‖u‖ * ‖M.toEuclideanLin u‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖M‖ * ‖u‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec u) (norm_nonneg u)
    _ = ‖M‖ * ‖u‖ ^ 2 := by ring
    _ = ‖M‖ * dotProduct c c := by rw [hnorm_sq]

/-- **Matrix square-root Lipschitz bound (Lemma B.2(2))**: for matrices
`Z₁, Z₂ : Matrix (Fin d) (Fin d) ℝ` satisfying `γ_S • 1 ≤ Z₁` and `γ_S • 1 ≤ Z₂` with `0 < γ_S`,
`‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖ ≤ (1 / (2 * Real.sqrt γ_S)) * ‖Z₁ - Z₂‖`. -/
theorem norm_cfcSqrt_sub_cfcSqrt_le {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S)
    (hZ₁ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₁)
    (hZ₂ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₂) :
    ‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖ ≤ (1 / (2 * Real.sqrt γ_S)) * ‖Z₁ - Z₂‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : CFC.sqrt Z₁ - CFC.sqrt Z₂ = 0 := Subsingleton.elim _ _
    have h0' : Z₁ - Z₂ = 0 := Subsingleton.elim _ _
    rw [h0, h0', norm_zero, mul_zero]
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  set A := CFC.sqrt Z₁
  set B := CFC.sqrt Z₂
  set Δ := A - B
  have hA := sqrt_smul_one_le_cfcSqrt hγ hZ₁
  have hB := sqrt_smul_one_le_cfcSqrt hγ hZ₂
  have hZ₁_pd := posDef_of_smul_one_le hγ hZ₁
  have hZ₂_pd := posDef_of_smul_one_le hγ hZ₂
  have hA_sq : A * A = Z₁ := CFC.sqrt_mul_sqrt_self Z₁ hZ₁_pd.posSemidef.nonneg
  have hB_sq : B * B = Z₂ := CFC.sqrt_mul_sqrt_self Z₂ hZ₂_pd.posSemidef.nonneg
  have hΔ_herm : Δ.IsHermitian := hA.1.isHermitian.sub hB.1.isHermitian
  have hΔ_symm : Δ.IsSymm := hΔ_herm.isSymm
  have hnorm_eig : ‖Δ‖ = ‖hΔ_herm.eigenvalues‖ := IsHermitian.l2_opNorm_eq_norm_eigenvalues hΔ_herm
  obtain ⟨i, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin d ↦ ‖hΔ_herm.eigenvalues j‖)
  have hnorm_i : ‖Δ‖ = |hΔ_herm.eigenvalues i| := by
    rw [hnorm_eig, Pi.norm_def]
    have hsup : (Finset.univ.sup fun j : Fin d ↦ ‖hΔ_herm.eigenvalues j‖₊) =
        ‖hΔ_herm.eigenvalues i‖₊ := by
      apply le_antisymm
      · refine Finset.sup_le fun j _ ↦ ?_
        exact_mod_cast (hi_max ▸ Finset.le_sup' (fun k : Fin d ↦ ‖hΔ_herm.eigenvalues k‖)
          (Finset.mem_univ j))
      · exact Finset.le_sup (f := fun j : Fin d ↦ ‖hΔ_herm.eigenvalues j‖₊) (Finset.mem_univ i)
    rw [hsup]
    rfl
  set u : EuclideanSpace ℝ (Fin d) := hΔ_herm.eigenvectorBasis i
  set v : Fin d → ℝ := u.ofLp
  set lam : ℝ := hΔ_herm.eigenvalues i
  have hu_norm : ‖u‖ = 1 := hΔ_herm.eigenvectorBasis.orthonormal.1 i
  have hv_dot : dotProduct v v = 1 := by
    calc dotProduct v v = ‖u‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; simp [v, dotProduct, sq]
      _ = 1 := by rw [hu_norm, one_pow]
  have hΔv : Δ *ᵥ v = lam • v := hΔ_herm.mulVec_eigenvectorBasis i
  have hZ_diff : Z₁ - Z₂ = A * Δ + Δ * B := by
    dsimp [Δ]
    rw [← hA_sq, ← hB_sq, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  have hq1 : dotProduct v ((A * Δ) *ᵥ v) = lam * dotProduct v (A *ᵥ v) := by
    rw [← mulVec_mulVec, hΔv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hq2 : dotProduct v ((Δ * B) *ᵥ v) = lam * dotProduct v (B *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hΔ_symm.eq, hΔv, smul_dotProduct,
      smul_eq_mul]
  have hquad_eq :
      dotProduct v ((Z₁ - Z₂) *ᵥ v) =
        lam * (dotProduct v (A *ᵥ v) + dotProduct v (B *ᵥ v)) := by
    rw [hZ_diff, add_mulVec, dotProduct_add, hq1, hq2, ← mul_add]
  have hAv_ge : Real.sqrt γ_S ≤ dotProduct v (A *ᵥ v) := by
    simpa only [hv_dot, mul_one] using smul_dotProduct_le_of_smul_one_le hA.2 v
  have hBv_ge : Real.sqrt γ_S ≤ dotProduct v (B *ᵥ v) := by
    simpa only [hv_dot, mul_one] using smul_dotProduct_le_of_smul_one_le hB.2 v
  have hsum_pos : 0 < 2 * Real.sqrt γ_S := by positivity
  have hAB_pos : 0 < dotProduct v (A *ᵥ v) + dotProduct v (B *ᵥ v) := by linarith
  have hquad_le_norm : |dotProduct v ((Z₁ - Z₂) *ᵥ v)| ≤ ‖Z₁ - Z₂‖ := by
    simpa only [hv_dot, mul_one] using abs_dotProduct_mulVec_le_norm_mul (Z₁ - Z₂) v
  have hmul_le : ‖Δ‖ * (2 * Real.sqrt γ_S) ≤ ‖Z₁ - Z₂‖ := by
    calc ‖Δ‖ * (2 * Real.sqrt γ_S)
        = |lam| * (2 * Real.sqrt γ_S) := by rw [hnorm_i]
      _ ≤ |lam| * (dotProduct v (A *ᵥ v) + dotProduct v (B *ᵥ v)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg lam)
      _ = |lam| * |dotProduct v (A *ᵥ v) + dotProduct v (B *ᵥ v)| := by
          rw [abs_of_pos hAB_pos]
      _ = |lam * (dotProduct v (A *ᵥ v) + dotProduct v (B *ᵥ v))| := (abs_mul _ _).symm
      _ = |dotProduct v ((Z₁ - Z₂) *ᵥ v)| := by rw [hquad_eq]
      _ ≤ ‖Z₁ - Z₂‖ := hquad_le_norm
  rw [one_div_mul_eq_div, le_div_iff₀ hsum_pos]
  exact hmul_le

/-- Identity `γ_S ^ ((3 : ℝ) / 2) = γ_S * Real.sqrt γ_S` for `0 ≤ γ_S`. -/
theorem rpow_three_div_two_eq_mul_sqrt {γ_S : ℝ} (hγ : 0 ≤ γ_S) :
    γ_S ^ ((3 : ℝ) / 2) = γ_S * Real.sqrt γ_S := by
  have hexp : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  · rw [hexp, Real.rpow_add hγ_pos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- **Inverse matrix square-root Lipschitz bound (Lemma B.2(3))**:
for matrices `Z₁, Z₂ : Matrix (Fin d) (Fin d) ℝ` satisfying `γ_S • 1 ≤ Z₁` and `γ_S • 1 ≤ Z₂`
with `0 < γ_S`,
`‖(CFC.sqrt Z₁)⁻¹ - (CFC.sqrt Z₂)⁻¹‖ ≤ (1 / (2 * (γ_S * Real.sqrt γ_S))) * ‖Z₁ - Z₂‖`. -/
theorem norm_inv_cfcSqrt_sub_inv_cfcSqrt_le_mul_sqrt {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S)
    (hZ₁ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₁)
    (hZ₂ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₂) :
    ‖(CFC.sqrt Z₁)⁻¹ - (CFC.sqrt Z₂)⁻¹‖ ≤
      (1 / (2 * (γ_S * Real.sqrt γ_S))) * ‖Z₁ - Z₂‖ := by
  have hA := sqrt_smul_one_le_cfcSqrt hγ hZ₁
  have hB := sqrt_smul_one_le_cfcSqrt hγ hZ₂
  have hsqrt_pos : 0 < Real.sqrt γ_S := Real.sqrt_pos.mpr hγ
  have h1 := norm_inv_sub_inv_le hsqrt_pos hA.2 hB.2
  have h2 := norm_cfcSqrt_sub_cfcSqrt_le hγ hZ₁ hZ₂
  calc ‖(CFC.sqrt Z₁)⁻¹ - (CFC.sqrt Z₂)⁻¹‖
      ≤ (1 / (Real.sqrt γ_S) ^ 2) * ‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖ := h1
    _ ≤ (1 / γ_S) * ((1 / (2 * Real.sqrt γ_S)) * ‖Z₁ - Z₂‖) := by
        rw [Real.sq_sqrt hγ.le]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / (2 * (γ_S * Real.sqrt γ_S))) * ‖Z₁ - Z₂‖ := by ring

/-- **Inverse matrix square-root Lipschitz bound in `γ_S ^ (3 / 2)` form (Lemma B.2(3))**:
for matrices `Z₁, Z₂ : Matrix (Fin d) (Fin d) ℝ` satisfying `γ_S • 1 ≤ Z₁` and `γ_S • 1 ≤ Z₂`
with `0 < γ_S`,
`‖(CFC.sqrt Z₁)⁻¹ - (CFC.sqrt Z₂)⁻¹‖ ≤ (1 / (2 * γ_S ^ ((3 : ℝ) / 2))) * ‖Z₁ - Z₂‖`. -/
theorem norm_inv_cfcSqrt_sub_inv_cfcSqrt_le {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S)
    (hZ₁ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₁)
    (hZ₂ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₂) :
    ‖(CFC.sqrt Z₁)⁻¹ - (CFC.sqrt Z₂)⁻¹‖ ≤
      (1 / (2 * γ_S ^ ((3 : ℝ) / 2))) * ‖Z₁ - Z₂‖ := by
  rw [rpow_three_div_two_eq_mul_sqrt hγ.le]
  exact norm_inv_cfcSqrt_sub_inv_cfcSqrt_le_mul_sqrt hγ hZ₁ hZ₂

end MatrixSquareRootLipschitz

/-! ### 3. Lipschitz Bounds for $(\mu, \nu) \mapsto (\alpha, \beta, \gamma)$ (Appendix B.1–B.2) -/

section AccelParameterLipschitz

variable {d : ℕ}

/-- One-sided Weyl perturbation bound for `Matrix.IsSymm.minEigenvalue`:
`λ_min(Z₂) - λ_min(Z₁) ≤ ‖Z₁ - Z₂‖`. -/
private lemma minEigenvalue_sub_le_norm {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ}
    (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) :
    hZ₂.minEigenvalue - hZ₁.minEigenvalue ≤ ‖Z₁ - Z₂‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h0 : Z₁ - Z₂ = 0 := Subsingleton.elim _ _
    have hZ₁_eq : Z₁ = 0 := Subsingleton.elim _ _
    have hZ₂_eq : Z₂ = 0 := Subsingleton.elim _ _
    subst hZ₁_eq; subst hZ₂_eq
    simp
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hle : hZ₂.minEigenvalue - ‖Z₁ - Z₂‖ ≤ hZ₁.minEigenvalue := by
      refine hZ₁.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have h1 := hZ₂.minEigenvalue_mul_dotProduct_le c
      have h2 := (abs_le.mp (abs_dotProduct_mulVec_le_norm_mul (Z₁ - Z₂) c)).1
      have hsplit : dotProduct c (Z₁ *ᵥ c) =
          dotProduct c (Z₂ *ᵥ c) + dotProduct c ((Z₁ - Z₂) *ᵥ c) := by
        rw [← dotProduct_add, ← add_mulVec, add_sub_cancel]
      linarith
    linarith

/-- **Weyl's eigenvalue perturbation bound for `minEigenvalue`**: for symmetric matrices
`Z₁, Z₂ : Matrix (Fin d) (Fin d) ℝ`,
`|hZ₁.minEigenvalue - hZ₂.minEigenvalue| ≤ ‖Z₁ - Z₂‖`. -/
theorem abs_minEigenvalue_sub_le_norm {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ}
    (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) :
    |hZ₁.minEigenvalue - hZ₂.minEigenvalue| ≤ ‖Z₁ - Z₂‖ := by
  rw [abs_sub_le_iff]
  refine ⟨?_, minEigenvalue_sub_le_norm hZ₁ hZ₂⟩
  simpa only [norm_sub_rev Z₂ Z₁] using minEigenvalue_sub_le_norm hZ₂ hZ₁

/-- **Perturbation bound for `paramNu` (Appendix B.1, `\eqref{equ:95}`–`\eqref{equ:98}`)**:
if `γ_S • 1 ≤ Z₁` and `γ_S • 1 ≤ Z₂` with `0 < γ_S`, and `‖A₁‖ ≤ 1 / γ_S`, `‖A₂‖ ≤ 1 / γ_S`,
then
`|paramNu Z₁ A₁ - paramNu Z₂ A₂| ≤ (1 / γ_S ^ 3) * ‖Z₁ - Z₂‖ + (1 / γ_S) * ‖A₁ - A₂‖`. -/
theorem abs_paramNu_sub_le {Z₁ Z₂ A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S)
    (hZ₁ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₁)
    (hZ₂ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₂)
    (hA₁ : ‖A₁‖ ≤ 1 / γ_S) (hA₂ : ‖A₂‖ ≤ 1 / γ_S) :
    |paramNu Z₁ A₁ - paramNu Z₂ A₂| ≤
      (1 / γ_S ^ 3) * ‖Z₁ - Z₂‖ + (1 / γ_S) * ‖A₁ - A₂‖ := by
  set S₁ := (CFC.sqrt Z₁)⁻¹
  set S₂ := (CFC.sqrt Z₂)⁻¹
  have hS₁ : ‖S₁‖ ≤ 1 / Real.sqrt γ_S := norm_inv_cfcSqrt_le_of_smul_one_le hγ hZ₁
  have hS₂ : ‖S₂‖ ≤ 1 / Real.sqrt γ_S := norm_inv_cfcSqrt_le_of_smul_one_le hγ hZ₂
  have hS_diff : ‖S₁ - S₂‖ ≤ (1 / (2 * (γ_S * Real.sqrt γ_S))) * ‖Z₁ - Z₂‖ :=
    norm_inv_cfcSqrt_sub_inv_cfcSqrt_le_mul_sqrt hγ hZ₁ hZ₂
  have hdecomp :
      S₁ * A₁ * S₁ - S₂ * A₂ * S₂ =
        (S₁ - S₂) * A₁ * S₁ + S₂ * (A₁ - A₂) * S₁ + S₂ * A₂ * (S₁ - S₂) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hsq : Real.sqrt γ_S * Real.sqrt γ_S = γ_S := Real.mul_self_sqrt hγ.le
  have ht1 : ‖(S₁ - S₂) * A₁ * S₁‖ ≤ (1 / (2 * γ_S ^ 3)) * ‖Z₁ - Z₂‖ := by
    calc ‖(S₁ - S₂) * A₁ * S₁‖
        ≤ (‖S₁ - S₂‖ * ‖A₁‖) * ‖S₁‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (((1 / (2 * (γ_S * Real.sqrt γ_S))) * ‖Z₁ - Z₂‖) * (1 / γ_S)) * (1 / Real.sqrt γ_S) :=
          mul_le_mul (mul_le_mul hS_diff hA₁ (norm_nonneg _) (by positivity))
            hS₁ (norm_nonneg _) (by positivity)
      _ = (1 / (2 * (γ_S * (Real.sqrt γ_S * Real.sqrt γ_S) * γ_S))) * ‖Z₁ - Z₂‖ := by ring
      _ = (1 / (2 * γ_S ^ 3)) * ‖Z₁ - Z₂‖ := by rw [hsq]; ring
  have ht2 : ‖S₂ * (A₁ - A₂) * S₁‖ ≤ (1 / γ_S) * ‖A₁ - A₂‖ := by
    calc ‖S₂ * (A₁ - A₂) * S₁‖
        ≤ (‖S₂‖ * ‖A₁ - A₂‖) * ‖S₁‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((1 / Real.sqrt γ_S) * ‖A₁ - A₂‖) * (1 / Real.sqrt γ_S) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hS₂ (norm_nonneg _))
            hS₁ (norm_nonneg _) (by positivity)
      _ = (1 / (Real.sqrt γ_S * Real.sqrt γ_S)) * ‖A₁ - A₂‖ := by ring
      _ = (1 / γ_S) * ‖A₁ - A₂‖ := by rw [hsq]
  have ht3 : ‖S₂ * A₂ * (S₁ - S₂)‖ ≤ (1 / (2 * γ_S ^ 3)) * ‖Z₁ - Z₂‖ := by
    calc ‖S₂ * A₂ * (S₁ - S₂)‖
        ≤ (‖S₂‖ * ‖A₂‖) * ‖S₁ - S₂‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((1 / Real.sqrt γ_S) * (1 / γ_S)) * ((1 / (2 * (γ_S * Real.sqrt γ_S))) * ‖Z₁ - Z₂‖) :=
          mul_le_mul (mul_le_mul hS₂ hA₂ (norm_nonneg _) (by positivity))
            hS_diff (norm_nonneg _) (by positivity)
      _ = (1 / (2 * (γ_S * (Real.sqrt γ_S * Real.sqrt γ_S) * γ_S))) * ‖Z₁ - Z₂‖ := by ring
      _ = (1 / (2 * γ_S ^ 3)) * ‖Z₁ - Z₂‖ := by rw [hsq]; ring
  calc |paramNu Z₁ A₁ - paramNu Z₂ A₂|
      ≤ ‖S₁ * A₁ * S₁ - S₂ * A₂ * S₂‖ := abs_norm_sub_norm_le _ _
    _ = ‖(S₁ - S₂) * A₁ * S₁ + S₂ * (A₁ - A₂) * S₁ + S₂ * A₂ * (S₁ - S₂)‖ := by rw [hdecomp]
    _ ≤ ‖(S₁ - S₂) * A₁ * S₁ + S₂ * (A₁ - A₂) * S₁‖ + ‖S₂ * A₂ * (S₁ - S₂)‖ := norm_add_le _ _
    _ ≤ ‖(S₁ - S₂) * A₁ * S₁‖ + ‖S₂ * (A₁ - A₂) * S₁‖ + ‖S₂ * A₂ * (S₁ - S₂)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (1 / (2 * γ_S ^ 3)) * ‖Z₁ - Z₂‖ + (1 / γ_S) * ‖A₁ - A₂‖ +
          (1 / (2 * γ_S ^ 3)) * ‖Z₁ - Z₂‖ :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = (1 / γ_S ^ 3) * ‖Z₁ - Z₂‖ + (1 / γ_S) * ‖A₁ - A₂‖ := by ring

/-- Combined Lipschitz bound for `paramNu` when `0 < γ_S ≤ 1`:
`|paramNu Z₁ A₁ - paramNu Z₂ A₂| ≤ (1 / γ_S ^ 3) * (‖Z₁ - Z₂‖ + ‖A₁ - A₂‖)`. -/
theorem abs_paramNu_sub_le_add {Z₁ Z₂ A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} {γ_S : ℝ}
    (hγ : 0 < γ_S) (hγ1 : γ_S ≤ 1)
    (hZ₁ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₁)
    (hZ₂ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z₂)
    (hA₁ : ‖A₁‖ ≤ 1 / γ_S) (hA₂ : ‖A₂‖ ≤ 1 / γ_S) :
    |paramNu Z₁ A₁ - paramNu Z₂ A₂| ≤
      (1 / γ_S ^ 3) * (‖Z₁ - Z₂‖ + ‖A₁ - A₂‖) := by
  have h1 := abs_paramNu_sub_le hγ hZ₁ hZ₂ hA₁ hA₂
  have hpow : γ_S ^ 3 ≤ γ_S := by nlinarith [sq_nonneg γ_S]
  have hinv_le : 1 / γ_S ≤ 1 / γ_S ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hγ 3) hpow
  calc |paramNu Z₁ A₁ - paramNu Z₂ A₂|
      ≤ (1 / γ_S ^ 3) * ‖Z₁ - Z₂‖ + (1 / γ_S) * ‖A₁ - A₂‖ := h1
    _ ≤ (1 / γ_S ^ 3) * ‖Z₁ - Z₂‖ + (1 / γ_S ^ 3) * ‖A₁ - A₂‖ := by gcongr
    _ = (1 / γ_S ^ 3) * (‖Z₁ - Z₂‖ + ‖A₁ - A₂‖) := by ring

/-- Helper bound: for `a ≥ c > 0` and `b ≥ c > 0`,
`|√a - √b| ≤ |a - b| / (2 * √c)`. -/
private lemma abs_sqrt_sub_sqrt_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / (2 * Real.sqrt c) := by
  have ha0 : 0 ≤ a := hc.le.trans ha
  have hb0 : 0 ≤ b := hc.le.trans hb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsa : Real.sqrt c ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt c ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsum_ge : 2 * Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by linarith
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
  have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    calc (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)
        = Real.sqrt a * Real.sqrt a - Real.sqrt b * Real.sqrt b := by ring
      _ = a - b := by rw [Real.mul_self_sqrt ha0, Real.mul_self_sqrt hb0]
  have habs : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff]
  rw [le_div_iff₀ (by positivity)]
  calc |Real.sqrt a - Real.sqrt b| * (2 * Real.sqrt c)
      ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    _ = |a - b| := habs

/-- **Lipschitz continuity of `γ(μ, ν) = 1 / √(μ * ν)` on `[γ_S, 1] × [1, 1 / γ_S]`
(Appendix B.1, `\eqref{equ:99}`)**: for `0 < γ_S ≤ 1`, `μ₁, μ₂ ∈ [γ_S, 1]`, and
`ν₁, ν₂ ∈ [1, 1 / γ_S]`,
`|paramGamma μ₁ ν₁ - paramGamma μ₂ ν₂| ≤
  (1 / (2 * γ_S ^ 2 * Real.sqrt γ_S)) * (|μ₁ - μ₂| + |ν₁ - ν₂|)`. -/
theorem abs_paramGamma_sub_le {γ_S μ₁ ν₁ μ₂ ν₂ : ℝ}
    (hγ : 0 < γ_S) (hγ1 : γ_S ≤ 1)
    (hμ₁ : γ_S ≤ μ₁ ∧ μ₁ ≤ 1) (hν₁ : 1 ≤ ν₁ ∧ ν₁ ≤ 1 / γ_S)
    (hμ₂ : γ_S ≤ μ₂ ∧ μ₂ ≤ 1) (hν₂ : 1 ≤ ν₂ ∧ ν₂ ≤ 1 / γ_S) :
    |paramGamma μ₁ ν₁ - paramGamma μ₂ ν₂| ≤
      (1 / (2 * γ_S ^ 2 * Real.sqrt γ_S)) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by
  simp only [paramGamma_def]
  have h1 : γ_S ≤ μ₁ * ν₁ := by nlinarith [hμ₁.1, hν₁.1]
  have h2 : γ_S ≤ μ₂ * ν₂ := by nlinarith [hμ₂.1, hν₂.1]
  have hsγ : 0 < Real.sqrt γ_S := Real.sqrt_pos.mpr hγ
  have hs1 : Real.sqrt γ_S ≤ Real.sqrt (μ₁ * ν₁) := Real.sqrt_le_sqrt h1
  have hs2 : Real.sqrt γ_S ≤ Real.sqrt (μ₂ * ν₂) := Real.sqrt_le_sqrt h2
  have hs1_pos : 0 < Real.sqrt (μ₁ * ν₁) := lt_of_lt_of_le hsγ hs1
  have hs2_pos : 0 < Real.sqrt (μ₂ * ν₂) := lt_of_lt_of_le hsγ hs2
  have hprod_ge : γ_S ≤ Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) := by
    calc γ_S = Real.sqrt γ_S * Real.sqrt γ_S := (Real.mul_self_sqrt hγ.le).symm
      _ ≤ Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) := mul_le_mul hs1 hs2 hsγ.le hs1_pos.le
  have hfrac :
      |1 / Real.sqrt (μ₁ * ν₁) - 1 / Real.sqrt (μ₂ * ν₂)| =
        |Real.sqrt (μ₁ * ν₁) - Real.sqrt (μ₂ * ν₂)| /
          (Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂)) := by
    rw [div_sub_div _ _ hs1_pos.ne' hs2_pos.ne', one_mul, mul_one, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hs1_pos hs2_pos)]
  have hmul_diff : |μ₁ * ν₁ - μ₂ * ν₂| ≤ (1 / γ_S) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by
    have hid : μ₁ * ν₁ - μ₂ * ν₂ = (μ₁ - μ₂) * ν₁ + μ₂ * (ν₁ - ν₂) := by ring
    have hμ₂_pos : 0 ≤ μ₂ := hγ.le.trans hμ₂.1
    have hν₁_pos : 0 ≤ ν₁ := zero_le_one.trans hν₁.1
    have h1_le_inv : 1 ≤ 1 / γ_S := one_le_one_div hγ hγ1
    calc |μ₁ * ν₁ - μ₂ * ν₂|
        = |(μ₁ - μ₂) * ν₁ + μ₂ * (ν₁ - ν₂)| := by rw [hid]
      _ ≤ |(μ₁ - μ₂) * ν₁| + |μ₂ * (ν₁ - ν₂)| := abs_add_le _ _
      _ = |μ₁ - μ₂| * ν₁ + μ₂ * |ν₁ - ν₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hν₁_pos, abs_of_nonneg hμ₂_pos]
      _ ≤ |μ₁ - μ₂| * (1 / γ_S) + 1 * |ν₁ - ν₂| :=
          add_le_add (mul_le_mul_of_nonneg_left hν₁.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hμ₂.2 (abs_nonneg _))
      _ ≤ |μ₁ - μ₂| * (1 / γ_S) + (1 / γ_S) * |ν₁ - ν₂| := by gcongr
      _ = (1 / γ_S) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by ring
  calc |1 / Real.sqrt (μ₁ * ν₁) - 1 / Real.sqrt (μ₂ * ν₂)|
      = |Real.sqrt (μ₁ * ν₁) - Real.sqrt (μ₂ * ν₂)| /
          (Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂)) := hfrac
    _ ≤ (|μ₁ * ν₁ - μ₂ * ν₂| / (2 * Real.sqrt γ_S)) / γ_S :=
        div_le_div₀ (div_nonneg (abs_nonneg _) (by positivity))
          (abs_sqrt_sub_sqrt_le hγ h1 h2) hγ hprod_ge
    _ ≤ (((1 / γ_S) * (|μ₁ - μ₂| + |ν₁ - ν₂|)) / (2 * Real.sqrt γ_S)) / γ_S :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hmul_diff (by positivity)) hγ.le
    _ = (1 / (2 * γ_S ^ 2 * Real.sqrt γ_S)) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by ring

/-- **Lipschitz continuity of `β(μ, ν) = 1 - √(μ / ν)` on `[γ_S, 1] × [1, 1 / γ_S]`
(Appendix B.1, `\eqref{equ:99}`)**: for `0 < γ_S`, `μ₁, μ₂ ∈ [γ_S, 1]`, and
`ν₁, ν₂ ∈ [1, 1 / γ_S]`,
`|paramBeta μ₁ ν₁ - paramBeta μ₂ ν₂| ≤
  (1 / (2 * γ_S)) * (|μ₁ - μ₂| + |ν₁ - ν₂|)`. -/
theorem abs_paramBeta_sub_le {γ_S μ₁ ν₁ μ₂ ν₂ : ℝ}
    (hγ : 0 < γ_S)
    (hμ₁ : γ_S ≤ μ₁ ∧ μ₁ ≤ 1) (hν₁ : 1 ≤ ν₁ ∧ ν₁ ≤ 1 / γ_S)
    (hμ₂ : γ_S ≤ μ₂ ∧ μ₂ ≤ 1) (hν₂ : 1 ≤ ν₂ ∧ ν₂ ≤ 1 / γ_S) :
    |paramBeta μ₁ ν₁ - paramBeta μ₂ ν₂| ≤
      (1 / (2 * γ_S)) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by
  simp only [paramBeta_def]
  have hν₁_pos : 0 < ν₁ := lt_of_lt_of_le zero_lt_one hν₁.1
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le zero_lt_one hν₂.1
  have h1 : γ_S ^ 2 ≤ μ₁ / ν₁ := by
    calc γ_S ^ 2 = γ_S / (1 / γ_S) := by field_simp [hγ.ne']
      _ ≤ μ₁ / ν₁ := div_le_div₀ (hγ.le.trans hμ₁.1) hμ₁.1 hν₁_pos hν₁.2
  have h2 : γ_S ^ 2 ≤ μ₂ / ν₂ := by
    calc γ_S ^ 2 = γ_S / (1 / γ_S) := by field_simp [hγ.ne']
      _ ≤ μ₂ / ν₂ := div_le_div₀ (hγ.le.trans hμ₂.1) hμ₂.1 hν₂_pos hν₂.2
  have hdiv_diff : |μ₁ / ν₁ - μ₂ / ν₂| ≤ |μ₁ - μ₂| + |ν₁ - ν₂| := by
    have hid : μ₁ / ν₁ - μ₂ / ν₂ = (μ₁ - μ₂) / ν₁ + (μ₂ / (ν₁ * ν₂)) * (ν₂ - ν₁) := by
      field_simp [hν₁_pos.ne', hν₂_pos.ne']
      ring
    have hμ₂_nn : 0 ≤ μ₂ := hγ.le.trans hμ₂.1
    have h1_le_ν₁ν₂ : 1 ≤ ν₁ * ν₂ := by nlinarith [hν₁.1, hν₂.1]
    have hratio_le : μ₂ / (ν₁ * ν₂) ≤ 1 := by
      rw [div_le_iff₀ (mul_pos hν₁_pos hν₂_pos)]
      linarith [hμ₂.2, h1_le_ν₁ν₂]
    calc |μ₁ / ν₁ - μ₂ / ν₂|
        = |(μ₁ - μ₂) / ν₁ + (μ₂ / (ν₁ * ν₂)) * (ν₂ - ν₁)| := by rw [hid]
      _ ≤ |(μ₁ - μ₂) / ν₁| + |(μ₂ / (ν₁ * ν₂)) * (ν₂ - ν₁)| := abs_add_le _ _
      _ = |μ₁ - μ₂| / ν₁ + (μ₂ / (ν₁ * ν₂)) * |ν₁ - ν₂| := by
          rw [abs_div, abs_of_pos hν₁_pos, abs_mul,
            abs_of_nonneg (div_nonneg hμ₂_nn (mul_pos hν₁_pos hν₂_pos).le),
            abs_sub_comm ν₂ ν₁]
      _ ≤ |μ₁ - μ₂| / 1 + 1 * |ν₁ - ν₂| :=
          add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hν₁.1)
            (mul_le_mul_of_nonneg_right hratio_le (abs_nonneg _))
      _ = |μ₁ - μ₂| + |ν₁ - ν₂| := by ring
  have hsub : (1 - Real.sqrt (μ₁ / ν₁)) - (1 - Real.sqrt (μ₂ / ν₂)) =
      -(Real.sqrt (μ₁ / ν₁) - Real.sqrt (μ₂ / ν₂)) := by ring
  rw [hsub, abs_neg]
  calc |Real.sqrt (μ₁ / ν₁) - Real.sqrt (μ₂ / ν₂)|
      ≤ |μ₁ / ν₁ - μ₂ / ν₂| / (2 * Real.sqrt (γ_S ^ 2)) :=
        abs_sqrt_sub_sqrt_le (sq_pos_of_pos hγ) h1 h2
    _ = |μ₁ / ν₁ - μ₂ / ν₂| / (2 * γ_S) := by rw [Real.sqrt_sq hγ.le]
    _ ≤ (|μ₁ - μ₂| + |ν₁ - ν₂|) / (2 * γ_S) :=
        div_le_div_of_nonneg_right hdiv_diff (by positivity)
    _ = (1 / (2 * γ_S)) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by ring

/-- **Lipschitz continuity of `α(μ, ν) = 1 / (1 + √(ν / μ))` on `[γ_S, 1] × [1, 1 / γ_S]`
(Appendix B.1, `\eqref{equ:99}`)**: for `0 < γ_S ≤ 1`, `μ₁, μ₂ ∈ [γ_S, 1]`, and
`ν₁, ν₂ ∈ [1, 1 / γ_S]`,
`|paramAlpha μ₁ ν₁ - paramAlpha μ₂ ν₂| ≤
  (1 / (8 * γ_S ^ 3)) * (|μ₁ - μ₂| + |ν₁ - ν₂|)`. -/
theorem abs_paramAlpha_sub_le {γ_S μ₁ ν₁ μ₂ ν₂ : ℝ}
    (hγ : 0 < γ_S) (hγ1 : γ_S ≤ 1)
    (hμ₁ : γ_S ≤ μ₁ ∧ μ₁ ≤ 1) (hν₁ : 1 ≤ ν₁ ∧ ν₁ ≤ 1 / γ_S)
    (hμ₂ : γ_S ≤ μ₂ ∧ μ₂ ≤ 1) (hν₂ : 1 ≤ ν₂ ∧ ν₂ ≤ 1 / γ_S) :
    |paramAlpha μ₁ ν₁ - paramAlpha μ₂ ν₂| ≤
      (1 / (8 * γ_S ^ 3)) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by
  have hμ₁_pos : 0 < μ₁ := lt_of_lt_of_le hγ hμ₁.1
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hγ hμ₂.1
  have hν₁_pos : 0 < ν₁ := lt_of_lt_of_le zero_lt_one hν₁.1
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le zero_lt_one hν₂.1
  rw [paramAlpha_def, paramAlpha_def, paramGamma_mul_right hμ₁_pos hν₁_pos,
    paramGamma_mul_right hμ₂_pos hν₂_pos]
  have h1 : 1 ≤ ν₁ / μ₁ := (one_le_div hμ₁_pos).mpr (hμ₁.2.trans hν₁.1)
  have h2 : 1 ≤ ν₂ / μ₂ := (one_le_div hμ₂_pos).mpr (hμ₂.2.trans hν₂.1)
  have hs1 : 1 ≤ Real.sqrt (ν₁ / μ₁) := by simpa using Real.sqrt_le_sqrt h1
  have hs2 : 1 ≤ Real.sqrt (ν₂ / μ₂) := by simpa using Real.sqrt_le_sqrt h2
  have hd1_ge : 2 ≤ 1 + Real.sqrt (ν₁ / μ₁) := by linarith
  have hd2_ge : 2 ≤ 1 + Real.sqrt (ν₂ / μ₂) := by linarith
  have hd1_pos : 0 < 1 + Real.sqrt (ν₁ / μ₁) := by linarith
  have hd2_pos : 0 < 1 + Real.sqrt (ν₂ / μ₂) := by linarith
  have hprod_ge : 4 ≤ (1 + Real.sqrt (ν₁ / μ₁)) * (1 + Real.sqrt (ν₂ / μ₂)) := by
    nlinarith
  have hfrac :
      |1 / (1 + Real.sqrt (ν₁ / μ₁)) - 1 / (1 + Real.sqrt (ν₂ / μ₂))| =
        |Real.sqrt (ν₁ / μ₁) - Real.sqrt (ν₂ / μ₂)| /
          ((1 + Real.sqrt (ν₁ / μ₁)) * (1 + Real.sqrt (ν₂ / μ₂))) := by
    rw [div_sub_div _ _ hd1_pos.ne' hd2_pos.ne', one_mul, mul_one,
      add_sub_add_left_eq_sub, abs_div, abs_sub_comm, abs_of_pos (mul_pos hd1_pos hd2_pos)]
  have hdiv_diff : |ν₁ / μ₁ - ν₂ / μ₂| ≤ (1 / γ_S ^ 3) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by
    have hid : ν₁ / μ₁ - ν₂ / μ₂ = (ν₁ - ν₂) / μ₁ + (ν₂ / (μ₁ * μ₂)) * (μ₂ - μ₁) := by
      field_simp [hμ₁_pos.ne', hμ₂_pos.ne']
      ring
    have hν₂_nn : 0 ≤ ν₂ := zero_le_one.trans hν₂.1
    have hμμ_ge : γ_S ^ 2 ≤ μ₁ * μ₂ := by
      calc γ_S ^ 2 = γ_S * γ_S := sq γ_S
        _ ≤ μ₁ * μ₂ := mul_le_mul hμ₁.1 hμ₂.1 hγ.le hμ₁_pos.le
    have h1_le : 1 / μ₁ ≤ 1 / γ_S ^ 3 := by
      have hpow : γ_S ^ 3 ≤ μ₁ := by
        calc γ_S ^ 3 ≤ γ_S := by nlinarith [sq_nonneg γ_S]
          _ ≤ μ₁ := hμ₁.1
      exact one_div_le_one_div_of_le (pow_pos hγ 3) hpow
    have h2_le : ν₂ / (μ₁ * μ₂) ≤ 1 / γ_S ^ 3 := by
      calc ν₂ / (μ₁ * μ₂) ≤ (1 / γ_S) / γ_S ^ 2 :=
              div_le_div₀ (by positivity) hν₂.2 (sq_pos_of_pos hγ) hμμ_ge
        _ = 1 / γ_S ^ 3 := by ring
    calc |ν₁ / μ₁ - ν₂ / μ₂|
        = |(ν₁ - ν₂) / μ₁ + (ν₂ / (μ₁ * μ₂)) * (μ₂ - μ₁)| := by rw [hid]
      _ ≤ |(ν₁ - ν₂) / μ₁| + |(ν₂ / (μ₁ * μ₂)) * (μ₂ - μ₁)| := abs_add_le _ _
      _ = (1 / μ₁) * |ν₁ - ν₂| + (ν₂ / (μ₁ * μ₂)) * |μ₁ - μ₂| := by
          rw [abs_div, abs_of_pos hμ₁_pos, one_div_mul_eq_div,
            abs_mul, abs_of_nonneg (div_nonneg hν₂_nn (mul_pos hμ₁_pos hμ₂_pos).le),
            abs_sub_comm μ₂ μ₁]
      _ ≤ (1 / γ_S ^ 3) * |ν₁ - ν₂| + (1 / γ_S ^ 3) * |μ₁ - μ₂| :=
          add_le_add (mul_le_mul_of_nonneg_right h1_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
      _ = (1 / γ_S ^ 3) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by ring
  have hsqrt_le : |Real.sqrt (ν₁ / μ₁) - Real.sqrt (ν₂ / μ₂)| ≤ |ν₁ / μ₁ - ν₂ / μ₂| / 2 := by
    simpa only [Real.sqrt_one, mul_one] using abs_sqrt_sub_sqrt_le zero_lt_one h1 h2
  calc |1 / (1 + Real.sqrt (ν₁ / μ₁)) - 1 / (1 + Real.sqrt (ν₂ / μ₂))|
      = |Real.sqrt (ν₁ / μ₁) - Real.sqrt (ν₂ / μ₂)| /
          ((1 + Real.sqrt (ν₁ / μ₁)) * (1 + Real.sqrt (ν₂ / μ₂))) := hfrac
    _ ≤ (|ν₁ / μ₁ - ν₂ / μ₂| / 2) / 4 :=
        div_le_div₀ (div_nonneg (abs_nonneg _) zero_le_two) hsqrt_le (by norm_num) hprod_ge
    _ ≤ (((1 / γ_S ^ 3) * (|μ₁ - μ₂| + |ν₁ - ν₂|)) / 2) / 4 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hdiv_diff zero_le_two) (by norm_num)
    _ = (1 / (8 * γ_S ^ 3)) * (|μ₁ - μ₂| + |ν₁ - ν₂|) := by ring

end AccelParameterLipschitz

end Papers.arxiv_2604_23436
