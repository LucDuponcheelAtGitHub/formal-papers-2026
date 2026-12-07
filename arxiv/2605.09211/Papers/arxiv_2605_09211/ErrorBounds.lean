module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "A Variational Equation and
   Lower Bound for the Linear Least-Squares Backward Error", arXiv:2605.09211 (v1),
   https://arxiv.org/abs/2605.09211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.KarlsonWalden

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.IndefinitePencil.HyperbolicCS
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Spectral
import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_09211.MainDecomposition
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Sketched Lower and Upper Bounds for the Single-Right-Hand-Side Backward Error

Formalization of Section 5 (`main.tex:554-625`) and Appendix A (`main.tex:687-738`) of Eric
Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward Error*
(`arXiv:2605.09211v1`):

1. **Sketched approximate optimal direction (`sketchedTestVec`, `sketchedTestVecPinv`)**:
   definition of $\widetilde{p} = ((SA)^{\top}(SA) + (\|r\|_2^2 - \mu_{\text{est}}^2)I_n)^{-1}
   A^{\top} r$ (Eq. (12), `main.tex:580`) together with its Moore–Penrose pseudoinverse counterpart
   and equivalence when $\mu_{\text{est}}^2 < \|r\|_2^2$.
2. **Subspace-embedding accuracy theorem (`lowerBoundAccuracy`, Theorem 5, `main.tex:586-591`)**:
   for $\mu_{\text{est}} = 0$ and any $\eta$-subspace embedding $S$ of $A$ satisfying
   $(1 - \eta)\|A y\|_2 \le \|S(A y)\|_2 \le (1 + \eta)\|A y\|_2$ for all $y \in \mathbb{R}^n$,
   $$ \frac{1 - \eta^2}{1 + \eta^2} \nu(A, r)
      \le \mu\bigl(A \widetilde{p} / \|\widetilde{p}\|_2, r\bigr)
      \le \mu(A, r), $$
   proved unconditionally (covering $\eta < 0$, $0 \le \eta < 1$, $\eta \ge 1$, $r = 0$,
   $A^{\top} r = 0$, and rank-deficient $A$ without assuming invertibility of $A^{\top} A$) via the
   Kantorovich inequality (`Matrix.PosDef.dotProduct_mulVec_mul_dotProduct_inv_mulVec_le`)
   applied to the symmetric positive-definite whitened Gram operator
   $N = G_A^{-1/2} G_S G_A^{-1/2}$ with $G_A = A^{\top} A + \|r\|_2^2 I_n$ and
   $G_S = (SA)^{\top}(SA) + \|r\|_2^2 I_n$.
3. **Iterative refinement and estimate recycling (`sketchedTestVecRefine`,
   `sketchedTestVecRefine_fixedPoint_iff`, `sketchedTestVecRefine_exact_of_transpose_mul_eq`,
   `recycled_lower_bound_le`)**:
   one-step iterative refinement (Eq. (13), `main.tex:595`), fixed-point equivalence with
   the exact single-RHS generalized-eigenvector system, exact one-step convergence when
   $(SA)^{\top}(SA) = A^{\top} A$ (in particular $S^{\top} S = I_m$), and monotonicity of the
   recycled direction bound $\mu([A p], [r']) \le \mu(A, [r'])$ for $\|p\|_2 = 1$ across varying
   right-hand sides $r'$ (Section 5.1.2, `main.tex:600-601`).
4. **Rank-one residual and two-dimensional subspace upper bounds
   (`lsBinaryBackwardError_le_rankOne_residual`, `lsBinaryBackwardError_le_orth_proj`,
   Eq. (14) at `main.tex:609`, `exists_orth_basis_span_two_vectors`)**:
   the rank-one residual upper bound
   $\mu(A, [r]) \le \sqrt{\|\widetilde{u} \widetilde{u}^{\dagger} A\|_2^2 +
   \|(I_m - \widetilde{u} \widetilde{u}^{\dagger}) r\|_2^2}$ for
   $\widetilde{u} = A \widetilde{p} - r$,
   the subspace projection inequality $\mu(A, R) \le \mu(U^{\top} A, U^{\top} R)$ whenever
   $U^{\top} U = I_k$ and $U U^{\top} R = R$, and constructive thin-SVD existence of an orthonormal
   basis $U \in \mathbb{R}^{m \times \min(m, 2)}$ spanning $[A \widetilde{p}, r]$.
5. **Joint non-vacuity witness (`exists_joint_nonvacuity_witness`)**:
   concrete `2 × 2` full-column-rank non-diagonal witness certifying that all standing assumptions
   and main bounds hold simultaneously with strict inequalities $0 < \mu(A, [r]) < \|r\|_2$.

## Main declarations

- `Papers.arxiv_2605_09211.sketchedTestVec`, `Papers.arxiv_2605_09211.sketchedTestVec_def`,
  `Papers.arxiv_2605_09211.sketchedTestVecPinv`,
  `Papers.arxiv_2605_09211.sketchedTestVecPinv_def`,
  `Papers.arxiv_2605_09211.sketchedTestVec_eq_pinv_of_sq_lt`.
- `Papers.arxiv_2605_09211.lowerBoundAccuracy`.
- `Papers.arxiv_2605_09211.sketchedTestVecRefine`,
  `Papers.arxiv_2605_09211.sketchedTestVecRefine_def`,
  `Papers.arxiv_2605_09211.sketchedTestVecRefinePinv`,
  `Papers.arxiv_2605_09211.sketchedTestVecRefinePinv_def`,
  `Papers.arxiv_2605_09211.sketchedTestVecRefine_fixedPoint_iff`,
  `Papers.arxiv_2605_09211.sketchedTestVecRefine_exact_of_transpose_mul_eq`,
  `Papers.arxiv_2605_09211.recycled_lower_bound_le`.
- `Papers.arxiv_2605_09211.lsBinaryBackwardError_le_rankOne_residual`,
  `Papers.arxiv_2605_09211.lsBinaryBackwardError_le_orth_proj`,
  `Papers.arxiv_2605_09211.lsBinaryBackwardError_replicateCol_le_orth_proj`,
  `Papers.arxiv_2605_09211.exists_orth_basis_span_two_vectors`.
- `Papers.arxiv_2605_09211.exists_joint_nonvacuity_witness`.

## Source correspondence

- `main.tex` (Section 5 and Appendix A):
  - Eq. (12) (`main.tex:580`): `sketchedTestVec`, `sketchedTestVec_def`,
    `sketchedTestVecPinv`, `sketchedTestVec_eq_pinv_of_sq_lt`.
  - Theorem 5 (`main.tex:586-591`) and Appendix A (`main.tex:688-738`):
    `lowerBoundAccuracy`.
  - Eq. (13) (`main.tex:595`): `sketchedTestVecRefine`, `sketchedTestVecRefine_def`,
    `sketchedTestVecRefinePinv`, `sketchedTestVecRefine_fixedPoint_iff`,
    `sketchedTestVecRefine_exact_of_transpose_mul_eq`.
  - Subsection 5.1.2 (`main.tex:600-601`): `recycled_lower_bound_le`.
  - Rank-one residual bound and Eq. (14) (`main.tex:605-611`):
    `lsBinaryBackwardError_le_rankOne_residual`, `lsBinaryBackwardError_le_orth_proj`,
    `lsBinaryBackwardError_replicateCol_le_orth_proj`, `exists_orth_basis_span_two_vectors`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped MatrixOrder

namespace Papers.arxiv_2605_09211

/-! ### 1. Private Linear-Algebra Helpers -/

section PrivateHelpers

private lemma dotProduct_mulVec_comm'' {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (K : Matrix α β ℝ) (w : β → ℝ) : (K *ᵥ w) ⬝ᵥ u = (Kᵀ *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_mulVec_eq'' {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (K : Matrix α β ℝ) (w : β → ℝ) : u ⬝ᵥ (K *ᵥ w) = (Kᵀ *ᵥ u) ⬝ᵥ w :=
  (dotProduct_comm u (K *ᵥ w)).trans (dotProduct_mulVec_comm'' u K w)

private lemma norm_toLp_sq_eq_dotProduct' {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private lemma norm_toLp_pos_of_ne_zero' {α : Type*} [Fintype α] {x : α → ℝ} (hx : x ≠ 0) :
    0 < ‖WithLp.toLp 2 x‖ :=
  norm_pos_iff.mpr fun h0 ↦ hx (by simpa using congrArg WithLp.ofLp h0)

private lemma frobenius_norm_sq_replicateCol'' {m : ℕ} (r : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) r‖ ^ 2 = ‖WithLp.toLp 2 r‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul, EuclideanSpace.norm_sq_eq]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private lemma frobenius_norm_replicateCol'' {m : ℕ} (r : Fin m → ℝ) :
    ‖Matrix.replicateCol (Fin 1) r‖ = ‖WithLp.toLp 2 r‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_replicateCol'' r)

private lemma cfcSqrt_posDef_props {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    let S := CFC.sqrt G
    S.IsSymm ∧ IsUnit S ∧ S * S = G ∧ S⁻¹.IsSymm := by
  intro S
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hS_unit : IsUnit S := hG.isStrictlyPositive.isUnit_cfcSqrt G
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_psd.isHermitian.eq
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hSinv_symm : S⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS_symm.eq]
  exact ⟨hS_symm, hS_unit, hS_sq, hSinv_symm⟩

private lemma posDef_of_conj_posDef {n : ℕ} {B M : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (hBs : B.IsSymm) (hM : M.PosDef) : (B * M * B).PosDef := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, hBs.eq,
      show Mᵀ = M by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq,
      Matrix.mul_assoc]
  · intro x hx
    have hBx : B *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      have h1 := congrArg (B⁻¹ *ᵥ ·) h0
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] using h1
    have hquad : star x ⬝ᵥ ((B * M * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ x)) := by
      simp only [star_trivial]
      rw [← Matrix.mulVec_mulVec x (B * M) B, ← Matrix.mulVec_mulVec (B *ᵥ x) B M,
        dotProduct_mulVec_eq'', hBs.eq]
    rw [hquad]
    exact hM.dotProduct_mulVec_pos hBx

private lemma kantorovich_ratio_monotone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a + 1) ^ 2 / (4 * a) ≤ (b + 1) ^ 2 / (4 * b) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      (b + 1) ^ 2 * (4 * a) - (a + 1) ^ 2 * (4 * b) = 4 * (b - a) * (a * b - 1) := by ring
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2 : 0 ≤ a * b - 1 := by nlinarith
  have hprod : 0 ≤ 4 * (b - a) * (a * b - 1) := by positivity
  linarith

private lemma single_unit_le_lsBinaryBackwardError {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (p : Fin n → ℝ)
    (hp : ‖WithLp.toLp 2 p‖ = 1) :
    Matrix.lsBinaryBackwardError
        (Matrix.replicateCol (Fin 1) (A *ᵥ p)) (Matrix.replicateCol (Fin 1) r) ≤
      Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := by omega
    subst hn
    have hp0 : p = 0 := Subsingleton.elim p 0
    rw [hp0, WithLp.toLp_zero, norm_zero] at hp
    exact one_ne_zero hp.symm
  have hmin : min n 1 = 1 := Nat.min_eq_right hn_pos
  let P : Matrix (Fin n) (Fin (min n 1)) ℝ :=
    (Matrix.replicateCol (Fin 1) p).submatrix id (finCongr hmin)
  let Q : Matrix (Fin 1) (Fin (min n 1)) ℝ :=
    (1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix id (finCongr hmin)
  have hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin (min n 1)) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    have hpp : p ⬝ᵥ p = 1 := by rw [← norm_toLp_sq_eq_dotProduct', hp, one_pow]
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.replicateCol_apply, Matrix.one_apply, ↓reduceIte]
    exact hpp
  have hQ : Q ∈ Matrix.stiefelMatrixSet (Fin 1) (Fin (min n 1)) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    split_ifs with h
    · ring
    · exact absurd (Subsingleton.elim _ _) h
  have hdecomp := (isGreatest_mainDecomposition_sq A (Matrix.replicateCol (Fin 1) r)).2
    ⟨P, Q, hP, hQ, rfl⟩
  let i0 : Fin (min n 1) := ⟨0, by omega⟩
  have hcolP : P.col i0 = p := by ext k; rfl
  have hcolQ : Matrix.replicateCol (Fin 1) r *ᵥ Q.col i0 = r := by
    ext k
    simp only [Q, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.submatrix_apply, id_eq,
      Matrix.replicateCol_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply]
    split_ifs with h
    · exact mul_one _
    · exact absurd (Subsingleton.elim _ _) h
  have hsum_single :
      Matrix.lsBinaryBackwardError
          (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i0))
          (Matrix.replicateCol (Fin 1) (Matrix.replicateCol (Fin 1) r *ᵥ Q.col i0)) ^ 2 =
        ∑ i : Fin (min n 1), Matrix.lsBinaryBackwardError
          (Matrix.replicateCol (Fin 1) (A *ᵥ P.col i))
          (Matrix.replicateCol (Fin 1) (Matrix.replicateCol (Fin 1) r *ᵥ Q.col i)) ^ 2 := by
    symm
    exact Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ i0) h)
  rw [← hsum_single, hcolP, hcolQ] at hdecomp
  exact (sq_le_sq₀ (Matrix.lsBinaryBackwardError_nonneg _ _)
    (Matrix.lsBinaryBackwardError_nonneg _ _)).mp hdecomp

end PrivateHelpers

/-! ### 2. Sketched Test Vector (Eq. (12), `main.tex:580`) -/

section SketchedTestVector

/-- **Sketched approximate optimal direction**:
given $A \in \mathbb{R}^{m \times n}$, $r \in \mathbb{R}^m$, a sketching matrix
$S \in \mathbb{R}^{s \times m}$, and an estimate $\mu_{\text{est}} \in \mathbb{R}$,
$\widetilde{p} = ((SA)^{\top}(SA) + (\|r\|_2^2 - \mu_{\text{est}}^2) I_n)^{-1} A^{\top} r$. -/
noncomputable def sketchedTestVec {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) : Fin n → ℝ :=
  ((S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
    (Aᵀ *ᵥ r)

/-- Definitional expansion of `sketchedTestVec`. -/
theorem sketchedTestVec_def {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) :
    sketchedTestVec A r S μ_est =
      ((S * A)ᵀ * (S * A) +
        (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (Aᵀ *ᵥ r) := by
  unfold sketchedTestVec
  rfl

/-- Pseudoinverse variant of `sketchedTestVec` handling singular shifts $\mu_{\text{est}} = \|r\|_2$
when $SA$ is rank-deficient. -/
noncomputable def sketchedTestVecPinv {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) : Fin n → ℝ :=
  ((S * A)ᵀ * (S * A) +
      (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv *ᵥ
    (Aᵀ *ᵥ r)

/-- Definitional expansion of `sketchedTestVecPinv`. -/
theorem sketchedTestVecPinv_def {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) :
    sketchedTestVecPinv A r S μ_est =
      ((S * A)ᵀ * (S * A) +
        (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv *ᵥ
        (Aᵀ *ᵥ r) := by
  unfold sketchedTestVecPinv
  rfl

/-- When $\mu_{\text{est}}^2 < \|r\|_2^2$,
$(SA)^{\top}(SA) + (\|r\|_2^2 - \mu_{\text{est}}^2)I_n$ is symmetric positive definite,
so `sketchedTestVec` and `sketchedTestVecPinv` agree. -/
theorem sketchedTestVec_eq_pinv_of_sq_lt {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    {μ_est : ℝ} (hlt : μ_est ^ 2 < ‖WithLp.toLp 2 r‖ ^ 2) :
    sketchedTestVec A r S μ_est = sketchedTestVecPinv A r S μ_est := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    (S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM : M.PosDef := by
    dsimp only [M]
    rw [add_comm]
    exact (Matrix.PosDef.one.smul (sub_pos.mpr hlt)).add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (S * A))
  rw [sketchedTestVec_def, sketchedTestVecPinv_def, ← Matrix.IsUnit.pinv_eq_inv hM.isUnit]

end SketchedTestVector

/-! ### 3. Lower-Bound Accuracy Theorem -/

section LowerBoundAccuracy

/-- **Sketched lower-bound accuracy theorem**:
let $\widetilde{p} = ((SA)^{\top}(SA) + \|r\|_2^2 I_n)^{-1} A^{\top} r$ be `sketchedTestVec A r S 0`
and suppose $S \in \mathbb{R}^{s \times m}$ is an $\eta$-subspace embedding for $A$:
$(1 - \eta) \|A y\|_2 \le \|S(A y)\|_2 \le (1 + \eta) \|A y\|_2$ for all $y \in \mathbb{R}^n$. Then
$$ \frac{1 - \eta^2}{1 + \eta^2} \nu(A, r)
   \le \mu\bigl(A (\|\widetilde{p}\|_2^{-1} \widetilde{p}), [r]\bigr)
   \le \mu(A, [r]). $$ -/
theorem lowerBoundAccuracy {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    {η : ℝ}
    (hS_lo : ∀ y : Fin n → ℝ, (1 - η) * ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖)
    (hS_hi : ∀ y : Fin n → ℝ,
      ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ≤ (1 + η) * ‖WithLp.toLp 2 (A *ᵥ y)‖) :
    let pTilde : Fin n → ℝ := sketchedTestVec A r S 0
    let pUnit : Fin n → ℝ := ‖WithLp.toLp 2 pTilde‖⁻¹ • pTilde
    (1 - η ^ 2) / (1 + η ^ 2) * Matrix.karlsonWaldenVec A r ≤
      Matrix.lsBinaryBackwardError
        (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit)) (Matrix.replicateCol (Fin 1) r) ∧
      Matrix.lsBinaryBackwardError
        (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit)) (Matrix.replicateCol (Fin 1) r) ≤
        Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) := by
  intro pTilde pUnit
  have hRHS :
      Matrix.lsBinaryBackwardError
          (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit)) (Matrix.replicateCol (Fin 1) r) ≤
        Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) := by
    by_cases hp0 : pTilde = 0
    · have hu0 : pUnit = 0 := by simp [pUnit, hp0]
      rw [hu0, Matrix.mulVec_zero, Matrix.replicateCol_zero, Matrix.lsBinaryBackwardError_zero_left]
      exact Matrix.lsBinaryBackwardError_nonneg _ _
    · have hp_pos : 0 < ‖WithLp.toLp 2 pTilde‖ := norm_toLp_pos_of_ne_zero' hp0
      have hp_norm : ‖WithLp.toLp 2 pUnit‖ = 1 := by
        rw [show pUnit = ‖WithLp.toLp 2 pTilde‖⁻¹ • pTilde from rfl, WithLp.toLp_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
      exact single_unit_le_lsBinaryBackwardError A r pUnit hp_norm
  refine ⟨?_, hRHS⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · by_cases hAtr0 : Aᵀ *ᵥ r = 0
    · have hnu0 : Matrix.karlsonWaldenVec A r = 0 := by
        rw [Matrix.karlsonWaldenVec_eq_cfcSqrt, hAtr0, Matrix.mulVec_zero, WithLp.toLp_zero,
          norm_zero]
      rw [hnu0, mul_zero]
      exact Matrix.lsBinaryBackwardError_nonneg _ _
    · by_cases hη0 : η < 0
      · exfalso
        apply hAtr0
        have hA_zero : ∀ y : Fin n → ℝ, A *ᵥ y = 0 := by
          intro y
          have hlo := hS_lo y
          have hhi := hS_hi y
          have hAy_le : ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ 0 := by
            nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ y))]
          have hAy0 : ‖WithLp.toLp 2 (A *ᵥ y)‖ = 0 := le_antisymm hAy_le (norm_nonneg _)
          simpa using congrArg WithLp.ofLp (norm_eq_zero.mp hAy0)
        ext j
        have hcol0 : A *ᵥ (Pi.single j 1) = 0 := hA_zero (Pi.single j 1)
        have hdot := dotProduct_mulVec_comm'' r A (Pi.single j 1)
        rw [hcol0, zero_dotProduct] at hdot
        simpa [dotProduct, Pi.single_apply] using hdot.symm
      · push Not at hη0
        by_cases hη1 : 1 ≤ η
        · have hfac_nonpos : (1 - η ^ 2) / (1 + η ^ 2) ≤ 0 := by
            have hnum : 1 - η ^ 2 ≤ 0 := by nlinarith
            have hden : 0 < 1 + η ^ 2 := by positivity
            exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
          exact (mul_nonpos_of_nonpos_of_nonneg hfac_nonpos
            (Matrix.karlsonWaldenVec_nonneg A r)).trans (Matrix.lsBinaryBackwardError_nonneg _ _)
        · push Not at hη1
          have hn_pos : 0 < n := by
            by_contra hn0
            have hn : n = 0 := by omega
            subst hn
            exact hAtr0 (Subsingleton.elim _ _)
          have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
          have hr_pos : 0 < ‖WithLp.toLp 2 r‖ := norm_toLp_pos_of_ne_zero' hr0
          have hr2_pos : 0 < ‖WithLp.toLp 2 r‖ ^ 2 := sq_pos_of_pos hr_pos
          let GA : Matrix (Fin n) (Fin n) ℝ :=
            Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
          let GS : Matrix (Fin n) (Fin n) ℝ :=
            (S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
          have hGA_pd : GA.PosDef := by
            dsimp only [GA]
            rw [add_comm]
            exact (Matrix.PosDef.one.smul hr2_pos).add_posSemidef (by
              simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.posSemidef_conjTranspose_mul_self A)
          have hGS_pd : GS.PosDef := by
            dsimp only [GS]
            rw [add_comm]
            exact (Matrix.PosDef.one.smul hr2_pos).add_posSemidef (by
              simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.posSemidef_conjTranspose_mul_self (S * A))
          let SA : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt GA
          obtain ⟨hSA_symm, hSA_unit, hSA_sq, hSAinv_symm⟩ := cfcSqrt_posDef_props hGA_pd
          have hSA_det : IsUnit SA.det := (Matrix.isUnit_iff_isUnit_det SA).mp hSA_unit
          have hSAinv_unit : IsUnit SA⁻¹ := by
            rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
            exact hSA_det.ringInverse
          let N : Matrix (Fin n) (Fin n) ℝ := SA⁻¹ * GS * SA⁻¹
          have hN_pd : N.PosDef := posDef_of_conj_posDef hSAinv_unit hSAinv_symm hGS_pd
          have hNinv_symm : N⁻¹.IsSymm := hN_pd.inv.isHermitian.isSymm
          let SN : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt N
          obtain ⟨hSN_symm, hSN_unit, hSN_sq, hSNinv_symm⟩ := cfcSqrt_posDef_props hN_pd
          have hSN_det : IsUnit SN.det := (Matrix.isUnit_iff_isUnit_det SN).mp hSN_unit
          have hNinv_eq : N⁻¹ = SN⁻¹ * SN⁻¹ := by
            apply Matrix.inv_eq_left_inv
            calc (SN⁻¹ * SN⁻¹) * N = (SN⁻¹ * SN⁻¹) * (SN * SN) := by rw [← hSN_sq]
              _ = SN⁻¹ * (SN⁻¹ * SN) * SN := by simp only [Matrix.mul_assoc]
              _ = SN⁻¹ * 1 * SN := by rw [Matrix.nonsing_inv_mul SN hSN_det]
              _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul SN hSN_det]
          have hGA_quad : ∀ y : Fin n → ℝ,
              y ⬝ᵥ (GA *ᵥ y) = ‖WithLp.toLp 2 (A *ᵥ y)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y) := by
            intro y
            simp only [GA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
              dotProduct_smul, smul_eq_mul]
            rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq'', Matrix.transpose_transpose,
              ← norm_toLp_sq_eq_dotProduct']
          have hGS_quad : ∀ y : Fin n → ℝ,
              y ⬝ᵥ (GS *ᵥ y) =
                ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y) := by
            intro y
            simp only [GS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
              dotProduct_smul, smul_eq_mul]
            rw [← Matrix.mulVec_mulVec y (S * A)ᵀ (S * A), dotProduct_mulVec_eq'',
              Matrix.transpose_transpose, ← Matrix.mulVec_mulVec y S A,
              ← norm_toLp_sq_eq_dotProduct']
          have hSA_quad : ∀ y : Fin n → ℝ, (SA *ᵥ y) ⬝ᵥ (SA *ᵥ y) = y ⬝ᵥ (GA *ᵥ y) := by
            intro y
            rw [dotProduct_mulVec_eq'', hSA_symm.eq, Matrix.mulVec_mulVec, hSA_sq, dotProduct_comm]
          have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
          have h1p_pos : 0 < 1 + η := by linarith
          have hN_lo : ∀ v : Fin n → ℝ, (1 - η) ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v) := by
            intro v
            let y : Fin n → ℝ := SA⁻¹ *ᵥ v
            have hSAy : SA *ᵥ y = v := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv SA hSA_det, Matrix.one_mulVec]
            have hvNv : v ⬝ᵥ (N *ᵥ v) = y ⬝ᵥ (GS *ᵥ y) := by
              dsimp only [N, y]
              rw [← Matrix.mulVec_mulVec v (SA⁻¹ * GS) SA⁻¹,
                ← Matrix.mulVec_mulVec (SA⁻¹ *ᵥ v) SA⁻¹ GS, dotProduct_mulVec_eq'', hSAinv_symm.eq]
            have hvv : v ⬝ᵥ v = y ⬝ᵥ (GA *ᵥ y) := by
              rw [← hSAy, hSA_quad]
            rw [hvNv, hvv, hGS_quad, hGA_quad]
            have hAy_sq : (1 - η) ^ 2 * ‖WithLp.toLp 2 (A *ᵥ y)‖ ^ 2 ≤
                ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ^ 2 := by
              calc (1 - η) ^ 2 * ‖WithLp.toLp 2 (A *ᵥ y)‖ ^ 2
                  = ((1 - η) * ‖WithLp.toLp 2 (A *ᵥ y)‖) ^ 2 := by ring
                _ ≤ ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (hS_lo y) 2
            have hr_sq : (1 - η) ^ 2 * (‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y)) ≤
                ‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y) := by
              have hle : (1 - η) ^ 2 ≤ 1 := by nlinarith
              have hyy : 0 ≤ y ⬝ᵥ y := by rw [← norm_toLp_sq_eq_dotProduct']; positivity
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (by positivity :
                0 ≤ ‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y))
            linarith
          have hN_hi : ∀ v : Fin n → ℝ, v ⬝ᵥ (N *ᵥ v) ≤ (1 + η) ^ 2 * (v ⬝ᵥ v) := by
            intro v
            let y : Fin n → ℝ := SA⁻¹ *ᵥ v
            have hSAy : SA *ᵥ y = v := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv SA hSA_det, Matrix.one_mulVec]
            have hvNv : v ⬝ᵥ (N *ᵥ v) = y ⬝ᵥ (GS *ᵥ y) := by
              dsimp only [N, y]
              rw [← Matrix.mulVec_mulVec v (SA⁻¹ * GS) SA⁻¹,
                ← Matrix.mulVec_mulVec (SA⁻¹ *ᵥ v) SA⁻¹ GS, dotProduct_mulVec_eq'', hSAinv_symm.eq]
            have hvv : v ⬝ᵥ v = y ⬝ᵥ (GA *ᵥ y) := by
              rw [← hSAy, hSA_quad]
            rw [hvNv, hvv, hGS_quad, hGA_quad]
            have hAy_sq : ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ^ 2 ≤
                (1 + η) ^ 2 * ‖WithLp.toLp 2 (A *ᵥ y)‖ ^ 2 := by
              calc ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ^ 2
                  ≤ ((1 + η) * ‖WithLp.toLp 2 (A *ᵥ y)‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hS_hi y) 2
                _ = (1 + η) ^ 2 * ‖WithLp.toLp 2 (A *ᵥ y)‖ ^ 2 := by ring
            have hr_sq : ‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y) ≤
                (1 + η) ^ 2 * (‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y)) := by
              have hge : 1 ≤ (1 + η) ^ 2 := by nlinarith
              have hyy : 0 ≤ y ⬝ᵥ y := by rw [← norm_toLp_sq_eq_dotProduct']; positivity
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hge (by positivity :
                0 ≤ ‖WithLp.toLp 2 r‖ ^ 2 * (y ⬝ᵥ y))
            linarith
          have hκ_le : hN_pd.spectralCond ≤ (1 + η) ^ 2 / (1 - η) ^ 2 :=
            hN_pd.spectralCond_le_of_rayleigh_bounds (sq_pos_of_pos h1m_pos) hN_lo hN_hi
          let w : Fin n → ℝ := SA⁻¹ *ᵥ (Aᵀ *ᵥ r)
          let x : Fin n → ℝ := SN⁻¹ *ᵥ w
          have hpTilde_eq : pTilde = GS⁻¹ *ᵥ (Aᵀ *ᵥ r) := by
            simp [pTilde, sketchedTestVec_def, GS]
          have hGSpTilde : GS *ᵥ pTilde = Aᵀ *ᵥ r := by
            rw [hpTilde_eq, Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv GS ((Matrix.isUnit_iff_isUnit_det GS).mp hGS_pd.isUnit),
              Matrix.one_mulVec]
          have hpTilde_ne : pTilde ≠ 0 := by
            intro hp0
            apply hAtr0
            rw [← hGSpTilde, hp0, Matrix.mulVec_zero]
          have hpTilde_pos : 0 < ‖WithLp.toLp 2 pTilde‖ := norm_toLp_pos_of_ne_zero' hpTilde_ne
          have hNinv_w : N⁻¹ *ᵥ w = SA *ᵥ pTilde := by
            have hNinv_formula : N⁻¹ = SA * GS⁻¹ * SA := by
              apply Matrix.inv_eq_left_inv
              calc (SA * GS⁻¹ * SA) * (SA⁻¹ * GS * SA⁻¹)
                  = SA * GS⁻¹ * (SA * SA⁻¹) * GS * SA⁻¹ := by simp only [Matrix.mul_assoc]
                _ = SA * GS⁻¹ * GS * SA⁻¹ := by
                  rw [Matrix.mul_nonsing_inv SA hSA_det, Matrix.mul_one]
                _ = SA * (GS⁻¹ * GS) * SA⁻¹ := by simp only [Matrix.mul_assoc]
                _ = SA * SA⁻¹ := by
                  have hGS_det : IsUnit GS.det :=
                    (Matrix.isUnit_iff_isUnit_det GS).mp hGS_pd.isUnit
                  rw [Matrix.nonsing_inv_mul GS hGS_det, Matrix.mul_one]
                _ = 1 := Matrix.mul_nonsing_inv SA hSA_det
            dsimp only [w]
            rw [hNinv_formula, ← Matrix.mulVec_mulVec (SA⁻¹ *ᵥ (Aᵀ *ᵥ r)) (SA * GS⁻¹) SA,
              ← Matrix.mulVec_mulVec (SA *ᵥ (SA⁻¹ *ᵥ (Aᵀ *ᵥ r))) SA GS⁻¹,
              Matrix.mulVec_mulVec (Aᵀ *ᵥ r) SA SA⁻¹, Matrix.mul_nonsing_inv SA hSA_det,
              Matrix.one_mulVec, ← hpTilde_eq]
          have hxNx : x ⬝ᵥ (N *ᵥ x) = Matrix.karlsonWaldenVec A r ^ 2 := by
            have hSN_id : SN⁻¹ * (N * SN⁻¹) = 1 := by
              rw [← hSN_sq]
              calc SN⁻¹ * (SN * SN * SN⁻¹)
                  = (SN⁻¹ * SN) * (SN * SN⁻¹) := by simp only [Matrix.mul_assoc]
                _ = 1 := by
                  rw [Matrix.nonsing_inv_mul SN hSN_det, Matrix.mul_nonsing_inv SN hSN_det,
                    Matrix.mul_one]
            calc x ⬝ᵥ (N *ᵥ x)
                = (SN⁻¹ *ᵥ w) ⬝ᵥ (N *ᵥ (SN⁻¹ *ᵥ w)) := rfl
              _ = w ⬝ᵥ (SN⁻¹ᵀ *ᵥ (N *ᵥ (SN⁻¹ *ᵥ w))) := by
                rw [dotProduct_comm, dotProduct_mulVec_eq'', dotProduct_comm]
              _ = w ⬝ᵥ (SN⁻¹ *ᵥ (N *ᵥ (SN⁻¹ *ᵥ w))) := by rw [hSNinv_symm.eq]
              _ = w ⬝ᵥ ((SN⁻¹ * (N * SN⁻¹)) *ᵥ w) := by
                rw [Matrix.mulVec_mulVec w N SN⁻¹, Matrix.mulVec_mulVec w SN⁻¹ (N * SN⁻¹)]
              _ = w ⬝ᵥ w := by rw [hSN_id, Matrix.one_mulVec]
              _ = Matrix.karlsonWaldenVec A r ^ 2 := by
                rw [Matrix.karlsonWaldenVec_eq_cfcSqrt, norm_toLp_sq_eq_dotProduct']
          have hxNinvx : x ⬝ᵥ (N⁻¹ *ᵥ x) =
              ‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2 := by
            have hSN_Ninv : SN⁻¹ * (N⁻¹ * SN⁻¹) = N⁻¹ * N⁻¹ := by
              rw [hNinv_eq]; simp only [Matrix.mul_assoc]
            calc x ⬝ᵥ (N⁻¹ *ᵥ x)
                = (SN⁻¹ *ᵥ w) ⬝ᵥ (N⁻¹ *ᵥ (SN⁻¹ *ᵥ w)) := rfl
              _ = w ⬝ᵥ (SN⁻¹ᵀ *ᵥ (N⁻¹ *ᵥ (SN⁻¹ *ᵥ w))) := by
                rw [dotProduct_comm, dotProduct_mulVec_eq'', dotProduct_comm]
              _ = w ⬝ᵥ (SN⁻¹ *ᵥ (N⁻¹ *ᵥ (SN⁻¹ *ᵥ w))) := by rw [hSNinv_symm.eq]
              _ = w ⬝ᵥ ((SN⁻¹ * (N⁻¹ * SN⁻¹)) *ᵥ w) := by
                rw [Matrix.mulVec_mulVec w N⁻¹ SN⁻¹, Matrix.mulVec_mulVec w SN⁻¹ (N⁻¹ * SN⁻¹)]
              _ = w ⬝ᵥ ((N⁻¹ * N⁻¹) *ᵥ w) := by rw [hSN_Ninv]
              _ = w ⬝ᵥ (N⁻¹ *ᵥ (N⁻¹ *ᵥ w)) := by rw [← Matrix.mulVec_mulVec w N⁻¹ N⁻¹]
              _ = w ⬝ᵥ (N⁻¹ *ᵥ (SA *ᵥ pTilde)) := by rw [hNinv_w]
              _ = (N⁻¹ᵀ *ᵥ w) ⬝ᵥ (SA *ᵥ pTilde) := dotProduct_mulVec_eq'' _ _ _
              _ = (SA *ᵥ pTilde) ⬝ᵥ (SA *ᵥ pTilde) := by rw [hNinv_symm.eq, hNinv_w]
              _ = ‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                    ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2 := by
                rw [hSA_quad, hGA_quad, norm_toLp_sq_eq_dotProduct' pTilde]
          have hxx : x ⬝ᵥ x = pTilde ⬝ᵥ (Aᵀ *ᵥ r) := by
            dsimp only [x]
            rw [dotProduct_mulVec_eq'', hSNinv_symm.eq, Matrix.mulVec_mulVec, ← hNinv_eq,
              hNinv_w]
            dsimp only [w]
            rw [dotProduct_mulVec_eq'', hSAinv_symm.eq,
              Matrix.mulVec_mulVec pTilde (CFC.sqrt GA)⁻¹ SA,
              show (CFC.sqrt GA)⁻¹ * SA = 1 from Matrix.nonsing_inv_mul SA hSA_det,
              Matrix.one_mulVec]
          have hkant := hN_pd.dotProduct_mulVec_mul_dotProduct_inv_mulVec_le x
          rw [hxNx, hxNinvx, hxx] at hkant
          let κ : ℝ := hN_pd.spectralCond
          have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hN_pd.one_le_spectralCond
          have hmin_pos : 0 < hN_pd.isHermitian.isSymm.minEigenvalue :=
            hN_pd.isSymm_minEigenvalue_pos
          have hcoeff_eq :
              (hN_pd.isHermitian.isSymm.maxEigenvalue +
                hN_pd.isHermitian.isSymm.minEigenvalue) ^ 2 /
                (4 * hN_pd.isHermitian.isSymm.maxEigenvalue *
                  hN_pd.isHermitian.isSymm.minEigenvalue) =
              (κ + 1) ^ 2 / (4 * κ) := by
            dsimp only [κ, Matrix.PosDef.spectralCond_def]
            field_simp [hmin_pos.ne']
          rw [hcoeff_eq] at hkant
          have hratio_mono := kantorovich_ratio_monotone hN_pd.one_le_spectralCond hκ_le
          have hratio_η :
              (((1 + η) ^ 2 / (1 - η) ^ 2 + 1) ^ 2 / (4 * ((1 + η) ^ 2 / (1 - η) ^ 2))) =
                ((1 + η ^ 2) / (1 - η ^ 2)) ^ 2 := by
            have h1m_ne : (1 - η) ^ 2 ≠ 0 := (sq_pos_of_pos h1m_pos).ne'
            have h1p_ne : (1 + η) ^ 2 ≠ 0 := (sq_pos_of_pos h1p_pos).ne'
            have h1m2_ne : 1 - η ^ 2 ≠ 0 := by nlinarith
            field_simp [h1m_ne, h1p_ne, h1m2_ne]
            ring
          have hkant_η :
              Matrix.karlsonWaldenVec A r ^ 2 *
                  (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                    ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2) ≤
                ((1 + η ^ 2) / (1 - η ^ 2)) ^ 2 * (pTilde ⬝ᵥ (Aᵀ *ᵥ r)) ^ 2 := by
            calc Matrix.karlsonWaldenVec A r ^ 2 *
                  (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                    ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2)
                ≤ (κ + 1) ^ 2 / (4 * κ) * (pTilde ⬝ᵥ (Aᵀ *ᵥ r)) ^ 2 := hkant
              _ ≤ ((1 + η) ^ 2 / (1 - η) ^ 2 + 1) ^ 2 / (4 * ((1 + η) ^ 2 / (1 - η) ^ 2)) *
                    (pTilde ⬝ᵥ (Aᵀ *ᵥ r)) ^ 2 :=
                  mul_le_mul_of_nonneg_right hratio_mono (sq_nonneg _)
              _ = ((1 + η ^ 2) / (1 - η ^ 2)) ^ 2 * (pTilde ⬝ᵥ (Aᵀ *ᵥ r)) ^ 2 := by
                  rw [hratio_η]
          have hkw_unit :
              Matrix.karlsonWaldenVec (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit)) r ≤
                Matrix.lsBinaryBackwardError
                  (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit)) (Matrix.replicateCol (Fin 1) r) :=
            Matrix.karlsonWaldenVec_le_lsBinaryBackwardError _ _
          have hkw_unit_ge :
              |pUnit ⬝ᵥ (Aᵀ *ᵥ r)| /
                  Real.sqrt (‖WithLp.toLp 2 (A *ᵥ pUnit)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) ≤
                Matrix.karlsonWaldenVec (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit)) r := by
            have h1 :
                |pUnit ⬝ᵥ (Aᵀ *ᵥ r)| /
                    Real.sqrt (‖WithLp.toLp 2 (A *ᵥ pUnit)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) =
                  |(![1] : Fin 1 → ℝ) ⬝ᵥ ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r)| /
                    Real.sqrt
                      (‖WithLp.toLp 2
                          (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit) *ᵥ (![1] : Fin 1 → ℝ))‖ ^ 2 +
                        ‖WithLp.toLp 2 r‖ ^ 2) := by
              have hdot :
                  (![1] : Fin 1 → ℝ) ⬝ᵥ ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r) =
                    pUnit ⬝ᵥ (Aᵀ *ᵥ r) := by
                simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
                  Finset.sum_singleton, Matrix.cons_val_zero, one_mul, Matrix.transpose_apply,
                  Matrix.replicateCol_apply, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
                ring
              have hmv :
                  Matrix.replicateCol (Fin 1) (A *ᵥ pUnit) *ᵥ (![1] : Fin 1 → ℝ) = A *ᵥ pUnit := by
                ext i; simp [Matrix.mulVec, dotProduct]
              rw [hdot, hmv]
            have hunit1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
              rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp
            have hbdd :
                BddAbove {x : ℝ | ∃ q : Fin 1 → ℝ, ‖WithLp.toLp 2 q‖ = 1 ∧
                  x = |q ⬝ᵥ ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r)| /
                    Real.sqrt
                      (‖WithLp.toLp 2 (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit) *ᵥ q)‖ ^ 2 +
                        ‖WithLp.toLp 2 r‖ ^ 2)} := by
              refine ⟨‖WithLp.toLp 2 ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r)‖ /
                  ‖WithLp.toLp 2 r‖, ?_⟩
              rintro _ ⟨q, hq, rfl⟩
              have hden : ‖WithLp.toLp 2 r‖ ≤
                  Real.sqrt
                    (‖WithLp.toLp 2 (Matrix.replicateCol (Fin 1) (A *ᵥ pUnit) *ᵥ q)‖ ^ 2 +
                      ‖WithLp.toLp 2 r‖ ^ 2) :=
                Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
              have hnum :
                  |q ⬝ᵥ ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r)| ≤
                    ‖WithLp.toLp 2 ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r)‖ := by
                have hin :
                    |q ⬝ᵥ ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r)| =
                      |⟪WithLp.toLp 2 q,
                          WithLp.toLp 2 ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r)⟫_ℝ| := by
                  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
                rw [hin]
                simpa only [hq, one_mul] using abs_real_inner_le_norm (WithLp.toLp 2 q)
                  (WithLp.toLp 2 ((Matrix.replicateCol (Fin 1) (A *ᵥ pUnit))ᵀ *ᵥ r))
              exact div_le_div₀ (norm_nonneg _) hnum hr_pos hden
            rw [h1, Matrix.karlsonWaldenVec_def]
            exact le_csSup hbdd ⟨![1], hunit1, rfl⟩
          have hscale_quot :
              |pUnit ⬝ᵥ (Aᵀ *ᵥ r)| /
                  Real.sqrt (‖WithLp.toLp 2 (A *ᵥ pUnit)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) =
                |pTilde ⬝ᵥ (Aᵀ *ᵥ r)| /
                  Real.sqrt
                    (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                      ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2) := by
            let γ : ℝ := ‖WithLp.toLp 2 pTilde‖⁻¹
            have hγ_pos : 0 < γ := inv_pos.mpr hpTilde_pos
            have hnum : |pUnit ⬝ᵥ (Aᵀ *ᵥ r)| = γ * |pTilde ⬝ᵥ (Aᵀ *ᵥ r)| := by
              rw [show pUnit = γ • pTilde from rfl, smul_dotProduct, smul_eq_mul, abs_mul,
                abs_of_pos hγ_pos]
            have hden :
                Real.sqrt (‖WithLp.toLp 2 (A *ᵥ pUnit)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) =
                  γ * Real.sqrt
                    (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                      ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2) := by
              rw [← Real.sqrt_sq hγ_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
              congr 1
              have hAp : ‖WithLp.toLp 2 (A *ᵥ pUnit)‖ ^ 2 =
                  γ ^ 2 * ‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 := by
                rw [show pUnit = γ • pTilde from rfl, Matrix.mulVec_smul, WithLp.toLp_smul,
                  norm_smul, mul_pow, Real.norm_of_nonneg hγ_pos.le]
              have hγp : γ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2 = 1 := by
                rw [← mul_pow, inv_mul_cancel₀ hpTilde_pos.ne', one_pow]
              rw [hAp]
              calc γ ^ 2 * ‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2
                  = γ ^ 2 * ‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                      (γ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2) * ‖WithLp.toLp 2 r‖ ^ 2 := by
                    rw [hγp, one_mul]
                _ = γ ^ 2 * (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                      ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2) := by ring
            rw [hnum, hden]
            exact mul_div_mul_left _ _ hγ_pos.ne'
          have h1m2_pos : 0 < 1 - η ^ 2 := by nlinarith
          have h1p2_pos : 0 < 1 + η ^ 2 := by positivity
          have hden_pos :
              0 < Real.sqrt
                (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                  ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2) :=
            Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
              (mul_pos hr2_pos (sq_pos_of_pos hpTilde_pos)))
          have hfinal_sq :
              ((1 - η ^ 2) / (1 + η ^ 2) * Matrix.karlsonWaldenVec A r) ^ 2 ≤
                (|pTilde ⬝ᵥ (Aᵀ *ᵥ r)| /
                  Real.sqrt
                    (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                      ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _)
              (mul_nonneg hr2_pos.le (sq_nonneg _))), sq_abs,
              le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _)
                (mul_pos hr2_pos (sq_pos_of_pos hpTilde_pos)))]
            have hfac_eq :
                ((1 - η ^ 2) / (1 + η ^ 2)) ^ 2 * (((1 + η ^ 2) / (1 - η ^ 2)) ^ 2) = 1 := by
              field_simp [h1m2_pos.ne', h1p2_pos.ne']
            calc ((1 - η ^ 2) / (1 + η ^ 2) * Matrix.karlsonWaldenVec A r) ^ 2 *
                  (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                    ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2)
                = ((1 - η ^ 2) / (1 + η ^ 2)) ^ 2 *
                    (Matrix.karlsonWaldenVec A r ^ 2 *
                      (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                        ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2)) := by ring
              _ ≤ ((1 - η ^ 2) / (1 + η ^ 2)) ^ 2 *
                    (((1 + η ^ 2) / (1 - η ^ 2)) ^ 2 * (pTilde ⬝ᵥ (Aᵀ *ᵥ r)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hkant_η (sq_nonneg _)
              _ = (((1 - η ^ 2) / (1 + η ^ 2)) ^ 2 * ((1 + η ^ 2) / (1 - η ^ 2)) ^ 2) *
                    (pTilde ⬝ᵥ (Aᵀ *ᵥ r)) ^ 2 := by ring
              _ = (pTilde ⬝ᵥ (Aᵀ *ᵥ r)) ^ 2 := by rw [hfac_eq, one_mul]
          have hfinal :
              (1 - η ^ 2) / (1 + η ^ 2) * Matrix.karlsonWaldenVec A r ≤
                |pTilde ⬝ᵥ (Aᵀ *ᵥ r)| /
                  Real.sqrt
                    (‖WithLp.toLp 2 (A *ᵥ pTilde)‖ ^ 2 +
                      ‖WithLp.toLp 2 r‖ ^ 2 * ‖WithLp.toLp 2 pTilde‖ ^ 2) :=
            (sq_le_sq₀ (mul_nonneg (div_nonneg h1m2_pos.le h1p2_pos.le)
              (Matrix.karlsonWaldenVec_nonneg A r))
              (div_nonneg (abs_nonneg _) hden_pos.le)).mp hfinal_sq
          exact hfinal.trans ((hscale_quot.symm.trans_le hkw_unit_ge).trans hkw_unit)

end LowerBoundAccuracy

/-! ### 4. Iterative Refinement and Estimate Recycling -/

section IterativeRefinementAndRecycling

/-- **Iterative refinement step**:
given a current direction $\widetilde{p}$ and estimate $\mu_{\text{est}}$,
$$ \widetilde{p}_{\text{next}} = \widetilde{p} +
   \bigl((SA)^{\top}(SA) + (\|r\|_2^2 - \mu_{\text{est}}^2)I_n\bigr)^{-1}
   \bigl(A^{\top}(r - A\widetilde{p}) - (\|r\|_2^2 - \mu_{\text{est}}^2)\widetilde{p}\bigr). $$ -/
noncomputable def sketchedTestVecRefine {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  p + ((S * A)ᵀ * (S * A) +
      (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
    (Aᵀ *ᵥ (r - A *ᵥ p) - (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • p)

/-- Definitional expansion of `sketchedTestVecRefine`. -/
theorem sketchedTestVecRefine_def {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) (p : Fin n → ℝ) :
    sketchedTestVecRefine A r S μ_est p =
      p + ((S * A)ᵀ * (S * A) +
        (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (Aᵀ *ᵥ (r - A *ᵥ p) - (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • p) := by
  unfold sketchedTestVecRefine
  rfl

/-- Pseudoinverse variant of `sketchedTestVecRefine`. -/
noncomputable def sketchedTestVecRefinePinv {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  p + ((S * A)ᵀ * (S * A) +
      (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv *ᵥ
    (Aᵀ *ᵥ (r - A *ᵥ p) - (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • p)

/-- Definitional expansion of `sketchedTestVecRefinePinv`. -/
theorem sketchedTestVecRefinePinv_def {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) (p : Fin n → ℝ) :
    sketchedTestVecRefinePinv A r S μ_est p =
      p + ((S * A)ᵀ * (S * A) +
        (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv *ᵥ
        (Aᵀ *ᵥ (r - A *ᵥ p) - (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • p) := by
  unfold sketchedTestVecRefinePinv
  rfl

/-- Fixed points of `sketchedTestVecRefine` when
$M_S = (SA)^{\top}(SA) + (\|r\|_2^2 - \mu_{\text{est}}^2)I_n$ is invertible are precisely the
solutions of the exact shifted normal equation
$(A^{\top} A + (\|r\|_2^2 - \mu_{\text{est}}^2) I_n) p = A^{\top} r$. -/
theorem sketchedTestVecRefine_fixedPoint_iff {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) (p : Fin n → ℝ)
    (hUnit : IsUnit ((S * A)ᵀ * (S * A) +
      (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    sketchedTestVecRefine A r S μ_est p = p ↔
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ p =
        Aᵀ *ᵥ r := by
  let MS : Matrix (Fin n) (Fin n) ℝ :=
    (S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hMSdet : IsUnit MS.det := (Matrix.isUnit_iff_isUnit_det MS).mp hUnit
  let res : Fin n → ℝ := Aᵀ *ᵥ (r - A *ᵥ p) - (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • p
  have hres_eq :
      res = Aᵀ *ᵥ r -
        (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ p := by
    dsimp only [res]
    rw [Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
    abel
  rw [sketchedTestVecRefine_def]
  change p + MS⁻¹ *ᵥ res = p ↔ _
  constructor
  · intro hfix
    have hinv0 : MS⁻¹ *ᵥ res = 0 := by
      have h := congrArg (· - p) hfix
      simpa using h
    have hres0 : res = 0 := by
      have h1 := congrArg (MS *ᵥ ·) hinv0
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MS hMSdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] using h1
    rw [hres_eq, sub_eq_zero] at hres0
    exact hres0.symm
  · intro hsol
    have hres0 : res = 0 := by rw [hres_eq, hsol, sub_self]
    rw [hres0, Matrix.mulVec_zero, add_zero]

/-- **Exact one-step convergence for an isometric sketch**: whenever $(SA)^{\top}(SA) = A^{\top} A$
(in particular whenever $S^{\top} S = I_m$) and
$M_A = A^{\top} A + (\|r\|_2^2 - \mu_{\text{est}}^2)I_n$ is invertible, one step of
`sketchedTestVecRefine` from any starting vector $p$ yields the exact shifted normal solution
$M_A^{-1} A^{\top} r$. -/
theorem sketchedTestVecRefine_exact_of_transpose_mul_eq {s m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (S : Matrix (Fin s) (Fin m) ℝ)
    (μ_est : ℝ) (p : Fin n → ℝ)
    (hGram : (S * A)ᵀ * (S * A) = Aᵀ * A)
    (hUnit : IsUnit (Aᵀ * A +
      (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    sketchedTestVecRefine A r S μ_est p =
      (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (Aᵀ *ᵥ r) := by
  let MA : Matrix (Fin n) (Fin n) ℝ :=
    Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hMAdet : IsUnit MA.det := (Matrix.isUnit_iff_isUnit_det MA).mp hUnit
  rw [sketchedTestVecRefine_def, hGram]
  change p + MA⁻¹ *ᵥ (Aᵀ *ᵥ (r - A *ᵥ p) - (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • p) =
    MA⁻¹ *ᵥ (Aᵀ *ᵥ r)
  have hres :
      Aᵀ *ᵥ (r - A *ᵥ p) - (‖WithLp.toLp 2 r‖ ^ 2 - μ_est ^ 2) • p =
        Aᵀ *ᵥ r - MA *ᵥ p := by
    dsimp only [MA]
    rw [Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
    abel
  have hMAp : MA⁻¹ *ᵥ (MA *ᵥ p) = p := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MA hMAdet, Matrix.one_mulVec]
  rw [hres, Matrix.mulVec_sub, hMAp]
  abel

/-- **Estimate recycling**:
for any unit direction $\|p\|_2 = 1$ (so $A p$ can be computed once and reused) and any residual
vector $r' \in \mathbb{R}^m$, $\mu([A p], [r']) \le \mu(A, [r'])$. -/
theorem recycled_lower_bound_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ) (hp : ‖WithLp.toLp 2 p‖ = 1)
    (r' : Fin m → ℝ) :
    Matrix.lsBinaryBackwardError
        (Matrix.replicateCol (Fin 1) (A *ᵥ p)) (Matrix.replicateCol (Fin 1) r') ≤
      Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r') :=
  single_unit_le_lsBinaryBackwardError A r' p hp

end IterativeRefinementAndRecycling

/-! ### 5. Upper Bounds -/

section UpperBounds

/-- **Rank-one residual upper bound**:
for $\widetilde{u} = A \widetilde{p} - r$ and $Y = [\widetilde{u}] \in \mathbb{R}^{m \times 1}$,
$\mu(A, [r]) \le \sqrt{\|(Y Y^{\dagger}) A\|_F^2 + \|(I_m - Y Y^{\dagger}) r\|_2^2}$,
and since $Y Y^{\dagger} A$ has rank at most $1$, its Frobenius norm equals its spectral norm
`Matrix.l2OpNorm ((Y * Y.pinv) * A)`. -/
theorem lsBinaryBackwardError_le_rankOne_residual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (pTilde : Fin n → ℝ) :
    let uTilde : Fin m → ℝ := A *ᵥ pTilde - r
    let Y : Matrix (Fin m) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) uTilde
    Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
      Real.sqrt
        (‖(Y * Y.pinv) * A‖ ^ 2 + ‖WithLp.toLp 2 ((1 - Y * Y.pinv) *ᵥ r)‖ ^ 2) ∧
      Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
        Real.sqrt
          (Matrix.l2OpNorm ((Y * Y.pinv) * A) ^ 2 +
            ‖WithLp.toLp 2 ((1 - Y * Y.pinv) *ᵥ r)‖ ^ 2) := by
  intro uTilde Y
  have hpinv_sq :=
    Matrix.lsBinaryBackwardError_sq_le_of_pinv A (Matrix.replicateCol (Fin 1) r) Y
  have hR_col :
      (1 - Y * Y.pinv) * Matrix.replicateCol (Fin 1) r =
        Matrix.replicateCol (Fin 1) ((1 - Y * Y.pinv) *ᵥ r) := by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hR_col, frobenius_norm_sq_replicateCol''] at hpinv_sq
  have hFrob :
      Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
        Real.sqrt (‖(Y * Y.pinv) * A‖ ^ 2 + ‖WithLp.toLp 2 ((1 - Y * Y.pinv) *ᵥ r)‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hpinv_sq
  refine ⟨hFrob, hFrob.trans (Real.sqrt_le_sqrt (add_le_add_left ?_ _))⟩
  let M : Matrix (Fin m) (Fin n) ℝ := (Y * Y.pinv) * A
  let c : Fin m → ℝ := fun i ↦ Y i 0
  let w : Fin n → ℝ := (Y.pinv * A)ᵀ *ᵥ Pi.single 0 1
  have hM_rank1 : ∀ i j, M i j = c i * w j := by
    intro i j
    dsimp only [M, c, w]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    congr 1
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hFrob_eq : ‖M‖ ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_mul_transpose, norm_toLp_sq_eq_dotProduct',
      norm_toLp_sq_eq_dotProduct']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hM_rank1,
      dotProduct]
    calc ∑ i : Fin m, ∑ j : Fin n, c i * w j * (c i * w j)
        = ∑ i : Fin m, c i * c i * ∑ j : Fin n, w j * w j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin m, c i * c i) * ∑ j : Fin n, w j * w j := (Finset.sum_mul _ _ _).symm
  have hOp_ge : ‖WithLp.toLp 2 c‖ * ‖WithLp.toLp 2 w‖ ≤ Matrix.l2OpNorm M := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖WithLp.toLp 2 w‖ := norm_toLp_pos_of_ne_zero' hw0
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (‖WithLp.toLp 2 w‖⁻¹ • w)
      have hx_norm : ‖x‖ = 1 := by
        dsimp only [x]
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      have hMx :
          Matrix.toEuclideanRectCLM M x =
            (‖WithLp.toLp 2 w‖) • (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin m)) := by
        ext i
        change (M *ᵥ (‖WithLp.toLp 2 w‖⁻¹ • w)) i = ‖WithLp.toLp 2 w‖ * c i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hM_rank1]
        have hsum :
            ∑ j : Fin n, c i * w j * (‖WithLp.toLp 2 w‖⁻¹ * w j) =
              c i * ‖WithLp.toLp 2 w‖⁻¹ * (w ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, ← norm_toLp_sq_eq_dotProduct']
        field_simp [hw_pos.ne']
      have hbound := (Matrix.toEuclideanRectCLM M).le_opNorm x
      rw [hMx, norm_smul, Real.norm_of_nonneg hw_pos.le, hx_norm, mul_one,
        ← Matrix.l2OpNorm_def, mul_comm] at hbound
      exact hbound
  calc ‖M‖ ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 := hFrob_eq
    _ = (‖WithLp.toLp 2 c‖ * ‖WithLp.toLp 2 w‖) ^ 2 := by ring
    _ ≤ Matrix.l2OpNorm M ^ 2 := pow_le_pow_left₀ (by positivity) hOp_ge 2

/-- **General subspace upper bound**:
whenever $U \in \mathbb{R}^{m \times k}$ has orthonormal columns ($U^{\top} U = I_k$) and its
column space contains the columns of $R$ ($U (U^{\top} R) = R$),
$\mu(A, R) \le \mu(U^{\top} A, U^{\top} R)$. -/
theorem lsBinaryBackwardError_le_orth_proj {m n d k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (hUR : U * (Uᵀ * R) = R) :
    Matrix.lsBinaryBackwardError A R ≤ Matrix.lsBinaryBackwardError (Uᵀ * A) (Uᵀ * R) := by
  refine (sq_le_sq₀ (Matrix.lsBinaryBackwardError_nonneg _ _)
    (Matrix.lsBinaryBackwardError_nonneg _ _)).mp ?_
  let P₀ : Matrix (Fin k) (Fin k) ℝ := Matrix.negEigProjector (Uᵀ * A) (Uᵀ * R)
  have hP₀s : P₀.IsSymm := Matrix.negEigProjector_isSymm (Uᵀ * A) (Uᵀ * R)
  have hP₀i : P₀ * P₀ = P₀ := Matrix.negEigProjector_mul_self (Uᵀ * A) (Uᵀ * R)
  let P : Matrix (Fin m) (Fin m) ℝ := U * P₀ * Uᵀ
  have hPs : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP₀s.eq]
    simp only [P, Matrix.mul_assoc]
  have hPi : P * P = P := by
    calc (U * P₀ * Uᵀ) * (U * P₀ * Uᵀ)
        = U * P₀ * (Uᵀ * U) * P₀ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (P₀ * P₀) * Uᵀ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * P₀ * Uᵀ := by rw [hP₀i]
  have hle := Matrix.lsBinaryBackwardError_sq_le_of_proj A R hPs hPi
  have hPA : ‖P * A‖ ^ 2 = ‖P₀ * (Uᵀ * A)‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul]
    have h1 : (P * A)ᵀ * (P * A) = (P₀ * (Uᵀ * A))ᵀ * (P₀ * (Uᵀ * A)) := by
      dsimp only [P]
      calc (U * P₀ * Uᵀ * A)ᵀ * (U * P₀ * Uᵀ * A)
          = Aᵀ * U * P₀ᵀ * (Uᵀ * U) * P₀ * Uᵀ * A := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Aᵀ * U * P₀ᵀ * P₀ * Uᵀ * A := by rw [hU, Matrix.mul_one]
        _ = (P₀ * (Uᵀ * A))ᵀ * (P₀ * (Uᵀ * A)) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1]
  have h1PR : ‖(1 - P) * R‖ ^ 2 = ‖(1 - P₀) * (Uᵀ * R)‖ ^ 2 := by
    have hcomp : (1 - P) * R = U * ((1 - P₀) * (Uᵀ * R)) := by
      calc (1 - P) * R = R - P * R := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = U * (Uᵀ * R) - (U * P₀ * Uᵀ) * R := by rw [hUR]
        _ = U * ((1 - P₀) * (Uᵀ * R)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
    rw [hcomp, Matrix.frobenius_norm_sq_eq_trace_transpose_mul,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul]
    have h1 :
        (U * ((1 - P₀) * (Uᵀ * R)))ᵀ * (U * ((1 - P₀) * (Uᵀ * R))) =
          ((1 - P₀) * (Uᵀ * R))ᵀ * ((1 - P₀) * (Uᵀ * R)) := by
      calc (U * ((1 - P₀) * (Uᵀ * R)))ᵀ * (U * ((1 - P₀) * (Uᵀ * R)))
          = ((1 - P₀) * (Uᵀ * R))ᵀ * (Uᵀ * U) * ((1 - P₀) * (Uᵀ * R)) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((1 - P₀) * (Uᵀ * R))ᵀ * ((1 - P₀) * (Uᵀ * R)) := by rw [hU, Matrix.mul_one]
    rw [h1]
  have hspec :
      ‖P₀ * (Uᵀ * A)‖ ^ 2 + ‖(1 - P₀) * (Uᵀ * R)‖ ^ 2 =
        Matrix.lsBinaryBackwardError (Uᵀ * A) (Uᵀ * R) ^ 2 := by
    rw [Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum]
    exact Matrix.frobenius_norm_negEigProjector_sq (Uᵀ * A) (Uᵀ * R)
  rw [hPA, h1PR, hspec] at hle
  exact hle

/-- **Single-right-hand-side subspace upper bound**:
for any $U \in \mathbb{R}^{m \times k}$ with orthonormal columns ($U^{\top} U = I_k$) such that
$U (U^{\top} r) = r$, $\mu(A, [r]) \le \mu(U^{\top} A, [U^{\top} r])$. -/
theorem lsBinaryBackwardError_replicateCol_le_orth_proj {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (hUr : U *ᵥ (Uᵀ *ᵥ r) = r) :
    Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
      Matrix.lsBinaryBackwardError (Uᵀ * A) (Matrix.replicateCol (Fin 1) (Uᵀ *ᵥ r)) := by
  have hUtR : Uᵀ * Matrix.replicateCol (Fin 1) r = Matrix.replicateCol (Fin 1) (Uᵀ *ᵥ r) := by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hUR : U * (Uᵀ * Matrix.replicateCol (Fin 1) r) = Matrix.replicateCol (Fin 1) r := by
    rw [hUtR]
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hUr i
  rw [← hUtR]
  exact lsBinaryBackwardError_le_orth_proj A (Matrix.replicateCol (Fin 1) r) U hU hUR

/-- **Constructive existence of an orthonormal basis spanning `[A p̃, r]`**:
via `Matrix.canonicalThinSVD` applied to `[A p̃, r] ∈ ℝ^{m × 2}`, there exists an orthonormal-column
matrix $U \in \mathbb{R}^{m \times \min(m, 2)}$ ($U^{\top} U = I_{\min(m, 2)}$) whose column space
contains both $A \widetilde{p}$ and $r$ (in particular $U (U^{\top} r) = r$). -/
theorem exists_orth_basis_span_two_vectors {m : ℕ} (a r : Fin m → ℝ) :
    ∃ U : Matrix (Fin m) (Fin (min m 2)) ℝ,
      Uᵀ * U = 1 ∧
      (∃ c₁ : Fin (min m 2) → ℝ, U *ᵥ c₁ = a) ∧
      (∃ c₂ : Fin (min m 2) → ℝ, U *ᵥ c₂ = r) ∧
      U *ᵥ (Uᵀ *ᵥ r) = r := by
  let B : Matrix (Fin m) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then a i else r i
  let D := Matrix.canonicalThinSVD B
  have hD := (Matrix.isOrderedThinSVD_canonicalThinSVD B).1
  rcases hD with ⟨hU_ortho, _, _, hB_eq⟩
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hU_ortho
  have hcol0 : B *ᵥ (![1, 0] : Fin 2 → ℝ) = a := by
    ext i; simp [B, Matrix.mulVec, dotProduct]
  have hcol1 : B *ᵥ (![0, 1] : Fin 2 → ℝ) = r := by
    ext i; simp [B, Matrix.mulVec, dotProduct]
  let c₁ : Fin (min m 2) → ℝ := (Matrix.diagonal D.s * D.Vᵀ) *ᵥ (![1, 0] : Fin 2 → ℝ)
  let c₂ : Fin (min m 2) → ℝ := (Matrix.diagonal D.s * D.Vᵀ) *ᵥ (![0, 1] : Fin 2 → ℝ)
  have hUc₁ : D.U *ᵥ c₁ = a := by
    dsimp only [c₁]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← D.eval_def, ← hB_eq, hcol0]
  have hUc₂ : D.U *ᵥ c₂ = r := by
    dsimp only [c₂]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← D.eval_def, ← hB_eq, hcol1]
  have hUr : D.U *ᵥ (D.Uᵀ *ᵥ r) = r := by
    have hstep : D.Uᵀ *ᵥ (D.U *ᵥ c₂) = c₂ := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    calc D.U *ᵥ (D.Uᵀ *ᵥ r)
        = D.U *ᵥ (D.Uᵀ *ᵥ (D.U *ᵥ c₂)) := by rw [← hUc₂]
      _ = D.U *ᵥ c₂ := by rw [hstep]
      _ = r := hUc₂
  exact ⟨D.U, hU, ⟨c₁, hUc₁⟩, ⟨c₂, hUc₂⟩, hUr⟩

end UpperBounds

/-! ### 6. Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Concrete `Fin 2` joint non-vacuity witness**:
for the non-diagonal full-column-rank matrix $A = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$,
residual $r = (2, 0)^{\top}$, approximate solution $X = 0$, $B = -[r]$, $\theta = 1$, and
$\eta$-subspace embedding $S = \mathrm{diag}(4/5, 1)$ ($\eta = 1/5 \in (0, 1)$):
- $A$ is injective and the range condition holds,
- $0 < \mu(A, [r]) < \|r\|_2 = 2$, so both the unconditional `.pinv` and conditional `.inv`
  formulas hold simultaneously,
- $A A^{\top} - r r^{\top}$ is indefinite (having negative quadratic form at $(1, 0)^{\top}$), and
- $S$ satisfies the $\eta = 1/5$ subspace embedding bounds and `lowerBoundAccuracy` holds with
  strictly positive lower bound $(1 - \eta^2)/(1 + \eta^2) \, \nu(A, r) > 0$. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ),
      Function.Injective A.mulVec ∧
      0 < η ∧ η < 1 ∧
      0 < Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ∧
      Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) < ‖WithLp.toLp 2 r‖ ∧
      (∀ y : Fin 2 → ℝ, (1 - η) * ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖) ∧
      (∀ y : Fin 2 → ℝ, ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ≤ (1 + η) * ‖WithLp.toLp 2 (A *ᵥ y)‖) ∧
      0 < (1 - η ^ 2) / (1 + η ^ 2) * Matrix.karlsonWaldenVec A r := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ℝ) else if j = 0 then 0 else 2
  let r : Fin 2 → ℝ := ![2, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 5, 1]
  let η : ℝ := 1 / 5
  have hA_inj : Function.Injective A.mulVec := by
    intro y₁ y₂ hy
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    simp [A, Matrix.mulVec, dotProduct] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hr_norm : ‖WithLp.toLp 2 r‖ = 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [r]
  have hkw_pos : 0 < Matrix.karlsonWaldenVec A r := by
    have h1 :
        |(![1, 0] : Fin 2 → ℝ) ⬝ᵥ (Aᵀ *ᵥ r)| /
            Real.sqrt
              (‖WithLp.toLp 2 (A *ᵥ (![1, 0] : Fin 2 → ℝ))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) ≤
          Matrix.karlsonWaldenVec A r := by
      have hunit : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp
      have hbdd :
          BddAbove {x : ℝ | ∃ p : Fin 2 → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
            x = |p ⬝ᵥ (Aᵀ *ᵥ r)| /
              Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)} := by
        refine ⟨‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / ‖WithLp.toLp 2 r‖, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hden : ‖WithLp.toLp 2 r‖ ≤
            Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
        have hnum : |p ⬝ᵥ (Aᵀ *ᵥ r)| ≤ ‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ := by
          have hin : |p ⬝ᵥ (Aᵀ *ᵥ r)| =
              |⟪WithLp.toLp 2 p, WithLp.toLp 2 (Aᵀ *ᵥ r)⟫_ℝ| := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
          rw [hin]
          simpa only [hp, one_mul] using
            abs_real_inner_le_norm (WithLp.toLp 2 p) (WithLp.toLp 2 (Aᵀ *ᵥ r))
        exact div_le_div₀ (norm_nonneg _) hnum (by linarith) hden
      rw [Matrix.karlsonWaldenVec_def]
      exact le_csSup hbdd ⟨![1, 0], hunit, rfl⟩
    have hval :
        0 < |(![1, 0] : Fin 2 → ℝ) ⬝ᵥ (Aᵀ *ᵥ r)| /
          Real.sqrt
            (‖WithLp.toLp 2 (A *ᵥ (![1, 0] : Fin 2 → ℝ))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) := by
      have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (Aᵀ *ᵥ r) = 2 := by
        simp [A, r, Matrix.mulVec, dotProduct]
      have hAp : ‖WithLp.toLp 2 (A *ᵥ (![1, 0] : Fin 2 → ℝ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [A, Matrix.mulVec, dotProduct]
      rw [hdot, hAp, hr_norm]
      positivity
    exact hval.trans_le h1
  have hμ_pos : 0 < Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) :=
    hkw_pos.trans_le (Matrix.karlsonWaldenVec_le_lsBinaryBackwardError A r)
  have hμ_lt :
      Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) < ‖WithLp.toLp 2 r‖ := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    have hPs : P.IsSymm := Matrix.isSymm_diagonal _
    have hPi : P * P = P := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    have hsq := Matrix.lsBinaryBackwardError_sq_le_of_proj A (Matrix.replicateCol (Fin 1) r) hPs hPi
    have hPA : ‖P * A‖ ^ 2 = 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_mul_transpose]
      simp [P, A, Matrix.trace, Matrix.mul_apply]
      norm_num
    have h1PR : ‖(1 - P) * Matrix.replicateCol (Fin 1) r‖ ^ 2 = 0 := by
      have hz : (1 - P) * Matrix.replicateCol (Fin 1) r = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P, r, Matrix.mul_apply]
      rw [hz, norm_zero, sq, zero_mul]
    rw [hPA, h1PR, add_zero] at hsq
    rw [hr_norm]
    have hlt2 : Matrix.lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ^ 2 < 2 ^ 2 := by
      linarith
    nlinarith [Matrix.lsBinaryBackwardError_nonneg A (Matrix.replicateCol (Fin 1) r)]
  have hS_lo : ∀ y : Fin 2 → ℝ,
      (1 - η) * ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ := by
    intro y
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    have h1 : ((1 - η) * ‖WithLp.toLp 2 (A *ᵥ y)‖) ^ 2 =
        (4 / 5 : ℝ) ^ 2 * ((A *ᵥ y) 0 ^ 2 + (A *ᵥ y) 1 ^ 2) := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [η, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    have h2 : ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ^ 2 =
        (4 / 5 : ℝ) ^ 2 * (A *ᵥ y) 0 ^ 2 + (A *ᵥ y) 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [S, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.mulVec_diagonal,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h1, h2]
    nlinarith [sq_nonneg ((A *ᵥ y) 1)]
  have hS_hi : ∀ y : Fin 2 → ℝ,
      ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ≤ (1 + η) * ‖WithLp.toLp 2 (A *ᵥ y)‖ := by
    intro y
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have h1 : ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ y))‖ ^ 2 =
        (4 / 5 : ℝ) ^ 2 * (A *ᵥ y) 0 ^ 2 + (A *ᵥ y) 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [S, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.mulVec_diagonal,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have h2 : ((1 + η) * ‖WithLp.toLp 2 (A *ᵥ y)‖) ^ 2 =
        (6 / 5 : ℝ) ^ 2 * ((A *ᵥ y) 0 ^ 2 + (A *ᵥ y) 1 ^ 2) := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [η, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    rw [h1, h2]
    nlinarith [sq_nonneg ((A *ᵥ y) 0), sq_nonneg ((A *ᵥ y) 1)]
  refine ⟨A, r, S, η, hA_inj, by norm_num [η], by norm_num [η], hμ_pos, hμ_lt, hS_lo, hS_hi, ?_⟩
  have hfac : 0 < (1 - η ^ 2) / (1 + η ^ 2) := by norm_num [η]
  exact mul_pos hfac hkw_pos

end NonVacuityWitness

end Papers.arxiv_2605_09211
