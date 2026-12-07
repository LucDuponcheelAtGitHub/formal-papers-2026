module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Tangent

import Mathlib.Analysis.ODE.Gronwall

/-!
# Dynamical Low-Rank Approximation for Matrices

This module formalizes the matrix dynamical low-rank (DLR) framework, tangent-space orthogonal
projection, subspace perturbation bounds, and projector-splitting substeps presented in Appendix A
of `arXiv:2602.06808v2` (time-integration schemes are formalized in
`Papers.«arxiv-2602.06808».MatrixIntegrators` and
`Papers.«arxiv-2602.06808».MatrixUnconvIntegrators`). All statements are proved in Lean under
standard Lean axioms.

## Main declarations

- Real Stiefel matrices `Matrix.stiefelMatrixSet` (with characterizations `mem_stiefel_iff`,
  `mem_stiefel_iff_isUnitaryCols`, `mem_stiefel_iff_isQOrthonormal_one`, `le_of_mem_stiefel`, and
  `frobenius_norm_of_mem_stiefel`), fixed-rank manifold `matrixLowRankManifold`,
  factored storage count `matrixDlrStorage`, Frobenius inner product `frobeniusPairing`, and
  horizontal-gauge tangent space `matrixLowRankTangent`, bridged to `Matrix.lowRankTangentSubspace`.
- Orthogonal range and complement projectors `orthProjRange` and `orthProjCompl` (bridged to
  `Matrix.colProj` and `Matrix.rowProj`), the four-way equivalence `matrix_dlr_tfae`, the
  Galerkin-to-factor evolution equivalence `matrix_dlr_galerkin_iff`, and Stiefel subspace
  invariance/perturbation bounds `stiefel_colspace_eq_of_mul_isUnit` and
  `stiefel_proj_perturbation_le`.
- Explicit tangent-space orthogonal projector `matrixTangentProj` (bridged to
  `Matrix.lowRankTangentProj`), projection form of the DLR dynamics, idempotence, Frobenius
  self-adjointness, tangent-space range, fixed-point characterization, and least-squares
  optimality.
- Forward and converse `HasDerivAt` characterizations of the three Lie–Trotter projector-splitting
  sub-problems ($K$-, $S$-, and $L$-steps).

## Source correspondence

- `Appendix.tex`, `\label{Sec: DLR_matrix}`:
  - Fixed-rank manifold, Stiefel manifold, storage count, and Frobenius Galerkin condition
    (`\label{eq: Galerkin condition}`): `Matrix.stiefelMatrixSet`, `matrixLowRankManifold`,
    `matrixDlrStorage_lt_mul`, `frobeniusPairing`, `matrixLowRankTangent`.
  - Factor evolution equations (`\label{eq: dynamical low-rank approximation}`,
    `\label{eq: dynamical low-rank approximation 2}`): `matrix_dlr_tfae`,
    `matrix_dlr_galerkin_iff`.
  - Tangent-space orthogonal projection (`\label{eq: projection form}`,
    `\label{eq: projection operator}`): `matrixTangentProj`, `matrix_dlr_eq_matrixTangentProj`,
    `mem_matrixLowRankTangent_iff_matrixTangentProj_eq`.
  - Projector-splitting sub-problems (`\label{Sec: DLR_matrix}`): `kStep_subproblem_forward`
    through `lStep_subproblem_converse`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2602_06808

/-! ### 1. Matrix Calculus and ODE Helpers -/

section MatrixODEHelpers

private lemma hasDerivAt_matrix_iff {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ} {t : ℝ} :
    HasDerivAt A dA t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (dA i j) t :=
  hasDerivAt_iff_tendsto_slope_zero.trans
    (tendsto_pi_nhds.trans
      (forall_congr' fun i ↦ tendsto_pi_nhds.trans
        (forall_congr' fun j ↦
          (Filter.tendsto_congr fun h ↦ by simp only [Matrix.smul_apply, Matrix.sub_apply]).trans
            hasDerivAt_iff_tendsto_slope_zero.symm)))

private lemma hasDerivAt_matrix_transpose {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hA : HasDerivAt A dA t) :
    HasDerivAt (fun s ↦ (A s)ᵀ) dAᵀ t := by
  rw [hasDerivAt_matrix_iff] at hA ⊢
  exact fun i j ↦ hA j i

private lemma hasDerivAt_matrix_mul {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {B : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {dA : Matrix (Fin m) (Fin k) ℝ} {dB : Matrix (Fin k) (Fin n) ℝ}
    {t : ℝ} (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s ↦ A s * B s) (dA * B t + A t * dB) t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ ↦ (hA i l).mul (hB l j)

private lemma hasDerivAt_matrix_mul_const {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {dA : Matrix (Fin m) (Fin k) ℝ}
    (B : Matrix (Fin k) (Fin n) ℝ) {t : ℝ} (hA : HasDerivAt A dA t) :
    HasDerivAt (fun s ↦ A s * B) (dA * B) t := by
  simpa only [Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul hA (hasDerivAt_const t B)

private lemma hasDerivAt_matrix_const_mul {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {B : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {dB : Matrix (Fin k) (Fin n) ℝ} {t : ℝ} (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s ↦ A * B s) (A * dB) t := by
  simpa only [Matrix.zero_mul, zero_add] using hasDerivAt_matrix_mul (hasDerivAt_const t A) hB

private lemma eq_of_hasDerivAt_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g df dg : ℝ → E} {a b L : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (dg t) t)
    (h0 : f a = g a)
    (hbound : ∀ t ∈ Set.Icc a b, ‖df t - dg t‖ ≤ L * ‖f t - g t‖) :
    ∀ t ∈ Set.Icc a b, f t = g t := by
  intro t ht
  have hdiff : ∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ f u - g u) (df s - dg s) s :=
    fun s hs ↦ (hf s hs).sub (hg s hs)
  have hcont : ContinuousOn (fun u ↦ f u - g u) (Set.Icc a b) :=
    fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont
    (fun s hs ↦ (hdiff s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (sub_eq_zero.mpr h0) (fun s hs ↦ hbound s (Set.Ico_subset_Icc_self hs)) t ht
  exact sub_eq_zero.mp hzero

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a :=
  eq_of_hasDerivAt_sub_le (L := 0) hf (fun t _ ↦ hasDerivAt_const t (f a)) rfl
    (fun _ _ ↦ by simp)

end MatrixODEHelpers

/-! ### 2. Stiefel Manifold, Fixed-Rank Manifold, Storage, and Tangent Space -/

section ManifoldsAndTangent

/-- Helper rewriting `U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)` to `Uᵀ * U = 1`. -/
theorem mem_stiefel_iff {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} :
    U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ↔ Uᵀ * U = 1 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]

/-- Membership in `Matrix.stiefelMatrixSet (Fin n) (Fin r)` coincides with
`Matrix.IsUnitaryCols` over `ℝ`. -/
theorem mem_stiefel_iff_isUnitaryCols {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} :
    U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ↔ U.IsUnitaryCols := by
  rw [mem_stiefel_iff, Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Membership in `Matrix.stiefelMatrixSet (Fin n) (Fin r)` coincides with
`Matrix.IsQOrthonormal 1`. -/
theorem mem_stiefel_iff_isQOrthonormal_one {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} :
    U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ↔
      Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) U := by
  rw [mem_stiefel_iff, Matrix.isQOrthonormal_def, Matrix.mul_one]

/-- Every matrix in `Matrix.stiefelMatrixSet (Fin n) (Fin r)` satisfies $r \le n$. -/
theorem le_of_mem_stiefel {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : r ≤ n :=
  Matrix.IsOrthonormalCols.le_of_fin hU

/-- A square matrix in `Matrix.stiefelMatrixSet (Fin r) (Fin r)` satisfies
$Q Q^{\mathsf{T}} = I_r$. -/
theorem mul_transpose_eq_one_of_mem_stiefel {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin r) (Fin r)) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp (mem_stiefel_iff.mp hQ)

/-- Squared Frobenius norm of any Stiefel matrix $U \in \mathcal{V}_{n,r}$ equals $r$. -/
theorem frobenius_norm_sq_of_mem_stiefel {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : ‖U‖ ^ 2 = (r : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, mem_stiefel_iff.mp hU, Matrix.trace_one,
    Fintype.card_fin]

/-- Frobenius norm of any Stiefel matrix $U \in \mathcal{V}_{n,r}$ equals $\sqrt{r}$. -/
theorem frobenius_norm_of_mem_stiefel {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : ‖U‖ = Real.sqrt r := by
  rw [← Real.sqrt_sq (norm_nonneg U), frobenius_norm_sq_of_mem_stiefel hU]

/-- The manifold $\mathcal{M}_r$ of $m \times n$ real matrices of fixed rank $r$, factored as
$Y = U S V^{\mathsf{T}}$ with $U \in \mathcal{V}_{m,r}$, $V \in \mathcal{V}_{n,r}$, and nonsingular
$S \in \mathbb{R}^{r \times r}$. -/
def matrixLowRankManifold (m n r : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {Y | ∃ (U : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ),
    U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧
      V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ IsUnit S ∧ Y = U * S * Vᵀ}

/-- Unfolded definition of `Papers.«arxiv-2602.06808».matrixLowRankManifold`. -/
theorem matrixLowRankManifold_def (m n r : ℕ) :
    matrixLowRankManifold m n r =
      {Y | ∃ (U : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
        (V : Matrix (Fin n) (Fin r) ℝ),
        U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧
          V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ IsUnit S ∧ Y = U * S * Vᵀ} := rfl

@[simp, grind =]
theorem mem_matrixLowRankManifold_iff {m n r : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ} :
    Y ∈ matrixLowRankManifold m n r ↔
      ∃ (U : Matrix (Fin m) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
        (V : Matrix (Fin n) (Fin r) ℝ),
        U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) ∧
          V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ IsUnit S ∧ Y = U * S * Vᵀ := Iff.rfl

/-- Every matrix $Y \in \mathcal{M}_r$ has exact matrix rank $r$. -/
theorem rank_eq_of_mem_matrixLowRankManifold {m n r : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    (hY : Y ∈ matrixLowRankManifold m n r) : Y.rank = r := by
  rcases hY with ⟨U, S, V, hU, hV, hS, rfl⟩
  have hle : (U * S * Vᵀ).rank ≤ r := by
    calc (U * S * Vᵀ).rank ≤ (U * S).rank := Matrix.rank_mul_le_left _ _
      _ ≤ S.rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin r) := S.rank_le_card_width
      _ = r := Fintype.card_fin r
  have hS_rec : Uᵀ * (U * S * Vᵀ) * V = S := by
    calc Uᵀ * (U * S * Vᵀ) * V = (Uᵀ * U) * S * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [mem_stiefel_iff.mp hU, mem_stiefel_iff.mp hV, Matrix.one_mul,
        Matrix.mul_one]
  have hS_rank : S.rank = r := by
    have hsurj : S.mulVec.Surjective := Matrix.mulVec_surjective_iff_isUnit.mpr hS
    simpa [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  have hge : r ≤ (U * S * Vᵀ).rank := by
    calc r = (Uᵀ * (U * S * Vᵀ) * V).rank := by rw [hS_rec, hS_rank]
      _ ≤ (Uᵀ * (U * S * Vᵀ)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (U * S * Vᵀ).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- Every matrix $Y \in \mathcal{M}_r$ with $1 \le r$ is nonzero. -/
theorem ne_zero_of_mem_matrixLowRankManifold {m n r : ℕ} (hr : 1 ≤ r)
    {Y : Matrix (Fin m) (Fin n) ℝ} (hY : Y ∈ matrixLowRankManifold m n r) : Y ≠ 0 := by
  intro h0
  have hrank := rank_eq_of_mem_matrixLowRankManifold hY
  rw [h0, Matrix.rank_zero] at hrank
  omega

/-- The manifold $\mathcal{M}_r$ is nonempty if and only if $r \le m$ and $r \le n$. -/
theorem matrixLowRankManifold_nonempty_iff {m n r : ℕ} :
    (matrixLowRankManifold m n r).Nonempty ↔ r ≤ m ∧ r ≤ n := by
  refine ⟨fun ⟨_, _, _, _, hU, hV, _, _⟩ ↦ ⟨le_of_mem_stiefel hU, le_of_mem_stiefel hV⟩,
    fun ⟨hrm, hrn⟩ ↦ ?_⟩
  obtain ⟨U, hU⟩ := (Matrix.stiefelMatrixSet_nonempty_iff (Fin m) (Fin r)).mpr (by simpa)
  obtain ⟨V, hV⟩ := (Matrix.stiefelMatrixSet_nonempty_iff (Fin n) (Fin r)).mpr (by simpa)
  exact ⟨U * 1 * Vᵀ, U, 1, V, hU, hV, isUnit_one, rfl⟩

/-- Entry count $(m + n + r) r$ required to store the factored representation
$(U, S, V) \in \mathbb{R}^{m \times r} \times \mathbb{R}^{r \times r} \times
\mathbb{R}^{n \times r}$. -/
def matrixDlrStorage (m n r : ℕ) : ℕ := (m + n + r) * r

/-- Unfolded definition of `Papers.«arxiv-2602.06808».matrixDlrStorage`. -/
theorem matrixDlrStorage_def (m n r : ℕ) : matrixDlrStorage m n r = (m + n + r) * r := rfl

/-- When $0 < r$ and $3 r \le \min(m, n)$ (in particular when $3 r < \min(m, n)$), the factored
low-rank representation requires strictly fewer entries than a dense $m \times n$ matrix:
$(m + n + r) r < m n$. -/
theorem matrixDlrStorage_lt_mul {m n r : ℕ} (hr : 0 < r) (hmin : 3 * r ≤ min m n) :
    matrixDlrStorage m n r < m * n := by
  rw [matrixDlrStorage_def]
  have hm : 3 * r ≤ m := le_trans hmin (min_le_left m n)
  have hn : 3 * r ≤ n := le_trans hmin (min_le_right m n)
  nlinarith

/-- The Frobenius inner product $\langle A, B \rangle = \mathrm{tr}(A^{\mathsf{T}} B)$ on
$m \times n$ real matrices. -/
def frobeniusPairing {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Unfolded definition of `Papers.«arxiv-2602.06808».frobeniusPairing`. -/
theorem frobeniusPairing_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing A B = (Aᵀ * B).trace := rfl

/-- Bridge from `frobeniusPairing` to `Matrix.weightedFrobeniusInner 1 1`. -/
theorem frobeniusPairing_eq_weightedFrobeniusInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing A B =
      Matrix.weightedFrobeniusInner (1 : Matrix (Fin m) (Fin m) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) A B := by
  rw [frobeniusPairing_def, Matrix.weightedFrobeniusInner_eq_trace, Matrix.one_mul, Matrix.mul_one]

/-- Bridge from `frobeniusPairing` to the `InnerProductSpace` Frobenius pairing `⟪A, B⟫_ℝ`. -/
theorem frobeniusPairing_eq_inner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing A B = ⟪A, B⟫_ℝ := by
  rw [frobeniusPairing_eq_weightedFrobeniusInner, Matrix.weightedFrobeniusInner_one_one]

/-- Symmetry of `frobeniusPairing`. -/
theorem frobeniusPairing_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing A B = frobeniusPairing B A := by
  rw [frobeniusPairing_eq_weightedFrobeniusInner, frobeniusPairing_eq_weightedFrobeniusInner]
  exact Matrix.weightedFrobeniusInner_comm Matrix.isSymm_one Matrix.isSymm_one A B

@[simp, grind =]
theorem frobeniusPairing_zero_left {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing 0 B = 0 := by
  simp [frobeniusPairing_def]

@[simp, grind =]
theorem frobeniusPairing_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing A 0 = 0 := by
  simp [frobeniusPairing_def]

/-- Self-pairing `frobeniusPairing A A` equals the squared Frobenius norm `‖A‖ ^ 2`. -/
theorem frobeniusPairing_self_eq_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing A A = ‖A‖ ^ 2 := by
  rw [frobeniusPairing_eq_inner, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `frobeniusPairing A A`. -/
theorem frobeniusPairing_self_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusPairing A A := by
  rw [frobeniusPairing_self_eq_norm_sq]
  exact sq_nonneg ‖A‖

/-- Tangent space $\mathcal{T}_Y \mathcal{M}_r$ at $(U, S, V)$ realized in the horizontal Stiefel
gauge $U^{\mathsf{T}} \dot{U} = 0$, $V^{\mathsf{T}} \dot{V} = 0$ via
`Matrix.weightedLowRankTangent 1 1 U S V`. -/
def matrixLowRankTangent {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    Submodule ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  Matrix.weightedLowRankTangent 1 1 U S V

/-- Unfolded definition of `Papers.«arxiv-2602.06808».matrixLowRankTangent`. -/
theorem matrixLowRankTangent_def {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    matrixLowRankTangent U S V = Matrix.weightedLowRankTangent 1 1 U S V := rfl

@[simp, grind =]
theorem mem_matrixLowRankTangent_iff {m n r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {W : Matrix (Fin m) (Fin n) ℝ} :
    W ∈ matrixLowRankTangent U S V ↔
      ∃ (dU : Matrix (Fin m) (Fin r) ℝ) (dS : Matrix (Fin r) (Fin r) ℝ)
        (dV : Matrix (Fin n) (Fin r) ℝ),
        Uᵀ * dU = 0 ∧ Vᵀ * dV = 0 ∧ W = dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ := by
  rw [matrixLowRankTangent_def, Matrix.mem_weightedLowRankTangent_iff]
  simp only [Matrix.mul_one]

/-- Differentiation along a differentiable curve in `Matrix.stiefelMatrixSet (Fin n) (Fin r)`
near `t` produces a
skew-symmetric Gram variation: $U(t)^{\mathsf{T}} \dot{U} + \dot{U}^{\mathsf{T}} U(t) = 0$. -/
theorem stiefel_curve_deriv_skew {n r : ℕ} {U : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {dU : Matrix (Fin n) (Fin r) ℝ} {t : ℝ}
    (hU : ∀ᶠ s in 𝓝 t, U s ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hdU : HasDerivAt U dU t) :
    (U t)ᵀ * dU + dUᵀ * U t = 0 := by
  have hprod : HasDerivAt (fun s ↦ (U s)ᵀ * U s) (dUᵀ * U t + (U t)ᵀ * dU) t :=
    hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hdU) hdU
  have hconst : HasDerivAt (fun s ↦ (U s)ᵀ * U s) 0 t :=
    (hasDerivAt_const t (1 : Matrix (Fin r) (Fin r) ℝ)).congr_of_eventuallyEq
      (hU.mono fun s hs ↦ mem_stiefel_iff.mp hs)
  rw [add_comm]
  exact hprod.unique hconst

/-- **Gauge equivalence of Stiefel tangent variations and horizontal variations**: for
$U \in \mathcal{V}_{m,r}$ and $V \in \mathcal{V}_{n,r}$, a matrix $W$ belongs to the horizontal
tangent space `matrixLowRankTangent U S V` ($U^{\mathsf{T}} \dot{U} = 0$,
$V^{\mathsf{T}} \dot{V} = 0$) if and only if it admits a Stiefel-tangent representation with
skew-symmetric $U^{\mathsf{T}} \dot{U}$ and $V^{\mathsf{T}} \dot{V}$. -/
theorem mem_matrixLowRankTangent_iff_skew {m n r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) {W : Matrix (Fin m) (Fin n) ℝ} :
    W ∈ matrixLowRankTangent U S V ↔
      ∃ (dU : Matrix (Fin m) (Fin r) ℝ) (dS : Matrix (Fin r) (Fin r) ℝ)
        (dV : Matrix (Fin n) (Fin r) ℝ),
        Uᵀ * dU + dUᵀ * U = 0 ∧ Vᵀ * dV + dVᵀ * V = 0 ∧
          W = dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ := by
  rw [mem_matrixLowRankTangent_iff]
  refine ⟨fun ⟨dU, dS, dV, hdU, hdV, hW⟩ ↦ ⟨dU, dS, dV, ?_, ?_, hW⟩, ?_⟩
  · have hdUT : dUᵀ * U = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hdU
    rw [hdU, hdUT, add_zero]
  · have hdVT : dVᵀ * V = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hdV
    rw [hdV, hdVT, add_zero]
  · rintro ⟨dU, dS, dV, _, _, rfl⟩
    refine ⟨dU - U * (Uᵀ * dU), dS + (Uᵀ * dU) * S + S * (dVᵀ * V), dV - V * (Vᵀ * dV),
      ?_, ?_, ?_⟩
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ U, mem_stiefel_iff.mp hU, Matrix.one_mul,
        sub_self]
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc Vᵀ V, mem_stiefel_iff.mp hV, Matrix.one_mul,
        sub_self]
    · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel

end ManifoldsAndTangent

/-! ### 3. Orthogonal Range/Complement Projectors and Frobenius DLR Evolution -/

section GalerkinAndFactorEvolution

/-- Orthogonal projector $P_U = U U^{\mathsf{T}} \in \mathbb{R}^{n \times n}$ onto the column space
of $U \in \mathcal{V}_{n,r}$. -/
def orthProjRange {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * Uᵀ

/-- Unfolded definition of `Papers.«arxiv-2602.06808».orthProjRange`. -/
theorem orthProjRange_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    orthProjRange U = U * Uᵀ := rfl

/-- Bridge from `orthProjRange` to `Matrix.weightedOuterProj`. -/
theorem orthProjRange_eq_weightedOuterProj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    orthProjRange U = Matrix.weightedOuterProj U := by
  rw [orthProjRange_def, Matrix.weightedOuterProj_def]

/-- Complementary orthogonal projector $P_U^{\perp} = I_n - U U^{\mathsf{T}} \in
\mathbb{R}^{n \times n}$. -/
def orthProjCompl {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - U * Uᵀ

/-- Unfolded definition of `Papers.«arxiv-2602.06808».orthProjCompl`. -/
theorem orthProjCompl_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    orthProjCompl U = 1 - U * Uᵀ := rfl

/-- Partition of unity `orthProjRange U + orthProjCompl U = 1`. -/
@[simp, grind =]
theorem orthProjRange_add_orthProjCompl {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    orthProjRange U + orthProjCompl U = 1 := by
  rw [orthProjRange_def, orthProjCompl_def, add_sub_cancel]

/-- Bridge from `orthProjCompl` to `Matrix.weightedOuterProjCompl 1`. -/
theorem orthProjCompl_eq_weightedOuterProjCompl_one {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    orthProjCompl U = Matrix.weightedOuterProjCompl (1 : Matrix (Fin n) (Fin n) ℝ) U := by
  rw [orthProjCompl_def, Matrix.weightedOuterProjCompl_def, inv_one]

/-- Symmetry of `orthProjRange U`. -/
theorem isSymm_orthProjRange {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    (orthProjRange U).IsSymm := by
  rw [orthProjRange_eq_weightedOuterProj]
  exact Matrix.isSymm_weightedOuterProj U

/-- Symmetry of `orthProjCompl U`. -/
theorem isSymm_orthProjCompl {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    (orthProjCompl U).IsSymm := by
  rw [orthProjCompl_eq_weightedOuterProjCompl_one]
  exact Matrix.isSymm_weightedOuterProjCompl Matrix.isSymm_one U

/-- Action of `orthProjRange U` on `U` when `U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r`.) -/
theorem orthProjRange_mul_self_right {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : orthProjRange U * U = U := by
  rw [orthProjRange_def, Matrix.mul_assoc, mem_stiefel_iff.mp hU, Matrix.mul_one]

/-- Idempotence of `orthProjRange U` when `U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r`.) -/
theorem orthProjRange_mul_self {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    orthProjRange U * orthProjRange U = orthProjRange U := by
  calc orthProjRange U * orthProjRange U
      = (orthProjRange U * U) * Uᵀ := by simp only [orthProjRange_def, Matrix.mul_assoc]
    _ = orthProjRange U := by rw [orthProjRange_mul_self_right hU, ← orthProjRange_def]

/-- Right annihilation `orthProjCompl U * U = 0` when
`U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
theorem orthProjCompl_mul_self_right {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : orthProjCompl U * U = 0 := by
  rw [orthProjCompl_def, Matrix.sub_mul, Matrix.one_mul, ← orthProjRange_def,
    orthProjRange_mul_self_right hU, sub_self]

/-- Left annihilation `Uᵀ * orthProjCompl U = 0` when
`U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
theorem transpose_mul_orthProjCompl {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : Uᵀ * orthProjCompl U = 0 := by
  rw [orthProjCompl_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U Uᵀ,
    mem_stiefel_iff.mp hU, Matrix.one_mul, sub_self]

/-- Complementary orthogonality `orthProjRange U * orthProjCompl U = 0` for
`U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
theorem orthProjRange_mul_orthProjCompl {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : orthProjRange U * orthProjCompl U = 0 := by
  rw [orthProjRange_def, Matrix.mul_assoc, transpose_mul_orthProjCompl hU, Matrix.mul_zero]

/-- Complementary orthogonality `orthProjCompl U * orthProjRange U = 0` for
`U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
theorem orthProjCompl_mul_orthProjRange {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : orthProjCompl U * orthProjRange U = 0 := by
  rw [orthProjRange_def, ← Matrix.mul_assoc, orthProjCompl_mul_self_right hU, Matrix.zero_mul]

/-- Idempotence of `orthProjCompl U` when `U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r`.) -/
theorem orthProjCompl_mul_self {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    orthProjCompl U * orthProjCompl U = orthProjCompl U := by
  calc orthProjCompl U * orthProjCompl U
      = orthProjCompl U * (1 - orthProjRange U) := by rw [orthProjCompl_def, orthProjRange_def]
    _ = orthProjCompl U := by
        rw [Matrix.mul_sub, Matrix.mul_one, orthProjCompl_mul_orthProjRange hU, sub_zero]

/-- **Four-way equivalence of matrix dynamical low-rank approximation**: for
$U \in \mathcal{V}_{m,r}$, $V \in \mathcal{V}_{n,r}$, nonsingular $S$, vector field $F$, and a
horizontal-gauge tangent triple $(dU, dS, dV)$ with
$dY = dU S V^{\mathsf{T}} + U dS V^{\mathsf{T}} + U S dV^{\mathsf{T}}$, the following are
equivalent:
1. Variational residual minimization $\min_{Z \in \mathcal{T}_Y \mathcal{M}_r} \|Z - F(Y)\|_F$;
2. Frobenius Galerkin orthogonality $\langle dY - F(Y), Z \rangle = 0$ for all
   $Z \in \mathcal{T}_Y \mathcal{M}_r$;
3. Explicit factor evolution $dU = P_U^{\perp} F(Y) V S^{-1}$, $dS = U^{\mathsf{T}} F(Y) V$,
   $dV = P_V^{\perp} F(Y)^{\mathsf{T}} U S^{-\mathsf{T}}$;
4. Uninverted $(K, L, S)$ factor equations $dU S + U dS = F(Y) V$,
   $dV S^{\mathsf{T}} + V dS^{\mathsf{T}} = F(Y)^{\mathsf{T}} U$, and
   $dS = U^{\mathsf{T}} F(Y) V$. -/
theorem matrix_dlr_tfae {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S)
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {dU : Matrix (Fin m) (Fin r) ℝ} {dS : Matrix (Fin r) (Fin r) ℝ}
    {dV : Matrix (Fin n) (Fin r) ℝ}
    (hdU : Uᵀ * dU = 0) (hdV : Vᵀ * dV = 0) :
    let Y : Matrix (Fin m) (Fin n) ℝ := U * S * Vᵀ
    let dY : Matrix (Fin m) (Fin n) ℝ := dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ
    List.TFAE [
      ∀ Z ∈ matrixLowRankTangent U S V, ‖dY - F Y‖ ≤ ‖Z - F Y‖,
      ∀ Z ∈ matrixLowRankTangent U S V, frobeniusPairing (dY - F Y) Z = 0,
      dU = orthProjCompl U * F Y * V * S⁻¹ ∧
        dS = Uᵀ * F Y * V ∧
        dV = orthProjCompl V * (F Y)ᵀ * U * (Sᵀ)⁻¹,
      dU * S + U * dS = F Y * V ∧
        dV * Sᵀ + V * dSᵀ = (F Y)ᵀ * U ∧
        dS = Uᵀ * F Y * V
    ] := by
  dsimp only
  set Y : Matrix (Fin m) (Fin n) ℝ := U * S * Vᵀ
  set dY : Matrix (Fin m) (Fin n) ℝ := dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ
  have hUQ : Matrix.IsQOrthonormal (1 : Matrix (Fin m) (Fin m) ℝ) U :=
    mem_stiefel_iff_isQOrthonormal_one.mp hU
  have hVQ : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V :=
    mem_stiefel_iff_isQOrthonormal_one.mp hV
  have hdU1 : Uᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * dU = 0 := by rwa [Matrix.mul_one]
  have hdV1 : Vᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * dV = 0 := by rwa [Matrix.mul_one]
  have htfae := Matrix.wdlra_tfae Matrix.PosDef.one Matrix.PosDef.one hUQ hVQ hS (F Y)
    (dS := dS) hdU1 hdV1
  dsimp only at htfae
  have hnorm_eq : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      Matrix.weightedFrobeniusNorm (1 : Matrix (Fin m) (Fin m) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) A = ‖A‖ := by
    intro A
    rw [Matrix.weightedFrobeniusNorm_def, Matrix.weightedFrobeniusNormSq_def,
      Matrix.weightedFrobeniusInner_one_one, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg A)]
  have h1 : (∀ Z ∈ matrixLowRankTangent U S V, ‖dY - F Y‖ ≤ ‖Z - F Y‖) ↔
      (∀ W ∈ Matrix.weightedLowRankTangent 1 1 U S V,
        Matrix.weightedFrobeniusNorm 1 1 (dY - F Y) ≤
          Matrix.weightedFrobeniusNorm 1 1 (W - F Y)) := by
    simp only [matrixLowRankTangent_def, hnorm_eq]
  have h2 : (∀ Z ∈ matrixLowRankTangent U S V, frobeniusPairing (dY - F Y) Z = 0) ↔
      (∀ W ∈ Matrix.weightedLowRankTangent 1 1 U S V,
        Matrix.weightedFrobeniusInner 1 1 (dY - F Y) W = 0) := by
    simp only [matrixLowRankTangent_def, frobeniusPairing_eq_weightedFrobeniusInner]
  have h3 : (dU = orthProjCompl U * F Y * V * S⁻¹ ∧
        dS = Uᵀ * F Y * V ∧
        dV = orthProjCompl V * (F Y)ᵀ * U * (Sᵀ)⁻¹) ↔
      (dU = Matrix.weightedOuterProjCompl (1 : Matrix (Fin m) (Fin m) ℝ) U *
          (1 : Matrix (Fin m) (Fin m) ℝ) * F Y * (1 : Matrix (Fin n) (Fin n) ℝ) * V * S⁻¹ ∧
        dS = Uᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * F Y * (1 : Matrix (Fin n) (Fin n) ℝ) * V ∧
        dV = Matrix.weightedOuterProjCompl (1 : Matrix (Fin n) (Fin n) ℝ) V *
          (1 : Matrix (Fin n) (Fin n) ℝ) * (F Y)ᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) *
            U * (Sᵀ)⁻¹) := by
    simp only [orthProjCompl_eq_weightedOuterProjCompl_one, Matrix.mul_one]
  have h4 : (dU * S + U * dS = F Y * V ∧
        dV * Sᵀ + V * dSᵀ = (F Y)ᵀ * U ∧
        dS = Uᵀ * F Y * V) ↔
      (dU * S + U * dS = F Y * (1 : Matrix (Fin n) (Fin n) ℝ) * V ∧
        dV * Sᵀ + V * dSᵀ = (F Y)ᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * U ∧
        dS = Uᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * F Y * (1 : Matrix (Fin n) (Fin n) ℝ) * V) := by
    simp only [Matrix.mul_one]
  tfae_have 1 ↔ 2 := h1.trans ((htfae.out 1 2).trans h2.symm)
  tfae_have 2 ↔ 3 := h2.trans ((htfae.out 2 3).trans h3.symm)
  tfae_have 3 ↔ 4 := h3.trans ((htfae.out 3 4).trans h4.symm)
  tfae_finish

/-- **Equivalence of the Frobenius Galerkin condition and factor evolution equations**: for
$U \in \mathcal{V}_{m,r}$, $V \in \mathcal{V}_{n,r}$, nonsingular $S$, horizontal gauge
$U^{\mathsf{T}} dU = 0$ and $V^{\mathsf{T}} dV = 0$, $Y = U S V^{\mathsf{T}}$, and
$dY = dU S V^{\mathsf{T}} + U dS V^{\mathsf{T}} + U S dV^{\mathsf{T}}$, the Galerkin orthogonality
$\langle dY - F(Y), Z \rangle = 0$ ($\forall Z \in \mathcal{T}_Y \mathcal{M}_r$) holds if and only
if $dU = P_U^{\perp} F(Y) V S^{-1}$, $dS = U^{\mathsf{T}} F(Y) V$, and
$dV = P_V^{\perp} F(Y)^{\mathsf{T}} U S^{-\mathsf{T}}$. -/
theorem matrix_dlr_galerkin_iff {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S)
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {dU : Matrix (Fin m) (Fin r) ℝ} {dS : Matrix (Fin r) (Fin r) ℝ}
    {dV : Matrix (Fin n) (Fin r) ℝ}
    (hdU : Uᵀ * dU = 0) (hdV : Vᵀ * dV = 0) :
    let Y : Matrix (Fin m) (Fin n) ℝ := U * S * Vᵀ
    let dY : Matrix (Fin m) (Fin n) ℝ := dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ
    (∀ Z ∈ matrixLowRankTangent U S V, frobeniusPairing (dY - F Y) Z = 0) ↔
      (dU = orthProjCompl U * F Y * V * S⁻¹ ∧
        dS = Uᵀ * F Y * V ∧
        dV = orthProjCompl V * (F Y)ᵀ * U * (Sᵀ)⁻¹) := by
  dsimp only
  exact (matrix_dlr_tfae hU hV hS F (dS := dS) hdU hdV).out 2 3

/-- Range-projector invariance under an invertible column-space change of basis: if
$U_0, U_1 \in \mathcal{V}_{m,r}$ satisfy $U_1 \hat{S} = U_0 M$ for a nonsingular $r \times r$
matrix $M$, then $P_{U_1} = P_{U_0}$. -/
theorem stiefel_colspace_eq_of_mul_isUnit {m r : ℕ}
    {U₁ U₀ : Matrix (Fin m) (Fin r) ℝ} {S_hat M : Matrix (Fin r) (Fin r) ℝ}
    (hU₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hM : IsUnit M) (hfac : U₁ * S_hat = U₀ * M) :
    orthProjRange U₁ = orthProjRange U₀ := by
  have hprod : (U₀ᵀ * U₁) * S_hat = M := by
    calc (U₀ᵀ * U₁) * S_hat = U₀ᵀ * (U₁ * S_hat) := by rw [Matrix.mul_assoc]
      _ = (U₀ᵀ * U₀) * M := by rw [hfac, Matrix.mul_assoc]
      _ = M := by rw [mem_stiefel_iff.mp hU₀, Matrix.one_mul]
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hSdet : IsUnit S_hat.det := by
    rw [isUnit_iff_ne_zero] at hMdet ⊢
    intro h0
    have hdet := congrArg Matrix.det hprod
    rw [Matrix.det_mul, h0, mul_zero] at hdet
    exact hMdet hdet.symm
  let R : Matrix (Fin r) (Fin r) ℝ := M * S_hat⁻¹
  have hUR : U₀ * R = U₁ := by
    calc U₀ * (M * S_hat⁻¹) = (U₀ * M) * S_hat⁻¹ := by rw [Matrix.mul_assoc]
      _ = U₁ * (S_hat * S_hat⁻¹) := by rw [← hfac, Matrix.mul_assoc]
      _ = U₁ := by rw [Matrix.mul_nonsing_inv S_hat hSdet, Matrix.mul_one]
  have hR_st : R ∈ Matrix.stiefelMatrixSet (Fin r) (Fin r) := by
    rw [mem_stiefel_iff]
    calc Rᵀ * R = Rᵀ * (U₀ᵀ * U₀) * R := by rw [mem_stiefel_iff.mp hU₀, Matrix.mul_one]
      _ = (U₀ * R)ᵀ * (U₀ * R) := by rw [Matrix.transpose_mul U₀ R]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUR, mem_stiefel_iff.mp hU₁]
  rw [orthProjRange_def, orthProjRange_def, ← hUR, Matrix.transpose_mul]
  calc U₀ * R * (Rᵀ * U₀ᵀ) = U₀ * (R * Rᵀ) * U₀ᵀ := by simp only [Matrix.mul_assoc]
    _ = U₀ * U₀ᵀ := by rw [mul_transpose_eq_one_of_mem_stiefel hR_st, Matrix.mul_one]

/-- Frobenius-norm bound `‖orthProjRange U‖ ≤ r` for any $U \in \mathcal{V}_{n,r}$. -/
theorem norm_orthProjRange_le {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) : ‖orthProjRange U‖ ≤ (r : ℝ) := by
  rw [orthProjRange_def]
  calc ‖U * Uᵀ‖ ≤ ‖U‖ * ‖Uᵀ‖ := Matrix.frobenius_norm_mul U Uᵀ
    _ = Real.sqrt r * Real.sqrt r := by
        rw [Matrix.frobenius_norm_transpose, frobenius_norm_of_mem_stiefel hU]
    _ = (r : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg r)

/-- Frobenius-norm bound `‖orthProjCompl U‖ ≤ ‖I‖ + r` for any $U \in \mathcal{V}_{m,r}$. -/
theorem norm_orthProjCompl_le {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r)) :
    ‖orthProjCompl U‖ ≤ ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r := by
  rw [orthProjCompl_def]
  have hUU : ‖U * Uᵀ‖ ≤ (r : ℝ) := by
    simpa only [← orthProjRange_def] using norm_orthProjRange_le hU
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hUU)

/-- Principal-angle Frobenius symmetry between Stiefel frames:
$\|P_{U_0}^{\perp} U_1\|_F = \|P_{U_1}^{\perp} U_0\|_F$. -/
theorem stiefel_compl_norm_eq {m r : ℕ}
    {U₀ U₁ : Matrix (Fin m) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hU₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r)) :
    ‖orthProjCompl U₀ * U₁‖ = ‖orthProjCompl U₁ * U₀‖ := by
  have htr : ∀ {A B : Matrix (Fin m) (Fin r) ℝ},
      A ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) →
      B ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) →
      ((orthProjCompl A * B)ᵀ * (orthProjCompl A * B)).trace =
        (1 : Matrix (Fin r) (Fin r) ℝ).trace - ((Aᵀ * B)ᵀ * (Aᵀ * B)).trace := by
    intro A B hA hB
    have hsym : (orthProjCompl A)ᵀ = orthProjCompl A := (isSymm_orthProjCompl A).eq
    calc ((orthProjCompl A * B)ᵀ * (orthProjCompl A * B)).trace
        = (Bᵀ * (orthProjCompl A * orthProjCompl A) * B).trace := by
            rw [Matrix.transpose_mul, hsym]; simp only [Matrix.mul_assoc]
      _ = (Bᵀ * ((1 - A * Aᵀ) * B)).trace := by
            rw [orthProjCompl_mul_self hA, orthProjCompl_def, Matrix.mul_assoc]
      _ = (1 : Matrix (Fin r) (Fin r) ℝ).trace - ((Aᵀ * B)ᵀ * (Aᵀ * B)).trace := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, mem_stiefel_iff.mp hB,
              Matrix.trace_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobeniusPairing_self_eq_norm_sq, ← frobeniusPairing_self_eq_norm_sq,
    frobeniusPairing_def, frobeniusPairing_def, htr hU₀ hU₁, htr hU₁ hU₀]
  congr 1
  calc ((U₀ᵀ * U₁)ᵀ * (U₀ᵀ * U₁)).trace
      = ((U₀ᵀ * U₁) * (U₀ᵀ * U₁)ᵀ).trace := Matrix.trace_mul_comm _ _
    _ = ((U₁ᵀ * U₀)ᵀ * (U₁ᵀ * U₀)).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Subspace perturbation bound for a factored update $K_1 = U_1 \hat{S}$ near $U_0 S_0$:
quantifies $P_{U_1}^{\perp} U_0$ and $\|P_{U_1} - P_{U_0}\|_F$ linearly in
$\|K_1 - U_0 S_0\|_F$. -/
theorem stiefel_proj_perturbation_le {m r : ℕ}
    {U₀ U₁ K₁ : Matrix (Fin m) (Fin r) ℝ} {S₀ S_hat : Matrix (Fin r) (Fin r) ℝ}
    (hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hU₁ : U₁ ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r)) (hS₀ : IsUnit S₀)
    (hK₁ : K₁ = U₁ * S_hat) :
    let c := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * ‖S₀⁻¹‖
    orthProjCompl U₁ * U₀ * S₀ = -(orthProjCompl U₁ * (K₁ - U₀ * S₀)) ∧
      ‖orthProjCompl U₁ * U₀‖ ≤ c * ‖K₁ - U₀ * S₀‖ ∧
      ‖orthProjRange U₁ - orthProjRange U₀‖ ≤ (2 * Real.sqrt r * c) * ‖K₁ - U₀ * S₀‖ := by
  dsimp only
  set c := (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * ‖S₀⁻¹‖
  have hSdet : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp hS₀
  have hkill : orthProjCompl U₁ * K₁ = 0 := by
    rw [hK₁, ← Matrix.mul_assoc, orthProjCompl_mul_self_right hU₁, Matrix.zero_mul]
  have hid : orthProjCompl U₁ * U₀ * S₀ = -(orthProjCompl U₁ * (K₁ - U₀ * S₀)) := by
    rw [Matrix.mul_sub, hkill, zero_sub, neg_neg, Matrix.mul_assoc]
  have hinv : orthProjCompl U₁ * U₀ = -(orthProjCompl U₁ * (K₁ - U₀ * S₀)) * S₀⁻¹ := by
    calc orthProjCompl U₁ * U₀ = (orthProjCompl U₁ * U₀ * S₀) * S₀⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S₀ hSdet, Matrix.mul_one]
      _ = -(orthProjCompl U₁ * (K₁ - U₀ * S₀)) * S₀⁻¹ := by rw [hid]
  have hnorm_compl : ‖orthProjCompl U₁ * U₀‖ ≤ c * ‖K₁ - U₀ * S₀‖ := by
    rw [hinv, Matrix.neg_mul, norm_neg]
    calc ‖orthProjCompl U₁ * (K₁ - U₀ * S₀) * S₀⁻¹‖
        ≤ ‖orthProjCompl U₁ * (K₁ - U₀ * S₀)‖ * ‖S₀⁻¹‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖orthProjCompl U₁‖ * ‖K₁ - U₀ * S₀‖) * ‖S₀⁻¹‖ := by
          gcongr; exact Matrix.frobenius_norm_mul _ _
      _ ≤ ((‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ + r) * ‖K₁ - U₀ * S₀‖) * ‖S₀⁻¹‖ := by
          gcongr; exact norm_orthProjCompl_le hU₁
      _ = c * ‖K₁ - U₀ * S₀‖ := by ring
  refine ⟨hid, hnorm_compl, ?_⟩
  have hsplit : orthProjRange U₁ - orthProjRange U₀ =
      (orthProjCompl U₀ * U₁) * U₁ᵀ - U₀ * (orthProjCompl U₁ * U₀)ᵀ := by
    rw [orthProjRange_def, orthProjRange_def, orthProjCompl_def, orthProjCompl_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    abel
  rw [hsplit]
  have ht1 : ‖(orthProjCompl U₀ * U₁) * U₁ᵀ‖ ≤ Real.sqrt r * (c * ‖K₁ - U₀ * S₀‖) := by
    calc ‖(orthProjCompl U₀ * U₁) * U₁ᵀ‖
        ≤ ‖orthProjCompl U₀ * U₁‖ * ‖U₁ᵀ‖ := Matrix.frobenius_norm_mul _ _
      _ = ‖orthProjCompl U₁ * U₀‖ * Real.sqrt r := by
          rw [stiefel_compl_norm_eq hU₀ hU₁, Matrix.frobenius_norm_transpose,
            frobenius_norm_of_mem_stiefel hU₁]
      _ ≤ (c * ‖K₁ - U₀ * S₀‖) * Real.sqrt r := by gcongr
      _ = Real.sqrt r * (c * ‖K₁ - U₀ * S₀‖) := by ring
  have ht2 : ‖U₀ * (orthProjCompl U₁ * U₀)ᵀ‖ ≤ Real.sqrt r * (c * ‖K₁ - U₀ * S₀‖) := by
    calc ‖U₀ * (orthProjCompl U₁ * U₀)ᵀ‖
        ≤ ‖U₀‖ * ‖(orthProjCompl U₁ * U₀)ᵀ‖ := Matrix.frobenius_norm_mul _ _
      _ = Real.sqrt r * ‖orthProjCompl U₁ * U₀‖ := by
          rw [frobenius_norm_of_mem_stiefel hU₀, Matrix.frobenius_norm_transpose]
      _ ≤ Real.sqrt r * (c * ‖K₁ - U₀ * S₀‖) := by gcongr
  calc ‖(orthProjCompl U₀ * U₁) * U₁ᵀ - U₀ * (orthProjCompl U₁ * U₀)ᵀ‖
      ≤ ‖(orthProjCompl U₀ * U₁) * U₁ᵀ‖ + ‖U₀ * (orthProjCompl U₁ * U₀)ᵀ‖ := norm_sub_le _ _
    _ ≤ Real.sqrt r * (c * ‖K₁ - U₀ * S₀‖) + Real.sqrt r * (c * ‖K₁ - U₀ * S₀‖) :=
        add_le_add ht1 ht2
    _ = (2 * Real.sqrt r * c) * ‖K₁ - U₀ * S₀‖ := by ring

end GalerkinAndFactorEvolution

/-! ### 4. Tangent-Space Orthogonal Projector $P(Y)$ -/

section TangentSpaceProjector

/-- Explicit tangent-space orthogonal projection operator
$P(Y) Z = Z P_V - P_U Z P_V + P_U Z$ at $Y = U S V^{\mathsf{T}}$. -/
def matrixTangentProj {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Z * orthProjRange V - orthProjRange U * Z * orthProjRange V + orthProjRange U * Z

/-- Unfolded definition of `Papers.«arxiv-2602.06808».matrixTangentProj`. -/
theorem matrixTangentProj_def {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    matrixTangentProj U V Z =
      Z * orthProjRange V - orthProjRange U * Z * orthProjRange V + orthProjRange U * Z := rfl

@[simp, grind =]
theorem matrixTangentProj_zero {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) : matrixTangentProj U V 0 = 0 := by
  simp [matrixTangentProj_def]

/-- Linearity of `matrixTangentProj U V` with respect to addition. -/
theorem matrixTangentProj_add {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (Z₁ Z₂ : Matrix (Fin m) (Fin n) ℝ) :
    matrixTangentProj U V (Z₁ + Z₂) = matrixTangentProj U V Z₁ + matrixTangentProj U V Z₂ := by
  simp only [matrixTangentProj_def, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Linearity of `matrixTangentProj U V` with respect to subtraction. -/
theorem matrixTangentProj_sub {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (Z₁ Z₂ : Matrix (Fin m) (Fin n) ℝ) :
    matrixTangentProj U V (Z₁ - Z₂) = matrixTangentProj U V Z₁ - matrixTangentProj U V Z₂ := by
  simp only [matrixTangentProj_def, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Exact complementary residual identity $Z - P(Y) Z = P_U^{\perp} Z P_V^{\perp}$. -/
theorem sub_matrixTangentProj_eq {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    Z - matrixTangentProj U V Z = orthProjCompl U * Z * orthProjCompl V := by
  rw [matrixTangentProj_def, orthProjCompl_def, orthProjCompl_def, orthProjRange_def,
    orthProjRange_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- **Projection form of the matrix DLR equation**: when $(dU, dS, dV)$ satisfies the factor
evolution equations for nonsingular $S$, the reconstructed tangent derivative equals
$P(Y) F(Y) = \mathrm{matrixTangentProj}\, U\, V\, (F(Y))$. -/
theorem matrix_dlr_eq_matrixTangentProj {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hS : IsUnit S)
    (Z : Matrix (Fin m) (Fin n) ℝ)
    {dU : Matrix (Fin m) (Fin r) ℝ} {dS : Matrix (Fin r) (Fin r) ℝ}
    {dV : Matrix (Fin n) (Fin r) ℝ}
    (hdU : dU = orthProjCompl U * Z * V * S⁻¹)
    (hdS : dS = Uᵀ * Z * V)
    (hdV : dV = orthProjCompl V * Zᵀ * U * (Sᵀ)⁻¹) :
    dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ = matrixTangentProj U V Z := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have h1 : dU * S * Vᵀ = Z * orthProjRange V - orthProjRange U * Z * orthProjRange V := by
    rw [hdU, Matrix.mul_assoc _ S⁻¹ S, Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one,
      orthProjCompl_def, orthProjRange_def, orthProjRange_def, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have h2 : U * dS * Vᵀ = orthProjRange U * Z * orthProjRange V := by
    rw [hdS, orthProjRange_def, orthProjRange_def]
    simp only [Matrix.mul_assoc]
  have h3 : U * S * dVᵀ = orthProjRange U * Z - orthProjRange U * Z * orthProjRange V := by
    have hdVT : dVᵀ = S⁻¹ * Uᵀ * Z * orthProjCompl V := by
      have h := congrArg Matrix.transpose hdV
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
        (isSymm_orthProjCompl V).eq] at h
      simpa only [Matrix.mul_assoc] using h
    rw [hdVT, show U * S * (S⁻¹ * Uᵀ * Z * orthProjCompl V) =
        (U * (S * S⁻¹) * Uᵀ) * Z * orthProjCompl V by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one, ← orthProjRange_def, orthProjCompl_def,
      Matrix.mul_sub, Matrix.mul_one, ← orthProjRange_def]
  rw [h1, h2, h3, matrixTangentProj_def]
  abel

/-- Idempotence of `matrixTangentProj U V` for $U \in \mathcal{V}_{m,r}$ and
$V \in \mathcal{V}_{n,r}$. -/
theorem matrixTangentProj_idempotent {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (Z : Matrix (Fin m) (Fin n) ℝ) :
    matrixTangentProj U V (matrixTangentProj U V Z) = matrixTangentProj U V Z := by
  have hkill : matrixTangentProj U V (orthProjCompl U * Z * orthProjCompl V) = 0 := by
    rw [matrixTangentProj_def, Matrix.mul_assoc (orthProjCompl U * Z) (orthProjCompl V),
      orthProjCompl_mul_orthProjRange hV, Matrix.mul_zero,
      show orthProjRange U * (orthProjCompl U * Z * orthProjCompl V) =
        (orthProjRange U * orthProjCompl U) * (Z * orthProjCompl V) by
        simp only [Matrix.mul_assoc],
      orthProjRange_mul_orthProjCompl hU, Matrix.zero_mul, Matrix.zero_mul, sub_zero, add_zero]
  have hsub := matrixTangentProj_sub U V Z (matrixTangentProj U V Z)
  rw [sub_matrixTangentProj_eq, hkill] at hsub
  exact (sub_eq_zero.mp hsub.symm).symm

/-- Frobenius self-adjointness of `matrixTangentProj U V`. -/
theorem frobeniusPairing_matrixTangentProj_left {m n r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (Z₁ Z₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing (matrixTangentProj U V Z₁) Z₂ =
      frobeniusPairing Z₁ (matrixTangentProj U V Z₂) := by
  rw [frobeniusPairing_def, frobeniusPairing_def, matrixTangentProj_def, matrixTangentProj_def]
  have hPU : (orthProjRange U)ᵀ = orthProjRange U := (isSymm_orthProjRange U).eq
  have hPV : (orthProjRange V)ᵀ = orthProjRange V := (isSymm_orthProjRange V).eq
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hPU, hPV,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub]
  have ht1 : (orthProjRange V * Z₁ᵀ * Z₂).trace = (Z₁ᵀ * (Z₂ * orthProjRange V)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have ht2 : (orthProjRange V * (Z₁ᵀ * orthProjRange U) * Z₂).trace =
      (Z₁ᵀ * (orthProjRange U * Z₂ * orthProjRange V)).trace := by
    calc (orthProjRange V * (Z₁ᵀ * orthProjRange U) * Z₂).trace
        = (orthProjRange V * (Z₁ᵀ * orthProjRange U * Z₂)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Z₁ᵀ * orthProjRange U * Z₂ * orthProjRange V).trace := Matrix.trace_mul_comm _ _
      _ = (Z₁ᵀ * (orthProjRange U * Z₂ * orthProjRange V)).trace := by
            simp only [Matrix.mul_assoc]
  have ht3 : ((Z₁ᵀ * orthProjRange U) * Z₂).trace = (Z₁ᵀ * (orthProjRange U * Z₂)).trace := by
    simp only [Matrix.mul_assoc]
  rw [ht1, ht2, ht3]

/-- For $U \in \mathcal{V}_{m,r}$, $V \in \mathcal{V}_{n,r}$, and nonsingular $S$, every projected
matrix `matrixTangentProj U V Z` belongs to `matrixLowRankTangent U S V`. -/
theorem matrixTangentProj_mem_matrixLowRankTangent {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    matrixTangentProj U V Z ∈ matrixLowRankTangent U S V := by
  rw [mem_matrixLowRankTangent_iff]
  refine ⟨orthProjCompl U * Z * V * S⁻¹, Uᵀ * Z * V, orthProjCompl V * Zᵀ * U * (Sᵀ)⁻¹,
    ?_, ?_, (matrix_dlr_eq_matrixTangentProj hS Z rfl rfl rfl).symm⟩
  · calc Uᵀ * (orthProjCompl U * Z * V * S⁻¹)
        = (Uᵀ * orthProjCompl U) * (Z * V * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [transpose_mul_orthProjCompl hU, Matrix.zero_mul]
  · calc Vᵀ * (orthProjCompl V * Zᵀ * U * (Sᵀ)⁻¹)
        = (Vᵀ * orthProjCompl V) * (Zᵀ * U * (Sᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [transpose_mul_orthProjCompl hV, Matrix.zero_mul]

/-- **Fixed-point characterization of the tangent space**: for $U \in \mathcal{V}_{m,r}$,
$V \in \mathcal{V}_{n,r}$, and nonsingular $S$, a matrix $Z$ belongs to
`matrixLowRankTangent U S V` if and only if `matrixTangentProj U V Z = Z`. -/
theorem mem_matrixLowRankTangent_iff_matrixTangentProj_eq {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S)
    {Z : Matrix (Fin m) (Fin n) ℝ} :
    Z ∈ matrixLowRankTangent U S V ↔ matrixTangentProj U V Z = Z := by
  refine ⟨fun hZ ↦ ?_, fun hfix ↦ hfix ▸ matrixTangentProj_mem_matrixLowRankTangent hU hV hS Z⟩
  rcases mem_matrixLowRankTangent_iff.mp hZ with ⟨dU, dS, dV, _, _, rfl⟩
  suffices h0 : (dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ) -
      matrixTangentProj U V (dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ) = 0 by
    exact (sub_eq_zero.mp h0).symm
  rw [sub_matrixTangentProj_eq]
  simp only [Matrix.mul_add, Matrix.add_mul]
  have ht1 : orthProjCompl U * (dU * S * Vᵀ) * orthProjCompl V = 0 := by
    calc orthProjCompl U * (dU * S * Vᵀ) * orthProjCompl V
        = orthProjCompl U * dU * S * (Vᵀ * orthProjCompl V) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [transpose_mul_orthProjCompl hV, Matrix.mul_zero]
  have ht2 : orthProjCompl U * (U * dS * Vᵀ) * orthProjCompl V = 0 := by
    calc orthProjCompl U * (U * dS * Vᵀ) * orthProjCompl V
        = (orthProjCompl U * U) * dS * Vᵀ * orthProjCompl V := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [orthProjCompl_mul_self_right hU, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.zero_mul]
  have ht3 : orthProjCompl U * (U * S * dVᵀ) * orthProjCompl V = 0 := by
    calc orthProjCompl U * (U * S * dVᵀ) * orthProjCompl V
        = (orthProjCompl U * U) * S * dVᵀ * orthProjCompl V := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [orthProjCompl_mul_self_right hU, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.zero_mul]
  rw [ht1, ht2, ht3, add_zero, add_zero]

/-- Frobenius orthogonality of the projection residual `Z - matrixTangentProj U V Z` against every
tangent matrix `W ∈ matrixLowRankTangent U S V`. -/
theorem frobeniusPairing_sub_matrixTangentProj_eq_zero {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S)
    (Z : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin m) (Fin n) ℝ}
    (hW : W ∈ matrixLowRankTangent U S V) :
    frobeniusPairing (Z - matrixTangentProj U V Z) W = 0 := by
  have hWfix : matrixTangentProj U V W = W :=
    (mem_matrixLowRankTangent_iff_matrixTangentProj_eq hU hV hS).mp hW
  rw [frobeniusPairing_eq_weightedFrobeniusInner, Matrix.weightedFrobeniusInner_sub_left,
    ← frobeniusPairing_eq_weightedFrobeniusInner, ← frobeniusPairing_eq_weightedFrobeniusInner,
    frobeniusPairing_matrixTangentProj_left, hWfix, sub_self]

/-- **Least-squares optimality of `matrixTangentProj`**: for $U \in \mathcal{V}_{m,r}$,
$V \in \mathcal{V}_{n,r}$, and nonsingular $S$, `matrixTangentProj U V Z` minimizes the squared
Frobenius residual `frobeniusPairing (Z - W) (Z - W)` over all `W ∈ matrixLowRankTangent U S V`. -/
theorem frobeniusPairing_sub_matrixTangentProj_le {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S)
    (Z : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin m) (Fin n) ℝ}
    (hW : W ∈ matrixLowRankTangent U S V) :
    frobeniusPairing (Z - matrixTangentProj U V Z) (Z - matrixTangentProj U V Z) ≤
      frobeniusPairing (Z - W) (Z - W) := by
  have hdiff_mem : matrixTangentProj U V Z - W ∈ matrixLowRankTangent U S V :=
    (matrixLowRankTangent U S V).sub_mem
      (matrixTangentProj_mem_matrixLowRankTangent hU hV hS Z) hW
  have horth : ⟪Z - matrixTangentProj U V Z, matrixTangentProj U V Z - W⟫_ℝ = 0 := by
    rw [← frobeniusPairing_eq_inner]
    exact frobeniusPairing_sub_matrixTangentProj_eq_zero hU hV hS Z hdiff_mem
  rw [frobeniusPairing_self_eq_norm_sq, frobeniusPairing_self_eq_norm_sq,
    show Z - W = (Z - matrixTangentProj U V Z) + (matrixTangentProj U V Z - W) by abel,
    norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma range_toEuclideanLin_stiefel_mul {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S) :
    LinearMap.range (U * S * Vᵀ).toEuclideanLin = LinearMap.range U.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    have hmul : (U * S * Vᵀ).toEuclideanLin =
        U.toEuclideanLin ∘ₗ (S * Vᵀ).toEuclideanLin := by
      rw [Matrix.mul_assoc]
      exact Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U (S * Vᵀ)
    rw [hmul, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  · rintro _ ⟨z, rfl⟩
    refine ⟨(V * S⁻¹).toEuclideanLin z, ?_⟩
    have hmul : ((U * S * Vᵀ) * (V * S⁻¹)).toEuclideanLin =
        (U * S * Vᵀ).toEuclideanLin ∘ₗ (V * S⁻¹).toEuclideanLin :=
      Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) (U * S * Vᵀ) (V * S⁻¹)
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have hmat : (U * S * Vᵀ) * (V * S⁻¹) = U := by
      calc (U * S * Vᵀ) * (V * S⁻¹) = U * (S * (Vᵀ * V) * S⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = U * (S * S⁻¹) := by rw [mem_stiefel_iff.mp hV, Matrix.mul_one]
        _ = U := by rw [Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
    rw [← LinearMap.comp_apply (f := (U * S * Vᵀ).toEuclideanLin), ← hmul, hmat]

/-- Bridge from `Matrix.colProj` at `U * S * Vᵀ` to `orthProjRange U`. -/
theorem colProj_mul_mul_transpose_eq_orthProjRange {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S) :
    Matrix.colProj (U * S * Vᵀ) = orthProjRange U := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_colProj]
  refine LinearMap.ext fun u ↦ ?_
  change ((LinearMap.range (U * S * Vᵀ).toEuclideanLin).starProjection u) =
    (orthProjRange U).toEuclideanLin u
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [range_toEuclideanLin_stiefel_mul hV hS]
    have hmul : (orthProjRange U).toEuclideanLin = U.toEuclideanLin ∘ₗ Uᵀ.toEuclideanLin := by
      rw [orthProjRange_def]
      exact Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U Uᵀ
    rw [hmul, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  · intro w hw
    rw [range_toEuclideanLin_stiefel_mul hV hS] at hw
    rcases hw with ⟨z, rfl⟩
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : (Uᵀ * orthProjRange U).toEuclideanLin =
        Uᵀ.toEuclideanLin ∘ₗ (orthProjRange U).toEuclideanLin :=
      Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Uᵀ (orthProjRange U)
    have hmat : Uᵀ * orthProjRange U = Uᵀ := by
      rw [orthProjRange_def, ← Matrix.mul_assoc, mem_stiefel_iff.mp hU, Matrix.one_mul]
    have hzero : Uᵀ.toEuclideanLin (u - (orthProjRange U).toEuclideanLin u) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply (f := Uᵀ.toEuclideanLin), ← hmul, hmat, sub_self]
    rw [hzero, inner_zero_left]

/-- Bridge from `Matrix.rowProj` at `U * S * Vᵀ` to `orthProjRange V`. -/
theorem rowProj_mul_mul_transpose_eq_orthProjRange {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S) :
    Matrix.rowProj (U * S * Vᵀ) = orthProjRange V := by
  rw [Matrix.rowProj_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  have hST : IsUnit Sᵀ :=
    (Matrix.isUnit_iff_isUnit_det Sᵀ).mpr
      (by simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det S).mp hS)
  exact colProj_mul_mul_transpose_eq_orthProjRange hV hU hST

/-- Bridge from `matrixTangentProj U V Z` to `Matrix.lowRankTangentProj (U * S * Vᵀ) Z`. -/
theorem matrixTangentProj_eq_lowRankTangentProj {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    matrixTangentProj U V Z = Matrix.lowRankTangentProj (U * S * Vᵀ) Z := by
  rw [matrixTangentProj_def, Matrix.lowRankTangentProj_def,
    colProj_mul_mul_transpose_eq_orthProjRange hU hV hS,
    rowProj_mul_mul_transpose_eq_orthProjRange hU hV hS]
  abel

/-- Bridge from `matrixLowRankTangent U S V` to `Matrix.lowRankTangentSubspace (U * S * Vᵀ)`. -/
theorem matrixLowRankTangent_eq_lowRankTangentSubspace {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (hS : IsUnit S) :
    matrixLowRankTangent U S V = Matrix.lowRankTangentSubspace (U * S * Vᵀ) := by
  ext Z
  rw [mem_matrixLowRankTangent_iff_matrixTangentProj_eq hU hV hS,
    Matrix.mem_lowRankTangentSubspace_iff, matrixTangentProj_eq_lowRankTangentProj hU hV hS]

end TangentSpaceProjector

/-! ### 5. Projector-Splitting Sub-Problems ($K$-, $S$-, and $L$-Steps) -/

section SubproblemCharacterizations

/-- **Forward characterization of the $K$-step sub-problem**: along a differentiable factored curve
$Y_I(t) = U_I(t) S_I(t) V_I(t)^{\mathsf{T}}$ on $[t_0, t_1]$ with $U_I(t) \in \mathcal{V}_{m,r}$,
$V_I(t) \in \mathcal{V}_{n,r}$, nonsingular $S_I(t)$, horizontal gauge
$V_I(t)^{\mathsf{T}} \dot{V}_I(t) = 0$, and $V_I(t_0) = V_n$, if
$\dot{Y}_I(t) = F(Y_I(t)) P_{V_I(t)}$, then $V_I(t) = V_n$ is constant on $[t_0, t_1]$ and
$K(t) = U_I(t) S_I(t)$ satisfies $\dot{K}(t) = F(K(t) V_n^{\mathsf{T}}) V_n$. -/
theorem kStep_subproblem_forward {m n r : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) {t₀ t₁ : ℝ}
    {U_I dU_I : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {S_I dS_I : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {V_I dV_I : ℝ → Matrix (Fin n) (Fin r) ℝ} {V_n : Matrix (Fin n) (Fin r) ℝ}
    (hV_init : V_I t₀ = V_n)
    (hdU : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt U_I (dU_I t) t)
    (hdS : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S_I (dS_I t) t)
    (hdV : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt V_I (dV_I t) t)
    (hU : ∀ t ∈ Set.Icc t₀ t₁, U_I t ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : ∀ t ∈ Set.Icc t₀ t₁, V_I t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hS : ∀ t ∈ Set.Icc t₀ t₁, IsUnit (S_I t))
    (hgaugeV : ∀ t ∈ Set.Icc t₀ t₁, (V_I t)ᵀ * dV_I t = 0)
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun s ↦ U_I s * S_I s * (V_I s)ᵀ)
      (F (U_I t * S_I t * (V_I t)ᵀ) * orthProjRange (V_I t)) t) :
    (∀ t ∈ Set.Icc t₀ t₁, V_I t = V_n) ∧
      ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun s ↦ U_I s * S_I s)
        (F ((U_I t * S_I t) * V_nᵀ) * V_n) t := by
  have hdK : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ U_I s * S_I s) (dU_I t * S_I t + U_I t * dS_I t) t :=
    fun t ht ↦ hasDerivAt_matrix_mul (hdU t ht) (hdS t ht)
  have hY_eq : ∀ t ∈ Set.Icc t₀ t₁,
      (dU_I t * S_I t + U_I t * dS_I t) * (V_I t)ᵀ + (U_I t * S_I t) * (dV_I t)ᵀ =
        F (U_I t * S_I t * (V_I t)ᵀ) * orthProjRange (V_I t) := fun t ht ↦
    (hasDerivAt_matrix_mul (hdK t ht) (hasDerivAt_matrix_transpose (hdV t ht))).unique (hODE t ht)
  have hdK_val : ∀ t ∈ Set.Icc t₀ t₁,
      dU_I t * S_I t + U_I t * dS_I t = F (U_I t * S_I t * (V_I t)ᵀ) * V_I t := by
    intro t ht
    have hdVT : (dV_I t)ᵀ * V_I t = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose (hgaugeV t ht)
    have hmul := congrArg (· * V_I t) (hY_eq t ht)
    rw [Matrix.add_mul, Matrix.mul_assoc _ (V_I t)ᵀ, mem_stiefel_iff.mp (hV t ht),
      Matrix.mul_one, Matrix.mul_assoc (U_I t * S_I t), hdVT, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc, orthProjRange_mul_self_right (hV t ht)] at hmul
    exact hmul
  have hdV0 : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt V_I 0 t := by
    intro t ht
    have heq := hY_eq t ht
    rw [hdK_val t ht, orthProjRange_def, ← Matrix.mul_assoc (F _) (V_I t) (V_I t)ᵀ] at heq
    have hUSdV : U_I t * S_I t * (dV_I t)ᵀ = 0 := add_eq_left.mp heq
    have hSdet : IsUnit (S_I t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hS t ht)
    have hdVT0 : (dV_I t)ᵀ = 0 := by
      calc (dV_I t)ᵀ = (S_I t)⁻¹ * (U_I t)ᵀ * (U_I t * S_I t * (dV_I t)ᵀ) := by
            rw [show (S_I t)⁻¹ * (U_I t)ᵀ * (U_I t * S_I t * (dV_I t)ᵀ) =
              (S_I t)⁻¹ * ((U_I t)ᵀ * U_I t) * S_I t * (dV_I t)ᵀ by simp only [Matrix.mul_assoc],
              mem_stiefel_iff.mp (hU t ht), Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul]
        _ = 0 := by rw [hUSdV, Matrix.mul_zero]
    have hdV_zero : dV_I t = 0 := by
      simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hdVT0
    exact hdV_zero ▸ hdV t ht
  have hV_const : ∀ t ∈ Set.Icc t₀ t₁, V_I t = V_n :=
    fun t ht ↦ (eq_const_of_hasDerivAt_zero hdV0 t ht).trans hV_init
  refine ⟨hV_const, fun t ht ↦ ?_⟩
  have hrhs : dU_I t * S_I t + U_I t * dS_I t = F ((U_I t * S_I t) * V_nᵀ) * V_n := by
    rw [hdK_val t ht, hV_const t ht]
  exact hrhs ▸ hdK t ht

/-- **Converse characterization of the $K$-step sub-problem**: for any differentiable curve $K(t)$
solving $\dot{K}(t) = F(K(t) V_n^{\mathsf{T}}) V_n$ with $K(t_0) = U_n S_n$ and
$V_n \in \mathcal{V}_{n,r}$ (without requiring $S_n$ or $K(t)$ to have full rank),
$Y_I(t) = K(t) V_n^{\mathsf{T}}$ solves $\dot{Y}_I(t) = F(Y_I(t)) P_{V_n}$ with
$Y_I(t_0) = U_n S_n V_n^{\mathsf{T}}$ and $Y_I(t) V_n = K(t)$. -/
theorem kStep_subproblem_converse {m n r : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) {t₀ t₁ : ℝ}
    {U_n : Matrix (Fin m) (Fin r) ℝ} {S_n : Matrix (Fin r) (Fin r) ℝ}
    {V_n : Matrix (Fin n) (Fin r) ℝ} (hVn : V_n ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} (hK0 : K t₀ = U_n * S_n)
    (hK : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (F (K t * V_nᵀ) * V_n) t) :
    let Y_I : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ K t * V_nᵀ
    Y_I t₀ = U_n * S_n * V_nᵀ ∧
      (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt Y_I (F (Y_I t) * orthProjRange V_n) t) ∧
      ∀ t, Y_I t * V_n = K t := by
  dsimp only
  refine ⟨by rw [hK0], fun t ht ↦ ?_, fun t ↦ ?_⟩
  · simpa only [Matrix.mul_assoc, ← orthProjRange_def] using
      hasDerivAt_matrix_mul_const V_nᵀ (hK t ht)
  · rw [Matrix.mul_assoc, mem_stiefel_iff.mp hVn, Matrix.mul_one]

/-- **Forward characterization of the $S$-step sub-problem**: along a differentiable factored curve
$Y_{II}(t) = U_{II}(t) S_{II}(t) V_{II}(t)^{\mathsf{T}}$ on $[t_0, t_1]$ with Stiefel factors,
nonsingular $S_{II}(t)$, horizontal gauges $U_{II}^{\mathsf{T}} \dot{U}_{II} = 0$ and
$V_{II}^{\mathsf{T}} \dot{V}_{II} = 0$, $U_{II}(t_0) = U_{n+1}$, and $V_{II}(t_0) = V_n$, if
$\dot{Y}_{II}(t) = -P_{U_{II}(t)} F(Y_{II}(t)) P_{V_{II}(t)}$, then both $U_{II}(t) = U_{n+1}$ and
$V_{II}(t) = V_n$ remain constant on $[t_0, t_1]$ and
$\dot{S}_{II}(t) = -U_{n+1}^{\mathsf{T}} F(U_{n+1} S_{II}(t) V_n^{\mathsf{T}}) V_n$. -/
theorem sStep_subproblem_forward {m n r : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) {t₀ t₁ : ℝ}
    {U_II dU_II : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {S_II dS_II : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {V_II dV_II : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {U_n1 : Matrix (Fin m) (Fin r) ℝ} {V_n : Matrix (Fin n) (Fin r) ℝ}
    (hU_init : U_II t₀ = U_n1) (hV_init : V_II t₀ = V_n)
    (hdU : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt U_II (dU_II t) t)
    (hdS : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S_II (dS_II t) t)
    (hdV : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt V_II (dV_II t) t)
    (hU : ∀ t ∈ Set.Icc t₀ t₁, U_II t ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : ∀ t ∈ Set.Icc t₀ t₁, V_II t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hS : ∀ t ∈ Set.Icc t₀ t₁, IsUnit (S_II t))
    (hgaugeU : ∀ t ∈ Set.Icc t₀ t₁, (U_II t)ᵀ * dU_II t = 0)
    (hgaugeV : ∀ t ∈ Set.Icc t₀ t₁, (V_II t)ᵀ * dV_II t = 0)
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun s ↦ U_II s * S_II s * (V_II s)ᵀ)
      (-orthProjRange (U_II t) * F (U_II t * S_II t * (V_II t)ᵀ) * orthProjRange (V_II t)) t) :
    (∀ t ∈ Set.Icc t₀ t₁, U_II t = U_n1 ∧ V_II t = V_n) ∧
      ∀ t ∈ Set.Icc t₀ t₁,
        HasDerivAt S_II (-U_n1ᵀ * F (U_n1 * S_II t * V_nᵀ) * V_n) t := by
  have hfact : ∀ t ∈ Set.Icc t₀ t₁, dU_II t = 0 ∧ dV_II t = 0 ∧
      dS_II t = -(U_II t)ᵀ * F (U_II t * S_II t * (V_II t)ᵀ) * V_II t := by
    intro t ht
    have hY_prod : HasDerivAt (fun s ↦ U_II s * S_II s * (V_II s)ᵀ)
        (dU_II t * S_II t * (V_II t)ᵀ + U_II t * dS_II t * (V_II t)ᵀ +
          U_II t * S_II t * (dV_II t)ᵀ) t := by
      simpa only [Matrix.add_mul] using
        hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hdU t ht) (hdS t ht))
          (hasDerivAt_matrix_transpose (hdV t ht))
    have hdZ_eq := hY_prod.unique (hODE t ht)
    have hUQ := mem_stiefel_iff_isQOrthonormal_one.mp (hU t ht)
    have hVQ := mem_stiefel_iff_isQOrthonormal_one.mp (hV t ht)
    have hdU1 : (U_II t)ᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * dU_II t = 0 := by
      rw [Matrix.mul_one, hgaugeU t ht]
    have hdV1 : (V_II t)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * dV_II t = 0 := by
      rw [Matrix.mul_one, hgaugeV t ht]
    have hdec := Matrix.weightedLowRankTangent_decomp Matrix.isSymm_one Matrix.isSymm_one
      isUnit_one isUnit_one hUQ hVQ (hS t ht) (dS := dS_II t) hdU1 hdV1
    dsimp only at hdec
    rcases hdec with ⟨hU_rec, hS_rec, hV_rec, _⟩
    rw [hdZ_eq] at hU_rec hS_rec hV_rec
    rw [← orthProjCompl_eq_weightedOuterProjCompl_one] at hU_rec
    rw [← orthProjCompl_eq_weightedOuterProjCompl_one] at hV_rec
    simp only [Matrix.mul_one] at hU_rec hS_rec hV_rec
    refine ⟨?_, ?_, ?_⟩
    · rw [hU_rec]
      calc orthProjCompl (U_II t) *
            (-orthProjRange (U_II t) * F (U_II t * S_II t * (V_II t)ᵀ) * orthProjRange (V_II t)) *
            V_II t * (S_II t)⁻¹
          = -(orthProjCompl (U_II t) * orthProjRange (U_II t)) *
              F (U_II t * S_II t * (V_II t)ᵀ) * orthProjRange (V_II t) * V_II t * (S_II t)⁻¹ := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = 0 := by
              rw [orthProjCompl_mul_orthProjRange (hU t ht), neg_zero, Matrix.zero_mul,
                Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    · rw [hV_rec]
      have hPU : (orthProjRange (U_II t))ᵀ = orthProjRange (U_II t) :=
        (isSymm_orthProjRange _).eq
      have hPV : (orthProjRange (V_II t))ᵀ = orthProjRange (V_II t) :=
        (isSymm_orthProjRange _).eq
      calc orthProjCompl (V_II t) *
            (-orthProjRange (U_II t) * F (U_II t * S_II t * (V_II t)ᵀ) *
              orthProjRange (V_II t))ᵀ * U_II t * ((S_II t)ᵀ)⁻¹
          = -(orthProjCompl (V_II t) * orthProjRange (V_II t)) *
              (F (U_II t * S_II t * (V_II t)ᵀ))ᵀ * orthProjRange (U_II t) * U_II t *
              ((S_II t)ᵀ)⁻¹ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_neg, hPU, hPV, Matrix.neg_mul,
                Matrix.mul_neg, Matrix.mul_assoc]
        _ = 0 := by
              rw [orthProjCompl_mul_orthProjRange (hV t ht), neg_zero, Matrix.zero_mul,
                Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    · rw [hS_rec]
      calc (U_II t)ᵀ *
            (-orthProjRange (U_II t) * F (U_II t * S_II t * (V_II t)ᵀ) *
              orthProjRange (V_II t)) * V_II t
          = -(((U_II t)ᵀ * U_II t) * (U_II t)ᵀ * F (U_II t * S_II t * (V_II t)ᵀ) *
              (orthProjRange (V_II t) * V_II t)) := by
              rw [orthProjRange_def]
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(U_II t)ᵀ * F (U_II t * S_II t * (V_II t)ᵀ) * V_II t := by
              rw [mem_stiefel_iff.mp (hU t ht), Matrix.one_mul,
                orthProjRange_mul_self_right (hV t ht), Matrix.neg_mul, Matrix.neg_mul]
  have hU_const : ∀ t ∈ Set.Icc t₀ t₁, U_II t = U_n1 := fun t ht ↦
    (eq_const_of_hasDerivAt_zero (fun s hs ↦ (hfact s hs).1 ▸ hdU s hs) t ht).trans hU_init
  have hV_const : ∀ t ∈ Set.Icc t₀ t₁, V_II t = V_n := fun t ht ↦
    (eq_const_of_hasDerivAt_zero (fun s hs ↦ (hfact s hs).2.1 ▸ hdV s hs) t ht).trans hV_init
  refine ⟨fun t ht ↦ ⟨hU_const t ht, hV_const t ht⟩, fun t ht ↦ ?_⟩
  have hdS_eq := (hfact t ht).2.2
  rw [hU_const t ht, hV_const t ht] at hdS_eq
  exact hdS_eq ▸ hdS t ht

/-- **Converse characterization of the $S$-step sub-problem**: for any differentiable core curve
$S_{II}(t)$ solving $\dot{S}_{II}(t) = -U_{n+1}^{\mathsf{T}} F(U_{n+1} S_{II}(t) V_n^{\mathsf{T}})
V_n$ with $S_{II}(t_0) = \hat{S}$ and $U_{n+1} \in \mathcal{V}_{m,r}$,
$V_n \in \mathcal{V}_{n,r}$, the matrix curve $Y_{II}(t) = U_{n+1} S_{II}(t) V_n^{\mathsf{T}}$
solves $\dot{Y}_{II}(t) = -P_{U_{n+1}} F(Y_{II}(t)) P_{V_n}$ with
$U_{n+1}^{\mathsf{T}} Y_{II}(t) V_n = S_{II}(t)$. -/
theorem sStep_subproblem_converse {m n r : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) {t₀ t₁ : ℝ}
    {U_n1 : Matrix (Fin m) (Fin r) ℝ} {V_n : Matrix (Fin n) (Fin r) ℝ}
    (hU : U_n1 ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : V_n ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    {S_hat : Matrix (Fin r) (Fin r) ℝ} {S_II : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hS0 : S_II t₀ = S_hat)
    (hS : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt S_II (-U_n1ᵀ * F (U_n1 * S_II t * V_nᵀ) * V_n) t) :
    let Y_II : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ U_n1 * S_II t * V_nᵀ
    Y_II t₀ = U_n1 * S_hat * V_nᵀ ∧
      (∀ t ∈ Set.Icc t₀ t₁,
        HasDerivAt Y_II (-orthProjRange U_n1 * F (Y_II t) * orthProjRange V_n) t) ∧
      ∀ t, U_n1ᵀ * Y_II t * V_n = S_II t := by
  dsimp only
  refine ⟨by rw [hS0], fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have h1 := hasDerivAt_matrix_mul_const V_nᵀ (hasDerivAt_matrix_const_mul U_n1 (hS t ht))
    have hrhs : U_n1 * (-U_n1ᵀ * F (U_n1 * S_II t * V_nᵀ) * V_n) * V_nᵀ =
        -orthProjRange U_n1 * F (U_n1 * S_II t * V_nᵀ) * orthProjRange V_n := by
      rw [orthProjRange_def, orthProjRange_def]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact hrhs ▸ h1
  · calc U_n1ᵀ * (U_n1 * S_II t * V_nᵀ) * V_n
        = (U_n1ᵀ * U_n1) * S_II t * (V_nᵀ * V_n) := by simp only [Matrix.mul_assoc]
      _ = S_II t := by rw [mem_stiefel_iff.mp hU, mem_stiefel_iff.mp hV, Matrix.one_mul,
          Matrix.mul_one]

/-- **Forward characterization of the $L$-step sub-problem**: along a differentiable factored curve
$Y_{III}(t) = U_{III}(t) S_{III}(t) V_{III}(t)^{\mathsf{T}}$ on $[t_0, t_1]$ with
$U_{III}(t) \in \mathcal{V}_{m,r}$, $V_{III}(t) \in \mathcal{V}_{n,r}$, nonsingular $S_{III}(t)$,
horizontal gauge $U_{III}(t)^{\mathsf{T}} \dot{U}_{III}(t) = 0$, and $U_{III}(t_0) = U_{n+1}$, if
$\dot{Y}_{III}(t) = P_{U_{III}(t)} F(Y_{III}(t))$, then $U_{III}(t) = U_{n+1}$ is constant on
$[t_0, t_1]$ and $L(t) = V_{III}(t) S_{III}(t)^{\mathsf{T}}$ satisfies
$\dot{L}(t) = F(U_{n+1} L(t)^{\mathsf{T}})^{\mathsf{T}} U_{n+1}$. -/
theorem lStep_subproblem_forward {m n r : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) {t₀ t₁ : ℝ}
    {U_III dU_III : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {S_III dS_III : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {V_III dV_III : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {U_n1 : Matrix (Fin m) (Fin r) ℝ}
    (hU_init : U_III t₀ = U_n1)
    (hdU : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt U_III (dU_III t) t)
    (hdS : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S_III (dS_III t) t)
    (hdV : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt V_III (dV_III t) t)
    (hU : ∀ t ∈ Set.Icc t₀ t₁, U_III t ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    (hV : ∀ t ∈ Set.Icc t₀ t₁, V_III t ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hS : ∀ t ∈ Set.Icc t₀ t₁, IsUnit (S_III t))
    (hgaugeU : ∀ t ∈ Set.Icc t₀ t₁, (U_III t)ᵀ * dU_III t = 0)
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun s ↦ U_III s * S_III s * (V_III s)ᵀ)
      (orthProjRange (U_III t) * F (U_III t * S_III t * (V_III t)ᵀ)) t) :
    (∀ t ∈ Set.Icc t₀ t₁, U_III t = U_n1) ∧
      ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun s ↦ V_III s * (S_III s)ᵀ)
        ((F (U_n1 * (V_III t * (S_III t)ᵀ)ᵀ))ᵀ * U_n1) t := by
  have hdLT : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ S_III s * (V_III s)ᵀ)
        (dS_III t * (V_III t)ᵀ + S_III t * (dV_III t)ᵀ) t :=
    fun t ht ↦ hasDerivAt_matrix_mul (hdS t ht) (hasDerivAt_matrix_transpose (hdV t ht))
  have hY_eq : ∀ t ∈ Set.Icc t₀ t₁,
      dU_III t * (S_III t * (V_III t)ᵀ) +
          U_III t * (dS_III t * (V_III t)ᵀ + S_III t * (dV_III t)ᵀ) =
        orthProjRange (U_III t) * F (U_III t * S_III t * (V_III t)ᵀ) := by
    intro t ht
    have hprod := hasDerivAt_matrix_mul (hdU t ht) (hdLT t ht)
    have hcongr : (fun s ↦ U_III s * (S_III s * (V_III s)ᵀ)) =
        (fun s ↦ U_III s * S_III s * (V_III s)ᵀ) := by
      ext s i j; simp only [Matrix.mul_assoc]
    rw [hcongr] at hprod
    exact hprod.unique (hODE t ht)
  have hdLT_val : ∀ t ∈ Set.Icc t₀ t₁,
      dS_III t * (V_III t)ᵀ + S_III t * (dV_III t)ᵀ =
        (U_III t)ᵀ * F (U_III t * S_III t * (V_III t)ᵀ) := by
    intro t ht
    have hmul := congrArg ((U_III t)ᵀ * ·) (hY_eq t ht)
    rw [Matrix.mul_add, ← Matrix.mul_assoc (U_III t)ᵀ (dU_III t), hgaugeU t ht, Matrix.zero_mul,
      zero_add, ← Matrix.mul_assoc (U_III t)ᵀ (U_III t), mem_stiefel_iff.mp (hU t ht),
      Matrix.one_mul, orthProjRange_def] at hmul
    refine hmul.trans ?_
    calc (U_III t)ᵀ * (U_III t * (U_III t)ᵀ * F (U_III t * S_III t * (V_III t)ᵀ))
        = ((U_III t)ᵀ * U_III t) * (U_III t)ᵀ * F (U_III t * S_III t * (V_III t)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = (U_III t)ᵀ * F (U_III t * S_III t * (V_III t)ᵀ) := by
            rw [mem_stiefel_iff.mp (hU t ht), Matrix.one_mul, Matrix.mul_assoc]
  have hdU0 : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt U_III 0 t := by
    intro t ht
    have heq := hY_eq t ht
    rw [hdLT_val t ht, orthProjRange_def, Matrix.mul_assoc (U_III t) (U_III t)ᵀ] at heq
    have hUSV : dU_III t * (S_III t * (V_III t)ᵀ) = 0 := add_eq_right.mp heq
    have hSdet : IsUnit (S_III t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hS t ht)
    have hdU_zero : dU_III t = 0 := by
      calc dU_III t = (dU_III t * (S_III t * (V_III t)ᵀ)) * V_III t * (S_III t)⁻¹ := by
            rw [show (dU_III t * (S_III t * (V_III t)ᵀ)) * V_III t * (S_III t)⁻¹ =
              dU_III t * S_III t * ((V_III t)ᵀ * V_III t) * (S_III t)⁻¹ by
              simp only [Matrix.mul_assoc],
              mem_stiefel_iff.mp (hV t ht), Matrix.mul_one, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one]
        _ = 0 := by rw [hUSV, Matrix.zero_mul, Matrix.zero_mul]
    exact hdU_zero ▸ hdU t ht
  have hU_const : ∀ t ∈ Set.Icc t₀ t₁, U_III t = U_n1 :=
    fun t ht ↦ (eq_const_of_hasDerivAt_zero hdU0 t ht).trans hU_init
  refine ⟨hU_const, fun t ht ↦ ?_⟩
  have hL_deriv := hasDerivAt_matrix_transpose (hdLT t ht)
  have hL_fn : (fun s ↦ (S_III s * (V_III s)ᵀ)ᵀ) = (fun s ↦ V_III s * (S_III s)ᵀ) := by
    funext s; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hL_rhs : (dS_III t * (V_III t)ᵀ + S_III t * (dV_III t)ᵀ)ᵀ =
      (F (U_n1 * (V_III t * (S_III t)ᵀ)ᵀ))ᵀ * U_n1 := by
    rw [hdLT_val t ht, hU_const t ht, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rwa [hL_fn, hL_rhs] at hL_deriv

/-- **Converse characterization of the $L$-step sub-problem**: for any differentiable curve $L(t)$
solving $\dot{L}(t) = F(U_{n+1} L(t)^{\mathsf{T}})^{\mathsf{T}} U_{n+1}$ with
$L(t_0) = V_n \tilde{S}^{\mathsf{T}}$ and $U_{n+1} \in \mathcal{V}_{m,r}$, the matrix curve
$Y_{III}(t) = U_{n+1} L(t)^{\mathsf{T}}$ solves $\dot{Y}_{III}(t) = P_{U_{n+1}} F(Y_{III}(t))$ with
$Y_{III}(t_0) = U_{n+1} \tilde{S} V_n^{\mathsf{T}}$ and $Y_{III}(t)^{\mathsf{T}} U_{n+1} = L(t)$. -/
theorem lStep_subproblem_converse {m n r : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) {t₀ t₁ : ℝ}
    {U_n1 : Matrix (Fin m) (Fin r) ℝ} (hU : U_n1 ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r))
    {V_n : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} (hL0 : L t₀ = V_n * S_tildeᵀ)
    (hL : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((F (U_n1 * (L t)ᵀ))ᵀ * U_n1) t) :
    let Y_III : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ U_n1 * (L t)ᵀ
    Y_III t₀ = U_n1 * S_tilde * V_nᵀ ∧
      (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt Y_III (orthProjRange U_n1 * F (Y_III t)) t) ∧
      ∀ t, (Y_III t)ᵀ * U_n1 = L t := by
  dsimp only
  refine ⟨by rw [hL0, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
    fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have h1 := hasDerivAt_matrix_const_mul U_n1 (hasDerivAt_matrix_transpose (hL t ht))
    have hrhs : U_n1 * ((F (U_n1 * (L t)ᵀ))ᵀ * U_n1)ᵀ =
        orthProjRange U_n1 * F (U_n1 * (L t)ᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, ← orthProjRange_def]
    exact hrhs ▸ h1
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      mem_stiefel_iff.mp hU, Matrix.mul_one]

end SubproblemCharacterizations

end Papers.arxiv_2602_06808
