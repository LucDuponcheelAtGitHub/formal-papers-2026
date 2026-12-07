module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirpasha Hedayat, Laura Balzano, Karthik
   Duraisamy, "In-context learning from self-generated trajectories for adaptive model
   reduction", arXiv:2607.02937 (v3), https://arxiv.org/abs/2607.02937. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02937.AlternativeUpdates
public import Papers.arxiv_2607_02937.InSpanPreconditioning

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core-Matrix Representation of Update Diagnostics and Preconditioned Residual Absorption

This module formalizes the core-matrix identities governing single-correction diagnostics of the
truncated incremental singular value decomposition (iSVD) update and proves a joint non-degenerate
`3 × 2` comparison theorem demonstrating how subspace-preserving in-span preconditioning flips the
local rank-competition ratio across unity, increases residual capture and principal plane
rotation, and strictly reduces post-update correction error on the actual truncated-iSVD outputs,
using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.02937».transpose_mul_outUpdatePhi_eq_submatrix`,
  `Papers.«arxiv-2607.02937».slotAngle_outUpdatePhi_eq`: core-matrix overlap identity
  `Φ_preᵀ Φ_post = U_K(1:r, 1:r)` and slot-angle formula `θ_slot(j) = arccos |U_K(j, j)|`.
* `Papers.«arxiv-2607.02937».transpose_outUpdatePhi_mulVec_unitResidualDir`,
  `Papers.«arxiv-2607.02937».col_outUpdatePhi_dot_unitResidualDir`,
  `Papers.«arxiv-2607.02937».retainedAlignment_outUpdatePhi_eq`,
  `Papers.«arxiv-2607.02937».residualCapture_outUpdatePhi_eq_sqrt_sum`,
  `Papers.«arxiv-2607.02937».residualCapture_outUpdatePhi_eq_sqrt_one_sub_last_sq`: exact core
  bottom-row formulas for `Φ_postᵀ r̂`, retained alignment, and residual capture `χ_res`.
* `Papers.«arxiv-2607.02937».gram_transpose_mul_outUpdatePhi_eq`,
  `Papers.«arxiv-2607.02937».subspaceMotionDiag_outUpdatePhi_eq_residualCapture`,
  `Papers.«arxiv-2607.02937».planeChangeAngle_outUpdatePhi_eq_arcsin_residualCapture`:
  cosine-sine overlap Gram identity
  `(Φ_preᵀ Φ_post)ᵀ (Φ_preᵀ Φ_post) = I - (Φ_postᵀ r̂)(Φ_postᵀ r̂)ᵀ` and exact rank-one subspace
  perturbation laws `d_subspace = χ_res` and `θ_plane = arcsin χ_res`.
* `Papers.«arxiv-2607.02937».orthoResidual_outUpdatePhi_eq_smul_lastCol`,
  `Papers.«arxiv-2607.02937».correctionError_outUpdatePhi_eq_abs_sum`,
  `Papers.«arxiv-2607.02937».correctionError_fullSVD_eq_last_singularValue_mul_abs`,
  `Papers.«arxiv-2607.02937».IsOutOfSpanISVDUpdate.coreMatrix_diagnostics`: exact post-update
  orthogonal residual and correction error `e_corr = σ_{r+1}(K) |V_K(r + 1, r + 1)|` from the
  discarded `(r + 1)`-st singular mode of `K`.
* `Papers.«arxiv-2607.02937».unitResidualDir_mul_orthogonal`,
  `Papers.«arxiv-2607.02937».witnessPhi0_preconditioned_isvd_absorption`: invariance of `r̂` under
  in-span orthogonal basis rotations and a concrete non-axis-aligned `3 × 2` witness comparing
  baseline and in-span-preconditioned truncated-iSVD updates on the same correction snapshot.

## Source correspondence

This module corresponds to `draft.tex` (`arXiv:2607.02937v3`):
* Section 2.3 (`\label{fig:rank_competition}`, lines 388–430) and Section 4.8
  (`\label{sec:methods_diagnostics}`, Eqs. `\label{eq:diagnostic_correction_residual}`–
  `\label{eq:diagnostic_correction_error}`): single-correction residual capture, plane-change
  angle, retained alignment, and correction error for truncated iSVD updates, plus preconditioned
  vs baseline rank competition.
* Appendix B.3–B.4 (`\label{tab:supp_spiral_main}`, lines 1738–1843): core-matrix interpretation
  reading overlap cosines, slot angles, retained alignment, residual capture, plane rotation, and
  truncation error directly from the singular vectors and discarded singular value of `K`.
-/

public section

namespace Papers.arxiv_2607_02937

open scoped Matrix InnerProductSpace

/-! ### 1. Core-Matrix Overlap, Slot Angle, Retained Alignment, and Residual Capture -/

section CoreMatrixIdentities

private lemma transpose_mul_augmentedBasis_apply {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {rHat : Fin N → ℝ} (hOrtho : PhiPreᵀ *ᵥ rHat = 0) (i : Fin r) (k : Fin (r + 1)) :
    (PhiPreᵀ * augmentedBasis PhiPre rHat) i k = if k = i.castSucc then 1 else 0 := by
  induction k using Fin.lastCases with
  | last =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_lt_last i).ne, Matrix.mul_apply]
    simpa only [Matrix.transpose_apply, augmentedBasis_apply_last, Matrix.mulVec, dotProduct,
      Pi.zero_apply] using congrFun hOrtho i
  | cast j =>
    have hij := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhiPre) i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, augmentedBasis_apply_castSucc,
      Matrix.one_apply, Fin.castSucc_inj, eq_comm] using hij

/-- Overlap block identity: for an orthonormal-column pre-update basis `Φ_pre`, the cross-Gram
matrix `Φ_preᵀ Φ_post` of `Φ_post = [Φ_pre | r̂] U(:, 1:r)` equals the leading `r × r` block
`U(1:r, 1:r)`. -/
theorem transpose_mul_outUpdatePhi_eq_submatrix {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) (U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    PhiPreᵀ * (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U) =
      U.submatrix Fin.castSucc Fin.castSucc := by
  rw [← Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hOrtho := transpose_mulVec_unitResidualDir hPhiPre qCorr
  have hcast : ∀ k : Fin r,
      (PhiPreᵀ * augmentedBasis PhiPre (unitResidualDir PhiPre qCorr)) i k.castSucc =
        if k = i then 1 else 0 := fun k ↦ by
    rw [transpose_mul_augmentedBasis_apply hPhiPre hOrtho]; simp only [Fin.castSucc_inj]
  have hlast :
      (PhiPreᵀ * augmentedBasis PhiPre (unitResidualDir PhiPre qCorr)) i (Fin.last r) = 0 := by
    rw [transpose_mul_augmentedBasis_apply hPhiPre hOrtho,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_lt_last i).ne]
  simp [hcast, hlast]

/-- Slot angle of the `j`-th mode read directly from the `(j, j)` entry of the core left singular
matrix `U`: `θ_slot(j) = arccos |U(j, j)|`. -/
theorem slotAngle_outUpdatePhi_eq {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) (U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (j : Fin r) :
    slotAngle PhiPre
        (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U) j =
      Real.arccos |U j.castSucc j.castSucc| := by
  let PhiPost := augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U
  rw [slotAngle_def]
  have hentry := congrFun (congrFun (transpose_mul_outUpdatePhi_eq_submatrix hPhiPre qCorr U) j) j
  have hdot : (fun i ↦ PhiPre i j) ⬝ᵥ (fun i ↦ PhiPost i j) = (PhiPreᵀ * PhiPost) j j := by
    simp [Matrix.mul_apply, dotProduct]
  rw [hdot, hentry, Matrix.submatrix_apply]

private lemma augmentedBasis_transpose_mulVec_unitResidualDir {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr) (k : Fin (r + 1)) :
    ((augmentedBasis PhiPre (unitResidualDir PhiPre qCorr))ᵀ *ᵥ
        unitResidualDir PhiPre qCorr) k =
      if k = Fin.last r then 1 else 0 := by
  induction k using Fin.lastCases with
  | last =>
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, augmentedBasis_apply_last]
      using dotProduct_unitResidualDir_self hpos
  | cast i =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last i).ne]
    have hi := congrFun (transpose_mulVec_unitResidualDir hPhiPre qCorr) i
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, augmentedBasis_apply_castSucc,
      Pi.zero_apply] using hi

/-- Residual projection vector from the bottom row of `leftTruncCols U`: when `ρ > 0`,
`Φ_postᵀ *ᵥ r̂` has `j`-th coordinate `U(r, j)`. -/
theorem transpose_outUpdatePhi_mulVec_unitResidualDir {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    (U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U)ᵀ *ᵥ
        unitResidualDir PhiPre qCorr =
      fun j : Fin r ↦ U (Fin.last r) j.castSucc := by
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  ext j
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, leftTruncCols_apply,
    augmentedBasis_transpose_mulVec_unitResidualDir hPhiPre hpos, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Alignment of the `j`-th post-update basis column with `r̂` equals `U(r, j)`. -/
theorem col_outUpdatePhi_dot_unitResidualDir {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    (U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (j : Fin r) :
    (fun i ↦ (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U) i j) ⬝ᵥ
        unitResidualDir PhiPre qCorr =
      U (Fin.last r) j.castSucc := by
  have hj := congrFun (transpose_outUpdatePhi_mulVec_unitResidualDir hPhiPre hpos U) j
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hj

/-- Retained alignment from the core matrix for `0 < r` and `ρ > 0`:
`retainedAlignment Φ_post r̂ = max_{j < r} |U(r, j)|`. -/
theorem retainedAlignment_outUpdatePhi_eq {N r : ℕ} (hr : 0 < r)
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    (U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    retainedAlignment
        (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U)
        (unitResidualDir PhiPre qCorr) =
      (Finset.univ : Finset (Fin r)).sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun j ↦ |U (Fin.last r) j.castSucc|) := by
  rw [retainedAlignment_of_pos hr]
  refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
  rw [col_outUpdatePhi_dot_unitResidualDir hPhiPre hpos U j]

/-- Residual capture expressed as the Euclidean norm of the first `r` entries in the bottom row
of `U`: `χ_res = √(∑_{j < r} U(r, j)²)`. -/
theorem residualCapture_outUpdatePhi_eq_sqrt_sum {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    (U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    residualCapture
        (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U)
        (unitResidualDir PhiPre qCorr) =
      Real.sqrt (∑ j : Fin r, U (Fin.last r) j.castSucc ^ 2) := by
  rw [residualCapture_eq_sqrt_sum_col_dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [col_outUpdatePhi_dot_unitResidualDir hPhiPre hpos U j]

/-- Closed-form residual capture from the `(r, r)` entry of an orthogonal core factor
`U ∈ O(r + 1)`: `χ_res = √(1 - U(r, r)²)`. -/
theorem residualCapture_outUpdatePhi_eq_sqrt_one_sub_last_sq {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ) :
    residualCapture
        (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U)
        (unitResidualDir PhiPre qCorr) =
      Real.sqrt (1 - U (Fin.last r) (Fin.last r) ^ 2) := by
  rw [residualCapture_outUpdatePhi_eq_sqrt_sum hPhiPre hpos U]
  have hrow := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hU) (Fin.last r))
    (Fin.last r)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc, ← sq,
    Matrix.one_apply_eq] at hrow
  congr 1
  linarith

end CoreMatrixIdentities

/-! ### 2. Cosine–Sine Overlap Gram Identity and Rank-One Subspace Perturbation Law -/

section SubspacePerturbationLaw

/-- Cosine-sine Gram identity for the truncated core update: when `U ∈ O(r + 1)` and `ρ > 0`,
`(Φ_preᵀ Φ_post)ᵀ (Φ_preᵀ Φ_post) = I - (Φ_postᵀ r̂)(Φ_postᵀ r̂)ᵀ`. -/
theorem gram_transpose_mul_outUpdatePhi_eq {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ) :
    let rHat := unitResidualDir PhiPre qCorr
    let PhiPost := augmentedBasis PhiPre rHat * leftTruncCols U
    (PhiPreᵀ * PhiPost)ᵀ * (PhiPreᵀ * PhiPost) =
      1 - Matrix.vecMulVec (PhiPostᵀ *ᵥ rHat) (PhiPostᵀ *ᵥ rHat) := by
  intro rHat PhiPost
  have htrunc : (leftTruncCols U)ᵀ * leftTruncCols U = 1 :=
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_leftTruncCols hU)
  rw [transpose_mul_outUpdatePhi_eq_submatrix hPhiPre qCorr U,
    transpose_outUpdatePhi_mulVec_unitResidualDir hPhiPre hpos U]
  ext i j
  have hij := congrFun (congrFun htrunc i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, leftTruncCols_apply,
    Fin.sum_univ_castSucc] at hij
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply]
  linarith

private lemma norm_toEuclideanLin_sq_eq_dotProduct_gram {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    ‖M.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp) := by
  have h1 : ‖M.toEuclideanLin x‖ ^ 2 = (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(M *ᵥ x.ofLp) i‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [h1, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    dotProduct_comm]

/-- Exact rank-one subspace perturbation law: for an out-of-span update
`Φ_post = [Φ_pre | r̂] U_r` with `U ∈ O(r + 1)`, the subspace motion `d_subspace(Φ_pre, Φ_post)`
equals the residual capture `χ_res(Φ_post, r̂)`. -/
theorem subspaceMotionDiag_outUpdatePhi_eq_residualCapture {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ) :
    let rHat := unitResidualDir PhiPre qCorr
    let PhiPost := augmentedBasis PhiPre rHat * leftTruncCols U
    subspaceMotionDiag PhiPre PhiPost = residualCapture PhiPost rHat := by
  intro rHat PhiPost
  have hAug : (augmentedBasis PhiPre rHat).IsOrthonormalCols :=
    isOrthonormalCols_augmentedBasis hPhiPre (transpose_mulVec_unitResidualDir hPhiPre qCorr)
      (dotProduct_unitResidualDir_self hpos)
  have hPhiPost : PhiPost.IsOrthonormalCols := hAug.mul (isOrthonormalCols_leftTruncCols hU)
  have hsymm : subspaceMotionDiag PhiPre PhiPost = subspaceMotionDiag PhiPost PhiPre := by
    rw [subspaceMotionDiag_eq_sin_planeChangeAngle hPhiPre hPhiPost,
      subspaceMotionDiag_eq_sin_planeChangeAngle hPhiPost hPhiPre, planeChangeAngle_comm]
  rw [hsymm, subspaceMotionDiag_def]
  set v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (PhiPostᵀ *ᵥ rHat)
  have hv_norm : ‖v‖ = residualCapture PhiPost rHat := by
    rw [EuclideanSpace.norm_eq, residualCapture_def, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [← hv_norm]
  have hproj_eq : ∀ x : EuclideanSpace ℝ (Fin r),
      ‖(LinearMap.range PhiPre.toEuclideanLin)ᗮ.starProjection (PhiPost.toEuclideanLin x)‖ =
        |⟪v, x⟫_ℝ| := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
    rw [norm_toEuclideanLin_starProjection_sq hPhiPost hPhiPre x,
      norm_toEuclideanLin_sq_eq_dotProduct_gram (PhiPreᵀ * PhiPost) x,
      gram_transpose_mul_outUpdatePhi_eq hPhiPre hpos hU]
    have hx_sq : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    have hvmv : x.ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ x.ofLp) = ⟪v, x⟫_ℝ ^ 2 := by
      have hinner : ⟪v, x⟫_ℝ = v.ofLp ⬝ᵥ x.ofLp := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [hinner]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      calc ∑ i : Fin r, x.ofLp i * ∑ j : Fin r, v.ofLp i * v.ofLp j * x.ofLp j
          = ∑ i : Fin r, (v.ofLp i * x.ofLp i) * (∑ j : Fin r, v.ofLp j * x.ofLp j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin r, v.ofLp i * x.ofLp i) * (∑ j : Fin r, v.ofLp j * x.ofLp j) :=
              (Finset.sum_mul _ _ _).symm
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx_sq, hvmv, sq_abs]
    ring
  refine le_antisymm ?_ ?_
  · refine (Submodule.directedProjectionGap_le_iff _ _ (norm_nonneg v)).mpr ?_
    rintro _ ⟨x, rfl⟩
    rw [hproj_eq x, hPhiPost.norm_toEuclideanLin]
    exact abs_real_inner_le_norm v x
  · by_cases hv0 : v = 0
    · rw [hv0, norm_zero]
      exact Submodule.directedProjectionGap_nonneg _ _
    · have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hbound := (Submodule.directedProjectionGap_le_iff
        (LinearMap.range PhiPost.toEuclideanLin) (LinearMap.range PhiPre.toEuclideanLin)
        (Submodule.directedProjectionGap_nonneg _ _)).1 le_rfl (PhiPost.toEuclideanLin v) ⟨v, rfl⟩
      rw [hproj_eq v, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
        hPhiPost.norm_toEuclideanLin, sq] at hbound
      exact le_of_mul_le_mul_right hbound hpos_v

/-- Exact principal-angle law `θ_plane(Φ_pre, Φ_post) = arcsin(χ_res(Φ_post, r̂))` for any
out-of-span truncated core update with `U ∈ O(r + 1)`. -/
theorem planeChangeAngle_outUpdatePhi_eq_arcsin_residualCapture {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ) :
    let rHat := unitResidualDir PhiPre qCorr
    let PhiPost := augmentedBasis PhiPre rHat * leftTruncCols U
    planeChangeAngle PhiPre PhiPost = Real.arcsin (residualCapture PhiPost rHat) := by
  intro rHat PhiPost
  have hAug : (augmentedBasis PhiPre rHat).IsOrthonormalCols :=
    isOrthonormalCols_augmentedBasis hPhiPre (transpose_mulVec_unitResidualDir hPhiPre qCorr)
      (dotProduct_unitResidualDir_self hpos)
  have hPhiPost : PhiPost.IsOrthonormalCols := hAug.mul (isOrthonormalCols_leftTruncCols hU)
  rw [planeChangeAngle_eq_arcsin_directedProjectionGap hPhiPre hPhiPost, ← subspaceMotionDiag_def,
    subspaceMotionDiag_outUpdatePhi_eq_residualCapture hPhiPre hpos hU]

end SubspacePerturbationLaw

/-! ### 3. Discarded Core Mode and Post-Update Correction Error -/

section DiscardedModeError

private lemma augmentedBasis_mulVec_snoc_eq {N r : ℕ}
    (PhiPre : Matrix (Fin N) (Fin r) ℝ) {qCorr : Fin N → ℝ}
    (hpos : 0 < orthoResidualNorm PhiPre qCorr) :
    augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) *ᵥ
        (Fin.snoc (projCoeff PhiPre qCorr) (orthoResidualNorm PhiPre qCorr) :
          Fin (r + 1) → ℝ) =
      qCorr := by
  conv_rhs => rw [← mulVec_projCoeff_add_smul_unitResidualDir PhiPre hpos]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augmentedBasis_apply_castSucc,
    augmentedBasis_apply_last, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm (orthoResidualNorm PhiPre qCorr)]

private lemma augmentedBasis_transpose_mulVec_self {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr) :
    (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr))ᵀ *ᵥ qCorr =
      (Fin.snoc (projCoeff PhiPre qCorr) (orthoResidualNorm PhiPre qCorr) :
        Fin (r + 1) → ℝ) := by
  let A := augmentedBasis PhiPre (unitResidualDir PhiPre qCorr)
  have hAug : A.IsOrthonormalCols :=
    isOrthonormalCols_augmentedBasis hPhiPre (transpose_mulVec_unitResidualDir hPhiPre qCorr)
      (dotProduct_unitResidualDir_self hpos)
  calc Aᵀ *ᵥ qCorr
      = Aᵀ *ᵥ (A *ᵥ (Fin.snoc (projCoeff PhiPre qCorr) (orthoResidualNorm PhiPre qCorr) :
          Fin (r + 1) → ℝ)) :=
        congrArg (Aᵀ *ᵥ ·) (augmentedBasis_mulVec_snoc_eq PhiPre hpos).symm
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hAug, Matrix.one_mulVec]

/-- Post-update orthogonal residual along the discarded `(r + 1)`-st orthogonal mode
`u_last = [Φ_pre | r̂] U(:, r)`: `orthoResidual Φ_post q_corr = (u_last ⬝ᵥ q_corr) • u_last`. -/
theorem orthoResidual_outUpdatePhi_eq_smul_lastCol {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ) :
    let rHat := unitResidualDir PhiPre qCorr
    let PhiPost := augmentedBasis PhiPre rHat * leftTruncCols U
    let uLast := augmentedBasis PhiPre rHat *ᵥ (fun i ↦ U i (Fin.last r))
    orthoResidual PhiPost qCorr = (uLast ⬝ᵥ qCorr) • uLast := by
  intro rHat PhiPost uLast
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU
  have hdecomp : PhiPost *ᵥ projCoeff PhiPost qCorr + (uLast ⬝ᵥ qCorr) • uLast = qCorr := by
    let Ψ := augmentedBasis PhiPre rHat * U
    have hΨ_col_cast : ∀ (i : Fin N) (j : Fin r), Ψ i j.castSucc = PhiPost i j := fun i j ↦ by
      simp [Ψ, PhiPost, Matrix.mul_apply]
    have hΨ_col_last : ∀ i : Fin N, Ψ i (Fin.last r) = uLast i := fun i ↦ by
      simp [Ψ, uLast, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hΨ_sum : Ψ *ᵥ (Ψᵀ *ᵥ qCorr) =
        PhiPost *ᵥ projCoeff PhiPost qCorr + (uLast ⬝ᵥ qCorr) • uLast := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, projCoeff_apply, hΨ_col_cast, hΨ_col_last]
      ring
    have hΨ_id : Ψ *ᵥ (Ψᵀ *ᵥ qCorr) = qCorr := by
      dsimp only [Ψ]
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        augmentedBasis_transpose_mulVec_self hPhiPre hpos, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one,
        augmentedBasis_mulVec_snoc_eq PhiPre hpos]
    exact hΨ_sum.symm.trans hΨ_id
  ext i
  have hi := congrFun hdecomp i
  simp only [orthoResidual_apply, Pi.add_apply, Pi.smul_apply] at hi ⊢
  linarith

/-- Exact post-update correction error from the `(r + 1)`-st column of `U ∈ O(r + 1)`:
`e_corr = |∑_{k < r} U(k, r) α_k + U(r, r) ρ|`. -/
theorem correctionError_outUpdatePhi_eq_abs_sum {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ) :
    correctionError
        (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols U) qCorr =
      |∑ k : Fin r, U k.castSucc (Fin.last r) * projCoeff PhiPre qCorr k +
        U (Fin.last r) (Fin.last r) * orthoResidualNorm PhiPre qCorr| := by
  set rHat := unitResidualDir PhiPre qCorr
  set uCol : Fin (r + 1) → ℝ := fun i ↦ U i (Fin.last r)
  set uLast : Fin N → ℝ := augmentedBasis PhiPre rHat *ᵥ uCol
  have hAug : (augmentedBasis PhiPre rHat).IsOrthonormalCols :=
    isOrthonormalCols_augmentedBasis hPhiPre (transpose_mulVec_unitResidualDir hPhiPre qCorr)
      (dotProduct_unitResidualDir_self hpos)
  have huCol_unit : uCol ⬝ᵥ uCol = 1 := by
    have hcol := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU) (Fin.last r))
      (Fin.last r)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct]
      using hcol
  have huLast_unit : uLast ⬝ᵥ uLast = 1 := by
    dsimp only [uLast]
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp hAug, Matrix.one_mulVec, huCol_unit]
  have hdot : uLast ⬝ᵥ qCorr =
      ∑ k : Fin r, U k.castSucc (Fin.last r) * projCoeff PhiPre qCorr k +
        U (Fin.last r) (Fin.last r) * orthoResidualNorm PhiPre qCorr := by
    calc uLast ⬝ᵥ qCorr
        = uCol ⬝ᵥ ((augmentedBasis PhiPre rHat)ᵀ *ᵥ qCorr) := by
            dsimp only [uLast]
            rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      _ = uCol ⬝ᵥ (Fin.snoc (projCoeff PhiPre qCorr) (orthoResidualNorm PhiPre qCorr) :
            Fin (r + 1) → ℝ) := by
            rw [augmentedBasis_transpose_mulVec_self hPhiPre hpos]
      _ = ∑ k : Fin r, U k.castSucc (Fin.last r) * projCoeff PhiPre qCorr k +
            U (Fin.last r) (Fin.last r) * orthoResidualNorm PhiPre qCorr := by
            simp [dotProduct, Fin.sum_univ_castSucc, uCol]
  rw [correctionError_def, orthoResidualNorm_def,
    orthoResidual_outUpdatePhi_eq_smul_lastCol hPhiPre hpos hU]
  change Real.sqrt (((uLast ⬝ᵥ qCorr) • uLast) ⬝ᵥ ((uLast ⬝ᵥ qCorr) • uLast)) = _
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, huLast_unit, mul_one, ← sq,
    Real.sqrt_sq_eq_abs, hdot]

/-- Exact discarded-singular-value formula for the post-update correction error of any full SVD
`D` of the core matrix `K`: `e_corr = σ_{r+1}(K) * |V_K(r, r)|`. -/
theorem correctionError_fullSVD_eq_last_singularValue_mul_abs {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} (hPhiPre : PhiPre.IsOrthonormalCols)
    (σPre : Fin r → ℝ) (γOut : ℝ) {qCorr : Fin N → ℝ}
    (hpos : 0 < orthoResidualNorm PhiPre qCorr)
    {D : Matrix.FullSVD (r + 1) (r + 1)}
    (hD : D.IsFullSVD (isvdCoreMatrix σPre γOut (projCoeff PhiPre qCorr)
      (orthoResidualNorm PhiPre qCorr))) :
    correctionError
        (augmentedBasis PhiPre (unitResidualDir PhiPre qCorr) * leftTruncCols D.U) qCorr =
      D.s ⟨r, Nat.lt_min.2 ⟨Nat.lt_succ_self r, Nat.lt_succ_self r⟩⟩ *
        |D.V (Fin.last r) (Fin.last r)| := by
  let K := isvdCoreMatrix σPre γOut (projCoeff PhiPre qCorr) (orthoResidualNorm PhiPre qCorr)
  rcases (D.isFullSVD_iff K).mp hD with ⟨hU, _, hs_nonneg, _, hK_eq⟩
  have hUU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
  rw [correctionError_outUpdatePhi_eq_abs_sum hPhiPre hpos hU]
  have hUtK : (D.Uᵀ * K) (Fin.last r) (Fin.last r) =
      ∑ k : Fin r, D.U k.castSucc (Fin.last r) * projCoeff PhiPre qCorr k +
        D.U (Fin.last r) (Fin.last r) * orthoResidualNorm PhiPre qCorr := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [K]
  have hSVt : (D.Uᵀ * K) (Fin.last r) (Fin.last r) =
      D.s ⟨r, Nat.lt_min.2 ⟨Nat.lt_succ_self r, Nat.lt_succ_self r⟩⟩ *
        D.V (Fin.last r) (Fin.last r) := by
    have hmul : D.Uᵀ * K = D.sigmaMatrix * D.Vᵀ := by
      rw [hK_eq, Matrix.FullSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU,
        Matrix.one_mul]
    rw [hmul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last r)]
    · simp [Matrix.FullSVD.sigmaMatrix_apply]
    · intro j _ hj
      have hne : r ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hUtK, hSVt, abs_mul, abs_of_nonneg (hs_nonneg _)]

/-- Complete core-matrix diagnostic characterization for any valid `IsOutOfSpanISVDUpdate`. -/
theorem IsOutOfSpanISVDUpdate.coreMatrix_diagnostics {N r : ℕ}
    {PhiPre : Matrix (Fin N) (Fin r) ℝ} {σPre : Fin r → ℝ} {qCorr : Fin N → ℝ} {γOut : ℝ}
    {PhiPost : Matrix (Fin N) (Fin r) ℝ} {σPost : Fin r → ℝ}
    (hPhiPre : PhiPre.IsOrthonormalCols)
    (hUpd : IsOutOfSpanISVDUpdate PhiPre σPre qCorr γOut PhiPost σPost) :
    let rHat := unitResidualDir PhiPre qCorr
    ∃ D : Matrix.FullSVD (r + 1) (r + 1),
      D.IsFullSVD (isvdCoreMatrix σPre γOut (projCoeff PhiPre qCorr)
        (orthoResidualNorm PhiPre qCorr)) ∧
      PhiPreᵀ * PhiPost = D.U.submatrix Fin.castSucc Fin.castSucc ∧
      (∀ j : Fin r, slotAngle PhiPre PhiPost j = Real.arccos |D.U j.castSucc j.castSucc|) ∧
      PhiPostᵀ *ᵥ rHat = (fun j : Fin r ↦ D.U (Fin.last r) j.castSucc) ∧
      residualCapture PhiPost rHat = Real.sqrt (1 - D.U (Fin.last r) (Fin.last r) ^ 2) ∧
      subspaceMotionDiag PhiPre PhiPost = residualCapture PhiPost rHat ∧
      planeChangeAngle PhiPre PhiPost = Real.arcsin (residualCapture PhiPost rHat) ∧
      correctionError PhiPost qCorr =
        D.s ⟨r, Nat.lt_min.2 ⟨Nat.lt_succ_self r, Nat.lt_succ_self r⟩⟩ *
          |D.V (Fin.last r) (Fin.last r)| := by
  intro rHat
  rcases (isOutOfSpanISVDUpdate_def _ _ _ _ _ _).mp hUpd with ⟨hpos, D, hD, rfl, _⟩
  have hU : D.U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ :=
    ((D.isFullSVD_iff _).mp hD).1
  exact ⟨D, hD,
    transpose_mul_outUpdatePhi_eq_submatrix hPhiPre qCorr D.U,
    slotAngle_outUpdatePhi_eq hPhiPre qCorr D.U,
    transpose_outUpdatePhi_mulVec_unitResidualDir hPhiPre hpos D.U,
    residualCapture_outUpdatePhi_eq_sqrt_one_sub_last_sq hPhiPre hpos hU,
    subspaceMotionDiag_outUpdatePhi_eq_residualCapture hPhiPre hpos hU,
    planeChangeAngle_outUpdatePhi_eq_arcsin_residualCapture hPhiPre hpos hU,
    correctionError_fullSVD_eq_last_singularValue_mul_abs hPhiPre σPre γOut hpos hD⟩

end DiscardedModeError

/-! ### 4. Preconditioned vs Baseline Truncated-iSVD Absorption (`3 × 2` Witness) -/

section PreconditionedAbsorptionWitness

/-- Right-multiplying a basis by an orthogonal rotation `U ∈ O(r)` leaves the normalized
out-of-span residual direction `unitResidualDir` invariant. -/
theorem unitResidualDir_mul_orthogonal {N r : ℕ} (PhiPre : Matrix (Fin N) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (qCorr : Fin N → ℝ) :
    unitResidualDir (PhiPre * U) qCorr = unitResidualDir PhiPre qCorr := by
  rw [unitResidualDir_def, unitResidualDir_def,
    orthoResidualNorm_mul_orthogonal PhiPre hU qCorr,
    orthoResidual_mul_orthogonal PhiPre hU qCorr]

private lemma eigenvalues₀_congr_eq {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma eigenvalues₀_diagonal_antitone {r : ℕ} {d : Fin r → ℝ} (hd : Antitone d)
    (hD : (Matrix.diagonal d).IsHermitian) (k : Fin (Fintype.card (Fin r))) :
    hD.eigenvalues₀ k = d (Fin.cast (Fintype.card_fin r) k) := by
  have hmono : Monotone (fun i ↦ -d i) := fun i j hij ↦ neg_le_neg (hd hij)
  have hneg_eq : -Matrix.diagonal d = Matrix.diagonal fun i : Fin r ↦ (-d i : ℝ) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hNegD : (Matrix.diagonal fun i : Fin r ↦ (-d i : ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have h1 := hD.eigenvaluesInc_neg k
  rw [hD.eigenvaluesInc_rev_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvaluesInc_congr hneg_eq hD.neg hNegD,
    hNegD.eigenvaluesInc_diagonal hmono k] at h1
  linarith

private lemma weakestModeEnergy_eq_of_diagonal_finTwo {N : ℕ}
    (PhiPre : Matrix (Fin N) (Fin 2) ℝ) (σPre : Fin 2 → ℝ) (γOut : ℝ) (qCorr : Fin N → ℝ)
    {d₀ d₁ : ℝ} (hd : d₁ ≤ d₀)
    (hdiag : corrCompMatrix PhiPre σPre γOut qCorr = Matrix.diagonal ![d₀, d₁]) :
    weakestModeEnergy PhiPre σPre γOut qCorr = d₁ := by
  rw [weakestModeEnergy_of_pos (by decide : 0 < 2)]
  have hanti : Antitone (![d₀, d₁] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hd
    · exact absurd hij (by decide)
    · exact le_rfl
  rw [eigenvalues₀_congr_eq hdiag (isHermitian_corrCompMatrix PhiPre σPre γOut qCorr)
      (Matrix.isHermitian_diagonal ![d₀, d₁]),
    eigenvalues₀_diagonal_antitone hanti (Matrix.isHermitian_diagonal ![d₀, d₁])]
  simp

private def decoupledCovMat (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![a, 0, c], ![0, b, 0], ![c, 0, 1]]

private lemma isvdCoreCov_finTwo_decoupled (σ : Fin 2 → ℝ) (α₀ : ℝ) :
    isvdCoreCov σ 1 ![α₀, 0] 1 = decoupledCovMat (σ 0 ^ 2 + α₀ ^ 2) (σ 1 ^ 2) α₀ := by
  rw [← isvdCoreCov_eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_two]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Matrix.transpose_apply, isvdCoreMatrix_apply_last_castSucc,
        isvdCoreMatrix_apply_last_last]
      simp [decoupledCovMat]
    | cast b =>
      simp only [Matrix.transpose_apply, isvdCoreMatrix_apply_last_castSucc,
        isvdCoreMatrix_apply_last_last, isvdCoreMatrix_apply_castSucc_last]
      fin_cases b <;> simp [decoupledCovMat]
  | cast a =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Matrix.transpose_apply, isvdCoreMatrix_apply_last_castSucc,
        isvdCoreMatrix_apply_last_last, isvdCoreMatrix_apply_castSucc_last]
      fin_cases a <;> simp [decoupledCovMat]
    | cast b =>
      simp only [Matrix.transpose_apply, isvdCoreMatrix_apply_castSucc_castSucc,
        isvdCoreMatrix_apply_castSucc_last]
      fin_cases a <;> fin_cases b <;> simp [sq, decoupledCovMat]

private lemma witness_inSpan_params :
    let σ₀ : Fin 2 → ℝ := ![3, 2]
    let γIn : ℝ := 1 / 10
    let a : Fin 2 → ℝ := ![3, 0]
    let U := inSpanUpdateU σ₀ γIn a
    let σIn := inSpanUpdateSigma σ₀ γIn a
    σIn 0 ^ 2 = 909 / 100 ∧ σIn 1 ^ 2 = 1 / 25 ∧ U 0 1 = 0 ∧ U 1 0 = 0 ∧ U 0 0 ^ 2 = 1 := by
  intro σ₀ γIn a U σIn
  have hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := inSpanUpdateU_mem_orthogonalGroup σ₀ γIn a
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
  have hCov : U * Matrix.diagonal (fun i ↦ σIn i ^ 2) * Uᵀ =
      Matrix.diagonal ![909 / 100, 1 / 25] := by
    have h1 := inSpanUpdateU_cov_eq σ₀ γIn a
    rw [reducedCovariance_def] at h1
    refine h1.trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inSpanReducedCov_apply, σ₀, γIn, a] <;> norm_num
  have hcomm : U * Matrix.diagonal (fun i ↦ σIn i ^ 2) =
      Matrix.diagonal ![909 / 100, 1 / 25] * U := by
    calc U * Matrix.diagonal (fun i ↦ σIn i ^ 2)
        = (U * Matrix.diagonal (fun i ↦ σIn i ^ 2) * Uᵀ) * U := by
            rw [Matrix.mul_assoc (U * _), hUtU, Matrix.mul_one]
      _ = Matrix.diagonal ![909 / 100, 1 / 25] * U := by rw [hCov]
  have hentry :
      ∀ i j : Fin 2, U i j * (σIn j ^ 2 - (![909 / 100, 1 / 25] : Fin 2 → ℝ) i) = 0 := by
    intro i j
    have hij := congrFun (congrFun hcomm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    linarith
  have hcol0 : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hUtU 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00
  have htr : σIn 0 ^ 2 + σIn 1 ^ 2 = 909 / 100 + 1 / 25 := by
    have ht := congrArg Matrix.trace hCov
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul] at ht
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have hord : σIn 1 ^ 2 ≤ σIn 0 ^ 2 :=
    pow_le_pow_left₀ (inSpanUpdateSigma_nonneg σ₀ γIn a 1)
      (inSpanUpdateSigma_antitone σ₀ γIn a (by decide : (0 : Fin 2) ≤ 1)) 2
  have hs0_cases : σIn 0 ^ 2 = 909 / 100 ∨ σIn 0 ^ 2 = 1 / 25 := by
    by_cases h00 : U 0 0 = 0
    · have h10 : U 1 0 ≠ 0 := fun h ↦ by nlinarith
      right
      have e := hentry 1 0
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_zero] at e
      have e' := e.resolve_left h10
      linarith
    · left
      have e := hentry 0 0
      simp only [Matrix.cons_val_zero, mul_eq_zero] at e
      have e' := e.resolve_left h00
      linarith
  have hs0 : σIn 0 ^ 2 = 909 / 100 := by
    rcases hs0_cases with h | h
    · exact h
    · exfalso; linarith
  have hs1 : σIn 1 ^ 2 = 1 / 25 := by linarith
  have hu10 : U 1 0 = 0 := by
    have e := hentry 1 0
    rw [hs0] at e
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e
    linarith
  have hu01 : U 0 1 = 0 := by
    have e := hentry 0 1
    rw [hs1] at e
    simp only [Matrix.cons_val_zero] at e
    linarith
  exact ⟨hs0, hs1, hu01, hu10, by nlinarith⟩

private lemma fullSVD_cov_mul_U {r : ℕ} {σ : Fin r → ℝ} {γ : ℝ} {w : Fin r → ℝ} {ρ : ℝ}
    {D : Matrix.FullSVD (r + 1) (r + 1)} (hD : D.IsFullSVD (isvdCoreMatrix σ γ w ρ)) :
    isvdCoreCov σ γ w ρ * D.U =
      D.U * Matrix.diagonal (fun i : Fin (r + 1) ↦
        D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2) := by
  have hU : D.U ∈ Matrix.orthogonalGroup (Fin (r + 1)) ℝ := ((D.isFullSVD_iff _).mp hD).1
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
  rw [isvdCoreCov_eq_svd hD, Matrix.mul_assoc, hUtU, Matrix.mul_one]

private lemma fullSVD_finTwo_decoupled_col2_eqs (σ : Fin 2 → ℝ) (α₀ : ℝ) :
    let D := Matrix.canonicalFullSVD (isvdCoreMatrix σ 1 ![α₀, 0] 1)
    let μ₂ := D.s ⟨2, by decide⟩ ^ 2
    (σ 0 ^ 2 + α₀ ^ 2) * D.U 0 2 + α₀ * D.U 2 2 = μ₂ * D.U 0 2 ∧
      σ 1 ^ 2 * D.U 1 2 = μ₂ * D.U 1 2 ∧
      α₀ * D.U 0 2 + D.U 2 2 = μ₂ * D.U 2 2 := by
  intro D μ₂
  let M : Matrix (Fin 3) (Fin 3) ℝ := decoupledCovMat (σ 0 ^ 2 + α₀ ^ 2) (σ 1 ^ 2) α₀
  have hD : D.IsFullSVD (isvdCoreMatrix σ 1 ![α₀, 0] 1) := Matrix.isFullSVD_canonicalFullSVD _
  have heig : M * D.U = D.U * Matrix.diagonal (fun i : Fin 3 ↦ D.s ⟨i.1,
      Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2) := by
    rw [show M = isvdCoreCov σ 1 ![α₀, 0] 1 from (isvdCoreCov_finTwo_decoupled σ α₀).symm]
    exact fullSVD_cov_mul_U hD
  refine ⟨?_, ?_, ?_⟩
  · have h02 := congrFun (congrFun heig 0) 2
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three] at h02
    have hm : M 0 0 = σ 0 ^ 2 + α₀ ^ 2 ∧ M 0 1 = 0 ∧ M 0 2 = α₀ := ⟨rfl, rfl, rfl⟩
    rw [hm.1, hm.2.1, hm.2.2] at h02; change _ = D.U 0 2 * μ₂ at h02; linarith
  · have h12 := congrFun (congrFun heig 1) 2
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three] at h12
    have hm : M 1 0 = 0 ∧ M 1 1 = σ 1 ^ 2 ∧ M 1 2 = 0 := ⟨rfl, rfl, rfl⟩
    rw [hm.1, hm.2.1, hm.2.2] at h12; change _ = D.U 1 2 * μ₂ at h12; linarith
  · have h22 := congrFun (congrFun heig 2) 2
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three] at h22
    have hm : M 2 0 = α₀ ∧ M 2 1 = 0 ∧ M 2 2 = 1 := ⟨rfl, rfl, rfl⟩
    rw [hm.1, hm.2.1, hm.2.2] at h22; change _ = D.U 2 2 * μ₂ at h22; linarith

private lemma witness_baseline_core_bounds :
    let DOut := Matrix.canonicalFullSVD (isvdCoreMatrix (![3, 2] : Fin 2 → ℝ) 1 ![2, 0] 1)
    let μ₂ := DOut.s ⟨2, by decide⟩ ^ 2
    0 < μ₂ ∧ 36 / 37 ≤ DOut.U 2 2 ^ 2 ∧ 2 * DOut.U 0 2 + DOut.U 2 2 = μ₂ * DOut.U 2 2 := by
  intro DOut μ₂
  let M : Matrix (Fin 3) (Fin 3) ℝ := decoupledCovMat 13 4 2
  have hC : isvdCoreCov (![3, 2] : Fin 2 → ℝ) 1 ![2, 0] 1 = M := by
    rw [isvdCoreCov_finTwo_decoupled]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, decoupledCovMat] <;> norm_num
  have hD : DOut.IsFullSVD (isvdCoreMatrix (![3, 2] : Fin 2 → ℝ) 1 ![2, 0] 1) :=
    Matrix.isFullSVD_canonicalFullSVD _
  rcases (DOut.isFullSVD_iff _).mp hD with ⟨hU, _, hs_nonneg, hs_anti, _⟩
  have hUtU : DOut.Uᵀ * DOut.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
  let d : Fin 3 → ℝ := fun i ↦ DOut.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2
  have hd_ord1 : d 2 ≤ d 1 :=
    pow_le_pow_left₀ (hs_nonneg _) (hs_anti (by decide : (⟨1, _⟩ : Fin 3) ≤ ⟨2, _⟩)) 2
  have hd_ord0 : d 1 ≤ d 0 :=
    pow_le_pow_left₀ (hs_nonneg _) (hs_anti (by decide : (⟨0, _⟩ : Fin 3) ≤ ⟨1, _⟩)) 2
  have hsvd : M = DOut.U * Matrix.diagonal d * DOut.Uᵀ := hC.symm.trans (isvdCoreCov_eq_svd hD)
  have hdetM : M.det = 36 := by rw [Matrix.det_fin_three]; norm_num [M, decoupledCovMat]
  have hdetU : DOut.U.det ^ 2 = 1 := by
    have h1 : (DOut.Uᵀ * DOut.U).det = 1 := by rw [hUtU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1; exact h1
  have hprod : d 0 * d 1 * d 2 = 36 := by
    have hc := congrArg Matrix.det hsvd
    rw [hdetM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_three] at hc
    linear_combination -hc - (d 0 * d 1 * d 2) * hdetU
  have hμ₂_pos : 0 < μ₂ := by
    rcases eq_or_lt_of_le (sq_nonneg (DOut.s ⟨2, by decide⟩)) with hzero | hpos
    · exfalso; change 0 = d 2 at hzero; rw [← hzero, mul_zero] at hprod; norm_num at hprod
    · exact hpos
  have hμ₂_le : μ₂ ≤ 25 / 37 := by
    let w : Fin 3 → ℝ := ![-1, 0, 6]
    let z : Fin 3 → ℝ := DOut.Uᵀ *ᵥ w
    have hz_norm : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 37 := by
      have hz : z ⬝ᵥ z = w ⬝ᵥ w := by
        dsimp only [z]
        rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp hU, Matrix.one_mulVec]
      simp only [dotProduct, Fin.sum_univ_three, ← sq] at hz; norm_num [w] at hz; exact hz
    have hwMw : w ⬝ᵥ (M *ᵥ w) = 25 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num [w, M, decoupledCovMat]
    have hquad : w ⬝ᵥ (M *ᵥ w) = d 0 * z 0 ^ 2 + d 1 * z 1 ^ 2 + d 2 * z 2 ^ 2 := by
      have hm : M *ᵥ w = DOut.U *ᵥ (Matrix.diagonal d *ᵥ z) := by
        dsimp only [z]
        rw [hsvd, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hm, ← Matrix.dotProduct_transpose_mulVec]
      change (Matrix.diagonal d *ᵥ z) ⬝ᵥ z = _
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
    rw [hwMw] at hquad; change d 2 ≤ 25 / 37
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  obtain ⟨hrow0, hrow1, hrow2⟩ := fullSVD_finTwo_decoupled_col2_eqs (![3, 2] : Fin 2 → ℝ) 2
  norm_num at hrow0 hrow1
  have hu12 : DOut.U 1 2 = 0 := by
    rcases hrow1 with h4 | h0
    · exfalso; change 4 = μ₂ at h4; linarith
    · exact h0
  have hcol2_unit : DOut.U 0 2 ^ 2 + DOut.U 1 2 ^ 2 + DOut.U 2 2 ^ 2 = 1 := by
    have h22 := congrFun (congrFun hUtU 2) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h22
  have hsq_rel : (13 - μ₂) ^ 2 * DOut.U 0 2 ^ 2 = 4 * DOut.U 2 2 ^ 2 := by
    have hlin : (13 - μ₂) * DOut.U 0 2 = -2 * DOut.U 2 2 := by linarith
    linear_combination ((13 - μ₂) * DOut.U 0 2 - 2 * DOut.U 2 2) * hlin
  have hu02_le : 36 * DOut.U 0 2 ^ 2 ≤ DOut.U 2 2 ^ 2 := by
    have h12_lt : 144 ≤ (13 - μ₂) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (DOut.U 0 2)]
  exact ⟨hμ₂_pos, by nlinarith, hrow2⟩

private lemma witness_preconditioned_core_zero :
    let σ₀ : Fin 2 → ℝ := ![3, 2]
    let γIn : ℝ := 1 / 10
    let a : Fin 2 → ℝ := ![3, 0]
    let σIn := inSpanUpdateSigma σ₀ γIn a
    let UIn := inSpanUpdateU σ₀ γIn a
    let DIn := Matrix.canonicalFullSVD (isvdCoreMatrix σIn 1 ![2 * UIn 0 0, 0] 1)
    DIn.U 0 2 = 0 ∧ DIn.U 2 2 = 0 := by
  intro σ₀ γIn a σIn UIn DIn
  obtain ⟨hs0, hs1, _, _, hu00_sq⟩ := witness_inSpan_params
  let α₀ : ℝ := 2 * UIn 0 0
  have hα0_sq : α₀ ^ 2 = 4 := by dsimp only [α₀]; nlinarith
  have hD : DIn.IsFullSVD (isvdCoreMatrix σIn 1 ![α₀, 0] 1) := Matrix.isFullSVD_canonicalFullSVD _
  rcases (DIn.isFullSVD_iff _).mp hD with ⟨hU, _, hs_nonneg, hs_anti, _⟩
  let d : Fin 3 → ℝ := fun i ↦ DIn.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ ^ 2
  have hd_ord1 : d 2 ≤ d 1 :=
    pow_le_pow_left₀ (hs_nonneg _) (hs_anti (by decide : (⟨1, _⟩ : Fin 3) ≤ ⟨2, _⟩)) 2
  have hd_ord0 : d 1 ≤ d 0 :=
    pow_le_pow_left₀ (hs_nonneg _) (hs_anti (by decide : (⟨0, _⟩ : Fin 3) ≤ ⟨1, _⟩)) 2
  have hd2_le : d 2 ≤ 1 / 25 := by
    have hrow1_unit : DIn.U 1 0 ^ 2 + DIn.U 1 1 ^ 2 + DIn.U 1 2 ^ 2 = 1 := by
      have h11 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hU) 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h11
    have hc11 := congrFun (congrFun ((isvdCoreCov_finTwo_decoupled σIn α₀).symm.trans
      (isvdCoreCov_eq_svd hD)) 1) 1
    have hm11 : decoupledCovMat (σIn 0 ^ 2 + α₀ ^ 2) (σIn 1 ^ 2) α₀ 1 1 = σIn 1 ^ 2 := rfl
    rw [hm11, hs1, Matrix.mul_apply, Fin.sum_univ_three] at hc11
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at hc11
    change (1 / 25 : ℝ) =
      DIn.U 1 0 * d 0 * DIn.U 1 0 + DIn.U 1 1 * d 1 * DIn.U 1 1 +
        DIn.U 1 2 * d 2 * DIn.U 1 2 at hc11
    nlinarith [sq_nonneg (DIn.U 1 0), sq_nonneg (DIn.U 1 1), sq_nonneg (DIn.U 1 2)]
  have hd2_nonneg : 0 ≤ d 2 := sq_nonneg _
  obtain ⟨h0, _, h2⟩ := fullSVD_finTwo_decoupled_col2_eqs σIn α₀
  have hrow0 : (1309 / 100 - d 2) * DIn.U 0 2 + α₀ * DIn.U 2 2 = 0 := by
    have hs0' : σIn 0 ^ 2 = 909 / 100 := hs0
    change (σIn 0 ^ 2 + α₀ ^ 2) * DIn.U 0 2 + α₀ * DIn.U 2 2 = d 2 * DIn.U 0 2 at h0
    rw [hs0', hα0_sq] at h0; linarith
  have hrow2 : α₀ * DIn.U 0 2 + (1 - d 2) * DIn.U 2 2 = 0 := by
    change α₀ * DIn.U 0 2 + DIn.U 2 2 = d 2 * DIn.U 2 2 at h2; linarith
  have hquad_pos : 0 < (1309 / 100 - d 2) * (1 - d 2) - 4 := by nlinarith
  have hkill0 : ((1309 / 100 - d 2) * (1 - d 2) - 4) * DIn.U 0 2 = 0 := by
    linear_combination (1 - d 2) * hrow0 - α₀ * hrow2 + DIn.U 0 2 * hα0_sq
  have hkill2 : ((1309 / 100 - d 2) * (1 - d 2) - 4) * DIn.U 2 2 = 0 := by
    linear_combination (1309 / 100 - d 2) * hrow2 - α₀ * hrow0 + DIn.U 2 2 * hα0_sq
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete non-axis-aligned `3 × 2` comparison theorem on the actual truncated-iSVD updates:
starting from `(witnessPhi0, ![3, 2])`, an in-span update with `γ_in = 1 / 10` and `a = ![3, 0]`
preserves the column space while flipping `rankCompetitionRatio` from `< 1` (`1 / 4`) to `> 1`
(`25`) for the same out-of-span correction `q_corr = witnessPhi0 *ᵥ ![2, 0] + ![0, 0, 1]`,
strictly increasing `residualCapture`, `planeChangeAngle`, and `retainedAlignment` while strictly
reducing `correctionError` to `0`. -/
theorem witnessPhi0_preconditioned_isvd_absorption :
    let σ₀ : Fin 2 → ℝ := ![3, 2]
    let γIn : ℝ := 1 / 10
    let a : Fin 2 → ℝ := ![3, 0]
    let qCorr : Fin 3 → ℝ := witnessPhi0 *ᵥ ![2, 0] + ![0, 0, 1]
    let PhiIn := inSpanUpdatePhi witnessPhi0 σ₀ γIn a
    let σIn := inSpanUpdateSigma σ₀ γIn a
    let PhiOutPost := isvdOutUpdatePhi witnessPhi0 σ₀ qCorr 1
    let PhiInPost := isvdOutUpdatePhi PhiIn σIn qCorr 1
    let rHat := unitResidualDir witnessPhi0 qCorr
    witnessPhi0.IsOrthonormalCols ∧
      witnessPhi0 0 1 ≠ 0 ∧
      IsOutOfSpanSnapshot witnessPhi0 qCorr ∧
      (rankCompetitionRatio witnessPhi0 σ₀ 1 qCorr < 1 ∧
        1 < rankCompetitionRatio PhiIn σIn 1 qCorr) ∧
      residualCapture PhiOutPost rHat < residualCapture PhiInPost rHat ∧
      planeChangeAngle witnessPhi0 PhiOutPost < planeChangeAngle PhiIn PhiInPost ∧
      retainedAlignment PhiOutPost rHat < retainedAlignment PhiInPost rHat ∧
      correctionError PhiInPost qCorr < correctionError PhiOutPost qCorr := by
  intro σ₀ γIn a qCorr PhiIn σIn PhiOutPost PhiInPost rHat
  have hPhi₀ : witnessPhi0.IsOrthonormalCols := isOrthonormalCols_witnessPhi0
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  have he₂_ortho : witnessPhi0ᵀ *ᵥ e₂ = 0 := by
    ext j; fin_cases j <;>
      simp [e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessPhi0_def]
  have hproj₀ : projCoeff witnessPhi0 qCorr = ![2, 0] := by
    rw [projCoeff_def, Matrix.mulVec_add, ← projCoeff_def, projCoeff_mulVec hPhi₀, he₂_ortho,
      add_zero]
  have hres₀ : orthoResidual witnessPhi0 qCorr = e₂ := by
    rw [orthoResidual_def, hproj₀]; dsimp only [qCorr]; abel
  have hρ₀ : orthoResidualNorm witnessPhi0 qCorr = 1 := by
    rw [orthoResidualNorm_def, hres₀]; simp [e₂, dotProduct, Fin.sum_univ_three]
  have hpos₀ : 0 < orthoResidualNorm witnessPhi0 qCorr := by rw [hρ₀]; norm_num
  have hOut : IsOutOfSpanSnapshot witnessPhi0 qCorr :=
    (isOutOfSpanSnapshot_iff witnessPhi0 qCorr).mpr hpos₀
  let UIn := inSpanUpdateU σ₀ γIn a
  have hUIn : UIn ∈ Matrix.orthogonalGroup (Fin 2) ℝ := inSpanUpdateU_mem_orthogonalGroup σ₀ γIn a
  have hPhiIn : PhiIn.IsOrthonormalCols := isOrthonormalCols_inSpanUpdatePhi hPhi₀ σ₀ γIn a
  have hρIn : orthoResidualNorm PhiIn qCorr = 1 := by
    dsimp only [PhiIn]
    rw [inSpanUpdatePhi_def, orthoResidualNorm_mul_orthogonal witnessPhi0 hUIn qCorr, hρ₀]
  have hposIn : 0 < orthoResidualNorm PhiIn qCorr := by rw [hρIn]; norm_num
  have hrHatIn : unitResidualDir PhiIn qCorr = rHat := by
    dsimp only [PhiIn]; rw [inSpanUpdatePhi_def]
    exact unitResidualDir_mul_orthogonal witnessPhi0 hUIn qCorr
  obtain ⟨hsIn0, hsIn1, hUIn01, _, hUIn00_sq⟩ := witness_inSpan_params
  have hprojIn : projCoeff PhiIn qCorr = ![2 * UIn 0 0, 0] := by
    have htr : projCoeff PhiIn qCorr = UInᵀ *ᵥ projCoeff witnessPhi0 qCorr := by
      dsimp only [PhiIn, UIn]
      rw [inSpanUpdatePhi_def, projCoeff_def, projCoeff_def, Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec]
    rw [htr, hproj₀]
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases j
    · change UIn 0 0 * 2 + UIn 1 0 * 0 = 2 * UIn 0 0
      ring
    · change UIn 0 1 * 2 + UIn 1 1 * 0 = 0
      linarith [hUIn01]
  have hWeakOut : weakestModeEnergy witnessPhi0 σ₀ 1 qCorr = 4 := by
    refine weakestModeEnergy_eq_of_diagonal_finTwo witnessPhi0 σ₀ 1 qCorr (d₀ := 13)
      (by norm_num) ?_
    ext i j; rw [corrCompMatrix_apply, hproj₀]; fin_cases i <;> fin_cases j <;> norm_num [σ₀]
  have hWeakIn : weakestModeEnergy PhiIn σIn 1 qCorr = 1 / 25 := by
    refine weakestModeEnergy_eq_of_diagonal_finTwo PhiIn σIn 1 qCorr (d₀ := 1309 / 100)
      (by norm_num) ?_
    ext i j; rw [corrCompMatrix_apply, hprojIn]
    fin_cases i <;> fin_cases j
    · change (1 : ℝ) ^ 2 * σIn 0 ^ 2 + (2 * UIn 0 0) * (2 * UIn 0 0) = 1309 / 100
      nlinarith
    · simp
    · simp
    · change (1 : ℝ) ^ 2 * σIn 1 ^ 2 + 0 * 0 = 1 / 25
      linarith [hsIn1]
  have hRatio : rankCompetitionRatio witnessPhi0 σ₀ 1 qCorr < 1 ∧
      1 < rankCompetitionRatio PhiIn σIn 1 qCorr := by
    rw [rankCompetitionRatio_def, rankCompetitionRatio_def, hρ₀, hρIn, hWeakOut, hWeakIn]
    norm_num
  let DOut := Matrix.canonicalFullSVD (isvdCoreMatrix σ₀ 1 ![2, 0] 1)
  let DIn := Matrix.canonicalFullSVD (isvdCoreMatrix σIn 1 ![2 * UIn 0 0, 0] 1)
  have hUDOut : DOut.U ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    ((DOut.isFullSVD_iff _).mp (Matrix.isFullSVD_canonicalFullSVD _)).1
  have hUDIn : DIn.U ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    ((DIn.isFullSVD_iff _).mp (Matrix.isFullSVD_canonicalFullSVD _)).1
  have hOutEq : PhiOutPost = augmentedBasis witnessPhi0 rHat * leftTruncCols DOut.U := by
    dsimp only [PhiOutPost, rHat, DOut]; rw [isvdOutUpdatePhi_def, hproj₀, hρ₀]
  have hInEq :
      PhiInPost = augmentedBasis PhiIn (unitResidualDir PhiIn qCorr) * leftTruncCols DIn.U := by
    dsimp only [PhiInPost, DIn]; rw [isvdOutUpdatePhi_def, hprojIn, hρIn]
  obtain ⟨hμ₂_pos, hUOut22_ge, hrow2_out⟩ := witness_baseline_core_bounds
  obtain ⟨hUIn02_core, hUIn22_core⟩ := witness_preconditioned_core_zero
  have hχOut_lt_half : residualCapture PhiOutPost rHat < 1 / 2 := by
    rw [hOutEq, residualCapture_outUpdatePhi_eq_sqrt_one_sub_last_sq hPhi₀ hpos₀ hUDOut]
    have hle : 1 - DOut.U (Fin.last 2) (Fin.last 2) ^ 2 ≤ 1 / 37 := by
      change 1 - DOut.U 2 2 ^ 2 ≤ 1 / 37; linarith
    calc Real.sqrt (1 - DOut.U (Fin.last 2) (Fin.last 2) ^ 2)
        ≤ Real.sqrt (1 / 37) := Real.sqrt_le_sqrt hle
      _ < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hχIn_eq_one : residualCapture PhiInPost rHat = 1 := by
    rw [← hrHatIn, hInEq,
      residualCapture_outUpdatePhi_eq_sqrt_one_sub_last_sq hPhiIn hposIn hUDIn]
    change Real.sqrt (1 - DIn.U 2 2 ^ 2) = 1
    rw [hUIn22_core]; norm_num
  have hθ_lt : planeChangeAngle witnessPhi0 PhiOutPost < planeChangeAngle PhiIn PhiInPost := by
    have h1 := planeChangeAngle_outUpdatePhi_eq_arcsin_residualCapture hPhi₀ hpos₀ hUDOut
    have h2 := planeChangeAngle_outUpdatePhi_eq_arcsin_residualCapture hPhiIn hposIn hUDIn
    dsimp only at h1 h2
    rw [hOutEq, h1, ← hOutEq, hInEq, h2, ← hInEq, hrHatIn, hχIn_eq_one]
    exact Real.arcsin_lt_arcsin (by linarith [residualCapture_nonneg PhiOutPost rHat])
      (by linarith) le_rfl
  have hAlignIn_gt : 1 / 2 < retainedAlignment PhiInPost rHat := by
    have hrow2_sum : DIn.U 2 0 ^ 2 + DIn.U 2 1 ^ 2 = 1 := by
      have h22 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hUDIn) 2) 2
      have hfull : DIn.U 2 0 ^ 2 + DIn.U 2 1 ^ 2 + DIn.U 2 2 ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h22
      rw [hUIn22_core] at hfull; linarith
    have hb0 : |DIn.U 2 0| ≤ retainedAlignment PhiInPost rHat := by
      rw [← hrHatIn, hInEq]
      have h0 := abs_col_dotProduct_le_retainedAlignment
        (augmentedBasis PhiIn (unitResidualDir PhiIn qCorr) * leftTruncCols DIn.U)
        (unitResidualDir PhiIn qCorr) 0
      rwa [col_outUpdatePhi_dot_unitResidualDir hPhiIn hposIn DIn.U 0] at h0
    have hb1 : |DIn.U 2 1| ≤ retainedAlignment PhiInPost rHat := by
      rw [← hrHatIn, hInEq]
      have h1 := abs_col_dotProduct_le_retainedAlignment
        (augmentedBasis PhiIn (unitResidualDir PhiIn qCorr) * leftTruncCols DIn.U)
        (unitResidualDir PhiIn qCorr) 1
      rwa [col_outUpdatePhi_dot_unitResidualDir hPhiIn hposIn DIn.U 1] at h1
    have hsq0 : DIn.U 2 0 ^ 2 ≤ retainedAlignment PhiInPost rHat ^ 2 :=
      (sq_abs (DIn.U 2 0)) ▸ pow_le_pow_left₀ (abs_nonneg _) hb0 2
    have hsq1 : DIn.U 2 1 ^ 2 ≤ retainedAlignment PhiInPost rHat ^ 2 :=
      (sq_abs (DIn.U 2 1)) ▸ pow_le_pow_left₀ (abs_nonneg _) hb1 2
    nlinarith [retainedAlignment_nonneg PhiInPost rHat]
  have heIn_zero : correctionError PhiInPost qCorr = 0 := by
    rw [hInEq, correctionError_outUpdatePhi_eq_abs_sum hPhiIn hposIn hUDIn, hprojIn, hρIn]
    simp only [Fin.sum_univ_two]
    change |DIn.U 0 2 * (2 * UIn 0 0) + DIn.U 1 2 * 0 + DIn.U 2 2 * 1| = 0
    rw [hUIn02_core, hUIn22_core]; norm_num
  have heOut_pos : 0 < correctionError PhiOutPost qCorr := by
    have hu22_ne : DOut.U 2 2 ≠ 0 := fun h0 ↦ by rw [h0] at hUOut22_ge; norm_num at hUOut22_ge
    rw [hOutEq, correctionError_outUpdatePhi_eq_abs_sum hPhi₀ hpos₀ hUDOut, hproj₀, hρ₀]
    simp only [Fin.sum_univ_two]
    change 0 < |DOut.U 0 2 * 2 + DOut.U 1 2 * 0 + DOut.U 2 2 * 1|
    have hval : DOut.U 0 2 * 2 + DOut.U 1 2 * 0 + DOut.U 2 2 * 1 =
        DOut.s ⟨2, by decide⟩ ^ 2 * DOut.U 2 2 := by linarith
    rw [hval, abs_pos]
    exact mul_ne_zero hμ₂_pos.ne' hu22_ne
  exact ⟨hPhi₀, witnessPhi0_offDiag_ne_zero, hOut, hRatio, by linarith, hθ_lt,
    ((retainedAlignment_le_residualCapture _ _).trans_lt hχOut_lt_half).trans hAlignIn_gt,
    heIn_zero.symm ▸ heOut_pos⟩

end PreconditionedAbsorptionWitness

end Papers.arxiv_2607_02937
