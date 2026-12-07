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

public import Papers.arxiv_2607_02937.SnapshotAndISVD
public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Update Diagnostics and Pure In-Span Algebraic Fingerprint

This module formalizes the single-correction and online trajectory diagnostics from Section 4.8
(`\label{sec:methods_diagnostics}`), together with the pure in-span algebraic fingerprint theorem,
Frobenius Pythagorean decomposition, Weyl singular-value bound, and a concrete `3 × 2`
intended-domain witness, using standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2607.02937».residualCapture`, `Papers.«arxiv-2607.02937».correctionError`,
  `Papers.«arxiv-2607.02937».retainedAlignment`, `Papers.«arxiv-2607.02937».planeChangeAngle`:
  single-correction diagnostics `\chi_{\mathrm{res}}`, `e_{\mathrm{corr}}`, retained alignment,
  and largest principal plane angle `\theta_{\mathrm{plane}}`, with exact equivalences to
  `Submodule.maxPrincipalAngle`, `Submodule.directedProjectionGap`, `TauCeti.cosPrincipalAngles`,
  and `(PhiPreᵀ * PhiPost).singularValue`.
* `Papers.«arxiv-2607.02937».basisRotationDiag`,
  `Papers.«arxiv-2607.02937».subspaceMotionDiag`,
  `Papers.«arxiv-2607.02937».pureInSpan_fingerprint_iff`: trajectory basis reorientation
  `d_basis = ‖I - Φ_nextᵀ Φ_curr‖_F` and subspace motion `d_subspace = √(1 - min_i s_i²)`,
  characterizing pure in-span orthogonal rotations `Φ_next = Φ_curr * U` with `U ∈ O(r) \ {1}`,
  plus `sq_frobenius_sub_eq_sq_basisRotationDiag_add_sq_sinThetaFrobenius` and
  `one_sub_min_singularValue_le_basisRotationDiag`.
* `Papers.«arxiv-2607.02937».witnessPhi0`,
  `Papers.«arxiv-2607.02937».witnessPhi0_pureInSpan_fingerprint`: concrete `3 × 2`
  intended-domain witness verifying the pure in-span fingerprint on a nontrivial rotation.

## Source correspondence

This module corresponds to `draft.tex` (`arXiv:2607.02937v3`):
* `\label{sec:methods_diagnostics}`, Eqs. `\label{eq:diagnostic_correction_residual}`–
  `\label{eq:diagnostic_principal_angle_methods}` and `\label{tab:supp_spiral_main}`:
  `residualCapture`, `correctionError`, `retainedAlignment`, `planeChangeAngle`,
  `basisRotationDiag`, `subspaceMotionDiag`, `pureInSpan_fingerprint_iff`,
  `sq_frobenius_sub_eq_sq_basisRotationDiag_add_sq_sinThetaFrobenius`, and
  `one_sub_min_singularValue_le_basisRotationDiag`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_02937

open scoped Matrix InnerProductSpace

/-! ### 1. Single-Correction Diagnostics -/

section SingleCorrection

/-- Residual capture `χ_res := ‖Φ_postᵀ *ᵥ r̂‖₂` measuring how much of the normalized
out-of-span residual `r̂` lies in the post-update subspace. -/
noncomputable def residualCapture {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (rHat : Fin N → ℝ) : ℝ :=
  Real.sqrt ((PhiPostᵀ *ᵥ rHat) ⬝ᵥ (PhiPostᵀ *ᵥ rHat))

theorem residualCapture_def {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) :
    residualCapture PhiPost rHat =
      Real.sqrt ((PhiPostᵀ *ᵥ rHat) ⬝ᵥ (PhiPostᵀ *ᵥ rHat)) := by rfl

theorem residualCapture_nonneg {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (rHat : Fin N → ℝ) : 0 ≤ residualCapture PhiPost rHat :=
  Real.sqrt_nonneg _

theorem sq_residualCapture {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) :
    residualCapture PhiPost rHat ^ 2 = (PhiPostᵀ *ᵥ rHat) ⬝ᵥ (PhiPostᵀ *ᵥ rHat) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

theorem residualCapture_eq_sqrt_sum_col_dotProduct {N r : ℕ}
    (PhiPost : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) :
    residualCapture PhiPost rHat =
      Real.sqrt (∑ j : Fin r, ((fun i ↦ PhiPost i j) ⬝ᵥ rHat) ^ 2) := by
  rw [residualCapture_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sq]; rfl

/-- For an orthonormal-column basis `Φ_post` and `r̂ ⬝ᵥ r̂ ≤ 1`, `residualCapture ≤ 1`. -/
theorem residualCapture_le_one {N r : ℕ} {PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : PhiPost.IsOrthonormalCols) {rHat : Fin N → ℝ} (hUnit : rHat ⬝ᵥ rHat ≤ 1) :
    residualCapture PhiPost rHat ≤ 1 := by
  have hpy := dotProduct_self_eq_add_orthoResidual hPhi rHat
  rw [projCoeff_def] at hpy
  rw [residualCapture_def]
  exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (orthoResidualNorm PhiPost rHat)])

/-- Evaluating `residualCapture` on `Φ_pre` against its own normalized residual yields `0`. -/
theorem residualCapture_self_unitResidualDir {N r : ℕ} {PhiPre : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : PhiPre.IsOrthonormalCols) (qCorr : Fin N → ℝ) :
    residualCapture PhiPre (unitResidualDir PhiPre qCorr) = 0 := by
  rw [residualCapture_def, transpose_mulVec_unitResidualDir hPhi qCorr, dotProduct_zero,
    Real.sqrt_zero]

/-- Residual capture is invariant under post-update orthogonal basis rotations `U ∈ O(r)`. -/
theorem residualCapture_mul_orthogonalGroup {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (rHat : Fin N → ℝ) :
    residualCapture (PhiPost * U) rHat = residualCapture PhiPost rHat := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  rw [residualCapture_def, residualCapture_def, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    hUU, Matrix.one_mulVec]

/-- Correction error `e_corr := ‖q_corr - Φ_post Φ_postᵀ q_corr‖₂`. -/
noncomputable def correctionError {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (qCorr : Fin N → ℝ) : ℝ :=
  orthoResidualNorm PhiPost qCorr

theorem correctionError_def {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ) (qCorr : Fin N → ℝ) :
    correctionError PhiPost qCorr = orthoResidualNorm PhiPost qCorr := by rfl

theorem correctionError_nonneg {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (qCorr : Fin N → ℝ) : 0 ≤ correctionError PhiPost qCorr :=
  orthoResidualNorm_nonneg PhiPost qCorr

theorem sq_correctionError {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ) (qCorr : Fin N → ℝ) :
    correctionError PhiPost qCorr ^ 2 =
      orthoResidual PhiPost qCorr ⬝ᵥ orthoResidual PhiPost qCorr :=
  sq_orthoResidualNorm PhiPost qCorr

/-- For an orthonormal-column matrix `Φ_post`, `correctionError` vanishes iff `qCorr` lies in
`range PhiPost.mulVecLin`. -/
theorem correctionError_eq_zero_iff_mem_range {N r : ℕ} {PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : PhiPost.IsOrthonormalCols) (qCorr : Fin N → ℝ) :
    correctionError PhiPost qCorr = 0 ↔ qCorr ∈ LinearMap.range PhiPost.mulVecLin := by
  rw [correctionError_def, ← isInSpanSnapshot_iff]
  exact isInSpanSnapshot_iff_mem_range hPhi qCorr

/-- Any vector `Φ_post *ᵥ a` in the column space of orthonormal `Φ_post` has zero error. -/
theorem correctionError_mulVec {N r : ℕ} {PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : PhiPost.IsOrthonormalCols) (a : Fin r → ℝ) :
    correctionError PhiPost (PhiPost *ᵥ a) = 0 :=
  orthoResidualNorm_mulVec hPhi a

/-- Correction error is invariant under post-update orthogonal basis rotations `U ∈ O(r)`. -/
theorem correctionError_mul_orthogonalGroup {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (qCorr : Fin N → ℝ) :
    correctionError (PhiPost * U) qCorr = correctionError PhiPost qCorr := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  have hres : orthoResidual (PhiPost * U) qCorr = orthoResidual PhiPost qCorr := by
    rw [orthoResidual_def, orthoResidual_def, projCoeff_def, projCoeff_def,
      Matrix.transpose_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc PhiPost,
      hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [correctionError_def, correctionError_def, orthoResidualNorm_def, orthoResidualNorm_def,
    hres]

/-- Retained alignment `max_j |(φ_j^{post})ᵀ r̂|` (guarded to `0` when `r = 0`). -/
noncomputable def retainedAlignment {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (rHat : Fin N → ℝ) : ℝ :=
  if hr : 0 < r then
    (Finset.univ : Finset (Fin r)).sup'
      (⟨⟨0, hr⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
      (fun j ↦ |(fun i ↦ PhiPost i j) ⬝ᵥ rHat|)
  else 0

theorem retainedAlignment_def {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (rHat : Fin N → ℝ) :
    retainedAlignment PhiPost rHat =
      if hr : 0 < r then
        (Finset.univ : Finset (Fin r)).sup'
          (⟨⟨0, hr⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
          (fun j ↦ |(fun i ↦ PhiPost i j) ⬝ᵥ rHat|)
      else 0 := by rfl

@[simp]
theorem retainedAlignment_zero {N : ℕ} (PhiPost : Matrix (Fin N) (Fin 0) ℝ)
    (rHat : Fin N → ℝ) : retainedAlignment PhiPost rHat = 0 := by
  rw [retainedAlignment_def, dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))]

theorem retainedAlignment_of_pos {N r : ℕ} (hr : 0 < r)
    (PhiPost : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) :
    retainedAlignment PhiPost rHat =
      (Finset.univ : Finset (Fin r)).sup'
        (⟨⟨0, hr⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
        (fun j ↦ |(fun i ↦ PhiPost i j) ⬝ᵥ rHat|) := by
  rw [retainedAlignment_def, dite_eq_left_of_eq_true (eq_true hr)]

theorem retainedAlignment_nonneg {N r : ℕ} (PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (rHat : Fin N → ℝ) : 0 ≤ retainedAlignment PhiPost rHat := by
  by_cases hr : 0 < r
  · rw [retainedAlignment_of_pos hr]
    exact Finset.le_sup'_of_le (fun j : Fin r ↦ |(fun i ↦ PhiPost i j) ⬝ᵥ rHat|)
      (Finset.mem_univ ⟨0, hr⟩) (abs_nonneg _)
  · rw [retainedAlignment_def, dite_eq_right_of_eq_false (eq_false hr)]

theorem abs_col_dotProduct_le_retainedAlignment {N r : ℕ}
    (PhiPost : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) (j : Fin r) :
    |(fun i ↦ PhiPost i j) ⬝ᵥ rHat| ≤ retainedAlignment PhiPost rHat := by
  rw [retainedAlignment_of_pos (Fin.pos j)]
  exact Finset.le_sup' (fun k : Fin r ↦ |(fun i ↦ PhiPost i k) ⬝ᵥ rHat|) (Finset.mem_univ j)

theorem retainedAlignment_le_iff {N r : ℕ} {PhiPost : Matrix (Fin N) (Fin r) ℝ}
    {rHat : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    retainedAlignment PhiPost rHat ≤ c ↔
      ∀ j : Fin r, |(fun i ↦ PhiPost i j) ⬝ᵥ rHat| ≤ c := by
  by_cases hr : 0 < r
  · rw [retainedAlignment_of_pos hr]
    exact (Finset.sup'_le_iff _ _).trans
      ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    subst hr0
    exact ⟨fun _ j ↦ Fin.elim0 j, fun _ ↦ by rw [retainedAlignment_zero]; exact hc⟩

/-- Maximum entrywise column alignment never exceeds the Euclidean residual capture. -/
theorem retainedAlignment_le_residualCapture {N r : ℕ}
    (PhiPost : Matrix (Fin N) (Fin r) ℝ) (rHat : Fin N → ℝ) :
    retainedAlignment PhiPost rHat ≤ residualCapture PhiPost rHat := by
  rw [retainedAlignment_le_iff (residualCapture_nonneg PhiPost rHat)]
  intro j
  refine (sq_le_sq₀ (abs_nonneg _) (residualCapture_nonneg PhiPost rHat)).1 ?_
  rw [sq_abs, sq_residualCapture]
  have hcol :
      ((fun i ↦ PhiPost i j) ⬝ᵥ rHat) ^ 2 = (PhiPostᵀ *ᵥ rHat) j * (PhiPostᵀ *ᵥ rHat) j := by
    rw [sq]; rfl
  rw [hcol]
  exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg ((PhiPostᵀ *ᵥ rHat) k))
    (Finset.mem_univ j)

/-- For an orthonormal-column matrix `Φ_post` and `r̂ ⬝ᵥ r̂ ≤ 1`, `retainedAlignment ≤ 1`. -/
theorem retainedAlignment_le_one {N r : ℕ} {PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : PhiPost.IsOrthonormalCols) {rHat : Fin N → ℝ} (hUnit : rHat ⬝ᵥ rHat ≤ 1) :
    retainedAlignment PhiPost rHat ≤ 1 :=
  (retainedAlignment_le_residualCapture PhiPost rHat).trans (residualCapture_le_one hPhi hUnit)

/-- Evaluating `retainedAlignment` on `Φ_pre` against its own normalized residual gives `0`. -/
theorem retainedAlignment_self_unitResidualDir {N r : ℕ} {PhiPre : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : PhiPre.IsOrthonormalCols) (qCorr : Fin N → ℝ) :
    retainedAlignment PhiPre (unitResidualDir PhiPre qCorr) = 0 :=
  le_antisymm
    ((retainedAlignment_le_residualCapture _ _).trans_eq
      (residualCapture_self_unitResidualDir hPhi qCorr))
    (retainedAlignment_nonneg _ _)

end SingleCorrection

/-! ### 2. Principal-Cosine / Overlap Bridge and Plane-Change Angle -/

section PrincipalAngleBridge

private lemma toEuclideanLin_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

/-- The `j`-th column of `Φ` viewed as a vector in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def basisColVec {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (j : Fin r) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ Phi i j)

theorem basisColVec_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (j : Fin r) :
    basisColVec Phi j = WithLp.toLp 2 (fun i ↦ Phi i j) := by rfl

@[simp, grind =]
theorem basisColVec_ofLp {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (j : Fin r) (i : Fin N) :
    (basisColVec Phi j).ofLp i = Phi i j := by rfl

theorem inner_basisColVec {N r₁ r₂ : ℕ} (Phi₁ : Matrix (Fin N) (Fin r₁) ℝ)
    (Phi₂ : Matrix (Fin N) (Fin r₂) ℝ) (j : Fin r₁) (k : Fin r₂) :
    ⟪basisColVec Phi₁ j, basisColVec Phi₂ k⟫_ℝ = (Phi₁ᵀ * Phi₂) j k := by
  simp only [basisColVec_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

theorem orthonormal_basisColVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) : Orthonormal ℝ (basisColVec Phi) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_basisColVec, Matrix.isOrthonormalCols_iff.mp hPhi, Matrix.one_apply]

theorem basisColVec_eq_toEuclideanLin_single {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (j : Fin r) :
    basisColVec Phi j = Phi.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := by
  ext i
  change Phi i j = (Phi *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i
  simp [Matrix.mulVec, dotProduct]

theorem span_basisColVec_eq_range {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) :
    Submodule.span ℝ (Set.range (basisColVec Phi)) = LinearMap.range Phi.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨EuclideanSpace.single j 1, (basisColVec_eq_toEuclideanLin_single Phi j).symm⟩
  · rintro _ ⟨x, rfl⟩
    have hx : Phi.toEuclideanLin x = ∑ j : Fin r, x.ofLp j • basisColVec Phi j := by
      ext i
      change (Phi *ᵥ x.ofLp) i = _
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma overlapOperator_basisColVec {N r₁ r₂ : ℕ} (Phi₁ : Matrix (Fin N) (Fin r₁) ℝ)
    (Phi₂ : Matrix (Fin N) (Fin r₂) ℝ) :
    TauCeti.overlapOperator ℝ (basisColVec Phi₁) (basisColVec Phi₂) =
      (Phi₁ᵀ * Phi₂).toEuclideanLin := by
  rw [TauCeti.overlapOperator_eq_toEuclideanLin]
  congr 1
  ext j k
  exact inner_basisColVec Phi₁ Phi₂ j k

private lemma finrank_range_of_isOrthonormalCols {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) :
    Module.finrank ℝ (LinearMap.range Phi.toEuclideanLin) = r := by
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hPhi.rank_eq]

theorem norm_toEuclideanLin_starProjection_sq {N r : ℕ}
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols)
    (a : EuclideanSpace ℝ (Fin r)) :
    ‖(LinearMap.range PhiPost.toEuclideanLin)ᗮ.starProjection (PhiPre.toEuclideanLin a)‖ ^ 2 =
      ‖a‖ ^ 2 - ‖(PhiPostᵀ * PhiPre).toEuclideanLin a‖ ^ 2 := by
  let V := LinearMap.range PhiPost.toEuclideanLin
  have hpy := V.norm_sq_eq_add_norm_sq_starProjection (PhiPre.toEuclideanLin a)
  have hnorm_a : ‖PhiPre.toEuclideanLin a‖ = ‖a‖ := hPre.norm_toEuclideanLin a
  have hproj : V.starProjection (PhiPre.toEuclideanLin a) =
      PhiPost.toEuclideanLin ((PhiPostᵀ * PhiPre).toEuclideanLin a) := by
    have hV := ContinuousLinearMap.ext_iff.mp
      hPost.toEuclideanLin_mul_transpose_eq_starProjection (PhiPre.toEuclideanLin a)
    change (PhiPost * PhiPostᵀ).toEuclideanLin (PhiPre.toEuclideanLin a) = V.starProjection _
      at hV
    rw [← hV, ← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply, Matrix.mul_assoc]
  have hnorm_proj : ‖V.starProjection (PhiPre.toEuclideanLin a)‖ =
      ‖(PhiPostᵀ * PhiPre).toEuclideanLin a‖ := by
    rw [hproj, hPost.norm_toEuclideanLin]
  rw [hnorm_a, hnorm_proj] at hpy
  linarith

/-- The principal cosines between the column spaces of orthonormal-column matrices `Φ_pre` and
`Φ_post` coincide with the singular values of the overlap matrix `Φ_preᵀ * Φ_post`. -/
theorem principalCosines_range_eq_singularValue {N r : ℕ}
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) (k : ℕ) :
    (LinearMap.range PhiPre.toEuclideanLin).principalCosines
        (LinearMap.range PhiPost.toEuclideanLin) k =
      (PhiPreᵀ * PhiPost).singularValue k := by
  have hu := orthonormal_basisColVec hPre
  have hv := orthonormal_basisColVec hPost
  rw [hu.principalCosines_eq_cosPrincipalAngles hv (span_basisColVec_eq_range PhiPre)
    (span_basisColVec_eq_range PhiPost), TauCeti.cosPrincipalAngles_def,
    overlapOperator_basisColVec, Matrix.singularValue_def]

/-- `TauCeti.cosPrincipalAngles` of the orthonormal column families of `Φ_pre` and `Φ_post`
equals `(PhiPreᵀ * PhiPost).singularValue`. -/
theorem cosPrincipalAngles_cols_eq_singularValue {N r : ℕ}
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) (k : ℕ) :
    TauCeti.cosPrincipalAngles (orthonormal_basisColVec hPre) (orthonormal_basisColVec hPost) k =
      (PhiPreᵀ * PhiPost).singularValue k := by
  rw [TauCeti.cosPrincipalAngles_def, overlapOperator_basisColVec, Matrix.singularValue_def]

private lemma singularValue_transpose_mul_le_one {N r : ℕ}
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) (k : ℕ) :
    (PhiPreᵀ * PhiPost).singularValue k ≤ 1 := by
  rw [← cosPrincipalAngles_cols_eq_singularValue hPre hPost]
  exact TauCeti.cosPrincipalAngles_le_one _ _ k

/-- Directed projection gap in terms of the smallest of the `r` singular values of
`Φ_preᵀ * Φ_post`. -/
theorem directedProjectionGap_range_eq_sqrt_one_sub_sq_singularValue {N r : ℕ} (hr : 0 < r)
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) :
    (LinearMap.range PhiPre.toEuclideanLin).directedProjectionGap
        (LinearMap.range PhiPost.toEuclideanLin) =
      Real.sqrt (1 - (PhiPreᵀ * PhiPost).singularValue (r - 1) ^ 2) := by
  let U := LinearMap.range PhiPre.toEuclideanLin
  let V := LinearMap.range PhiPost.toEuclideanLin
  let sMin : ℝ := (PhiPreᵀ * PhiPost).singularValue (r - 1)
  have hsMin_nonneg : 0 ≤ sMin := Matrix.singularValue_nonneg _ _
  have hsMin_le : sMin ≤ 1 := singularValue_transpose_mul_le_one hPre hPost (r - 1)
  have h1s_nonneg : 0 ≤ 1 - sMin ^ 2 := sub_nonneg.mpr (pow_le_one₀ hsMin_nonneg hsMin_le)
  have hs_symm : (PhiPostᵀ * PhiPre).singularValue (r - 1) = sMin := by
    rw [← Matrix.singularValue_transpose (PhiPostᵀ * PhiPre), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hle : U.directedProjectionGap V ≤ Real.sqrt (1 - sMin ^ 2) := by
    refine (Submodule.directedProjectionGap_le_iff U V (Real.sqrt_nonneg _)).mpr ?_
    rintro _ ⟨a, rfl⟩
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_
    rw [mul_pow, Real.sq_sqrt h1s_nonneg, hPre.norm_toEuclideanLin,
      norm_toEuclideanLin_starProjection_sq hPre hPost a]
    have hstretch : sMin * ‖a‖ ≤ ‖(PhiPostᵀ * PhiPre).toEuclideanLin a‖ := by
      rw [← hs_symm]
      exact Matrix.singularValue_min_mul_norm_le_norm_apply (Nat.succ_le_of_lt hr)
        (PhiPostᵀ * PhiPre) a
    have hstretch_sq : sMin ^ 2 * ‖a‖ ^ 2 ≤ ‖(PhiPostᵀ * PhiPre).toEuclideanLin a‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hsMin_nonneg (norm_nonneg _)) hstretch 2
    linarith
  have hge : Real.sqrt (1 - sMin ^ 2) ≤ U.directedProjectionGap V := by
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) :=
      ⟨r - 1, by rw [finrank_euclideanSpace_fin]; exact Nat.sub_lt hr zero_lt_one⟩
    let b := (PhiPostᵀ * PhiPre).toEuclideanLin.rightSingularBasis
    let v : EuclideanSpace ℝ (Fin r) := b idx
    have hv_norm : ‖v‖ = 1 := b.norm_eq_one idx
    have hAv : ‖(PhiPostᵀ * PhiPre).toEuclideanLin v‖ = sMin := by
      rw [LinearMap.norm_apply_rightSingularBasis, ← Matrix.singularValue_def]
      exact hs_symm
    have hproj_v : ‖Vᗮ.starProjection (PhiPre.toEuclideanLin v)‖ = Real.sqrt (1 - sMin ^ 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
      rw [Real.sq_sqrt h1s_nonneg, norm_toEuclideanLin_starProjection_sq hPre hPost v,
        hv_norm, hAv, one_pow]
    have hbound := (Submodule.directedProjectionGap_le_iff U V
      (Submodule.directedProjectionGap_nonneg U V)).1 le_rfl (PhiPre.toEuclideanLin v) ⟨v, rfl⟩
    rw [hPre.norm_toEuclideanLin, hv_norm, mul_one, hproj_v] at hbound
    exact hbound
  exact le_antisymm hle hge

/-- Plane-change angle `θ_plane`: the largest principal angle between `span(Φ_pre)` and
`span(Φ_post)`. -/
noncomputable def planeChangeAngle {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) : ℝ :=
  (LinearMap.range PhiPre.toEuclideanLin).maxPrincipalAngle
    (LinearMap.range PhiPost.toEuclideanLin)

theorem planeChangeAngle_def {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) :
    planeChangeAngle PhiPre PhiPost =
      (LinearMap.range PhiPre.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range PhiPost.toEuclideanLin) := by rfl

theorem planeChangeAngle_comm {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) :
    planeChangeAngle PhiPre PhiPost = planeChangeAngle PhiPost PhiPre :=
  Submodule.maxPrincipalAngle_comm _ _

@[simp]
theorem planeChangeAngle_self {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) :
    planeChangeAngle Phi Phi = 0 :=
  Submodule.maxPrincipalAngle_self _

theorem planeChangeAngle_nonneg {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) :
    0 ≤ planeChangeAngle PhiPre PhiPost :=
  Submodule.maxPrincipalAngle_nonneg _ _

theorem planeChangeAngle_le_pi_div_two {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) :
    planeChangeAngle PhiPre PhiPost ≤ Real.pi / 2 :=
  Submodule.maxPrincipalAngle_le_pi_div_two _ _

theorem planeChangeAngle_eq_zero_iff {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) :
    planeChangeAngle PhiPre PhiPost = 0 ↔
      LinearMap.range PhiPre.toEuclideanLin = LinearMap.range PhiPost.toEuclideanLin :=
  Submodule.maxPrincipalAngle_eq_zero_iff _ _

@[simp]
theorem planeChangeAngle_zero {N : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin 0) ℝ) :
    planeChangeAngle PhiPre PhiPost = 0 := by
  have h0 : ∀ P : Matrix (Fin N) (Fin 0) ℝ, LinearMap.range P.toEuclideanLin = ⊥ := by
    intro P
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  rw [planeChangeAngle_eq_zero_iff, h0 PhiPre, h0 PhiPost]

/-- For orthonormal-column `Φ_pre` and `Φ_post`, `planeChangeAngle` equals `Real.arcsin` of
the directed projection gap. -/
theorem planeChangeAngle_eq_arcsin_directedProjectionGap {N r : ℕ}
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) :
    planeChangeAngle PhiPre PhiPost =
      Real.arcsin ((LinearMap.range PhiPre.toEuclideanLin).directedProjectionGap
        (LinearMap.range PhiPost.toEuclideanLin)) := by
  rw [planeChangeAngle_def]
  exact Submodule.maxPrincipalAngle_eq_arcsin_directedProjectionGap _ _
    ((finrank_range_of_isOrthonormalCols hPre).trans
      (finrank_range_of_isOrthonormalCols hPost).symm)

private lemma arcsin_sqrt_one_sub_sq_eq_arccos {s : ℝ} (hs0 : 0 ≤ s) :
    Real.arcsin (Real.sqrt (1 - s ^ 2)) = Real.arccos s := by
  have hle : Real.arccos s ≤ Real.pi / 2 := by
    calc Real.arccos s ≤ Real.arccos 0 := Real.arccos_le_arccos hs0
      _ = Real.pi / 2 := Real.arccos_zero
  rw [← Real.sin_arccos s,
    Real.arcsin_sin (( by linarith [Real.pi_pos, Real.arccos_nonneg s] )) hle]

/-- For `0 < r` and orthonormal-column `Φ_pre`, `Φ_post`, `planeChangeAngle` equals
`arccos (ζ_{r-1}(Φ_preᵀ * Φ_post))`. -/
theorem planeChangeAngle_eq_arccos_singularValue {N r : ℕ} (hr : 0 < r)
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) :
    planeChangeAngle PhiPre PhiPost =
      Real.arccos ((PhiPreᵀ * PhiPost).singularValue (r - 1)) := by
  rw [planeChangeAngle_eq_arcsin_directedProjectionGap hPre hPost,
    directedProjectionGap_range_eq_sqrt_one_sub_sq_singularValue hr hPre hPost]
  exact arcsin_sqrt_one_sub_sq_eq_arccos (Matrix.singularValue_nonneg _ _)

/-- For `0 < r` and orthonormal-column `Φ_pre`, `Φ_post`, `planeChangeAngle` equals the maximum
over `i : Fin r` of `arccos (ζ_i (Φ_preᵀ * Φ_post))`. -/
theorem planeChangeAngle_eq_sup'_arccos_singularValue {N r : ℕ} (hr : 0 < r)
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) :
    planeChangeAngle PhiPre PhiPost =
      (Finset.univ : Finset (Fin r)).sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun i ↦ Real.arccos ((PhiPreᵀ * PhiPost).singularValue i)) := by
  rw [planeChangeAngle_eq_arccos_singularValue hr hPre hPost]
  let i0 : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup'_of_le (fun i : Fin r ↦ Real.arccos ((PhiPreᵀ * PhiPost).singularValue i))
      (Finset.mem_univ i0) le_rfl
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact Real.arccos_le_arccos (Matrix.singularValue_antitone _ (Nat.le_pred_of_lt i.2))

/-- Equivalence of `planeChangeAngle` with `max_i arccos` of `TauCeti.cosPrincipalAngles`
for the orthonormal column families of `Φ_pre` and `Φ_post`. -/
theorem planeChangeAngle_eq_sup'_arccos_cosPrincipalAngles {N r : ℕ} (hr : 0 < r)
    {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) :
    planeChangeAngle PhiPre PhiPost =
      (Finset.univ : Finset (Fin r)).sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun i ↦ Real.arccos
          (TauCeti.cosPrincipalAngles (orthonormal_basisColVec hPre)
            (orthonormal_basisColVec hPost) i)) := by
  rw [planeChangeAngle_eq_sup'_arccos_singularValue hr hPre hPost]
  refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
  rw [cosPrincipalAngles_cols_eq_singularValue hPre hPost]

end PrincipalAngleBridge

/-! ### 3. Trajectory Diagnostics and Pure In-Span Fingerprint -/

section TrajectoryDiagnostics

section FrobeniusNormDiag

open scoped Matrix.Norms.Frobenius

/-- Basis rotation trajectory diagnostic `d_basis := ‖I - Φ_nextᵀ * Φ_curr‖_F`. -/
noncomputable def basisRotationDiag {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    ℝ :=
  ‖1 - PhiNextᵀ * PhiCurr‖

theorem basisRotationDiag_def {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    basisRotationDiag PhiCurr PhiNext = ‖1 - PhiNextᵀ * PhiCurr‖ := by rfl

theorem basisRotationDiag_nonneg {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    0 ≤ basisRotationDiag PhiCurr PhiNext :=
  norm_nonneg _

theorem basisRotationDiag_comm {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    basisRotationDiag PhiCurr PhiNext = basisRotationDiag PhiNext PhiCurr := by
  rw [basisRotationDiag_def, basisRotationDiag_def, ← Matrix.frobenius_norm_transpose]
  congr 1
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem basisRotationDiag_self {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) : basisRotationDiag Phi Phi = 0 := by
  rw [basisRotationDiag_def, Matrix.isOrthonormalCols_iff.mp hPhi, sub_self, norm_zero]

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

theorem sq_basisRotationDiag_eq_sum_sq {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    basisRotationDiag PhiCurr PhiNext ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r,
        (((1 : Matrix (Fin r) (Fin r) ℝ) - PhiNextᵀ * PhiCurr) i j) ^ 2 := by
  rw [basisRotationDiag_def, frobenius_norm_sq_eq_sum_sq]

theorem sq_basisRotationDiag_eq_trace {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    basisRotationDiag PhiCurr PhiNext ^ 2 =
      ((1 - PhiNextᵀ * PhiCurr)ᵀ * (1 - PhiNextᵀ * PhiCurr)).trace := by
  rw [basisRotationDiag_def, frobenius_norm_sq_eq_trace]

end FrobeniusNormDiag

/-- Subspace motion trajectory diagnostic `d_subspace := max_i sin θ_i` expressed as the
directed projection gap between `span(Φ_curr)` and `span(Φ_next)`. -/
noncomputable def subspaceMotionDiag {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    ℝ :=
  (LinearMap.range PhiCurr.toEuclideanLin).directedProjectionGap
    (LinearMap.range PhiNext.toEuclideanLin)

theorem subspaceMotionDiag_def {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    subspaceMotionDiag PhiCurr PhiNext =
      (LinearMap.range PhiCurr.toEuclideanLin).directedProjectionGap
        (LinearMap.range PhiNext.toEuclideanLin) := by rfl

theorem subspaceMotionDiag_nonneg {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    0 ≤ subspaceMotionDiag PhiCurr PhiNext :=
  Submodule.directedProjectionGap_nonneg _ _

theorem subspaceMotionDiag_le_one {N r : ℕ} (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    subspaceMotionDiag PhiCurr PhiNext ≤ 1 :=
  Submodule.directedProjectionGap_le_one _ _

@[simp]
theorem subspaceMotionDiag_self {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) :
    subspaceMotionDiag Phi Phi = 0 :=
  Submodule.directedProjectionGap_self _

theorem subspaceMotionDiag_eq_sin_planeChangeAngle {N r : ℕ}
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    subspaceMotionDiag PhiCurr PhiNext = Real.sin (planeChangeAngle PhiCurr PhiNext) := by
  have hg0 : -1 ≤ subspaceMotionDiag PhiCurr PhiNext := by
    linarith [subspaceMotionDiag_nonneg PhiCurr PhiNext]
  have hg1 : subspaceMotionDiag PhiCurr PhiNext ≤ 1 := subspaceMotionDiag_le_one PhiCurr PhiNext
  rw [planeChangeAngle_eq_arcsin_directedProjectionGap hCurr hNext, ← subspaceMotionDiag_def,
    Real.sin_arcsin hg0 hg1]

theorem subspaceMotionDiag_eq_zero_iff {N r : ℕ} {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    subspaceMotionDiag PhiCurr PhiNext = 0 ↔
      LinearMap.range PhiCurr.toEuclideanLin = LinearMap.range PhiNext.toEuclideanLin := by
  rw [subspaceMotionDiag_eq_sin_planeChangeAngle hCurr hNext, ← planeChangeAngle_eq_zero_iff]
  have hnonneg := planeChangeAngle_nonneg PhiCurr PhiNext
  have hle := planeChangeAngle_le_pi_div_two PhiCurr PhiNext
  constructor
  · intro hsin
    have harc := congrArg Real.arcsin hsin
    rw [Real.arcsin_zero, Real.arcsin_sin (by linarith [Real.pi_pos]) hle] at harc
    exact harc
  · intro h0
    rw [h0, Real.sin_zero]

/-- Exact singular-value form `d_subspace = √(1 - s_{r-1}²)` for `0 < r` and orthonormal-column
matrices `Φ_curr`, `Φ_next`. -/
theorem subspaceMotionDiag_eq_sqrt_one_sub_sq_singularValue {N r : ℕ} (hr : 0 < r)
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    subspaceMotionDiag PhiCurr PhiNext =
      Real.sqrt (1 - (PhiCurrᵀ * PhiNext).singularValue (r - 1) ^ 2) :=
  directedProjectionGap_range_eq_sqrt_one_sub_sq_singularValue hr hCurr hNext

/-- Minimum-singular-value form `d_subspace = √(1 - min_i s_i²)` for `0 < r` and
orthonormal-column matrices `Φ_curr`, `Φ_next`. -/
theorem subspaceMotionDiag_eq_sqrt_one_sub_inf_sq {N r : ℕ} (hr : 0 < r)
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    subspaceMotionDiag PhiCurr PhiNext =
      Real.sqrt (1 - (Finset.univ : Finset (Fin r)).inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun i ↦ (PhiCurrᵀ * PhiNext).singularValue i ^ 2)) := by
  rw [subspaceMotionDiag_eq_sqrt_one_sub_sq_singularValue hr hCurr hNext]
  congr 2
  let i0 : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    exact pow_le_pow_left₀ (Matrix.singularValue_nonneg _ _)
      (Matrix.singularValue_antitone _ (Nat.le_pred_of_lt i.2)) 2
  · exact Finset.inf'_le (fun i : Fin r ↦ (PhiCurrᵀ * PhiNext).singularValue i ^ 2)
      (Finset.mem_univ i0)

private lemma range_toEuclideanLin_mul_orthogonalGroup {N r : ℕ}
    (PhiCurr : Matrix (Fin N) (Fin r) ℝ) {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    LinearMap.range (PhiCurr * U).toEuclideanLin = LinearMap.range PhiCurr.toEuclideanLin := by
  have hU_mul : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  ext y
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨U.toEuclideanLin x, (mul_toEuclideanLin_apply PhiCurr U x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Uᵀ.toEuclideanLin x, ?_⟩
    rw [← mul_toEuclideanLin_apply, Matrix.mul_assoc, hU_mul, Matrix.mul_one]

/-- Pure in-span orthogonal rotation yields zero subspace motion (`d_subspace = 0`). -/
theorem subspaceMotionDiag_mul_orthogonalGroup {N r : ℕ}
    (PhiCurr : Matrix (Fin N) (Fin r) ℝ) {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    subspaceMotionDiag PhiCurr (PhiCurr * U) = 0 := by
  refine le_antisymm ((Submodule.directedProjectionGap_le_iff _ _ le_rfl).mpr fun x hx ↦ ?_)
    (subspaceMotionDiag_nonneg _ _)
  rw [zero_mul, norm_le_zero_iff, Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff, range_toEuclideanLin_mul_orthogonalGroup PhiCurr hU]
  exact hx

/-- Pure in-span orthogonal rotation yields zero plane-change angle (`θ_plane = 0`). -/
theorem planeChangeAngle_mul_orthogonalGroup {N r : ℕ}
    (PhiCurr : Matrix (Fin N) (Fin r) ℝ) {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    planeChangeAngle PhiCurr (PhiCurr * U) = 0 := by
  rw [planeChangeAngle_eq_zero_iff, range_toEuclideanLin_mul_orthogonalGroup PhiCurr hU]

private lemma singularValue_one_of_lt {r : ℕ} {i : ℕ} (hi : i < r) :
    (1 : Matrix (Fin r) (Fin r) ℝ).singularValue i = 1 := by
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have h11 : (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ * 1 = 1 := by simp
  rw [← h11, ← cosPrincipalAngles_cols_eq_singularValue h1 h1]
  exact TauCeti.cosPrincipalAngles_self_of_lt (orthonormal_basisColVec h1) (by simpa using hi)

/-- Explicit trace identity `d_basis² = 2 (r - tr(U))` for `Φ_next = Φ_curr * U`. -/
theorem sq_basisRotationDiag_mul_orthogonalGroup {N r : ℕ}
    {PhiCurr : Matrix (Fin N) (Fin r) ℝ} (hCurr : PhiCurr.IsOrthonormalCols)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    basisRotationDiag PhiCurr (PhiCurr * U) ^ 2 = 2 * ((r : ℝ) - U.trace) := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  have hprod : (PhiCurr * U)ᵀ * PhiCurr = Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hCurr,
      Matrix.mul_one]
  rw [sq_basisRotationDiag_eq_trace, hprod, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose]
  have hmul : (1 - U) * (1 - Uᵀ) = (2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) - U - Uᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hUU, two_smul]
    abel
  rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_transpose, Fintype.card_fin, smul_eq_mul]
  ring

/-- `d_basis(Φ_curr, Φ_curr * U) = 0 ↔ U = 1`. -/
theorem basisRotationDiag_mul_orthogonalGroup_eq_zero_iff {N r : ℕ}
    {PhiCurr : Matrix (Fin N) (Fin r) ℝ} (hCurr : PhiCurr.IsOrthonormalCols)
    (U : Matrix (Fin r) (Fin r) ℝ) :
    basisRotationDiag PhiCurr (PhiCurr * U) = 0 ↔ U = 1 := by
  have hprod : (PhiCurr * U)ᵀ * PhiCurr = Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hCurr,
      Matrix.mul_one]
  open scoped Matrix.Norms.Frobenius in
  rw [basisRotationDiag_def, hprod, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ by simpa using congrArg Matrix.transpose h.symm, fun h ↦ by subst h; simp⟩

/-- `0 < d_basis(Φ_curr, Φ_curr * U) ↔ U ≠ 1`. -/
theorem basisRotationDiag_mul_orthogonalGroup_pos_iff {N r : ℕ}
    {PhiCurr : Matrix (Fin N) (Fin r) ℝ} (hCurr : PhiCurr.IsOrthonormalCols)
    (U : Matrix (Fin r) (Fin r) ℝ) :
    0 < basisRotationDiag PhiCurr (PhiCurr * U) ↔ U ≠ 1 := by
  rw [lt_iff_le_and_ne, and_iff_right (basisRotationDiag_nonneg PhiCurr (PhiCurr * U)),
    ne_comm, ne_eq, basisRotationDiag_mul_orthogonalGroup_eq_zero_iff hCurr U]

/-- Zero subspace motion between orthonormal bases holds iff `Φ_next = Φ_curr * U`
with `U ∈ O(r)`. -/
theorem subspaceMotionDiag_eq_zero_iff_exists_orthogonalGroup {N r : ℕ}
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    subspaceMotionDiag PhiCurr PhiNext = 0 ↔
      ∃ U ∈ Matrix.orthogonalGroup (Fin r) ℝ, PhiNext = PhiCurr * U := by
  constructor
  · intro hz
    have hrange := (subspaceMotionDiag_eq_zero_iff hCurr hNext).mp hz
    have hproj : (PhiCurr * PhiCurrᵀ) * PhiNext = PhiNext := by
      ext i j
      have hmem : basisColVec PhiNext j ∈ LinearMap.range PhiCurr.toEuclideanLin := by
        rw [hrange, ← span_basisColVec_eq_range]
        exact Submodule.subset_span ⟨j, rfl⟩
      have hp := ContinuousLinearMap.ext_iff.mp
        hCurr.toEuclideanLin_mul_transpose_eq_starProjection (basisColVec PhiNext j)
      have hvec :
          (PhiCurr * PhiCurrᵀ).toEuclideanLin (basisColVec PhiNext j) =
            basisColVec PhiNext j :=
        hp.trans (Submodule.starProjection_eq_self_iff.mpr hmem)
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) hvec
      change ((PhiCurr * PhiCurrᵀ) *ᵥ fun k ↦ PhiNext k j) i = PhiNext i j at hi
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
    refine ⟨PhiCurrᵀ * PhiNext, ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff']
      calc (PhiCurrᵀ * PhiNext)ᵀ * (PhiCurrᵀ * PhiNext)
          = PhiNextᵀ * ((PhiCurr * PhiCurrᵀ) * PhiNext) := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
        _ = PhiNextᵀ * PhiNext := by rw [hproj]
        _ = 1 := Matrix.isOrthonormalCols_iff.mp hNext
    · rw [← Matrix.mul_assoc, hproj]
  · rintro ⟨U, hU, rfl⟩
    exact subspaceMotionDiag_mul_orthogonalGroup PhiCurr hU

/-- **Algebraic fingerprint theorem**: for orthonormal bases `Φ_curr` and `Φ_next`,
`d_subspace = 0 ∧ 0 < d_basis` holds if and only if `Φ_next` differs from `Φ_curr` by a
nontrivial in-span orthogonal rotation `U ∈ O(r) \ {I}`. -/
theorem pureInSpan_fingerprint_iff {N r : ℕ}
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    (subspaceMotionDiag PhiCurr PhiNext = 0 ∧ 0 < basisRotationDiag PhiCurr PhiNext) ↔
      ∃ U ∈ Matrix.orthogonalGroup (Fin r) ℝ, U ≠ 1 ∧ PhiNext = PhiCurr * U := by
  constructor
  · rintro ⟨hz, hpos⟩
    obtain ⟨U, hU, rfl⟩ :=
      (subspaceMotionDiag_eq_zero_iff_exists_orthogonalGroup hCurr hNext).mp hz
    exact ⟨U, hU, (basisRotationDiag_mul_orthogonalGroup_pos_iff hCurr U).mp hpos, rfl⟩
  · rintro ⟨U, hU, hne, rfl⟩
    exact ⟨subspaceMotionDiag_mul_orthogonalGroup PhiCurr hU,
      (basisRotationDiag_mul_orthogonalGroup_pos_iff hCurr U).mpr hne⟩

section FrobeniusComparison

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius sine between `span(Φ_curr)` and `span(Φ_next)` equals
`r - ‖Φ_currᵀ * Φ_next‖_F²`. -/
theorem sq_sinThetaFrobenius_eq_rank_sub_sq_frobenius {N r : ℕ}
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    (LinearMap.range PhiCurr.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range PhiNext.toEuclideanLin) ^ 2 =
      (r : ℝ) - ‖PhiCurrᵀ * PhiNext‖ ^ 2 := by
  have hu := orthonormal_basisColVec hCurr
  have hv := orthonormal_basisColVec hNext
  rw [Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal _ _ hv hu
    (span_basisColVec_eq_range PhiNext) (span_basisColVec_eq_range PhiCurr),
    TauCeti.sinThetaSq_eq_card_sub_sum_norm_inner_sq, Fintype.card_fin,
    frobenius_norm_sq_eq_sum_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, inner_basisColVec,
    show (PhiNextᵀ * PhiCurr) j i = (PhiCurrᵀ * PhiNext) i j by
      rw [← Matrix.transpose_apply (PhiNextᵀ * PhiCurr) i j, Matrix.transpose_mul,
        Matrix.transpose_transpose]]

/-- Exact Frobenius Pythagorean decomposition
`‖Φ_curr - Φ_next‖_F² = d_basis(Φ_curr, Φ_next)² + sin_F² Θ(span(Φ_curr), span(Φ_next))`. -/
theorem sq_frobenius_sub_eq_sq_basisRotationDiag_add_sq_sinThetaFrobenius {N r : ℕ}
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    ‖PhiCurr - PhiNext‖ ^ 2 =
      basisRotationDiag PhiCurr PhiNext ^ 2 +
        (LinearMap.range PhiCurr.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range PhiNext.toEuclideanLin) ^ 2 := by
  have htr_symm : (PhiCurrᵀ * PhiNext).trace = (PhiNextᵀ * PhiCurr).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : ‖PhiCurr - PhiNext‖ ^ 2 =
      2 * (r : ℝ) - 2 * (PhiNextᵀ * PhiCurr).trace := by
    rw [frobenius_norm_sq_eq_trace, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.isOrthonormalCols_iff.mp hCurr,
      Matrix.isOrthonormalCols_iff.mp hNext, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_symm]
    ring
  have h2 : basisRotationDiag PhiCurr PhiNext ^ 2 =
      (r : ℝ) - 2 * (PhiNextᵀ * PhiCurr).trace + ‖PhiCurrᵀ * PhiNext‖ ^ 2 := by
    have hnorm_tr : (PhiCurrᵀ * PhiNext * (PhiNextᵀ * PhiCurr)).trace =
        ‖PhiCurrᵀ * PhiNext‖ ^ 2 := by
      rw [← Matrix.frobenius_norm_transpose (PhiCurrᵀ * PhiNext), frobenius_norm_sq_eq_trace,
        Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [sq_basisRotationDiag_eq_trace, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_symm, hnorm_tr]
    ring
  rw [h1, h2, sq_sinThetaFrobenius_eq_rank_sub_sq_frobenius hCurr hNext]
  ring

/-- `d_subspace² ≤ r - ‖Φ_currᵀ * Φ_next‖_F²` for general orthonormal bases. -/
theorem sq_subspaceMotionDiag_le_rank_sub_sq_frobenius {N r : ℕ}
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    subspaceMotionDiag PhiCurr PhiNext ^ 2 ≤ (r : ℝ) - ‖PhiCurrᵀ * PhiNext‖ ^ 2 := by
  rw [← sq_sinThetaFrobenius_eq_rank_sub_sq_frobenius hCurr hNext, subspaceMotionDiag_def]
  exact pow_le_pow_left₀ (Submodule.directedProjectionGap_nonneg _ _)
    (Submodule.directedProjectionGap_le_sinThetaFrobenius _ _) 2

/-- Weyl singular-value bound `1 - s_{r-1} ≤ d_basis` for `0 < r`. -/
theorem one_sub_min_singularValue_le_basisRotationDiag {N r : ℕ} (hr : 0 < r)
    (PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ) :
    1 - (PhiCurrᵀ * PhiNext).singularValue (r - 1) ≤ basisRotationDiag PhiCurr PhiNext := by
  have hw := Matrix.abs_singularValue_sub_le_frobenius_norm
    (1 : Matrix (Fin r) (Fin r) ℝ) (PhiCurrᵀ * PhiNext) (r - 1)
  rw [singularValue_one_of_lt (Nat.sub_lt hr zero_lt_one)] at hw
  rw [basisRotationDiag_comm, basisRotationDiag_def]
  exact (le_abs_self _).trans hw

/-- Squared subspace motion is controlled by `2 * d_basis` for general orthonormal bases. -/
theorem sq_subspaceMotionDiag_le_two_mul_basisRotationDiag {N r : ℕ}
    {PhiCurr PhiNext : Matrix (Fin N) (Fin r) ℝ}
    (hCurr : PhiCurr.IsOrthonormalCols) (hNext : PhiNext.IsOrthonormalCols) :
    subspaceMotionDiag PhiCurr PhiNext ^ 2 ≤ 2 * basisRotationDiag PhiCurr PhiNext := by
  by_cases hr : 0 < r
  · rw [subspaceMotionDiag_eq_sqrt_one_sub_sq_singularValue hr hCurr hNext]
    set s := (PhiCurrᵀ * PhiNext).singularValue (r - 1)
    have hs0 : 0 ≤ s := Matrix.singularValue_nonneg _ _
    have hs1 : s ≤ 1 := singularValue_transpose_mul_le_one hCurr hNext (r - 1)
    rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hs0 hs1)),
      show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
    have h1 := one_sub_min_singularValue_le_basisRotationDiag hr PhiCurr PhiNext
    calc (1 - s) * (1 + s) ≤ (1 - s) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ basisRotationDiag PhiCurr PhiNext * 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * basisRotationDiag PhiCurr PhiNext := mul_comm _ _
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    subst hr0
    rw [subspaceMotionDiag_eq_sin_planeChangeAngle hCurr hNext, planeChangeAngle_zero,
      Real.sin_zero, zero_pow (by decide)]
    exact mul_nonneg (by positivity) (basisRotationDiag_nonneg PhiCurr PhiNext)

end FrobeniusComparison

end TrajectoryDiagnostics

/-! ### 4. Concrete `3 × 2` Intended-Domain Witness -/

section Witnesses

/-- Concrete `3 × 2` non-axis-aligned orthonormal basis embedding the `(3/5, 4/5)` Givens
rotation in its top two rows and zero in row `2`. -/
noncomputable def witnessPhi0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then Matrix.givensFinTwo ⟨i.1, hi⟩ j else 0

theorem witnessPhi0_def :
    witnessPhi0 =
      Matrix.of fun i j ↦
        if hi : i.1 < 2 then Matrix.givensFinTwo ⟨i.1, hi⟩ j else 0 := by rfl

theorem witnessPhi0_offDiag_ne_zero : witnessPhi0 0 1 ≠ 0 := by
  rw [witnessPhi0_def, Matrix.of_apply,
    dite_eq_left_of_eq_true (eq_true (by decide : (0 : Fin 3).1 < 2))]
  exact Matrix.givensFinTwo_offDiag_ne_zero

theorem isOrthonormalCols_witnessPhi0 : witnessPhi0.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hG : Matrix.givensFinTwoᵀ * Matrix.givensFinTwo = 1 :=
    Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo
  have hab := congrFun (congrFun hG a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, witnessPhi0_def,
    Matrix.of_apply, Fin.sum_univ_three] at hab ⊢
  fin_cases a <;> fin_cases b <;> simpa [Fin.sum_univ_two] using hab

private lemma givensFinTwo_mem_orthogonalGroup :
    Matrix.givensFinTwo ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  exact Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo

private lemma givensFinTwo_ne_one : Matrix.givensFinTwo ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  exact Matrix.givensFinTwo_offDiag_ne_zero (by simpa using h01)

private lemma trace_givensFinTwo : Matrix.givensFinTwo.trace = 6 / 5 := by
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.givensFinTwo_def]
  norm_num

/-- Concrete `3 × 2` intended-domain witness verifying the pure in-span fingerprint
(`d_subspace = 0` and `0 < d_basis`, with `d_basis² = 8 / 5`) on a nontrivial orthogonal
rotation `witnessPhi0 * Matrix.givensFinTwo` of `witnessPhi0`. -/
theorem witnessPhi0_pureInSpan_fingerprint :
    witnessPhi0.IsOrthonormalCols ∧
      (witnessPhi0 * Matrix.givensFinTwo).IsOrthonormalCols ∧
      witnessPhi0 0 1 ≠ 0 ∧
      subspaceMotionDiag witnessPhi0 (witnessPhi0 * Matrix.givensFinTwo) = 0 ∧
      planeChangeAngle witnessPhi0 (witnessPhi0 * Matrix.givensFinTwo) = 0 ∧
      0 < basisRotationDiag witnessPhi0 (witnessPhi0 * Matrix.givensFinTwo) ∧
      basisRotationDiag witnessPhi0 (witnessPhi0 * Matrix.givensFinTwo) ^ 2 = 8 / 5 := by
  have hPhi0 := isOrthonormalCols_witnessPhi0
  have hPhi1 := hPhi0.mul Matrix.isOrthonormalCols_givensFinTwo
  have hfp := (pureInSpan_fingerprint_iff hPhi0 hPhi1).mpr
    ⟨Matrix.givensFinTwo, givensFinTwo_mem_orthogonalGroup, givensFinTwo_ne_one, rfl⟩
  have hsq : basisRotationDiag witnessPhi0 (witnessPhi0 * Matrix.givensFinTwo) ^ 2 = 8 / 5 := by
    rw [sq_basisRotationDiag_mul_orthogonalGroup hPhi0 givensFinTwo_mem_orthogonalGroup,
      trace_givensFinTwo]
    norm_num
  exact ⟨hPhi0, hPhi1, witnessPhi0_offDiag_ne_zero, hfp.1,
    planeChangeAngle_mul_orthogonalGroup witnessPhi0 givensFinTwo_mem_orthogonalGroup,
    hfp.2, hsq⟩

end Witnesses

end Papers.arxiv_2607_02937
