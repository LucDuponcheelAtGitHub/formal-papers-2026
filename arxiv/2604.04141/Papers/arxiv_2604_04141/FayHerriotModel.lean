module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kawano, Paul A. Parker, and
   Zehang Richard Li, "On Data Thinning for Model Validation in Small Area Estimation",
   arXiv:2604.04141 (v3), https://arxiv.org/abs/2604.04141. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.DataThinning.Basic
public import PaperLib.Statistics.Resampling.DataThinning.Multifold
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Fay--Herriot Model, Prasad--Rao MSE Terms, and Moran Spatial Operator

Formalization of the Fay--Herriot area-level model, shrinkage factors, weighted least-squares (WLS)
and Best Linear Unbiased Predictor (BLUP) estimators, Prasad--Rao MSE terms `g_{1i}(ε)` and
`g_{2i}(ε)` (including the intercept-only simplification and nested-model dimension monotonicity
from Appendix E), Loewner-order matrix comparison lemmas, and the Moran spatial autocorrelation
operator from Sections 2.1, 3.3, and 6.1 of Sho Kawano, Paul A. Parker, and Zehang Richard Li,
*On Data Thinning for Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`).

## Main declarations

- `Papers.arxiv_2604_04141.posSemidef_inv_sub_inv`,
  `Papers.arxiv_2604_04141.dotProduct_inv_mulVec_le_of_posSemidef_sub`,
  `Papers.arxiv_2604_04141.dotProduct_proj_le_of_range_le`: Schur-complement Loewner
  monotonicity of matrix inverses and orthogonal projection quadratic forms across nested column
  spaces.
- `Papers.arxiv_2604_04141.fhShrinkage`,
  `Papers.arxiv_2604_04141.fhThinShrinkage`,
  `Papers.arxiv_2604_04141.fhWeightMatrix`,
  `Papers.arxiv_2604_04141.fhPrecisionMatrix`,
  `Papers.arxiv_2604_04141.fhWlsEstimate`,
  `Papers.arxiv_2604_04141.fhKnownPosteriorMean`,
  `Papers.arxiv_2604_04141.fhBlupEstimate`,
  `Papers.arxiv_2604_04141.fhPrasadRaoG1`,
  `Papers.arxiv_2604_04141.fhPrasadRaoG2`,
  `Papers.arxiv_2604_04141.fhScalarWeightSum`: Fay--Herriot shrinkage weights, precision
  matrices, WLS regression estimator, known-parameter posterior mean, BLUP estimator, and
  Prasad--Rao MSE components `g_{1i}(ε)` and `g_{2i}(ε)`.
- `Papers.arxiv_2604_04141.fhPrasadRaoG2_intercept`,
  `Papers.arxiv_2604_04141.fhPrasadRaoG2_mono_of_range_le`: intercept-only closed form and
  nested-model dimension monotonicity of `g_{2i}`.
- `Papers.arxiv_2604_04141.projectionMatrix`,
  `Papers.arxiv_2604_04141.moranOperator`,
  `Papers.arxiv_2604_04141.moranOperator_eigenvector_orthogonal`: orthogonal projection `P_X` onto
  `col(X)` and Moran operator `G = (I - P_X) A (I - P_X)` with orthogonality to `col(X)`.

## Source correspondence

From `main.tex`:

- Section 2.1 & Section 3.3: `fhShrinkage`, `fhThinShrinkage`,
  `fhKnownPosteriorMean`, `fhWlsEstimate`, `fhBlupEstimate`, `fhPrasadRaoG1`, `fhPrasadRaoG2`,
  `fhScalarWeightSum`, `fhPrasadRaoG2_intercept`.
- Appendix E (Proposition 8.1):
  `dotProduct_proj_le_of_range_le`, `fhPrasadRaoG2_mono_of_range_le`.
- Section 6.1: `projectionMatrix`, `moranOperator`,
  `moranOperator_eigenvector_orthogonal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning
open scoped ENNReal NNReal Matrix MatrixOrder

namespace Papers.arxiv_2604_04141

/-! ### Part 1: Matrix Loewner Order and Orthogonal Projection Comparison -/

section MatrixLoewnerHelpers

/-- If `A` and `B` are positive definite real matrices with `B - A` positive semidefinite,
then `A⁻¹ - B⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_sub_inv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℝ} (hA : A.PosDef) (hB : B.PosDef) (hsub : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hA_herm : Aᴴ = A := hA.isHermitian.eq
  have hAinv_psd : A⁻¹.PosSemidef := hA.inv.posSemidef
  let L₁ : Matrix (κ ⊕ κ) κ ℝ := Matrix.fromRows (1 : Matrix κ κ ℝ) A
  have hL₁_conj : L₁ᴴ = Matrix.fromCols (1 : Matrix κ κ ℝ) A := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.conjTranspose_one, hA_herm]
  have hblk₁ : L₁ * A⁻¹ * L₁ᴴ = Matrix.fromBlocks A⁻¹ (1 : Matrix κ κ ℝ) 1 A := by
    rw [hL₁_conj]
    ext (i | i) (j | j)
    · simp [L₁, Matrix.mul_apply, Matrix.one_apply]
    · have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
      simpa [L₁, Matrix.mul_apply] using congr_fun (congr_fun hAinvA i) j
    · have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
      simpa [L₁, Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hAAinv i) j
    · have hAA : A * A⁻¹ * A = A := by rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mul]
      simpa [L₁, Matrix.mul_apply] using congr_fun (congr_fun hAA i) j
  have hpsd₁ : (Matrix.fromBlocks A⁻¹ (1 : Matrix κ κ ℝ) 1 A).PosSemidef := by
    rw [← hblk₁]
    exact hAinv_psd.mul_mul_conjTranspose_same L₁
  let L₂ : Matrix (κ ⊕ κ) κ ℝ := Matrix.fromRows (0 : Matrix κ κ ℝ) 1
  have hL₂_conj : L₂ᴴ = Matrix.fromCols (0 : Matrix κ κ ℝ) 1 := by
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
  have hblk₂ : L₂ * (B - A) * L₂ᴴ = Matrix.fromBlocks (0 : Matrix κ κ ℝ) 0 0 (B - A) := by
    rw [hL₂_conj]
    ext (i | i) (j | j) <;> simp [L₂]
  have hpsd₂ : (Matrix.fromBlocks (0 : Matrix κ κ ℝ) 0 0 (B - A)).PosSemidef := by
    rw [← hblk₂]
    exact hsub.mul_mul_conjTranspose_same L₂
  have hsum : Matrix.fromBlocks A⁻¹ (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ)ᴴ B =
      Matrix.fromBlocks A⁻¹ 1 1 A + Matrix.fromBlocks 0 0 0 (B - A) := by
    rw [Matrix.conjTranspose_one, Matrix.fromBlocks_add]
    ext (i | i) (j | j) <;> simp
  have hpsd_sum :
      (Matrix.fromBlocks A⁻¹ (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ)ᴴ B).PosSemidef := by
    rw [hsum]
    exact hpsd₁.add hpsd₂
  have hBinv_herm : B⁻¹.IsHermitian := hB.inv.isHermitian
  have hPBP : B⁻¹ * B * B⁻¹ = B⁻¹ := by
    rw [Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mul]
  have hschur := hpsd_sum.schur_complement₂₂ hBinv_herm hPBP
  simpa [Matrix.conjTranspose_one] using hschur

/-- Quadratic-form Loewner monotonicity: if `A` and `B` are positive definite with `B - A` positive
semidefinite, then `x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x)`. -/
theorem dotProduct_inv_mulVec_le_of_posSemidef_sub {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℝ} (hA : A.PosDef) (hB : B.PosDef) (hsub : (B - A).PosSemidef)
    (x : κ → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have h := (posSemidef_inv_sub_inv hA hB hsub).dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h
  linarith

private lemma mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (w : κ → ℝ) (y : ι → ℝ) :
    (X *ᵥ w) ⬝ᵥ y = w ⬝ᵥ (Xᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Weighted orthogonal projection comparison across nested column spaces (Appendix E):
if `col(X₁) ⊆ col(X₂)` and `D` is symmetric positive semidefinite with `X₁ᵀ * D * X₁` and
`X₂ᵀ * D * X₂` positive definite, then `u ⬝ᵥ (Q₁ *ᵥ u) ≤ u ⬝ᵥ (Q₂ *ᵥ u)` for all `u`, where
`Q_k = X_k * (X_kᵀ * D * X_k)⁻¹ * X_kᵀ`. -/
theorem dotProduct_proj_le_of_range_le {ι κ₁ κ₂ : Type*}
    [Fintype ι] [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    {D : Matrix ι ι ℝ} (hD_sym : D.IsSymm) (hD_psd : D.PosSemidef)
    {X₁ : Matrix ι κ₁ ℝ} {X₂ : Matrix ι κ₂ ℝ}
    (hrange : LinearMap.range X₁.mulVecLin ≤ LinearMap.range X₂.mulVecLin)
    (hM₁ : (X₁ᵀ * D * X₁).PosDef) (hM₂ : (X₂ᵀ * D * X₂).PosDef) (u : ι → ℝ) :
    u ⬝ᵥ ((X₁ * (X₁ᵀ * D * X₁)⁻¹ * X₁ᵀ) *ᵥ u) ≤
      u ⬝ᵥ ((X₂ * (X₂ᵀ * D * X₂)⁻¹ * X₂ᵀ) *ᵥ u) := by
  classical
  have hcol : ∀ k : κ₁, ∃ r : κ₂ → ℝ, X₂ *ᵥ r = X₁ *ᵥ Pi.single k 1 :=
    fun k ↦ hrange ⟨Pi.single k 1, rfl⟩
  let R : Matrix κ₂ κ₁ ℝ := Matrix.of fun j k ↦ Classical.choose (hcol k) j
  have hXR : X₂ * R = X₁ := by
    ext i k
    have hk := congr_fun (Classical.choose_spec (hcol k)) i
    simpa [R, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hk
  let M₁ : Matrix κ₁ κ₁ ℝ := X₁ᵀ * D * X₁
  let M₂ : Matrix κ₂ κ₂ ℝ := X₂ᵀ * D * X₂
  have hM₁_unit : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁.det_pos.ne'
  have hM₂_unit : IsUnit M₂.det := isUnit_iff_ne_zero.mpr hM₂.det_pos.ne'
  let z₁ : κ₁ → ℝ := M₁⁻¹ *ᵥ (X₁ᵀ *ᵥ u)
  let z₂ : κ₂ → ℝ := M₂⁻¹ *ᵥ (X₂ᵀ *ᵥ u)
  have hz₁ : M₁ *ᵥ z₁ = X₁ᵀ *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₁ hM₁_unit, Matrix.one_mulVec]
  have hz₂ : M₂ *ᵥ z₂ = X₂ᵀ *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₂ hM₂_unit, Matrix.one_mulVec]
  let v₁ : ι → ℝ := X₁ *ᵥ z₁
  let v₂ : ι → ℝ := X₂ *ᵥ z₂
  have hq₁ : u ⬝ᵥ ((X₁ * M₁⁻¹ * X₁ᵀ) *ᵥ u) = v₁ ⬝ᵥ (D *ᵥ v₁) := by
    calc
      u ⬝ᵥ ((X₁ * M₁⁻¹ * X₁ᵀ) *ᵥ u)
        = u ⬝ᵥ v₁ := by
            dsimp only [v₁, z₁]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = v₁ ⬝ᵥ u := dotProduct_comm _ _
      _ = z₁ ⬝ᵥ (X₁ᵀ *ᵥ u) := mulVec_dotProduct X₁ z₁ u
      _ = z₁ ⬝ᵥ (M₁ *ᵥ z₁) := by rw [hz₁]
      _ = z₁ ⬝ᵥ (X₁ᵀ *ᵥ (D *ᵥ (X₁ *ᵥ z₁))) := by
            dsimp only [M₁]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (X₁ *ᵥ z₁) ⬝ᵥ (D *ᵥ (X₁ *ᵥ z₁)) := (mulVec_dotProduct X₁ z₁ (D *ᵥ (X₁ *ᵥ z₁))).symm
  have hq₂ : u ⬝ᵥ ((X₂ * M₂⁻¹ * X₂ᵀ) *ᵥ u) = v₂ ⬝ᵥ (D *ᵥ v₂) := by
    calc
      u ⬝ᵥ ((X₂ * M₂⁻¹ * X₂ᵀ) *ᵥ u)
        = u ⬝ᵥ v₂ := by
            dsimp only [v₂, z₂]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = v₂ ⬝ᵥ u := dotProduct_comm _ _
      _ = z₂ ⬝ᵥ (X₂ᵀ *ᵥ u) := mulVec_dotProduct X₂ z₂ u
      _ = z₂ ⬝ᵥ (M₂ *ᵥ z₂) := by rw [hz₂]
      _ = z₂ ⬝ᵥ (X₂ᵀ *ᵥ (D *ᵥ (X₂ *ᵥ z₂))) := by
            dsimp only [M₂]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (X₂ *ᵥ z₂) ⬝ᵥ (D *ᵥ (X₂ *ᵥ z₂)) := (mulVec_dotProduct X₂ z₂ (D *ᵥ (X₂ *ᵥ z₂))).symm
  have hv₁_eq : v₁ = X₂ *ᵥ (R *ᵥ z₁) := by
    rw [Matrix.mulVec_mulVec, hXR]
  have hcross₁₂ : v₁ ⬝ᵥ (D *ᵥ v₂) = v₁ ⬝ᵥ (D *ᵥ v₁) := by
    calc
      v₁ ⬝ᵥ (D *ᵥ v₂)
        = (X₂ *ᵥ (R *ᵥ z₁)) ⬝ᵥ (D *ᵥ (X₂ *ᵥ z₂)) := by rw [hv₁_eq]
      _ = (R *ᵥ z₁) ⬝ᵥ (M₂ *ᵥ z₂) := by
          rw [mulVec_dotProduct]
          dsimp only [M₂]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (R *ᵥ z₁) ⬝ᵥ (X₂ᵀ *ᵥ u) := by rw [hz₂]
      _ = (X₂ *ᵥ (R *ᵥ z₁)) ⬝ᵥ u := (mulVec_dotProduct X₂ (R *ᵥ z₁) u).symm
      _ = u ⬝ᵥ v₁ := by rw [← hv₁_eq, dotProduct_comm]
      _ = v₁ ⬝ᵥ (D *ᵥ v₁) := by
          have h1 : u ⬝ᵥ ((X₁ * M₁⁻¹ * X₁ᵀ) *ᵥ u) = u ⬝ᵥ v₁ := by
            dsimp only [v₁, z₁]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [← h1, hq₁]
  have hcross₂₁ : v₂ ⬝ᵥ (D *ᵥ v₁) = v₁ ⬝ᵥ (D *ᵥ v₁) := by
    have hsym : v₂ ⬝ᵥ (D *ᵥ v₁) = v₁ ⬝ᵥ (D *ᵥ v₂) := by
      rw [dotProduct_comm v₂ (D *ᵥ v₁), mulVec_dotProduct D v₁ v₂, hD_sym.eq]
    rw [hsym, hcross₁₂]
  have hdiff_nn : 0 ≤ (v₂ - v₁) ⬝ᵥ (D *ᵥ (v₂ - v₁)) := by
    simpa using hD_psd.dotProduct_mulVec_nonneg (v₂ - v₁)
  have hexp : (v₂ - v₁) ⬝ᵥ (D *ᵥ (v₂ - v₁)) =
      v₂ ⬝ᵥ (D *ᵥ v₂) - v₂ ⬝ᵥ (D *ᵥ v₁) - v₁ ⬝ᵥ (D *ᵥ v₂) + v₁ ⬝ᵥ (D *ᵥ v₁) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    ring
  rw [hq₁, hq₂]
  linarith

end MatrixLoewnerHelpers

/-! ### Part 2: Fay--Herriot Shrinkage, WLS, BLUP, and Prasad--Rao MSE Terms -/

section FayHerriotDefinitions

/-- Full-data Fay--Herriot shrinkage factor `γ_i = σ^2 / (σ^2 + d_i)`. -/
def fhShrinkage {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) : ℝ :=
  σsq / (σsq + d i)

lemma fhShrinkage_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) :
    fhShrinkage σsq d i = σsq / (σsq + d i) := by rfl

/-- Thinned-data Fay--Herriot shrinkage factor `γ_i(ε) = σ^2 / (σ^2 + d_i / ε)`. -/
def fhThinShrinkage {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) : ℝ :=
  σsq / (σsq + d i / ε)

lemma fhThinShrinkage_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    fhThinShrinkage σsq d ε i = σsq / (σsq + d i / ε) := by rfl

@[simp]
lemma fhThinShrinkage_one {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) :
    fhThinShrinkage σsq d 1 i = fhShrinkage σsq d i := by
  simp [fhThinShrinkage_def, fhShrinkage_def]

lemma fhThinShrinkage_eq_mul {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (i : Fin m) :
    fhThinShrinkage σsq d ε i = (ε * σsq) / (ε * σsq + d i) := by
  rw [fhThinShrinkage_def]
  field_simp [hε]

lemma one_sub_fhThinShrinkage {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    1 - fhThinShrinkage σsq d ε i = (d i / ε) / (σsq + d i / ε) := by
  rw [fhThinShrinkage_def]
  have hden : σsq + d i / ε ≠ 0 := (add_pos_of_pos_of_nonneg hσ (div_nonneg (hd i) hε.le)).ne'
  rw [one_sub_div hden, add_sub_cancel_left]

lemma one_sub_fhThinShrinkage_eq_div {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    1 - fhThinShrinkage σsq d ε i = d i / (ε * σsq + d i) := by
  rw [one_sub_fhThinShrinkage hσ hd hε i]
  field_simp [hε.ne']

lemma one_sub_fhShrinkage {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) (i : Fin m) :
    1 - fhShrinkage σsq d i = d i / (σsq + d i) := by
  simpa using one_sub_fhThinShrinkage hσ hd one_pos i

lemma fhShrinkage_pos {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) (i : Fin m) :
    0 < fhShrinkage σsq d i := by
  have hden : 0 < σsq + d i := by linarith [hd i]
  exact div_pos hσ hden

lemma fhShrinkage_lt_one {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 < d j) (i : Fin m) :
    fhShrinkage σsq d i < 1 := by
  have hden : 0 < σsq + d i := by linarith [hd i]
  rw [fhShrinkage_def, div_lt_one hden]
  linarith [hd i]

lemma fhThinShrinkage_pos {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    0 < fhThinShrinkage σsq d ε i := by
  have hden : 0 < σsq + d i / ε := add_pos_of_pos_of_nonneg hσ (div_nonneg (hd i) hε.le)
  exact div_pos hσ hden

lemma fhThinShrinkage_lt_one {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 < d j) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    fhThinShrinkage σsq d ε i < 1 := by
  have hd_pos : 0 < d i / ε := div_pos (hd i) hε
  have hden : 0 < σsq + d i / ε := by linarith
  rw [fhThinShrinkage_def, div_lt_one hden]
  linarith

/-- Strict shrinkage monotonicity in `ε`: for `0 < ε₁ < ε₂`, `γ_i(ε₁) < γ_i(ε₂)`. -/
lemma fhThinShrinkage_strictMonoOn {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 < d j) (i : Fin m) :
    StrictMonoOn (fun ε ↦ fhThinShrinkage σsq d ε i) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have hε₁_pos : 0 < ε₁ := hε₁
  have hε₂_pos : 0 < ε₂ := hε₂
  have hdiv : d i / ε₂ < d i / ε₁ := div_lt_div_of_pos_left (hd i) hε₁_pos hlt
  have hden₂ : 0 < σsq + d i / ε₂ := add_pos hσ (div_pos (hd i) hε₂_pos)
  exact div_lt_div_of_pos_left hσ hden₂ (by linarith)

/-- For `ε ∈ (0, 1)`, the thinned shrinkage factor `γ_i(ε)` is strictly smaller than the
full-data shrinkage factor `γ_i`. -/
lemma fhThinShrinkage_lt_fhShrinkage {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 < d j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin m) :
    fhThinShrinkage σsq d ε i < fhShrinkage σsq d i := by
  rw [← fhThinShrinkage_one σsq d i]
  exact fhThinShrinkage_strictMonoOn hσ hd i hε0 (by norm_num) hε1

/-- Diagonal precision weight matrix `D(ε) = diag((σ^2 + d_j / ε)⁻¹)`. -/
def fhWeightMatrix {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j ↦ (σsq + d j / ε)⁻¹

lemma fhWeightMatrix_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    fhWeightMatrix σsq d ε = Matrix.diagonal fun j ↦ (σsq + d j / ε)⁻¹ := by rfl

@[simp]
lemma fhWeightMatrix_apply {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i j : Fin m) :
    fhWeightMatrix σsq d ε i j = if i = j then (σsq + d i / ε)⁻¹ else 0 := by
  simp [fhWeightMatrix, Matrix.diagonal_apply]

lemma fhWeightMatrix_isSymm {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    (fhWeightMatrix σsq d ε).IsSymm :=
  Matrix.isSymm_diagonal _

lemma fhWeightMatrix_posSemidef {m : ℕ} {σsq : ℝ} (hσ : 0 ≤ σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 ≤ ε) :
    (fhWeightMatrix σsq d ε).PosSemidef := by
  rw [fhWeightMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro j
  exact inv_nonneg.mpr (add_nonneg hσ (div_nonneg (hd j) hε))

lemma fhWeightMatrix_posDef {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) :
    (fhWeightMatrix σsq d ε).PosDef := by
  rw [fhWeightMatrix_def, Matrix.posDef_diagonal_iff]
  intro j
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg hσ (div_nonneg (hd j) hε.le))

lemma fhWeightMatrix_sub_posSemidef {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) :
    (fhWeightMatrix σsq d ε₂ - fhWeightMatrix σsq d ε₁).PosSemidef := by
  have heq : fhWeightMatrix σsq d ε₂ - fhWeightMatrix σsq d ε₁ =
      Matrix.diagonal fun j ↦ (σsq + d j / ε₂)⁻¹ - (σsq + d j / ε₁)⁻¹ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  intro j
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hε₁₂
  have hdiv : d j / ε₂ ≤ d j / ε₁ := by
    rcases eq_or_lt_of_le (hd j) with h0 | hpos
    · simp [← h0]
    · exact div_le_div_of_nonneg_left hpos.le hε₁ hε₁₂
  have hden₂ : 0 < σsq + d j / ε₂ := add_pos_of_pos_of_nonneg hσ (div_nonneg (hd j) hε₂.le)
  exact sub_nonneg.mpr (inv_anti₀ hden₂ (by linarith))

/-- Weighted design information matrix `M(ε) = Xᵀ D(ε) X`. -/
def fhPrecisionMatrix {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * fhWeightMatrix σsq d ε * X

lemma fhPrecisionMatrix_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) :
    fhPrecisionMatrix X σsq d ε = Xᵀ * fhWeightMatrix σsq d ε * X := by rfl

lemma fhPrecisionMatrix_isSymm {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) :
    (fhPrecisionMatrix X σsq d ε).IsSymm := by
  rw [Matrix.IsSymm, fhPrecisionMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
    (fhWeightMatrix_isSymm σsq d ε).eq, Matrix.transpose_transpose, Matrix.mul_assoc]

lemma fhPrecisionMatrix_posDef {m p : ℕ} {X : Matrix (Fin m) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) :
    (fhPrecisionMatrix X σsq d ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (fhPrecisionMatrix_isSymm X σsq d ε) fun v hv ↦ ?_
  have hXv : X *ᵥ v ≠ 0 := fun h0 ↦ hv (hX (by simpa using h0))
  have hdot : star v ⬝ᵥ (fhPrecisionMatrix X σsq d ε *ᵥ v) =
      star (X *ᵥ v) ⬝ᵥ (fhWeightMatrix σsq d ε *ᵥ (X *ᵥ v)) := by
    simp only [fhPrecisionMatrix, star_trivial, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]
  exact (fhWeightMatrix_posDef hσ hd hε).dotProduct_mulVec_pos hXv

lemma fhPrecisionMatrix_sub_posSemidef {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) :
    (fhPrecisionMatrix X σsq d ε₂ - fhPrecisionMatrix X σsq d ε₁).PosSemidef := by
  have heq : fhPrecisionMatrix X σsq d ε₂ - fhPrecisionMatrix X σsq d ε₁ =
      Xᵀ * (fhWeightMatrix σsq d ε₂ - fhWeightMatrix σsq d ε₁) * X := by
    simp only [fhPrecisionMatrix, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  have h := (fhWeightMatrix_sub_posSemidef hσ hd hε₁ hε₁₂).mul_mul_conjTranspose_same Xᵀ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h

/-- Weighted least-squares (WLS) regression estimator
`betaTilde(z) = (Xᵀ D(ε) X)⁻¹ Xᵀ D(ε) z`. -/
def fhWlsEstimate {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (z : Fin m → ℝ) : Fin p → ℝ :=
  (fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ (Xᵀ *ᵥ (fhWeightMatrix σsq d ε *ᵥ z))

lemma fhWlsEstimate_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (z : Fin m → ℝ) :
    fhWlsEstimate X σsq d ε z =
      (fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ (Xᵀ *ᵥ (fhWeightMatrix σsq d ε *ᵥ z)) := by rfl

@[fun_prop]
lemma measurable_fhWlsEstimate {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) :
    Measurable (fhWlsEstimate X σsq d ε) := by
  have heq : fhWlsEstimate X σsq d ε =
      ((fhPrecisionMatrix X σsq d ε)⁻¹ * (Xᵀ * fhWeightMatrix σsq d ε)).mulVecLin := by
    ext z i
    simp only [fhWlsEstimate, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [heq]
  exact LinearMap.continuous_of_finiteDimensional _ |>.measurable

lemma fhWlsEstimate_add_mulVec {m p : ℕ} {X : Matrix (Fin m) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) (β : Fin p → ℝ) (ξ : Fin m → ℝ) :
    fhWlsEstimate X σsq d ε (X *ᵥ β + ξ) = β + fhWlsEstimate X σsq d ε ξ := by
  have hM := fhPrecisionMatrix_posDef hX hσ hd hε
  have hunit : IsUnit (fhPrecisionMatrix X σsq d ε).det :=
    isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  simp only [fhWlsEstimate, Matrix.mulVec_add]
  have hcancel : (fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ
      (Xᵀ *ᵥ (fhWeightMatrix σsq d ε *ᵥ (X *ᵥ β))) = β := by
    calc
      (fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ
          (Xᵀ *ᵥ (fhWeightMatrix σsq d ε *ᵥ (X *ᵥ β)))
        = (fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ (fhPrecisionMatrix X σsq d ε *ᵥ β) := by
            simp only [fhPrecisionMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = β := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hcancel]

/-- Known-parameter Fay--Herriot posterior mean estimator
`thetaTilde_i = γ_i(ε) z_i + (1 - γ_i(ε)) x_iᵀ β`. -/
def fhKnownPosteriorMean {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  fhThinShrinkage σsq d ε i * z i + (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ β) i

lemma fhKnownPosteriorMean_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    fhKnownPosteriorMean X β σsq d ε z i =
      fhThinShrinkage σsq d ε i * z i + (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ β) i := by rfl

@[fun_prop]
lemma measurable_fhKnownPosteriorMean {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (β : Fin p → ℝ) (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    Measurable (fhKnownPosteriorMean X β σsq d ε) := by
  rw [measurable_pi_iff]
  intro i
  change Measurable fun z : Fin m → ℝ ↦
    fhThinShrinkage σsq d ε i * z i + (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ β) i
  fun_prop

/-- Estimated-`β` (known-`σ^2`) Fay--Herriot BLUP estimator
`thetaTilde_i^BLUP = γ_i(ε) z_i + (1 - γ_i(ε)) x_iᵀ betaTilde(z)`. -/
def fhBlupEstimate {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  fhThinShrinkage σsq d ε i * z i +
    (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ fhWlsEstimate X σsq d ε z) i

lemma fhBlupEstimate_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    fhBlupEstimate X σsq d ε z i =
      fhThinShrinkage σsq d ε i * z i +
        (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ fhWlsEstimate X σsq d ε z) i := by rfl

@[fun_prop]
lemma measurable_fhBlupEstimate {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) :
    Measurable (fhBlupEstimate X σsq d ε) := by
  rw [measurable_pi_iff]
  intro i
  change Measurable fun z : Fin m → ℝ ↦
    fhThinShrinkage σsq d ε i * z i +
      (1 - fhThinShrinkage σsq d ε i) * (X *ᵥ fhWlsEstimate X σsq d ε z) i
  have hrow : Measurable fun z : Fin m → ℝ ↦ (X *ᵥ fhWlsEstimate X σsq d ε z) i := by
    have hmul : (fun z : Fin m → ℝ ↦ (X *ᵥ fhWlsEstimate X σsq d ε z) i) =
        fun z : Fin m → ℝ ↦ ∑ k : Fin p, X i k * fhWlsEstimate X σsq d ε z k := by
      ext z
      simp [Matrix.mulVec, dotProduct]
    rw [hmul]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp (measurable_fhWlsEstimate X σsq d ε))
  exact (measurable_const.mul (measurable_pi_apply i)).add (measurable_const.mul hrow)

/-- Prasad--Rao prediction-variance term `g_{1i}(ε) = γ_i(ε) (d_i / ε)`. -/
def fhPrasadRaoG1 {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) : ℝ :=
  fhThinShrinkage σsq d ε i * (d i / ε)

lemma fhPrasadRaoG1_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    fhPrasadRaoG1 σsq d ε i = fhThinShrinkage σsq d ε i * (d i / ε) := by rfl

lemma fhPrasadRaoG1_eq_div {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) (d : Fin m → ℝ)
    {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    fhPrasadRaoG1 σsq d ε i = (σsq * d i) / (ε * σsq + d i) := by
  rw [fhPrasadRaoG1_def, fhThinShrinkage_eq_mul σsq d hε.ne' i]
  field_simp [hε.ne']

lemma fhPrasadRaoG1_eq_var_comb {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    fhThinShrinkage σsq d ε i ^ 2 * (d i / ε) +
      (1 - fhThinShrinkage σsq d ε i) ^ 2 * σsq = fhPrasadRaoG1 σsq d ε i := by
  rw [one_sub_fhThinShrinkage_eq_div hσ hd hε i, fhThinShrinkage_eq_mul σsq d hε.ne' i,
    fhPrasadRaoG1_eq_div hσ d hε i]
  have hden : ε * σsq + d i ≠ 0 := (add_pos_of_pos_of_nonneg (mul_pos hε hσ) (hd i)).ne'
  field_simp [hden, hε.ne']

/-- Prasad--Rao parameter-estimation MSE term
`g_{2i}(ε) = (1 - γ_i(ε))^2 x_iᵀ [∑_j (σ^2 + d_j / ε)⁻¹ x_j x_jᵀ]⁻¹ x_i`. -/
def fhPrasadRaoG2 {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) : ℝ :=
  (1 - fhThinShrinkage σsq d ε i) ^ 2 *
    ((X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ X i))

lemma fhPrasadRaoG2_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    fhPrasadRaoG2 X σsq d ε i = (1 - fhThinShrinkage σsq d ε i) ^ 2 *
      ((X i) ⬝ᵥ ((fhPrecisionMatrix X σsq d ε)⁻¹ *ᵥ X i)) := by rfl

lemma fhPrasadRaoG2_nonneg {m p : ℕ} {X : Matrix (Fin m) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    0 ≤ fhPrasadRaoG2 X σsq d ε i := by
  rw [fhPrasadRaoG2_def]
  refine mul_nonneg (sq_nonneg _) ?_
  simpa using (fhPrecisionMatrix_posDef hX hσ hd hε).inv.posSemidef.dotProduct_mulVec_nonneg
    (X i)

lemma fhPrasadRaoG2_pos {m p : ℕ} {X : Matrix (Fin m) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 < d j) {ε : ℝ} (hε : 0 < ε) {i : Fin m} (hxi : X i ≠ 0) :
    0 < fhPrasadRaoG2 X σsq d ε i := by
  rw [fhPrasadRaoG2_def]
  refine mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr
    (fhThinShrinkage_lt_one hσ hd hε i).ne')) ?_
  simpa using (fhPrecisionMatrix_posDef hX hσ (fun j ↦ (hd j).le) hε).inv.dotProduct_mulVec_pos hxi

lemma fhPrasadRaoG2_eq_diag {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (σsq : ℝ)
    (d : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    fhPrasadRaoG2 X σsq d ε i = (1 - fhThinShrinkage σsq d ε i) ^ 2 *
      (X * (fhPrecisionMatrix X σsq d ε)⁻¹ * Xᵀ) i i := by
  rw [fhPrasadRaoG2_def]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Scalar precision sum `w(ε) = ∑_j (σ^2 + d_j / ε)⁻¹` for the intercept-only model. -/
def fhScalarWeightSum {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) : ℝ :=
  ∑ j : Fin m, (σsq + d j / ε)⁻¹

lemma fhScalarWeightSum_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    fhScalarWeightSum σsq d ε = ∑ j : Fin m, (σsq + d j / ε)⁻¹ := by rfl

lemma fhScalarWeightSum_pos {m : ℕ} (hm : 0 < m) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) :
    0 < fhScalarWeightSum σsq d ε := by
  rw [fhScalarWeightSum_def]
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg hσ (div_nonneg (hd j) hε.le))

/-- Intercept-only simplification (Proposition 3.5): when `X = 1_m` (`m ≥ 1`),
`g_{2i}(ε) = (1 - γ_i(ε))^2 / w(ε)`. -/
theorem fhPrasadRaoG2_intercept {m : ℕ} (hm : 0 < m) {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    fhPrasadRaoG2 (Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : ℝ)) σsq d ε i =
      (1 - fhThinShrinkage σsq d ε i) ^ 2 / fhScalarWeightSum σsq d ε := by
  let X : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : ℝ)
  have hw_pos : 0 < fhScalarWeightSum σsq d ε := fhScalarWeightSum_pos hm hσ hd hε
  have hM : fhPrecisionMatrix X σsq d ε =
      Matrix.diagonal (fun _ : Fin 1 ↦ fhScalarWeightSum σsq d ε) := by
    ext a b
    fin_cases a
    fin_cases b
    simp [fhPrecisionMatrix, fhScalarWeightSum, X, Matrix.mul_apply]
  let u : (Fin 1 → ℝ)ˣ :=
    ⟨fun _ ↦ fhScalarWeightSum σsq d ε, fun _ ↦ (fhScalarWeightSum σsq d ε)⁻¹,
      by ext; simp [hw_pos.ne'], by ext; simp [hw_pos.ne']⟩
  have hrinv : Ring.inverse (fun _ : Fin 1 ↦ fhScalarWeightSum σsq d ε) =
      fun _ : Fin 1 ↦ (fhScalarWeightSum σsq d ε)⁻¹ :=
    Ring.inverse_unit u
  have hMinv : (fhPrecisionMatrix X σsq d ε)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (fhScalarWeightSum σsq d ε)⁻¹) := by
    rw [hM, Matrix.inv_diagonal, hrinv]
  rw [fhPrasadRaoG2_def, div_eq_mul_inv]
  congr 1
  simp [X, hMinv, dotProduct, Matrix.mulVec]

/-- **Proposition 8.1 (Appendix E):** For nested full-rank Fay--Herriot models
`col(X₁) ⊆ col(X₂)` with fixed `σ^2 > 0`, the `g_{2i}` terms are non-decreasing in model
dimension: `g_{2i}(X₁, σ^2, d, ε) ≤ g_{2i}(X₂, σ^2, d, ε)`. -/
theorem fhPrasadRaoG2_mono_of_range_le {m p₁ p₂ : ℕ}
    {X₁ : Matrix (Fin m) (Fin p₁) ℝ} {X₂ : Matrix (Fin m) (Fin p₂) ℝ}
    (hX₁ : Function.Injective X₁.mulVec) (hX₂ : Function.Injective X₂.mulVec)
    (hrange : LinearMap.range X₁.mulVecLin ≤ LinearMap.range X₂.mulVecLin)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    fhPrasadRaoG2 X₁ σsq d ε i ≤ fhPrasadRaoG2 X₂ σsq d ε i := by
  have hproj := dotProduct_proj_le_of_range_le
    (fhWeightMatrix_isSymm σsq d ε) (fhWeightMatrix_posSemidef hσ.le hd hε.le)
    hrange (fhPrecisionMatrix_posDef hX₁ hσ hd hε) (fhPrecisionMatrix_posDef hX₂ hσ hd hε)
    (Pi.single i 1)
  have hdiag₁ : (Pi.single i (1 : ℝ) : Fin m → ℝ) ⬝ᵥ
      ((X₁ * (fhPrecisionMatrix X₁ σsq d ε)⁻¹ * X₁ᵀ) *ᵥ Pi.single i 1) =
      (X₁ * (fhPrecisionMatrix X₁ σsq d ε)⁻¹ * X₁ᵀ) i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag₂ : (Pi.single i (1 : ℝ) : Fin m → ℝ) ⬝ᵥ
      ((X₂ * (fhPrecisionMatrix X₂ σsq d ε)⁻¹ * X₂ᵀ) *ᵥ Pi.single i 1) =
      (X₂ * (fhPrecisionMatrix X₂ σsq d ε)⁻¹ * X₂ᵀ) i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [fhPrasadRaoG2_eq_diag, fhPrasadRaoG2_eq_diag]
  rw [← fhPrecisionMatrix_def, ← fhPrecisionMatrix_def] at hproj
  rw [hdiag₁, hdiag₂] at hproj
  exact mul_le_mul_of_nonneg_left hproj (sq_nonneg _)

end FayHerriotDefinitions

/-! ### Part 3: Orthogonal Projection Matrix and Moran Operator (Section 6.1) -/

section MoranOperator

/-- Orthogonal projection matrix `P_X = X (Xᵀ X)⁻¹ Xᵀ` onto the column space of `X`. -/
def projectionMatrix {m q : ℕ} (X : Matrix (Fin m) (Fin q) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X * (Xᵀ * X)⁻¹ * Xᵀ

lemma projectionMatrix_def {m q : ℕ} (X : Matrix (Fin m) (Fin q) ℝ) :
    projectionMatrix X = X * (Xᵀ * X)⁻¹ * Xᵀ := by rfl

lemma projectionMatrix_transpose {m q : ℕ} (X : Matrix (Fin m) (Fin q) ℝ) :
    (projectionMatrix X)ᵀ = projectionMatrix X := by
  have hsym : (Xᵀ * X).IsSymm := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  rw [projectionMatrix, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hsym.eq, Matrix.mul_assoc]

private lemma isUnit_transpose_mul_self_of_injective {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) :
    IsUnit (Xᵀ * X).det := by
  have hsym : (Xᵀ * X).IsSymm := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have hpos : (Xᵀ * X).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv ↦ ?_
    have hXv : X *ᵥ v ≠ 0 := fun h0 ↦ hv (hX (by simpa using h0))
    have hdot : star v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
      simp [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hdot]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hXv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact isUnit_iff_ne_zero.mpr hpos.det_pos.ne'

lemma projectionMatrix_mul {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) :
    projectionMatrix X * X = X := by
  have hu := isUnit_transpose_mul_self_of_injective hX
  rw [projectionMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (Xᵀ * X) hu, Matrix.mul_one]

lemma one_sub_projectionMatrix_mul {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) :
    (1 - projectionMatrix X) * X = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, projectionMatrix_mul hX, sub_self]

lemma projectionMatrix_mul_self {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) :
    projectionMatrix X * projectionMatrix X = projectionMatrix X := by
  calc
    projectionMatrix X * projectionMatrix X
      = (projectionMatrix X * X) * (Xᵀ * X)⁻¹ * Xᵀ := by
        simp only [projectionMatrix, Matrix.mul_assoc]
    _ = X * (Xᵀ * X)⁻¹ * Xᵀ := by rw [projectionMatrix_mul hX]
    _ = projectionMatrix X := rfl

/-- Moran spatial autocorrelation operator `G = (I - P_X) A (I - P_X)` orthogonal to `X`. -/
def moranOperator {m q : ℕ} (X : Matrix (Fin m) (Fin q) ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - projectionMatrix X) * A * (1 - projectionMatrix X)

lemma moranOperator_def {m q : ℕ} (X : Matrix (Fin m) (Fin q) ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    moranOperator X A = (1 - projectionMatrix X) * A * (1 - projectionMatrix X) := by rfl

lemma moranOperator_transpose {m q : ℕ} (X : Matrix (Fin m) (Fin q) ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A) :
    (moranOperator X A)ᵀ = moranOperator X A := by
  have h1p : (1 - projectionMatrix X)ᵀ = 1 - projectionMatrix X := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, projectionMatrix_transpose]
  rw [moranOperator, Matrix.transpose_mul, Matrix.transpose_mul, h1p, hA, Matrix.mul_assoc]

lemma moranOperator_mul_eq_zero {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) (A : Matrix (Fin m) (Fin m) ℝ) :
    moranOperator X A * X = 0 := by
  rw [moranOperator, Matrix.mul_assoc, one_sub_projectionMatrix_mul hX, Matrix.mul_zero]

lemma transpose_mul_moranOperator_eq_zero {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) (A : Matrix (Fin m) (Fin m) ℝ) :
    Xᵀ * moranOperator X A = 0 := by
  have h1p : Xᵀ * (1 - projectionMatrix X) = 0 := by
    have ht := congrArg Matrix.transpose (one_sub_projectionMatrix_mul hX)
    rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      projectionMatrix_transpose, Matrix.transpose_zero] at ht
  rw [moranOperator, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1p, Matrix.zero_mul,
    Matrix.zero_mul]

/-- Any eigenvector `v` of the Moran operator `G = (I - P_X) A (I - P_X)` with nonzero eigenvalue
`lam ≠ 0` is orthogonal to the column space of `X` (`Xᵀ *ᵥ v = 0`). -/
theorem moranOperator_eigenvector_orthogonal {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) (A : Matrix (Fin m) (Fin m) ℝ)
    {v : Fin m → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : moranOperator X A *ᵥ v = lam • v) :
    Xᵀ *ᵥ v = 0 := by
  have h0 : Xᵀ *ᵥ (moranOperator X A *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, transpose_mul_moranOperator_eq_zero hX A, Matrix.zero_mulVec]
  rw [heig, Matrix.mulVec_smul] at h0
  exact (smul_eq_zero.mp h0).resolve_left hlam

/-- For the intercept-only design matrix `X = 1_m` (`m ≥ 1`), `I_m - P_{1_m}` coincides with
the centering projection matrix `centeringMatrix m`. -/
lemma one_sub_projectionMatrix_intercept_eq_centeringMatrix {m : ℕ} (hm : 0 < m) :
    1 - projectionMatrix (Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : ℝ)) =
      centeringMatrix m := by
  let X : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : ℝ)
  have hXX : Xᵀ * X = Matrix.diagonal (fun _ : Fin 1 ↦ (m : ℝ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [X, Matrix.mul_apply]
  let u : (Fin 1 → ℝ)ˣ :=
    ⟨fun _ ↦ (m : ℝ), fun _ ↦ (m : ℝ)⁻¹, by ext; simp [hm.ne'], by ext; simp [hm.ne']⟩
  have hrinv : Ring.inverse (fun _ : Fin 1 ↦ (m : ℝ)) = fun _ : Fin 1 ↦ (m : ℝ)⁻¹ :=
    Ring.inverse_unit u
  have hinv : (Xᵀ * X)⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (m : ℝ)⁻¹) := by
    rw [hXX, Matrix.inv_diagonal, hrinv]
  ext i j
  simp only [projectionMatrix, hinv, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Fin.sum_univ_one, ↓reduceIte, Matrix.transpose_apply,
    Matrix.of_apply, X, centeringMatrix_apply]
  ring

end MoranOperator

end Papers.arxiv_2604_04141
