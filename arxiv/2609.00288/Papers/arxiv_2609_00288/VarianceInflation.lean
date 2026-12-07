/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Storror Carter, "Parameterising
   Gaussian Graphical Models", arXiv:2609.00288 (v1), https://arxiv.org/abs/2609.00288v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_00288.Parameterisations
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.Moments.Variance
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Variance Inflation Factors and the `(\sigma^2, \Delta)` Precision Decomposition

This module formalizes Section 4, the conditional-variance and
partial-correlation interpretations of Sections 3–4, and the precision-matrix decomposition
Eq. (3) from Jack Storror Carter, *Parameterising Gaussian Graphical Models*
(`arXiv:2609.00288v1`):

1. **Variance inflation factors (VIFs)**: `\psi_i(\Delta) := (\Delta^{-1})_{ii}` (`vif`),
   `\psi_i = \sigma_i^2 \theta_i` (`vifOfCovPrec`), `\psi_i = (\Delta^{-1})_{ii} = (R^{-1})_{ii}`,
   the identities `\Delta^{-1} = \psi^{1/2} R \psi^{1/2}` and `R^{-1} = \psi^{1/2} \Delta
   \psi^{1/2}`, `\psi_i \ge 1` with equality iff `\Delta_{ij} = 0` for all `j \ne i`, and scale
   invariance of `\psi_i`.
2. **Gaussian conditional variances, `R_i^2`, and conditional correlations**: using `TauCeti`'s
   `Matrix.gaussianCondCov` and Mathlib's `multivariateGaussian`, `\Theta_{ii} = 1 / \mathrm{Var}
   (X_i \mid X_{-i})`,
   `\psi_i = \mathrm{Var}(X_i) / \mathrm{Var}(X_i \mid X_{-i}) = 1 / (1 - R_i^2)`,
   the bivariate conditional covariance formula, and `\Delta_{ij} = -\mathrm{Corr}(X_i, X_j \mid
   X_{-(i,j)})`.
3. **Full `(\sigma^2, \Delta)` and `(\sigma^2, K)` reparameterisations**: `invCorrOfPartCorr`,
   `varPartCorrToPrec`, `varPartCorrToCov`, `precToVarPartCorr`, mutual inverses between
   `\Theta \succ 0` and `(\sigma^2, \Delta)`, and `\Theta_{ij} = \Delta_{ij} \sqrt{\psi_i \psi_j}
   / (\sigma_i \sigma_j)`.

## Main declarations

- `vif`, `vifOfCovPrec`, `vif_eq_sigmaSq_mul_theta`, `vif_eq_inv_corr_diag`,
  `vifOfCovPrec_scaleMatrix`
- `inv_negPartialCorr_eq_vif_conj_corr`, `inv_corr_eq_vif_conj_negPartialCorr`,
  `one_le_vif`, `vif_eq_one_iff`
- `splitCoordEquiv`, `gaussianCondCov_single_eq_inv_prec`, `condRSq`,
  `vifOfCovPrec_eq_var_div_condVar`, `vifOfCovPrec_eq_inv_one_sub_condRSq`
- `splitPairEquiv`, `gaussianCondCov_pair_offDiag`, `cov2cor_gaussianCondCov_pair_eq_neg`
- `invCorrOfPartCorr`, `varPartCorrToPrec`, `varPartCorrToCov`, `precToVarPartCorr`
- `prec_offDiag_decomposition`, `prec_diag_decomposition`,
  `varPartCorrToPrec_precToVarPartCorr`, `precToVarPartCorr_varPartCorrToPrec`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00288v1`):
- Precision conditional variance & correlation remarks (`lines 134–144`)
- Section 4 (`lines 150–169`) and Eq. (3) (`lines 173–175`)

## Formalization Notes

None (all variance inflation factor and decomposition identities hold as stated).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00288

open Matrix ProbabilityTheory

section VIFDefs

variable {ι : Type*}

/-- Variance inflation factor `\psi_i(\Delta) := (\Delta^{-1})_{ii}` defined directly from the
negative partial correlation matrix `\Delta`. -/
def vif [Fintype ι] [DecidableEq ι] (Δ : Matrix ι ι ℝ) (i : ι) : ℝ :=
  Δ⁻¹ i i

/-- Unapplied definition of `vif`. -/
theorem vif_def [Fintype ι] [DecidableEq ι] (Δ : Matrix ι ι ℝ) (i : ι) : vif Δ i = Δ⁻¹ i i :=
  (rfl)

/-- Variance inflation factor defined from covariance and precision matrices via
`\psi_i = \Sigma_{ii} \Theta_{ii}`. -/
def vifOfCovPrec (sigmaMat Θ : Matrix ι ι ℝ) (i : ι) : ℝ :=
  sigmaMat i i * Θ i i

/-- Unfolding lemma for `vifOfCovPrec`. -/
theorem vifOfCovPrec_def (sigmaMat Θ : Matrix ι ι ℝ) (i : ι) :
    vifOfCovPrec sigmaMat Θ i = sigmaMat i i * Θ i i :=
  (rfl)

end VIFDefs

section VIFProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma diagonal_inv_eq {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) := by
  have hu : IsUnit (diagonal d) := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit)
  have hdet : IsUnit (diagonal d).det := by
    rcases hu with ⟨u, hu_eq⟩
    exact ⟨u.map Matrix.detMonoidHom, by simp [hu_eq]⟩
  apply hu.mul_right_inj.mp
  rw [Matrix.mul_nonsing_inv _ hdet, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma posDef_diagonal_congr {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : (diagonal d * M * diagonal d).PosDef := by
  have hu : IsUnit (diagonal d) := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit)
  have hstar : star (diagonal d) = diagonal d := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hconj := hu.posDef_star_left_conjugate_iff.mpr hM
  rwa [hstar] at hconj

private lemma isUnit_det_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : IsUnit M.det :=
  hM.det_pos.ne'.isUnit

/-- Fundamental VIF identity `\sigma_i^2 \theta_i = (\Delta^{-1})_{ii}` for `\Sigma \succ 0` and
`\Delta = cov2cor(\Sigma^{-1})`. -/
theorem vif_eq_sigmaSq_mul_theta {sigmaMat : Matrix ι ι ℝ} (hS : sigmaMat.PosDef) (i : ι) :
    vifOfCovPrec sigmaMat sigmaMat⁻¹ i = vif (negPartialCorr sigmaMat⁻¹) i := by
  have hΘ : sigmaMat⁻¹.PosDef := hS.inv
  have h1 : sigmaMat⁻¹ = diagonal (fun k ↦ Real.sqrt (sigmaMat⁻¹ k k)) *
      negPartialCorr sigmaMat⁻¹ * diagonal (fun k ↦ Real.sqrt (sigmaMat⁻¹ k k)) := by
    have h1_eq := (diagPartCorrToPrec_precToDiagPartCorr hΘ).symm
    rw [diagPartCorrToPrec_def, varCorrToCov_def] at h1_eq
    simpa only [diag_apply] using h1_eq
  have hinv_diag : (diagonal fun k ↦ Real.sqrt (sigmaMat⁻¹ k k))⁻¹ =
      diagonal fun k ↦ (Real.sqrt (sigmaMat⁻¹ k k))⁻¹ :=
    diagonal_inv_eq fun k ↦ (Real.sqrt_pos.mpr hΘ.diag_pos).ne'
  have hS_eq : sigmaMat = diagonal (fun k ↦ (Real.sqrt (sigmaMat⁻¹ k k))⁻¹) *
      (negPartialCorr sigmaMat⁻¹)⁻¹ * diagonal (fun k ↦ (Real.sqrt (sigmaMat⁻¹ k k))⁻¹) := by
    calc
      sigmaMat = (sigmaMat⁻¹)⁻¹ :=
          (Matrix.nonsing_inv_nonsing_inv sigmaMat (isUnit_det_of_posDef hS)).symm
      _ = (diagonal (fun k ↦ Real.sqrt (sigmaMat⁻¹ k k)) * negPartialCorr sigmaMat⁻¹ *
            diagonal (fun k ↦ Real.sqrt (sigmaMat⁻¹ k k)))⁻¹ := by rw [← h1]
      _ = diagonal (fun k ↦ (Real.sqrt (sigmaMat⁻¹ k k))⁻¹) * (negPartialCorr sigmaMat⁻¹)⁻¹ *
            diagonal (fun k ↦ (Real.sqrt (sigmaMat⁻¹ k k))⁻¹) := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_diag, Matrix.mul_assoc]
  have hSii : sigmaMat i i = (sigmaMat⁻¹ i i)⁻¹ * (negPartialCorr sigmaMat⁻¹)⁻¹ i i := by
    have hdiag_entry : sigmaMat i i =
        (Real.sqrt (sigmaMat⁻¹ i i))⁻¹ * (negPartialCorr sigmaMat⁻¹)⁻¹ i i *
          (Real.sqrt (sigmaMat⁻¹ i i))⁻¹ := by
      conv_lhs => rw [hS_eq]
      simp [Matrix.mul_apply, diagonal_apply]
    rw [hdiag_entry]
    have hpos : 0 ≤ sigmaMat⁻¹ i i := hΘ.diag_pos.le
    calc
      (Real.sqrt (sigmaMat⁻¹ i i))⁻¹ * (negPartialCorr sigmaMat⁻¹)⁻¹ i i *
          (Real.sqrt (sigmaMat⁻¹ i i))⁻¹
        = (Real.sqrt (sigmaMat⁻¹ i i) * Real.sqrt (sigmaMat⁻¹ i i))⁻¹ *
            (negPartialCorr sigmaMat⁻¹)⁻¹ i i := by rw [mul_inv]; ring
      _ = (sigmaMat⁻¹ i i)⁻¹ * (negPartialCorr sigmaMat⁻¹)⁻¹ i i := by
          rw [Real.mul_self_sqrt hpos]
  rw [vifOfCovPrec_def, vif_def, hSii, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ hΘ.diag_pos.ne', one_mul]

/-- The VIFs equal the diagonal of the inverse correlation matrix:
`\psi_i = (\Delta^{-1})_{ii} = (R^{-1})_{ii}`. -/
theorem vif_eq_inv_corr_diag {sigmaMat : Matrix ι ι ℝ} (hS : sigmaMat.PosDef) (i : ι) :
    vif (negPartialCorr sigmaMat⁻¹) i = vif (cov2cor sigmaMat) i := by
  have h1 := vif_eq_sigmaSq_mul_theta hS i
  have h2 := vif_eq_sigmaSq_mul_theta hS.inv i
  have hinv : sigmaMat⁻¹⁻¹ = sigmaMat :=
    Matrix.nonsing_inv_nonsing_inv sigmaMat (isUnit_det_of_posDef hS)
  rw [hinv, negPartialCorr_def] at h2
  rw [← h1, ← h2, vifOfCovPrec_def, vifOfCovPrec_def, mul_comm]

/-- Invariance of `vifOfCovPrec` under any nonzero diagonal scaling `b_i \ne 0`. -/
theorem vifOfCovPrec_scaleMatrix (sigmaMat Θ : Matrix ι ι ℝ) {b : ι → ℝ} (hb : ∀ i, b i ≠ 0)
    (i : ι) :
    vifOfCovPrec (scaleMatrix b sigmaMat) (scaleMatrix (fun k ↦ (b k)⁻¹) Θ) i =
      vifOfCovPrec sigmaMat Θ i := by
  simp only [vifOfCovPrec_def, scaleMatrix_apply]
  have hbi : b i ≠ 0 := hb i
  field_simp [hbi]

/-- Identity `\Delta^{-1} = \psi^{1/2} R \psi^{1/2}` where `R = cov2cor(\Delta^{-1})`. -/
theorem inv_negPartialCorr_eq_vif_conj_corr {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) :
    Δ⁻¹ = diagonal (fun i ↦ Real.sqrt (vif Δ i)) * cov2cor Δ⁻¹ *
      diagonal (fun i ↦ Real.sqrt (vif Δ i)) := by
  have h := (varCorrToCov_covToVarCorr hΔ.posDef.inv).symm
  rw [varCorrToCov_def] at h
  simpa only [vif_def, diag_apply] using h

/-- Identity `R^{-1} = \psi^{1/2} \Delta \psi^{1/2}` where `R = cov2cor(\Delta^{-1})`. -/
theorem inv_corr_eq_vif_conj_negPartialCorr {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) :
    (cov2cor Δ⁻¹)⁻¹ = diagonal (fun i ↦ Real.sqrt (vif Δ i)) * Δ *
      diagonal (fun i ↦ Real.sqrt (vif Δ i)) := by
  have hpos : ∀ i, 0 < vif Δ i := fun i ↦ by rw [vif_def]; exact hΔ.posDef.inv.diag_pos
  have hinv_diag : (diagonal fun i ↦ (Real.sqrt (vif Δ i))⁻¹)⁻¹ =
      diagonal fun i ↦ Real.sqrt (vif Δ i) := by
    rw [diagonal_inv_eq fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hpos i)).ne']
    congr 1 with i
    exact inv_inv _
  have hΔ_inv : Δ⁻¹⁻¹ = Δ := Matrix.nonsing_inv_nonsing_inv Δ (isUnit_det_of_posDef hΔ.posDef)
  calc
    (cov2cor Δ⁻¹)⁻¹ = (diagonal (fun i ↦ (Real.sqrt (vif Δ i))⁻¹) * Δ⁻¹ *
        diagonal (fun i ↦ (Real.sqrt (vif Δ i))⁻¹))⁻¹ := by
          simp only [vif_def]
          rw [cov2cor_eq_diagonal_mul hΔ.posDef.inv]
    _ = diagonal (fun i ↦ Real.sqrt (vif Δ i)) * (Δ⁻¹⁻¹ *
        diagonal (fun i ↦ Real.sqrt (vif Δ i))) := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_diag]
    _ = diagonal (fun i ↦ Real.sqrt (vif Δ i)) * Δ *
        diagonal (fun i ↦ Real.sqrt (vif Δ i)) := by rw [hΔ_inv, Matrix.mul_assoc]

/-- Lower bound `\psi_i \ge 1` for every variance inflation factor of a correlation matrix
`\Delta` (reflecting `\mathrm{Var}(X_i \mid X_{-i}) \le \mathrm{Var}(X_i)`). -/
theorem one_le_vif {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) (i : ι) :
    1 ≤ vif Δ i := by
  have h := Matrix.PosDef.inv_inv_apply_self_eq_sub hΔ.posDef i
  have hsub_posDef : (Δ.submatrix (↑) (↑) :
      Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ).PosDef :=
    hΔ.posDef.submatrix Subtype.coe_injective
  let v : {a : ι // a ≠ i} → ℝ := fun a ↦ Δ i a
  have hv_eq : (fun b : {a : ι // a ≠ i} ↦ Δ b.1 i) = v := by
    ext b
    have hsym := hΔ.posDef.isHermitian.apply b.1 i
    simpa [star_trivial, v] using hsym.symm
  have hquad_nonneg : 0 ≤ v ⬝ᵥ
      ((Δ.submatrix (↑) (↑) : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ)⁻¹ *ᵥ v) := by
    have hq := hsub_posDef.inv.posSemidef.2 (Finsupp.equivFunOnFinite.symm v)
    simpa [star_trivial, Finsupp.sum_fintype, dotProduct, mulVec, mul_assoc, Finset.mul_sum] using
      hq
  have hvif_pos : 0 < vif Δ i := by rw [vif_def]; exact hΔ.posDef.inv.diag_pos
  have hle : (vif Δ i)⁻¹ ≤ 1 := by
    rw [vif_def, h, hΔ.diag i]
    change 1 - v ⬝ᵥ ((Δ.submatrix (↑) (↑) : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ)⁻¹ *ᵥ
      fun b ↦ Δ b.1 i) ≤ 1
    rw [hv_eq]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle hvif_pos.le
  rwa [inv_mul_cancel₀ hvif_pos.ne', one_mul] at hmul

/-- **Independence characterization of VIF**: `\psi_i = 1` if and only if `\Delta_{ij} = 0` for
all `j \ne i` (i.e. `X_i` is independent of `X_{-i}`). -/
theorem vif_eq_one_iff {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) (i : ι) :
    vif Δ i = 1 ↔ ∀ j, j ≠ i → Δ i j = 0 := by
  have h := Matrix.PosDef.inv_inv_apply_self_eq_sub hΔ.posDef i
  have hsub_posDef : (Δ.submatrix (↑) (↑) :
      Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ).PosDef :=
    hΔ.posDef.submatrix Subtype.coe_injective
  let v : {a : ι // a ≠ i} → ℝ := fun a ↦ Δ i a
  have hv_eq : (fun b : {a : ι // a ≠ i} ↦ Δ b.1 i) = v := by
    ext b
    have hsym := hΔ.posDef.isHermitian.apply b.1 i
    simpa [star_trivial, v] using hsym.symm
  constructor
  · intro hvif j hj
    have hquad0 : v ⬝ᵥ
        ((Δ.submatrix (↑) (↑) : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ)⁻¹ *ᵥ v) = 0 := by
      have h1 : (vif Δ i)⁻¹ = 1 := by rw [hvif, inv_one]
      rw [vif_def, h, hΔ.diag i] at h1
      change 1 - v ⬝ᵥ ((Δ.submatrix (↑) (↑) : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ)⁻¹ *ᵥ
        fun b ↦ Δ b.1 i) = 1 at h1
      rw [hv_eq] at h1
      linarith
    have hv0 : v = 0 := by
      by_contra hne
      have hfs_ne : Finsupp.equivFunOnFinite.symm v ≠ 0 := by
        intro h0
        apply hne
        ext a
        have ha0 := congrFun (congrArg DFunLike.coe h0) a
        simpa using ha0
      have hpos := hsub_posDef.inv.2 (x := Finsupp.equivFunOnFinite.symm v) hfs_ne
      have hpos' : 0 < v ⬝ᵥ
          ((Δ.submatrix (↑) (↑) : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ)⁻¹ *ᵥ v) := by
        simpa [star_trivial, Finsupp.sum_fintype, dotProduct, mulVec, mul_assoc, Finset.mul_sum]
          using hpos
      linarith
    exact congrFun hv0 ⟨j, hj⟩
  · intro hzero
    have hv0 : v = 0 := funext fun a ↦ hzero a.1 a.2
    have hinv1 : (vif Δ i)⁻¹ = 1 := by
      rw [vif_def, h, hΔ.diag i]
      change 1 - v ⬝ᵥ ((Δ.submatrix (↑) (↑) : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℝ)⁻¹ *ᵥ
        fun b ↦ Δ b.1 i) = 1
      rw [hv_eq, hv0]
      simp
    exact inv_eq_one.mp hinv1

end VIFProps

section GaussianCondVar

variable {ι : Type*}

/-- Equivalence partitioning coordinates into `{i}` and `{v : ι // v ≠ i}`. -/
def splitCoordEquiv [DecidableEq ι] (i : ι) : Unit ⊕ {v : ι // v ≠ i} ≃ ι where
  toFun
    | Sum.inl () => i
    | Sum.inr v => v.1
  invFun v := if h : v = i then Sum.inl () else Sum.inr ⟨v, h⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨v, hv⟩ => by simp [hv]
  right_inv v := by
    by_cases h : v = i
    · simp [h]
    · simp [h]

/-- Equivalence partitioning coordinates into `{i, j}` (`Bool`) and `{v : ι // v ≠ i ∧ v ≠ j}`. -/
def splitPairEquiv [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    Bool ⊕ {v : ι // v ≠ i ∧ v ≠ j} ≃ ι where
  toFun
    | Sum.inl false => i
    | Sum.inl true => j
    | Sum.inr v => v.1
  invFun v :=
    if hvi : v = i then Sum.inl false
    else if hvj : v = j then Sum.inl true
    else Sum.inr ⟨v, hvi, hvj⟩
  left_inv
    | Sum.inl false => by simp
    | Sum.inl true => by simp [hij.symm]
    | Sum.inr ⟨v, hvi, hvj⟩ => by simp [hvi, hvj]
  right_inv v := by
    by_cases hvi : v = i
    · simp [hvi]
    · by_cases hvj : v = j
      · subst hvj; simp [hvi]
      · simp [hvi, hvj]

section CondVarProps

variable [Fintype ι] [DecidableEq ι]

/-- **Inverse partial variance identity**: `\Theta_{ii} = 1 / \mathrm{Var}(X_i \mid X_{-i})`,
realized via `TauCeti`'s Schur-complement conditional covariance `Matrix.gaussianCondCov`. -/
theorem gaussianCondCov_single_eq_inv_prec {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    (S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)).gaussianCondCov () () =
      (S⁻¹ i i)⁻¹ := by
  let S_sp := S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)
  have hsub : S_sp.submatrix Sum.inr Sum.inr = S.submatrix (↑) (↑) := by
    ext a b; rfl
  have hS₂₂ : (S_sp.submatrix Sum.inr Sum.inr).PosDef := by
    rw [hsub]
    exact hS.submatrix Subtype.val_injective
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, hsub]
  have hschur := Matrix.PosDef.inv_inv_apply_self_eq_sub hS i
  rw [hschur]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, dotProduct, mulVec,
    S_sp, splitCoordEquiv, Equiv.coe_fn_mk]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Uninverted form `\mathrm{Var}(X_i \mid X_{-i})^{-1} = \Theta_{ii}`. -/
theorem inv_gaussianCondCov_single_eq_prec_diag {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    ((S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)).gaussianCondCov () ())⁻¹ =
      S⁻¹ i i := by
  rw [gaussianCondCov_single_eq_inv_prec hS i, inv_inv]

/-- **Distributional VIF formula**: `\psi_i = \mathrm{Var}(X_i) / \mathrm{Var}(X_i \mid X_{-i})`
for any `multivariateGaussian m S` with `S.PosDef`. -/
theorem vifOfCovPrec_eq_var_div_condVar (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (i : ι) :
    vifOfCovPrec S S⁻¹ i =
      Var[fun x : EuclideanSpace ℝ ι ↦ x i; multivariateGaussian m S] /
        (S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)).gaussianCondCov () () := by
  rw [variance_eval_multivariateGaussian hS.posSemidef i,
    gaussianCondCov_single_eq_inv_prec hS i, div_inv_eq_mul, vifOfCovPrec_def]

/-- Regression coefficient of determination
`R_i^2 = 1 - \mathrm{Var}(X_i \mid X_{-i}) / \Sigma_{ii}` in linear regression of `X_i` on
`X_{-i}`. -/
def condRSq (S : Matrix ι ι ℝ) (i : ι) : ℝ :=
  1 - (S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)).gaussianCondCov () () / S i i

/-- Unfolding lemma for `condRSq`. -/
theorem condRSq_def (S : Matrix ι ι ℝ) (i : ι) :
    condRSq S i =
      1 - (S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)).gaussianCondCov () () / S i i :=
  (rfl)

/-- Quadratic-form formula for `R_i^2` when `S.PosDef`. -/
theorem condRSq_eq_quadForm {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    condRSq S i =
      ((fun a : {v : ι // v ≠ i} ↦ S i a.1) ⬝ᵥ
        ((S.submatrix (↑) (↑) : Matrix {v : ι // v ≠ i} {v : ι // v ≠ i} ℝ)⁻¹ *ᵥ
          fun b ↦ S b.1 i)) / S i i := by
  rw [condRSq_def, gaussianCondCov_single_eq_inv_prec hS i,
    Matrix.PosDef.inv_inv_apply_self_eq_sub hS i]
  have hSii : S i i ≠ 0 := hS.diag_pos.ne'
  field_simp [hSii]
  ring

/-- `0 \le R_i^2 < 1` whenever `S.PosDef`. -/
theorem condRSq_mem_Ico {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 ≤ condRSq S i ∧ condRSq S i < 1 := by
  have hSii : 0 < S i i := hS.diag_pos
  have hΘii : 0 < S⁻¹ i i := hS.inv.diag_pos
  have hcond_pos :
      0 < (S.submatrix (splitCoordEquiv i) (splitCoordEquiv i)).gaussianCondCov () () := by
    rw [gaussianCondCov_single_eq_inv_prec hS i]
    exact inv_pos.mpr hΘii
  have hsub_posDef : (S.submatrix (↑) (↑) : Matrix {v // v ≠ i} {v // v ≠ i} ℝ).PosDef :=
    hS.submatrix Subtype.val_injective
  have hq : 0 ≤ (fun a : {v // v ≠ i} ↦ S i a.1) ⬝ᵥ
      ((S.submatrix (↑) (↑) : Matrix {v // v ≠ i} {v // v ≠ i} ℝ)⁻¹ *ᵥ
        fun b ↦ S b.1 i) := by
    let v : {v // v ≠ i} → ℝ := fun a ↦ S i a.1
    have hv_eq : (fun b : {v // v ≠ i} ↦ S b.1 i) = v := by
      ext b; simpa [star_trivial, v] using (hS.isHermitian.apply b.1 i).symm
    rw [hv_eq]
    have hq' := hsub_posDef.inv.posSemidef.2 (Finsupp.equivFunOnFinite.symm v)
    simpa [star_trivial, Finsupp.sum_fintype, dotProduct, mulVec, mul_assoc, Finset.mul_sum] using
      hq'
  constructor
  · rw [condRSq_eq_quadForm hS i]
    exact div_nonneg hq hSii.le
  · rw [condRSq_def]
    linarith [div_pos hcond_pos hSii]

/-- **Coefficient-of-determination identity**: `\psi_i = 1 / (1 - R_i^2)`. -/
theorem vifOfCovPrec_eq_inv_one_sub_condRSq {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    vifOfCovPrec S S⁻¹ i = (1 - condRSq S i)⁻¹ := by
  rw [condRSq_def, gaussianCondCov_single_eq_inv_prec hS i]
  have hSii : S i i ≠ 0 := hS.diag_pos.ne'
  have hΘii : S⁻¹ i i ≠ 0 := hS.inv.diag_pos.ne'
  rw [vifOfCovPrec_def]
  field_simp [hSii, hΘii]
  ring

private lemma inv_gaussianCondCov_pair_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) {i j : ι}
    (hij : i ≠ j) :
    ((S.submatrix (splitPairEquiv hij) (splitPairEquiv hij)).gaussianCondCov)⁻¹ =
      (S⁻¹).submatrix (fun b : Bool ↦ if b then j else i)
        (fun b : Bool ↦ if b then j else i) := by
  let e := splitPairEquiv hij
  let S_p := S.submatrix e e
  have hS_p : S_p.PosDef := hS.submatrix e.injective
  let S₁₁ := S_p.submatrix Sum.inl Sum.inl
  let S₁₂ := S_p.submatrix Sum.inl Sum.inr
  let S₂₁ := S_p.submatrix Sum.inr Sum.inl
  let S₂₂ := S_p.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := hS_p.submatrix Sum.inr_injective
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S_p := by ext (a | a) (b | b) <;> rfl
  have hC : S_p.gaussianCondCov = S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁ := Matrix.gaussianCondCov_of_posDef hS₂₂
  have hCpd : S_p.gaussianCondCov.PosDef := hS_p.gaussianCondCov
  let _ : Invertible S₂₂ := hS₂₂.isUnit.invertible
  let _ : Invertible S_p := hS_p.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) :=
    Invertible.copy ‹Invertible S_p› _ hblocks
  let _ : Invertible (S₁₁ - S₁₂ * ⅟S₂₂ * S₂₁) := by
    have heq : S₁₁ - S₁₂ * ⅟S₂₂ * S₂₁ = S_p.gaussianCondCov := by
      rw [hC, Matrix.invOf_eq_nonsing_inv]
    exact Invertible.copy hCpd.isUnit.invertible _ heq
  have hinv := Matrix.invOf_fromBlocks₂₂_eq S₁₁ S₁₂ S₂₁ S₂₂
  rw [Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv,
    hblocks] at hinv
  have h11 : (S_p⁻¹).submatrix Sum.inl Sum.inl = (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁)⁻¹ := by
    ext a b
    have h := congrFun (congrFun hinv (Sum.inl a)) (Sum.inl b)
    simpa [Matrix.fromBlocks] using h
  have hsub_inv : S_p⁻¹ = (S⁻¹).submatrix e e := Matrix.inv_submatrix_equiv S e e
  rw [← hC] at h11
  rw [← h11, hsub_inv]
  ext (a | a) (b | b) <;> rfl

private lemma bool_two_inv_entries {P : Matrix Bool Bool ℝ} (hP : P.PosDef) :
    let D := P false false * P true true - P false true * P false true
    0 < D ∧ P⁻¹ false false = P true true / D ∧ P⁻¹ true true = P false false / D ∧
      P⁻¹ false true = -(P false true) / D := by
  intro D
  have hsymm : P true false = P false true := by
    simpa [star_trivial] using hP.isHermitian.apply false true
  let f : Fin 2 ≃ Bool := ⟨fun k ↦ decide (k = 1), fun b ↦ if b then 1 else 0,
    fun k ↦ by fin_cases k <;> rfl, fun b ↦ by cases b <;> rfl⟩
  have hdet_eq : P.det = P false false * P true true - P false true * P false true := by
    rw [← Matrix.det_submatrix_equiv_self f P, Matrix.det_fin_two]
    simp [f, hsymm]
  have hD_pos : 0 < D := by
    change 0 < P false false * P true true - P false true * P false true
    rw [← hdet_eq]
    exact hP.det_pos
  let M : Matrix Bool Bool ℝ := Matrix.of fun a b ↦
    if a = b then (if a then P false false else P true true) else -(P false true)
  have hMP' : M * P = D • (1 : Matrix Bool Bool ℝ) := by
    ext a b
    cases a <;> cases b <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        M, D, hsymm] <;> ring
  have hMP : (D⁻¹ • M) * P = 1 := by
    rw [Matrix.smul_mul, hMP', smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul]
  have hPinv : P⁻¹ = D⁻¹ • M := by
    have hinvP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_det_of_posDef hP)
    calc P⁻¹ = 1 * P⁻¹ := (Matrix.one_mul P⁻¹).symm
      _ = ((D⁻¹ • M) * P) * P⁻¹ := by rw [hMP]
      _ = (D⁻¹ • M) * (P * P⁻¹) := Matrix.mul_assoc _ _ _
      _ = D⁻¹ • M := by rw [hinvP, Matrix.mul_one]
  refine ⟨hD_pos, ?_, ?_, ?_⟩ <;> rw [hPinv] <;> simp [M, div_eq_mul_inv, mul_comm]

/-- Bivariate conditional covariance formula `\mathrm{Cov}(X_i, X_j \mid X_{-(i,j)}) = -\Theta_{ij}
/ (\Theta_{ii} \Theta_{jj} - \Theta_{ij}^2)`. -/
theorem gaussianCondCov_pair_offDiag {S : Matrix ι ι ℝ} (hS : S.PosDef) {i j : ι}
    (hij : i ≠ j) :
    (S.submatrix (splitPairEquiv hij) (splitPairEquiv hij)).gaussianCondCov false true =
      -(S⁻¹ i j) / (S⁻¹ i i * S⁻¹ j j - (S⁻¹ i j) ^ 2) := by
  let S_p := S.submatrix (splitPairEquiv hij) (splitPairEquiv hij)
  let C := S_p.gaussianCondCov
  have hC : C.PosDef := (hS.submatrix (splitPairEquiv hij).injective).gaussianCondCov
  have hP_eq : C⁻¹ = (S⁻¹).submatrix (fun b : Bool ↦ if b then j else i)
      (fun b : Bool ↦ if b then j else i) := inv_gaussianCondCov_pair_eq hS hij
  obtain ⟨_, _, _, h01⟩ := bool_two_inv_entries hC.inv
  have hCC : C⁻¹⁻¹ = C := Matrix.nonsing_inv_nonsing_inv C (isUnit_det_of_posDef hC)
  rw [hCC] at h01
  change C false true = -(S⁻¹ i j) / (S⁻¹ i i * S⁻¹ j j - (S⁻¹ i j) ^ 2)
  rw [h01, hP_eq]
  simp [sq]

/-- **Partial correlation equals minus conditional correlation**:
`\Delta_{ij} = -\mathrm{Corr}(X_i, X_j \mid X_{-(i,j)})`. -/
theorem cov2cor_gaussianCondCov_pair_eq_neg {S : Matrix ι ι ℝ} (hS : S.PosDef) {i j : ι}
    (hij : i ≠ j) :
    cov2cor (S.submatrix (splitPairEquiv hij) (splitPairEquiv hij)).gaussianCondCov false true =
      -(negPartialCorr S⁻¹ i j) := by
  let S_p := S.submatrix (splitPairEquiv hij) (splitPairEquiv hij)
  let C := S_p.gaussianCondCov
  have hC : C.PosDef := (hS.submatrix (splitPairEquiv hij).injective).gaussianCondCov
  have hP_eq : C⁻¹ = (S⁻¹).submatrix (fun b : Bool ↦ if b then j else i)
      (fun b : Bool ↦ if b then j else i) := inv_gaussianCondCov_pair_eq hS hij
  obtain ⟨hD_pos, h00, h11, h01⟩ := bool_two_inv_entries hC.inv
  have hCC : C⁻¹⁻¹ = C := Matrix.nonsing_inv_nonsing_inv C (isUnit_det_of_posDef hC)
  rw [hCC] at h00 h11 h01
  have hp00 : C⁻¹ false false = S⁻¹ i i := by rw [hP_eq]; rfl
  have hp11 : C⁻¹ true true = S⁻¹ j j := by rw [hP_eq]; rfl
  have hp01 : C⁻¹ false true = S⁻¹ i j := by rw [hP_eq]; rfl
  rw [hp00, hp11, hp01] at hD_pos h00 h11 h01
  change cov2cor C false true = -(negPartialCorr S⁻¹ i j)
  rw [cov2cor_apply, negPartialCorr_apply, h00, h11, h01]
  set D := S⁻¹ i i * S⁻¹ j j - S⁻¹ i j * S⁻¹ i j
  have hprod : (S⁻¹ j j / D) * (S⁻¹ i i / D) = (S⁻¹ i i * S⁻¹ j j) / D ^ 2 := by
    rw [div_mul_div_comm, mul_comm (S⁻¹ j j), sq]
  have hp_nonneg : 0 ≤ S⁻¹ i i * S⁻¹ j j :=
    mul_nonneg hS.inv.diag_pos.le hS.inv.diag_pos.le
  rw [hprod, Real.sqrt_div hp_nonneg, Real.sqrt_sq hD_pos.le]
  have hsq : Real.sqrt (S⁻¹ i i * S⁻¹ j j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hS.inv.diag_pos hS.inv.diag_pos)).ne'
  have hD0 : D ≠ 0 := hD_pos.ne'
  field_simp [hsq, hD0]

end CondVarProps

end GaussianCondVar

section FullDecomp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse correlation matrix `K := R^{-1} = \psi^{1/2} \Delta \psi^{1/2}` expressed directly in
terms of the negative partial correlation matrix `\Delta`. -/
def invCorrOfPartCorr (Δ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ Real.sqrt (vif Δ i)) * Δ * diagonal (fun i ↦ Real.sqrt (vif Δ i))

/-- Unapplied definition of `invCorrOfPartCorr`. -/
theorem invCorrOfPartCorr_def (Δ : Matrix ι ι ℝ) :
    invCorrOfPartCorr Δ =
      diagonal (fun i ↦ Real.sqrt (vif Δ i)) * Δ * diagonal (fun i ↦ Real.sqrt (vif Δ i)) :=
  (rfl)

/-- Entrywise product form of `invCorrOfPartCorr` valid for arbitrary matrices. -/
theorem invCorrOfPartCorr_apply_mul (Δ : Matrix ι ι ℝ) (i j : ι) :
    invCorrOfPartCorr Δ i j = Real.sqrt (vif Δ i) * Δ i j * Real.sqrt (vif Δ j) := by
  simp only [invCorrOfPartCorr, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']

/-- Entrywise formula for `invCorrOfPartCorr`: `K_{ij} = \Delta_{ij} \sqrt{\psi_i \psi_j}` when
`\Delta` is positive definite (so `\psi_i > 0`). -/
@[simp, grind =]
theorem invCorrOfPartCorr_apply {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) (i j : ι) :
    invCorrOfPartCorr Δ i j = Δ i j * Real.sqrt (vif Δ i * vif Δ j) := by
  rw [invCorrOfPartCorr_apply_mul]
  have hi : 0 ≤ vif Δ i := by rw [vif_def]; exact hΔ.inv.diag_pos.le
  rw [Real.sqrt_mul hi]
  ring

/-- `invCorrOfPartCorr Δ` equals `(cov2cor Δ⁻¹)⁻¹` when `Δ` is a correlation matrix. -/
theorem invCorrOfPartCorr_eq_inv_cov2cor_inv {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) :
    invCorrOfPartCorr Δ = (cov2cor Δ⁻¹)⁻¹ :=
  (inv_corr_eq_vif_conj_negPartialCorr hΔ).symm

/-- Reconstruct precision `\Theta = \sigma^{-1} \psi^{1/2} \Delta \psi^{1/2} \sigma^{-1}` from
marginal variances `\sigma^2` and negative partial correlation matrix `\Delta`. -/
def varPartCorrToPrec (σSq : ι → ℝ) (Δ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) * invCorrOfPartCorr Δ *
    diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹)

/-- Unapplied definition of `varPartCorrToPrec`. -/
theorem varPartCorrToPrec_def (σSq : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    varPartCorrToPrec σSq Δ =
      diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) * invCorrOfPartCorr Δ *
        diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) :=
  (rfl)

/-- Entrywise product form of `varPartCorrToPrec`. -/
theorem varPartCorrToPrec_apply_mul (σSq : ι → ℝ) (Δ : Matrix ι ι ℝ) (i j : ι) :
    varPartCorrToPrec σSq Δ i j =
      (Real.sqrt (σSq i))⁻¹ * (Real.sqrt (vif Δ i) * Δ i j * Real.sqrt (vif Δ j)) *
        (Real.sqrt (σSq j))⁻¹ := by
  simp only [varPartCorrToPrec, invCorrOfPartCorr_apply_mul, Matrix.mul_apply, diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq']

/-- Reconstruct the covariance matrix `\Sigma` from marginal variances `\sigma^2` and negative
partial correlation matrix `\Delta`. -/
def varPartCorrToCov (σSq : ι → ℝ) (Δ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (varPartCorrToPrec σSq Δ)⁻¹

/-- Unapplied definition of `varPartCorrToCov`. -/
theorem varPartCorrToCov_def (σSq : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    varPartCorrToCov σSq Δ = (varPartCorrToPrec σSq Δ)⁻¹ :=
  (rfl)

/-- Map a precision matrix `\Theta` to its marginal variances `(\Theta^{-1}).diag` and negative
partial correlation matrix `cov2cor \Theta`. -/
def precToVarPartCorr (Θ : Matrix ι ι ℝ) : (ι → ℝ) × Matrix ι ι ℝ :=
  (Θ⁻¹.diag, negPartialCorr Θ)

/-- Unfolding lemma for `precToVarPartCorr`. -/
theorem precToVarPartCorr_def (Θ : Matrix ι ι ℝ) :
    precToVarPartCorr Θ = (Θ⁻¹.diag, negPartialCorr Θ) :=
  (rfl)

/-- Marginal variance projection of `precToVarPartCorr`. -/
@[simp]
theorem precToVarPartCorr_fst (Θ : Matrix ι ι ℝ) : (precToVarPartCorr Θ).1 = Θ⁻¹.diag :=
  (rfl)

/-- Negative partial correlation projection of `precToVarPartCorr`. -/
@[simp]
theorem precToVarPartCorr_snd (Θ : Matrix ι ι ℝ) :
    (precToVarPartCorr Θ).2 = negPartialCorr Θ :=
  (rfl)

/-- `invCorrOfPartCorr Δ` is positive definite whenever `Δ` is positive definite. -/
theorem invCorrOfPartCorr_posDef {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    (invCorrOfPartCorr Δ).PosDef := by
  rw [invCorrOfPartCorr_def]
  exact posDef_diagonal_congr
    (fun i ↦ (Real.sqrt_pos.mpr (by rw [vif_def]; exact hΔ.inv.diag_pos)).ne') hΔ

/-- `varPartCorrToPrec` is positive definite for positive marginal variances and positive-definite
negative partial correlation matrix `\Delta`. -/
theorem varPartCorrToPrec_posDef {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ}
    (hΔ : Δ.PosDef) : (varPartCorrToPrec σSq Δ).PosDef := by
  rw [varPartCorrToPrec_def]
  exact posDef_diagonal_congr (fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hσ i)).ne')
    (invCorrOfPartCorr_posDef hΔ)

/-- **Entrywise decomposition of precision matrix entries** (Eq. (3), `main.tex:173–175`):
`\Theta_{ij} = \Delta_{ij} \sqrt{\psi_i \psi_j} / (\sigma_i \sigma_j)` when `\Delta` is
positive definite. -/
theorem prec_offDiag_decomposition (σSq : ι → ℝ) {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) (i j : ι) :
    varPartCorrToPrec σSq Δ i j =
      Δ i j * Real.sqrt (vif Δ i * vif Δ j) / (Real.sqrt (σSq i) * Real.sqrt (σSq j)) := by
  rw [varPartCorrToPrec_apply_mul, ← invCorrOfPartCorr_apply_mul, invCorrOfPartCorr_apply hΔ,
    div_eq_mul_inv, mul_inv]
  ring

/-- Diagonal decomposition `\theta_i = \Theta_{ii} = \psi_i / \sigma_i^2` for positive marginal
variances and correlation matrices. -/
theorem prec_diag_decomposition {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) (i : ι) :
    varPartCorrToPrec σSq Δ i i = vif Δ i / σSq i := by
  have hv : 0 ≤ vif Δ i := by rw [vif_def]; exact hΔ.posDef.inv.diag_pos.le
  rw [prec_offDiag_decomposition σSq hΔ.posDef, hΔ.diag i, one_mul, Real.sqrt_mul_self hv,
    Real.mul_self_sqrt (hσ i).le]

/-- `varPartCorrToPrec` is a left inverse to `precToVarPartCorr` on positive-definite precision
matrices. -/
theorem varPartCorrToPrec_precToVarPartCorr {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) :
    varPartCorrToPrec Θ⁻¹.diag (negPartialCorr Θ) = Θ := by
  have hS : Θ⁻¹.PosDef := hΘ.inv
  have hΔ : (negPartialCorr Θ).PosDef := (PosDef.isCorrelationMatrix_negPartialCorr hΘ).posDef
  have hvif : ∀ i, vif (negPartialCorr Θ) i = Θ⁻¹ i i * Θ i i := fun i ↦ by
    have h := vif_eq_sigmaSq_mul_theta hS i
    rw [Matrix.nonsing_inv_nonsing_inv Θ hΘ.det_pos.ne'.isUnit] at h
    exact h.symm
  ext i j
  rw [prec_offDiag_decomposition _ hΔ]
  simp only [diag_apply, negPartialCorr_apply, hvif]
  have hΘii : 0 < Θ i i := hΘ.diag_pos
  have hΘjj : 0 < Θ j j := hΘ.diag_pos
  have hSii : 0 < Θ⁻¹ i i := hS.diag_pos
  have hSjj : 0 < Θ⁻¹ j j := hS.diag_pos
  have hnum : Real.sqrt (Θ⁻¹ i i * Θ i i * (Θ⁻¹ j j * Θ j j)) =
      Real.sqrt (Θ⁻¹ i i) * Real.sqrt (Θ⁻¹ j j) * Real.sqrt (Θ i i * Θ j j) := by
    have heq : Θ⁻¹ i i * Θ i i * (Θ⁻¹ j j * Θ j j) =
        (Θ⁻¹ i i * Θ⁻¹ j j) * (Θ i i * Θ j j) := by ring
    rw [heq, Real.sqrt_mul (mul_nonneg hSii.le hSjj.le), Real.sqrt_mul hSii.le]
  rw [hnum]
  have hs1 : Real.sqrt (Θ i i * Θ j j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hΘii hΘjj)).ne'
  have hs2 : Real.sqrt (Θ⁻¹ i i) ≠ 0 := (Real.sqrt_pos.mpr hSii).ne'
  have hs3 : Real.sqrt (Θ⁻¹ j j) ≠ 0 := (Real.sqrt_pos.mpr hSjj).ne'
  field_simp [hs1, hs2, hs3]

/-- `precToVarPartCorr` is a left inverse to `varPartCorrToPrec` on positive marginal variances
and correlation matrices (`(\sigma^2, \Delta)` is a global bijection with `\Theta \succ 0`). -/
theorem precToVarPartCorr_varPartCorrToPrec {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i)
    {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) :
    precToVarPartCorr (varPartCorrToPrec σSq Δ) = (σSq, Δ) := by
  have hΘ : (varPartCorrToPrec σSq Δ).PosDef := varPartCorrToPrec_posDef hσ hΔ.posDef
  have hinv_diag : (varPartCorrToPrec σSq Δ)⁻¹.diag = σSq := by
    have hinv_d1 : (diagonal fun i ↦ Real.sqrt (vif Δ i))⁻¹ =
        diagonal fun i ↦ (Real.sqrt (vif Δ i))⁻¹ :=
      diagonal_inv_eq fun i ↦
        (Real.sqrt_pos.mpr (by rw [vif_def]; exact hΔ.posDef.inv.diag_pos)).ne'
    have hK_inv : (invCorrOfPartCorr Δ)⁻¹ =
        diagonal (fun i ↦ (Real.sqrt (vif Δ i))⁻¹) * Δ⁻¹ *
          diagonal (fun i ↦ (Real.sqrt (vif Δ i))⁻¹) := by
      calc
        (invCorrOfPartCorr Δ)⁻¹ = (diagonal (fun i ↦ Real.sqrt (vif Δ i)) * Δ *
            diagonal (fun i ↦ Real.sqrt (vif Δ i)))⁻¹ := by rw [invCorrOfPartCorr_def]
        _ = diagonal (fun i ↦ (Real.sqrt (vif Δ i))⁻¹) * Δ⁻¹ *
            diagonal (fun i ↦ (Real.sqrt (vif Δ i))⁻¹) := by
            rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_d1, Matrix.mul_assoc]
    have hinv_d2 : (diagonal fun i ↦ (Real.sqrt (σSq i))⁻¹)⁻¹ =
        diagonal fun i ↦ Real.sqrt (σSq i) := by
      rw [diagonal_inv_eq fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hσ i)).ne']
      congr 1 with i
      exact inv_inv _
    have hΘ_inv : (varPartCorrToPrec σSq Δ)⁻¹ =
        diagonal (fun i ↦ Real.sqrt (σSq i)) * (invCorrOfPartCorr Δ)⁻¹ *
          diagonal (fun i ↦ Real.sqrt (σSq i)) := by
      calc
        (varPartCorrToPrec σSq Δ)⁻¹ = (diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) *
            invCorrOfPartCorr Δ * diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹))⁻¹ := by
              rw [varPartCorrToPrec_def]
        _ = diagonal (fun i ↦ Real.sqrt (σSq i)) * (invCorrOfPartCorr Δ)⁻¹ *
            diagonal (fun i ↦ Real.sqrt (σSq i)) := by
            rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_d2, Matrix.mul_assoc]
    ext i
    rw [diag_apply, hΘ_inv, hK_inv]
    simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    have hvif_pos : 0 < vif Δ i := by rw [vif_def]; exact hΔ.posDef.inv.diag_pos
    calc
      Real.sqrt (σSq i) *
          ((Real.sqrt (vif Δ i))⁻¹ * Δ⁻¹ i i * (Real.sqrt (vif Δ i))⁻¹) *
          Real.sqrt (σSq i)
        = (Real.sqrt (σSq i) * Real.sqrt (σSq i)) *
            (vif Δ i * ((Real.sqrt (vif Δ i))⁻¹ * (Real.sqrt (vif Δ i))⁻¹)) := by
          rw [vif_def]; ring
      _ = σSq i * (vif Δ i * (Real.sqrt (vif Δ i) * Real.sqrt (vif Δ i))⁻¹) := by
          rw [Real.mul_self_sqrt (hσ i).le, mul_inv]
      _ = σSq i := by
          rw [Real.mul_self_sqrt hvif_pos.le, mul_inv_cancel₀ hvif_pos.ne', mul_one]
  have hcorr : negPartialCorr (varPartCorrToPrec σSq Δ) = Δ := by
    have h1 := varPartCorrToPrec_precToVarPartCorr hΘ
    rw [hinv_diag] at h1
    have hu1 : IsUnit (diagonal fun i ↦ (Real.sqrt (σSq i))⁻¹) :=
      isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
        (inv_ne_zero (Real.sqrt_pos.mpr (hσ i)).ne').isUnit)
    have hu2 : IsUnit (diagonal fun i ↦ Real.sqrt (vif Δ i)) :=
      isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
        (Real.sqrt_pos.mpr (by rw [vif_def]; exact hΔ.posDef.inv.diag_pos)).ne'.isUnit)
    have hK_eq : invCorrOfPartCorr (negPartialCorr (varPartCorrToPrec σSq Δ)) =
        invCorrOfPartCorr Δ := by
      have h1' : (diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) *
            invCorrOfPartCorr (negPartialCorr (varPartCorrToPrec σSq Δ))) *
              diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) =
          (diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) * invCorrOfPartCorr Δ) *
            diagonal (fun i ↦ (Real.sqrt (σSq i))⁻¹) := by
        simpa only [varPartCorrToPrec_def] using h1
      exact hu1.mul_right_inj.mp (hu1.mul_left_inj.mp h1')
    have hΘcorr := PosDef.isCorrelationMatrix_negPartialCorr hΘ
    have hvif_eq : ∀ i, vif (negPartialCorr (varPartCorrToPrec σSq Δ)) i = vif Δ i := by
      intro i
      have hdiag_K := congrFun (congrFun hK_eq i) i
      rw [invCorrOfPartCorr_apply hΘcorr.posDef, invCorrOfPartCorr_apply hΔ.posDef,
        hΔ.diag i, hΘcorr.diag i, one_mul, one_mul] at hdiag_K
      have hl : Real.sqrt (vif (negPartialCorr (varPartCorrToPrec σSq Δ)) i *
          vif (negPartialCorr (varPartCorrToPrec σSq Δ)) i) =
          vif (negPartialCorr (varPartCorrToPrec σSq Δ)) i :=
        Real.sqrt_mul_self (by rw [vif_def]; exact hΘcorr.posDef.inv.diag_pos.le)
      have hr : Real.sqrt (vif Δ i * vif Δ i) = vif Δ i :=
        Real.sqrt_mul_self (by rw [vif_def]; exact hΔ.posDef.inv.diag_pos.le)
      linarith
    have hK_eq2 : (diagonal (fun i ↦ Real.sqrt (vif Δ i)) *
          negPartialCorr (varPartCorrToPrec σSq Δ)) * diagonal (fun i ↦ Real.sqrt (vif Δ i)) =
        (diagonal (fun i ↦ Real.sqrt (vif Δ i)) * Δ) *
          diagonal (fun i ↦ Real.sqrt (vif Δ i)) := by
      simpa only [invCorrOfPartCorr_def, hvif_eq] using hK_eq
    exact hu2.mul_right_inj.mp (hu2.mul_left_inj.mp hK_eq2)
  exact Prod.ext hinv_diag hcorr

/-- Inverse-correlation reconstruction `varPartCorrToCov σSq Δ = σ R σ` where
`R = cov2cor Δ⁻¹`. -/
theorem varPartCorrToCov_eq_varCorrToCov {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i)
    {Δ : Matrix ι ι ℝ} (hΔ : IsCorrelationMatrix Δ) :
    varPartCorrToCov σSq Δ = varCorrToCov σSq (cov2cor Δ⁻¹) := by
  have hK_inv : (invCorrOfPartCorr Δ)⁻¹ = cov2cor Δ⁻¹ := by
    rw [invCorrOfPartCorr_eq_inv_cov2cor_inv hΔ]
    exact Matrix.nonsing_inv_nonsing_inv (cov2cor Δ⁻¹)
      (PosDef.cov2cor_posDef hΔ.posDef.inv).det_pos.ne'.isUnit
  have hinv_d : (diagonal fun i ↦ (Real.sqrt (σSq i))⁻¹)⁻¹ =
      diagonal fun i ↦ Real.sqrt (σSq i) := by
    rw [diagonal_inv_eq fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hσ i)).ne']
    congr 1 with i
    exact inv_inv _
  rw [varPartCorrToCov_def, varPartCorrToPrec_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    hinv_d, hK_inv, varCorrToCov_def, Matrix.mul_assoc]

/-- `varPartCorrToCov σSq Δ` is positive definite for positive marginal variances and
correlation matrix `Δ`. -/
theorem varPartCorrToCov_posDef {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) : (varPartCorrToCov σSq Δ).PosDef := by
  rw [varPartCorrToCov_def]
  exact (varPartCorrToPrec_posDef hσ hΔ.posDef).inv

/-- The diagonal of `varPartCorrToCov σSq Δ` equals `σSq` under positivity and `hΔ`. -/
theorem varPartCorrToCov_diag {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) {Δ : Matrix ι ι ℝ}
    (hΔ : IsCorrelationMatrix Δ) : (varPartCorrToCov σSq Δ).diag = σSq := by
  rw [varPartCorrToCov_eq_varCorrToCov hσ hΔ]
  exact varCorrToCov_diag hσ (PosDef.isCorrelationMatrix_cov2cor hΔ.posDef.inv)

end FullDecomp

end Papers.arxiv_2609_00288
