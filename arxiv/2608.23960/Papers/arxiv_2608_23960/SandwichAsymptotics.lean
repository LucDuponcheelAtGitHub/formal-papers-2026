module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Gan Wang, Jinran Wu, Geoffrey J.
   McLachlan, "Learning from Uncertainty-dependent Missing Labels for Semi-supervised
   Classification", arXiv:2608.23960v1, https://arxiv.org/abs/2608.23960. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2608_23960.Misspecification
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Nuisance-Adjusted Schur Complements and Godambe Sandwich Asymptotics

Section 3.2 of Wang, Wu, and McLachlan (`arXiv:2608.23960v1`) under
standard Lean axioms: nuisance-adjusted Schur complements (`schurComplementInfo`,
`schurComplementInfo_le_topLeft`, `posDef_schurComplementInfo`,
`inv_fromBlocks_topLeft_eq_inv_schurComplementInfo`, `inv_le_inv_schurComplementInfo`),
Godambe--Eicker--Huber--White sandwich covariance matrices (`sandwichCov`, `sandwichCovTheta`,
`sandwichCov_eq_inv_of_bartlett`, `sandwichCovTheta_eq_inv_schurComplement_of_bartlett`),
asymptotic normality (`estSampleMean`, `est_tendstoInDistribution_sandwich`,
`est_tendstoInDistribution_bartlett`, `est_tendstoInDistribution_sandwich_theta`,
`est_tendstoInDistribution_bartlett_theta`, `est_tendstoInDistribution_godambe`), and a concrete
non-degenerate `2 × 2` witness (`exists_misspec_schur_sandwich_witness`) connecting
`sensitivityMatrix` and `variabilityMatrix` to sandwich asymptotics.

## Main declarations
`schurComplementInfo`, `schurComplementInfo_le_topLeft`, `posDef_schurComplementInfo`,
`inv_fromBlocks_topLeft_eq_inv_schurComplementInfo`, `inv_le_inv_schurComplementInfo`,
`sandwichCov`, `sandwichCovTheta`, `posSemidef_sandwichCov_of_isSymm`,
`posSemidef_sandwichCovTheta_of_isSymm`, `sandwichCov_eq_inv_of_bartlett`,
`sandwichCovTheta_eq_inv_schurComplement_of_bartlett`, `estSampleMean`,
`est_tendstoInDistribution_sandwich`, `est_tendstoInDistribution_bartlett`,
`est_tendstoInDistribution_sandwich_theta`, `est_tendstoInDistribution_bartlett_theta`,
`est_tendstoInDistribution_godambe`, `exists_misspec_schur_sandwich_witness`.

## Source correspondence
Section 3.2 in `AoS_2026-07_.tex`: Schur
complement `\mathcal{I}_{\theta\theta \cdot \xi}`, Godambe sandwich covariance `A⁻¹ B A⁻¹` and
its `\theta\theta` block, Bartlett collapse under correct specification, and asymptotic normality.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder BigOperators Matrix Topology ENNReal

namespace Papers.arxiv_2608_23960

/-! ### 1. Nuisance-Adjusted Schur Complement -/

section SchurComplement

variable {ι₁ ι₂ : Type*}

/-- Nuisance-adjusted Schur complement `I_{θθ} - I_{θξ} I_{ξξ}⁻¹ I_{ξθ}`. -/
def schurComplementInfo [Fintype ι₂] [DecidableEq ι₂] (I_θθ : Matrix ι₁ ι₁ ℝ)
    (I_θξ : Matrix ι₁ ι₂ ℝ) (I_ξθ : Matrix ι₂ ι₁ ℝ) (I_ξξ : Matrix ι₂ ι₂ ℝ) : Matrix ι₁ ι₁ ℝ :=
  I_θθ - I_θξ * I_ξξ⁻¹ * I_ξθ

/-- Definitional unfolding of `schurComplementInfo`. -/
lemma schurComplementInfo_def [Fintype ι₂] [DecidableEq ι₂] (I_θθ : Matrix ι₁ ι₁ ℝ)
    (I_θξ : Matrix ι₁ ι₂ ℝ) (I_ξθ : Matrix ι₂ ι₁ ℝ) (I_ξξ : Matrix ι₂ ι₂ ℝ) :
    schurComplementInfo I_θθ I_θξ I_ξθ I_ξξ = I_θθ - I_θξ * I_ξξ⁻¹ * I_ξθ := by rfl

/-- When `I_{ξθ} = I_{θξ}ᵀ`, `schurComplementInfo` equals `I_{θθ} - quadOverLin I_{θξ}ᵀ I_{ξξ}`. -/
lemma schurComplementInfo_eq_sub_quadOverLin [Fintype ι₂] [DecidableEq ι₂]
    (I_θθ : Matrix ι₁ ι₁ ℝ) (I_θξ : Matrix ι₁ ι₂ ℝ) (I_ξξ : Matrix ι₂ ι₂ ℝ) :
    schurComplementInfo I_θθ I_θξ I_θξᵀ I_ξξ = I_θθ - Matrix.quadOverLin I_θξᵀ I_ξξ := by
  rw [schurComplementInfo_def, Matrix.quadOverLin_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- When `I_{θξ} = 0`, `schurComplementInfo` reduces to `I_{θθ}`. -/
@[simp, grind =] lemma schurComplementInfo_zero_left [Fintype ι₂] [DecidableEq ι₂]
    (I_θθ : Matrix ι₁ ι₁ ℝ) (I_ξθ : Matrix ι₂ ι₁ ℝ) (I_ξξ : Matrix ι₂ ι₂ ℝ) :
    schurComplementInfo I_θθ 0 I_ξθ I_ξξ = I_θθ := by simp [schurComplementInfo_def]

/-- When `I_{ξθ} = 0`, `schurComplementInfo` reduces to `I_{θθ}`. -/
@[simp, grind =] lemma schurComplementInfo_zero_right [Fintype ι₂] [DecidableEq ι₂]
    (I_θθ : Matrix ι₁ ι₁ ℝ) (I_θξ : Matrix ι₁ ι₂ ℝ) (I_ξξ : Matrix ι₂ ι₂ ℝ) :
    schurComplementInfo I_θθ I_θξ 0 I_ξξ = I_θθ := by simp [schurComplementInfo_def]

/-- `schurComplementInfo` is Hermitian when `I_{θθ}`, `I_{ξξ}` are Hermitian and `I_{ξθ} = I_{θξ}ᵀ`.
-/
lemma schurComplementInfo_isHermitian [Fintype ι₂] [DecidableEq ι₂] {I_θθ : Matrix ι₁ ι₁ ℝ}
    (I_θξ : Matrix ι₁ ι₂ ℝ) {I_ξξ : Matrix ι₂ ι₂ ℝ} (hθθ : I_θθ.IsHermitian)
    (hξξ : I_ξξ.IsHermitian) : (schurComplementInfo I_θθ I_θξ I_θξᵀ I_ξξ).IsHermitian :=
  schurComplementInfo_eq_sub_quadOverLin I_θθ I_θξ I_ξξ ▸
    hθθ.sub (Matrix.isHermitian_quadOverLin I_θξᵀ hξξ)

/-- Nuisance adjustment can only reduce target information in the Loewner order. -/
theorem schurComplementInfo_le_topLeft [Finite ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (I_θθ : Matrix ι₁ ι₁ ℝ) (I_θξ : Matrix ι₁ ι₂ ℝ) {I_ξξ : Matrix ι₂ ι₂ ℝ}
    (hξξ : I_ξξ.PosSemidef) : schurComplementInfo I_θθ I_θξ I_θξᵀ I_ξξ ≤ I_θθ := by
  let _ := Fintype.ofFinite ι₁
  rw [Matrix.le_iff, schurComplementInfo_eq_sub_quadOverLin, sub_sub_cancel]
  exact Matrix.posSemidef_quadOverLin I_θξᵀ hξξ

/-- Positive definiteness of diagonal blocks and Schur complement of a PD block matrix. -/
theorem posDef_schurComplementInfo [Finite ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {I_θθ : Matrix ι₁ ι₁ ℝ} {I_θξ : Matrix ι₁ ι₂ ℝ} {I_ξθ : Matrix ι₂ ι₁ ℝ}
    {I_ξξ : Matrix ι₂ ι₂ ℝ} (hM : (Matrix.fromBlocks I_θθ I_θξ I_ξθ I_ξξ).PosDef) :
    I_θθ.PosDef ∧ I_ξξ.PosDef ∧ (schurComplementInfo I_θθ I_θξ I_ξθ I_ξξ).PosDef := by
  let _ := Fintype.ofFinite ι₁; classical
  have hθθ : I_θθ.PosDef := hM.submatrix Sum.inl_injective
  have hξξ : I_ξξ.PosDef := hM.submatrix Sum.inr_injective
  have hBC : I_θξᴴ = I_ξθ := (Matrix.isHermitian_fromBlocks_iff.mp hM.isHermitian).2.1
  have hsh := (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hBC :
    I_θξᵀ = I_ξθ) ▸ schurComplementInfo_isHermitian I_θξ hθθ.isHermitian hξξ.isHermitian
  let _ : Invertible I_ξξ := hξξ.isUnit.invertible
  refine ⟨hθθ, hξξ, Matrix.PosDef.of_dotProduct_mulVec_pos hsh fun x hx ↦ ?_⟩
  let y : ι₂ → ℝ := -((I_ξξ⁻¹ * I_ξθ) *ᵥ x)
  have hquad := hM.dotProduct_mulVec_pos (fun h ↦ hx (funext fun i ↦ by
    simpa using congr_fun h (Sum.inl i))) (x := Sum.elim x y)
  have hschur := Matrix.schur_complement_eq₂₂ I_θθ I_θξ x y hξξ.isHermitian
  simp only [← Matrix.dotProduct_mulVec, hBC] at hschur
  rw [show (I_ξξ⁻¹ * I_ξθ) *ᵥ x + y = 0 from by simp [y], Matrix.mulVec_zero, dotProduct_zero,
    zero_add] at hschur
  rw [hschur] at hquad; simpa [schurComplementInfo_def, star_trivial] using hquad

/-- Top-left block of `(fromBlocks I_θθ I_θξ I_ξθ I_ξξ)⁻¹` equals `(schurComplementInfo ...)⁻¹`. -/
theorem inv_fromBlocks_topLeft_eq_inv_schurComplementInfo [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {I_θθ : Matrix ι₁ ι₁ ℝ} {I_θξ : Matrix ι₁ ι₂ ℝ}
    {I_ξθ : Matrix ι₂ ι₁ ℝ} {I_ξξ : Matrix ι₂ ι₂ ℝ}
    (hM : (Matrix.fromBlocks I_θθ I_θξ I_ξθ I_ξξ).PosDef) :
    (Matrix.fromBlocks I_θθ I_θξ I_ξθ I_ξξ)⁻¹.submatrix Sum.inl Sum.inl =
      (schurComplementInfo I_θθ I_θξ I_ξθ I_ξξ)⁻¹ := by
  obtain ⟨_, hξξ, hschur⟩ := posDef_schurComplementInfo hM
  let _ : Invertible I_ξξ := hξξ.isUnit.invertible
  let _ : Invertible (I_θθ - I_θξ * ⅟I_ξξ * I_ξθ) :=
    Matrix.invOf_eq_nonsing_inv (A := I_ξξ) ▸ hschur.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks I_θθ I_θξ I_ξθ I_ξξ) := hM.isUnit.invertible
  have hinv := Matrix.invOf_fromBlocks₂₂_eq I_θθ I_θξ I_ξθ I_ξξ
  rw [Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv,
    ← schurComplementInfo_def] at hinv
  rw [hinv]; ext i j; simp

/-- **Variance inflation from nuisance estimation**: `I_{θθ}⁻¹ ≤ (schurComplementInfo ...)⁻¹`. -/
theorem inv_le_inv_schurComplementInfo [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {I_θθ : Matrix ι₁ ι₁ ℝ} {I_θξ : Matrix ι₁ ι₂ ℝ} {I_ξθ : Matrix ι₂ ι₁ ℝ}
    {I_ξξ : Matrix ι₂ ι₂ ℝ} (hM : (Matrix.fromBlocks I_θθ I_θξ I_ξθ I_ξξ).PosDef) :
    I_θθ⁻¹ ≤ (schurComplementInfo I_θθ I_θξ I_ξθ I_ξξ)⁻¹ := by
  obtain ⟨_, hξξ, hschur⟩ := posDef_schurComplementInfo hM
  have hBC : I_θξᵀ = I_ξθ := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_fromBlocks_iff.mp hM.isHermitian).2.1
  exact hschur.inv_le_inv (hBC ▸ schurComplementInfo_le_topLeft I_θθ I_θξ hξξ.posSemidef)

end SchurComplement

/-! ### 2. Godambe Sandwich Covariance -/

section SandwichCovariance

variable {ι ι₁ ι₂ : Type*}

private lemma inv_mul_inv_eq_inv_mul_inv_transpose_of_isSymm [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (B : Matrix ι ι ℝ) : A⁻¹ * B * A⁻¹ = A⁻¹ * B * (A⁻¹)ᵀ := by
  rw [Matrix.transpose_nonsing_inv, hA.eq]

/-- Godambe--Eicker--Huber--White sandwich covariance `A⁻¹ B A⁻¹`. -/
def sandwichCov [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ := A⁻¹ * B * A⁻¹

/-- Definitional unfolding of `sandwichCov`. -/
lemma sandwichCov_def [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    sandwichCov A B = A⁻¹ * B * A⁻¹ := by rfl

/-- `sandwichCov 0 B = 0`. -/
@[simp, grind =] lemma sandwichCov_zero_left [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    sandwichCov (0 : Matrix ι ι ℝ) B = 0 := by simp [sandwichCov_def]

/-- `sandwichCov A 0 = 0`. -/
@[simp, grind =] lemma sandwichCov_zero_mid [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    sandwichCov A (0 : Matrix ι ι ℝ) = 0 := by simp [sandwichCov_def]

/-- `sandwichCov 1 B = B`. -/
@[simp, grind =] lemma sandwichCov_one_left [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    sandwichCov (1 : Matrix ι ι ℝ) B = B := by simp [sandwichCov_def]

/-- Target-parameter `θθ` block `(A⁻¹ B A⁻¹)_{θθ}` of the sandwich covariance matrix. -/
def sandwichCovTheta [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A B : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) : Matrix ι₁ ι₁ ℝ :=
  (sandwichCov A B).submatrix Sum.inl Sum.inl

/-- Definitional unfolding of `sandwichCovTheta`. -/
lemma sandwichCovTheta_def [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A B : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    sandwichCovTheta A B = (sandwichCov A B).submatrix Sum.inl Sum.inl := by rfl

/-- Entrywise formula for `sandwichCovTheta`. -/
@[simp, grind =] lemma sandwichCovTheta_apply [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (A B : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (i j : ι₁) :
    sandwichCovTheta A B i j = sandwichCov A B (Sum.inl i) (Sum.inl j) := by rfl

/-- `sandwichCov A B` is PSD when `A` is symmetric and `B` is PSD. -/
theorem posSemidef_sandwichCov_of_isSymm [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.PosSemidef) : (sandwichCov A B).PosSemidef := by
  have hAinv : (A⁻¹).IsHermitian := (Matrix.isHermitian_iff_isSymm.mpr hA).inv
  simpa only [sandwichCov_def, hAinv.eq] using hB.conjTranspose_mul_mul_same A⁻¹

/-- `sandwichCovTheta A B` is PSD when `A.IsSymm` and `B.PosSemidef`. -/
theorem posSemidef_sandwichCovTheta_of_isSymm [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {A B : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hA : A.IsSymm) (hB : B.PosSemidef) :
    (sandwichCovTheta A B).PosSemidef := (posSemidef_sandwichCov_of_isSymm hA hB).submatrix Sum.inl

/-- **Bartlett collapse**: when `B = A` and `IsUnit A.det`, `sandwichCov A A = A⁻¹`. -/
theorem sandwichCov_eq_inv_of_bartlett [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) : sandwichCov A A = A⁻¹ := by
  rw [sandwichCov_def, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- **Bartlett block collapse**: `sandwichCovTheta A A = (schurComplementInfo ...)⁻¹`. -/
theorem sandwichCovTheta_eq_inv_schurComplement_of_bartlett [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A_θθ : Matrix ι₁ ι₁ ℝ} {A_θξ : Matrix ι₁ ι₂ ℝ}
    {A_ξθ : Matrix ι₂ ι₁ ℝ} {A_ξξ : Matrix ι₂ ι₂ ℝ}
    (hA : (Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ).PosDef) : sandwichCovTheta
      (Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ) (Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ) =
      (schurComplementInfo A_θθ A_θξ A_ξθ A_ξξ)⁻¹ := by
  rw [sandwichCovTheta_def, sandwichCov_eq_inv_of_bartlett
    ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)]
  exact inv_fromBlocks_topLeft_eq_inv_schurComplementInfo hA

/-- Block-extracted version of `sandwichCovTheta_eq_inv_schurComplement_of_bartlett`. -/
theorem sandwichCovTheta_self_eq_inv_schurComplement [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hA : A.PosDef) : sandwichCovTheta A A =
    (schurComplementInfo A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂)⁻¹ :=
  have hA' : (Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).PosDef := by
    simpa only [Matrix.fromBlocks_toBlocks] using hA
  by simpa only [Matrix.fromBlocks_toBlocks] using
    sandwichCovTheta_eq_inv_schurComplement_of_bartlett hA'

end SandwichCovariance

/-! ### 3. Asymptotic Normality and Godambe Sandwich Limit Theorems -/

section AsymptoticNormality

variable {ι ι₁ ι₂ 𝒪 Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
  [IsProbabilityMeasure P'']

/-- Sample-average estimating function `Ψ_n(ϑ) = (1/n) ∑_{j=1}^n ψ(O_j; ϑ)`. -/
def estSampleMean (ψ : 𝒪 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {n : ℕ}
    (sample : Fin n → 𝒪) (ϑ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, ψ (sample j) ϑ

/-- Definitional unfolding of `estSampleMean`. -/
lemma estSampleMean_def (ψ : 𝒪 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {n : ℕ}
    (sample : Fin n → 𝒪) (ϑ : EuclideanSpace ℝ ι) :
    estSampleMean ψ sample ϑ = ((n : ℝ)⁻¹) • ∑ j : Fin n, ψ (sample j) ϑ := by rfl

/-- **Godambe sandwich asymptotic normality**: `√n (ϑ_hat - ϑ⋆) →ᵈ N(0, A⁻¹ B A⁻¹)`. -/
theorem est_tendstoInDistribution_sandwich [Fintype ι] [DecidableEq ι]
    {ψ : 𝒪 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {O : (n : ℕ) → Ω n → Fin n → 𝒪}
    {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A B : Matrix ι ι ℝ}
    {ϑ_star : EuclideanSpace ℝ ι} {ϑ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {W : Ω'' → EuclideanSpace ℝ ι} (hA_symm : A.IsSymm)
    (hA_unit : IsUnit A.det) (hB : B.PosSemidef) (hΨ0 : Ψ ϑ_star = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-A)) ϑ_star)
    (hθ_meas : ∀ n, AEMeasurable (ϑ_hat n) (P n))
    (hθ_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖ϑ_hat n ω - ϑ_star‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • estSampleMean ψ (O n ω) (ϑ_hat n ω)‖}) atTop (𝓝 0))
    (hequicont : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε * ((√(n : ℝ))⁻¹ +
      ‖ϑ_hat n ω - ϑ_star‖) ≤ ‖(estSampleMean ψ (O n ω) (ϑ_hat n ω) - Ψ (ϑ_hat n ω)) -
        (estSampleMean ψ (O n ω) ϑ_star - Ψ ϑ_star)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean ψ (O n ω) ϑ_star)
      atTop Z P P') (hZ : HasLaw Z (multivariateGaussian 0 B) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichCov A B)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (ϑ_hat n ω - ϑ_star)) atTop W P P'' := by
  have hnegA_unit : IsUnit (-A).det :=
    Matrix.det_neg A ▸ IsUnit.mul_iff.2 ⟨IsUnit.pow _ isUnit_neg_one, hA_unit⟩
  have hcov : (-A)⁻¹ * B * (-A)⁻¹.transpose = sandwichCov A B := by
    let _ : Invertible A := (Matrix.isUnit_iff_isUnit_det A).mpr hA_unit |>.invertible
    have hinv_neg : (-A)⁻¹ = -A⁻¹ := Matrix.inv_eq_right_inv
      (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_inv_of_invertible])
    simp only [hinv_neg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      ← inv_mul_inv_eq_inv_mul_inv_transpose_of_isSymm hA_symm B, sandwichCov_def]
  exact ProbabilityTheory.tendstoInDistribution_huber_sandwich_multivariateGaussian hnegA_unit hB
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hΨ0 hΨ_deriv hθ_meas hθ_cons
    hZ_approx hequicont hCLT hZ (hcov.symm ▸ hW)

/-- **Bartlett asymptotic normality**: `√n (ϑ_hat n - ϑ⋆) →ᵈ N(0, A⁻¹)` when `B = A`. -/
theorem est_tendstoInDistribution_bartlett [Fintype ι] [DecidableEq ι]
    {ψ : 𝒪 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {O : (n : ℕ) → Ω n → Fin n → 𝒪}
    {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ}
    {ϑ_star : EuclideanSpace ℝ ι} {ϑ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {W : Ω'' → EuclideanSpace ℝ ι} (hA : A.PosDef)
    (hΨ0 : Ψ ϑ_star = 0) (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-A)) ϑ_star)
    (hθ_meas : ∀ n, AEMeasurable (ϑ_hat n) (P n))
    (hθ_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖ϑ_hat n ω - ϑ_star‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • estSampleMean ψ (O n ω) (ϑ_hat n ω)‖}) atTop (𝓝 0))
    (hequicont : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε * ((√(n : ℝ))⁻¹ +
      ‖ϑ_hat n ω - ϑ_star‖) ≤ ‖(estSampleMean ψ (O n ω) (ϑ_hat n ω) - Ψ (ϑ_hat n ω)) -
        (estSampleMean ψ (O n ω) ϑ_star - Ψ ϑ_star)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean ψ (O n ω) ϑ_star)
      atTop Z P P') (hZ : HasLaw Z (multivariateGaussian 0 A) P')
    (hW : HasLaw W (multivariateGaussian 0 A⁻¹) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (ϑ_hat n ω - ϑ_star)) atTop W P P'' :=
  have hA_unit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  est_tendstoInDistribution_sandwich hA.isHermitian.isSymm hA_unit hA.posSemidef hΨ0 hΨ_deriv
    hθ_meas hθ_cons hZ_approx hequicont hCLT hZ ((sandwichCov_eq_inv_of_bartlett hA_unit).symm ▸ hW)

/-- **Target `θ`-block sandwich AN**: `√n (θ_hat - θ⋆) →ᵈ N(0, (A⁻¹ B A⁻¹)_{θθ})`. -/
theorem est_tendstoInDistribution_sandwich_theta [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {ψ : 𝒪 → EuclideanSpace ℝ (ι₁ ⊕ ι₂) → EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {O : (n : ℕ) → Ω n → Fin n → 𝒪} {Ψ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {A B : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {ϑ_star : EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {ϑ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {Z : Ω' → EuclideanSpace ℝ (ι₁ ⊕ ι₂)} {W_θ : Ω'' → EuclideanSpace ℝ ι₁} (hA_symm : A.IsSymm)
    (hA_unit : IsUnit A.det) (hB : B.PosSemidef) (hΨ0 : Ψ ϑ_star = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-A)) ϑ_star)
    (hθ_meas : ∀ n, AEMeasurable (ϑ_hat n) (P n))
    (hθ_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖ϑ_hat n ω - ϑ_star‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • estSampleMean ψ (O n ω) (ϑ_hat n ω)‖}) atTop (𝓝 0))
    (hequicont : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε * ((√(n : ℝ))⁻¹ +
      ‖ϑ_hat n ω - ϑ_star‖) ≤ ‖(estSampleMean ψ (O n ω) (ϑ_hat n ω) - Ψ (ϑ_hat n ω)) -
        (estSampleMean ψ (O n ω) ϑ_star - Ψ ϑ_star)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean ψ (O n ω) ϑ_star)
      atTop Z P P') (hZ : HasLaw Z (multivariateGaussian 0 B) P')
    (hW : HasLaw W_θ (multivariateGaussian 0 (sandwichCovTheta A B)) P'') : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 (fun i ↦ ϑ_hat n ω (Sum.inl i)) -
        WithLp.toLp 2 (fun i ↦ ϑ_star (Sum.inl i)))) atTop W_θ P P'' := by
  let proj : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → EuclideanSpace ℝ ι₁ := fun x ↦ WithLp.toLp 2
    fun i ↦ x (Sum.inl i)
  have hcomp := (est_tendstoInDistribution_sandwich hA_symm hA_unit hB hΨ0 hΨ_deriv hθ_meas hθ_cons
    hZ_approx hequicont hCLT hZ (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ
      (ι₁ ⊕ ι₂)) (sandwichCov A B)))).continuous_comp (show Continuous proj by fun_prop)
  have h_eq : (fun (n : ℕ) ω ↦ proj (√(n : ℝ) • (ϑ_hat n ω - ϑ_star))) = fun (n : ℕ) ω ↦
      √(n : ℝ) • (WithLp.toLp 2 (fun i ↦ ϑ_hat n ω (Sum.inl i)) - WithLp.toLp 2 fun i ↦ ϑ_star
        (Sum.inl i)) := by ext n ω i; simp [proj]
  have hlaw_proj : (multivariateGaussian (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (sandwichCov A B)).map
      proj = multivariateGaussian 0 (sandwichCovTheta A B) := by
    have hz : (WithLp.toLp 2 fun _ : ι₁ ↦ (0 : ℝ)) = 0 := by ext i; rfl
    simpa [proj, sandwichCovTheta_def, hz] using TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (posSemidef_sandwichCov_of_isSymm hA_symm hB) Sum.inl
  have hpm : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (sandwichCov A B)).map proj,
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι₁)) = ⟨P''.map W_θ, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw_proj.trans hW.map_eq.symm)
  rw [← h_eq]; exact ⟨hcomp.forall_aemeasurable, hW.aemeasurable, hpm ▸ hcomp.tendsto⟩

/-- **Nuisance-adjusted Schur-complement asymptotic normality** under Bartlett `B = A`. -/
theorem est_tendstoInDistribution_bartlett_theta [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {ψ : 𝒪 → EuclideanSpace ℝ (ι₁ ⊕ ι₂) → EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {O : (n : ℕ) → Ω n → Fin n → 𝒪} {Ψ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {A_θθ : Matrix ι₁ ι₁ ℝ} {A_θξ : Matrix ι₁ ι₂ ℝ} {A_ξθ : Matrix ι₂ ι₁ ℝ}
    {A_ξξ : Matrix ι₂ ι₂ ℝ} {ϑ_star : EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {ϑ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {Z : Ω' → EuclideanSpace ℝ (ι₁ ⊕ ι₂)} {W_θ : Ω'' → EuclideanSpace ℝ ι₁}
    (hA : (Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ).PosDef) (hΨ0 : Ψ ϑ_star = 0)
    (hΨ_deriv : HasFDerivAt Ψ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ)) ϑ_star)
    (hθ_meas : ∀ n, AEMeasurable (ϑ_hat n) (P n))
    (hθ_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖ϑ_hat n ω - ϑ_star‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • estSampleMean ψ (O n ω) (ϑ_hat n ω)‖}) atTop (𝓝 0))
    (hequicont : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε * ((√(n : ℝ))⁻¹ +
      ‖ϑ_hat n ω - ϑ_star‖) ≤ ‖(estSampleMean ψ (O n ω) (ϑ_hat n ω) - Ψ (ϑ_hat n ω)) -
        (estSampleMean ψ (O n ω) ϑ_star - Ψ ϑ_star)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean ψ (O n ω) ϑ_star)
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ)) P')
    (hW : HasLaw W_θ (multivariateGaussian 0 (schurComplementInfo A_θθ A_θξ A_ξθ A_ξξ)⁻¹) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 (fun i ↦ ϑ_hat n ω
      (Sum.inl i)) - WithLp.toLp 2 (fun i ↦ ϑ_star (Sum.inl i)))) atTop W_θ P P'' :=
  let A := Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ
  est_tendstoInDistribution_sandwich_theta hA.isHermitian.isSymm
    ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit) hA.posSemidef hΨ0 hΨ_deriv hθ_meas hθ_cons
    hZ_approx hequicont hCLT hZ ((sandwichCovTheta_eq_inv_schurComplement_of_bartlett hA).symm ▸ hW)

/-- **Godambe sandwich asymptotic normality for `sensitivityMatrix` and `variabilityMatrix`**:
specializes `est_tendstoInDistribution_sandwich` directly to the sensitivity and variability
matrices of an estimating function `ψ₀`, discharging `B.PosSemidef` from `L²(P₀)` integrability. -/
theorem est_tendstoInDistribution_godambe [Fintype ι] [DecidableEq ι]
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure[mΩ₀] Ω₀} [IsFiniteMeasure P₀]
    (ψ₀ : Ω₀ → EuclideanSpace ℝ ι → ι → ℝ)
    {ψ : 𝒪 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {O : (n : ℕ) → Ω n → Fin n → 𝒪}
    {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ϑ_star : EuclideanSpace ℝ ι}
    {ϑ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {W : Ω'' → EuclideanSpace ℝ ι} (e : ι → EuclideanSpace ℝ ι)
    (hA_symm : (sensitivityMatrix P₀ ψ₀ ϑ_star e).IsSymm)
    (hA_unit : IsUnit (sensitivityMatrix P₀ ψ₀ ϑ_star e).det)
    (hB_L2 : ∀ i, MemLp (fun ω₀ ↦ ψ₀ ω₀ ϑ_star i) 2 P₀) (hΨ0 : Ψ ϑ_star = 0)
    (hΨ_deriv : HasFDerivAt Ψ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(sensitivityMatrix P₀ ψ₀ ϑ_star e))) ϑ_star)
    (hθ_meas : ∀ n, AEMeasurable (ϑ_hat n) (P n))
    (hθ_cons : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖ϑ_hat n ω - ϑ_star‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖√(n : ℝ) • estSampleMean ψ (O n ω) (ϑ_hat n ω)‖}) atTop (𝓝 0))
    (hequicont : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε * ((√(n : ℝ))⁻¹ +
      ‖ϑ_hat n ω - ϑ_star‖) ≤ ‖(estSampleMean ψ (O n ω) (ϑ_hat n ω) - Ψ (ϑ_hat n ω)) -
        (estSampleMean ψ (O n ω) ϑ_star - Ψ ϑ_star)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean ψ (O n ω) ϑ_star)
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (variabilityMatrix P₀ fun ω₀ i ↦ ψ₀ ω₀ ϑ_star i)) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichCov (sensitivityMatrix P₀ ψ₀ ϑ_star e)
      (variabilityMatrix P₀ fun ω₀ i ↦ ψ₀ ω₀ ϑ_star i))) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (ϑ_hat n ω - ϑ_star)) atTop W P P'' :=
  est_tendstoInDistribution_sandwich hA_symm hA_unit (posSemidef_variabilityMatrix hB_L2)
    hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT hZ hW

end AsymptoticNormality

/-! ### 4. Concrete `Fin 1 ⊕ Fin 1` (`2 × 2`) Non-Degenerate Witness -/

section NonDegenerateWitness

private def mat1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
private def witnessA_θθ : Matrix (Fin 1) (Fin 1) ℝ := mat1 4
private def witnessA_θξ : Matrix (Fin 1) (Fin 1) ℝ := mat1 1
private def witnessA_ξθ : Matrix (Fin 1) (Fin 1) ℝ := mat1 1
private def witnessA_ξξ : Matrix (Fin 1) (Fin 1) ℝ := mat1 1
private def witnessA := Matrix.fromBlocks witnessA_θθ witnessA_θξ witnessA_ξθ witnessA_ξξ
private def witnessB := Matrix.fromBlocks (mat1 9) (mat1 0) (mat1 0) (mat1 1)
private abbrev WitnessE := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
private def witnessϑ : WitnessE := EuclideanSpace.single (Sum.inl 0) (1 : ℝ)
private def witnessψ (o ϑ : WitnessE) : WitnessE :=
  (-(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA)) (ϑ - witnessϑ) + o
private def witnessO (n : ℕ) (ω : WitnessE) (_ : Fin n) : WitnessE := (√(n : ℝ))⁻¹ • ω
private def witnessΨ (ϑ : WitnessE) : WitnessE :=
  (-(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA)) (ϑ - witnessϑ)
private def witnessϑHat (n : ℕ) (ω : WitnessE) : WitnessE :=
  witnessϑ + (√(n : ℝ))⁻¹ • (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA⁻¹) ω

private lemma posDef_twoByTwo {a b c d : ℝ} (hbc : b = c) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (Matrix.fromBlocks (mat1 a) (mat1 b) (mat1 c) (mat1 d)).PosDef := by
  have hherm : (Matrix.fromBlocks (mat1 a) (mat1 b) (mat1 c) (mat1 d)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [mat1, hbc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hquad : a * (star x ⬝ᵥ (Matrix.fromBlocks (mat1 a) (mat1 b) (mat1 c) (mat1 d)) *ᵥ x) =
      (a * x (Sum.inl 0) + b * x (Sum.inr 0)) ^ 2 + (a * d - b ^ 2) * x (Sum.inr 0) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, mat1, Matrix.of_apply, hbc]
    ring
  by_contra! hle
  have hprod := mul_nonpos_of_nonneg_of_nonpos ha.le hle
  rw [hquad] at hprod
  have h1 : 0 ≤ (a * x (Sum.inl 0) + b * x (Sum.inr 0)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (a * d - b ^ 2) * x (Sum.inr 0) ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
  have hx1 : x (Sum.inr 0) = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hx0_sq : (a * x (Sum.inl 0) + b * x (Sum.inr 0)) ^ 2 = 0 := by nlinarith
  have hx0 : x (Sum.inl 0) = 0 :=
    (mul_eq_zero.mp (by simpa [hx1] using sq_eq_zero_iff.mp hx0_sq)).resolve_left ha.ne'
  exact hx (funext fun k ↦ by rcases k with i | i <;> fin_cases i <;> [exact hx0; exact hx1])

private lemma witnessA_posDef : witnessA.PosDef := posDef_twoByTwo rfl (by norm_num) (by norm_num)
private lemma witnessB_posDef : witnessB.PosDef := posDef_twoByTwo rfl (by norm_num) (by norm_num)

private lemma witnessA_inv_eq : witnessA⁻¹ =
    Matrix.fromBlocks (mat1 (1 / 3)) (mat1 (-1 / 3)) (mat1 (-1 / 3)) (mat1 (4 / 3)) :=
  Matrix.inv_eq_right_inv (by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [witnessA, witnessA_θθ, witnessA_θξ, witnessA_ξθ, witnessA_ξξ, mat1, Matrix.mul_apply,
        Fintype.sum_sum_type] <;> norm_num)

private lemma witness_sensitivityMatrix_eq :
    sensitivityMatrix (multivariateGaussian 0 witnessB) (fun o ϑ k ↦ witnessψ o ϑ k) witnessϑ
      (fun j ↦ EuclideanSpace.single j 1) = witnessA := by
  ext i j; rw [sensitivityMatrix_apply]
  have hder (o : WitnessE) : HasFDerivAt (fun t ↦ witnessψ o t i)
      ((PiLp.proj 2 (fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) i).comp
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA))) witnessϑ := by
    have haff : (fun t ↦ witnessψ o t) =
        fun t ↦ (-(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA)) t +
          (o - (-(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA)) witnessϑ) := by
      ext t k; simp [witnessψ]; ring
    have hfull : HasFDerivAt (fun t ↦ witnessψ o t)
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA)) witnessϑ := by
      rw [haff]
      exact ((-(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA)).hasFDerivAt (x := witnessϑ)).add_const _
    exact (PiLp.proj 2 (fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) i).hasFDerivAt.comp witnessϑ hfull
  have hpt (o : WitnessE) :
      fderiv ℝ (fun t ↦ witnessψ o t i) witnessϑ (EuclideanSpace.single j 1) = -witnessA i j := by
    rw [(hder o).fderiv]
    simp
  simp_rw [hpt, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    neg_neg]

private lemma witness_variabilityMatrix_eq :
    variabilityMatrix (multivariateGaussian 0 witnessB) (fun o k ↦ witnessψ o witnessϑ k) =
      witnessB := by
  ext i j; rw [variabilityMatrix_apply]
  have hψ0 : (fun o : WitnessE ↦ witnessψ o witnessϑ i) = fun o ↦ o i := by
    ext o; simp [witnessψ]
  have hψ0' : (fun o : WitnessE ↦ witnessψ o witnessϑ j) = fun o ↦ o j := by
    ext o; simp [witnessψ]
  rw [hψ0, hψ0']
  exact covariance_eval_multivariateGaussian witnessB_posDef.posSemidef i j

private lemma witness_hLaw :
    HasLaw (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA⁻¹ : WitnessE → WitnessE)
      (multivariateGaussian 0 (sandwichCov witnessA witnessB))
      (multivariateGaussian 0 witnessB) := by
  refine ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA⁻¹).continuous.measurable.aemeasurable, ?_⟩
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : WitnessE) witnessB_posDef.posSemidef witnessA⁻¹ 0
  have hfun : (fun x ↦ witnessA⁻¹.toEuclideanLin x + 0) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA⁻¹ : WitnessE → WitnessE) := by ext x k; simp
  rwa [hfun, map_zero, add_zero, ← inv_mul_inv_eq_inv_mul_inv_transpose_of_isSymm
    witnessA_posDef.isHermitian.isSymm witnessB] at hmap

private lemma witness_dist_aux : witnessϑ ≠ 0 ∧ witnessΨ witnessϑ = 0 ∧
    HasFDerivAt witnessΨ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-witnessA)) witnessϑ ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean witnessψ (witnessO n ω)
      witnessϑ) atTop id (fun _ ↦ multivariateGaussian 0 witnessB)
      (multivariateGaussian 0 witnessB) ∧ TendstoInDistribution (fun (n : ℕ) ω ↦
      √(n : ℝ) • (witnessϑHat n ω - witnessϑ)) atTop (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA⁻¹ :
        WitnessE → WitnessE) (fun _ ↦ multivariateGaussian 0 witnessB)
      (multivariateGaussian 0 witnessB) := by
  let P₀ : Measure WitnessE := multivariateGaussian 0 witnessB
  let LA_inv := Matrix.toEuclideanCLM (𝕜 := ℝ) witnessA⁻¹
  have hϑ_ne : witnessϑ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : WitnessE ↦ v (Sum.inl 0)) h; simp [witnessϑ] at this
  have hA_unit := (Matrix.isUnit_iff_isUnit_det witnessA).mp witnessA_posDef.isUnit
  have hΨ0 : witnessΨ witnessϑ = 0 := by dsimp [witnessΨ]; simp
  have hΨ_deriv : HasFDerivAt witnessΨ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-witnessA)) witnessϑ := by
    rw [show witnessΨ = fun ϑ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-witnessA)) ϑ -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-witnessA)) witnessϑ from
      by ext ϑ k; simp [witnessΨ, Matrix.toEuclideanCLM_apply]; ring]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (-witnessA)).hasFDerivAt (x := witnessϑ)).sub_const _
  have hmean : ∀ {n : ℕ}, 0 < n → ∀ ω ϑ, estSampleMean witnessψ (witnessO n ω) ϑ =
      witnessΨ ϑ + (√(n : ℝ))⁻¹ • ω := fun {n} hn ω ϑ ↦ by
    rw [estSampleMean_def]; simp only [witnessψ, witnessO, witnessΨ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne'), one_smul]
  have hmap_c (f : ℕ → WitnessE → WitnessE) (g : WitnessE → WitnessE) (hf : ∀ n, Measurable (f n))
      (hg : Measurable g) (heq : ∀ {n : ℕ}, 0 < n → ∀ ω, f n ω = g ω) :
      TendstoInDistribution f atTop g (fun _ ↦ P₀) P₀ := by
    refine ⟨fun n ↦ (hf n).aemeasurable, hg.aemeasurable, Tendsto.congr' ?_
      (tendstoInDistribution_const hg.aemeasurable).tendsto⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact ProbabilityMeasure.toMeasure_injective
      (congrArg (fun φ ↦ P₀.map φ) (funext (heq hn))).symm
  have hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean witnessψ
      (witnessO n ω) witnessϑ) atTop id (fun _ ↦ P₀) P₀ :=
    hmap_c _ id (fun n ↦ by dsimp only [estSampleMean, witnessψ, witnessO]; fun_prop) measurable_id
      fun {n} hn ω ↦ by dsimp only [id]; rw [hmean hn, hΨ0, zero_add, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', one_smul]
  have h_emp {S : ℕ → Set WitnessE} (hS : ∀ n : ℕ, 0 < n → ∀ ω, ω ∉ S n) :
      Tendsto (fun n : ℕ ↦ P₀.real (S n)) atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [Set.eq_empty_of_forall_notMem (hS n hn)])
  have hZ_approx (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ ↦ P₀.real {ω | ε ≤ ‖√(n : ℝ) •
      estSampleMean witnessψ (witnessO n ω) (witnessϑHat n ω)‖}) atTop (𝓝 0) :=
    h_emp fun n hn ω (h : ε ≤ _) ↦ by
      have hz : estSampleMean witnessψ (witnessO n ω) (witnessϑHat n ω) = 0 := by
        rw [hmean hn]; have hLA := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
          (isUnit_iff_ne_zero.mp hA_unit) ω
        dsimp [witnessΨ, witnessϑHat]
        rw [add_sub_cancel_left, neg_apply, map_smul, hLA, neg_add_cancel]
      rw [hz, smul_zero, norm_zero] at h; exact not_lt_of_ge h hε
  have hequicont (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ ↦ P₀.real {ω | ε * ((√(n : ℝ))⁻¹ +
      ‖witnessϑHat n ω - witnessϑ‖) ≤ ‖(estSampleMean witnessψ (witnessO n ω) (witnessϑHat n ω) -
        witnessΨ (witnessϑHat n ω)) - (estSampleMean witnessψ (witnessO n ω) witnessϑ -
        witnessΨ witnessϑ)‖}) atTop (𝓝 0) := h_emp fun n hn ω h ↦ by
    have h' : ε * ((√(n : ℝ))⁻¹ + ‖witnessϑHat n ω - witnessϑ‖) ≤ _ := h
    rw [hmean hn, hmean hn, show ((witnessΨ (witnessϑHat n ω) + (√(n : ℝ))⁻¹ • ω) - witnessΨ
      (witnessϑHat n ω)) - ((witnessΨ witnessϑ + (√(n : ℝ))⁻¹ • ω) - witnessΨ witnessϑ) = 0 from
        by abel, norm_zero] at h'; exact not_lt_of_ge h' (mul_pos hε (add_pos_of_pos_of_nonneg
          (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) (norm_nonneg _)))
  have hθ_cons (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ ↦ P₀.real {ω | ε ≤ ‖witnessϑHat n ω -
      witnessϑ‖}) atTop (𝓝 0) := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (hmap_c _ (fun ω ↦ LA_inv ω)
      (fun n ↦ by dsimp only [witnessϑHat]; fun_prop) LA_inv.continuous.measurable fun {n} hn ω ↦
        by dsimp [witnessϑHat, LA_inv]; rw [add_sub_cancel_left, smul_smul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne', one_smul]) hε
  have hB_L2 : ∀ i, MemLp (fun o : WitnessE ↦ witnessψ o witnessϑ i) 2 P₀ := fun i ↦ by
    have heq : (fun o : WitnessE ↦ witnessψ o witnessϑ i) = fun o ↦ o i := by
      ext o; simp [witnessψ]
    rw [heq]
    exact IsGaussian.memLp_dual P₀ (EuclideanSpace.proj i) 2 (by simp)
  exact ⟨hϑ_ne, hΨ0, hΨ_deriv, hCLT, est_tendstoInDistribution_godambe
    (fun o ϑ k ↦ witnessψ o ϑ k) (fun j ↦ EuclideanSpace.single j 1)
    (witness_sensitivityMatrix_eq ▸ witnessA_posDef.isHermitian.isSymm)
    (witness_sensitivityMatrix_eq ▸ hA_unit) hB_L2 hΨ0
    (witness_sensitivityMatrix_eq ▸ hΨ_deriv)
    (fun n ↦ (by dsimp only [witnessϑHat]; fun_prop :
      Measurable (fun ω ↦ witnessϑHat n ω)).aemeasurable)
    hθ_cons hZ_approx hequicont hCLT (witness_variabilityMatrix_eq ▸ HasLaw.id)
    ((witness_sensitivityMatrix_eq.symm ▸ witness_variabilityMatrix_eq.symm ▸ witness_hLaw))⟩

/-- Concrete non-degenerate `Fin 1 ⊕ Fin 1` (`2 × 2`) witness with non-diagonal sensitivity
`A = [[4, 1], [1, 1]]` and distinct misspecified variability `B = diag(9, 1)`:
`A` and `B` equal `sensitivityMatrix` and `variabilityMatrix` of `witnessψ`, `A` and `B` are PD,
the Schur complement equals the `1 × 1` matrix `3`, `A_θθ⁻¹ ≤ schurComplementInfo⁻¹` strictly,
`sandwichCovTheta A A = 1/3`, `sandwichCovTheta A B = 10/9`, and sandwich AN holds. -/
theorem exists_misspec_schur_sandwich_witness : Nontrivial (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ∧
    ∃ (A_θθ : Matrix (Fin 1) (Fin 1) ℝ) (A_θξ : Matrix (Fin 1) (Fin 1) ℝ)
      (A_ξθ : Matrix (Fin 1) (Fin 1) ℝ) (A_ξξ : Matrix (Fin 1) (Fin 1) ℝ)
      (B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      let A := Matrix.fromBlocks A_θθ A_θξ A_ξθ A_ξξ
      A ≠ B ∧ A.PosDef ∧ B.PosDef ∧
      schurComplementInfo A_θθ A_θξ A_ξθ A_ξξ = Matrix.of (fun _ _ ↦ (3 : ℝ)) ∧
      A_θθ⁻¹ ≤ (schurComplementInfo A_θθ A_θξ A_ξθ A_ξξ)⁻¹ ∧
      A_θθ⁻¹ ≠ (schurComplementInfo A_θθ A_θξ A_ξθ A_ξξ)⁻¹ ∧
      sandwichCovTheta A A = Matrix.of (fun _ _ ↦ (1 / 3 : ℝ)) ∧
      sandwichCovTheta A B = Matrix.of (fun _ _ ↦ (10 / 9 : ℝ)) ∧
      ∃ (ψ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →
          EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (O : (n : ℕ) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →
          Fin n → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (Ψ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →
          EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (ϑ_star : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        (ϑ_hat : (n : ℕ) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →
          EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)), ϑ_star ≠ 0 ∧ Ψ ϑ_star = 0 ∧
        sensitivityMatrix (multivariateGaussian 0 B) (fun o ϑ k ↦ ψ o ϑ k) ϑ_star
          (fun j ↦ EuclideanSpace.single j 1) = A ∧
        variabilityMatrix (multivariateGaussian 0 B) (fun o k ↦ ψ o ϑ_star k) = B ∧
        HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (-A)) ϑ_star ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • estSampleMean ψ (O n ω) ϑ_star)
          atTop id (fun _ ↦ multivariateGaussian 0 B) (multivariateGaussian 0 B) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (ϑ_hat n ω - ϑ_star)) atTop
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) (fun _ ↦ multivariateGaussian 0 B)
          (multivariateGaussian 0 B) ∧ HasLaw (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
          (multivariateGaussian 0 (sandwichCov A B)) (multivariateGaussian 0 B) := by
  have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))⁻¹ =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hschur_val : schurComplementInfo witnessA_θθ witnessA_θξ witnessA_ξθ witnessA_ξξ =
      Matrix.of (fun _ _ ↦ (3 : ℝ)) := by
    rw [schurComplementInfo_def, witnessA_ξξ, mat1, h1]
    ext i j; fin_cases i; fin_cases j
    simp [witnessA_θθ, witnessA_θξ, witnessA_ξθ, mat1, Matrix.mul_apply]; norm_num
  have hschur_inv : (schurComplementInfo witnessA_θθ witnessA_θξ witnessA_ξθ witnessA_ξξ)⁻¹ =
      Matrix.of (fun _ _ ↦ (1 / 3 : ℝ)) := by
    rw [hschur_val]; exact Matrix.inv_eq_right_inv
      (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hA11_inv : witnessA_θθ⁻¹ = Matrix.of (fun _ _ ↦ (1 / 4 : ℝ)) := Matrix.inv_eq_right_inv
    (by ext i j; fin_cases i; fin_cases j; simp [witnessA_θθ, mat1, Matrix.mul_apply])
  obtain ⟨hϑ_ne, hΨ0, hΨd, hclt, hdist⟩ := witness_dist_aux
  exact ⟨⟨0, EuclideanSpace.single (Sum.inl 0) (1 : ℝ), fun h ↦ by
      have := congrArg (fun v : WitnessE ↦ v (Sum.inl 0)) h; simp at this⟩,
    witnessA_θθ, witnessA_θξ, witnessA_ξθ, witnessA_ξξ, witnessB,
    fun h ↦ by have := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
               simp [witnessB, witnessA_θξ, mat1] at this,
    witnessA_posDef, witnessB_posDef, hschur_val, inv_le_inv_schurComplementInfo witnessA_posDef,
    fun h ↦ by rw [hA11_inv, hschur_inv] at h; have := congrFun (congrFun h 0) 0; norm_num at this,
    by have hw : (Matrix.fromBlocks witnessA_θθ witnessA_θξ witnessA_ξθ witnessA_ξξ).PosDef :=
         witnessA_posDef
       simpa [witnessA] using (sandwichCovTheta_eq_inv_schurComplement_of_bartlett hw).trans
         hschur_inv,
    by change sandwichCovTheta witnessA witnessB = Matrix.of (fun _ _ ↦ (10 / 9 : ℝ))
       rw [sandwichCovTheta_def, sandwichCov_def, witnessA_inv_eq]; ext i j; fin_cases i
       fin_cases j; simp [witnessB, mat1, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num,
    witnessψ, witnessO, witnessΨ, witnessϑ, witnessϑHat, hϑ_ne, hΨ0,
    witness_sensitivityMatrix_eq, witness_variabilityMatrix_eq, hΨd, hclt, hdist, witness_hLaw⟩

end NonDegenerateWitness

end Papers.arxiv_2608_23960
