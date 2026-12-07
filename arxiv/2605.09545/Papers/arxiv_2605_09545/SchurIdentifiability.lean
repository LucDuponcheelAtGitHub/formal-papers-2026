module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09545.CompactIdentifiability
public import Papers.arxiv_2605_09545.SamplingConcentration

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur-Complement Spectral Lower Bound and Sample-Isotropy Chain

This module formalizes the Schur-complement spectral lower bound and end-to-end
identifiability-to-sample-isotropy chain from Section 5.3 ("Identifiability bridge and
Schur-complement condition", lines 364–380, Equations (30)–(31)) of
`main.tex` (`arXiv:2605.09545`) under standard Lean axioms:

1. **Block Schur-complement spectral lower bound** (Equations (30)–(31)): `schurComplement`,
   `schurCongruenceFactor`, `fromBlocks_eq_transpose_mul_blockDiag_mul`,
   `l2_opNorm_schurCongruenceInv_le`, `smul_one_le_fromBlocks_of_schur`, and
   `lambdaMin_fromBlocks_schur_ge`.
2. **Population regression Gram, optimal linear projection, and sample-isotropy chain**:
   `popCenteredCrossCov`, `popCenteredRegGram`, `popLinearProj`, `linProjResidual`,
   `popCondResCov`, `popCondResCov_eq_schurComplement`, `popLinearProj_minimizes_mse`,
   `popStdRegGram`, `popStdCoupling`, `lambdaMin_popCenteredRegGram_ge`,
   `lambdaMin_popStdRegGram_ge`, `identifiability_to_sample_isotropy_of_ae`,
   `identifiability_to_sample_isotropy_of_isCompact`, and `identifiability_to_sample_isotropy`.
3. **Concrete non-vacuity witness** (`section53_nonvacuity_witness`) instantiating the complete
   identifiability and Schur-complement hypotheses on `[-1, 1]` with quadratic features
   `ψ(x) = [x, x²]` and independent bounded control `u ∈ [-1, 1]`.

## Main declarations

* `Papers.arxiv_2605_09545.schurComplement`, `Papers.arxiv_2605_09545.schurComplement_def`,
  `Papers.arxiv_2605_09545.schurComplement_apply`,
  `Papers.arxiv_2605_09545.schurCongruenceFactor`,
  `Papers.arxiv_2605_09545.schurCongruenceFactor_def`,
  `Papers.arxiv_2605_09545.schurCongruenceFactor_mul_inv`,
  `Papers.arxiv_2605_09545.fromBlocks_eq_transpose_mul_blockDiag_mul`,
  `Papers.arxiv_2605_09545.l2_opNorm_schurCongruenceInv_le`,
  `Papers.arxiv_2605_09545.smul_one_le_fromBlocks_of_schur`,
  `Papers.arxiv_2605_09545.lambdaMin_fromBlocks_schur_ge`
* `Papers.arxiv_2605_09545.popCenteredCrossCov`,
  `Papers.arxiv_2605_09545.popCenteredRegGram`,
  `Papers.arxiv_2605_09545.popCenteredRegGram_eq_fromBlocks`,
  `Papers.arxiv_2605_09545.popLinearProj`,
  `Papers.arxiv_2605_09545.linProjResidual`,
  `Papers.arxiv_2605_09545.popCondResCov`,
  `Papers.arxiv_2605_09545.popSecondMoment_linProjResidual_eq`,
  `Papers.arxiv_2605_09545.popSecondMoment_linProjResidual_eq_schur_add`,
  `Papers.arxiv_2605_09545.popCondResCov_eq_schurComplement`,
  `Papers.arxiv_2605_09545.popLinearProj_minimizes_mse`,
  `Papers.arxiv_2605_09545.popStdRegGram`,
  `Papers.arxiv_2605_09545.popStdRegGram_eq_scale_mul_centered_mul_scale`,
  `Papers.arxiv_2605_09545.popStdCoupling`,
  `Papers.arxiv_2605_09545.popStdCoupling_nonneg`,
  `Papers.arxiv_2605_09545.popStdCoupling_eq_norm_of_stdDev_le_one`,
  `Papers.arxiv_2605_09545.lambdaMin_popCenteredRegGram_ge`,
  `Papers.arxiv_2605_09545.lambdaMin_popStdRegGram_ge`,
  `Papers.arxiv_2605_09545.identifiability_to_sample_isotropy_of_ae`,
  `Papers.arxiv_2605_09545.identifiability_to_sample_isotropy_of_isCompact`,
  `Papers.arxiv_2605_09545.identifiability_to_sample_isotropy`
* `Papers.arxiv_2605_09545.witnessOpenBall`,
  `Papers.arxiv_2605_09545.witnessStateMeasure`,
  `Papers.arxiv_2605_09545.witnessNoiseMeasure`,
  `Papers.arxiv_2605_09545.witnessJointMeasure`,
  `Papers.arxiv_2605_09545.witnessQuadDict1D`,
  `Papers.arxiv_2605_09545.witnessIndepControl`,
  `Papers.arxiv_2605_09545.section53_nonvacuity_witness`

## Source correspondence

* `main.tex`, Section 5.3 (lines 364–380): Equations (30)–(31).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Block Schur-Complement Spectral Lower Bound -/

section BlockSchurSpectrum

private lemma sum_sq_sub_mulVec_le {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    (M : Matrix d m ℝ) (u : d → ℝ) (y : m → ℝ) :
    (u - M *ᵥ y) ⬝ᵥ (u - M *ᵥ y) + y ⬝ᵥ y ≤ (1 + ‖M‖) ^ 2 * (u ⬝ᵥ u + y ⬝ᵥ y) := by
  let uLp : EuclideanSpace ℝ d := WithLp.toLp 2 u
  let yLp : EuclideanSpace ℝ m := WithLp.toLp 2 y
  let myLp : EuclideanSpace ℝ d := (EuclideanSpace.equiv d ℝ).symm (M *ᵥ yLp.ofLp)
  have hsub_sq : (u - M *ᵥ y) ⬝ᵥ (u - M *ᵥ y) = ‖uLp - myLp‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, uLp, myLp, yLp]
  have hu_sq : u ⬝ᵥ u = ‖uLp‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, uLp]
  have hy_sq : y ⬝ᵥ y = ‖yLp‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, yLp]
  have hnorm_le : ‖uLp - myLp‖ ≤ ‖uLp‖ + ‖M‖ * ‖yLp‖ :=
    (norm_sub_le uLp myLp).trans (by have := Matrix.l2_opNorm_mulVec M yLp; gcongr)
  have hγ : 0 ≤ ‖M‖ := norm_nonneg _
  rw [hsub_sq, hu_sq, hy_sq]
  calc ‖uLp - myLp‖ ^ 2 + ‖yLp‖ ^ 2
      ≤ (‖uLp‖ + ‖M‖ * ‖yLp‖) ^ 2 + ‖yLp‖ ^ 2 := by gcongr
    _ ≤ (1 + ‖M‖) ^ 2 * (‖uLp‖ ^ 2 + ‖yLp‖ ^ 2) := by
          nlinarith [sq_nonneg (‖uLp‖ - ‖yLp‖), sq_nonneg ‖uLp‖, sq_nonneg ‖yLp‖,
            mul_nonneg hγ (sq_nonneg ‖uLp‖)]

private lemma posDef_of_pos_smul_one_le {d : Type*} [DecidableEq d] {A : Matrix d d ℝ} {α : ℝ}
    (hα : 0 < α) (hA : α • (1 : Matrix d d ℝ) ≤ A) : A.PosDef := by
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hα).add_posSemidef (Matrix.le_iff.mp hA)

variable {d m : Type*} [Fintype d] [DecidableEq d]

/-- Schur complement `D - Bᵀ * A⁻¹ * B` of `A` in `fromBlocks A B Bᵀ D`. -/
def schurComplement (A : Matrix d d ℝ) (B : Matrix d m ℝ) (D : Matrix m m ℝ) : Matrix m m ℝ :=
  D - Bᵀ * A⁻¹ * B

/-- Definitional unfolding of `schurComplement`. -/
lemma schurComplement_def (A : Matrix d d ℝ) (B : Matrix d m ℝ) (D : Matrix m m ℝ) :
    schurComplement A B D = D - Bᵀ * A⁻¹ * B := by rfl

/-- Entrywise evaluation of `schurComplement`. -/
@[simp, grind =]
lemma schurComplement_apply (A : Matrix d d ℝ) (B : Matrix d m ℝ) (D : Matrix m m ℝ) (i j : m) :
    schurComplement A B D i j = D i j - (Bᵀ * A⁻¹ * B) i j := by rfl

/-- Upper block-unitriangular congruence factor `fromBlocks 1 (A⁻¹ * B) 0 1`. -/
def schurCongruenceFactor [DecidableEq m] (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    Matrix (d ⊕ m) (d ⊕ m) ℝ :=
  Matrix.fromBlocks 1 (A⁻¹ * B) 0 1

/-- Definitional unfolding of `schurCongruenceFactor`. -/
lemma schurCongruenceFactor_def [DecidableEq m] (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    schurCongruenceFactor A B = Matrix.fromBlocks 1 (A⁻¹ * B) 0 1 := by rfl

/-- `schurCongruenceFactor A B` and `fromBlocks 1 (-(A⁻¹ * B)) 0 1` are two-sided inverses. -/
theorem schurCongruenceFactor_mul_inv [Fintype m] [DecidableEq m]
    (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    schurCongruenceFactor A B * Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 = 1 ∧
      Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 * schurCongruenceFactor A B = 1 := by
  constructor <;>
    simp [schurCongruenceFactor_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Exact congruence identity
`fromBlocks A B Bᵀ D = Lᵀ * fromBlocks A 0 0 (schurComplement A B D) * L`. -/
theorem fromBlocks_eq_transpose_mul_blockDiag_mul [Fintype m] [DecidableEq m]
    {A : Matrix d d ℝ} (hA_symm : A.IsSymm) (hA_unit : IsUnit A)
    (B : Matrix d m ℝ) (D : Matrix m m ℝ) :
    Matrix.fromBlocks A B Bᵀ D =
      (schurCongruenceFactor A B)ᵀ * Matrix.fromBlocks A 0 0 (schurComplement A B D) *
        schurCongruenceFactor A B := by
  let : Invertible A := hA_unit.invertible
  have hAAinv : A * A⁻¹ = 1 := by simp [← invOf_eq_nonsing_inv]
  have hAinvA : A⁻¹ * A = 1 := by simp [← invOf_eq_nonsing_inv]
  have hAinv_symm : (A⁻¹).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSymm.mpr hA_symm).inv
  have h12 : A * (A⁻¹ * B) = B := by rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
  have h21 : (A⁻¹ * B)ᵀ * A = Bᵀ := by
    rw [Matrix.transpose_mul, hAinv_symm.eq, Matrix.mul_assoc, hAinvA, Matrix.mul_one]
  rw [schurCongruenceFactor_def, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
    Matrix.transpose_one, h12, h21, ← Matrix.mul_assoc]
  congr 1; simp [schurComplement_def, Matrix.mul_assoc]

/-- Euclidean operator norm bound `‖fromBlocks 1 (-(A⁻¹ * B)) 0 1‖ ≤ 1 + ‖A⁻¹ * B‖`. -/
theorem l2_opNorm_schurCongruenceInv_le [Fintype m] [DecidableEq m]
    (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    ‖Matrix.fromBlocks (1 : Matrix d d ℝ) (-(A⁻¹ * B)) 0 (1 : Matrix m m ℝ)‖ ≤ 1 + ‖A⁻¹ * B‖ := by
  rw [Matrix.l2_opNorm_def]
  set T := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
    (Matrix.fromBlocks (1 : Matrix d d ℝ) (-(A⁻¹ * B)) 0 (1 : Matrix m m ℝ))
  refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun z ↦ ?_
  let z₁ : d → ℝ := fun i ↦ z.ofLp (Sum.inl i); let z₂ : m → ℝ := fun j ↦ z.ofLp (Sum.inr j)
  have hTz : (T z).ofLp = Sum.elim (z₁ - (A⁻¹ * B) *ᵥ z₂) z₂ := by
    change Matrix.fromBlocks (1 : Matrix d d ℝ) (-(A⁻¹ * B)) 0 (1 : Matrix m m ℝ) *ᵥ z.ofLp = _
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, zero_add, sub_eq_add_neg]
    rfl
  have hT_sq : ‖T z‖ ^ 2 = (z₁ - (A⁻¹ * B) *ᵥ z₂) ⬝ᵥ (z₁ - (A⁻¹ * B) *ᵥ z₂) + z₂ ⬝ᵥ z₂ := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, hTz]; simp [dotProduct, sq]
  have hz_sq : ‖z‖ ^ 2 = z₁ ⬝ᵥ z₁ + z₂ ⬝ᵥ z₂ := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; simp [dotProduct, sq, z₁, z₂]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hT_sq, mul_pow, hz_sq]
  exact sum_sq_sub_mulVec_le (A⁻¹ * B) z₁ z₂

/-- Loewner lower bound for `fromBlocks A B Bᵀ D` via its Schur complement. -/
theorem smul_one_le_fromBlocks_of_schur [Fintype m] [DecidableEq m]
    {A : Matrix d d ℝ} {B : Matrix d m ℝ} {D : Matrix m m ℝ}
    {α β : ℝ} (hα : 0 < α) (hA : α • (1 : Matrix d d ℝ) ≤ A) (hβ : 0 < β)
    (hS : β • (1 : Matrix m m ℝ) ≤ schurComplement A B D) :
    (min α β / (1 + ‖A⁻¹ * B‖) ^ 2) • (1 : Matrix (d ⊕ m) (d ⊕ m) ℝ) ≤
      Matrix.fromBlocks A B Bᵀ D := by
  have hA_pd : A.PosDef := posDef_of_pos_smul_one_le hα hA
  have hA_symm : A.IsSymm := isHermitian_iff_isSymm.mp hA_pd.isHermitian
  have hD_symm : D.IsSymm := by
    have hBAB := isHermitian_iff_isSymm.mp
      (isHermitian_conjTranspose_mul_mul B (isHermitian_iff_isSymm.mpr hA_symm).inv)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hBAB
    have hS_symm : (schurComplement A B D).IsSymm := by
      simpa only [sub_add_cancel] using
        (isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hS).isHermitian).add (isSymm_one.smul β)
    simpa only [schurComplement_def, sub_add_cancel] using hS_symm.add hBAB
  have hG_symm : (Matrix.fromBlocks A B Bᵀ D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hA_symm.eq, hD_symm.eq,
      Matrix.transpose_transpose]
  let : Invertible A := hA_pd.isUnit.invertible
  let γ : ℝ := ‖A⁻¹ * B‖; let μ₀ : ℝ := min α β / (1 + γ) ^ 2
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hG_symm.sub (isSymm_one.smul μ₀))) fun z ↦ ?_
  let x : d → ℝ := fun i ↦ z (Sum.inl i); let y : m → ℝ := fun j ↦ z (Sum.inr j)
  have hschur := Matrix.schur_complement_eq₁₁ B D x y hA_pd.isHermitian
  simp only [star_trivial, conjTranspose_eq_transpose_of_trivial] at hschur
  rw [show x ⊕ᵥ y = z by ext (i | j) <;> rfl, ← dotProduct_mulVec, ← dotProduct_mulVec,
    ← dotProduct_mulVec] at hschur
  let u := x + (A⁻¹ * B) *ᵥ y
  have hquad_A : α * (u ⬝ᵥ u) ≤ u ⬝ᵥ A *ᵥ u := by
    have hq := (Matrix.le_iff.mp hA).re_dotProduct_nonneg u
    simpa only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hq
  have hquad_S : β * (y ⬝ᵥ y) ≤ y ⬝ᵥ schurComplement A B D *ᵥ y := by
    have hq := (Matrix.le_iff.mp hS).re_dotProduct_nonneg y
    simpa only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, schurComplement_def] using hq
  have hmin_le : min α β * (u ⬝ᵥ u + y ⬝ᵥ y) ≤ z ⬝ᵥ Matrix.fromBlocks A B Bᵀ D *ᵥ z := by
    have hdot1 : 0 ≤ u ⬝ᵥ u := by simp [dotProduct, Finset.sum_nonneg, mul_self_nonneg]
    have hdot2 : 0 ≤ y ⬝ᵥ y := by simp [dotProduct, Finset.sum_nonneg, mul_self_nonneg]
    rw [hschur, mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left α β) hdot1).trans hquad_A)
      ((mul_le_mul_of_nonneg_right (min_le_right α β) hdot2).trans hquad_S)
  have hdiv : (z ⬝ᵥ z) / (1 + γ) ^ 2 ≤ u ⬝ᵥ u + y ⬝ᵥ y := (div_le_iff₀' (by positivity)).mpr (by
    rw [show z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y by simp [dotProduct, Fintype.sum_sum_type, x, y],
      show x = u - (A⁻¹ * B) *ᵥ y by simp [u]]
    exact sum_sq_sub_mulVec_le (A⁻¹ * B) u y)
  have hfinal : μ₀ * (z ⬝ᵥ z) ≤ z ⬝ᵥ Matrix.fromBlocks A B Bᵀ D *ᵥ z := calc
    μ₀ * (z ⬝ᵥ z) = min α β * ((z ⬝ᵥ z) / (1 + γ) ^ 2) := by simp only [μ₀]; ring
    _ ≤ min α β * (u ⬝ᵥ u + y ⬝ᵥ y) := mul_le_mul_of_nonneg_left hdiv (lt_min hα hβ).le
    _ ≤ z ⬝ᵥ Matrix.fromBlocks A B Bᵀ D *ᵥ z := hmin_le
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] using hfinal

/-- Spectral lower bound for `Matrix.lambdaMin` of `fromBlocks A B Bᵀ D` via the Schur complement.
-/
theorem lambdaMin_fromBlocks_schur_ge [Fintype m] [DecidableEq m] [Nonempty (d ⊕ m)]
    {A : Matrix d d ℝ} {B : Matrix d m ℝ} {D : Matrix m m ℝ} {α β : ℝ} (hα : 0 < α)
    (hA : α • (1 : Matrix d d ℝ) ≤ A) (hβ : 0 < β)
    (hS : β • (1 : Matrix m m ℝ) ≤ schurComplement A B D) :
    min α β / (1 + ‖A⁻¹ * B‖) ^ 2 ≤ (Matrix.fromBlocks A B Bᵀ D).lambdaMin := by
  have hle := smul_one_le_fromBlocks_of_schur hα hA hβ hS
  have hsymm : (Matrix.fromBlocks A B Bᵀ D).IsSymm := by
    have hsum := (isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hle).isHermitian).add
      (isSymm_one.smul (min α β / (1 + ‖A⁻¹ * B‖) ^ 2))
    rwa [sub_add_cancel] at hsum
  exact (hsymm.le_lambdaMin_iff_smul_one_le _).mpr hle

end BlockSchurSpectrum

/-! ### 2. Population Regression Gram, Linear Projection, and Sample Isotropy -/

section PopulationRegressionSchur

private lemma memLp_centered_coord {Ω d : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} (hψ : ∀ j, MemLp (fun ω ↦ ψA ω j) 2 ρ) (j : d) :
    MemLp (fun ω ↦ ψA ω j - popMean ρ ψA j) 2 ρ := (hψ j).sub (memLp_const _)

private lemma integrable_centered_prod {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {f : Ω → d₁ → ℝ} {g : Ω → d₂ → ℝ}
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 ρ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 ρ)
    (i : d₁) (j : d₂) :
    Integrable (fun ω ↦ (f ω i - popMean ρ f i) * (g ω j - popMean ρ g j)) ρ :=
  (memLp_centered_coord hf i).integrable_mul (memLp_centered_coord hg j)

variable {Ω d m : Type*} [MeasurableSpace Ω]

/-- Population centered cross-covariance matrix
$B_\rho = \mathbb{E}_\rho[(\psi_A - \mu_\psi)(u - \mu_u)^{\mathrm{T}}]$. -/
def popCenteredCrossCov (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) : Matrix d m ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (ψA ω i - popMean ρ ψA i) * (u ω j - popMean ρ u j) ∂ρ

/-- Definitional unfolding of `popCenteredCrossCov`. -/
lemma popCenteredCrossCov_def (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) :
    popCenteredCrossCov ρ ψA u =
      Matrix.of fun i j ↦ ∫ ω, (ψA ω i - popMean ρ ψA i) * (u ω j - popMean ρ u j) ∂ρ := by rfl

/-- Entrywise evaluation of `popCenteredCrossCov`. -/
@[simp, grind =]
lemma popCenteredCrossCov_apply (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) (i : d)
    (j : m) : popCenteredCrossCov ρ ψA u i j =
      ∫ ω, (ψA ω i - popMean ρ ψA i) * (u ω j - popMean ρ u j) ∂ρ := by rfl

/-- Joint centered population regressor Gram matrix $\Sigma_\rho$ for $\xi = [\psi_A, u]$. -/
def popCenteredRegGram (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) :
    Matrix (d ⊕ m) (d ⊕ m) ℝ :=
  popCenteredLiftGram ρ (fun ω ↦ Sum.elim (ψA ω) (u ω))

/-- Definitional unfolding of `popCenteredRegGram`. -/
lemma popCenteredRegGram_def (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) :
    popCenteredRegGram ρ ψA u = popCenteredLiftGram ρ (fun ω ↦ Sum.elim (ψA ω) (u ω)) := by rfl

/-- Entrywise evaluation of `popCenteredRegGram`. -/
@[simp, grind =]
lemma popCenteredRegGram_apply (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) (s t : d ⊕ m) :
    popCenteredRegGram ρ ψA u s t =
      ∫ ω, (Sum.elim (ψA ω) (u ω) s - popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) s) *
        (Sum.elim (ψA ω) (u ω) t - popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) t) ∂ρ := by
  rw [popCenteredRegGram_def, popCenteredLiftGram_apply]

/-- Block decomposition `popCenteredRegGram ρ ψA u = fromBlocks A_ρ B_ρ B_ρᵀ D_ρ`. -/
theorem popCenteredRegGram_eq_fromBlocks (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) :
    popCenteredRegGram ρ ψA u =
      Matrix.fromBlocks (popCenteredLiftGram ρ ψA) (popCenteredCrossCov ρ ψA u)
        (popCenteredCrossCov ρ ψA u)ᵀ (popCenteredLiftGram ρ u) := by
  ext (i | k) (j | l)
  · simp [popCenteredRegGram_apply, popCenteredLiftGram_apply, popMean_apply]
  · simp [popCenteredRegGram_apply, popCenteredCrossCov_apply, popMean_apply]
  · simp [popCenteredRegGram_apply, popCenteredCrossCov_apply, popMean_apply, mul_comm]
  · simp [popCenteredRegGram_apply, popCenteredLiftGram_apply, popMean_apply]

/-- Optimal linear projection matrix $W^\star = A_\rho^{-1} B_\rho$. -/
def popLinearProj [Fintype d] [DecidableEq d] (ρ : Measure Ω) (ψA : Ω → d → ℝ)
    (u : Ω → m → ℝ) : Matrix d m ℝ :=
  (popCenteredLiftGram ρ ψA)⁻¹ * popCenteredCrossCov ρ ψA u

/-- Definitional unfolding of `popLinearProj`. -/
lemma popLinearProj_def [Fintype d] [DecidableEq d] (ρ : Measure Ω) (ψA : Ω → d → ℝ)
    (u : Ω → m → ℝ) :
    popLinearProj ρ ψA u = (popCenteredLiftGram ρ ψA)⁻¹ * popCenteredCrossCov ρ ψA u := by rfl

/-- Centered linear-prediction residual `(u - μ_u) - Wᵀ (ψA - μ_ψ)`. -/
def linProjResidual [Fintype d] (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ)
    (W : Matrix d m ℝ) (ω : Ω) (k : m) : ℝ :=
  (u ω k - popMean ρ u k) - (Wᵀ *ᵥ (fun j ↦ ψA ω j - popMean ρ ψA j)) k

/-- Definitional unfolding of `linProjResidual`. -/
lemma linProjResidual_def [Fintype d] (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ)
    (W : Matrix d m ℝ) : linProjResidual ρ ψA u W =
      fun ω k ↦ (u ω k - popMean ρ u k) - (Wᵀ *ᵥ (fun j ↦ ψA ω j - popMean ρ ψA j)) k := by rfl

/-- Coordinatewise evaluation of `linProjResidual`. -/
@[simp, grind =]
lemma linProjResidual_apply [Fintype d] (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ)
    (W : Matrix d m ℝ) (ω : Ω) (k : m) : linProjResidual ρ ψA u W ω k =
      (u ω k - popMean ρ u k) - (Wᵀ *ᵥ (fun j ↦ ψA ω j - popMean ρ ψA j)) k := by rfl

/-- Population conditional residual covariance matrix $S_{U \mid \Psi, \rho}$ for predicting
centered control inputs linearly from centered lifted features. -/
def popCondResCov [Fintype d] [DecidableEq d] (ρ : Measure Ω) (ψA : Ω → d → ℝ)
    (u : Ω → m → ℝ) : Matrix m m ℝ :=
  popSecondMoment ρ (linProjResidual ρ ψA u (popLinearProj ρ ψA u))

/-- Definitional unfolding of `popCondResCov`. -/
lemma popCondResCov_def [Fintype d] [DecidableEq d] (ρ : Measure Ω) (ψA : Ω → d → ℝ)
    (u : Ω → m → ℝ) :
    popCondResCov ρ ψA u = popSecondMoment ρ (linProjResidual ρ ψA u (popLinearProj ρ ψA u)) := by
  rfl

/-- Entrywise evaluation of `popCondResCov`. -/
@[simp, grind =]
lemma popCondResCov_apply [Fintype d] [DecidableEq d] (ρ : Measure Ω) (ψA : Ω → d → ℝ)
    (u : Ω → m → ℝ) (k l : m) : popCondResCov ρ ψA u k l =
      ∫ ω, linProjResidual ρ ψA u (popLinearProj ρ ψA u) ω k *
        linProjResidual ρ ψA u (popLinearProj ρ ψA u) ω l ∂ρ := by
  rw [popCondResCov_def, popSecondMoment_apply]

/-- Quadratic expansion of `popSecondMoment ρ (linProjResidual ρ ψA u W)`. -/
theorem popSecondMoment_linProjResidual_eq [Fintype d] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {ψA : Ω → d → ℝ} {u : Ω → m → ℝ} (hψ : ∀ i, MemLp (fun ω ↦ ψA ω i) 2 ρ)
    (hu : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ) (W : Matrix d m ℝ) :
    popSecondMoment ρ (linProjResidual ρ ψA u W) =
      popCenteredLiftGram ρ u - Wᵀ * popCenteredCrossCov ρ ψA u -
        (popCenteredCrossCov ρ ψA u)ᵀ * W + Wᵀ * popCenteredLiftGram ρ ψA * W := by
  ext k l; rw [popSecondMoment_apply]
  set tu : Ω → m → ℝ := fun ω r ↦ u ω r - popMean ρ u r
  set tψ : Ω → d → ℝ := fun ω i ↦ ψA ω i - popMean ρ ψA i
  have h1 := integrable_centered_prod hu hu k l
  have h2 : Integrable (fun ω ↦ ∑ i : d, W i k * (tψ ω i * tu ω l)) ρ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integrable_centered_prod hψ hu i l).const_mul _
  have h3 : Integrable (fun ω ↦ ∑ j : d, (tu ω k * tψ ω j) * W j l) ρ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (integrable_centered_prod hu hψ k j).mul_const _
  have h4 : Integrable (fun ω ↦ ∑ i : d, ∑ j : d, W i k * (tψ ω i * tψ ω j) * W j l) ρ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((integrable_centered_prod hψ hψ i j).const_mul _).mul_const _
  have hexp : (fun ω ↦ linProjResidual ρ ψA u W ω k * linProjResidual ρ ψA u W ω l) = fun ω ↦
      ((tu ω k * tu ω l - ∑ i : d, W i k * (tψ ω i * tu ω l)) -
        ∑ j : d, (tu ω k * tψ ω j) * W j l) +
        ∑ i : d, ∑ j : d, W i k * (tψ ω i * tψ ω j) * W j l := by
    ext ω
    have hl : linProjResidual ρ ψA u W ω k = tu ω k - ∑ i : d, W i k * tψ ω i := by
      simp [linProjResidual_apply, Matrix.mulVec, dotProduct, tu, tψ]
    have hr : linProjResidual ρ ψA u W ω l = tu ω l - ∑ j : d, W j l * tψ ω j := by
      simp [linProjResidual_apply, Matrix.mulVec, dotProduct, tu, tψ]
    rw [hl, hr]
    calc (tu ω k - ∑ i : d, W i k * tψ ω i) * (tu ω l - ∑ j : d, W j l * tψ ω j)
        = (tu ω k * tu ω l - (∑ i : d, W i k * tψ ω i) * tu ω l) -
            tu ω k * (∑ j : d, W j l * tψ ω j) +
            (∑ i : d, W i k * tψ ω i) * (∑ j : d, W j l * tψ ω j) := by ring
      _ = ((tu ω k * tu ω l - ∑ i : d, W i k * (tψ ω i * tu ω l)) -
            ∑ j : d, (tu ω k * tψ ω j) * W j l) +
            ∑ i : d, ∑ j : d, W i k * (tψ ω i * tψ ω j) * W j l := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          have ha : (∑ i : d, W i k * tψ ω i * tu ω l) = ∑ i : d, W i k * (tψ ω i * tu ω l) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          have hb : (∑ j : d, tu ω k * (W j l * tψ ω j)) = ∑ j : d, (tu ω k * tψ ω j) * W j l :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          have hc : (∑ i : d, ∑ j : d, W i k * tψ ω i * (W j l * tψ ω j)) =
              ∑ i : d, ∑ j : d, W i k * (tψ ω i * tψ ω j) * W j l :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [ha, hb, hc]
  rw [hexp, integral_add (f := fun ω ↦ (tu ω k * tu ω l - ∑ i : d, W i k * (tψ ω i * tu ω l)) -
        ∑ j : d, (tu ω k * tψ ω j) * W j l)
      (g := fun ω ↦ ∑ i : d, ∑ j : d, W i k * (tψ ω i * tψ ω j) * W j l) ((h1.sub h2).sub h3) h4,
    integral_sub (f := fun ω ↦ tu ω k * tu ω l - ∑ i : d, W i k * (tψ ω i * tu ω l))
      (g := fun ω ↦ ∑ j : d, (tu ω k * tψ ω j) * W j l) (h1.sub h2) h3,
    integral_sub (f := fun ω ↦ tu ω k * tu ω l)
      (g := fun ω ↦ ∑ i : d, W i k * (tψ ω i * tu ω l)) h1 h2]
  have i1 : ∫ ω, tu ω k * tu ω l ∂ρ = popCenteredLiftGram ρ u k l :=
    (popCenteredLiftGram_apply ρ u k l).symm
  have i2 : (∫ ω, ∑ i : d, W i k * (tψ ω i * tu ω l) ∂ρ) =
      (Wᵀ * popCenteredCrossCov ρ ψA u) k l := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_centered_prod hψ hu i l).const_mul _]
    simp [Matrix.mul_apply, popCenteredCrossCov_apply, integral_const_mul]
  have i3 : (∫ ω, ∑ j : d, (tu ω k * tψ ω j) * W j l ∂ρ) =
      ((popCenteredCrossCov ρ ψA u)ᵀ * W) k l := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (integrable_centered_prod hu hψ k j).mul_const _,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, Matrix.transpose_apply, popCenteredCrossCov_apply]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  have i4 : (∫ ω, ∑ i : d, ∑ j : d, W i k * (tψ ω i * tψ ω j) * W j l ∂ρ) =
      (Wᵀ * popCenteredLiftGram ρ ψA * W) k l := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((integrable_centered_prod hψ hψ i j).const_mul _).mul_const _]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, popCenteredLiftGram_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((integrable_centered_prod hψ hψ i j).const_mul _).mul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_const_mul]
  rw [i1, i2, i3, i4]; simp

/-- Exact completion-of-squares identity when `popCenteredLiftGram ρ ψA` is positive definite. -/
theorem popSecondMoment_linProjResidual_eq_schur_add [Fintype d] [DecidableEq d]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} {u : Ω → m → ℝ}
    (hψ : ∀ i, MemLp (fun ω ↦ ψA ω i) 2 ρ) (hu : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ)
    (hA_pd : (popCenteredLiftGram ρ ψA).PosDef) (W : Matrix d m ℝ) :
    popSecondMoment ρ (linProjResidual ρ ψA u W) =
      schurComplement (popCenteredLiftGram ρ ψA) (popCenteredCrossCov ρ ψA u)
          (popCenteredLiftGram ρ u) +
        (W - popLinearProj ρ ψA u)ᵀ * popCenteredLiftGram ρ ψA * (W - popLinearProj ρ ψA u) := by
  rw [popSecondMoment_linProjResidual_eq hψ hu W]
  set A := popCenteredLiftGram ρ ψA; set B := popCenteredCrossCov ρ ψA u
  set W0 := popLinearProj ρ ψA u
  let : Invertible A := hA_pd.isUnit.invertible
  have hAAinv : A * A⁻¹ = 1 := by simp [← invOf_eq_nonsing_inv]
  have hAinvA : A⁻¹ * A = 1 := by simp [← invOf_eq_nonsing_inv]
  have hAinv_symm : (A⁻¹).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSymm.mpr (popCenteredLiftGram_isSymm ρ ψA)).inv
  have hAW0 : A * W0 = B := by
    dsimp only [A, B, W0]; rw [popLinearProj_def, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
  have hW0A : W0ᵀ * A = Bᵀ := by
    dsimp only [A, B, W0]
    rw [popLinearProj_def, Matrix.transpose_mul, hAinv_symm.eq, Matrix.mul_assoc, hAinvA,
      Matrix.mul_one]
  have hBW0 : Bᵀ * W0 = Bᵀ * A⁻¹ * B := by dsimp only [W0]; rw [popLinearProj_def, Matrix.mul_assoc]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    hW0A, Matrix.mul_assoc Wᵀ A W0, hAW0, hBW0, schurComplement_def]
  abel

/-- `popCondResCov ρ ψA u` equals the Schur complement `schurComplement A_ρ B_ρ D_ρ`. -/
theorem popCondResCov_eq_schurComplement [Fintype d] [DecidableEq d] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} {u : Ω → m → ℝ}
    (hψ : ∀ i, MemLp (fun ω ↦ ψA ω i) 2 ρ) (hu : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ)
    (hA_pd : (popCenteredLiftGram ρ ψA).PosDef) :
    popCondResCov ρ ψA u =
      schurComplement (popCenteredLiftGram ρ ψA) (popCenteredCrossCov ρ ψA u)
        (popCenteredLiftGram ρ u) := by
  rw [popCondResCov_def, popSecondMoment_linProjResidual_eq_schur_add hψ hu hA_pd]; simp

/-- Optimality of `popLinearProj ρ ψA u`: `popCondResCov ρ ψA u` is the Loewner minimum of
`popSecondMoment ρ (linProjResidual ρ ψA u W)` and minimizes `𝔼[‖(u - μ_u) - Wᵀ(ψA - μ_ψ)‖₂²]`. -/
theorem popLinearProj_minimizes_mse [Fintype d] [DecidableEq d] [Fintype m] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} {u : Ω → m → ℝ}
    (hψ : ∀ i, MemLp (fun ω ↦ ψA ω i) 2 ρ) (hu : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ)
    (hA_pd : (popCenteredLiftGram ρ ψA).PosDef) (W : Matrix d m ℝ) :
    popCondResCov ρ ψA u ≤ popSecondMoment ρ (linProjResidual ρ ψA u W) ∧
      ∫ ω, ‖WithLp.toLp 2 (linProjResidual ρ ψA u (popLinearProj ρ ψA u) ω)‖ ^ 2 ∂ρ ≤
        ∫ ω, ‖WithLp.toLp 2 (linProjResidual ρ ψA u W ω)‖ ^ 2 ∂ρ := by
  have hloew : popCondResCov ρ ψA u ≤ popSecondMoment ρ (linProjResidual ρ ψA u W) := by
    rw [popCondResCov_eq_schurComplement hψ hu hA_pd,
      popSecondMoment_linProjResidual_eq_schur_add hψ hu hA_pd W, Matrix.le_iff]
    simpa only [add_sub_cancel_left, conjTranspose_eq_transpose_of_trivial] using
      hA_pd.posSemidef.conjTranspose_mul_mul_same (W - popLinearProj ρ ψA u)
  refine ⟨hloew, ?_⟩
  have hint_res (W' : Matrix d m ℝ) (k : m) :
      Integrable (fun ω ↦ linProjResidual ρ ψA u W' ω k ^ 2) ρ := by
    have hmem : MemLp (fun ω ↦ linProjResidual ρ ψA u W' ω k) 2 ρ := by
      simp only [linProjResidual_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact (memLp_centered_coord hu k).sub (memLp_finsetSum Finset.univ fun i _ ↦
        (memLp_centered_coord hψ i).const_mul (W' i k))
    rw [show (fun ω ↦ linProjResidual ρ ψA u W' ω k ^ 2) =
        (fun ω ↦ linProjResidual ρ ψA u W' ω k) * (fun ω ↦ linProjResidual ρ ψA u W' ω k) by
      ext ω; simp only [sq, Pi.mul_apply]]
    exact hmem.integrable_mul hmem
  have hnorm_eq (W' : Matrix d m ℝ) :
      ∫ ω, ‖WithLp.toLp 2 (linProjResidual ρ ψA u W' ω)‖ ^ 2 ∂ρ =
        (popSecondMoment ρ (linProjResidual ρ ψA u W')).trace := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_res W' k]
    change ∑ k : m, ∫ ω, linProjResidual ρ ψA u W' ω k ^ 2 ∂ρ =
      ∑ k : m, popSecondMoment ρ (linProjResidual ρ ψA u W') k k
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [popSecondMoment_apply]; simp_rw [sq]
  rw [hnorm_eq, ← popCondResCov_def, hnorm_eq]
  simpa [Matrix.trace_sub, sub_nonneg] using (Matrix.le_iff.mp hloew).trace_nonneg

/-- Population-standardized joint regressor Gram matrix $G_\rho$ for $\xi = [\psi_A, u]$. -/
def popStdRegGram (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) :
    Matrix (d ⊕ m) (d ⊕ m) ℝ :=
  popSecondMoment ρ (popStdRegressor ρ (fun ω ↦ Sum.elim (ψA ω) (u ω)))

/-- Definitional unfolding of `popStdRegGram`. -/
lemma popStdRegGram_def (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) :
    popStdRegGram ρ ψA u =
      popSecondMoment ρ (popStdRegressor ρ (fun ω ↦ Sum.elim (ψA ω) (u ω))) := by rfl

/-- Entrywise evaluation of `popStdRegGram`. -/
@[simp, grind =]
lemma popStdRegGram_apply (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) (s t : d ⊕ m) :
    popStdRegGram ρ ψA u s t =
      ∫ ω, popStdRegressor ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) ω s *
        popStdRegressor ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) ω t ∂ρ := by
  rw [popStdRegGram_def, popSecondMoment_apply]

/-- Diagonal scaling identity `popStdRegGram ρ ψA u = D⁻¹ * popCenteredRegGram ρ ψA u * D⁻¹`. -/
theorem popStdRegGram_eq_scale_mul_centered_mul_scale [Fintype d] [DecidableEq d]
    [Fintype m] [DecidableEq m] (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) :
    popStdRegGram ρ ψA u =
      Matrix.diagonal (fun j ↦ (popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω)) j)⁻¹) *
        popCenteredRegGram ρ ψA u *
        Matrix.diagonal (fun j ↦ (popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω)) j)⁻¹) := by
  set σ := popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω)); ext s t
  simp only [popStdRegGram_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq',
    popCenteredRegGram_apply, popStdRegressor_apply, div_eq_inv_mul]
  calc ∫ ω, ((σ s)⁻¹ *
          (Sum.elim (ψA ω) (u ω) s - popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) s)) *
          ((σ t)⁻¹ *
          (Sum.elim (ψA ω) (u ω) t - popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) t)) ∂ρ
      = ∫ ω, (σ s)⁻¹ * (((Sum.elim (ψA ω) (u ω) s -
          popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) s) * (Sum.elim (ψA ω) (u ω) t -
          popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) t)) * (σ t)⁻¹) ∂ρ :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    _ = (σ s)⁻¹ * (∫ ω, (Sum.elim (ψA ω) (u ω) s -
          popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) s) * (Sum.elim (ψA ω) (u ω) t -
          popMean ρ (fun ω' ↦ Sum.elim (ψA ω') (u ω')) t) ∂ρ) * (σ t)⁻¹ := by
          rw [integral_const_mul, integral_mul_const, mul_assoc]

/-- Coupling constant `γ_ρ` for `popStdRegGram`, reducing to `‖popLinearProj ρ ψA u‖` when
all coordinate standard deviations are at most `1`. -/
def popStdCoupling [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) : ℝ :=
  max 1 ‖popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω))‖ * (1 + ‖popLinearProj ρ ψA u‖) - 1

/-- Definitional unfolding of `popStdCoupling`. -/
lemma popStdCoupling_def [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) : popStdCoupling ρ ψA u =
      max 1 ‖popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω))‖ * (1 + ‖popLinearProj ρ ψA u‖) - 1 := by
  rfl

/-- `popStdCoupling ρ ψA u` is nonnegative. -/
theorem popStdCoupling_nonneg [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ) : 0 ≤ popStdCoupling ρ ψA u := by
  rw [popStdCoupling_def]
  have h1 : 1 ≤ max 1 ‖popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω))‖ := le_max_left _ _
  have h2 : 1 ≤ 1 + ‖popLinearProj ρ ψA u‖ := le_add_of_nonneg_right (norm_nonneg _)
  nlinarith

/-- When all coordinate standard deviations satisfy `popStdDev ρ ξ j ≤ 1`,
`popStdCoupling ρ ψA u = ‖popLinearProj ρ ψA u‖`. -/
theorem popStdCoupling_eq_norm_of_stdDev_le_one [Fintype d] [DecidableEq d]
    [Fintype m] [DecidableEq m] (ρ : Measure Ω) (ψA : Ω → d → ℝ) (u : Ω → m → ℝ)
    (hσ : ∀ j, popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω)) j ≤ 1) :
    popStdCoupling ρ ψA u = ‖popLinearProj ρ ψA u‖ := by
  have hnorm : ‖popStdDev ρ (fun ω ↦ Sum.elim (ψA ω) (u ω))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦
      (Real.norm_of_nonneg (popStdDev_nonneg ρ (fun ω ↦ Sum.elim (ψA ω) (u ω)) j)).symm ▸ hσ j
  rw [popStdCoupling_def, max_eq_left hnorm, one_mul, add_sub_cancel_left]

/-- Schur-complement spectral lower bound for `popCenteredRegGram ρ ψA u`. -/
theorem lambdaMin_popCenteredRegGram_ge [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    [Nonempty (d ⊕ m)] {ρ : Measure Ω} [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} {u : Ω → m → ℝ}
    (hψ : ∀ i, MemLp (fun ω ↦ ψA ω i) 2 ρ) (hu : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ)
    {α β : ℝ} (hα : 0 < α) (hA : α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram ρ ψA)
    (hβ : 0 < β) (hS : β • (1 : Matrix m m ℝ) ≤ popCondResCov ρ ψA u) :
    min α β / (1 + ‖popLinearProj ρ ψA u‖) ^ 2 ≤ (popCenteredRegGram ρ ψA u).lambdaMin := by
  have hA_pd : (popCenteredLiftGram ρ ψA).PosDef := posDef_of_pos_smul_one_le hα hA
  rw [popCenteredRegGram_eq_fromBlocks]
  rw [popCondResCov_eq_schurComplement hψ hu hA_pd] at hS
  exact lambdaMin_fromBlocks_schur_ge hα hA hβ hS

/-- Schur-complement spectral lower bound for `popStdRegGram ρ ψA u`. -/
theorem lambdaMin_popStdRegGram_ge [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    [Nonempty (d ⊕ m)] {ρ : Measure Ω} [IsFiniteMeasure ρ] {ψA : Ω → d → ℝ} {u : Ω → m → ℝ}
    (hψ : ∀ i, MemLp (fun ω ↦ ψA ω i) 2 ρ) (hu : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ)
    {α β : ℝ} (hα : 0 < α) (hA : α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram ρ ψA)
    (hβ : 0 < β) (hS : β • (1 : Matrix m m ℝ) ≤ popCondResCov ρ ψA u) :
    min α β / (1 + popStdCoupling ρ ψA u) ^ 2 ≤ (popStdRegGram ρ ψA u).lambdaMin := by
  have hA_pd : (popCenteredLiftGram ρ ψA).PosDef := posDef_of_pos_smul_one_le hα hA
  have hS_schur : β • (1 : Matrix m m ℝ) ≤ schurComplement (popCenteredLiftGram ρ ψA)
      (popCenteredCrossCov ρ ψA u) (popCenteredLiftGram ρ u) := by
    rwa [← popCondResCov_eq_schurComplement hψ hu hA_pd]
  have hcent_le :
      (min α β / (1 + ‖popLinearProj ρ ψA u‖) ^ 2) • (1 : Matrix (d ⊕ m) (d ⊕ m) ℝ) ≤
        popCenteredRegGram ρ ψA u := by
    rw [popCenteredRegGram_eq_fromBlocks]; exact smul_one_le_fromBlocks_of_schur hα hA hβ hS_schur
  set ξ : Ω → d ⊕ m → ℝ := fun ω ↦ Sum.elim (ψA ω) (u ω)
  set σ : d ⊕ m → ℝ := popStdDev ρ ξ; set s : ℝ := max 1 ‖σ‖
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hσ_le_s : ∀ j, σ j ≤ s := fun j ↦ (le_abs_self _).trans
    ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm σ j : |σ j| ≤ ‖σ‖).trans (le_max_right _ _))
  set Dinv : Matrix (d ⊕ m) (d ⊕ m) ℝ := Matrix.diagonal (fun j ↦ (σ j)⁻¹)
  have hG_eq := popStdRegGram_eq_scale_mul_centered_mul_scale ρ ψA u
  have hG_symm : (popStdRegGram ρ ψA u).IsSymm := by
    rw [popStdRegGram_def]; exact popSecondMoment_isSymm ρ _
  set μc : ℝ := min α β / (1 + ‖popLinearProj ρ ψA u‖) ^ 2
  have hμc_pos : 0 < μc := div_pos (lt_min hα hβ) (by positivity)
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ by
    have hq := (Matrix.le_iff.mp hcent_le).re_dotProduct_nonneg (Pi.single j 1)
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_single, Pi.single_eq_same, mul_one, smul_eq_mul, sub_nonneg] at hq
    have hdiag : popCenteredRegGram ρ ψA u j j = σ j ^ 2 := by
      dsimp only [σ]; rw [popCenteredRegGram_apply, popStdDev_apply,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [ξ, sq])
    have hmul : (Pi.single j (1 : ℝ) : d ⊕ m → ℝ) ⬝ᵥ
        (popCenteredRegGram ρ ψA u *ᵥ Pi.single j 1) = popCenteredRegGram ρ ψA u j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hmul, hdiag] at hq
    refine lt_of_le_of_ne (popStdDev_nonneg _ _ _) fun h0 ↦ ?_
    rw [← h0, zero_pow two_ne_zero] at hq; linarith
  have h1γ_eq : 1 + popStdCoupling ρ ψA u = s * (1 + ‖popLinearProj ρ ψA u‖) := by
    rw [popStdCoupling_def]; ring
  rw [hG_symm.le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hG_symm.sub (isSymm_one.smul _))) fun z ↦ ?_
  have hq_cent := (Matrix.le_iff.mp hcent_le).re_dotProduct_nonneg (Dinv *ᵥ z)
  simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq_cent
  have hG_quad : z ⬝ᵥ popStdRegGram ρ ψA u *ᵥ z =
      (Dinv *ᵥ z) ⬝ᵥ popCenteredRegGram ρ ψA u *ᵥ (Dinv *ᵥ z) := by
    have hDinv_symm : Dinvᵀ = Dinv := Matrix.diagonal_transpose _
    rw [hG_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hDinv_symm]
  have hDinv_sq : (s ^ 2)⁻¹ * (z ⬝ᵥ z) ≤ (Dinv *ᵥ z) ⬝ᵥ (Dinv *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Dinv]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq_le : (s ^ 2)⁻¹ ≤ ((σ j)⁻¹) ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) (inv_anti₀ (hσ_pos j) (hσ_le_s j)) 2
    calc (s ^ 2)⁻¹ * (z j * z j) = (s ^ 2)⁻¹ * z j ^ 2 := by ring
      _ ≤ ((σ j)⁻¹) ^ 2 * z j ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      _ = (σ j)⁻¹ * z j * ((σ j)⁻¹ * z j) := by ring
  have hμ_eq : min α β / (1 + popStdCoupling ρ ψA u) ^ 2 = μc * (s ^ 2)⁻¹ := by
    rw [h1γ_eq]; simp only [μc]
    field_simp [hs_pos.ne', (by positivity : 1 + ‖popLinearProj ρ ψA u‖ ≠ 0)]
  have hfinal : min α β / (1 + popStdCoupling ρ ψA u) ^ 2 * (z ⬝ᵥ z) ≤
      z ⬝ᵥ popStdRegGram ρ ψA u *ᵥ z := calc
    min α β / (1 + popStdCoupling ρ ψA u) ^ 2 * (z ⬝ᵥ z)
        = μc * ((s ^ 2)⁻¹ * (z ⬝ᵥ z)) := by rw [hμ_eq, mul_assoc]
    _ ≤ μc * ((Dinv *ᵥ z) ⬝ᵥ (Dinv *ᵥ z)) := mul_le_mul_of_nonneg_left hDinv_sq hμc_pos.le
    _ ≤ (Dinv *ᵥ z) ⬝ᵥ popCenteredRegGram ρ ψA u *ᵥ (Dinv *ᵥ z) := hq_cent
    _ = z ⬝ᵥ popStdRegGram ρ ψA u *ᵥ z := hG_quad.symm
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] using hfinal

/-- General almost-everywhere $L^2(\Omega)$ identifiability-to-sample-isotropy theorem composing
`exists_pos_loewner_popCenteredLiftGram_of_ae`, `lambdaMin_popStdRegGram_ge`, and
`matrixChernoff_sampleComplexity`. -/
theorem identifiability_to_sample_isotropy_of_ae {E Ω' : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω'] [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    [Nonempty (d ⊕ m)] {ν : Measure E} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Ωset : Set E} (hΩ_fin : ν Ωset ≠ ⊤)
    {x : Ω → E} (hx : AEMeasurable x ρ) {cDens : ℝ} (hcDens : 0 < cDens)
    (hdens : ENNReal.ofReal cDens • ν.restrict Ωset ≤ (ρ.map x).restrict Ωset)
    {ψA : E → d → ℝ} (hψ_mem_map : ∀ j, MemLp (fun y ↦ ψA y j) 2 (ρ.map x))
    (hψ_mem : ∀ j, MemLp (fun ω ↦ ψA (x ω) j) 2 ρ) (hψ_li : IsLinIndepModConstAE ν Ωset ψA)
    {u : Ω → m → ℝ} (hu_mem : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ) {β : ℝ} (hβ : 0 < β)
    (hS : β • (1 : Matrix m m ℝ) ≤ popCondResCov ρ (fun ω ↦ ψA (x ω)) u) :
    ∃ α : ℝ, 0 < α ∧
      0 < min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 ∧
      min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 ≤
        (popStdRegGram ρ (fun ω ↦ ψA (x ω)) u).lambdaMin ∧
      ∀ {Z : ℕ → Ω' → d ⊕ m → ℝ} {N : ℕ}, 0 < N → ∀ {R δ : ℝ}, 0 < δ →
        iIndepFun (fun k : Fin N ↦ Z k) μ' → (∀ k : Fin N, AEMeasurable (Z k) μ') →
        (∀ k : Fin N, ∀ᵐ ω' ∂μ', ‖WithLp.toLp 2 (Z k ω')‖ ≤ R) →
        (∀ k : Fin N, popSecondMoment μ' (Z k) = popStdRegGram ρ (fun ω ↦ ψA (x ω)) u) →
        8 * R ^ 2 / (min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2) *
          Real.log ((Fintype.card (d ⊕ m) : ℝ) / δ) ≤ (N : ℝ) →
        1 - δ ≤ μ'.real
          {ω' | min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 ≤
            2 * empRegIsotropyPop Z N ω'} := by
  have : IsProbabilityMeasure (ρ.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  obtain ⟨α, hα, hA_map⟩ := exists_pos_loewner_popCenteredLiftGram_of_ae hΩ_fin hcDens hdens
    hψ_mem_map hψ_li
  have hA : α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram ρ (fun ω ↦ ψA (x ω)) := by
    rwa [← popCenteredLiftGram_map hx hψ_mem_map inferInstance]
  have hμ₀_pos : 0 < min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 :=
    div_pos (lt_min hα hβ) (by have := popStdCoupling_nonneg ρ (fun ω ↦ ψA (x ω)) u; positivity)
  have hG_min := lambdaMin_popStdRegGram_ge hψ_mem hu_mem hα hA hβ hS
  refine ⟨α, hα, hμ₀_pos, hG_min, fun {Z N} hN {R δ} hδ hZ_ind hZ_meas hZ_bdd hZ_mom hN_ge ↦ ?_⟩
  have hmc := matrixChernoff_sampleComplexity hN hμ₀_pos hδ hG_min hZ_ind hZ_meas hZ_bdd
    hZ_mom hN_ge
  refine hmc.trans (measureReal_mono fun ω' hω' ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω' ⊢
  linarith

/-- Compact-set identifiability-to-sample-isotropy theorem on an arbitrary compact set
`Ωset ⊆ closure (interior Ωset)` under an open-positive locally finite measure `ν`. -/
theorem identifiability_to_sample_isotropy_of_isCompact {E Ω' : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [MeasurableSpace Ω'] [Fintype d] [DecidableEq d] [Fintype m]
    [DecidableEq m] [Nonempty (d ⊕ m)] {ν : Measure E} [ν.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Ωset : Set E} (hΩ_cpct : IsCompact Ωset)
    (hΩ_cl : Ωset ⊆ closure (interior Ωset)) {x : Ω → E} (hx : AEMeasurable x ρ) {cDens : ℝ}
    (hcDens : 0 < cDens) (hdens : ENNReal.ofReal cDens • ν.restrict Ωset ≤ (ρ.map x).restrict Ωset)
    {ψA : E → d → ℝ} (hψ_cont : ContinuousOn ψA Ωset)
    (hψ_mem_map : ∀ j, MemLp (fun y ↦ ψA y j) 2 (ρ.map x))
    (hψ_mem : ∀ j, MemLp (fun ω ↦ ψA (x ω) j) 2 ρ) (hψ_li : IsLinIndepModConstOn Ωset ψA)
    {u : Ω → m → ℝ} (hu_mem : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ) {β : ℝ} (hβ : 0 < β)
    (hS : β • (1 : Matrix m m ℝ) ≤ popCondResCov ρ (fun ω ↦ ψA (x ω)) u) :
    ∃ α : ℝ, 0 < α ∧
      0 < min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 ∧
      min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 ≤
        (popStdRegGram ρ (fun ω ↦ ψA (x ω)) u).lambdaMin ∧
      ∀ {Z : ℕ → Ω' → d ⊕ m → ℝ} {N : ℕ}, 0 < N → ∀ {R δ : ℝ}, 0 < δ →
        iIndepFun (fun k : Fin N ↦ Z k) μ' → (∀ k : Fin N, AEMeasurable (Z k) μ') →
        (∀ k : Fin N, ∀ᵐ ω' ∂μ', ‖WithLp.toLp 2 (Z k ω')‖ ≤ R) →
        (∀ k : Fin N, popSecondMoment μ' (Z k) = popStdRegGram ρ (fun ω ↦ ψA (x ω)) u) →
        8 * R ^ 2 / (min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2) *
          Real.log ((Fintype.card (d ⊕ m) : ℝ) / δ) ≤ (N : ℝ) →
        1 - δ ≤ μ'.real
          {ω' | min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 ≤
            2 * empRegIsotropyPop Z N ω'} := by
  have : IsProbabilityMeasure (ρ.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  exact identifiability_to_sample_isotropy_of_ae hΩ_cpct.measure_lt_top.ne hx hcDens hdens
    hψ_mem_map hψ_mem (isLinIndepModConstAE_of_isLinIndepModConstOn hΩ_cl hψ_cont hψ_li)
    hu_mem hβ hS

/-- End-to-end identifiability-to-sample-isotropy theorem composing the compact $L^2(\Omega)$
bridge, Schur-complement bound on `popStdRegGram`, and Matrix Chernoff sample complexity. -/
theorem identifiability_to_sample_isotropy {Ω' : Type*} [MeasurableSpace Ω'] {nx : ℕ}
    [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [Nonempty (d ⊕ m)]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {U : Set (EuclideanSpace ℝ (Fin nx))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {x : Ω → EuclideanSpace ℝ (Fin nx)} (hx : AEMeasurable x ρ) {cDens : ℝ} (hcDens : 0 < cDens)
    (hdens : ENNReal.ofReal cDens • volume.restrict (closure U) ≤ (ρ.map x).restrict (closure U))
    {ψA : EuclideanSpace ℝ (Fin nx) → d → ℝ} (hψ_cont : ContinuousOn ψA (closure U))
    (hψ_mem_map : ∀ j, MemLp (fun y ↦ ψA y j) 2 (ρ.map x))
    (hψ_mem : ∀ j, MemLp (fun ω ↦ ψA (x ω) j) 2 ρ) (hψ_li : IsLinIndepModConstOn (closure U) ψA)
    {u : Ω → m → ℝ} (hu_mem : ∀ k, MemLp (fun ω ↦ u ω k) 2 ρ) {β : ℝ} (hβ : 0 < β)
    (hS : β • (1 : Matrix m m ℝ) ≤ popCondResCov ρ (fun ω ↦ ψA (x ω)) u) :
    ∃ α : ℝ, 0 < α ∧
      let ψx := fun ω ↦ ψA (x ω)
      let μ₀ := min α β / (1 + popStdCoupling ρ ψx u) ^ 2
      0 < μ₀ ∧ μ₀ ≤ (popStdRegGram ρ ψx u).lambdaMin ∧
        ∀ {Z : ℕ → Ω' → d ⊕ m → ℝ} {N : ℕ}, 0 < N → ∀ {R δ : ℝ}, 0 < δ →
          iIndepFun (fun k : Fin N ↦ Z k) μ' → (∀ k : Fin N, AEMeasurable (Z k) μ') →
          (∀ k : Fin N, ∀ᵐ ω' ∂μ', ‖WithLp.toLp 2 (Z k ω')‖ ≤ R) →
          (∀ k : Fin N, popSecondMoment μ' (Z k) = popStdRegGram ρ ψx u) →
          8 * R ^ 2 / μ₀ * Real.log ((Fintype.card (d ⊕ m) : ℝ) / δ) ≤ (N : ℝ) →
          1 - δ ≤ μ'.real {ω' | μ₀ / 2 ≤ empRegIsotropyPop Z N ω'} := by
  have : IsProbabilityMeasure (ρ.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  obtain ⟨α, hα, hA_map⟩ := exists_pos_loewner_popCenteredLiftGram hU_open hU_bdd hcDens hdens
    hψ_cont hψ_mem_map hψ_li
  have hA : α • (1 : Matrix d d ℝ) ≤ popCenteredLiftGram ρ (fun ω ↦ ψA (x ω)) := by
    rwa [← popCenteredLiftGram_map hx hψ_mem_map inferInstance]
  have hμ₀_pos : 0 < min α β / (1 + popStdCoupling ρ (fun ω ↦ ψA (x ω)) u) ^ 2 :=
    div_pos (lt_min hα hβ) (by have := popStdCoupling_nonneg ρ (fun ω ↦ ψA (x ω)) u; positivity)
  have hG_min := lambdaMin_popStdRegGram_ge hψ_mem hu_mem hα hA hβ hS
  exact ⟨α, hα, hμ₀_pos, hG_min, fun {Z N} hN {R δ} hδ hZ_ind hZ_meas hZ_bdd hZ_mom hN_ge ↦
    matrixChernoff_sampleComplexity hN hμ₀_pos hδ hG_min hZ_ind hZ_meas hZ_bdd hZ_mom hN_ge⟩

end PopulationRegressionSchur

/-! ### 3. Concrete Non-Vacuity Witness -/

section Section53Witness

/-- Open unit ball in `EuclideanSpace ℝ (Fin 1)` (closure is `[-1, 1]`). -/
def witnessOpenBall : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1

/-- Definitional unfolding of `witnessOpenBall`. -/
lemma witnessOpenBall_def : witnessOpenBall = Metric.ball 0 1 := by rfl

private def witnessCoordEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma witnessCoordEquiv_preimage_Icc :
    witnessCoordEquiv ⁻¹' Set.Icc (-1 : ℝ) 1 = closure witnessOpenBall := by
  ext x
  rw [witnessOpenBall_def, closure_ball 0 one_ne_zero, Set.mem_preimage, Set.mem_Icc,
    Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  change -1 ≤ x 0 ∧ x 0 ≤ 1 ↔ x 0 ^ 2 ≤ 1
  rw [sq_le_one_iff_abs_le_one, abs_le]

/-- Uniform probability measure on `closure witnessOpenBall` in `EuclideanSpace ℝ (Fin 1)`. -/
def witnessStateMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (1 / 2) • volume.restrict (closure witnessOpenBall)

/-- Definitional unfolding of `witnessStateMeasure`. -/
lemma witnessStateMeasure_def :
    witnessStateMeasure = ENNReal.ofReal (1 / 2) • volume.restrict (closure witnessOpenBall) := by
  rfl

/-- Uniform probability measure on `[-1, 1] ⊆ ℝ`. -/
def witnessNoiseMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `witnessNoiseMeasure`. -/
lemma witnessNoiseMeasure_def :
    witnessNoiseMeasure = ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by rfl

/-- Joint product probability measure `(x, u) ~ Unif[-1, 1] × Unif[-1, 1]`. -/
def witnessJointMeasure : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  witnessStateMeasure.prod witnessNoiseMeasure

/-- Definitional unfolding of `witnessJointMeasure`. -/
lemma witnessJointMeasure_def :
    witnessJointMeasure = witnessStateMeasure.prod witnessNoiseMeasure := by rfl

/-- Quadratic dictionary `ψ(x) = [x₀, x₀²]` on `EuclideanSpace ℝ (Fin 1)`. -/
def witnessQuadDict1D (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 2) : ℝ :=
  match j with | 0 => x 0 | 1 => x 0 ^ 2

/-- Definitional unfolding of `witnessQuadDict1D`. -/
lemma witnessQuadDict1D_def :
    witnessQuadDict1D = fun x j ↦ match j with | 0 => x 0 | 1 => x 0 ^ 2 := by rfl

/-- Coordinatewise evaluation of `witnessQuadDict1D`. -/
@[simp, grind =]
lemma witnessQuadDict1D_apply (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 2) :
    witnessQuadDict1D x j = match j with | 0 => x 0 | 1 => x 0 ^ 2 := by rfl

/-- Independent bounded control `u(x, ε) = ε`. -/
def witnessIndepControl (ω : EuclideanSpace ℝ (Fin 1) × ℝ) (_ : Fin 1) : ℝ := ω.2

/-- Definitional unfolding of `witnessIndepControl`. -/
lemma witnessIndepControl_def : witnessIndepControl = fun ω _ ↦ ω.2 := by rfl

/-- Coordinatewise evaluation of `witnessIndepControl`. -/
@[simp, grind =]
lemma witnessIndepControl_apply (ω : EuclideanSpace ℝ (Fin 1) × ℝ) (k : Fin 1) :
    witnessIndepControl ω k = ω.2 := by rfl

private lemma isProbabilityMeasure_witnessNoise : IsProbabilityMeasure witnessNoiseMeasure := by
  refine ⟨?_⟩
  rw [witnessNoiseMeasure_def, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma isProbabilityMeasure_witnessState : IsProbabilityMeasure witnessStateMeasure := by
  have hmap : witnessStateMeasure.map witnessCoordEquiv = witnessNoiseMeasure := by
    have hmp : MeasurePreserving witnessCoordEquiv volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
    ext s hs
    rw [Measure.map_apply witnessCoordEquiv.measurable hs, witnessStateMeasure_def,
      witnessNoiseMeasure_def, smul_apply, smul_apply,
      Measure.restrict_apply (witnessCoordEquiv.measurable hs), Measure.restrict_apply hs,
      ← witnessCoordEquiv_preimage_Icc, ← Set.preimage_inter,
      ← Measure.map_apply witnessCoordEquiv.measurable (hs.inter measurableSet_Icc), hmp.map_eq]
  have : IsProbabilityMeasure (witnessStateMeasure.map witnessCoordEquiv) := by
    rw [hmap]; exact isProbabilityMeasure_witnessNoise
  exact Measure.isProbabilityMeasure_of_map witnessCoordEquiv.measurable.aemeasurable

private lemma integral_witnessNoise (f : ℝ → ℝ) :
    ∫ t, f t ∂witnessNoiseMeasure = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, f t := by
  rw [witnessNoiseMeasure_def, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma witnessStateMeasure_ae_mem :
    ∀ᵐ x ∂witnessStateMeasure, x ∈ closure witnessOpenBall := by
  rw [ae_iff, witnessStateMeasure_def, smul_apply,
    Measure.restrict_apply' isClosed_closure.measurableSet,
    show {a | a ∉ closure witnessOpenBall} ∩ closure witnessOpenBall = ∅ by ext x; simp,
    measure_empty, smul_zero]

private lemma witnessNoiseMeasure_ae_mem : ∀ᵐ t ∂witnessNoiseMeasure, t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff, witnessNoiseMeasure_def, smul_apply, Measure.restrict_apply' measurableSet_Icc,
    show {a | a ∉ Set.Icc (-1 : ℝ) 1} ∩ Set.Icc (-1 : ℝ) 1 = ∅ by ext x; simp,
    measure_empty, smul_zero]

private lemma popStdDev_le_one_of_abs_le_one {Ω p : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {ξ : Ω → p → ℝ} {j : p}
    (hb : ∀ᵐ ω ∂ρ, |ξ ω j| ≤ 1) (hm : MemLp (fun ω ↦ ξ ω j) 2 ρ) : popStdDev ρ ξ j ≤ 1 := by
  rw [popStdDev_apply]; refine Real.sqrt_le_one.mpr ?_
  have h1 : Integrable (fun ω ↦ ξ ω j ^ 2) ρ := by
    rw [show (fun ω ↦ ξ ω j ^ 2) = (fun ω ↦ ξ ω j) * (fun ω ↦ ξ ω j) by ext ω; simp [sq]]
    exact hm.integrable_mul hm
  have h2 : Integrable (fun ω ↦ 2 * popMean ρ ξ j * ξ ω j) ρ :=
    (hm.integrable one_le_two).const_mul _
  have hexp : (fun ω ↦ (ξ ω j - popMean ρ ξ j) ^ 2) = fun ω ↦
      (ξ ω j ^ 2 - 2 * popMean ρ ξ j * ξ ω j) + popMean ρ ξ j ^ 2 := by ext ω; ring
  rw [hexp, integral_add (f := fun ω ↦ ξ ω j ^ 2 - 2 * popMean ρ ξ j * ξ ω j)
      (g := fun _ ↦ popMean ρ ξ j ^ 2) (h1.sub h2) (integrable_const _),
    integral_sub h1 h2, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hmean : ∫ ω, ξ ω j ∂ρ = popMean ρ ξ j := (popMean_apply ρ ξ j).symm
  have hle1 : ∫ ω, ξ ω j ^ 2 ∂ρ ≤ 1 := by
    have := integral_mono_ae h1 (integrable_const (1 : ℝ)) (by
      filter_upwards [hb] with ω hω
      rw [← sq_abs (ξ ω j)]; exact (sq_le_one_iff₀ (abs_nonneg _)).mpr hω)
    simpa [integral_const, probReal_univ] using this
  rw [hmean]; linarith [sq_nonneg (popMean ρ ξ j)]

/-- Concrete non-vacuity witness instantiating `exists_pos_loewner_popCenteredLiftGram`,
`lambdaMin_popStdRegGram_ge`, and `identifiability_to_sample_isotropy` on `[-1, 1]` with
`ψ(x) = [x, x²]` and independent bounded control `u ∈ [-1, 1]`. -/
theorem section53_nonvacuity_witness :
    IsOpen witnessOpenBall ∧ Bornology.IsBounded witnessOpenBall ∧ witnessOpenBall.Nonempty ∧
      IsProbabilityMeasure witnessStateMeasure ∧ IsProbabilityMeasure witnessJointMeasure ∧
      (ENNReal.ofReal (1 / 2) • volume.restrict (closure witnessOpenBall) ≤
        witnessStateMeasure.restrict (closure witnessOpenBall)) ∧
      IsLinIndepModConstOn (closure witnessOpenBall) witnessQuadDict1D ∧
      popCondResCov witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1) witnessIndepControl =
        (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      popStdCoupling witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1) witnessIndepControl = 0 ∧
      ∃ α : ℝ, 0 < α ∧
        0 < min α (1 / 3 : ℝ) / (1 + popStdCoupling witnessJointMeasure
          (fun ω ↦ witnessQuadDict1D ω.1) witnessIndepControl) ^ 2 ∧
        min α (1 / 3 : ℝ) / (1 + popStdCoupling witnessJointMeasure
          (fun ω ↦ witnessQuadDict1D ω.1) witnessIndepControl) ^ 2 ≤
          (popStdRegGram witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1)
            witnessIndepControl).lambdaMin := by
  have hP_state : IsProbabilityMeasure witnessStateMeasure := isProbabilityMeasure_witnessState
  have hP_noise : IsProbabilityMeasure witnessNoiseMeasure := isProbabilityMeasure_witnessNoise
  have hP_joint : IsProbabilityMeasure witnessJointMeasure := by
    rw [witnessJointMeasure_def]; exact inferInstance
  have hU_open : IsOpen witnessOpenBall := by rw [witnessOpenBall_def]; exact Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded witnessOpenBall := by
    rw [witnessOpenBall_def]; exact Metric.isBounded_ball
  have hU_ne : witnessOpenBall.Nonempty := by
    rw [witnessOpenBall_def]; exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hdens : ENNReal.ofReal (1 / 2) • volume.restrict (closure witnessOpenBall) ≤
      witnessStateMeasure.restrict (closure witnessOpenBall) := by
    rw [witnessStateMeasure_def, Measure.restrict_smul, Measure.restrict_restrict
      isClosed_closure.measurableSet, Set.inter_self]
  have hψ_cont : ContinuousOn witnessQuadDict1D (closure witnessOpenBall) := by
    rw [continuousOn_pi]; intro j; fin_cases j <;> simp only [witnessQuadDict1D_apply] <;> fun_prop
  have hψ_li : IsLinIndepModConstOn (closure witnessOpenBall) witnessQuadDict1D := by
    rw [isLinIndepModConstOn_iff]
    intro c c₀ hpt
    have mem_of (t : ℝ) (ht : |t| ≤ 1) :
        WithLp.toLp 2 (fun _ : Fin 1 ↦ t) ∈ closure witnessOpenBall := by
      rw [← witnessCoordEquiv_preimage_Icc, Set.mem_preimage, Set.mem_Icc]
      change -1 ≤ t ∧ t ≤ 1; exact abs_le.mp ht
    have h0 := hpt _ (mem_of 0 (by norm_num))
    have h1 := hpt _ (mem_of 1 (by norm_num))
    have hm1 := hpt _ (mem_of (-1) (by norm_num))
    simp only [Fin.sum_univ_two, witnessQuadDict1D_apply] at h0 h1 hm1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    ext j; fin_cases j <;> assumption
  have hψ_mem_state : ∀ j, MemLp (fun x ↦ witnessQuadDict1D x j) 2 witnessStateMeasure := fun j ↦
    memLp_two_of_continuousOn_compact_of_ae_mem
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure)
      hψ_cont witnessStateMeasure_ae_mem j
  have hmp_fst : MeasurePreserving Prod.fst witnessJointMeasure witnessStateMeasure := by
    rw [witnessJointMeasure_def]; exact measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd witnessJointMeasure witnessNoiseMeasure := by
    rw [witnessJointMeasure_def]; exact measurePreserving_snd
  have hψ_mem_joint : ∀ j, MemLp (fun ω ↦ witnessQuadDict1D ω.1 j) 2 witnessJointMeasure := fun j ↦
    (hψ_mem_state j).comp_measurePreserving hmp_fst
  have hu_mem_noise : MemLp id 2 witnessNoiseMeasure :=
    memLp_two_of_continuousOn_compact_of_ae_mem (ψA := fun t (_ : Fin 1) ↦ t) isCompact_Icc
      (continuousOn_pi.mpr fun _ ↦ continuousOn_id) witnessNoiseMeasure_ae_mem 0
  have hu_mem_joint : ∀ k, MemLp (fun ω ↦ witnessIndepControl ω k) 2 witnessJointMeasure :=
    fun k ↦ by
      simp_rw [witnessIndepControl_apply]
      exact hu_mem_noise.comp_measurePreserving hmp_snd
  have hmean_u : popMean witnessJointMeasure witnessIndepControl 0 = 0 := by
    rw [popMean_apply]
    simp_rw [witnessIndepControl_apply]
    rw [show (fun ω : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ω.2) = fun ω ↦ (id : ℝ → ℝ) ω.2 from rfl,
      witnessJointMeasure_def, integral_fun_snd (id : ℝ → ℝ), probReal_univ, one_smul,
      integral_witnessNoise id, show (id : ℝ → ℝ) = fun t ↦ t ^ 1 by ext t; simp, integral_pow]
    norm_num
  have hB_eq : popCenteredCrossCov witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1)
      witnessIndepControl = 0 := by
    ext i j; fin_cases j
    simp only [Fin.zero_eta, Fin.isValue, popCenteredCrossCov_apply, Matrix.zero_apply,
      witnessIndepControl_apply, hmean_u, sub_zero]
    rw [witnessJointMeasure_def, integral_prod_mul (μ := witnessStateMeasure)
      (ν := witnessNoiseMeasure)
      (fun x ↦ witnessQuadDict1D x i -
        popMean (witnessStateMeasure.prod witnessNoiseMeasure) (fun ω ↦ witnessQuadDict1D ω.1) i)
      (fun y ↦ y)]
    rw [integral_witnessNoise, show (fun y : ℝ ↦ y) = fun y ↦ y ^ 1 by ext y; ring, integral_pow]
    norm_num
  have hW_eq : popLinearProj witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1)
      witnessIndepControl = 0 := by rw [popLinearProj_def, hB_eq, Matrix.mul_zero]
  have hS_eq : popCondResCov witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1)
      witnessIndepControl = (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [Fin.zero_eta, Fin.isValue, popCondResCov_apply, hW_eq, linProjResidual_apply,
      Matrix.transpose_zero, Matrix.zero_mulVec, Pi.zero_apply, sub_zero,
      witnessIndepControl_apply, hmean_u]
    rw [witnessJointMeasure_def]
    simp_rw [show (fun ω : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ω.2 * ω.2) =
      fun ω ↦ (fun y : ℝ ↦ y ^ 2) ω.2 by ext ω; ring]
    rw [integral_fun_snd (fun y : ℝ ↦ y ^ 2), probReal_univ, one_smul, integral_witnessNoise,
      integral_pow]
    simp; norm_num
  have hσ_le : ∀ j, popStdDev witnessJointMeasure (fun ω ↦ Sum.elim (witnessQuadDict1D ω.1)
      (witnessIndepControl ω)) j ≤ 1 := fun j ↦ by
    rcases j with (i | k)
    · refine popStdDev_le_one_of_abs_le_one ?_ (hψ_mem_joint i)
      filter_upwards [hmp_fst.quasiMeasurePreserving.ae witnessStateMeasure_ae_mem] with ω hω
      rw [← witnessCoordEquiv_preimage_Icc, Set.mem_preimage, Set.mem_Icc] at hω
      change -1 ≤ ω.1 0 ∧ ω.1 0 ≤ 1 at hω
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.isValue, Sum.elim_inl, witnessQuadDict1D_apply, abs_le]
      · exact hω
      · constructor <;> nlinarith [hω.1, hω.2]
    · refine popStdDev_le_one_of_abs_le_one ?_ (hu_mem_joint k)
      filter_upwards [hmp_snd.quasiMeasurePreserving.ae witnessNoiseMeasure_ae_mem] with ω hω
      simpa [witnessIndepControl_apply, abs_le] using hω
  have hγ_eq : popStdCoupling witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1)
      witnessIndepControl = 0 := by
    rw [popStdCoupling_eq_norm_of_stdDev_le_one _ _ _ hσ_le, popLinearProj_def, ← popLinearProj_def,
      hW_eq, norm_zero]
  obtain ⟨α, hα, hA_lo⟩ := exists_pos_loewner_popCenteredLiftGram hU_open hU_bdd
    (by norm_num : (0 : ℝ) < 1 / 2) hdens hψ_cont hψ_mem_state hψ_li
  have hA_joint : α • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      popCenteredLiftGram witnessJointMeasure (fun ω ↦ witnessQuadDict1D ω.1) := by
    rwa [← popCenteredLiftGram_map hmp_fst.aemeasurable (by rwa [hmp_fst.map_eq]) inferInstance,
      hmp_fst.map_eq]
  have hμ_pos : 0 < min α (1 / 3 : ℝ) / (1 + popStdCoupling witnessJointMeasure
      (fun ω ↦ witnessQuadDict1D ω.1) witnessIndepControl) ^ 2 := by
    rw [hγ_eq]; exact div_pos (lt_min hα (by norm_num)) (by norm_num)
  have hlam := lambdaMin_popStdRegGram_ge hψ_mem_joint hu_mem_joint hα hA_joint
    (by norm_num : (0 : ℝ) < 1 / 3) (by rw [hS_eq])
  exact ⟨hU_open, hU_bdd, hU_ne, hP_state, hP_joint, hdens, hψ_li, hS_eq, hγ_eq,
    ⟨α, hα, hμ_pos, hlam⟩⟩

end Section53Witness

end Papers.arxiv_2605_09545
