module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingjie Zhou, Shubin Fu, Eric Tsz Shun
   Chung, "An algebraic multiscale preconditioner for large sparse SPD matrices",
   arXiv:2606.04864, https://arxiv.org/abs/2606.04864v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.OptimalAMG
public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Matrix.GeneralizedSpectrum
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# `A`-Energy Operator Norm and Preconditioned Condition Number Equivalence

Under standard Lean axioms, this module formalizes the `A`-energy operator norm calculus and
the spectral condition number equivalence of `arXiv:2606.04864`:

1. **`A`-energy operator norm and `A`-adjoints**: delegation to `PaperLib`'s `Matrix.energyOpNorm`
   (`‖E‖_A = ‖A^{1/2} E A^{-1/2}‖_2`), quadratic form bounds and variational characterizations,
   `A`-adjoint isometry `‖E^*_A‖_A = ‖E‖_A`, the `C^*`-identity `‖E^*_A E‖_A = ‖E‖_A^2`, and
   extremal-eigenvalue identity for `A`-self-adjoint operators.
2. **Preconditioned condition number vs. error operator norm**: positive definiteness and spectral
   similarity of `A^{1/2} P^{-1} A^{1/2}` and `P^{-1} A`, `A`-self-adjointness of `I - P^{-1} A`,
   the `(1 + δ) / (1 - δ)` condition number bound from `‖I - P^{-1} A‖_A ≤ δ < 1`, optimal positive
   scaling attaining `(κ - 1) / (κ + 1)`, and the sharpened `1 / (1 - δ)` bound when `λ_max ≤ 1`.

## Main declarations

- `Papers.arxiv_2606_04864.energyOpNorm`, `Papers.arxiv_2606_04864.aAdjoint`,
  `Papers.arxiv_2606_04864.energyOpNorm_le_iff_forall_energyQuad`,
  `Papers.arxiv_2606_04864.energyOpNorm_aAdjoint_mul_self`.
- `Papers.arxiv_2606_04864.symmPrecondMatrix`, `Papers.arxiv_2606_04864.precondCondNumber`,
  `Papers.arxiv_2606_04864.precondCondNumber_le_of_energyOpNorm_le`,
  `Papers.arxiv_2606_04864.exists_pos_scale_energyOpNorm_eq`,
  `Papers.arxiv_2606_04864.precondCondNumber_le_one_div_sub_of_energyQuad_le`.

## Source correspondence

- `main-text.tex`, Section 4,
  Theorem 1 (lines 459–504): `symmPrecondMatrix`, `precondCondNumber`,
  `precondCondNumber_le_of_energyOpNorm_le`, `exists_pos_scale_energyOpNorm_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2606_04864

/-! ### 1. `A`-Energy Operator Norm and `A`-Adjoint Calculus -/

section SqrtHelpers

variable {I : Type*} [Fintype I]

private lemma minEigenvalue_congr {M₁ M₂ : Matrix I I ℝ} (h : M₁ = M₂) (h₁ : M₁.IsSymm)
    (h₂ : M₂.IsSymm) : h₁.minEigenvalue = h₂.minEigenvalue := by subst h; rfl

private lemma maxEigenvalue_congr {M₁ M₂ : Matrix I I ℝ} (h : M₁ = M₂) (h₁ : M₁.IsSymm)
    (h₂ : M₂.IsSymm) : h₁.maxEigenvalue = h₂.maxEigenvalue := by subst h; rfl

private lemma spectralCond_congr {M₁ M₂ : Matrix I I ℝ} (h : M₁ = M₂) (h₁ : M₁.PosDef)
    (h₂ : M₂.PosDef) : h₁.spectralCond = h₂.spectralCond := by subst h; rfl

end SqrtHelpers

section EnergyOpNorm

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma isSymm_inv_sqrt (A : Matrix I I ℝ) : ((CFC.sqrt A)⁻¹).IsSymm := by
  have hsym : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]

private lemma isUnit_sqrt_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) : IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

private lemma isUnit_det_sqrt_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hA)

private lemma mul_inv_sqrt_eq_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    A * (CFC.sqrt A)⁻¹ = CFC.sqrt A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc A * (CFC.sqrt A)⁻¹ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rw [hsq]
    _ = CFC.sqrt A := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_of_posDef hA), Matrix.mul_one]

private lemma inv_sqrt_mul_eq_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A = CFC.sqrt A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc (CFC.sqrt A)⁻¹ * A = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) := by rw [hsq]
    _ = CFC.sqrt A := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hA),
        Matrix.one_mul]

private lemma inv_sqrt_mul_inv_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc, inv_sqrt_mul_eq_sqrt hA,
    Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hA)])).symm

private lemma sqrt_mul_inv_eq_inv_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) :
    CFC.sqrt A * A⁻¹ = (CFC.sqrt A)⁻¹ := by
  rw [← inv_sqrt_mul_inv_sqrt hA, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_of_posDef hA), Matrix.one_mul]

private lemma energyQuad_eq_norm_sqrt_sq {A : Matrix I I ℝ} (hA : A.PosDef) (x : I → ℝ) :
    Matrix.energyQuad A x = ‖(CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
  have hsym : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq : (CFC.sqrt A)ᵀ * CFC.sqrt A = A := by
    rw [hsym.eq, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin hsq,
    Matrix.weightedNorm_sq_of_posSemidef hA.posSemidef, Matrix.inner_toEuclideanLin_eq_dotProduct,
    Matrix.energyQuad_apply]

private lemma l2_opNorm_eq_max_abs_eigenvalues [Nonempty I] {Y : Matrix I I ℝ} (hY : Y.IsSymm) :
    ‖Y‖ = max |hY.minEigenvalue| |hY.maxEigenvalue| := by
  let hH : Y.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hY
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_) (max_le ?_ ?_)
  · rw [Real.norm_eq_abs, abs_le]
    have hlo : hY.minEigenvalue ≤ hH.eigenvalues i :=
      csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    have hhi : hH.eigenvalues i ≤ hY.maxEigenvalue :=
      le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    have hmax1 := le_max_left |hY.minEigenvalue| |hY.maxEigenvalue|
    have hmax2 := le_max_right |hY.minEigenvalue| |hY.maxEigenvalue|
    have hneg := neg_le_neg (le_abs_self (-hY.minEigenvalue))
    rw [abs_neg, neg_neg] at hneg
    exact ⟨by linarith, by linarith [le_abs_self hY.maxEigenvalue]⟩
  · obtain ⟨i, hi⟩ : hY.minEigenvalue ∈ Set.range hH.eigenvalues :=
      (Set.range_nonempty _).csInf_mem (Set.finite_range _)
    simpa only [hi, Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
  · obtain ⟨i, hi⟩ : hY.maxEigenvalue ∈ Set.range hH.eigenvalues :=
      (Set.range_nonempty _).csSup_mem (Set.finite_range _)
    simpa only [hi, Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i

/-- The `A`-energy operator norm `‖A^{1/2} E A^{-1/2}‖_2` of `E` with respect to `A`,
recalled from `PaperLib.NumericalAnalysis.LinearAlgebra.OptimalAMG`. -/
noncomputable abbrev energyOpNorm (A E : Matrix I I ℝ) : ℝ :=
  Matrix.energyOpNorm A E

/-- Definitional expansion of `energyOpNorm` as `‖CFC.sqrt A * E * (CFC.sqrt A)⁻¹‖`. -/
theorem energyOpNorm_def (A E : Matrix I I ℝ) :
    energyOpNorm A E = ‖CFC.sqrt A * E * (CFC.sqrt A)⁻¹‖ :=
  Matrix.energyOpNorm_eq_l2_opNorm A E

/-- Nonnegativity of the `A`-energy operator norm. -/
theorem energyOpNorm_nonneg (A E : Matrix I I ℝ) : 0 ≤ energyOpNorm A E :=
  Matrix.energyOpNorm_nonneg A E

/-- The `A`-energy operator norm of the zero matrix vanishes. -/
@[grind =] theorem energyOpNorm_zero (A : Matrix I I ℝ) : energyOpNorm A 0 = 0 :=
  Matrix.energyOpNorm_zero_right A

/-- On `[Nonempty I]`, `energyOpNorm A 1 = 1` for symmetric positive definite `A`. -/
theorem energyOpNorm_one [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    energyOpNorm A 1 = 1 :=
  Matrix.energyOpNorm_one hA

/-- Scalar homogeneity of `energyOpNorm`. -/
@[simp, grind =] theorem energyOpNorm_smul (A : Matrix I I ℝ) (c : ℝ) (E : Matrix I I ℝ) :
    energyOpNorm A (c • E) = |c| * energyOpNorm A E := by
  simpa only [Real.norm_eq_abs] using Matrix.energyOpNorm_smul A c E

/-- Submultiplicativity of `energyOpNorm` for symmetric positive definite `A`. -/
theorem energyOpNorm_mul_le {A : Matrix I I ℝ} (hA : A.PosDef) (E F : Matrix I I ℝ) :
    energyOpNorm A (E * F) ≤ energyOpNorm A E * energyOpNorm A F :=
  Matrix.energyOpNorm_mul_le hA E F

/-- Quadratic `A`-energy bound `energyQuad A (E *ᵥ x) ≤ energyOpNorm A E ^ 2 * energyQuad A x`. -/
theorem energyQuad_mulVec_le_energyOpNorm_sq {A : Matrix I I ℝ} (hA : A.PosDef)
    (E : Matrix I I ℝ) (x : I → ℝ) :
    Matrix.energyQuad A (E *ᵥ x) ≤ energyOpNorm A E ^ 2 * Matrix.energyQuad A x := by
  have hsq : (CFC.sqrt A)ᵀ * CFC.sqrt A = A := by
    have hsym : (CFC.sqrt A).IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    rw [hsym.eq, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hstr : Matrix.stretchingFactor (CFC.sqrt A) (CFC.sqrt A) E = energyOpNorm A E := by
    rw [Matrix.stretchingFactor_self, Matrix.singleMetricStretching_def, energyOpNorm_def]
  have hlin : Matrix.weightedNorm A (E.toEuclideanLin (WithLp.toLp 2 x)) ≤
      energyOpNorm A E * Matrix.weightedNorm A (WithLp.toLp 2 x) :=
    hstr ▸ Matrix.weightedNorm_toEuclideanLin_le_stretchingFactor_mul
      hsq hsq (isUnit_sqrt_of_posDef hA) E (WithLp.toLp 2 x)
  have hsq := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hlin 2
  rwa [Matrix.weightedNorm_sq_of_posSemidef hA.posSemidef, mul_pow,
    Matrix.weightedNorm_sq_of_posSemidef hA.posSemidef,
    show E.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 (E *ᵥ x) from rfl,
    Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct,
    ← Matrix.energyQuad_apply, ← Matrix.energyQuad_apply] at hsq

/-- Variational characterization of squared `A`-energy operator norm bounds on `[Nonempty I]`. -/
theorem energyOpNorm_sq_le_iff_forall_energyQuad [Nonempty I] {A E : Matrix I I ℝ}
    (hA : A.PosDef) {c : ℝ} :
    energyOpNorm A E ^ 2 ≤ c ↔
      ∀ x : I → ℝ, Matrix.energyQuad A (E *ᵥ x) ≤ c * Matrix.energyQuad A x := by
  refine ⟨fun hle x ↦ (energyQuad_mulVec_le_energyOpNorm_sq hA E x).trans
    (mul_le_mul_of_nonneg_right hle (hA.energyQuad_nonneg x)), fun hall ↦ ?_⟩
  let Y : Matrix I I ℝ := CFC.sqrt A * E * (CFC.sqrt A)⁻¹
  obtain ⟨v, hv1, -, hvnorm⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self Y
  let x : I → ℝ := (CFC.sqrt A)⁻¹ *ᵥ v.ofLp
  have hSx : (CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x) = v := WithLp.ofLp_injective 2 <| by
    change CFC.sqrt A *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_of_posDef hA),
      Matrix.one_mulVec]
  have hSEx : (CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 (E *ᵥ x)) = Y.toEuclideanLin v :=
    WithLp.ofLp_injective 2 <| by
      change CFC.sqrt A *ᵥ (E *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ v.ofLp)) = Y *ᵥ v.ofLp
      simp only [Y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hquad := hall x
  rwa [energyQuad_eq_norm_sqrt_sq hA (E *ᵥ x), energyQuad_eq_norm_sqrt_sq hA x, hSx, hSEx,
    hvnorm, hv1, one_pow, mul_one, ← energyOpNorm_def] at hquad

/-- Variational characterization of `A`-energy operator norm bounds on `[Nonempty I]`. -/
theorem energyOpNorm_le_iff_forall_energyQuad [Nonempty I] {A E : Matrix I I ℝ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    energyOpNorm A E ≤ c ↔
      ∀ x : I → ℝ, Matrix.energyQuad A (E *ᵥ x) ≤ c ^ 2 * Matrix.energyQuad A x :=
  (sq_le_sq₀ (energyOpNorm_nonneg A E) hc).symm.trans (energyOpNorm_sq_le_iff_forall_energyQuad hA)

/-- The `A`-inner-product adjoint `A⁻¹ * Eᵀ * A` of a square matrix `E`. -/
noncomputable def aAdjoint (A E : Matrix I I ℝ) : Matrix I I ℝ := A⁻¹ * Eᵀ * A

/-- Definitional expansion of `aAdjoint`. -/
theorem aAdjoint_def (A E : Matrix I I ℝ) : aAdjoint A E = A⁻¹ * Eᵀ * A := by rfl

private lemma sqrt_conj_aAdjoint {A : Matrix I I ℝ} (hA : A.PosDef) (E : Matrix I I ℝ) :
    CFC.sqrt A * aAdjoint A E * (CFC.sqrt A)⁻¹ = (CFC.sqrt A * E * (CFC.sqrt A)⁻¹)ᵀ := by
  have hsym : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  calc CFC.sqrt A * (A⁻¹ * Eᵀ * A) * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A * A⁻¹) * Eᵀ * (A * (CFC.sqrt A)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt A * E * (CFC.sqrt A)⁻¹)ᵀ := by
          rw [sqrt_mul_inv_eq_inv_sqrt hA, mul_inv_sqrt_eq_sqrt hA, Matrix.transpose_mul,
            Matrix.transpose_mul, hsym.eq, (isSymm_inv_sqrt A).eq, Matrix.mul_assoc]

/-- The `A`-energy operator norm is invariant under taking `aAdjoint A E`. -/
theorem energyOpNorm_aAdjoint {A : Matrix I I ℝ} (hA : A.PosDef) (E : Matrix I I ℝ) :
    energyOpNorm A (aAdjoint A E) = energyOpNorm A E := by
  rw [energyOpNorm_def, sqrt_conj_aAdjoint hA E, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, norm_star, ← energyOpNorm_def]

/-- `C^*`-identity `energyOpNorm A (aAdjoint A E * E) = energyOpNorm A E ^ 2` for `A.PosDef`. -/
theorem energyOpNorm_aAdjoint_mul_self {A : Matrix I I ℝ} (hA : A.PosDef) (E : Matrix I I ℝ) :
    energyOpNorm A (aAdjoint A E * E) = energyOpNorm A E ^ 2 := by
  let Y : Matrix I I ℝ := CFC.sqrt A * E * (CFC.sqrt A)⁻¹
  have hprod : CFC.sqrt A * (aAdjoint A E * E) * (CFC.sqrt A)⁻¹ = Yᵀ * Y := by
    calc CFC.sqrt A * (aAdjoint A E * E) * (CFC.sqrt A)⁻¹
        = (CFC.sqrt A * aAdjoint A E * (CFC.sqrt A)⁻¹) * Y := by
            simp only [Y, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (CFC.sqrt A)⁻¹ (CFC.sqrt A) (E * (CFC.sqrt A)⁻¹),
              Matrix.nonsing_inv_mul _ (isUnit_det_sqrt_of_posDef hA), Matrix.one_mul]
      _ = Yᵀ * Y := by rw [sqrt_conj_aAdjoint hA E]
  rw [energyOpNorm_def, hprod, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← sq, ← energyOpNorm_def]

/-- If `Eᵀ * A = A * E` and `A.PosDef`, then `CFC.sqrt A * E * (CFC.sqrt A)⁻¹` is symmetric. -/
theorem isSymm_sqrt_mul_mul_inv_sqrt_of_transpose_mul_eq {A E : Matrix I I ℝ}
    (hA : A.PosDef) (hE : Eᵀ * A = A * E) : (CFC.sqrt A * E * (CFC.sqrt A)⁻¹).IsSymm := by
  have hadj : aAdjoint A E = E := by
    rw [aAdjoint_def, Matrix.mul_assoc, hE, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mul]
  rw [Matrix.IsSymm, ← sqrt_conj_aAdjoint hA E, hadj]

/-- Extremal-eigenvalue formula for `energyOpNorm A E` when `Eᵀ * A = A * E`. -/
theorem energyOpNorm_eq_max_abs_eigenvalues_of_transpose_mul_eq [Nonempty I]
    {A E : Matrix I I ℝ} (hA : A.PosDef) (hE : Eᵀ * A = A * E) :
    energyOpNorm A E =
      max |(isSymm_sqrt_mul_mul_inv_sqrt_of_transpose_mul_eq hA hE).minEigenvalue|
        |(isSymm_sqrt_mul_mul_inv_sqrt_of_transpose_mul_eq hA hE).maxEigenvalue| := by
  rw [energyOpNorm_def,
    l2_opNorm_eq_max_abs_eigenvalues (isSymm_sqrt_mul_mul_inv_sqrt_of_transpose_mul_eq hA hE)]

end EnergyOpNorm

/-! ### 2. Symmetrized Preconditioned Matrix and Condition Number Equivalence -/

section PrecondConditioning

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The symmetrized preconditioned matrix `A^{1/2} P^{-1} A^{1/2}` associated with `A` and `P`. -/
noncomputable def symmPrecondMatrix (A P : Matrix I I ℝ) : Matrix I I ℝ :=
  CFC.sqrt A * P⁻¹ * CFC.sqrt A

/-- Definitional expansion of `symmPrecondMatrix`. -/
theorem symmPrecondMatrix_def (A P : Matrix I I ℝ) :
    symmPrecondMatrix A P = CFC.sqrt A * P⁻¹ * CFC.sqrt A := by rfl

/-- When `A` and `P` are symmetric positive definite, `symmPrecondMatrix A P` is `PosDef`. -/
theorem posDef_symmPrecondMatrix {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef) :
    (symmPrecondMatrix A P).PosDef := by
  have hsym : (CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [show symmPrecondMatrix A P = (CFC.sqrt A)ᴴ * P⁻¹ * CFC.sqrt A by
    rw [symmPrecondMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]]
  exact hP.inv.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_sqrt_of_posDef hA))

/-- Similarity conjugation identity `A^{1/2} (P^{-1} A) A^{-1/2} = symmPrecondMatrix A P`. -/
theorem sqrt_mul_inv_mul_mul_inv_sqrt {A : Matrix I I ℝ} (hA : A.PosDef) (P : Matrix I I ℝ) :
    CFC.sqrt A * (P⁻¹ * A) * (CFC.sqrt A)⁻¹ = symmPrecondMatrix A P := by
  rw [symmPrecondMatrix_def, Matrix.mul_assoc (CFC.sqrt A) (P⁻¹ * A) (CFC.sqrt A)⁻¹,
    Matrix.mul_assoc P⁻¹ A (CFC.sqrt A)⁻¹, mul_inv_sqrt_eq_sqrt hA, ← Matrix.mul_assoc]

/-- Spectrum equality `spectrum ℝ (P⁻¹ * A) = spectrum ℝ (symmPrecondMatrix A P)` for `A.PosDef`. -/
theorem spectrum_inv_mul_eq_symmPrecondMatrix {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : Matrix I I ℝ) : spectrum ℝ (P⁻¹ * A) = spectrum ℝ (symmPrecondMatrix A P) := by
  have hdet := isUnit_det_sqrt_of_posDef hA
  let S := CFC.sqrt A
  let e : Matrix I I ℝ ≃ₐ[ℝ] Matrix I I ℝ :=
    { toFun := fun X ↦ S * X * S⁻¹, invFun := fun X ↦ S⁻¹ * X * S
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [Matrix.nonsing_inv_mul S hdet, Matrix.mul_one,
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet, Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        rw [show S * (X * Y) * S⁻¹ = S * X * (S⁻¹ * S) * Y * S⁻¹ by
          rw [Matrix.nonsing_inv_mul S hdet, Matrix.mul_one, Matrix.mul_assoc S X Y]]
        simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_nonsing_inv S hdet] }
  have hspec := AlgEquiv.spectrum_eq e (P⁻¹ * A)
  rwa [show e (P⁻¹ * A) = symmPrecondMatrix A P from sqrt_mul_inv_mul_mul_inv_sqrt hA P,
    eq_comm] at hspec

/-- Characteristic polynomial equality `(P⁻¹ * A).charpoly = (symmPrecondMatrix A P).charpoly`. -/
theorem charpoly_inv_mul_eq_symmPrecondMatrix {A : Matrix I I ℝ} (hA : A.PosDef)
    (P : Matrix I I ℝ) : (P⁻¹ * A).charpoly = (symmPrecondMatrix A P).charpoly := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  rw [symmPrecondMatrix_def, Matrix.charpoly_mul_comm (CFC.sqrt A * P⁻¹) (CFC.sqrt A),
    ← Matrix.mul_assoc, hsq, Matrix.charpoly_mul_comm A P⁻¹]

/-- The spectral condition number `κ(P^{-1} A) = λ_max(M̃) / λ_min(M̃)` of `P⁻¹ * A`. -/
noncomputable def precondCondNumber {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef) : ℝ :=
  (posDef_symmPrecondMatrix hA hP).spectralCond

/-- Definitional expansion of `precondCondNumber`. -/
theorem precondCondNumber_def {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef) :
    precondCondNumber hA hP = (posDef_symmPrecondMatrix hA hP).spectralCond := by rfl

/-- Condition-product identity
`precondCondNumber hA hP = energyOpNorm A (P⁻¹ * A) * energyOpNorm A ((P⁻¹ * A)⁻¹)`. -/
theorem precondCondNumber_eq_energyOpNorm_mul [Nonempty I] {A P : Matrix I I ℝ}
    (hA : A.PosDef) (hP : P.PosDef) :
    precondCondNumber hA hP = energyOpNorm A (P⁻¹ * A) * energyOpNorm A ((P⁻¹ * A)⁻¹) := by
  let hM := posDef_symmPrecondMatrix hA hP
  let hS := hM.isHermitian.isSymm
  have hmin_pos : 0 < hS.minEigenvalue := hM.isSymm_minEigenvalue_pos
  have hnorm1 : energyOpNorm A (P⁻¹ * A) = hS.maxEigenvalue := by
    rw [energyOpNorm_def, sqrt_mul_inv_mul_mul_inv_sqrt hA P, l2_opNorm_eq_max_abs_eigenvalues hS,
      abs_of_pos hmin_pos, abs_of_pos hM.maxEigenvalue_pos,
      max_eq_right hS.minEigenvalue_le_maxEigenvalue]
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hdetS := isUnit_det_sqrt_of_posDef hA
  have hinvPA : (P⁻¹ * A)⁻¹ = A⁻¹ * P := Matrix.inv_eq_left_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P⁻¹ A, Matrix.mul_nonsing_inv P hdetP,
      Matrix.one_mul, Matrix.nonsing_inv_mul A hdetA]
  have hconj_inv : CFC.sqrt A * (P⁻¹ * A)⁻¹ * (CFC.sqrt A)⁻¹ = (symmPrecondMatrix A P)⁻¹ := by
    rw [hinvPA, show CFC.sqrt A * (A⁻¹ * P) * (CFC.sqrt A)⁻¹ =
      (CFC.sqrt A * A⁻¹) * P * (CFC.sqrt A)⁻¹ by simp only [Matrix.mul_assoc],
      sqrt_mul_inv_eq_inv_sqrt hA]
    refine (Matrix.inv_eq_left_inv ?_).symm; rw [symmPrecondMatrix_def]
    calc ((CFC.sqrt A)⁻¹ * P * (CFC.sqrt A)⁻¹) * (CFC.sqrt A * P⁻¹ * CFC.sqrt A)
        = (CFC.sqrt A)⁻¹ * P * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * P⁻¹ * CFC.sqrt A := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hdetS, Matrix.mul_one,
              Matrix.mul_assoc (CFC.sqrt A)⁻¹ P P⁻¹, Matrix.mul_nonsing_inv P hdetP,
              Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetS]
  have hMinv : (symmPrecondMatrix A P)⁻¹.PosDef := hM.inv
  have hSinv := hMinv.isHermitian.isSymm
  have hmax_inv : hSinv.maxEigenvalue = (hS.minEigenvalue)⁻¹ := by
    have hdetM := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hu1, hueig⟩ := hSinv.exists_unit_eigenvector_maxEigenvalue
      have hu_pos : 0 < hSinv.maxEigenvalue := hMinv.maxEigenvalue_pos
      have hMu : symmPrecondMatrix A P *ᵥ u = (hSinv.maxEigenvalue)⁻¹ • u := by
        have h := congrArg ((hSinv.maxEigenvalue)⁻¹ • symmPrecondMatrix A P *ᵥ ·) hueig
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mulVec,
          Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hu_pos.ne', one_smul] at h
        exact h.symm
      have hlo_u := hS.minEigenvalue_mul_dotProduct_le u
      rw [hMu, dotProduct_smul, smul_eq_mul, hu1, mul_one, mul_one] at hlo_u
      exact (le_inv_comm₀ hmin_pos hu_pos).mp hlo_u
    · obtain ⟨v, hv1, hveig⟩ := hS.exists_unit_eigenvector_minEigenvalue
      have hMinv_v : (symmPrecondMatrix A P)⁻¹ *ᵥ v = (hS.minEigenvalue)⁻¹ • v := by
        have h := congrArg ((hS.minEigenvalue)⁻¹ • (symmPrecondMatrix A P)⁻¹ *ᵥ ·) hveig
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec,
          Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hmin_pos.ne', one_smul] at h
        exact h.symm
      have hhi := hSinv.dotProduct_mulVec_le_maxEigenvalue_mul v
      rwa [hMinv_v, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hhi
  have hnorm2 : energyOpNorm A ((P⁻¹ * A)⁻¹) = (hS.minEigenvalue)⁻¹ := by
    rw [energyOpNorm_def, hconj_inv, l2_opNorm_eq_max_abs_eigenvalues hSinv,
      abs_of_pos hMinv.isSymm_minEigenvalue_pos, abs_of_pos hMinv.maxEigenvalue_pos,
      max_eq_right hSinv.minEigenvalue_le_maxEigenvalue, hmax_inv]
  rw [precondCondNumber_def, Matrix.PosDef.spectralCond_def, hnorm1, hnorm2, div_eq_mul_inv]

/-- Matrix `A`-self-adjointness of `1 - P⁻¹ * A` when `A` and `P` are symmetric. -/
theorem transpose_one_sub_inv_mul_mul {A P : Matrix I I ℝ} (hA : A.IsSymm) (hP : P.IsSymm) :
    (1 - P⁻¹ * A)ᵀ * A = A * (1 - P⁻¹ * A) := by
  have hPinv : P⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hP.eq]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hA.eq, hPinv.eq,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-- Bilinear `A`-inner-product symmetry of `1 - P⁻¹ * A` when `A` and `P` are symmetric. -/
theorem dotProduct_one_sub_inv_mul_comm {A P : Matrix I I ℝ} (hA : A.IsSymm) (hP : P.IsSymm)
    (x y : I → ℝ) : ((1 - P⁻¹ * A) *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A *ᵥ ((1 - P⁻¹ * A) *ᵥ y)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    transpose_one_sub_inv_mul_mul hA hP, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma minEigenvalue_one_sub [Nonempty I] {M : Matrix I I ℝ} (hM : M.IsSymm) :
    (Matrix.isSymm_one.sub hM).minEigenvalue = 1 - hM.maxEigenvalue := by
  have hsub := Matrix.isSymm_one.sub hM
  refine le_antisymm ?_ (hsub.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  · obtain ⟨v, hv1, hveig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    have hlo := hsub.minEigenvalue_mul_dotProduct_le v
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, hveig, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv1, mul_one, mul_one] at hlo
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_mul, one_mul]
    linarith [hM.dotProduct_mulVec_le_maxEigenvalue_mul c]

private lemma maxEigenvalue_one_sub [Nonempty I] {M : Matrix I I ℝ} (hM : M.IsSymm) :
    (Matrix.isSymm_one.sub hM).maxEigenvalue = 1 - hM.minEigenvalue := by
  have hsub := Matrix.isSymm_one.sub hM
  refine le_antisymm (hsub.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_) ?_
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_mul, one_mul]
    linarith [hM.minEigenvalue_mul_dotProduct_le c]
  · obtain ⟨v, hv1, hveig⟩ := hM.exists_unit_eigenvector_minEigenvalue
    have hhi := hsub.dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, hveig, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv1, mul_one, mul_one] at hhi

/-- Extremal-eigenvalue formula for `energyOpNorm A (1 - P⁻¹ * A)` on `[Nonempty I]`. -/
theorem energyOpNorm_one_sub_inv_mul_eq [Nonempty I] {A P : Matrix I I ℝ}
    (hA : A.PosDef) (hP : P.PosDef) :
    energyOpNorm A (1 - P⁻¹ * A) =
      max |1 - (posDef_symmPrecondMatrix hA hP).isHermitian.isSymm.minEigenvalue|
        |1 - (posDef_symmPrecondMatrix hA hP).isHermitian.isSymm.maxEigenvalue| := by
  have hconj : CFC.sqrt A * (1 - P⁻¹ * A) * (CFC.sqrt A)⁻¹ = 1 - symmPrecondMatrix A P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_det_sqrt_of_posDef hA), sqrt_mul_inv_mul_mul_inv_sqrt hA P]
  let hS := (posDef_symmPrecondMatrix hA hP).isHermitian.isSymm
  rw [energyOpNorm_def, hconj, l2_opNorm_eq_max_abs_eigenvalues (Matrix.isSymm_one.sub hS),
    minEigenvalue_one_sub hS, maxEigenvalue_one_sub hS, max_comm]

/-- Preconditioned condition number bound: if `energyOpNorm A (1 - P⁻¹ * A) ≤ δ < 1`, then
`precondCondNumber hA hP ≤ (1 + δ) / (1 - δ)`. -/
theorem precondCondNumber_le_of_energyOpNorm_le [Nonempty I] {A P : Matrix I I ℝ}
    (hA : A.PosDef) (hP : P.PosDef) {δ : ℝ}
    (hE : energyOpNorm A (1 - P⁻¹ * A) ≤ δ) (hδ : δ < 1) :
    precondCondNumber hA hP ≤ (1 + δ) / (1 - δ) := by
  rw [energyOpNorm_one_sub_inv_mul_eq hA hP] at hE
  have h1 := (le_max_left _ _).trans hE; have h2 := (le_max_right _ _).trans hE
  have hδ_nn := (abs_nonneg _).trans h1
  rw [precondCondNumber_def, Matrix.PosDef.spectralCond_def]
  exact div_le_div₀ (by linarith) (by linarith [(abs_le.mp h2).1]) (sub_pos.mpr hδ)
    (by linarith [(abs_le.mp h1).2])

/-- Optimal positive scaling converse: choosing `ω = 2 / (λ_min + λ_max) > 0` yields
`(ω⁻¹ • P).PosDef`, preserves `precondCondNumber`, and attains `(κ - 1) / (κ + 1) < 1`. -/
theorem exists_pos_scale_energyOpNorm_eq [Nonempty I] {A P : Matrix I I ℝ}
    (hA : A.PosDef) (hP : P.PosDef) :
    ∃ (ω : ℝ) (hPω : (ω⁻¹ • P).PosDef), 0 < ω ∧
      precondCondNumber hA hPω = precondCondNumber hA hP ∧
      energyOpNorm A (1 - (ω⁻¹ • P)⁻¹ * A) =
        (precondCondNumber hA hP - 1) / (precondCondNumber hA hP + 1) ∧
      energyOpNorm A (1 - (ω⁻¹ • P)⁻¹ * A) < 1 := by
  let hM := posDef_symmPrecondMatrix hA hP
  let hS := hM.isHermitian.isSymm
  let lmin := hS.minEigenvalue; let lmax := hS.maxEigenvalue
  have hlmin_pos : 0 < lmin := hM.isSymm_minEigenvalue_pos
  have hsum_pos : 0 < lmin + lmax := add_pos hlmin_pos hM.maxEigenvalue_pos
  let ω : ℝ := 2 / (lmin + lmax)
  have hω_pos : 0 < ω := div_pos zero_lt_two hsum_pos
  have hPω : (ω⁻¹ • P).PosDef := hP.smul (inv_pos.mpr hω_pos)
  have hinv_smul : (ω⁻¹ • P)⁻¹ = ω • P⁻¹ := Matrix.inv_eq_left_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hω_pos.ne', one_smul,
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)]
  have hsymm_smul : symmPrecondMatrix A (ω⁻¹ • P) = ω • symmPrecondMatrix A P := by
    rw [symmPrecondMatrix_def, hinv_smul, Matrix.mul_smul, Matrix.smul_mul, symmPrecondMatrix_def]
  have hcond_eq : precondCondNumber hA hPω = precondCondNumber hA hP := by
    rw [precondCondNumber_def, precondCondNumber_def,
      spectralCond_congr hsymm_smul (posDef_symmPrecondMatrix hA hPω) (hM.smul hω_pos),
      hM.spectralCond_smul hω_pos]
  have hmin_ω : (posDef_symmPrecondMatrix hA hPω).isHermitian.isSymm.minEigenvalue = ω * lmin :=
    (minEigenvalue_congr hsymm_smul _ (hS.smul ω)).trans (hS.minEigenvalue_smul hω_pos.le)
  have hmax_ω : (posDef_symmPrecondMatrix hA hPω).isHermitian.isSymm.maxEigenvalue = ω * lmax :=
    (maxEigenvalue_congr hsymm_smul _ (hS.smul ω)).trans (hS.maxEigenvalue_smul hω_pos.le)
  have hnorm_eq : energyOpNorm A (1 - (ω⁻¹ • P)⁻¹ * A) =
      (precondCondNumber hA hP - 1) / (precondCondNumber hA hP + 1) := by
    rw [energyOpNorm_one_sub_inv_mul_eq hA hPω, hmin_ω, hmax_ω, precondCondNumber_def,
      Matrix.PosDef.spectralCond_def]
    change max |1 - ω * lmin| |1 - ω * lmax| = (lmax / lmin - 1) / (lmax / lmin + 1)
    have h1 : 1 - ω * lmin = (lmax - lmin) / (lmin + lmax) := by
      simp only [ω]; field_simp [hsum_pos.ne']; ring
    have h2 : 1 - ω * lmax = -((lmax - lmin) / (lmin + lmax)) := by
      simp only [ω]; field_simp [hsum_pos.ne']; ring
    have hsum_ne : lmax + lmin ≠ 0 := by linarith
    rw [h1, h2, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hS.minEigenvalue_le_maxEigenvalue) hsum_pos.le),
      max_self]
    field_simp [hsum_pos.ne', hsum_ne, hlmin_pos.ne']; ring
  refine ⟨ω, hPω, hω_pos, hcond_eq, hnorm_eq, ?_⟩
  rw [hnorm_eq]
  have hκ_pos : 0 < precondCondNumber hA hP :=
    zero_lt_one.trans_le (posDef_symmPrecondMatrix hA hP).one_le_spectralCond
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Sharpened bound `κ(P⁻¹ A) ≤ 1 / (1 - δ)` when `λ_max(symmPrecondMatrix A P) ≤ 1` and
`energyOpNorm A (1 - P⁻¹ * A) ≤ δ < 1`. -/
theorem precondCondNumber_le_one_div_sub_of_maxEigenvalue_le_one [Nonempty I]
    {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (hmax : (posDef_symmPrecondMatrix hA hP).isHermitian.isSymm.maxEigenvalue ≤ 1)
    {δ : ℝ} (hE : energyOpNorm A (1 - P⁻¹ * A) ≤ δ) (hδ : δ < 1) :
    precondCondNumber hA hP ≤ 1 / (1 - δ) := by
  rw [energyOpNorm_one_sub_inv_mul_eq hA hP] at hE
  have h1 := (le_max_left _ _).trans hE
  rw [precondCondNumber_def, Matrix.PosDef.spectralCond_def]
  exact div_le_div₀ zero_le_one hmax (sub_pos.mpr hδ) (by linarith [(abs_le.mp h1).2])

/-- Sharpened bound `κ(P⁻¹ A) ≤ 1 / (1 - δ)` when `P⁻¹ * A` is nonexpansive in `energyQuad A` and
`energyOpNorm A (1 - P⁻¹ * A) ≤ δ < 1`. -/
theorem precondCondNumber_le_one_div_sub_of_energyQuad_le [Nonempty I]
    {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (hquad : ∀ x : I → ℝ, Matrix.energyQuad A ((P⁻¹ * A) *ᵥ x) ≤ Matrix.energyQuad A x)
    {δ : ℝ} (hE : energyOpNorm A (1 - P⁻¹ * A) ≤ δ) (hδ : δ < 1) :
    precondCondNumber hA hP ≤ 1 / (1 - δ) := by
  refine precondCondNumber_le_one_div_sub_of_maxEigenvalue_le_one hA hP ?_ hE hδ
  have hnorm_le : energyOpNorm A (P⁻¹ * A) ≤ 1 :=
    (energyOpNorm_le_iff_forall_energyQuad hA zero_le_one).mpr fun x ↦ by
      simpa only [one_pow, one_mul] using hquad x
  let hM := posDef_symmPrecondMatrix hA hP; let hS := hM.isHermitian.isSymm
  rwa [energyOpNorm_def, sqrt_mul_inv_mul_mul_inv_sqrt hA P, l2_opNorm_eq_max_abs_eigenvalues hS,
    abs_of_pos hM.isSymm_minEigenvalue_pos, abs_of_pos hM.maxEigenvalue_pos,
    max_eq_right hS.minEigenvalue_le_maxEigenvalue] at hnorm_le

end PrecondConditioning

end Papers.arxiv_2606_04864
