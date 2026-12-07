module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinye Chen, "Automated Numerical Stability Analysis of Deep Learning Operators",
arXiv:2607.25494 (v1, 2026-11-03), https://arxiv.org/abs/2607.25494.
Original paper copyright (c) 2026 Xinye Chen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25494.ClassicalArithmetic
public import PaperLib.Analysis.Matrix.HilbertCholesky
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Linear Algebra Conditioning and Polynomial Stability Controls

Formalization of structural matrix-conditioning controls and Rump polynomial cancellation
benchmarks from Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*
(`arXiv:2607.25494v4`), proved under standard Lean axioms:
1. **Orthogonal `2 × 2` rotation (`rotMatrix θ`)**: orthogonal group membership, unit determinant,
   `‖rotMatrix θ‖ = 1`, `κ₂(Q(θ)) = 1`, Euclidean isometry, `relConditionMeasure = 1`, `θ = π / 4`.
2. **`12 × 12` Hilbert linear system (`hilbert12`)**: positive definiteness, invertibility,
   diagonal ratio `23`, unique solution `onesVec12` (`x_6 = 1`), and `3 · 10^{14} < κ₂(H_{12})`.
3. **`8 × 8` clustered Vandermonde system (`clusteredVandermonde`)**: strict monotonicity and
   injectivity of `clusteredNodes`, nonsingularity, unique solution `vandermondeCoeff8` (`c_4 = 5`),
   and `10^{16} < κ₂(V)`.
4. **Rump polynomial (`rumpPoly x y = 9 x^4 - y^4 + 2 y^2`)**: exact values `1` at `(10864, 18817)`
   and `65 / 81` at `(1 / 3, 2 / 3)`, cancellation contrast, binary32/binary64 collapse at
   `(10864, 18817)`, and verified accuracy at `(1 / 3, 2 / 3)`.

## Main declarations

- `Papers.arxiv_2607_25494.rotMatrix`, `rotMatrix_mem_unitaryGroup`, `rotMatrix_l2_opNorm`,
  `rotMatrix_l2CondNumber`, `relConditionMeasure_rotMatrix`, `rotMatrix_pi_div_four_witness`.
- `Papers.arxiv_2607_25494.hilbert12`, `onesVec12`, `hilbertRhs12`, `hilbert12_posDef`,
  `hilbert12_isUnit`, `hilbert12_diag_ratio`, `hilbert12_existsUnique_sol`,
  `hilbert12_l2CondNumber_gt`.
- `Papers.arxiv_2607_25494.clusteredNodes`, `clusteredVandermonde`, `vandermondeCoeff8`,
  `vandermondeRhs8`, `clusteredNodes_injective`, `clusteredVandermonde_isUnit`,
  `clusteredVandermonde_existsUnique_sol`, `clusteredVandermonde_l2CondNumber_gt`.
- `Papers.arxiv_2607_25494.rumpPoly`, `rumpPoly_bad_eq`, `rumpPoly_benign_eq`,
  `rumpPoly_cancellationRatio_contrast`, `rumpPoly_bad_fp32_collapse`,
  `rumpPoly_bad_fp64_collapse`, `rumpPoly_benign_accurate`.

## Source correspondence (`main.tex`, `arXiv:2607.25494v4`)

- Section 4.2 (`\label{eq:control-orthogonal}`–`\label{eq:control-rump}`): `rotMatrix*`,
  `hilbert12*`, `clusteredVandermonde*`,
  `rumpPoly*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25494

open NumericalAnalysis FloatingPoint
open scoped Matrix

/-! ### Orthogonal Rotation Matrix `Q(θ)` -/

section ControlOrthogonal

/-- Two-dimensional orthogonal rotation matrix `Q(θ)`. -/
noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl

@[simp, grind =] theorem rotMatrix_apply (θ : ℝ) (i j : Fin 2) :
    rotMatrix θ i j = ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] i j := by rfl

@[simp, grind =] theorem rotMatrix_zero : rotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `rotMatrix θ * (rotMatrix θ)ᵀ = 1` for every `θ : ℝ`. -/
theorem rotMatrix_mul_transpose (θ : ℝ) : rotMatrix θ * (rotMatrix θ)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- `(rotMatrix θ)ᵀ * rotMatrix θ = 1` for every `θ : ℝ`. -/
theorem rotMatrix_transpose_mul (θ : ℝ) : (rotMatrix θ)ᵀ * rotMatrix θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- Every rotation matrix `rotMatrix θ` belongs to `Matrix.unitaryGroup (Fin 2) ℝ`. -/
theorem rotMatrix_mem_unitaryGroup (θ : ℝ) : rotMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    rotMatrix_mul_transpose θ

/-- Every rotation matrix `rotMatrix θ` has determinant `1`. -/
theorem rotMatrix_det (θ : ℝ) : (rotMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]; simp only [rotMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Every rotation matrix `rotMatrix θ` is a unit in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem rotMatrix_isUnit (θ : ℝ) : IsUnit (rotMatrix θ) := by
  exact (rotMatrix θ).isUnit_iff_isUnit_det.mpr (by rw [rotMatrix_det]; exact isUnit_one)

section L2Norms
open scoped Matrix.Norms.L2Operator

/-- Spectral norm `‖rotMatrix θ‖ = 1` for every `θ : ℝ`. -/
theorem rotMatrix_l2_opNorm (θ : ℝ) : ‖rotMatrix θ‖ = 1 := by
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  have hsq : ‖rotMatrix θ‖ * ‖rotMatrix θ‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      rotMatrix_transpose_mul, h1]
  nlinarith [norm_nonneg (rotMatrix θ)]

/-- Euclidean spectral condition number `(rotMatrix θ).l2CondNumber = 1`. -/
theorem rotMatrix_l2CondNumber (θ : ℝ) : (rotMatrix θ).l2CondNumber = 1 := by
  exact Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (rotMatrix_mem_unitaryGroup θ)

/-- Exact Euclidean isometry: `‖(rotMatrix θ).toEuclideanLin x‖ = ‖x‖`. -/
theorem rotMatrix_toEuclideanLin_norm (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(rotMatrix θ).toEuclideanLin x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]; congr 1
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_toLp,
    Real.norm_eq_abs, sq_abs, rotMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Local relative condition measure of `rotMatrix θ` equals `1` for every `x ≠ 0`. -/
theorem relConditionMeasure_rotMatrix (θ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    relConditionMeasure ((rotMatrix θ).toEuclideanLin) x = 1 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (rotMatrix θ)
  have hL_norm : ‖L‖ = 1 := by rw [← Matrix.l2_opNorm_def (rotMatrix θ), rotMatrix_l2_opNorm]
  rw [show (⇑(rotMatrix θ).toEuclideanLin) = ⇑L from rfl, relConditionMeasure_continuousLinearMap,
    hL_norm, show L x = (rotMatrix θ).toEuclideanLin x from rfl, rotMatrix_toEuclideanLin_norm,
    mul_one, div_self (norm_ne_zero_iff.mpr hx)]

end L2Norms

/-- **Orthogonal rotation specialization at `θ = π / 4`**: exact entries `√2 / 2`, determinant `1`,
`\kappa_2(Q(\pi/4)) = 1`, and `relConditionMeasure = 1` at `(1, 0) ≠ 0`. -/
theorem rotMatrix_pi_div_four_witness :
    let Q := rotMatrix (Real.pi / 4); let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    Q = Matrix.of ![![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)],
        ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]] ∧
      Q.det = 1 ∧ Q.l2CondNumber = 1 ∧ x₀ ≠ 0 ∧ relConditionMeasure Q.toEuclideanLin x₀ = 1 := by
  intro Q x₀
  have hQ : Q = Matrix.of ![![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)],
      ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, rotMatrix_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0; simp [x₀] at h00
  exact ⟨hQ, rotMatrix_det (Real.pi / 4), rotMatrix_l2CondNumber (Real.pi / 4), hx₀,
    relConditionMeasure_rotMatrix (Real.pi / 4) hx₀⟩

end ControlOrthogonal

/-! ### `12 × 12` Hilbert Linear System -/

section ControlHilbert

private lemma injective_toEuclideanLin_of_det_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : IsUnit A.det) : Function.Injective A.toEuclideanLin := fun x y hxy ↦ by
  apply WithLp.ofLp_injective 2
  have hmul : A *ᵥ x.ofLp = A *ᵥ y.ofLp := congr_arg WithLp.ofLp hxy
  calc x.ofLp = A⁻¹ *ᵥ (A *ᵥ x.ofLp) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ y.ofLp) := by rw [hmul]
    _ = y.ofLp := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- The `12 × 12` real Hilbert matrix `H_{ij} = 1 / (i + j + 1)`. -/
noncomputable def hilbert12 : Matrix (Fin 12) (Fin 12) ℝ := Matrix.hilbertMatrix ℝ 12
theorem hilbert12_def : hilbert12 = Matrix.hilbertMatrix ℝ 12 := by rfl
@[simp, grind =] theorem hilbert12_apply (i j : Fin 12) :
    hilbert12 i j = ((i : ℝ) + (j : ℝ) + 1)⁻¹ := by rw [hilbert12_def, Matrix.hilbertMatrix_apply]

/-- The all-ones vector `1 ∈ EuclideanSpace ℝ (Fin 12)`. -/
noncomputable def onesVec12 : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 (fun _ ↦ 1)
theorem onesVec12_def : onesVec12 = WithLp.toLp 2 (fun _ ↦ 1) := by rfl
@[simp, grind =] theorem onesVec12_apply (i : Fin 12) : onesVec12.ofLp i = 1 := by rfl

/-- Right-hand side `b = H 1` for the `12 × 12` Hilbert linear system. -/
noncomputable def hilbertRhs12 : EuclideanSpace ℝ (Fin 12) := hilbert12.toEuclideanLin onesVec12
theorem hilbertRhs12_def : hilbertRhs12 = hilbert12.toEuclideanLin onesVec12 := by rfl
@[simp, grind =] theorem hilbertRhs12_apply (i : Fin 12) :
    hilbertRhs12.ofLp i = ∑ j : Fin 12, ((i : ℝ) + (j : ℝ) + 1)⁻¹ := by
  simp [hilbertRhs12_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Positive definiteness of `hilbert12`. -/
theorem hilbert12_posDef : hilbert12.PosDef := by
  rw [hilbert12_def]; exact Matrix.posDef_hilbertMatrix 12

/-- Positive definiteness and strict determinant positivity of `hilbert12`. -/
theorem hilbert12_posDef_and_det_pos : hilbert12.PosDef ∧ 0 < hilbert12.det := by
  refine ⟨hilbert12_posDef, ?_⟩
  rw [hilbert12_def]; exact Matrix.hilbertMatrix_det_pos 12

/-- Invertibility of `hilbert12`. -/
theorem hilbert12_isUnit : IsUnit hilbert12 := by
  exact hilbert12.isUnit_iff_isUnit_det.mpr hilbert12_posDef_and_det_pos.2.ne'.isUnit

/-- Diagonal ratio `(H_12)_{0,0} / (H_12)_{11,11} = 23`. -/
theorem hilbert12_diag_ratio : hilbert12 0 0 / hilbert12 11 11 = 23 := by
  simpa [hilbert12_def] using (Matrix.hilbertMatrix_diag_ratio (n := 12) (by decide)).trans
    (by norm_num)

/-- **Unique exact solution of `H_12 x = H_12 1`**: `onesVec12` is the unique solution with
`x.ofLp 6 = 1`. -/
theorem hilbert12_existsUnique_sol :
    (∃! x : EuclideanSpace ℝ (Fin 12), hilbert12.toEuclideanLin x = hilbertRhs12) ∧
      ∀ x : EuclideanSpace ℝ (Fin 12),
        hilbert12.toEuclideanLin x = hilbertRhs12 → x = onesVec12 ∧ x.ofLp 6 = 1 := by
  have hinj := injective_toEuclideanLin_of_det_isUnit hilbert12_posDef_and_det_pos.2.ne'.isUnit
  have hsol : hilbert12.toEuclideanLin onesVec12 = hilbertRhs12 := hilbertRhs12_def.symm
  refine ⟨⟨onesVec12, hsol, fun y hy ↦ hinj (hy.trans hsol.symm)⟩, fun x hx ↦ ?_⟩
  have hxeq : x = onesVec12 := hinj (hx.trans hsol.symm)
  exact ⟨hxeq, by rw [hxeq, onesVec12_apply]⟩

section HilbertConditioning
open scoped Matrix.Norms.L2Operator

private lemma mul_div_le_l2CondNumber {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hAv : A.toEuclideanLin v ≠ 0) :
    (‖A.toEuclideanLin u‖ / ‖u‖) * (‖v‖ / ‖A.toEuclideanLin v‖) ≤ A.l2CondNumber := by
  have hAu_le : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := A.l2_opNorm_mulVec u
  have hv_eq : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
    apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.one_mulVec]
  have hv_le : ‖v‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ := by
    conv_lhs => rw [← hv_eq]
    exact A⁻¹.l2_opNorm_mulVec (A.toEuclideanLin v)
  rw [A.l2CondNumber_def]
  exact mul_le_mul ((div_le_iff₀ (norm_pos_iff.mpr hu)).mpr hAu_le)
    ((div_le_iff₀ (norm_pos_iff.mpr hAv)).mpr hv_le) (by positivity) (norm_nonneg _)

/-- **Extreme ill-conditioning of `hilbert12`**: `(3 * 10^{14} : ℝ) < hilbert12.l2CondNumber`
(exceeding `(FloatingPoint.unitRoundoff 24)⁻¹`), via the degree-11 shifted Legendre vector. -/
theorem hilbert12_l2CondNumber_gt :
    (3 * (10 : ℝ) ^ 14 : ℝ) < hilbert12.l2CondNumber ∧
      (FloatingPoint.unitRoundoff 24)⁻¹ < hilbert12.l2CondNumber := by
  let vℚ : Fin 12 → ℚ := ![-1, 132, -4290, 60060, -450450, 2018016,
    -5717712, 10501920, -12471030, 9237800, -3879876, 705432]
  let v : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 (fun j ↦ (vℚ j : ℝ))
  let u : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hHv_rat : ∀ i : Fin 12, (∑ j : Fin 12, ((i : ℚ) + (j : ℚ) + 1)⁻¹ * vℚ j) =
      if i = 11 then (1 / 16224936 : ℚ) else 0 := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_succ, vℚ] <;> norm_num
  have hHv : ∀ i : Fin 12, (hilbert12.toEuclideanLin v).ofLp i =
      if i = 11 then (1 / 16224936 : ℝ) else 0 := fun i ↦ by
    have hq := congr_arg ((↑) : ℚ → ℝ) (hHv_rat i); push_cast at hq
    rw [apply_ite ((↑) : ℚ → ℝ)] at hq; push_cast at hq
    simpa [hilbert12_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, v] using hq
  have hHv_norm : ‖hilbert12.toEuclideanLin v‖ = (1 / 16224936 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 12, ‖(hilbert12.toEuclideanLin v).ofLp i‖ ^ 2 =
        (1 / 16224936 : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single (11 : Fin 12)]
      · simp [hHv 11]
      · intro i _ hi; simp [hHv i, hi]
      · simp
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hv_norm_gt : (20091691 : ℝ) < ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    exact Real.lt_sqrt_of_sq_lt (by
      simp only [v, Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.isValue, vℚ]; norm_num)
  have hu_norm : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u, Fin.sum_univ_succ]
  have hHu_ge : 1 ≤ ‖hilbert12.toEuclideanLin u‖ := by
    have h0 : (hilbert12.toEuclideanLin u).ofLp 0 = 1 := by
      simp [u, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hle := PiLp.norm_apply_le (hilbert12.toEuclideanLin u) 0; rwa [h0, norm_one] at hle
  have hcond_le := mul_div_le_l2CondNumber hilbert12_isUnit
    (norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num))
    (norm_ne_zero_iff.mp (by rw [hHv_norm]; norm_num))
  have hlower : (3 * (10 : ℝ) ^ 14 : ℝ) <
      (‖hilbert12.toEuclideanLin u‖ / ‖u‖) * (‖v‖ / ‖hilbert12.toEuclideanLin v‖) := by
    rw [hu_norm, div_one, hHv_norm]
    exact lt_of_lt_of_le (by norm_num : (3 * (10 : ℝ) ^ 14 : ℝ) < 1 * ((20091691 : ℝ) /
      (1 / 16224936 : ℝ))) (mul_le_mul hHu_ge (div_le_div_of_nonneg_right hv_norm_gt.le
        (by norm_num)) (by norm_num) (by linarith))
  have hgt := lt_of_lt_of_le hlower hcond_le
  exact ⟨hgt, (by rw [FloatingPoint.unitRoundoff_def]; norm_num :
    (FloatingPoint.unitRoundoff 24)⁻¹ < (3 * (10 : ℝ) ^ 14 : ℝ)).trans hgt⟩

end HilbertConditioning

end ControlHilbert

/-! ### `8 × 8` Clustered Vandermonde System -/

section ControlVandermonde

/-- Tightly clustered interpolation nodes `t_i = 0.99 + 0.02 i / 7` for `i : Fin 8`. -/
noncomputable def clusteredNodes : Fin 8 → ℝ := fun i ↦ (0.99 : ℝ) + (0.02 : ℝ) * (i : ℝ) / 7
theorem clusteredNodes_def :
    clusteredNodes = fun i : Fin 8 ↦ (0.99 : ℝ) + (0.02 : ℝ) * (i : ℝ) / 7 := by rfl
@[simp, grind =] theorem clusteredNodes_apply (i : Fin 8) :
    clusteredNodes i = (99 : ℝ) / 100 + (2 : ℝ) * (i : ℝ) / 700 := by
  change (0.99 : ℝ) + (0.02 : ℝ) * (i : ℝ) / 7 = _; norm_num; ring

/-- The `8 × 8` Vandermonde matrix on `clusteredNodes`. -/
noncomputable def clusteredVandermonde : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.vandermonde clusteredNodes
theorem clusteredVandermonde_def :
    clusteredVandermonde = Matrix.vandermonde clusteredNodes := by rfl
@[simp, grind =] theorem clusteredVandermonde_apply (i j : Fin 8) :
    clusteredVandermonde i j = clusteredNodes i ^ (j : ℕ) := by
  rw [clusteredVandermonde_def, Matrix.vandermonde_apply]

/-- Exact coefficient vector `c = (1, 2, ..., 8)ᵀ` (`i ↦ i + 1` in 0-based `Fin 8`). -/
noncomputable def vandermondeCoeff8 : Fin 8 → ℝ := fun i ↦ (i : ℝ) + 1
theorem vandermondeCoeff8_def : vandermondeCoeff8 = fun i : Fin 8 ↦ (i : ℝ) + 1 := by rfl
@[simp, grind =] theorem vandermondeCoeff8_apply (i : Fin 8) :
    vandermondeCoeff8 i = (i : ℝ) + 1 := by rfl

/-- Right-hand side `b = V c` for the clustered Vandermonde linear system. -/
noncomputable def vandermondeRhs8 : EuclideanSpace ℝ (Fin 8) :=
  clusteredVandermonde.toEuclideanLin (WithLp.toLp 2 vandermondeCoeff8)
theorem vandermondeRhs8_def :
    vandermondeRhs8 = clusteredVandermonde.toEuclideanLin (WithLp.toLp 2 vandermondeCoeff8) := by
  rfl
@[simp, grind =] theorem vandermondeRhs8_apply (i : Fin 8) :
    vandermondeRhs8.ofLp i = (clusteredVandermonde *ᵥ vandermondeCoeff8) i := by rfl

/-- `clusteredNodes` is strictly monotone, hence injective. -/
theorem clusteredNodes_strictMono : StrictMono clusteredNodes := fun i j hij ↦ by
  rw [clusteredNodes_apply, clusteredNodes_apply]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith

/-- Injectivity of `clusteredNodes`. -/
theorem clusteredNodes_injective : Function.Injective clusteredNodes := by
  exact clusteredNodes_strictMono.injective

/-- Closed-form product formula for `clusteredVandermonde.det` via `Matrix.det_vandermonde`. -/
theorem clusteredVandermonde_det_eq :
    clusteredVandermonde.det =
      ∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (clusteredNodes j - clusteredNodes i) := by
  rw [clusteredVandermonde_def, Matrix.det_vandermonde]

/-- Product formula and strict positivity of `clusteredVandermonde.det`. -/
theorem clusteredVandermonde_det_eq_and_pos :
    clusteredVandermonde.det =
        ∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (clusteredNodes j - clusteredNodes i) ∧
      0 < clusteredVandermonde.det := by
  refine ⟨clusteredVandermonde_det_eq, ?_⟩
  rw [clusteredVandermonde_det_eq]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr (clusteredNodes_strictMono (Finset.mem_Ioi.mp hj))

/-- `clusteredVandermonde.det ≠ 0` via `Matrix.det_vandermonde_ne_zero_iff`. -/
theorem clusteredVandermonde_det_ne_zero : clusteredVandermonde.det ≠ 0 := by
  rw [clusteredVandermonde_def, Matrix.det_vandermonde_ne_zero_iff]; exact clusteredNodes_injective

/-- `clusteredVandermonde` is invertible. -/
theorem clusteredVandermonde_isUnit : IsUnit clusteredVandermonde := by
  exact clusteredVandermonde.isUnit_iff_isUnit_det.mpr clusteredVandermonde_det_ne_zero.isUnit

/-- **Unique exact solution of `V x = V c`**: `WithLp.toLp 2 vandermondeCoeff8` is the unique
solution with `x.ofLp 4 = 5`. -/
theorem clusteredVandermonde_existsUnique_sol :
    (∃! x : EuclideanSpace ℝ (Fin 8), clusteredVandermonde.toEuclideanLin x = vandermondeRhs8) ∧
      ∀ x : EuclideanSpace ℝ (Fin 8), clusteredVandermonde.toEuclideanLin x = vandermondeRhs8 →
        x = WithLp.toLp 2 vandermondeCoeff8 ∧ x.ofLp 4 = 5 := by
  have hinj := injective_toEuclideanLin_of_det_isUnit clusteredVandermonde_det_ne_zero.isUnit
  have hsol : clusteredVandermonde.toEuclideanLin (WithLp.toLp 2 vandermondeCoeff8) =
      vandermondeRhs8 := vandermondeRhs8_def.symm
  refine ⟨⟨WithLp.toLp 2 vandermondeCoeff8, hsol, fun y hy ↦ hinj (hy.trans hsol.symm)⟩,
    fun x hx ↦ ?_⟩
  have hxeq : x = WithLp.toLp 2 vandermondeCoeff8 := hinj (hx.trans hsol.symm)
  refine ⟨hxeq, ?_⟩; rw [hxeq]; simp [vandermondeCoeff8_apply]; norm_num

section VandermondeConditioning
open scoped Matrix.Norms.L2Operator

/-- **Extreme ill-conditioning of `clusteredVandermonde`**:
`(10 : ℝ) ^ 16 < clusteredVandermonde.l2CondNumber` (and hence
`(FloatingPoint.unitRoundoff 53)⁻¹ < clusteredVandermonde.l2CondNumber`). -/
theorem clusteredVandermonde_l2CondNumber_gt :
    (10 : ℝ) ^ 16 < clusteredVandermonde.l2CondNumber ∧
      (FloatingPoint.unitRoundoff 53)⁻¹ < clusteredVandermonde.l2CondNumber := by
  let u : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun _ ↦ 1)
  let v : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 (fun j : Fin 8 ↦ (Nat.choose 7 j.1 : ℝ) * (-1 : ℝ) ^ (7 - j.1))
  have hnodes_bounds : ∀ i : Fin 8, (0.99 : ℝ) ≤ clusteredNodes i ∧
      clusteredNodes i ≤ (1.01 : ℝ) ∧ |clusteredNodes i - 1| ≤ (1 / 100 : ℝ) := fun i ↦ by
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hi7 : (i : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    rw [clusteredNodes_apply]
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hVu_row : ∀ i : Fin 8, (7.4 : ℝ) ≤ (clusteredVandermonde.toEuclideanLin u).ofLp i :=
    fun i ↦ by
      have hsum : (∑ _j : Fin 8, (0.99 : ℝ) ^ 7) ≤
          ∑ j : Fin 8, clusteredVandermonde i j * u.ofLp j :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [clusteredVandermonde_apply, show u.ofLp j = 1 from rfl, mul_one]
          exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.le_of_lt_succ j.isLt)) (pow_le_pow_left₀ (by norm_num) (hnodes_bounds i).1 j.1)
      exact (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num :
        (7.4 : ℝ) ≤ ∑ _j : Fin 8, (0.99 : ℝ) ^ 7).trans hsum
  have hVu_norm : (7.4 : ℝ) * Real.sqrt 8 ≤ ‖clusteredVandermonde.toEuclideanLin u‖ := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∀ i : Fin 8, (7.4 : ℝ) ^ 2 ≤
        ‖(clusteredVandermonde.toEuclideanLin u).ofLp i‖ ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]; exact pow_le_pow_left₀ (by norm_num) (hVu_row i) 2
    have hsum8 : (8 : ℝ) * (7.4 : ℝ) ^ 2 ≤
        ∑ i : Fin 8, ‖(clusteredVandermonde.toEuclideanLin u).ofLp i‖ ^ 2 := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsq i
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (7.4 : ℝ) * Real.sqrt 8)]
    exact Real.sqrt_le_sqrt (le_trans (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) hsum8)
  have hu_norm : ‖u‖ = Real.sqrt 8 := by rw [EuclideanSpace.norm_eq]; simp [u]
  have hVv_row : ∀ i : Fin 8,
      (clusteredVandermonde.toEuclideanLin v).ofLp i = (clusteredNodes i - 1) ^ 7 := fun i ↦ by
    change ∑ j : Fin 8, clusteredVandermonde i j * v.ofLp j = _
    simp_rw [clusteredVandermonde_apply, show ∀ j : Fin 8, v.ofLp j =
      (Nat.choose 7 j.1 : ℝ) * (-1 : ℝ) ^ (7 - j.1) from fun _ ↦ rfl]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ clusteredNodes i ^ j *
      ((Nat.choose 7 j : ℝ) * (-1 : ℝ) ^ (7 - j))) 8, sub_eq_add_neg (clusteredNodes i) 1,
      add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hVv_norm_pos : 0 < ‖clusteredVandermonde.toEuclideanLin v‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hrow0 := congr_fun (congr_arg WithLp.ofLp h0) 0
    rw [WithLp.ofLp_zero, Pi.zero_apply, hVv_row 0, clusteredNodes_apply] at hrow0
    norm_num at hrow0
  have hVv_norm_le : ‖clusteredVandermonde.toEuclideanLin v‖ ≤
      Real.sqrt 8 * (10 : ℝ) ^ (-14 : ℤ) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 8, ‖(clusteredVandermonde.toEuclideanLin v).ofLp i‖ ^ 2 ≤
        (Real.sqrt 8 * (10 : ℝ) ^ (-14 : ℤ)) ^ 2 := by
      have hsq : ∀ i : Fin 8, ‖(clusteredVandermonde.toEuclideanLin v).ofLp i‖ ^ 2 ≤
          ((10 : ℝ) ^ (-14 : ℤ)) ^ 2 := fun i ↦ by
        rw [hVv_row i, Real.norm_eq_abs, abs_pow, ← pow_mul]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hnodes_bounds i).2.2 14).trans_eq (by norm_num)
      calc ∑ i : Fin 8, ‖(clusteredVandermonde.toEuclideanLin v).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin 8, ((10 : ℝ) ^ (-14 : ℤ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq i
        _ = (Real.sqrt 8 * (10 : ℝ) ^ (-14 : ℤ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
              Real.sq_sqrt (by norm_num)]
            ring
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have hv_norm : ‖v‖ = Real.sqrt 3432 := by
    rw [EuclideanSpace.norm_eq, show ∑ j : Fin 8, ‖v.ofLp j‖ ^ 2 = 3432 by
      simp only [v, Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.isValue]
      norm_num [Nat.choose]]
  have hcond_le := mul_div_le_l2CondNumber clusteredVandermonde_isUnit
    (norm_ne_zero_iff.mp (by rw [hu_norm]; positivity)) (norm_ne_zero_iff.mp hVv_norm_pos.ne')
  have h1 : (7.4 : ℝ) ≤ ‖clusteredVandermonde.toEuclideanLin u‖ / ‖u‖ := by
    rw [hu_norm, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; exact hVu_norm
  have h2 : Real.sqrt 3432 / (Real.sqrt 8 * (10 : ℝ) ^ (-14 : ℤ)) ≤
      ‖v‖ / ‖clusteredVandermonde.toEuclideanLin v‖ := by
    rw [hv_norm]; exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hVv_norm_pos hVv_norm_le
  have hnum : (10 : ℝ) ^ 16 <
      (7.4 : ℝ) * (Real.sqrt 3432 / (Real.sqrt 8 * (10 : ℝ) ^ (-14 : ℤ))) := by
    have h429 : (20.7 : ℝ) < Real.sqrt 3432 / Real.sqrt 8 := by
      rw [← Real.sqrt_div (by norm_num), show (3432 : ℝ) / 8 = 429 by norm_num]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [show (7.4 : ℝ) * (Real.sqrt 3432 / (Real.sqrt 8 * (10 : ℝ) ^ (-14 : ℤ))) =
      (7.4 : ℝ) * (Real.sqrt 3432 / Real.sqrt 8) * (10 : ℝ) ^ 14 by
      rw [div_mul_eq_div_div, zpow_neg, div_inv_eq_mul, ← mul_assoc]; norm_num]
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 14 by positivity]
  have hgt : (10 : ℝ) ^ 16 < clusteredVandermonde.l2CondNumber := lt_of_lt_of_le hnum
    ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans hcond_le)
  exact ⟨hgt, (by rw [FloatingPoint.unitRoundoff_def]; norm_num :
    (FloatingPoint.unitRoundoff 53)⁻¹ < (10 : ℝ) ^ 16).trans hgt⟩

end VandermondeConditioning

end ControlVandermonde

/-! ### Rump Polynomial `P(x, y) = 9 x^4 - y^4 + 2 y^2` -/

section ControlRump

private lemma rnBinade_eq_mul_of_bounds_la {p : ℕ} {e m : ℤ} {x : ℝ}
    (hlo : (2 : ℝ) ^ e ≤ x) (hhi : x < (2 : ℝ) ^ (e + 1))
    (hmlo : (m : ℝ) - 1 / 2 < x / (2 : ℝ) ^ (e + 1 - (p : ℤ)))
    (hmhi : x / (2 : ℝ) ^ (e + 1 - (p : ℤ)) < (m : ℝ) + 1 / 2) :
    FloatingPoint.rnBinade p x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hexp : FloatingPoint.binadeExponent x = e := by
    rw [FloatingPoint.binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]; exact ⟨hlo, hhi⟩
  have hulp : FloatingPoint.binadeUlp p x = (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
    rw [FloatingPoint.binadeUlp_of_ne_zero p hx_pos.ne', hexp]
  rw [FloatingPoint.rnBinade_of_ne_zero p hx_pos.ne', hulp,
    FloatingPoint.roundEven_eq_of_abs_sub_lt_half (n := m)
      (abs_lt.mpr ⟨by linarith, by linarith⟩)]

private lemma rnBinade_sub_abs_le_unitRoundoff_mul_la (p : ℕ) (z : ℝ) :
    |FloatingPoint.rnBinade p z - z| ≤ FloatingPoint.unitRoundoff p * |z| := by
  exact (FloatingPoint.abs_rnBinade_sub_le_half_ulp p z).trans
    (FloatingPoint.half_binadeUlp_le_unitRoundoff_mul_abs p z)

private lemma rnBinade_53_eq_self_of_witness_la {x : ℝ} (e m : ℤ) (hm1 : (2 : ℤ) ^ 52 ≤ m)
    (hm2 : m < (2 : ℤ) ^ 53) (hx : x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - 53)) :
    FloatingPoint.rnBinade 53 x = x := by
  apply FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega)
  rw [FloatingPoint.isBinaryFloat_iff]; exact Or.inr ⟨e, m, by omega, by omega, hx⟩

/-- Rump's polynomial `P(x, y) = 9 x^4 - y^4 + 2 y^2`. -/
def rumpPoly (x y : ℝ) : ℝ := 9 * x ^ 4 - y ^ 4 + 2 * y ^ 2
theorem rumpPoly_def (x y : ℝ) : rumpPoly x y = 9 * x ^ 4 - y ^ 4 + 2 * y ^ 2 := by rfl
@[simp, grind =] theorem rumpPoly_zero_right (x : ℝ) : rumpPoly x 0 = 9 * x ^ 4 := by
  simp [rumpPoly_def]

/-- Exact value of Rump's polynomial at `(10864, 18817)`. -/
theorem rumpPoly_bad_eq : rumpPoly 10864 18817 = 1 := by rw [rumpPoly_def]; norm_num

/-- Exact value of Rump's polynomial at `(1 / 3, 2 / 3)`. -/
theorem rumpPoly_benign_eq : rumpPoly (1 / 3) (2 / 3) = 65 / 81 := by rw [rumpPoly_def]; norm_num

/-- Cancellation ratio contrast between `(10864, 18817)` and `(1 / 3, 2 / 3)`. -/
theorem rumpPoly_cancellationRatio_contrast :
    cancellationRatio (9 * (10864 : ℝ) ^ 4) ((18817 : ℝ) ^ 4) < (10 : ℝ) ^ (-8 : ℤ) ∧
      cancellationRatio (9 * (10864 : ℝ) ^ 4 + 2 * (18817 : ℝ) ^ 2) ((18817 : ℝ) ^ 4) <
        (10 : ℝ) ^ (-17 : ℤ) ∧
      (1 / 2 : ℝ) <
        cancellationRatio (9 * (1 / 3 : ℝ) ^ 4 + 2 * (2 / 3 : ℝ) ^ 2) ((2 / 3 : ℝ) ^ 4) ∧
      (3 / 4 : ℝ) <
        cancellationRatio (9 * (1 / 3 : ℝ) ^ 4 - (2 / 3 : ℝ) ^ 4)
          (-(2 * (2 / 3 : ℝ) ^ 2)) := by
  rw [cancellationRatio_def, cancellationRatio_def, cancellationRatio_def, cancellationRatio_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Single-precision collapse of Rump's polynomial at `(10864, 18817)`**: in IEEE-754 binary32
(`p = 24`), `9 * 10864^4`, `18817^4`, and `9 * 10864^4 + 2 * 18817^2` all round to the same float.
-/
theorem rumpPoly_bad_fp32_collapse :
    let x : ℝ := 10864; let y : ℝ := 18817
    FloatingPoint.rnBinade 24 (9 * x ^ 4) = FloatingPoint.rnBinade 24 (y ^ 4) ∧
      FloatingPoint.rnBinade 24 (9 * x ^ 4 + 2 * y ^ 2) = FloatingPoint.rnBinade 24 (y ^ 4) ∧
      FloatingPoint.rnBinade 24 (9 * x ^ 4 + 2 * y ^ 2) - FloatingPoint.rnBinade 24 (y ^ 4) = 0 ∧
      (7 : ℝ) * (10 : ℝ) ^ 8 < (FloatingPoint.rnBinade 24 (9 * x ^ 4) -
        FloatingPoint.rnBinade 24 (y ^ 4)) + FloatingPoint.rnBinade 24 (2 * y ^ 2) := by
  intro x y
  have hrn_x4 : FloatingPoint.rnBinade 24 (9 * x ^ 4) = (14595255 : ℝ) * (2 : ℝ) ^ (33 : ℤ) :=
    rnBinade_eq_mul_of_bounds_la (p := 24) (e := 56) (m := 14595255) (by dsimp only [x]; norm_num)
      (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num)
  have hrn_y4 : FloatingPoint.rnBinade 24 (y ^ 4) = (14595255 : ℝ) * (2 : ℝ) ^ (33 : ℤ) :=
    rnBinade_eq_mul_of_bounds_la (p := 24) (e := 56) (m := 14595255) (by dsimp only [y]; norm_num)
      (by dsimp only [y]; norm_num) (by dsimp only [y]; norm_num) (by dsimp only [y]; norm_num)
  have hrn_sum : FloatingPoint.rnBinade 24 (9 * x ^ 4 + 2 * y ^ 2) =
      (14595255 : ℝ) * (2 : ℝ) ^ (33 : ℤ) :=
    rnBinade_eq_mul_of_bounds_la (p := 24) (e := 56) (m := 14595255)
      (by dsimp only [x, y]; norm_num) (by dsimp only [x, y]; norm_num)
      (by dsimp only [x, y]; norm_num) (by dsimp only [x, y]; norm_num)
  have hy2_pos : 0 < 2 * y ^ 2 := by dsimp only [y]; positivity
  have hrn_2y2 : (7 : ℝ) * (10 : ℝ) ^ 8 < FloatingPoint.rnBinade 24 (2 * y ^ 2) := by
    have herr := rnBinade_sub_abs_le_unitRoundoff_mul_la 24 (2 * y ^ 2)
    rw [FloatingPoint.unitRoundoff_def, abs_of_pos hy2_pos] at herr
    have hlo : 2 * y ^ 2 - (2 : ℝ) ^ (-24 : ℤ) * (2 * y ^ 2) ≤
        FloatingPoint.rnBinade 24 (2 * y ^ 2) := by
      have hsub : -((2 : ℝ) ^ (-24 : ℤ) * (2 * y ^ 2)) ≤
          FloatingPoint.rnBinade 24 (2 * y ^ 2) - 2 * y ^ 2 := by
        simpa [Nat.cast_ofNat] using (abs_le.mp herr).1
      linarith
    have hnum : (7 : ℝ) * (10 : ℝ) ^ 8 < 2 * y ^ 2 - (2 : ℝ) ^ (-24 : ℤ) * (2 * y ^ 2) := by
      dsimp only [y]; norm_num
    exact hnum.trans_le hlo
  have heq1 := hrn_x4.trans hrn_y4.symm; have heq2 := hrn_sum.trans hrn_y4.symm
  exact ⟨heq1, heq2, by rw [heq2, sub_self], by rw [heq1, sub_self, zero_add]; exact hrn_2y2⟩

/-- **Double-precision collapse of Rump's polynomial at `(10864, 18817)`**: even in IEEE-754
binary64 (`p = 53`), `9 * 10864^4 + 2 * 18817^2` collapses with `18817^4` to `0`, while
left-to-right evaluation produces `2` instead of `1` (`100%` relative error). -/
theorem rumpPoly_bad_fp64_collapse :
    let x : ℝ := 10864; let y : ℝ := 18817
    FloatingPoint.rnBinade 53 (9 * x ^ 4) = 9 * x ^ 4 ∧
      FloatingPoint.rnBinade 53 (2 * y ^ 2) = 2 * y ^ 2 ∧
      FloatingPoint.rnBinade 53 (y ^ 4) = 125372284530501120 ∧
      FloatingPoint.rnBinade 53 (9 * x ^ 4 + 2 * y ^ 2) = FloatingPoint.rnBinade 53 (y ^ 4) ∧
      FloatingPoint.rnBinade 53 (9 * x ^ 4 + 2 * y ^ 2) - FloatingPoint.rnBinade 53 (y ^ 4) = 0 ∧
      (FloatingPoint.rnBinade 53 (9 * x ^ 4) - FloatingPoint.rnBinade 53 (y ^ 4)) +
          FloatingPoint.rnBinade 53 (2 * y ^ 2) = 2 := by
  intro x y
  have hrn_x4 : FloatingPoint.rnBinade 53 (9 * x ^ 4) = 9 * x ^ 4 :=
    rnBinade_53_eq_self_of_witness_la 56 7835767738896384 (by norm_num) (by norm_num)
      (by dsimp only [x]; norm_num)
  have hrn_2y2 : FloatingPoint.rnBinade 53 (2 * y ^ 2) = 2 * y ^ 2 :=
    rnBinade_53_eq_self_of_witness_la 29 5940468068122624 (by norm_num) (by norm_num)
      (by dsimp only [y]; norm_num)
  have hrn_y4 : FloatingPoint.rnBinade 53 (y ^ 4) = 125372284530501120 :=
    (rnBinade_eq_mul_of_bounds_la (p := 53) (e := 56) (m := 7835767783156320) (x := y ^ 4)
      (by dsimp only [y]; norm_num) (by dsimp only [y]; norm_num)
      (by dsimp only [y]; norm_num) (by dsimp only [y]; norm_num)).trans (by norm_num)
  have hrn_sum : FloatingPoint.rnBinade 53 (9 * x ^ 4 + 2 * y ^ 2) = 125372284530501120 :=
    (rnBinade_eq_mul_of_bounds_la (p := 53) (e := 56) (m := 7835767783156320)
      (x := 9 * x ^ 4 + 2 * y ^ 2) (by dsimp only [x, y]; norm_num)
      (by dsimp only [x, y]; norm_num) (by dsimp only [x, y]; norm_num)
      (by dsimp only [x, y]; norm_num)).trans (by norm_num)
  have heq := hrn_sum.trans hrn_y4.symm
  have htwo : (FloatingPoint.rnBinade 53 (9 * x ^ 4) - FloatingPoint.rnBinade 53 (y ^ 4)) +
      FloatingPoint.rnBinade 53 (2 * y ^ 2) = 2 := by
    rw [hrn_x4, hrn_y4, hrn_2y2]; dsimp only [x, y]; norm_num
  exact ⟨hrn_x4, hrn_2y2, hrn_y4, heq, by rw [heq, sub_self], htwo⟩

/-- **Benign Rump polynomial input `(1 / 3, 2 / 3)`**: term-by-term binade rounding stays accurate
within `10^{-6}` in binary32 (`p = 24`) and `10^{-15}` in binary64 (`p = 53`). -/
theorem rumpPoly_benign_accurate :
    let x : ℝ := 1 / 3; let y : ℝ := 2 / 3
    |((FloatingPoint.rnBinade 24 (9 * x ^ 4) - FloatingPoint.rnBinade 24 (y ^ 4)) +
        FloatingPoint.rnBinade 24 (2 * y ^ 2)) - rumpPoly x y| < (10 : ℝ) ^ (-6 : ℤ) ∧
      |((FloatingPoint.rnBinade 53 (9 * x ^ 4) - FloatingPoint.rnBinade 53 (y ^ 4)) +
        FloatingPoint.rnBinade 53 (2 * y ^ 2)) - rumpPoly x y| < (10 : ℝ) ^ (-15 : ℤ) := by
  intro x y
  have hx4_pos : 0 < 9 * x ^ 4 := by dsimp only [x]; positivity
  have hy4_pos : 0 < y ^ 4 := by dsimp only [y]; positivity
  have hy2_pos : 0 < 2 * y ^ 2 := by dsimp only [y]; positivity
  have hbound : ∀ (p : ℕ), |((FloatingPoint.rnBinade p (9 * x ^ 4) -
        FloatingPoint.rnBinade p (y ^ 4)) + FloatingPoint.rnBinade p (2 * y ^ 2)) -
        rumpPoly x y| ≤ FloatingPoint.unitRoundoff p * (9 * x ^ 4 + y ^ 4 + 2 * y ^ 2) := by
    intro p
    have h1 := rnBinade_sub_abs_le_unitRoundoff_mul_la p (9 * x ^ 4); rw [abs_of_pos hx4_pos] at h1
    have h2 := rnBinade_sub_abs_le_unitRoundoff_mul_la p (y ^ 4); rw [abs_of_pos hy4_pos] at h2
    have h3 := rnBinade_sub_abs_le_unitRoundoff_mul_la p (2 * y ^ 2); rw [abs_of_pos hy2_pos] at h3
    rw [rumpPoly_def, show ((FloatingPoint.rnBinade p (9 * x ^ 4) -
        FloatingPoint.rnBinade p (y ^ 4)) + FloatingPoint.rnBinade p (2 * y ^ 2)) -
        (9 * x ^ 4 - y ^ 4 + 2 * y ^ 2) = (FloatingPoint.rnBinade p (9 * x ^ 4) - 9 * x ^ 4) -
        (FloatingPoint.rnBinade p (y ^ 4) - y ^ 4) +
        (FloatingPoint.rnBinade p (2 * y ^ 2) - 2 * y ^ 2) by ring]
    calc |(FloatingPoint.rnBinade p (9 * x ^ 4) - 9 * x ^ 4) -
          (FloatingPoint.rnBinade p (y ^ 4) - y ^ 4) +
          (FloatingPoint.rnBinade p (2 * y ^ 2) - 2 * y ^ 2)|
        ≤ |FloatingPoint.rnBinade p (9 * x ^ 4) - 9 * x ^ 4| +
            |FloatingPoint.rnBinade p (y ^ 4) - y ^ 4| +
            |FloatingPoint.rnBinade p (2 * y ^ 2) - 2 * y ^ 2| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ FloatingPoint.unitRoundoff p * (9 * x ^ 4) + FloatingPoint.unitRoundoff p * (y ^ 4) +
            FloatingPoint.unitRoundoff p * (2 * y ^ 2) := add_le_add (add_le_add h1 h2) h3
      _ = FloatingPoint.unitRoundoff p * (9 * x ^ 4 + y ^ 4 + 2 * y ^ 2) := by ring
  refine ⟨(hbound 24).trans_lt ?_, (hbound 53).trans_lt ?_⟩ <;>
    · rw [FloatingPoint.unitRoundoff_def]; dsimp only [x, y]; norm_num

end ControlRump

end Papers.arxiv_2607_25494
