module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiano Cominelli, Régis Cottereau,
   Sergey Gavrilyuk, Bruno Lombard, Fabien Petitpas, "Strongly non-linear continuous model for
   wave propagation in 2D granular media: derivation and hyperbolicity analysis",
   arXiv:2610.31738 (v2), https://arxiv.org/abs/2610.31738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2610_31738.Defs
public import Papers.arxiv_2610_31738.SpectralDefs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acoustic Tensor Invariants, Rotation Invariance, and Characteristic Polynomial Factorization

Formalization of `SO(2)` frame-rotation invariance for `leadingEnergy`, `cauchyStress`, and
`acousticTensor`, exact 7x7 characteristic polynomial factorization of `jacobianA` and of the
directional pencil `cos θ • jacobianA + sin θ • jacobianB` via `stateRotMat`, and closed-form
`trace`, `det`, and discriminant identities for the 2x2 acoustic tensor in `arXiv:2610.31738v2`.

## Main declarations
- `Papers.«arxiv-2610.31738».rotMat`, `Papers.«arxiv-2610.31738».norm_matVec2_rotMat`,
  `Papers.«arxiv-2610.31738».leadingEnergy_rotMat`,
  `Papers.«arxiv-2610.31738».cauchyStress_rotMat`: `SO(2)` frame-indifference.
- `Papers.«arxiv-2610.31738».directionalAcousticTensor`,
  `Papers.«arxiv-2610.31738».acousticTensor_rotMat_eq`,
  `Papers.«arxiv-2610.31738».charpoly_acousticTensor_rotMat_eq`,
  `Papers.«arxiv-2610.31738».exists_rotMat_fst_eq_zero`: directional wave propagation.
- `Papers.«arxiv-2610.31738».charpoly_jacobianA`,
  `Papers.«arxiv-2610.31738».acousticTensor_trace`,
  `Papers.«arxiv-2610.31738».acousticTensor_det`,
  `Papers.«arxiv-2610.31738».acousticTensor_discriminant_eq`: characteristic polynomial and
  invariants.
- `Papers.«arxiv-2610.31738».stateRotMat`,
  `Papers.«arxiv-2610.31738».stateRotMat_mul_transpose`,
  `Papers.«arxiv-2610.31738».stateRotMat_transpose_mul`,
  `Papers.«arxiv-2610.31738».directionalPencil_rotMat_eq`,
  `Papers.«arxiv-2610.31738».charpoly_directionalPencil`: 7x7 directional-pencil conjugation
  and characteristic polynomial factorization.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), Section 3 intro and
  Section 3.3 (lines 562–575, 748–785, 1085–1135).
-/

public section

namespace Papers.arxiv_2610_31738

open Polynomial

/-! ### 1. Directional Propagation and Coordinate Rotation Invariance (lines 566–567) -/

/-- Counter-clockwise coordinate rotation matrix aligning the `x'`-axis with `(cos θ, sin θ)`. -/
noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

lemma rotMat_def (θ : ℝ) :
    rotMat θ = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by rfl

@[simp]
lemma rotMat_apply (θ : ℝ) (r c : Fin 2) :
    rotMat θ r c =
      (match r, c with
        | 0, 0 => Real.cos θ
        | 0, 1 => Real.sin θ
        | 1, 0 => -Real.sin θ
        | 1, 1 => Real.cos θ) := by
  rw [rotMat_def]
  fin_cases r <;> fin_cases c <;> simp

lemma rotMat_mul_transpose (θ : ℝ) : rotMat θ * (rotMat θ).transpose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply]
  have htrig := Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma rotMat_transpose_mul (θ : ℝ) : (rotMat θ).transpose * rotMat θ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply]
  have htrig := Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma rotMat_det (θ : ℝ) : (rotMat θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMat_apply]
  have htrig := Real.cos_sq_add_sin_sq θ
  linarith

lemma matVec2_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 (A * B) a = matVec2 A (matVec2 B a) := by
  rw [vec2_ext_iff]
  simp only [matVec2_zero, matVec2_one, Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

/-- Coordinate rotations preserve Euclidean norms of 2D vectors. -/
theorem norm_matVec2_rotMat (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖matVec2 (rotMat θ) w‖ = ‖w‖ := by
  have hsq : ‖matVec2 (rotMat θ) w‖ ^ 2 = ‖w‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs,
      matVec2_zero, matVec2_one, rotMat_apply]
    have htrig := Real.cos_sq_add_sin_sq θ
    calc
      (Real.cos θ * w 0 + Real.sin θ * w 1) ^ 2 + (-Real.sin θ * w 0 + Real.cos θ * w 1) ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = w 0 ^ 2 + w 1 ^ 2 := by rw [htrig, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Material frame-indifference (`SO(2)` invariance) of `leadingEnergy`. -/
theorem leadingEnergy_rotMat {m : ℕ} (θ kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    leadingEnergy kH n a (rotMat θ * F) = leadingEnergy kH n a F := by
  simp only [leadingEnergy_def, chainPotential_def, compression_def, matVec2_mul,
    norm_matVec2_rotMat]

/-- Frame rotation transformation law for `cauchyStress`: `σ(Rθ F) = Rθ σ(F) Rθᵀ`. -/
theorem cauchyStress_rotMat {m : ℕ} (θ ρ kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    cauchyStress ρ kH n a (rotMat θ * F) =
      rotMat θ * cauchyStress ρ kH n a F * (rotMat θ).transpose := by
  ext p q
  simp only [cauchyStress_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    compression_def, matVec2_mul, norm_matVec2_rotMat]
  simp only [Fin.isValue, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb0 : matVec2 (rotMat θ) (matVec2 F (a i)) 0 =
      rotMat θ 0 0 * matVec2 F (a i) 0 + rotMat θ 0 1 * matVec2 F (a i) 1 :=
    matVec2_zero _ _
  have hb1 : matVec2 (rotMat θ) (matVec2 F (a i)) 1 =
      rotMat θ 1 0 * matVec2 F (a i) 0 + rotMat θ 1 1 * matVec2 F (a i) 1 :=
    matVec2_one _ _
  have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
  have hq : q = 0 ∨ q = 1 := by fin_cases q <;> simp
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp only [hb0, hb1] <;> ring

/-- Directional longitudinal stiffness coefficient along `(cos θ, sin θ)`. -/
noncomputable def stiffnessParallelDir (θ n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  n * (Real.cos θ * b 0 + Real.sin θ * b 1) ^ 2 * (compression a b) ^ (n - 1)

/-- Directional transverse instability coefficient along `(cos θ, sin θ)`. -/
noncomputable def stiffnessTransverseDir (θ n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((Real.cos θ * b 0 + Real.sin θ * b 1) ^ 2 / ‖b‖) * (compression a b) ^ n

/-- 2x2 acoustic tensor for plane-wave propagation along unit vector `(cos θ, sin θ)`. -/
noncomputable def directionalAcousticTensor {m : ℕ} (θ n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun p q ↦
    ∑ i : Fin m,
      let b := matVec2 F (a i)
      (stiffnessParallelDir θ n (a i) b + stiffnessTransverseDir θ n (a i) b) *
        (b p * b q) / ‖b‖ ^ 2) -
    (∑ i : Fin m, stiffnessTransverseDir θ n (a i) (matVec2 F (a i))) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Rotating coordinates by `θ` conjugates `directionalAcousticTensor θ` to the `x`-axis
`acousticTensor` of the rotated deformation `rotMat θ * F`. -/
theorem acousticTensor_rotMat_eq {m : ℕ} (θ n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    acousticTensor n a (rotMat θ * F) =
      rotMat θ * directionalAcousticTensor θ n a F * (rotMat θ).transpose := by
  have h1 : rotMat θ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (rotMat θ).transpose = 1 := by
    rw [Matrix.mul_one, rotMat_mul_transpose]
  have hp : ∀ i, stiffnessParallel n (a i) (matVec2 (rotMat θ * F) (a i)) =
      stiffnessParallelDir θ n (a i) (matVec2 F (a i)) := fun i ↦ by
    rw [stiffnessParallel_def, stiffnessParallelDir, compression_def, compression_def,
      matVec2_mul, norm_matVec2_rotMat, matVec2_zero, rotMat_apply, rotMat_apply]
  have ht : ∀ i, stiffnessTransverse n (a i) (matVec2 (rotMat θ * F) (a i)) =
      stiffnessTransverseDir θ n (a i) (matVec2 F (a i)) := fun i ↦ by
    rw [stiffnessTransverse_def, stiffnessTransverseDir, compression_def, compression_def,
      matVec2_mul, norm_matVec2_rotMat, matVec2_zero, rotMat_apply, rotMat_apply]
  ext p q
  rw [acousticTensor_apply, acousticSymPart_apply]
  simp only [hp, ht]
  rw [directionalAcousticTensor, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, h1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  congr 1
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      matVec2_mul]
    have hb0 : ∀ i : Fin m, matVec2 (rotMat θ) (matVec2 F (a i)) 0 =
        rotMat θ 0 0 * matVec2 F (a i) 0 + rotMat θ 0 1 * matVec2 F (a i) 1 :=
      fun i ↦ matVec2_zero _ _
    have hb1 : ∀ i : Fin m, matVec2 (rotMat θ) (matVec2 F (a i)) 1 =
        rotMat θ 1 0 * matVec2 F (a i) 0 + rotMat θ 1 1 * matVec2 F (a i) 1 :=
      fun i ↦ matVec2_one _ _
    simp only [norm_matVec2_rotMat, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp01 : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    have hq01 : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;> simp only [hb0, hb1] <;> ring
  · split_ifs <;> ring

/-- Characteristic polynomial invariance under 2D frame rotation. -/
theorem charpoly_acousticTensor_rotMat_eq {m : ℕ} (θ n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (acousticTensor n a (rotMat θ * F)).charpoly =
      (directionalAcousticTensor θ n a F).charpoly := by
  rw [acousticTensor_rotMat_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    rotMat_transpose_mul, Matrix.one_mul]

/-- Any 2D vector `w` can be rotated orthogonally to the `x`-axis (`(matVec2 (rotMat θ) w) 0 = 0`)
via the intermediate value theorem on `[0, π]`. -/
theorem exists_rotMat_fst_eq_zero (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ, matVec2 (rotMat θ) w 0 = 0 := by
  let f : ℝ → ℝ := fun θ ↦ matVec2 (rotMat θ) w 0
  have hf_eq : f = fun θ ↦ Real.cos θ * w 0 + Real.sin θ * w 1 := by
    ext θ; simp [f, matVec2_zero]
  have hcont : ContinuousOn f (Set.Icc 0 Real.pi) := by
    rw [hf_eq]
    exact ((Real.continuous_cos.mul continuous_const).add
      (Real.continuous_sin.mul continuous_const)).continuousOn
  have hf0 : f 0 = w 0 := by simp [hf_eq]
  have hfpi : f Real.pi = -w 0 := by simp [hf_eq]
  rcases le_total (w 0) 0 with hle | hge
  · have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) := ⟨by linarith [hf0], by linarith [hfpi]⟩
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (Real.pi_pos.le) hcont hmem
    exact ⟨θ, hθ⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0) := ⟨by linarith [hfpi], by linarith [hf0]⟩
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (Real.pi_pos.le) hcont hmem
    exact ⟨θ, hθ⟩

/-! ### 2. Characteristic Polynomial Factorization and Acoustic Tensor Invariants -/

private lemma compression_rpow_eq_sub_one_mul {n : ℝ} (hn : n ≠ 0)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    compression a b ^ n = compression a b ^ (n - 1) * compression a b := by
  by_cases hc : compression a b = 0
  · rw [hc, Real.zero_rpow hn, mul_zero]
  · have hpos : 0 < compression a b :=
      lt_of_le_of_ne (by rw [compression_def]; exact le_max_right _ _) (Ne.symm hc)
    calc
      compression a b ^ n = compression a b ^ ((n - 1) + 1) := by ring_nf
      _ = compression a b ^ (n - 1) * compression a b ^ (1 : ℝ) := Real.rpow_add hpos (n - 1) 1
      _ = compression a b ^ (n - 1) * compression a b := by rw [Real.rpow_one]

private lemma norm_sq_vec2_at (b : EuclideanSpace ℝ (Fin 2)) :
    b 0 ^ 2 + b 1 ^ 2 = ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]

lemma acousticTensor_sum_A26_A27 {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    F 1 0 * jacA26 kH n a F + F 1 1 * jacA27 kH n a F =
      -kH * ∑ i : Fin m,
        let b := matVec2 F (a i)
        (b 1 ^ 2 / ‖b‖ ^ 2) * (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) := by
  rw [jacA26_def, jacA27_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stiffnessParallel_def, stiffnessTransverse_def]
  have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
  have hb1 : F 1 0 * a i 0 + F 1 1 * a i 1 = matVec2 F (a i) 1 := (matVec2_one F (a i)).symm
  rw [compression_rpow_eq_sub_one_mul hn (a i) (matVec2 F (a i))]
  have hfac :
      F 1 0 * (-kH * (a i 0 * matVec2 F (a i) 1 * matVec2 F (a i) 0 ^ 2 *
        compression (a i) (matVec2 F (a i)) ^ (n - 1) / ‖matVec2 F (a i)‖ ^ 3 *
        (n * ‖matVec2 F (a i)‖ + compression (a i) (matVec2 F (a i))))) +
      F 1 1 * (-kH * (a i 1 * matVec2 F (a i) 1 * matVec2 F (a i) 0 ^ 2 *
        compression (a i) (matVec2 F (a i)) ^ (n - 1) / ‖matVec2 F (a i)‖ ^ 3 *
        (n * ‖matVec2 F (a i)‖ + compression (a i) (matVec2 F (a i))))) =
      (F 1 0 * a i 0 + F 1 1 * a i 1) * (-kH * matVec2 F (a i) 1 * matVec2 F (a i) 0 ^ 2 *
        compression (a i) (matVec2 F (a i)) ^ (n - 1) / ‖matVec2 F (a i)‖ ^ 3 *
        (n * ‖matVec2 F (a i)‖ + compression (a i) (matVec2 F (a i)))) := by ring
  rw [hfac, hb1]
  field_simp

lemma acousticTensor_sum_A26_A27_row0 {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    F 0 0 * jacA26 kH n a F + F 0 1 * jacA27 kH n a F =
      -kH * ∑ i : Fin m,
        let b := matVec2 F (a i)
        (b 0 * b 1 / ‖b‖ ^ 2) * (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) := by
  rw [jacA26_def, jacA27_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stiffnessParallel_def, stiffnessTransverse_def]
  have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
  have hb0 : F 0 0 * a i 0 + F 0 1 * a i 1 = matVec2 F (a i) 0 := (matVec2_zero F (a i)).symm
  rw [compression_rpow_eq_sub_one_mul hn (a i) (matVec2 F (a i))]
  have hfac :
      F 0 0 * (-kH * (a i 0 * matVec2 F (a i) 1 * matVec2 F (a i) 0 ^ 2 *
        compression (a i) (matVec2 F (a i)) ^ (n - 1) / ‖matVec2 F (a i)‖ ^ 3 *
        (n * ‖matVec2 F (a i)‖ + compression (a i) (matVec2 F (a i))))) +
      F 0 1 * (-kH * (a i 1 * matVec2 F (a i) 1 * matVec2 F (a i) 0 ^ 2 *
        compression (a i) (matVec2 F (a i)) ^ (n - 1) / ‖matVec2 F (a i)‖ ^ 3 *
        (n * ‖matVec2 F (a i)‖ + compression (a i) (matVec2 F (a i))))) =
      (F 0 0 * a i 0 + F 0 1 * a i 1) * (-kH * matVec2 F (a i) 1 * matVec2 F (a i) 0 ^ 2 *
        compression (a i) (matVec2 F (a i)) ^ (n - 1) / ‖matVec2 F (a i)‖ ^ 3 *
        (n * ‖matVec2 F (a i)‖ + compression (a i) (matVec2 F (a i)))) := by ring
  rw [hfac, hb0]
  field_simp

lemma acousticTensor_sum_A36_A37_row1 {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) +
      (F 1 0 * jacA36 kH n a F + F 1 1 * jacA37 kH n a F) =
      kH * acousticTensor n a F 1 0 := by
  rw [jacA36_def, jacA37_def, acousticTensor_apply, acousticSymPart_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stiffnessParallel_def, stiffnessTransverse_def]
  have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
  have hb1 : F 1 0 * a i 0 + F 1 1 * a i 1 = matVec2 F (a i) 1 := (matVec2_one F (a i)).symm
  have hnorm := norm_sq_vec2_at (matVec2 F (a i))
  rw [compression_rpow_eq_sub_one_mul hn (a i) (matVec2 F (a i))]
  have hfac :
      F 1 0 * (kH * (a i 0 * matVec2 F (a i) 0 * compression (a i) (matVec2 F (a i)) ^ (n - 1) /
        ‖matVec2 F (a i)‖ ^ 3 *
        (matVec2 F (a i) 0 ^ 2 * compression (a i) (matVec2 F (a i)) -
          n * matVec2 F (a i) 1 ^ 2 * ‖matVec2 F (a i)‖))) +
      F 1 1 * (kH * (a i 1 * matVec2 F (a i) 0 * compression (a i) (matVec2 F (a i)) ^ (n - 1) /
        ‖matVec2 F (a i)‖ ^ 3 *
        (matVec2 F (a i) 0 ^ 2 * compression (a i) (matVec2 F (a i)) -
          n * matVec2 F (a i) 1 ^ 2 * ‖matVec2 F (a i)‖))) =
      (F 1 0 * a i 0 + F 1 1 * a i 1) *
        (kH * matVec2 F (a i) 0 * compression (a i) (matVec2 F (a i)) ^ (n - 1) /
          ‖matVec2 F (a i)‖ ^ 3 *
          (matVec2 F (a i) 0 ^ 2 * compression (a i) (matVec2 F (a i)) -
            n * matVec2 F (a i) 1 ^ 2 * ‖matVec2 F (a i)‖)) := by ring
  rw [hfac, hb1]
  have h3 : ‖matVec2 F (a i)‖ ^ 3 = ‖matVec2 F (a i)‖ ^ 2 * ‖matVec2 F (a i)‖ := by ring
  field_simp
  rw [h3, ← hnorm]
  ring

lemma acousticTensor_sum_A36_A37_row0 {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    -(F 0 0 * jacA36 kH n a F + F 0 1 * jacA37 kH n a F) =
      kH * acousticTensor n a F 1 1 := by
  rw [jacA36_def, jacA37_def, acousticTensor_apply, acousticSymPart_apply, mul_sub]
  simp only [Fin.isValue, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stiffnessParallel_def, stiffnessTransverse_def]
  have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
  have hb0 : F 0 0 * a i 0 + F 0 1 * a i 1 = matVec2 F (a i) 0 := (matVec2_zero F (a i)).symm
  have hnorm := norm_sq_vec2_at (matVec2 F (a i))
  rw [compression_rpow_eq_sub_one_mul hn (a i) (matVec2 F (a i))]
  have hfac :
      F 0 0 * (kH * (a i 0 * matVec2 F (a i) 0 * compression (a i) (matVec2 F (a i)) ^ (n - 1) /
        ‖matVec2 F (a i)‖ ^ 3 *
        (matVec2 F (a i) 0 ^ 2 * compression (a i) (matVec2 F (a i)) -
          n * matVec2 F (a i) 1 ^ 2 * ‖matVec2 F (a i)‖))) +
      F 0 1 * (kH * (a i 1 * matVec2 F (a i) 0 * compression (a i) (matVec2 F (a i)) ^ (n - 1) /
        ‖matVec2 F (a i)‖ ^ 3 *
        (matVec2 F (a i) 0 ^ 2 * compression (a i) (matVec2 F (a i)) -
          n * matVec2 F (a i) 1 ^ 2 * ‖matVec2 F (a i)‖))) =
      (F 0 0 * a i 0 + F 0 1 * a i 1) *
        (kH * matVec2 F (a i) 0 * compression (a i) (matVec2 F (a i)) ^ (n - 1) /
          ‖matVec2 F (a i)‖ ^ 3 *
          (matVec2 F (a i) 0 ^ 2 * compression (a i) (matVec2 F (a i)) -
            n * matVec2 F (a i) 1 ^ 2 * ‖matVec2 F (a i)‖)) := by ring
  rw [hfac, hb0]
  field_simp
  rw [← hnorm]
  ring

lemma acousticTensor_zero_zero_eq {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    kH * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) +
      (F 1 0 * jacA26 kH n a F + F 1 1 * jacA27 kH n a F) =
      kH * acousticTensor n a F 0 0 := by
  rw [acousticTensor_sum_A26_A27 kH hn a F hb, acousticTensor_apply, acousticSymPart_apply]
  simp only [Fin.isValue, ↓reduceIte, Finset.mul_sum, mul_sub]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
  have hnorm := norm_sq_vec2_at (matVec2 F (a i))
  field_simp
  rw [← hnorm]
  ring

lemma acousticTensor_zero_one_eq {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    -(F 0 0 * jacA26 kH n a F + F 0 1 * jacA27 kH n a F) =
      kH * acousticTensor n a F 0 1 := by
  rw [acousticTensor_sum_A26_A27_row0 kH hn a F hb, acousticTensor_apply, acousticSymPart_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private def fin34Equiv7 : Fin 3 ⊕ Fin 4 ≃ Fin 7 where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨3 + j.1, by omega⟩
  invFun k := if hk : k.1 < 3 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 3, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    · simp only [show ¬(3 + j.1 < 3) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv k := by
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte, Fin.eta]
    · simp only [hk, ↓reduceDIte]; ext; dsimp; omega

private lemma charpoly_jacobianA_eval_ne {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {t : ℝ} (ht : t ≠ v₁) :
    (jacobianA kH n v₁ v₂ a F).charpoly.eval t =
      (t - v₁) ^ 3 * (kH • acousticTensor n a F).charpoly.eval ((t - v₁) ^ 2) := by
  let μ : ℝ := t - v₁
  have hμ : μ ≠ 0 := sub_ne_zero.mpr ht
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  let A := jacobianA kH n v₁ v₂ a F
  let M : Matrix (Fin 7) (Fin 7) ℝ := Matrix.scalar (Fin 7) t - A
  let M' : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ := M.reindex fin34Equiv7.symm fin34Equiv7.symm
  have hdet_eq : M.det = M'.det := by
    have hre : M = Matrix.reindex fin34Equiv7 fin34Equiv7 M' := by ext r c; simp [M']
    rw [hre, Matrix.det_reindex_self]
  let D₁₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ M' (Sum.inl i) (Sum.inl j)
  let D₁₂ : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦ M' (Sum.inl i) (Sum.inr j)
  let D₂₁ : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦ M' (Sum.inr i) (Sum.inl j)
  let D₂₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.scalar (Fin 4) μ
  have hM'_blocks : M' = Matrix.fromBlocks D₁₁ D₁₂ D₂₁ D₂₂ := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp [D₁₁]
    · simp [D₁₂]
    · simp [D₂₁]
    · have hA_inr : ∀ i j : Fin 4,
          jacobianA kH n v₁ v₂ a F (fin34Equiv7 (Sum.inr i)) (fin34Equiv7 (Sum.inr j)) =
            if i = j then v₁ else 0 := by
        intro i j; rw [jacobianA_def]; fin_cases i <;> fin_cases j <;> rfl
      have hS_inr : ∀ i j : Fin 4,
          Matrix.scalar (Fin 7) t (fin34Equiv7 (Sum.inr i)) (fin34Equiv7 (Sum.inr j)) =
            if i = j then t else 0 := by
        intro i j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply, fin34Equiv7.injective.eq_iff,
          Sum.inr.injEq]
      change Matrix.scalar (Fin 7) t (fin34Equiv7 (Sum.inr i)) (fin34Equiv7 (Sum.inr j)) -
          jacobianA kH n v₁ v₂ a F (fin34Equiv7 (Sum.inr i)) (fin34Equiv7 (Sum.inr j)) =
        D₂₂ i j
      rw [hS_inr, hA_inr]
      dsimp only [D₂₂, μ]
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
  let invD₂₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.scalar (Fin 4) μ⁻¹
  have hinvL : invD₂₂ * D₂₂ = 1 := by
    ext i j
    simp only [invD₂₂, D₂₂, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with hij <;> simp [hμ]
  have hinvR : D₂₂ * invD₂₂ = 1 := by
    ext i j
    simp only [invD₂₂, D₂₂, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with hij <;> simp [hμ]
  have : Invertible D₂₂ := ⟨invD₂₂, hinvL, hinvR⟩
  have hschur := Matrix.det_fromBlocks₂₂ D₁₁ D₁₂ D₂₁ D₂₂
  rw [← hM'_blocks, ← hdet_eq] at hschur
  have hD₂₂_det : D₂₂.det = μ ^ 4 := by
    have hdiag : D₂₂ = Matrix.diagonal (fun _ : Fin 4 ↦ μ) := by
      ext i j; simp [D₂₂, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hdiag, Matrix.det_diagonal]
    simp [Finset.prod_const]
  rw [hschur, hD₂₂_det]
  let S : Matrix (Fin 3) (Fin 3) ℝ := D₁₁ - D₁₂ * invD₂₂ * D₂₁
  have hinv_eq : ⅟D₂₂ = invD₂₂ := invOf_eq_left_inv hinvL
  rw [hinv_eq]
  change μ ^ 4 * S.det = _
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  have hinv_diag : invD₂₂ = Matrix.diagonal (fun _ : Fin 4 ↦ μ⁻¹) := by
    ext i j; simp [invD₂₂, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hD₁₂_mul : D₁₂ * invD₂₂ = Matrix.of fun i k ↦ D₁₂ i k * μ⁻¹ := by
    ext i k
    rw [hinv_diag, Matrix.mul_diagonal]
    rfl
  have hS_entry : ∀ r c : Fin 3, S r c =
      D₁₁ r c - μ⁻¹ * (D₁₂ r 0 * D₂₁ 0 c + D₁₂ r 1 * D₂₁ 1 c +
        D₁₂ r 2 * D₂₁ 2 c + D₁₂ r 3 * D₂₁ 3 c) := by
    intro r c
    rw [show S = D₁₁ - D₁₂ * invD₂₂ * D₂₁ from rfl, Matrix.sub_apply, hD₁₂_mul,
      Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.of_apply]
    ring
  have hS_ne : ∀ {r c : Fin 7}, r ≠ c → Matrix.scalar (Fin 7) t r c = 0 := fun h ↦ by
    simp [Matrix.scalar_apply, h]
  have hS_eq : ∀ {r : Fin 7}, Matrix.scalar (Fin 7) t r r = t := fun {r} ↦ by
    simp [Matrix.scalar_apply]
  have hD21_0 : ∀ c : Fin 3, D₂₁ 0 c = 0 := fun c ↦ by
    have hA : jacobianA kH n v₁ v₂ a F (fin34Equiv7 (Sum.inr 0)) (fin34Equiv7 (Sum.inl c)) = 0 := by
      rw [jacobianA_def]; fin_cases c <;> rfl
    have hS : Matrix.scalar (Fin 7) t (fin34Equiv7 (Sum.inr 0)) (fin34Equiv7 (Sum.inl c)) = 0 := by
      fin_cases c <;> exact hS_ne (by decide)
    dsimp only [D₂₁, M', Matrix.of_apply, Matrix.reindex_apply]
    rw [Equiv.symm_symm]
    change Matrix.scalar (Fin 7) t _ _ - jacobianA kH n v₁ v₂ a F _ _ = 0
    rw [hS, hA, sub_zero]
  have hD21_1 : ∀ c : Fin 3, D₂₁ 1 c = 0 := fun c ↦ by
    have hA : jacobianA kH n v₁ v₂ a F (fin34Equiv7 (Sum.inr 1)) (fin34Equiv7 (Sum.inl c)) = 0 := by
      rw [jacobianA_def]; fin_cases c <;> rfl
    have hS : Matrix.scalar (Fin 7) t (fin34Equiv7 (Sum.inr 1)) (fin34Equiv7 (Sum.inl c)) = 0 := by
      fin_cases c <;> exact hS_ne (by decide)
    dsimp only [D₂₁, M', Matrix.of_apply, Matrix.reindex_apply]
    rw [Equiv.symm_symm]
    change Matrix.scalar (Fin 7) t _ _ - jacobianA kH n v₁ v₂ a F _ _ = 0
    rw [hS, hA, sub_zero]
  have hD12_0 : ∀ k : Fin 4, D₁₂ 0 k = 0 := fun k ↦ by
    have hA : jacobianA kH n v₁ v₂ a F (fin34Equiv7 (Sum.inl 0)) (fin34Equiv7 (Sum.inr k)) = 0 := by
      rw [jacobianA_def]; fin_cases k <;> rfl
    have hS : Matrix.scalar (Fin 7) t (fin34Equiv7 (Sum.inl 0)) (fin34Equiv7 (Sum.inr k)) = 0 := by
      fin_cases k <;> exact hS_ne (by decide)
    dsimp only [D₁₂, M', Matrix.of_apply, Matrix.reindex_apply]
    rw [Equiv.symm_symm]
    change Matrix.scalar (Fin 7) t _ _ - jacobianA kH n v₁ v₂ a F _ _ = 0
    rw [hS, hA, sub_zero]
  have hD12_12 : D₁₂ 1 2 = -jacA26 kH n a F := by
    change Matrix.scalar (Fin 7) t 1 5 - jacobianA kH n v₁ v₂ a F 1 5 = -jacA26 kH n a F
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 1 5 = jacA26 kH n a F by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD12_13 : D₁₂ 1 3 = -jacA27 kH n a F := by
    change Matrix.scalar (Fin 7) t 1 6 - jacobianA kH n v₁ v₂ a F 1 6 = -jacA27 kH n a F
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 1 6 = jacA27 kH n a F by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD12_22 : D₁₂ 2 2 = -jacA36 kH n a F := by
    change Matrix.scalar (Fin 7) t 2 5 - jacobianA kH n v₁ v₂ a F 2 5 = -jacA36 kH n a F
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 2 5 = jacA36 kH n a F by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD12_23 : D₁₂ 2 3 = -jacA37 kH n a F := by
    change Matrix.scalar (Fin 7) t 2 6 - jacobianA kH n v₁ v₂ a F 2 6 = -jacA37 kH n a F
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 2 6 = jacA37 kH n a F by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD21_20 : D₂₁ 2 0 = -(F 0 0 * v₂ - F 1 0 * v₁) := by
    change Matrix.scalar (Fin 7) t 5 0 - jacobianA kH n v₁ v₂ a F 5 0 =
      -(F 0 0 * v₂ - F 1 0 * v₁)
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 5 0 = F 0 0 * v₂ - F 1 0 * v₁ by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD21_21 : D₂₁ 2 1 = -F 1 0 := by
    change Matrix.scalar (Fin 7) t 5 1 - jacobianA kH n v₁ v₂ a F 5 1 = -F 1 0
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 5 1 = F 1 0 by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD21_22 : D₂₁ 2 2 = F 0 0 := by
    change Matrix.scalar (Fin 7) t 5 2 - jacobianA kH n v₁ v₂ a F 5 2 = F 0 0
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 5 2 = -F 0 0 by
      rw [jacobianA_def]; rfl, zero_sub, neg_neg]
  have hD21_30 : D₂₁ 3 0 = -(F 0 1 * v₂ - F 1 1 * v₁) := by
    change Matrix.scalar (Fin 7) t 6 0 - jacobianA kH n v₁ v₂ a F 6 0 =
      -(F 0 1 * v₂ - F 1 1 * v₁)
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 6 0 = F 0 1 * v₂ - F 1 1 * v₁ by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD21_31 : D₂₁ 3 1 = -F 1 1 := by
    change Matrix.scalar (Fin 7) t 6 1 - jacobianA kH n v₁ v₂ a F 6 1 = -F 1 1
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 6 1 = F 1 1 by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD21_32 : D₂₁ 3 2 = F 0 1 := by
    change Matrix.scalar (Fin 7) t 6 2 - jacobianA kH n v₁ v₂ a F 6 2 = F 0 1
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 6 2 = -F 0 1 by
      rw [jacobianA_def]; rfl, zero_sub, neg_neg]
  have hD11_00 : D₁₁ 0 0 = t := by
    change Matrix.scalar (Fin 7) t 0 0 - jacobianA kH n v₁ v₂ a F 0 0 = t
    rw [hS_eq, show jacobianA kH n v₁ v₂ a F 0 0 = 0 by rw [jacobianA_def]; rfl, sub_zero]
  have hD11_01 : D₁₁ 0 1 = -1 := by
    change Matrix.scalar (Fin 7) t 0 1 - jacobianA kH n v₁ v₂ a F 0 1 = -1
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 0 1 = 1 by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD11_02 : D₁₁ 0 2 = 0 := by
    change Matrix.scalar (Fin 7) t 0 2 - jacobianA kH n v₁ v₂ a F 0 2 = 0
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 0 2 = 0 by
      rw [jacobianA_def]; rfl, sub_zero]
  have hD11_10 : D₁₁ 1 0 =
      -(kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)) - v₁ ^ 2) := by
    change Matrix.scalar (Fin 7) t 1 0 - jacobianA kH n v₁ v₂ a F 1 0 = _
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 1 0 =
      kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)) - v₁ ^ 2 by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD11_11 : D₁₁ 1 1 = t - 2 * v₁ := by
    change Matrix.scalar (Fin 7) t 1 1 - jacobianA kH n v₁ v₂ a F 1 1 = t - 2 * v₁
    rw [hS_eq, show jacobianA kH n v₁ v₂ a F 1 1 = 2 * v₁ by rw [jacobianA_def]; rfl]
  have hD11_12 : D₁₁ 1 2 = 0 := by
    change Matrix.scalar (Fin 7) t 1 2 - jacobianA kH n v₁ v₂ a F 1 2 = 0
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 1 2 = 0 by
      rw [jacobianA_def]; rfl, sub_zero]
  have hD11_20 : D₁₁ 2 0 = -(kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂) := by
    change Matrix.scalar (Fin 7) t 2 0 - jacobianA kH n v₁ v₂ a F 2 0 = _
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 2 0 = kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂ by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD11_21 : D₁₁ 2 1 = -v₂ := by
    change Matrix.scalar (Fin 7) t 2 1 - jacobianA kH n v₁ v₂ a F 2 1 = -v₂
    rw [hS_ne (by decide), show jacobianA kH n v₁ v₂ a F 2 1 = v₂ by
      rw [jacobianA_def]; rfl, zero_sub]
  have hD11_22 : D₁₁ 2 2 = μ := by
    change Matrix.scalar (Fin 7) t 2 2 - jacobianA kH n v₁ v₂ a F 2 2 = μ
    rw [hS_eq, show jacobianA kH n v₁ v₂ a F 2 2 = v₁ by rw [jacobianA_def]; rfl]
  have hS00 : S 0 0 = t := by
    rw [hS_entry, hD11_00, hD12_0, hD12_0, hD12_0, hD12_0]; ring
  have hS01 : S 0 1 = -1 := by
    rw [hS_entry, hD11_01, hD12_0, hD12_0, hD12_0, hD12_0]; ring
  have hS02 : S 0 2 = 0 := by
    rw [hS_entry, hD11_02, hD12_0, hD12_0, hD12_0, hD12_0]; ring
  have hS10 : S 1 0 = -(kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)) - v₁ ^ 2) -
      μ⁻¹ * ((F 0 0 * v₂ - F 1 0 * v₁) * jacA26 kH n a F +
        (F 0 1 * v₂ - F 1 1 * v₁) * jacA27 kH n a F) := by
    rw [hS_entry, hD11_10, hD21_0, hD21_1, hD12_12, hD12_13, hD21_20, hD21_30]; ring
  have hS11 : S 1 1 = t - 2 * v₁ - μ⁻¹ * (F 1 0 * jacA26 kH n a F + F 1 1 * jacA27 kH n a F) := by
    rw [hS_entry, hD11_11, hD21_0, hD21_1, hD12_12, hD12_13, hD21_21, hD21_31]; ring
  have hS12 : S 1 2 = μ⁻¹ * (F 0 0 * jacA26 kH n a F + F 0 1 * jacA27 kH n a F) := by
    rw [hS_entry, hD11_12, hD21_0, hD21_1, hD12_12, hD12_13, hD21_22, hD21_32]; ring
  have hS20 : S 2 0 = -(kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * compression (a i) b ^ (n - 1)) - v₁ * v₂) -
      μ⁻¹ * ((F 0 0 * v₂ - F 1 0 * v₁) * jacA36 kH n a F +
        (F 0 1 * v₂ - F 1 1 * v₁) * jacA37 kH n a F) := by
    rw [hS_entry, hD11_20, hD21_0, hD21_1, hD12_22, hD12_23, hD21_20, hD21_30]; ring
  have hS21 : S 2 1 = -v₂ - μ⁻¹ * (F 1 0 * jacA36 kH n a F + F 1 1 * jacA37 kH n a F) := by
    rw [hS_entry, hD11_21, hD21_0, hD21_1, hD12_22, hD12_23, hD21_21, hD21_31]; ring
  have hS22 : S 2 2 = μ + μ⁻¹ * (F 0 0 * jacA36 kH n a F + F 0 1 * jacA37 kH n a F) := by
    rw [hS_entry, hD11_22, hD21_0, hD21_1, hD12_22, hD12_23, hD21_22, hD21_32]; ring
  rw [hS00, hS01, hS02, hS10, hS11, hS12, hS20, hS21, hS22]
  have h00 := acousticTensor_zero_zero_eq kH hn a F hb
  have h01 := acousticTensor_zero_one_eq kH hn a F hb
  have h10 := acousticTensor_sum_A36_A37_row1 kH hn a F hb
  have h11 := acousticTensor_sum_A36_A37_row0 kH hn a F hb
  set u₀ := F 0 0 * jacA26 kH n a F + F 0 1 * jacA27 kH n a F
  set u₁ := F 1 0 * jacA26 kH n a F + F 1 1 * jacA27 kH n a F
  set w₀ := F 0 0 * jacA36 kH n a F + F 0 1 * jacA37 kH n a F
  set w₁ := F 1 0 * jacA36 kH n a F + F 1 1 * jacA37 kH n a F
  set sA := kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))
  set sAB := kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    n * (b 0 * b 1) * compression (a i) b ^ (n - 1)
  have ht_eq : t = μ + v₁ := by ring
  have hv_cancel1 : (F 0 0 * v₂ - F 1 0 * v₁) * jacA26 kH n a F +
      (F 0 1 * v₂ - F 1 1 * v₁) * jacA27 kH n a F = v₂ * u₀ - v₁ * u₁ := by
    dsimp only [u₀, u₁]; ring
  have hv_cancel2 : (F 0 0 * v₂ - F 1 0 * v₁) * jacA36 kH n a F +
      (F 0 1 * v₂ - F 1 1 * v₁) * jacA37 kH n a F = v₂ * w₀ - v₁ * w₁ := by
    dsimp only [w₀, w₁]; ring
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  rw [hv_cancel1, hv_cancel2, ht_eq]
  have hK00 : sA = kH * acousticTensor n a F 0 0 - u₁ := by linarith
  have hK01 : u₀ = -(kH * acousticTensor n a F 0 1) := by linarith
  have hK10 : sAB = kH * acousticTensor n a F 1 0 - w₁ := by linarith
  have hK11 : w₀ = -(kH * acousticTensor n a F 1 1) := by linarith
  rw [hK00, hK01, hK10, hK11]
  field_simp; ring

/-- General `m`-contact characteristic polynomial factorization for `jacobianA` (Eq. 752). -/
theorem charpoly_jacobianA {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (jacobianA kH n v₁ v₂ a F).charpoly =
      (Polynomial.X - Polynomial.C v₁) ^ 3 *
        (kH • acousticTensor n a F).charpoly.comp ((Polynomial.X - Polynomial.C v₁) ^ 2) := by
  let P : ℝ[X] := (jacobianA kH n v₁ v₂ a F).charpoly
  let Q : ℝ[X] := (Polynomial.X - Polynomial.C v₁) ^ 3 *
    (kH • acousticTensor n a F).charpoly.comp ((Polynomial.X - Polynomial.C v₁) ^ 2)
  change P = Q
  by_contra hne
  have hdiff_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.univ \ {v₁} : Set ℝ).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton v₁)
  obtain ⟨t, ht_mem, ht_nroot⟩ := hinf.exists_notMem_finset (P - Q).roots.toFinset
  have ht_ne : t ≠ v₁ := by simpa using ht_mem.2
  have heval := charpoly_jacobianA_eval_ne kH hn v₁ v₂ a F hb ht_ne
  have hzero : (P - Q).eval t = 0 := by
    simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp, heval, sub_self]
  exact ht_nroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr hzero))

/-- Trace of the 2x2 acoustic tensor `tr(K) = ∑ᵢ (Aᵢ - Bᵢ)`. -/
theorem acousticTensor_trace {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (acousticTensor n a F).trace =
      ∑ i : Fin m,
        (stiffnessParallel n (a i) (matVec2 F (a i)) -
          stiffnessTransverse n (a i) (matVec2 F (a i))) := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, acousticTensor_apply, acousticSymPart_apply, Fin.isValue,
    ↓reduceIte]
  have hs : (∑ i : Fin m,
      (stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i))) *
      (matVec2 F (a i) 0 * matVec2 F (a i) 0) / ‖matVec2 F (a i)‖ ^ 2) +
      (∑ i : Fin m,
        (stiffnessParallel n (a i) (matVec2 F (a i)) +
          stiffnessTransverse n (a i) (matVec2 F (a i))) *
        (matVec2 F (a i) 1 * matVec2 F (a i) 1) / ‖matVec2 F (a i)‖ ^ 2) =
      ∑ i : Fin m,
        (stiffnessParallel n (a i) (matVec2 F (a i)) +
          stiffnessTransverse n (a i) (matVec2 F (a i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hnorm := norm_sq_vec2_at (matVec2 F (a i))
    field_simp
    linear_combination
      (stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i))) * hnorm
  have h1 : (∑ i : Fin m, (stiffnessParallel n (a i) (matVec2 F (a i)) -
      stiffnessTransverse n (a i) (matVec2 F (a i)))) =
      (∑ i : Fin m, (stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i)))) -
      2 * ∑ i : Fin m, stiffnessTransverse n (a i) (matVec2 F (a i)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  rw [h1]; linarith

private lemma sum_upper_triangle_symm {m : ℕ} (g : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0) :
    ∑ i : Fin m, ∑ j : Fin m, g i j =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), g i j := by
  have h1 : ∑ i : Fin m, ∑ j : Fin m, g i j =
      ∑ i : Fin m, ∑ j : Fin m, ((if i < j then g i j else 0) + (if j < i then g i j else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · simp [hdiag]
    · simp [hji, not_lt.mpr hji.le]
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  have hswap : ∑ i : Fin m, ∑ j : Fin m, (if j < i then g i j else 0) =
      ∑ i : Fin m, ∑ j : Fin m, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i]
  have hf : ∀ i : Fin m, ∑ j : Fin m, (if i < j then g i j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), g i j := fun i ↦ by
    rw [Finset.sum_filter]
  rw [hswap]
  simp_rw [hf]
  ring

/-- Determinant of the 2x2 acoustic tensor: pairwise `cross2` interaction minus `(∑ Aᵢ)(∑ Bᵢ)`. -/
theorem acousticTensor_det {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (acousticTensor n a F).det =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        let bi := matVec2 F (a i)
        let bj := matVec2 F (a j)
        (stiffnessParallel n (a i) bi + stiffnessTransverse n (a i) bi) *
          (stiffnessParallel n (a j) bj + stiffnessTransverse n (a j) bj) *
          (cross2 bi bj / (‖bi‖ * ‖bj‖)) ^ 2) -
      (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) *
        (∑ i : Fin m, stiffnessTransverse n (a i) (matVec2 F (a i))) := by
  let M := acousticSymPart n a F
  let sA := ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))
  let sB := ∑ i : Fin m, stiffnessTransverse n (a i) (matVec2 F (a i))
  have hKdet : (acousticTensor n a F).det = M.det - sB * M.trace + sB ^ 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, acousticTensor_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      sub_zero]
    change (M 0 0 - sB) * (M 1 1 - sB) - M 0 1 * M 1 0 =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) - sB * (M 0 0 + M 1 1) + sB ^ 2
    ring
  have hMtrace : M.trace = sA + sB := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [M, Matrix.diag_apply, acousticSymPart_apply, Fin.isValue]
    rw [← Finset.sum_add_distrib]
    have hsum : (∑ i : Fin m,
        ((stiffnessParallel n (a i) (matVec2 F (a i)) +
          stiffnessTransverse n (a i) (matVec2 F (a i))) *
        (matVec2 F (a i) 0 * matVec2 F (a i) 0) / ‖matVec2 F (a i)‖ ^ 2 +
        (stiffnessParallel n (a i) (matVec2 F (a i)) +
          stiffnessTransverse n (a i) (matVec2 F (a i))) *
        (matVec2 F (a i) 1 * matVec2 F (a i) 1) / ‖matVec2 F (a i)‖ ^ 2)) =
        ∑ i : Fin m, (stiffnessParallel n (a i) (matVec2 F (a i)) +
          stiffnessTransverse n (a i) (matVec2 F (a i))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
      have hnorm := norm_sq_vec2_at (matVec2 F (a i))
      field_simp
      linear_combination
        (stiffnessParallel n (a i) (matVec2 F (a i)) +
          stiffnessTransverse n (a i) (matVec2 F (a i))) * hnorm
    rw [hsum, Finset.sum_add_distrib]
  have hMdet : M.det =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        let bi := matVec2 F (a i)
        let bj := matVec2 F (a j)
        (stiffnessParallel n (a i) bi + stiffnessTransverse n (a i) bi) *
          (stiffnessParallel n (a j) bj + stiffnessTransverse n (a j) bj) *
          (cross2 bi bj / (‖bi‖ * ‖bj‖)) ^ 2 := by
    let w : Fin m → ℝ := fun i ↦
      (stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i))) / ‖matVec2 F (a i)‖ ^ 2
    let f : Fin m → Fin m → ℝ := fun i j ↦
      let bi := matVec2 F (a i)
      let bj := matVec2 F (a j)
      w i * w j * (bi 0 ^ 2 * bj 1 ^ 2 - bi 0 * bi 1 * bj 0 * bj 1)
    let g : Fin m → Fin m → ℝ := fun i j ↦ f i j + f j i
    have hM0011 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = ∑ i : Fin m, ∑ j : Fin m, f i j := by
      simp only [M, acousticSymPart_apply, Fin.isValue, Finset.sum_mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f, w]; ring
    have hdouble : 2 * ∑ i : Fin m, ∑ j : Fin m, f i j = ∑ i : Fin m, ∑ j : Fin m, g i j := by
      have hcomm : ∑ i : Fin m, ∑ j : Fin m, f j i = ∑ i : Fin m, ∑ j : Fin m, f i j :=
        Finset.sum_comm
      have hsum : ∑ i : Fin m, ∑ j : Fin m, g i j =
          (∑ i : Fin m, ∑ j : Fin m, f i j) + (∑ i : Fin m, ∑ j : Fin m, f j i) := by
        simp_rw [g, Finset.sum_add_distrib]
      rw [hsum, hcomm]; ring
    have hgsym : ∀ i j, g i j = g j i := fun i j ↦ by simp only [g]; ring
    have hgdiag : ∀ i, g i i = 0 := fun i ↦ by simp only [g, f]; ring
    have hupper := sum_upper_triangle_symm g hgsym hgdiag
    have hg_eq : ∀ i j, g i j =
        let bi := matVec2 F (a i)
        let bj := matVec2 F (a j)
        (stiffnessParallel n (a i) bi + stiffnessTransverse n (a i) bi) *
          (stiffnessParallel n (a j) bj + stiffnessTransverse n (a j) bj) *
          (cross2 bi bj / (‖bi‖ * ‖bj‖)) ^ 2 := by
      intro i j
      have hbi : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
      have hbj : ‖matVec2 F (a j)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb j)
      dsimp only [g, f, w]; rw [cross2_def]; field_simp; ring
    rw [Matrix.det_fin_two, hM0011]
    have heq2 : ∑ i : Fin m, ∑ j : Fin m, f i j =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), g i j := by linarith
    rw [heq2]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hg_eq i j
  rw [hKdet, hMtrace, hMdet]; ring

/-- The discriminant `tr(K)^2 - 4 det(K)` equals `acousticDiscriminant n a F`. -/
theorem acousticTensor_discriminant_eq {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (acousticTensor n a F).trace ^ 2 - 4 * (acousticTensor n a F).det =
      acousticDiscriminant n a F := by
  rw [acousticTensor_trace n a F hb, acousticTensor_det n a F hb, acousticDiscriminant_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-! ### 3. Directional 7x7 Jacobian Pencil Conjugation and Characteristic Polynomial -/

/-- Block-diagonal `SO(2)` state-rotation matrix acting on
`U = (ρ, ρv₁, ρv₂, ρF₁₁, ρF₁₂, ρF₂₁, ρF₂₂)` as `1` on index `0` and `rotMat θ` on `(1, 2)`,
`(3, 5)`, and `(4, 6)`. -/
noncomputable def stateRotMat (θ : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 1
    | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => Real.cos θ
    | 1, 2 | 3, 5 | 4, 6 => Real.sin θ
    | 2, 1 | 5, 3 | 6, 4 => -Real.sin θ
    | _, _ => 0

lemma stateRotMat_def (θ : ℝ) :
    stateRotMat θ = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => 1
      | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => Real.cos θ
      | 1, 2 | 3, 5 | 4, 6 => Real.sin θ
      | 2, 1 | 5, 3 | 6, 4 => -Real.sin θ
      | _, _ => 0 := by rfl

@[simp]
lemma stateRotMat_apply (θ : ℝ) (r c : Fin 7) :
    stateRotMat θ r c = match r, c with
      | 0, 0 => 1
      | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => Real.cos θ
      | 1, 2 | 3, 5 | 4, 6 => Real.sin θ
      | 2, 1 | 5, 3 | 6, 4 => -Real.sin θ
      | _, _ => 0 := by
  rw [stateRotMat_def]; rfl

private lemma fin7_eq (x : Fin 7) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  omega

private lemma stateRotMat_mul_apply (θ : ℝ) (M : Matrix (Fin 7) (Fin 7) ℝ) (r j : Fin 7) :
    (stateRotMat θ * M) r j = match r with
      | 0 => M 0 j
      | 1 => Real.cos θ * M 1 j + Real.sin θ * M 2 j
      | 2 => -Real.sin θ * M 1 j + Real.cos θ * M 2 j
      | 3 => Real.cos θ * M 3 j + Real.sin θ * M 5 j
      | 4 => Real.cos θ * M 4 j + Real.sin θ * M 6 j
      | 5 => -Real.sin θ * M 3 j + Real.cos θ * M 5 j
      | 6 => -Real.sin θ * M 4 j + Real.cos θ * M 6 j := by
  rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_seven, stateRotMat_apply]; ring)

private lemma mul_stateRotMat_transpose_apply (θ : ℝ) (N : Matrix (Fin 7) (Fin 7) ℝ)
    (r c : Fin 7) :
    (N * (stateRotMat θ).transpose) r c = match c with
      | 0 => N r 0
      | 1 => Real.cos θ * N r 1 + Real.sin θ * N r 2
      | 2 => -Real.sin θ * N r 1 + Real.cos θ * N r 2
      | 3 => Real.cos θ * N r 3 + Real.sin θ * N r 5
      | 4 => Real.cos θ * N r 4 + Real.sin θ * N r 6
      | 5 => -Real.sin θ * N r 3 + Real.cos θ * N r 5
      | 6 => -Real.sin θ * N r 4 + Real.cos θ * N r 6 := by
  rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven, stateRotMat_apply]
     ring)

private lemma stateRotMat_transpose_eq (θ : ℝ) :
    (stateRotMat θ).transpose = stateRotMat (-θ) := by
  ext r c
  rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Matrix.transpose_apply, stateRotMat_apply, Real.cos_neg, Real.sin_neg, neg_neg]

/-- Right-orthogonality of the 7x7 state-rotation matrix: `P(θ) P(θ)ᵀ = I`. -/
theorem stateRotMat_mul_transpose (θ : ℝ) :
    stateRotMat θ * (stateRotMat θ).transpose = 1 := by
  ext r c
  have htrig := Real.cos_sq_add_sin_sq θ
  rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_stateRotMat_transpose_apply, Matrix.one_apply, stateRotMat_apply,
      Fin.reduceEq, ↓reduceIte] <;>
    first | ring1 | linear_combination htrig

/-- Left-orthogonality of the 7x7 state-rotation matrix: `P(θ)ᵀ P(θ) = I`. -/
theorem stateRotMat_transpose_mul (θ : ℝ) :
    (stateRotMat θ).transpose * stateRotMat θ = 1 := by
  have h1 : (stateRotMat (-θ)).transpose = stateRotMat θ := by
    rw [stateRotMat_transpose_eq, neg_neg]
  rw [stateRotMat_transpose_eq, ← h1, stateRotMat_mul_transpose (-θ)]

private lemma matVec2_rotMat_components (θ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    ‖matVec2 (rotMat θ * F) a‖ = ‖matVec2 F a‖ ∧
    compression a (matVec2 (rotMat θ * F) a) = compression a (matVec2 F a) ∧
    matVec2 (rotMat θ * F) a 0 = Real.cos θ * matVec2 F a 0 + Real.sin θ * matVec2 F a 1 ∧
    matVec2 (rotMat θ * F) a 1 = -Real.sin θ * matVec2 F a 0 + Real.cos θ * matVec2 F a 1 := by
  have hnorm : ‖matVec2 (rotMat θ * F) a‖ = ‖matVec2 F a‖ := by
    rw [matVec2_mul, norm_matVec2_rotMat]
  exact ⟨hnorm, by rw [compression_def, compression_def, hnorm],
    by rw [matVec2_mul, matVec2_zero, rotMat_apply, rotMat_apply],
    by rw [matVec2_mul, matVec2_one, rotMat_apply, rotMat_apply]⟩

private lemma rotMat_jac_block_poly (c s n b₀ b₁ r ξ : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hb : b₀ ^ 2 + b₁ ^ 2 = r ^ 2) :
    let b₀' := c * b₀ + s * b₁; let b₁' := -s * b₀ + c * b₁
    let a11 := b₀ * ((r ^ 2 + b₁ ^ 2) * ξ - b₀ ^ 2 * n * r)
    let a12 := -(b₁ * b₀ ^ 2 * (n * r + ξ))
    let a21 := b₁ * (b₁ ^ 2 * ξ - b₀ ^ 2 * n * r)
    let a22 := b₀ * (b₀ ^ 2 * ξ - n * b₁ ^ 2 * r)
    let b21 := -(b₀ * b₁ ^ 2 * (n * r + ξ))
    let b22 := b₁ * ((r ^ 2 + b₀ ^ 2) * ξ - b₁ ^ 2 * n * r)
    let m11 := c * a11 + s * a21; let m12 := c * a12 + s * a22
    let m21 := c * a21 + s * b21; let m22 := c * a22 + s * b22
    (c * (c * m11 + s * m21) + s * (c * m12 + s * m22) =
      b₀' * ((r ^ 2 + b₁' ^ 2) * ξ - b₀' ^ 2 * n * r)) ∧
    (-s * (c * m11 + s * m21) + c * (c * m12 + s * m22) = -(b₁' * b₀' ^ 2 * (n * r + ξ))) ∧
    (c * (-s * m11 + c * m21) + s * (-s * m12 + c * m22) =
      b₁' * (b₁' ^ 2 * ξ - b₀' ^ 2 * n * r)) ∧
    (-s * (-s * m11 + c * m21) + c * (-s * m12 + c * m22) =
      b₀' * (b₀' ^ 2 * ξ - n * b₁' ^ 2 * r)) := by
  dsimp only
  have ha11 : b₀ * ((r ^ 2 + b₁ ^ 2) * ξ - b₀ ^ 2 * n * r) =
      (2 * r ^ 2 * b₀ - b₀ ^ 3) * ξ - b₀ ^ 3 * n * r := by linear_combination b₀ * ξ * hb
  have ha21 : b₁ * (b₁ ^ 2 * ξ - b₀ ^ 2 * n * r) =
      (r ^ 2 * b₁ - b₀ ^ 2 * b₁) * ξ - b₁ * b₀ ^ 2 * n * r := by linear_combination b₁ * ξ * hb
  have ha22 : b₀ * (b₀ ^ 2 * ξ - n * b₁ ^ 2 * r) =
      (r ^ 2 * b₀ - b₀ * b₁ ^ 2) * ξ - b₀ * b₁ ^ 2 * n * r := by linear_combination b₀ * ξ * hb
  have hb22 : b₁ * ((r ^ 2 + b₀ ^ 2) * ξ - b₁ ^ 2 * n * r) =
      (2 * r ^ 2 * b₁ - b₁ ^ 3) * ξ - b₁ ^ 3 * n * r := by linear_combination b₁ * ξ * hb
  have hb' : (c * b₀ + s * b₁) ^ 2 + (-s * b₀ + c * b₁) ^ 2 = r ^ 2 := by
    linear_combination (b₀ ^ 2 + b₁ ^ 2) * hcs + hb
  rw [ha11, ha21, ha22, hb22]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 2 * r ^ 2 * (c * b₀ + s * b₁) * ξ * hcs - (c * b₀ + s * b₁) * ξ * hb'
  · ring
  · linear_combination r ^ 2 * (-s * b₀ + c * b₁) * ξ * hcs - (-s * b₀ + c * b₁) * ξ * hb'
  · linear_combination r ^ 2 * (c * b₀ + s * b₁) * ξ * hcs - (c * b₀ + s * b₁) * ξ * hb'

private lemma rotMat_jac_sum_block {m : ℕ} (θ kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin m → ℝ) :
    let c := Real.cos θ; let s := Real.sin θ
    let J11 (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := kH * ∑ i : Fin m,
      let b := matVec2 G (a i); let ξ := compression (a i) b
      w i * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * ((‖b‖ ^ 2 + b 1 ^ 2) * ξ - b 0 ^ 2 * n * ‖b‖)
    let J12 (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := -kH * ∑ i : Fin m,
      let b := matVec2 G (a i); let ξ := compression (a i) b
      w i * b 1 * b 0 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ)
    let J21 (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := kH * ∑ i : Fin m,
      let b := matVec2 G (a i); let ξ := compression (a i) b
      w i * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 1 ^ 2 * ξ - b 0 ^ 2 * n * ‖b‖)
    let J22 (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := kH * ∑ i : Fin m,
      let b := matVec2 G (a i); let ξ := compression (a i) b
      w i * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖)
    let K21 : ℝ := -kH * ∑ i : Fin m,
      let b := matVec2 F (a i); let ξ := compression (a i) b
      w i * b 0 * b 1 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ)
    let K22 : ℝ := kH * ∑ i : Fin m,
      let b := matVec2 F (a i); let ξ := compression (a i) b
      w i * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * ((‖b‖ ^ 2 + b 0 ^ 2) * ξ - b 1 ^ 2 * n * ‖b‖)
    let M11 := c * J11 F + s * J21 F; let M12 := c * J12 F + s * J22 F
    let M21 := c * J21 F + s * K21; let M22 := c * J22 F + s * K22
    (c * (c * M11 + s * M21) + s * (c * M12 + s * M22) = J11 (rotMat θ * F)) ∧
    (-s * (c * M11 + s * M21) + c * (c * M12 + s * M22) = J12 (rotMat θ * F)) ∧
    (c * (-s * M11 + c * M21) + s * (-s * M12 + c * M22) = J21 (rotMat θ * F)) ∧
    (-s * (-s * M11 + c * M21) + c * (-s * M12 + c * M22) = J22 (rotMat θ * F)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hn, hc, hb0, hb1⟩ := matVec2_rotMat_components θ F (a i); rw [hn, hc, hb0, hb1]
    set b := matVec2 F (a i); set ξ := compression (a i) b
    have hp := rotMat_jac_block_poly (Real.cos θ) (Real.sin θ) n (b 0) (b 1) ‖b‖ ξ
      (Real.cos_sq_add_sin_sq θ) (norm_sq_vec2_at b)
  · linear_combination (kH * w i * ξ ^ (n - 1) / ‖b‖ ^ 3) * hp.1
  · linear_combination (kH * w i * ξ ^ (n - 1) / ‖b‖ ^ 3) * hp.2.1
  · linear_combination (kH * w i * ξ ^ (n - 1) / ‖b‖ ^ 3) * hp.2.2.1
  · linear_combination (kH * w i * ξ ^ (n - 1) / ‖b‖ ^ 3) * hp.2.2.2

private lemma directionalPencil_rotMat_col0 {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    let c := Real.cos θ; let s := Real.sin θ
    let M := c • jacobianA kH n v₁ v₂ a F + s • jacobianB kH n v₁ v₂ a F
    (c * M 1 0 + s * M 2 0 =
      jacobianA kH n (c * v₁ + s * v₂) (-s * v₁ + c * v₂) a (rotMat θ * F) 1 0) ∧
    (-s * M 1 0 + c * M 2 0 =
      jacobianA kH n (c * v₁ + s * v₂) (-s * v₁ + c * v₂) a (rotMat θ * F) 2 0) := by
  dsimp only
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, jacobianA_def, jacobianB_def,
    Matrix.of_apply, stiffnessParallel_def, stiffnessParallelY_def]
  set s00 := ∑ i : Fin m,
    n * matVec2 F (a i) 0 ^ 2 * compression (a i) (matVec2 F (a i)) ^ (n - 1)
  set s01 := ∑ i : Fin m,
    n * (matVec2 F (a i) 0 * matVec2 F (a i) 1) * compression (a i) (matVec2 F (a i)) ^ (n - 1)
  set s11 := ∑ i : Fin m,
    n * matVec2 F (a i) 1 ^ 2 * compression (a i) (matVec2 F (a i)) ^ (n - 1)
  constructor
  · have hsum : Real.cos θ * (Real.cos θ * (kH * s00) + Real.sin θ * (kH * s01)) +
        Real.sin θ * (Real.cos θ * (kH * s01) + Real.sin θ * (kH * s11)) =
        kH * ∑ i : Fin m, n * matVec2 (rotMat θ * F) (a i) 0 ^ 2 *
          compression (a i) (matVec2 (rotMat θ * F) (a i)) ^ (n - 1) := by
      simp only [s00, s01, s11, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨_, hc, hb0, _⟩ := matVec2_rotMat_components θ F (a i); rw [hc, hb0]; ring
    linear_combination hsum
  · have hsum : -Real.sin θ * (Real.cos θ * (kH * s00) + Real.sin θ * (kH * s01)) +
        Real.cos θ * (Real.cos θ * (kH * s01) + Real.sin θ * (kH * s11)) =
        kH * ∑ i : Fin m, n * (matVec2 (rotMat θ * F) (a i) 0 * matVec2 (rotMat θ * F) (a i) 1) *
          compression (a i) (matVec2 (rotMat θ * F) (a i)) ^ (n - 1) := by
      simp only [s00, s01, s11, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨_, hc, hb0, hb1⟩ := matVec2_rotMat_components θ F (a i); rw [hc, hb0, hb1]; ring
    linear_combination hsum

private lemma directionalPencil_rotMat_row0 {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 7) :
    (stateRotMat θ * (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F) * (stateRotMat θ).transpose) 0 c =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) 0 c := by
  rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mul_stateRotMat_transpose_apply]; simp only [stateRotMat_mul_apply]
     simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, jacobianA_def, jacobianB_def,
       Matrix.of_apply]
     first | ring1 | linear_combination Real.cos_sq_add_sin_sq θ)

private lemma directionalPencil_rotMat_row3 {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 7) :
    (stateRotMat θ * (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F) * (stateRotMat θ).transpose) 3 c =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) 3 c := by
  rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mul_stateRotMat_transpose_apply]; simp only [stateRotMat_mul_apply]
     simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, jacobianA_def, jacobianB_def,
       Matrix.of_apply]
     first | ring1 | linear_combination (Real.cos θ * v₁ + Real.sin θ * v₂) *
       Real.cos_sq_add_sin_sq θ)

private lemma directionalPencil_rotMat_row4 {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 7) :
    (stateRotMat θ * (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F) * (stateRotMat θ).transpose) 4 c =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) 4 c := by
  rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mul_stateRotMat_transpose_apply]; simp only [stateRotMat_mul_apply]
     simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, jacobianA_def, jacobianB_def,
       Matrix.of_apply]
     first | ring1 | linear_combination (Real.cos θ * v₁ + Real.sin θ * v₂) *
       Real.cos_sq_add_sin_sq θ)

private lemma directionalPencil_rotMat_row5 {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 7) :
    (stateRotMat θ * (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F) * (stateRotMat θ).transpose) 5 c =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) 5 c := by
  have htrig := Real.cos_sq_add_sin_sq θ
  rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mul_stateRotMat_transpose_apply]; simp only [stateRotMat_mul_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [jacobianA_def, jacobianB_def, Matrix.of_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply]
    linear_combination (-Real.sin θ * F 0 0 + Real.cos θ * F 1 0) * htrig
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply]
    linear_combination -(Real.cos θ * F 0 0 + Real.sin θ * F 1 0) * htrig
  · ring
  · ring
  · linear_combination (Real.cos θ * v₁ + Real.sin θ * v₂) * htrig
  · ring

private lemma directionalPencil_rotMat_row6 {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 7) :
    (stateRotMat θ * (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F) * (stateRotMat θ).transpose) 6 c =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) 6 c := by
  have htrig := Real.cos_sq_add_sin_sq θ
  rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mul_stateRotMat_transpose_apply]; simp only [stateRotMat_mul_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [jacobianA_def, jacobianB_def, Matrix.of_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply]
    linear_combination (-Real.sin θ * F 0 1 + Real.cos θ * F 1 1) * htrig
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply]
    linear_combination -(Real.cos θ * F 0 1 + Real.sin θ * F 1 1) * htrig
  · ring
  · ring
  · ring
  · linear_combination (Real.cos θ * v₁ + Real.sin θ * v₂) * htrig

private lemma directionalPencil_rotMat_row12 {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 7) :
    ((stateRotMat θ * (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F) * (stateRotMat θ).transpose) 1 c =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) 1 c) ∧
    ((stateRotMat θ * (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F) * (stateRotMat θ).transpose) 2 c =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) 2 c) := by
  have htrig := Real.cos_sq_add_sin_sq θ
  have hcol0 := directionalPencil_rotMat_col0 θ kH n v₁ v₂ a F
  have hblk0 := rotMat_jac_sum_block θ kH n a F (fun i ↦ a i 0)
  have hblk1 := rotMat_jac_sum_block θ kH n a F (fun i ↦ a i 1)
  have hA25 : ∀ G : Matrix (Fin 2) (Fin 2) ℝ, jacA25 kH n a G = kH * ∑ i : Fin m,
      let b := matVec2 G (a i); let ξ := compression (a i) b
      a i 1 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * ((‖b‖ ^ 2 + b 1 ^ 2) * ξ - b 0 ^ 2 * n * ‖b‖) := by
    intro G; rw [jacA25_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hA35 : ∀ G : Matrix (Fin 2) (Fin 2) ℝ, jacA35 kH n a G = kH * ∑ i : Fin m,
      let b := matVec2 G (a i); let ξ := compression (a i) b
      a i 1 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 1 ^ 2 * ξ - b 0 ^ 2 * n * ‖b‖) := by
    intro G; rw [jacA35_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hB37 : jacB37 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i); let ξ := compression (a i) b
      a i 1 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * ((‖b‖ ^ 2 + b 0 ^ 2) * ξ - b 1 ^ 2 * n * ‖b‖) := by
    rw [jacB37_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  constructor
  · rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [mul_stateRotMat_transpose_apply, stateRotMat_mul_apply]; exact hcol0.1
    all_goals
      simp only [mul_stateRotMat_transpose_apply]; simp only [stateRotMat_mul_apply]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [jacobianA_def, jacobianB_def, Matrix.of_apply]
    · linear_combination 2 * (Real.cos θ * v₁ + Real.sin θ * v₂) * htrig
    · ring
    · simp only [jacA24_def, jacA26_def, jacA34_def, jacA36_def, jacB34_def, jacB36_def]
      exact hblk0.1
    · simp only [hA25, jacA27_def, hA35, jacA37_def, jacB35_def, hB37]; exact hblk1.1
    · simp only [jacA24_def, jacA26_def, jacA34_def, jacA36_def, jacB34_def, jacB36_def]
      exact hblk0.2.1
    · simp only [hA25, jacA27_def, hA35, jacA37_def, jacB35_def, hB37]; exact hblk1.2.1
  · rcases fin7_eq c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [mul_stateRotMat_transpose_apply, stateRotMat_mul_apply]; exact hcol0.2
    all_goals
      simp only [mul_stateRotMat_transpose_apply]; simp only [stateRotMat_mul_apply]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [jacobianA_def, jacobianB_def, Matrix.of_apply]
    · linear_combination (-Real.sin θ * v₁ + Real.cos θ * v₂) * htrig
    · linear_combination (Real.cos θ * v₁ + Real.sin θ * v₂) * htrig
    · simp only [jacA24_def, jacA26_def, jacA34_def, jacA36_def, jacB34_def, jacB36_def]
      exact hblk0.2.2.1
    · simp only [hA25, jacA27_def, hA35, jacA37_def, jacB35_def, hB37]; exact hblk1.2.2.1
    · simp only [jacA24_def, jacA26_def, jacA34_def, jacA36_def, jacB34_def, jacB36_def]
      exact hblk0.2.2.2
    · simp only [hA25, jacA27_def, hA35, jacA37_def, jacB35_def, hB37]; exact hblk1.2.2.2

/-- Conjugating the 7x7 directional Jacobian pencil `cos θ • A + sin θ • B` by `stateRotMat θ`
yields the `x`-direction Jacobian `jacobianA` at rotated velocity and deformation gradient. -/
theorem directionalPencil_rotMat_eq {m : ℕ} (θ kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    stateRotMat θ *
        (Real.cos θ • jacobianA kH n v₁ v₂ a F + Real.sin θ • jacobianB kH n v₁ v₂ a F) *
        (stateRotMat θ).transpose =
      jacobianA kH n (Real.cos θ * v₁ + Real.sin θ * v₂)
        (-Real.sin θ * v₁ + Real.cos θ * v₂) a (rotMat θ * F) := by
  ext r c
  rcases fin7_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact directionalPencil_rotMat_row0 θ kH n v₁ v₂ a F c
  · exact (directionalPencil_rotMat_row12 θ kH n v₁ v₂ a F c).1
  · exact (directionalPencil_rotMat_row12 θ kH n v₁ v₂ a F c).2
  · exact directionalPencil_rotMat_row3 θ kH n v₁ v₂ a F c
  · exact directionalPencil_rotMat_row4 θ kH n v₁ v₂ a F c
  · exact directionalPencil_rotMat_row5 θ kH n v₁ v₂ a F c
  · exact directionalPencil_rotMat_row6 θ kH n v₁ v₂ a F c

/-- Characteristic polynomial factorization of the 7x7 directional Jacobian pencil
`cos θ • jacobianA + sin θ • jacobianB` in terms of `directionalAcousticTensor`. -/
theorem charpoly_directionalPencil {m : ℕ} (θ kH : ℝ) {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (Real.cos θ • jacobianA kH n v₁ v₂ a F +
      Real.sin θ • jacobianB kH n v₁ v₂ a F).charpoly =
      (Polynomial.X - Polynomial.C (Real.cos θ * v₁ + Real.sin θ * v₂)) ^ 3 *
        ((kH • directionalAcousticTensor θ n a F).charpoly.comp
          ((Polynomial.X - Polynomial.C (Real.cos θ * v₁ + Real.sin θ * v₂)) ^ 2)) := by
  set M := Real.cos θ • jacobianA kH n v₁ v₂ a F + Real.sin θ • jacobianB kH n v₁ v₂ a F
  have hMchar : M.charpoly =
      (stateRotMat θ * M * (stateRotMat θ).transpose).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, stateRotMat_transpose_mul, Matrix.one_mul]
  have hb' : ∀ i, matVec2 (rotMat θ * F) (a i) ≠ 0 := fun i ↦ by
    rw [matVec2_mul, ← norm_ne_zero_iff, norm_matVec2_rotMat, norm_ne_zero_iff]
    exact hb i
  have hKchar : (kH • acousticTensor n a (rotMat θ * F)).charpoly =
      (kH • directionalAcousticTensor θ n a F).charpoly := by
    rw [acousticTensor_rotMat_eq, ← Matrix.smul_mul, ← Matrix.mul_smul,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, rotMat_transpose_mul, Matrix.one_mul]
  rw [hMchar, directionalPencil_rotMat_eq, charpoly_jacobianA kH hn _ _ a (rotMat θ * F) hb',
    hKchar]

end Papers.arxiv_2610_31738
