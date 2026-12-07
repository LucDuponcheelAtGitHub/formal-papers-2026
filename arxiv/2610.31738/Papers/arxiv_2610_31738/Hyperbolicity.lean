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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2610_31738.AcousticTensor
public import Papers.arxiv_2610_31738.Defs
public import Papers.arxiv_2610_31738.SpectralDefs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Hyperbolicity Analysis, Eigenstructure, and Isotropic Wave Speeds

Formalization of Sections 3.1–3.3 (1-, 2-, 3-, and general `m`-contact hyperbolicity) and
Section 4.2 (isotropic `F^{1/6}` sound-speed scaling) of `arXiv:2610.31738v2`.

## Main declarations
- `Papers.«arxiv-2610.31738».acousticDiscriminant_eq_sum_squares`,
  `Papers.«arxiv-2610.31738».acousticDiscriminant_nonneg`: sum-of-squares hyperbolicity bound.
- `Papers.«arxiv-2610.31738».charpoly_jacobianA_splits_explicit`,
  `Papers.«arxiv-2610.31738».acousticEigenvalue_is_charpoly_root`: general splitting of `A(U)`.
- `Papers.«arxiv-2610.31738».one_contact_eigenvalues`,
  `Papers.«arxiv-2610.31738».one_contact_eigenvectors`,
  `Papers.«arxiv-2610.31738».one_contact_polarizations`: 1-contact spectral analysis.
- `Papers.«arxiv-2610.31738».two_contact_eigenvalues`,
  `Papers.«arxiv-2610.31738».two_contact_unstable_rotation`,
  `Papers.«arxiv-2610.31738».two_contact_orthogonal_eigenvalues`: 2-contact hyperbolicity analysis.
- `Papers.«arxiv-2610.31738».isotropic_hex_stiffness_sums`,
  `Papers.«arxiv-2610.31738».isotropic_hex_eigenvalues_eq`,
  `Papers.«arxiv-2610.31738».isotropic_hex_hyperbolicity_thresholds`,
  `Papers.«arxiv-2610.31738».stiffnessParallel_lt_stiffnessTransverse_iff`: 3-contact isotropic
  hexagonal thresholds.
- `Papers.«arxiv-2610.31738».isotropicWaveSpeed_ratio`,
  `Papers.«arxiv-2610.31738».isotropicWaveSpeed_power_law`: `c_L = √3 * c_T` and `F^{1/6}` scaling.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), lines 579–826, 986–1005.

## Formalization notes
- See `Papers/arxiv-2610.31738/README.md` (`## Formalization Notes`) and
  `disproof_one_contact_transverse_prose_ratio` in `Papers/arxiv-2610.31738/SpectralAppendix.lean`
  for the prose ratio discrepancy at `main_text.tex:658`.
-/

public section

namespace Papers.arxiv_2610_31738

open Polynomial
open scoped InnerProductSpace

private lemma norm_sq_vec2 (b : EuclideanSpace ℝ (Fin 2)) : b 0 ^ 2 + b 1 ^ 2 = ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]

private lemma inner_vec2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma cross2_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 u v ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [cross2_def, inner_vec2, ← norm_sq_vec2 u, ← norm_sq_vec2 v]; ring

private lemma rpow_eq_sub_one_mul {x : ℝ} (hx : 0 < x) (n : ℝ) : x ^ n = x ^ (n - 1) * x := by
  nth_rw 1 [show n = (n - 1) + 1 by ring]; rw [Real.rpow_add hx, Real.rpow_one]

private lemma compression_rpow_eq_sub_one_mul {n : ℝ} (hn : n ≠ 0)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    compression a b ^ n = compression a b ^ (n - 1) * compression a b := by
  by_cases hc : compression a b = 0
  · rw [hc, Real.zero_rpow hn, mul_zero]
  · exact rpow_eq_sub_one_mul (lt_of_le_of_ne
      (by rw [compression_def]; exact le_max_right _ _) (Ne.symm hc)) n

private lemma complex_sqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  simp [show (r + r) / 2 = r by ring]

private lemma complex_sqrt_ofReal_neg {r : ℝ} (hr : r ≤ 0) :
    Complex.sqrt (r : ℂ) = Complex.I * (Real.sqrt (-r) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hr]
  simp [show (-r - r) / 2 = -r by ring]; ring

private lemma complex_sqrt_ofReal_im_eq_zero_iff (r : ℝ) :
    (Complex.sqrt (r : ℂ)).im = 0 ↔ 0 ≤ r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [complex_sqrt_ofReal_nonneg hr]; simp [hr]
  · rw [complex_sqrt_ofReal_neg hr.le]
    simp [not_le.mpr hr, (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne']

private lemma complex_sqrt_ofReal_mul_nonneg {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    Complex.sqrt ((p * q : ℝ) : ℂ) = (Real.sqrt p : ℂ) * Complex.sqrt (q : ℂ) := by
  rcases le_or_gt 0 q with hq | hq
  · rw [complex_sqrt_ofReal_nonneg (mul_nonneg hp hq), complex_sqrt_ofReal_nonneg hq,
      Real.sqrt_mul hp q, Complex.ofReal_mul]
  · rw [complex_sqrt_ofReal_neg (mul_nonpos_of_nonneg_of_nonpos hp hq.le),
      complex_sqrt_ofReal_neg hq.le, show -(p * q) = p * (-q) by ring, Real.sqrt_mul hp (-q),
      Complex.ofReal_mul]; ring

/-! ### 1. Sum-of-Squares Discriminant Non-Negativity (Eq. 801) -/

/-- Sum-of-squares decomposition of `acousticDiscriminant` for any `m` contact directions. -/
theorem acousticDiscriminant_eq_sum_squares {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    acousticDiscriminant n a F =
      (∑ i : Fin m,
        let b := matVec2 F (a i)
        (1 - 2 * (b 1 ^ 2 / ‖b‖ ^ 2)) *
          (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b)) ^ 2 +
        4 * (∑ i : Fin m,
          let b := matVec2 F (a i)
          (b 0 * b 1 / ‖b‖ ^ 2) *
            (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b)) ^ 2 := by
  rw [← acousticTensor_discriminant_eq n a F hb]; let K := acousticTensor n a F
  have hoff : K 0 1 = ∑ i : Fin m, let b := matVec2 F (a i)
      (b 0 * b 1 / ‖b‖ ^ 2) * (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) := by
    simp only [K, acousticTensor_apply, acousticSymPart_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, sub_zero]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsym : K 1 0 = K 0 1 := by
    rw [hoff]; simp only [K, acousticTensor_apply, acousticSymPart_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, sub_zero]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiag : K 0 0 - K 1 1 = ∑ i : Fin m, let b := matVec2 F (a i)
      (1 - 2 * (b 1 ^ 2 / ‖b‖ ^ 2)) *
        (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) := by
    simp only [K, acousticTensor_apply, acousticSymPart_apply, Fin.isValue, ↓reduceIte,
      sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb_ne : ‖matVec2 F (a i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
    have hnv := norm_sq_vec2 (matVec2 F (a i)); field_simp; linear_combination
      (stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i))) * hnv
  rw [show K.trace ^ 2 - 4 * K.det = (K 0 0 - K 1 1) ^ 2 + 4 * (K 0 1 * K 1 0) by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; simp; ring, hsym, hdiag, hoff]; ring

/-- Non-negativity of `acousticDiscriminant` for any `m` nonzero deformed contact vectors. -/
theorem acousticDiscriminant_nonneg {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) : 0 ≤ acousticDiscriminant n a F := by
  rw [acousticDiscriminant_eq_sum_squares n a F hb]; positivity

/-! ### 2. General `m`-Contact Eigenvalues and Characteristic Polynomial Splitting (Eq. 752) -/

private lemma charpoly_scaled_acousticTensor_complex {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    (kH • acousticTensor n a F).charpoly.map Complex.ofRealHom =
      (X - C (((kH / 2 : ℝ) * ((acousticTensor n a F).trace +
          Real.sqrt (acousticDiscriminant n a F)) : ℝ) : ℂ)) *
        (X - C (((kH / 2 : ℝ) * ((acousticTensor n a F).trace -
          Real.sqrt (acousticDiscriminant n a F)) : ℝ) : ℂ)) := by
  set K := acousticTensor n a F; set T := K.trace; set D := K.det
  set S := Real.sqrt (acousticDiscriminant n a F)
  have hdisc : S ^ 2 = T ^ 2 - 4 * D := by
    dsimp only [S, T, D, K]
    rw [Real.sq_sqrt (acousticDiscriminant_nonneg n a F hb),
      acousticTensor_discriminant_eq n a F hb]
  rw [Matrix.charpoly_fin_two (kH • K), show (kH • K).trace = kH * T by
      simp only [T, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.smul_apply,
        smul_eq_mul]; ring,
    show (kH • K).det = kH ^ 2 * D by
      simp only [D, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]; ring]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  change X ^ 2 - C ((kH * T : ℝ) : ℂ) * X + C ((kH ^ 2 * D : ℝ) : ℂ) = _
  rw [show ((kH * T : ℝ) : ℂ) = ((kH / 2 * (T + S) : ℝ) : ℂ) + ((kH / 2 * (T - S) : ℝ) : ℂ)
      by push_cast; ring,
    show ((kH ^ 2 * D : ℝ) : ℂ) = ((kH / 2 * (T + S) : ℝ) : ℂ) * ((kH / 2 * (T - S) : ℝ) : ℂ)
      by rw [← Complex.ofReal_mul, show (kH / 2 * (T + S)) * (kH / 2 * (T - S)) =
        kH ^ 2 / 4 * (T ^ 2 - S ^ 2) by ring, hdisc]; push_cast; ring, C_add, C_mul]; ring

/-- Explicit complex factorization of `(jacobianA ...).map Complex.ofReal` into linear factors. -/
theorem charpoly_jacobianA_splits_explicit {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).charpoly =
      (X - C (v₁ : ℂ)) ^ 3 *
        ∏ s₁ ∈ ({-1, 1} : Finset ℝ), ∏ s₂ ∈ ({-1, 1} : Finset ℝ),
          (X - C (acousticEigenvalue kH n v₁ a F s₁ s₂)) := by
  change ((jacobianA kH n v₁ v₂ a F).map Complex.ofRealHom).charpoly = _
  rw [Matrix.charpoly_map, charpoly_jacobianA kH hn v₁ v₂ a F hb]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_comp, charpoly_scaled_acousticTensor_complex kH n a F hb,
    mul_comp, sub_comp, X_comp, C_comp, show Complex.ofRealHom v₁ = (v₁ : ℂ) from rfl]
  let r₁ : ℂ := ((kH / 2 : ℝ) * ((acousticTensor n a F).trace +
    Real.sqrt (acousticDiscriminant n a F)) : ℝ)
  let r₂ : ℂ := ((kH / 2 : ℝ) * ((acousticTensor n a F).trace -
    Real.sqrt (acousticDiscriminant n a F)) : ℝ)
  have heig : ∀ s₁ s₂ : ℝ, acousticEigenvalue kH n v₁ a F s₁ s₂ = (v₁ : ℂ) + (s₁ : ℂ) *
      Complex.sqrt (((kH / 2 : ℝ) * ((acousticTensor n a F).trace +
        s₂ * Real.sqrt (acousticDiscriminant n a F)) : ℝ) : ℂ) :=
    fun s₁ s₂ ↦ by rw [acousticEigenvalue_def, acousticTensor_trace n a F hb]
  simp only [Finset.prod_pair (by norm_num : (-1 : ℝ) ≠ 1), heig, Complex.ofReal_neg,
    Complex.ofReal_one, neg_one_mul, one_mul, ← sub_eq_add_neg, C_add, C_neg]
  change _ = (X - C (v₁ : ℂ)) ^ 3 * (((X - (C (v₁ : ℂ) - C (Complex.sqrt r₂))) *
    (X - (C (v₁ : ℂ) - C (Complex.sqrt r₁)))) * ((X - (C (v₁ : ℂ) + C (Complex.sqrt r₂))) *
    (X - (C (v₁ : ℂ) + C (Complex.sqrt r₁)))))
  rw [show C r₁ = C (Complex.sqrt r₁) ^ 2 by rw [← C_pow, Complex.sq_sqrt],
    show C r₂ = C (Complex.sqrt r₂) ^ 2 by rw [← C_pow, Complex.sq_sqrt]]; ring

/-- Every `acousticEigenvalue kH n v₁ a F s₁ s₂` with `s₁, s₂ ∈ {-1, 1}` is a root of the
complexified characteristic polynomial of `jacobianA`. -/
theorem acousticEigenvalue_is_charpoly_root {m : ℕ} (kH : ℝ) {n : ℝ} (hn : n ≠ 0)
    (v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ ({-1, 1} : Finset ℝ)) (hs₂ : s₂ ∈ ({-1, 1} : Finset ℝ)) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).charpoly.IsRoot
      (acousticEigenvalue kH n v₁ a F s₁ s₂) := by
  rw [charpoly_jacobianA_splits_explicit kH hn v₁ v₂ a F hb, Polynomial.IsRoot,
    Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero hs₁
    (by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hs₂ (by simp)), mul_zero]

/-! ### 3. One Direction of Contact (Eqs. 584, 638, 641) -/

/-- The 7 eigenvalues of `jacobianA` for one active contact (`m = 1`), ordered as in Eq. (584). -/
noncomputable def oneContactEigenvalue (kH n v₁ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : Fin 7 → ℂ :=
  let b₁ := matVec2 F (a 0); let a₁ := stiffnessParallel n (a 0) b₁
  let b₁_tr := stiffnessTransverse n (a 0) b₁
  ![(v₁ : ℂ), (v₁ : ℂ), (v₁ : ℂ),
    (v₁ : ℂ) + Complex.sqrt ((kH * a₁ : ℝ) : ℂ), (v₁ : ℂ) - Complex.sqrt ((kH * a₁ : ℝ) : ℂ),
    (v₁ : ℂ) + Complex.sqrt ((-kH * b₁_tr : ℝ) : ℂ),
    (v₁ : ℂ) - Complex.sqrt ((-kH * b₁_tr : ℝ) : ℂ)]

lemma oneContactEigenvalue_def (kH n v₁ : ℝ) (a : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    oneContactEigenvalue kH n v₁ a F =
      let b₁ := matVec2 F (a 0); let a₁ := stiffnessParallel n (a 0) b₁
      let b₁_tr := stiffnessTransverse n (a 0) b₁
      ![(v₁ : ℂ), (v₁ : ℂ), (v₁ : ℂ), (v₁ : ℂ) + Complex.sqrt ((kH * a₁ : ℝ) : ℂ),
        (v₁ : ℂ) - Complex.sqrt ((kH * a₁ : ℝ) : ℂ),
        (v₁ : ℂ) + Complex.sqrt ((-kH * b₁_tr : ℝ) : ℂ),
        (v₁ : ℂ) - Complex.sqrt ((-kH * b₁_tr : ℝ) : ℂ)] := by rfl

/-- Exact 7x7 right-eigenvector matrix for one contact direction (`Eq. 638`). -/
noncomputable def oneContactEigenvectorMatrix (kH n v₁ v₂ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 7) (Fin 7) ℂ :=
  let a0 := a 0; let b₁ := matVec2 F a0
  let a₁ := stiffnessParallel n a0 b₁; let b₁_tr := stiffnessTransverse n a0 b₁
  let rtA := Complex.sqrt ((kH * a₁ : ℝ) : ℂ); let rtB := Complex.sqrt ((-kH * b₁_tr : ℝ) : ℂ)
  let rA : ℂ := ((b₁ 1 / b₁ 0 : ℝ) : ℂ); let rB : ℂ := ((b₁ 0 / b₁ 1 : ℝ) : ℂ)
  let pA : ℂ := ((F 1 0 - (b₁ 1 / b₁ 0) * F 0 0 : ℝ) : ℂ)
  let qA : ℂ := ((F 1 1 - (b₁ 1 / b₁ 0) * F 0 1 : ℝ) : ℂ)
  let pB : ℂ := (((b₁ 0 / b₁ 1) * F 0 0 + F 1 0 : ℝ) : ℂ)
  let qB : ℂ := (((b₁ 0 / b₁ 1) * F 0 1 + F 1 1 : ℝ) : ℂ)
  !![(1 : ℂ), 0, 0, 1, 1, 1, 1;
     (v₁ : ℂ), 0, 0, (v₁ : ℂ) + rtA, (v₁ : ℂ) - rtA, (v₁ : ℂ) + rtB, (v₁ : ℂ) - rtB;
     (v₂ : ℂ), 0, 0, (v₂ : ℂ) + rA * rtA, (v₂ : ℂ) - rA * rtA,
       (v₂ : ℂ) - rB * rtB, (v₂ : ℂ) + rB * rtB;
     ((b₁ 0 * a₁ / (a0 0 * (a₁ - b₁_tr)) : ℝ) : ℂ), 0, -(a0 1 : ℂ), 0, 0, 0, 0;
     0, 0, (a0 0 : ℂ), 0, 0, 0, 0;
     0, -(a0 1 : ℂ), 0, pA, pA, pB, pB;
     ((b₁ 1 * a₁ / (a0 1 * (a₁ - b₁_tr)) : ℝ) : ℂ), (a0 0 : ℂ), 0, qA, qA, qB, qB]

lemma oneContactEigenvectorMatrix_def (kH n v₁ v₂ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    oneContactEigenvectorMatrix kH n v₁ v₂ a F =
      let a0 := a 0; let b₁ := matVec2 F a0
      let a₁ := stiffnessParallel n a0 b₁; let b₁_tr := stiffnessTransverse n a0 b₁
      let rtA := Complex.sqrt ((kH * a₁ : ℝ) : ℂ); let rtB := Complex.sqrt ((-kH * b₁_tr : ℝ) : ℂ)
      let rA : ℂ := ((b₁ 1 / b₁ 0 : ℝ) : ℂ); let rB : ℂ := ((b₁ 0 / b₁ 1 : ℝ) : ℂ)
      let pA : ℂ := ((F 1 0 - (b₁ 1 / b₁ 0) * F 0 0 : ℝ) : ℂ)
      let qA : ℂ := ((F 1 1 - (b₁ 1 / b₁ 0) * F 0 1 : ℝ) : ℂ)
      let pB : ℂ := (((b₁ 0 / b₁ 1) * F 0 0 + F 1 0 : ℝ) : ℂ)
      let qB : ℂ := (((b₁ 0 / b₁ 1) * F 0 1 + F 1 1 : ℝ) : ℂ)
      !![(1 : ℂ), 0, 0, 1, 1, 1, 1;
         (v₁ : ℂ), 0, 0, (v₁ : ℂ) + rtA, (v₁ : ℂ) - rtA, (v₁ : ℂ) + rtB, (v₁ : ℂ) - rtB;
         (v₂ : ℂ), 0, 0, (v₂ : ℂ) + rA * rtA, (v₂ : ℂ) - rA * rtA,
           (v₂ : ℂ) - rB * rtB, (v₂ : ℂ) + rB * rtB;
         ((b₁ 0 * a₁ / (a0 0 * (a₁ - b₁_tr)) : ℝ) : ℂ), 0, -(a0 1 : ℂ), 0, 0, 0, 0;
         0, 0, (a0 0 : ℂ), 0, 0, 0, 0;
         0, -(a0 1 : ℂ), 0, pA, pA, pB, pB;
         ((b₁ 1 * a₁ / (a0 1 * (a₁ - b₁_tr)) : ℝ) : ℂ), (a0 0 : ℂ), 0, qA, qA, qB, qB] := by rfl

/-- Single-direction acoustic eigenvalues (Eq. 584): real longitudinal pair (`s₂ = 1`) and
complex-conjugate transverse pair (`s₂ = -1`). -/
theorem one_contact_eigenvalues {kH n v₁ : ℝ} (hkH : 0 < kH) (hn : 0 < n)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : matVec2 F (a 0) ≠ 0) (hξ : 0 < compression (a 0) (matVec2 F (a 0))) :
    let b₁ := matVec2 F (a 0); let ξ₁ := compression (a 0) b₁
    (∀ s₁ : ℝ, acousticEigenvalue kH n v₁ a F s₁ 1 =
      (v₁ : ℂ) + (s₁ : ℂ) * ((|b₁ 0| * Real.sqrt (n * kH * ξ₁ ^ (n - 1)) : ℝ) : ℂ)) ∧
    (∀ s₁ : ℝ, acousticEigenvalue kH n v₁ a F s₁ (-1) =
      (v₁ : ℂ) + (s₁ : ℂ) * (((|b₁ 0| : ℝ) : ℂ) *
        Complex.sqrt (((-kH / ‖b₁‖ * ξ₁ ^ n : ℝ) : ℂ)))) ∧
    (0 ≤ b₁ 0 → ∀ s₁ : ℝ,
      acousticEigenvalue kH n v₁ a F s₁ 1 =
        (v₁ : ℂ) + (s₁ : ℂ) * ((b₁ 0 * Real.sqrt (n * kH * ξ₁ ^ (n - 1)) : ℝ) : ℂ) ∧
      acousticEigenvalue kH n v₁ a F s₁ (-1) =
        (v₁ : ℂ) + (s₁ : ℂ) * ((b₁ 0 : ℂ) *
          Complex.sqrt (((-kH / ‖b₁‖ * ξ₁ ^ n : ℝ) : ℂ)))) ∧
    ({acousticEigenvalue kH n v₁ a F (-1) 1, acousticEigenvalue kH n v₁ a F 1 1} : Set ℂ) =
      {(v₁ : ℂ) - ((b₁ 0 * Real.sqrt (n * kH * ξ₁ ^ (n - 1)) : ℝ) : ℂ),
       (v₁ : ℂ) + ((b₁ 0 * Real.sqrt (n * kH * ξ₁ ^ (n - 1)) : ℝ) : ℂ)} ∧
    ({acousticEigenvalue kH n v₁ a F (-1) (-1),
        acousticEigenvalue kH n v₁ a F 1 (-1)} : Set ℂ) =
      {(v₁ : ℂ) - (b₁ 0 : ℂ) * Complex.sqrt (((-kH / ‖b₁‖ * ξ₁ ^ n : ℝ) : ℂ)),
       (v₁ : ℂ) + (b₁ 0 : ℂ) * Complex.sqrt (((-kH / ‖b₁‖ * ξ₁ ^ n : ℝ) : ℂ))} ∧
    (∀ s₁ : ℝ, (acousticEigenvalue kH n v₁ a F s₁ 1).im = 0) ∧
    (b₁ 0 ≠ 0 → ∀ s₁ ∈ ({-1, 1} : Finset ℝ),
      (acousticEigenvalue kH n v₁ a F s₁ (-1)).im ≠ 0) := by
  dsimp only; let b₁ := matVec2 F (a 0); let ξ₁ := compression (a 0) b₁
  let A₁ := stiffnessParallel n (a 0) b₁; let B₁ := stiffnessTransverse n (a 0) b₁
  have hbn : 0 < ‖b₁‖ := norm_pos_iff.mpr hb
  have hA₁ : A₁ = n * b₁ 0 ^ 2 * ξ₁ ^ (n - 1) := stiffnessParallel_def n (a 0) b₁
  have hB₁ : B₁ = b₁ 0 ^ 2 / ‖b₁‖ * ξ₁ ^ n := stiffnessTransverse_def n (a 0) b₁
  have hsqrt_disc : Real.sqrt (acousticDiscriminant n a F) = A₁ + B₁ := by
    rw [acousticDiscriminant_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.sum_singleton, show ({(0 : Fin 1)} : Finset (Fin 1)).filter
        (fun j : Fin 1 ↦ (0 : Fin 1) < j) = ∅ by decide, Finset.sum_empty, mul_zero, sub_zero,
      Real.sqrt_sq (add_nonneg (by rw [stiffnessParallel_def]; positivity)
        (by rw [stiffnessTransverse_def]; positivity))]
  have hpos : ∀ s₁ : ℝ, acousticEigenvalue kH n v₁ a F s₁ 1 =
      (v₁ : ℂ) + (s₁ : ℂ) * ((|b₁ 0| * Real.sqrt (n * kH * ξ₁ ^ (n - 1)) : ℝ) : ℂ) := fun s₁ ↦ by
    rw [acousticEigenvalue_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hsqrt_disc, show (kH / 2 : ℝ) * ((A₁ - B₁) + 1 * (A₁ + B₁)) =
        b₁ 0 ^ 2 * (n * kH * ξ₁ ^ (n - 1)) by rw [hA₁]; ring,
      complex_sqrt_ofReal_nonneg (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
  have hneg : ∀ s₁ : ℝ, acousticEigenvalue kH n v₁ a F s₁ (-1) = (v₁ : ℂ) + (s₁ : ℂ) *
      (((|b₁ 0| : ℝ) : ℂ) * Complex.sqrt (((-kH / ‖b₁‖ * ξ₁ ^ n : ℝ) : ℂ))) := fun s₁ ↦ by
    rw [acousticEigenvalue_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hsqrt_disc, show (kH / 2 : ℝ) * ((A₁ - B₁) + (-1) * (A₁ + B₁)) =
        b₁ 0 ^ 2 * (-kH / ‖b₁‖ * ξ₁ ^ n) by rw [hB₁]; ring,
      complex_sqrt_ofReal_mul_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hset : ∀ c : ℂ, ({(v₁ : ℂ) + ((-1 : ℝ) : ℂ) * (((|b₁ 0| : ℝ) : ℂ) * c),
        (v₁ : ℂ) + ((1 : ℝ) : ℂ) * (((|b₁ 0| : ℝ) : ℂ) * c)} : Set ℂ) =
      {(v₁ : ℂ) - (b₁ 0 : ℂ) * c, (v₁ : ℂ) + (b₁ 0 : ℂ) * c} := fun c ↦ by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_mul, one_mul, sub_eq_add_neg]
    rcases le_or_gt 0 (b₁ 0) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; simp only [Complex.ofReal_neg, neg_mul, neg_neg]; tauto
  refine ⟨hpos, hneg, fun hb0 s₁ ↦ by rw [hpos, hneg, abs_of_nonneg hb0]; exact ⟨rfl, rfl⟩,
    by simpa only [hpos, Complex.ofReal_mul] using hset (Real.sqrt (n * kH * ξ₁ ^ (n - 1)) : ℂ),
    by simpa only [hneg] using hset (Complex.sqrt (((-kH / ‖b₁‖ * ξ₁ ^ n : ℝ) : ℂ))),
    fun s₁ ↦ by rw [hpos s₁]; simp, fun hb0 s₁ hs₁ ↦ ?_⟩
  have hrad : 0 < kH / ‖b₁‖ * ξ₁ ^ n := mul_pos (div_pos hkH hbn) (Real.rpow_pos_of_pos hξ n)
  rw [hneg s₁, show -kH / ‖b₁‖ * ξ₁ ^ n = -(kH / ‖b₁‖ * ξ₁ ^ n) by ring,
    complex_sqrt_ofReal_neg (by linarith), neg_neg]
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_zero, add_zero, zero_mul, one_mul]
  have hs₁_ne : s₁ ≠ 0 := by
    rcases (by simpa using hs₁ : s₁ = -1 ∨ s₁ = 1) with rfl | rfl <;> norm_num
  exact mul_ne_zero hs₁_ne (mul_ne_zero (abs_ne_zero.mpr hb0) (Real.sqrt_pos.mpr hrad).ne')

private lemma jacobianA_map_mulVec_eq {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 7 → ℂ) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec v = ![v 1,
      (kH : ℂ) * ((∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)) : ℝ) : ℂ) * v 0 -
        (v₁ : ℂ) ^ 2 * v 0 + 2 * (v₁ : ℂ) * v 1 + (jacA24 kH n a F : ℂ) * v 3 +
        (jacA25 kH n a F : ℂ) * v 4 + (jacA26 kH n a F : ℂ) * v 5 +
        (jacA27 kH n a F : ℂ) * v 6,
      (kH : ℂ) * ((∑ i : Fin m, let b := matVec2 F (a i)
          n * (b 0 * b 1) * compression (a i) b ^ (n - 1) : ℝ) : ℂ) * v 0 -
        (v₁ : ℂ) * (v₂ : ℂ) * v 0 + (v₂ : ℂ) * v 1 + (v₁ : ℂ) * v 2 +
        (jacA34 kH n a F : ℂ) * v 3 + (jacA35 kH n a F : ℂ) * v 4 +
        (jacA36 kH n a F : ℂ) * v 5 + (jacA37 kH n a F : ℂ) * v 6,
      (v₁ : ℂ) * v 3, (v₁ : ℂ) * v 4,
      ((F 0 0 : ℂ) * (v₂ : ℂ) - (F 1 0 : ℂ) * (v₁ : ℂ)) * v 0 + (F 1 0 : ℂ) * v 1 -
        (F 0 0 : ℂ) * v 2 + (v₁ : ℂ) * v 5,
      ((F 0 1 : ℂ) * (v₂ : ℂ) - (F 1 1 : ℂ) * (v₁ : ℂ)) * v 0 + (F 1 1 : ℂ) * v 1 -
        (F 0 1 : ℂ) * v 2 + (v₁ : ℂ) * v 6] := by
  ext r; rw [jacobianA_def]
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven]; all_goals ring

private lemma fin7_ext {α : Type*} {u v : Fin 7 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) (h6 : u 6 = v 6) :
    u = v := by ext r; fin_cases r <;> assumption

private lemma jacA_lincomb_one (kH n : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) :
    let a0 := a 0; let b := matVec2 F a0; let ξ := compression a0 b
    jacA26 kH n a F * u + jacA27 kH n a F * v =
      (-kH * (b 1 * b 0 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ))) * (a0 0 * u + a0 1 * v) ∧
    jacA36 kH n a F * u + jacA37 kH n a F * v =
      (kH * (b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖))) *
        (a0 0 * u + a0 1 * v) := by
  simp only [jacA26_def, jacA27_def, jacA36_def, jacA37_def, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]; exact ⟨by ring, by ring⟩

private lemma one_contact_eigvec_col0 {kH : ℝ} {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : matVec2 F (a 0) ≠ 0) (ha0 : a 0 0 ≠ 0) (ha1 : a 0 1 ≠ 0)
    (hdiff : stiffnessParallel n (a 0) (matVec2 F (a 0)) ≠
      stiffnessTransverse n (a 0) (matVec2 F (a 0))) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec
        (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 0) =
      (v₁ : ℂ) • (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 0) := by
  let a0 := a 0; let b := matVec2 F a0; let ξ := compression a0 b
  let A₁ := stiffnessParallel n a0 b; let B₁ := stiffnessTransverse n a0 b
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hAB_ne : A₁ - B₁ ≠ 0 := sub_ne_zero.mpr hdiff
  have hnorm' : b 0 ^ 2 + b 1 ^ 2 = ‖b‖ ^ 2 := norm_sq_vec2 _
  have hA : A₁ = n * b 0 ^ 2 * ξ ^ (n - 1) := stiffnessParallel_def n a0 b
  have hB : B₁ = (b 0 ^ 2 / ‖b‖) * (ξ ^ (n - 1) * ξ) := by
    dsimp only [B₁]; rw [stiffnessTransverse_def, compression_rpow_eq_sub_one_mul hn]
  have hcol : (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 0) =
      ![1, (v₁ : ℂ), (v₂ : ℂ), ((b 0 * A₁ / (a0 0 * (A₁ - B₁)) : ℝ) : ℂ),
        0, 0, ((b 1 * A₁ / (a0 1 * (A₁ - B₁)) : ℝ) : ℂ)] := by
    ext r; fin_cases r <;> (rw [oneContactEigenvectorMatrix_def]; rfl)
  have h1 : jacA24 kH n a F * (b 0 / a0 0) + jacA27 kH n a F * (b 1 / a0 1) = kH * (B₁ - A₁) := by
    rw [hA, hB]; simp only [jacA24_def, jacA27_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, a0, b, ξ]; field_simp [ha0, ha1, hbn]; rw [← hnorm']; ring
  have h2 : jacA34 kH n a F * (b 0 / a0 0) + jacA37 kH n a F * (b 1 / a0 1) =
      kH * (b 0 * b 1 * ξ ^ (n - 1) * (ξ / ‖b‖ - n)) := by
    simp only [jacA34_def, jacA37_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, a0, b, ξ]; field_simp [ha0, ha1, hbn]; rw [← hnorm']; ring
  have hrow1 : kH * A₁ - v₁ ^ 2 + 2 * v₁ * v₁ + jacA24 kH n a F * (b 0 * A₁ / (a0 0 * (A₁ - B₁)))
      + jacA27 kH n a F * (b 1 * A₁ / (a0 1 * (A₁ - B₁))) = v₁ * v₁ := by
    rw [add_assoc _ (jacA24 kH n a F * _), show jacA24 kH n a F * (b 0 * A₁ / (a0 0 * (A₁ - B₁)))
      + jacA27 kH n a F * (b 1 * A₁ / (a0 1 * (A₁ - B₁))) =
      (jacA24 kH n a F * (b 0 / a0 0) + jacA27 kH n a F * (b 1 / a0 1)) * (A₁ / (A₁ - B₁)) by
      field_simp, h1]; field_simp [hAB_ne]; ring
  have hrow2 : kH * (n * (b 0 * b 1) * ξ ^ (n - 1)) - v₁ * v₂ + v₂ * v₁ + v₁ * v₂ +
      jacA34 kH n a F * (b 0 * A₁ / (a0 0 * (A₁ - B₁))) +
      jacA37 kH n a F * (b 1 * A₁ / (a0 1 * (A₁ - B₁))) = v₁ * v₂ := by
    rw [add_assoc _ (jacA34 kH n a F * _), show jacA34 kH n a F * (b 0 * A₁ / (a0 0 * (A₁ - B₁)))
      + jacA37 kH n a F * (b 1 * A₁ / (a0 1 * (A₁ - B₁))) =
      (jacA34 kH n a F * (b 0 / a0 0) + jacA37 kH n a F * (b 1 / a0 1)) * (A₁ / (A₁ - B₁)) by
      field_simp, h2]; field_simp [hAB_ne]; rw [hA, hB]; field_simp [hbn]; ring
  rw [hcol, jacobianA_map_mulVec_eq]
  refine fin7_ext (by simp) ?_ ?_ (by simp) (by simp) (by simp) (by simp) <;>
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, add_zero]
    first | exact_mod_cast hrow1 | exact_mod_cast hrow2

private lemma one_contact_acoustic_eigvec (kH n v₁ v₂ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) (r p q : ℝ)
    (hp : p = F 1 0 - r * F 0 0) (hq : q = F 1 1 - r * F 0 1) (δ : ℂ)
    (h1 : ((kH * stiffnessParallel n (a 0) (matVec2 F (a 0)) +
        (jacA26 kH n a F * p + jacA27 kH n a F * q) : ℝ) : ℂ) = δ ^ 2)
    (h2 : ((kH * (n * (matVec2 F (a 0) 0 * matVec2 F (a 0) 1) *
          compression (a 0) (matVec2 F (a 0)) ^ (n - 1)) +
        (jacA36 kH n a F * p + jacA37 kH n a F * q) : ℝ) : ℂ) = (r : ℂ) * δ ^ 2) :
    let v : Fin 7 → ℂ := ![1, (v₁ : ℂ) + δ, (v₂ : ℂ) + (r : ℂ) * δ, 0, 0, (p : ℂ), (q : ℂ)]
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec v = ((v₁ : ℂ) + δ) • v := by
  dsimp only; rw [jacobianA_map_mulVec_eq]
  refine fin7_ext (by simp) ?_ ?_ (by simp) (by simp)
    (by rw [hp]; simp; ring) (by rw [hq]; simp; ring) <;>
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul] at h1 h2 ⊢
    first | linear_combination h1 | linear_combination h2

private lemma one_contact_eigvec_long (kH n v₁ v₂ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb0 : matVec2 F (a 0) 0 ≠ 0) (δ : ℂ)
    (hδ : δ ^ 2 = ((kH * stiffnessParallel n (a 0) (matVec2 F (a 0)) : ℝ) : ℂ)) :
    let a0 := a 0; let b := matVec2 F a0
    let v : Fin 7 → ℂ :=
      ![1, (v₁ : ℂ) + δ, (v₂ : ℂ) + ((b 1 / b 0 : ℝ) : ℂ) * δ, 0, 0,
        ((F 1 0 - (b 1 / b 0) * F 0 0 : ℝ) : ℂ), ((F 1 1 - (b 1 / b 0) * F 0 1 : ℝ) : ℂ)]
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec v = ((v₁ : ℂ) + δ) • v := by
  dsimp only; let a0 := a 0; let b := matVec2 F a0
  let pA := F 1 0 - (b 1 / b 0) * F 0 0; let qA := F 1 1 - (b 1 / b 0) * F 0 1
  have hcancel : a0 0 * pA + a0 1 * qA = 0 := by
    rw [show a0 0 * pA + a0 1 * qA = (F 1 0 * a0 0 + F 1 1 * a0 1) -
      (b 1 / b 0) * (F 0 0 * a0 0 + F 0 1 * a0 1) by dsimp only [pA, qA]; ring,
      ← matVec2_one F a0, ← matVec2_zero F a0]; dsimp only [a0, b]; field_simp [hb0]; ring
  obtain ⟨hjac2, hjac3⟩ := jacA_lincomb_one kH n a F pA qA
  rw [hcancel, mul_zero] at hjac2 hjac3
  exact one_contact_acoustic_eigvec kH n v₁ v₂ a F (b 1 / b 0) pA qA rfl rfl δ
    (by rw [hδ]; congr 1; rw [hjac2, add_zero])
    (by rw [hδ, ← Complex.ofReal_mul]; congr 1; rw [hjac3, add_zero, stiffnessParallel_def]
        dsimp only [a0, b]; field_simp [hb0])

private lemma one_contact_eigvec_trans {kH : ℝ} {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : matVec2 F (a 0) ≠ 0) (hb1 : matVec2 F (a 0) 1 ≠ 0) (δ : ℂ)
    (hδ : δ ^ 2 = ((-kH * stiffnessTransverse n (a 0) (matVec2 F (a 0)) : ℝ) : ℂ)) :
    let a0 := a 0; let b := matVec2 F a0
    let v : Fin 7 → ℂ :=
      ![1, (v₁ : ℂ) + δ, (v₂ : ℂ) - ((b 0 / b 1 : ℝ) : ℂ) * δ, 0, 0,
        (((b 0 / b 1) * F 0 0 + F 1 0 : ℝ) : ℂ), (((b 0 / b 1) * F 0 1 + F 1 1 : ℝ) : ℂ)]
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec v = ((v₁ : ℂ) + δ) • v := by
  dsimp only; let a0 := a 0; let b := matVec2 F a0
  let pB := (b 0 / b 1) * F 0 0 + F 1 0; let qB := (b 0 / b 1) * F 0 1 + F 1 1
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hsum_F : a0 0 * pB + a0 1 * qB = ‖b‖ ^ 2 / b 1 := by
    rw [show a0 0 * pB + a0 1 * qB = (b 0 / b 1) * (F 0 0 * a0 0 + F 0 1 * a0 1) +
      (F 1 0 * a0 0 + F 1 1 * a0 1) by dsimp only [pB, qB]; ring,
      ← matVec2_zero F a0, ← matVec2_one F a0, ← norm_sq_vec2 (matVec2 F a0)]
    dsimp only [a0, b]; field_simp [hb1]
  obtain ⟨hjac2, hjac3⟩ := jacA_lincomb_one kH n a F pB qB
  rw [hsum_F] at hjac2 hjac3
  have hev := one_contact_acoustic_eigvec kH n v₁ v₂ a F (-(b 0 / b 1)) pB qB
    (by dsimp only [pB]; ring) (by dsimp only [qB]; ring) δ
    (by rw [hδ]; congr 1; rw [hjac2, stiffnessParallel_def, stiffnessTransverse_def,
          compression_rpow_eq_sub_one_mul hn]; dsimp only [a0, b]; field_simp [hb1, hbn]; ring)
    (by rw [hδ, ← Complex.ofReal_mul]; congr 1; rw [hjac3, stiffnessTransverse_def,
          compression_rpow_eq_sub_one_mul hn]; dsimp only [a0, b]; field_simp [hb1, hbn]; ring)
  rwa [show ((-(b 0 / b 1) : ℝ) : ℂ) * δ = -(((b 0 / b 1 : ℝ) : ℂ) * δ) by push_cast; ring,
    ← sub_eq_add_neg] at hev

/-- Exact eigenvector verification for columns of `oneContactEigenvectorMatrix` (Eq. 638). -/
theorem one_contact_eigenvectors {kH : ℝ} {n : ℝ} (hn : n ≠ 0) (v₁ v₂ : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : matVec2 F (a 0) ≠ 0) (ha0 : a 0 0 ≠ 0) (ha1 : a 0 1 ≠ 0)
    (hb0 : matVec2 F (a 0) 0 ≠ 0) (hb1 : matVec2 F (a 0) 1 ≠ 0)
    (hdiff : stiffnessParallel n (a 0) (matVec2 F (a 0)) ≠
      stiffnessTransverse n (a 0) (matVec2 F (a 0))) (k : Fin 7) :
    ((jacobianA kH n v₁ v₂ a F).map Complex.ofReal).mulVec
        (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r k) =
      oneContactEigenvalue kH n v₁ a F k •
        (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r k) := by
  let a0 := a 0; let b := matVec2 F a0
  let A₁ := stiffnessParallel n a0 b; let B₁ := stiffnessTransverse n a0 b
  let rtA := Complex.sqrt ((kH * A₁ : ℝ) : ℂ); let rtB := Complex.sqrt ((-kH * B₁ : ℝ) : ℂ)
  let pA := F 1 0 - (b 1 / b 0) * F 0 0; let qA := F 1 1 - (b 1 / b 0) * F 0 1
  let pB := (b 0 / b 1) * F 0 0 + F 1 0; let qB := (b 0 / b 1) * F 0 1 + F 1 1
  let colL : ℂ → Fin 7 → ℂ := fun δ ↦
    ![1, (v₁ : ℂ) + δ, (v₂ : ℂ) + ((b 1 / b 0 : ℝ) : ℂ) * δ, 0, 0, (pA : ℂ), (qA : ℂ)]
  let colT : ℂ → Fin 7 → ℂ := fun δ ↦
    ![1, (v₁ : ℂ) + δ, (v₂ : ℂ) - ((b 0 / b 1 : ℝ) : ℂ) * δ, 0, 0, (pB : ℂ), (qB : ℂ)]
  match k with
  | 0 => simpa only [oneContactEigenvalue_def, Fin.isValue, Matrix.cons_val_zero] using
      one_contact_eigvec_col0 hn v₁ v₂ a F hb ha0 ha1 hdiff
  | 1 =>
    obtain ⟨h2, h3⟩ := jacA_lincomb_one kH n a F (-a0 1) (a0 0)
    rw [show a0 0 * (-a0 1) + a0 1 * a0 0 = 0 by ring, mul_zero] at h2 h3
    rw [show (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 1) =
        ![0, 0, 0, 0, 0, (-(a0 1) : ℂ), (a0 0 : ℂ)] by
        ext r; fin_cases r <;> (rw [oneContactEigenvectorMatrix_def]; rfl),
      show oneContactEigenvalue kH n v₁ a F 1 = (v₁ : ℂ) from rfl, jacobianA_map_mulVec_eq]
    exact fin7_ext (by simp) (by simpa using congrArg Complex.ofReal h2)
      (by simpa using congrArg Complex.ofReal h3) (by simp) (by simp) (by simp) (by simp)
  | 2 =>
    rw [show (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 2) =
        ![0, 0, 0, (-(a0 1) : ℂ), (a0 0 : ℂ), 0, 0] by
        ext r; fin_cases r <;> (rw [oneContactEigenvectorMatrix_def]; rfl),
      show oneContactEigenvalue kH n v₁ a F 2 = (v₁ : ℂ) from rfl, jacobianA_map_mulVec_eq]
    exact fin7_ext (by simp)
      (by simp [jacA24_def, jacA25_def]; ring)
      (by simp [jacA34_def, jacA35_def]; ring) (by simp) (by simp) (by simp) (by simp)
  | 3 =>
    rw [show (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 3) = colL rtA by
        ext r; fin_cases r <;> (rw [oneContactEigenvectorMatrix_def]; rfl),
      show oneContactEigenvalue kH n v₁ a F 3 = (v₁ : ℂ) + rtA from rfl]
    exact one_contact_eigvec_long kH n v₁ v₂ a F hb0 rtA (Complex.sq_sqrt _)
  | 4 =>
    rw [show (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 4) = colL (-rtA) by
        rw [oneContactEigenvectorMatrix_def]; dsimp only [colL, rtA, A₁, b, a0]
        exact fin7_ext rfl (by simp; ring) (by simp; ring) rfl rfl rfl rfl,
      show oneContactEigenvalue kH n v₁ a F 4 = (v₁ : ℂ) + (-rtA) by
        rw [oneContactEigenvalue_def]; change (v₁ : ℂ) - rtA = _; ring]
    exact one_contact_eigvec_long kH n v₁ v₂ a F hb0 (-rtA)
      (by rw [neg_sq]; exact Complex.sq_sqrt _)
  | 5 =>
    rw [show (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 5) = colT rtB by
        ext r; fin_cases r <;> (rw [oneContactEigenvectorMatrix_def]; rfl),
      show oneContactEigenvalue kH n v₁ a F 5 = (v₁ : ℂ) + rtB from rfl]
    exact one_contact_eigvec_trans hn v₁ v₂ a F hb hb1 rtB (Complex.sq_sqrt _)
  | 6 =>
    rw [show (fun r ↦ oneContactEigenvectorMatrix kH n v₁ v₂ a F r 6) = colT (-rtB) by
        rw [oneContactEigenvectorMatrix_def]; dsimp only [colT, rtB, B₁, b, a0]
        exact fin7_ext rfl (by simp; ring) (by simp) rfl rfl rfl rfl,
      show oneContactEigenvalue kH n v₁ a F 6 = (v₁ : ℂ) + (-rtB) by
        rw [oneContactEigenvalue_def]; change (v₁ : ℂ) - rtB = _; ring]
    exact one_contact_eigvec_trans hn v₁ v₂ a F hb hb1 (-rtB)
      (by rw [neg_sq]; exact Complex.sq_sqrt _)

/-- At `v = 0`, longitudinal eigenvectors (cols 3, 4) have velocity perturbation parallel to `b₁`,
while transverse eigenvectors (cols 5, 6, using `b₁ 0 / b₁ 1`, Eq. 641) are orthogonal to `b₁`. -/
theorem one_contact_polarizations (kH n : ℝ)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb0 : matVec2 F (a 0) 0 ≠ 0) (hb1 : matVec2 F (a 0) 1 ≠ 0) :
    let M := oneContactEigenvectorMatrix kH n 0 0 a F; let b₁ := matVec2 F (a 0)
    (∀ k ∈ ({3, 4} : Finset (Fin 7)),
      ∃ c : ℂ, M 1 k = c * (b₁ 0 : ℂ) ∧ M 2 k = c * (b₁ 1 : ℂ)) ∧
    (∀ k ∈ ({5, 6} : Finset (Fin 7)), M 1 k * (b₁ 0 : ℂ) + M 2 k * (b₁ 1 : ℂ) = 0) := by
  dsimp only; let b₁ := matVec2 F (a 0)
  let rtA := Complex.sqrt ((kH * stiffnessParallel n (a 0) b₁ : ℝ) : ℂ)
  let rtB := Complex.sqrt ((-kH * stiffnessTransverse n (a 0) b₁ : ℝ) : ℂ)
  have hb0_c : (b₁ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
  have hb1_c : (b₁ 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb1
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rcases (by simpa using hk : k = 3 ∨ k = 4) with rfl | rfl
    · exact ⟨rtA / (b₁ 0 : ℂ), by change 0 + rtA = _; field_simp; ring,
        by change 0 + ((b₁ 1 / b₁ 0 : ℝ) : ℂ) * rtA = _; push_cast; field_simp; ring⟩
    · exact ⟨-rtA / (b₁ 0 : ℂ), by change 0 - rtA = _; field_simp; ring,
        by change 0 - ((b₁ 1 / b₁ 0 : ℝ) : ℂ) * rtA = _; push_cast; field_simp; ring⟩
  · rcases (by simpa using hk : k = 5 ∨ k = 6) with rfl | rfl <;>
    [change (0 + rtB) * (b₁ 0 : ℂ) + (0 - ((b₁ 0 / b₁ 1 : ℝ) : ℂ) * rtB) * (b₁ 1 : ℂ) = 0;
     change (0 - rtB) * (b₁ 0 : ℂ) + (0 + ((b₁ 0 / b₁ 1 : ℝ) : ℂ) * rtB) * (b₁ 1 : ℂ) = 0] <;>
    · push_cast; field_simp; ring

/-! ### 4. Two Directions of Contact (Eqs. 678, 716) -/

/-- Two-contact specialization of `acousticEigenvalue` (Eq. 678). -/
theorem two_contact_eigenvalues (kH n v₁ : ℝ)
    (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) (s₁ s₂ : ℝ) :
    let b₀ := matVec2 F (a 0); let b₁ := matVec2 F (a 1)
    let A₀ := stiffnessParallel n (a 0) b₀; let B₀ := stiffnessTransverse n (a 0) b₀
    let A₁ := stiffnessParallel n (a 1) b₁; let B₁ := stiffnessTransverse n (a 1) b₁
    acousticEigenvalue kH n v₁ a F s₁ s₂ =
      (v₁ : ℂ) + (s₁ : ℂ) * Complex.sqrt (((kH / 2 : ℝ) *
        ((A₀ - B₀ + A₁ - B₁) + s₂ * Real.sqrt ((A₀ + B₀ - A₁ - B₁) ^ 2 +
          4 * (A₀ + B₀) * (A₁ + B₁) * (⟪b₀, b₁⟫_ℝ / (‖b₀‖ * ‖b₁‖)) ^ 2)) : ℝ) : ℂ) := by
  dsimp only; let b₀ := matVec2 F (a 0); let b₁ := matVec2 F (a 1)
  let A₀ := stiffnessParallel n (a 0) b₀; let B₀ := stiffnessTransverse n (a 0) b₀
  let A₁ := stiffnessParallel n (a 1) b₁; let B₁ := stiffnessTransverse n (a 1) b₁
  have hb0 : ‖b₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hb 0)
  have hb1 : ‖b₁‖ ≠ 0 := norm_ne_zero_iff.mpr (hb 1)
  have hcross : cross2 b₀ b₁ ^ 2 = ‖b₀‖ ^ 2 * ‖b₁‖ ^ 2 - ⟪b₀, b₁⟫_ℝ ^ 2 := by
    linarith [cross2_sq_add_inner_sq b₀ b₁]
  have hdisc : acousticDiscriminant n a F = (A₀ + B₀ - A₁ - B₁) ^ 2 +
      4 * (A₀ + B₀) * (A₁ + B₁) * (⟪b₀, b₁⟫_ℝ / (‖b₀‖ * ‖b₁‖)) ^ 2 := by
    rw [acousticDiscriminant_def, Fin.sum_univ_two, Fin.sum_univ_two,
      show Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} by decide,
      show Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ by decide,
      Finset.sum_singleton, Finset.sum_empty, add_zero]
    change ((A₀ + B₀) + (A₁ + B₁)) ^ 2 -
      4 * ((A₀ + B₀) * (A₁ + B₁) * (cross2 b₀ b₁ / (‖b₀‖ * ‖b₁‖)) ^ 2) = _
    rw [div_pow, mul_pow, hcross, div_pow, mul_pow]; field_simp; ring
  rw [acousticEigenvalue_def, Fin.sum_univ_two, hdisc]
  dsimp only [A₀, B₀, A₁, B₁, b₀, b₁]; ring_nf

/-- Any two linearly independent active contacts admit a rotated propagation direction in which
`b₂' 0 = 0`, `A₂' = 0`, `B₂' = 0`, `b₁' 0 ≠ 0`, yielding 2 real and 2 non-real eigenvalues. -/
theorem two_contact_unstable_rotation {kH n : ℝ} (v₁ : ℝ) (hkH : 0 < kH) (hn : 0 < n)
    (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hlin : LinearIndependent ℝ (fun i : Fin 2 ↦ matVec2 F (a i)))
    (hξ₀ : 0 < compression (a 0) (matVec2 F (a 0))) :
    ∃ θ : ℝ,
      let F' := rotMat θ * F; let b₀' := matVec2 F' (a 0); let b₁' := matVec2 F' (a 1)
      b₁' 0 = 0 ∧ stiffnessParallel n (a 1) b₁' = 0 ∧ stiffnessTransverse n (a 1) b₁' = 0 ∧
      b₀' 0 ≠ 0 ∧ (∀ s₁ : ℝ, (acousticEigenvalue kH n v₁ a F' s₁ 1).im = 0) ∧
      (∀ s₁ ∈ ({-1, 1} : Finset ℝ), (acousticEigenvalue kH n v₁ a F' s₁ (-1)).im ≠ 0) := by
  obtain ⟨θ, hθ⟩ := exists_rotMat_fst_eq_zero (matVec2 F (a 1)); refine ⟨θ, ?_⟩; dsimp only
  let F' := rotMat θ * F; let b₀ := matVec2 F (a 0); let b₁ := matVec2 F (a 1)
  let b₀' := matVec2 F' (a 0); let b₁' := matVec2 F' (a 1)
  have hb0'_eq : b₀' = matVec2 (rotMat θ) b₀ := matVec2_mul (rotMat θ) F (a 0)
  have hb1'_eq : b₁' = matVec2 (rotMat θ) b₁ := matVec2_mul (rotMat θ) F (a 1)
  have hb1'_fst : b₁' 0 = 0 := by rw [hb1'_eq]; exact hθ
  have hA1' : stiffnessParallel n (a 1) b₁' = 0 := by rw [stiffnessParallel_def, hb1'_fst]; simp
  have hB1' : stiffnessTransverse n (a 1) b₁' = 0 := by
    rw [stiffnessTransverse_def, hb1'_fst]; simp
  have hb0'_fst : b₀' 0 ≠ 0 := by
    intro h0; let c : Fin 2 → ℝ := ![b₁' 1, -b₀' 1]
    have hcomb : ∑ i : Fin 2, c i • matVec2 F (a i) = 0 := by
      rw [Fin.sum_univ_two, ← norm_eq_zero, ← norm_matVec2_rotMat θ,
        show matVec2 (rotMat θ) (c 0 • b₀ + c 1 • b₁) = 0 by
          rw [matVec2_def, map_add, map_smul, map_smul, ← matVec2_def, ← matVec2_def,
            ← hb0'_eq, ← hb1'_eq, vec2_ext_iff]; simp [c, h0, hb1'_fst]; ring, norm_zero]
    have hb0'_zero : b₀' = 0 :=
      vec2_ext_iff.mpr ⟨h0, by simpa [c] using Fintype.linearIndependent_iff.mp hlin c hcomb 1⟩
    exact hlin.ne_zero 0 (norm_eq_zero.mp (by
      rw [← norm_matVec2_rotMat θ (matVec2 F (a 0)), ← hb0'_eq, hb0'_zero, norm_zero]))
  have hb'_all : ∀ i : Fin 2, matVec2 F' (a i) ≠ 0 := fun i hi ↦ hlin.ne_zero i (norm_eq_zero.mp
    (by rw [← norm_matVec2_rotMat θ, ← matVec2_mul (rotMat θ) F (a i)]
        change ‖matVec2 F' (a i)‖ = 0; rw [hi, norm_zero]))
  let A₀' := stiffnessParallel n (a 0) b₀'; let B₀' := stiffnessTransverse n (a 0) b₀'
  have hA0' : 0 ≤ A₀' := by
    dsimp only [A₀']; rw [stiffnessParallel_def]
    exact mul_nonneg (mul_nonneg hn.le (sq_nonneg _))
      (Real.rpow_nonneg (by rw [compression_def]; exact le_max_right _ _) _)
  have hB0' : 0 < B₀' := by
    dsimp only [B₀']; rw [stiffnessTransverse_def]
    exact mul_pos (div_pos (sq_pos_iff.mpr hb0'_fst) (norm_pos_iff.mpr (hb'_all 0)))
      (Real.rpow_pos_of_pos
        (by simpa [compression_def, hb0'_eq, norm_matVec2_rotMat] using hξ₀) n)
  have heig_eq : ∀ s₁ s₂ : ℝ, acousticEigenvalue kH n v₁ a F' s₁ s₂ = (v₁ : ℂ) +
      (s₁ : ℂ) * Complex.sqrt (((kH / 2 : ℝ) * ((A₀' - B₀') + s₂ * (A₀' + B₀')) : ℝ) : ℂ) :=
    fun s₁ s₂ ↦ by
      rw [two_contact_eigenvalues kH n v₁ a F' hb'_all s₁ s₂]
      dsimp only [b₀', b₁', A₀', B₀']; rw [hA1', hB1']
      simp only [add_zero, sub_zero, mul_zero, zero_mul]
      rw [Real.sqrt_sq (add_nonneg hA0' hB0'.le)]
  refine ⟨hb1'_fst, hA1', hB1', hb0'_fst, fun s₁ ↦ ?_, fun s₁ hs₁ ↦ ?_⟩
  · rw [heig_eq s₁ 1, show (kH / 2 : ℝ) * ((A₀' - B₀') + 1 * (A₀' + B₀')) = kH * A₀' by ring,
      complex_sqrt_ofReal_nonneg (mul_nonneg hkH.le hA0')]; simp
  · rw [heig_eq s₁ (-1), show (kH / 2 : ℝ) * ((A₀' - B₀') + (-1) * (A₀' + B₀')) =
      -kH * B₀' by ring, complex_sqrt_ofReal_neg (by nlinarith),
      show ((v₁ : ℂ) + (s₁ : ℂ) * (Complex.I * (Real.sqrt (-(-kH * B₀')) : ℂ))).im =
        s₁ * Real.sqrt (kH * B₀') by simp [neg_neg]]
    refine mul_ne_zero ?_ (Real.sqrt_pos.mpr (mul_pos hkH hB0')).ne'
    rcases (by simpa using hs₁ : s₁ = -1 ∨ s₁ = 1) with rfl | rfl <;> norm_num

/-- Orthogonal-contact eigenvalues (Eq. 716) and hyperbolicity criterion `B₂ ≤ A₁ ∧ B₁ ≤ A₂`. -/
theorem two_contact_orthogonal_eigenvalues (kH n v₁ : ℝ)
    (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : ∀ i, matVec2 F (a i) ≠ 0) (horth : ⟪matVec2 F (a 0), matVec2 F (a 1)⟫_ℝ = 0) :
    let b₀ := matVec2 F (a 0); let b₁ := matVec2 F (a 1)
    let A₀ := stiffnessParallel n (a 0) b₀; let B₀ := stiffnessTransverse n (a 0) b₀
    let A₁ := stiffnessParallel n (a 1) b₁; let B₁ := stiffnessTransverse n (a 1) b₁
    ({acousticEigenvalue kH n v₁ a F (-1) 1, acousticEigenvalue kH n v₁ a F 1 1,
      acousticEigenvalue kH n v₁ a F (-1) (-1), acousticEigenvalue kH n v₁ a F 1 (-1)} : Set ℂ) =
      {(v₁ : ℂ) - Complex.sqrt ((kH * (A₀ - B₁) : ℝ) : ℂ),
       (v₁ : ℂ) + Complex.sqrt ((kH * (A₀ - B₁) : ℝ) : ℂ),
       (v₁ : ℂ) - Complex.sqrt ((kH * (A₁ - B₀) : ℝ) : ℂ),
       (v₁ : ℂ) + Complex.sqrt ((kH * (A₁ - B₀) : ℝ) : ℂ)} ∧
    (0 < kH → ((∀ s₁ ∈ ({-1, 1} : Finset ℝ), ∀ s₂ ∈ ({-1, 1} : Finset ℝ),
      (acousticEigenvalue kH n v₁ a F s₁ s₂).im = 0) ↔ B₁ ≤ A₀ ∧ B₀ ≤ A₁)) := by
  dsimp only; let b₀ := matVec2 F (a 0); let b₁ := matVec2 F (a 1)
  let A₀ := stiffnessParallel n (a 0) b₀; let B₀ := stiffnessTransverse n (a 0) b₀
  let A₁ := stiffnessParallel n (a 1) b₁; let B₁ := stiffnessTransverse n (a 1) b₁
  let sq : ℝ → ℂ := fun t ↦ Complex.sqrt ((kH * t : ℝ) : ℂ)
  have heig : ∀ s₁ s₂ : ℝ, acousticEigenvalue kH n v₁ a F s₁ s₂ = (v₁ : ℂ) + (s₁ : ℂ) *
      Complex.sqrt
        (((kH / 2 : ℝ) * ((A₀ - B₀ + A₁ - B₁) + s₂ * |A₀ + B₀ - A₁ - B₁|) : ℝ) : ℂ) :=
    fun s₁ s₂ ↦ by
      rw [two_contact_eigenvalues kH n v₁ a F hb s₁ s₂, horth]
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, Real.sqrt_sq_eq_abs]; rfl
  obtain ⟨X, Y, h1, h2, hiff, hset⟩ : ∃ X Y : ℝ,
      (kH / 2 : ℝ) * ((A₀ - B₀ + A₁ - B₁) + |A₀ + B₀ - A₁ - B₁|) = kH * X ∧
      (kH / 2 : ℝ) * ((A₀ - B₀ + A₁ - B₁) - |A₀ + B₀ - A₁ - B₁|) = kH * Y ∧
      ((0 ≤ X ∧ 0 ≤ Y) ↔ B₁ ≤ A₀ ∧ B₀ ≤ A₁) ∧
      ({(v₁ : ℂ) - sq X, (v₁ : ℂ) + sq X, (v₁ : ℂ) - sq Y, (v₁ : ℂ) + sq Y} : Set ℂ) =
        {(v₁ : ℂ) - sq (A₀ - B₁), (v₁ : ℂ) + sq (A₀ - B₁),
         (v₁ : ℂ) - sq (A₁ - B₀), (v₁ : ℂ) + sq (A₁ - B₀)} := by
    rcases le_total (A₁ + B₁) (A₀ + B₀) with hle | hle
    · refine ⟨A₀ - B₁, A₁ - B₀, by rw [abs_of_nonneg (by linarith)]; ring,
        by rw [abs_of_nonneg (by linarith)]; ring, by simp [sub_nonneg], rfl⟩
    · refine ⟨A₁ - B₀, A₀ - B₁, by rw [abs_of_nonpos (by linarith)]; ring,
        by rw [abs_of_nonpos (by linarith)]; ring, by simp only [sub_nonneg]; tauto,
        by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
  have heig1 : ∀ s₁ : ℝ, acousticEigenvalue kH n v₁ a F s₁ 1 = (v₁ : ℂ) + (s₁ : ℂ) * sq X :=
    fun s₁ ↦ by rw [heig s₁ 1, one_mul, h1]
  have heig_neg1 : ∀ s₁ : ℝ, acousticEigenvalue kH n v₁ a F s₁ (-1) =
      (v₁ : ℂ) + (s₁ : ℂ) * sq Y := fun s₁ ↦ by
    rw [heig s₁ (-1), neg_one_mul, ← sub_eq_add_neg, h2]
  refine ⟨?_, fun hkH ↦ ?_⟩
  · rw [heig1 (-1), heig1 1, heig_neg1 (-1), heig_neg1 1]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul, ← sub_eq_add_neg]
      using hset
  · rw [← hiff]
    have him : ∀ r : ℝ, (∀ s₁ ∈ ({-1, 1} : Finset ℝ),
        ((v₁ : ℂ) + (s₁ : ℂ) * Complex.sqrt (r : ℂ)).im = 0) ↔ 0 ≤ r := fun r ↦
      ⟨fun h ↦ (complex_sqrt_ofReal_im_eq_zero_iff r).mp (by simpa using h 1 (by simp)),
       fun hr s₁ _ ↦ by rw [complex_sqrt_ofReal_nonneg hr]; simp⟩
    refine ⟨fun h ↦ ⟨nonneg_of_mul_nonneg_right ((him _).mp fun s₁ hs₁ ↦ by
        rw [← heig1 s₁]; exact h s₁ hs₁ 1 (by simp)) hkH,
      nonneg_of_mul_nonneg_right ((him _).mp fun s₁ hs₁ ↦ by
        rw [← heig_neg1 s₁]; exact h s₁ hs₁ (-1) (by simp)) hkH⟩, fun ⟨hx, hy⟩ s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    rcases (by simpa using hs₂ : s₂ = -1 ∨ s₂ = 1) with rfl | rfl
    · rw [heig_neg1]; exact (him _).mpr (mul_nonneg hkH.le hy) s₁ hs₁
    · rw [heig1]; exact (him _).mpr (mul_nonneg hkH.le hx) s₁ hs₁

/-! ### 5. Three Directions of Contact and Isotropic Hyperbolicity Thresholds (Eq. 818) -/

/-- Isotropic deformation `(bLen / aLen) • I₂` maps `isotropicHexVectors aLen θ` to
`isotropicHexVectors bLen θ`. -/
theorem matVec2_isotropic_compression {aLen bLen : ℝ} (ha : aLen ≠ 0) (θ : ℝ) (i : Fin 3) :
    matVec2 ((bLen / aLen) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (isotropicHexVectors aLen θ i) = isotropicHexVectors bLen θ i := by
  rw [vec2_ext_iff]; fin_cases i <;> simp <;> constructor <;> field_simp

/-- Every vector of `isotropicHexVectors len θ` has Euclidean norm `len` when `0 ≤ len`. -/
theorem norm_isotropicHexVectors {len : ℝ} (hlen : 0 ≤ len) (θ : ℝ) (i : Fin 3) :
    ‖isotropicHexVectors len θ i‖ = len := by
  refine (sq_eq_sq₀ (norm_nonneg _) hlen).mp ?_; rw [← norm_sq_vec2]; fin_cases i <;> simp
  · linear_combination len ^ 2 * Real.cos_sq_add_sin_sq θ
  · linear_combination len ^ 2 * Real.cos_sq_add_sin_sq (θ + Real.pi / 3)
  · linear_combination len ^ 2 * Real.cos_sq_add_sin_sq (θ + 2 * Real.pi / 3)

private lemma hex_trig (θ : ℝ) :
    Real.cos (θ + Real.pi / 3) = 1 / 2 * Real.cos θ - Real.sqrt 3 / 2 * Real.sin θ ∧
    Real.cos (θ + 2 * Real.pi / 3) = -(1 / 2) * Real.cos θ - Real.sqrt 3 / 2 * Real.sin θ ∧
    Real.sin (θ + Real.pi / 3) = 1 / 2 * Real.sin θ + Real.sqrt 3 / 2 * Real.cos θ ∧
    Real.sin (θ + 2 * Real.pi / 3) = -(1 / 2) * Real.sin θ + Real.sqrt 3 / 2 * Real.cos θ ∧
    Real.cos θ ^ 2 + Real.cos (θ + Real.pi / 3) ^ 2 +
      Real.cos (θ + 2 * Real.pi / 3) ^ 2 = (3 / 2 : ℝ) ∧
    Real.cos θ ^ 2 * Real.cos (θ + Real.pi / 3) ^ 2 +
      Real.cos θ ^ 2 * Real.cos (θ + 2 * Real.pi / 3) ^ 2 +
      Real.cos (θ + Real.pi / 3) ^ 2 * Real.cos (θ + 2 * Real.pi / 3) ^ 2 = (9 / 16 : ℝ) := by
  have hpi2 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  have hc1 : Real.cos (θ + Real.pi / 3) = 1 / 2 * Real.cos θ - Real.sqrt 3 / 2 * Real.sin θ := by
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hc2 : Real.cos (θ + 2 * Real.pi / 3) =
      -(1 / 2) * Real.cos θ - Real.sqrt 3 / 2 * Real.sin θ := by
    rw [Real.cos_add, hpi2, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq3]; norm_num
  have htrig := Real.cos_sq_add_sin_sq θ
  refine ⟨hc1, hc2, by rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring,
    by rw [Real.sin_add, hpi2, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; ring,
    by rw [hc1, hc2]
       linear_combination (3 / 2 : ℝ) * htrig + (1 / 2 : ℝ) * Real.sin θ ^ 2 * hsq3,
    by rw [hc1, hc2]
       linear_combination (9 / 16 : ℝ) * (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * htrig +
         (3 / 8 : ℝ) * Real.cos θ ^ 2 * Real.sin θ ^ 2 * hsq3 +
         (1 / 16 : ℝ) * Real.sin θ ^ 4 * hpow4⟩

/-- Hexagonal isotropic contact sums, pairwise `cross2` invariants, and exact
`acousticDiscriminant` square under isotropic compression `F = (bLen / aLen) • I₂`. -/
theorem isotropic_hex_stiffness_sums {aLen bLen : ℝ}
    (ha : 0 < aLen) (hb : 0 < bLen) (hab : bLen < aLen) (n θ : ℝ) :
    let a := isotropicHexVectors aLen θ
    let F := (bLen / aLen) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ matVec2 F (a i)
    let ξ := aLen - bLen
    (∑ i : Fin 3, (b i 0) ^ 2 = (3 / 2 : ℝ) * bLen ^ 2) ∧
    (∑ i : Fin 3, stiffnessParallel n (a i) (b i) =
      (3 / 2 : ℝ) * n * bLen ^ 2 * ξ ^ (n - 1)) ∧
    (∑ i : Fin 3, stiffnessTransverse n (a i) (b i) = (3 / 2 : ℝ) * bLen * ξ ^ n) ∧
    (∀ i j : Fin 3, i ≠ j →
      cross2 (b i) (b j) ^ 2 / (‖b i‖ ^ 2 * ‖b j‖ ^ 2) = (3 / 4 : ℝ)) ∧
    acousticDiscriminant n a F =
      ((3 / 4 : ℝ) * bLen ^ 2 * ξ ^ (n - 1) * (n + ξ / bLen)) ^ 2 := by
  dsimp only
  let a := isotropicHexVectors aLen θ; let F := (bLen / aLen) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ matVec2 F (a i); let ξ := aLen - bLen
  have hb_eq : ∀ i : Fin 3, b i = isotropicHexVectors bLen θ i :=
    matVec2_isotropic_compression ha.ne' θ
  have hnorm_b : ∀ i : Fin 3, ‖b i‖ = bLen := fun i ↦ by
    rw [hb_eq i, norm_isotropicHexVectors hb.le θ i]
  have hξ_pos : 0 < ξ := sub_pos.mpr hab
  have hcomp : ∀ i : Fin 3, compression (a i) (b i) = ξ := fun i ↦ by
    rw [compression_def, norm_isotropicHexVectors ha.le θ i, hnorm_b i]
    exact max_eq_left hξ_pos.le
  have hrpow : ξ ^ n = ξ ^ (n - 1) * ξ := rpow_eq_sub_one_mul hξ_pos n
  obtain ⟨hc1, hc2, hs1, hs2, hsum_cos2, hsym_cos2⟩ := hex_trig θ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htrig := Real.cos_sq_add_sin_sq θ
  have hsum_b0 : ∑ i : Fin 3, (b i 0) ^ 2 = (3 / 2 : ℝ) * bLen ^ 2 := by
    rw [Fin.sum_univ_three]; simp only [hb_eq, isotropicHexVectors_zero, isotropicHexVectors_one,
      isotropicHexVectors_two, vec2_zero]; linear_combination bLen ^ 2 * hsum_cos2
  have hsum_A : ∑ i : Fin 3, stiffnessParallel n (a i) (b i) =
      (3 / 2 : ℝ) * n * bLen ^ 2 * ξ ^ (n - 1) := by
    rw [show (∑ i : Fin 3, stiffnessParallel n (a i) (b i)) =
        n * ξ ^ (n - 1) * ∑ i : Fin 3, (b i 0) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [stiffnessParallel_def, hcomp i]; ring]
    rw [hsum_b0]; ring
  have hsum_B : ∑ i : Fin 3, stiffnessTransverse n (a i) (b i) = (3 / 2 : ℝ) * bLen * ξ ^ n := by
    rw [show (∑ i : Fin 3, stiffnessTransverse n (a i) (b i)) =
        (ξ ^ n / bLen) * ∑ i : Fin 3, (b i 0) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [stiffnessTransverse_def, hnorm_b i, hcomp i]; ring]
    rw [hsum_b0]; field_simp
  have hcross : ∀ i j : Fin 3, i ≠ j →
      cross2 (b i) (b j) ^ 2 / (‖b i‖ ^ 2 * ‖b j‖ ^ 2) = (3 / 4 : ℝ) := by
    intro i j hij; rw [hnorm_b i, hnorm_b j]
    have hsq : cross2 (b i) (b j) ^ 2 =
        (bLen ^ 2 * (Real.sqrt 3 / 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) ^ 2 := by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp only [cross2_def, hb_eq, isotropicHexVectors_zero, isotropicHexVectors_one,
          isotropicHexVectors_two, vec2_zero, vec2_one, hc1, hc2, hs1, hs2]; ring
    rw [hsq, htrig, mul_one, mul_pow,
      show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring, hsq3]; field_simp
  have hdisc : acousticDiscriminant n a F =
      ((3 / 4 : ℝ) * bLen ^ 2 * ξ ^ (n - 1) * (n + ξ / bLen)) ^ 2 := by
    let c : ℝ := bLen ^ 2 * ξ ^ (n - 1) * (n + ξ / bLen)
    let ang : Fin 3 → ℝ :=
      ![Real.cos θ, Real.cos (θ + Real.pi / 3), Real.cos (θ + 2 * Real.pi / 3)]
    have hp : ∀ i : Fin 3, stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i)) = c * ang i ^ 2 := fun i ↦ by
      change stiffnessParallel n (a i) (b i) + stiffnessTransverse n (a i) (b i) = _
      rw [stiffnessParallel_def, stiffnessTransverse_def, hnorm_b i, hcomp i, hrpow,
        show (b i 0) ^ 2 = bLen ^ 2 * ang i ^ 2 by fin_cases i <;> simp [hb_eq, ang] <;> ring]
      dsimp only [c]; field_simp
    have hsum_p : (∑ i : Fin 3, (stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i)))) = (3 / 2 : ℝ) * c := by
      change (∑ i : Fin 3, (stiffnessParallel n (a i) (b i) +
        stiffnessTransverse n (a i) (b i))) = _
      rw [Finset.sum_add_distrib, hsum_A, hsum_B]; dsimp only [c]; rw [hrpow]; field_simp
    rw [acousticDiscriminant_def, hsum_p, Fin.sum_univ_three]
    simp only [Finset.sum_filter, Fin.sum_univ_three, Fin.isValue, Fin.lt_def, Fin.val_zero,
      Fin.val_one, Fin.val_two, Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_one,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, show ¬(1 : ℕ) < 0 by decide,
      show ¬(2 : ℕ) < 0 by decide, show ¬(2 : ℕ) < 1 by decide, add_zero, zero_add]
    simp_rw [div_pow, mul_pow]
    rw [hcross 0 1 (by decide), hcross 0 2 (by decide), hcross 1 2 (by decide), hp 0, hp 1, hp 2]
    have hsym : ang 0 ^ 2 * ang 1 ^ 2 + ang 0 ^ 2 * ang 2 ^ 2 +
        ang 1 ^ 2 * ang 2 ^ 2 = 9 / 16 := hsym_cos2
    dsimp only [c]; linear_combination -3 * (bLen ^ 2 * ξ ^ (n - 1) * (n + ξ / bLen)) ^ 2 * hsym
  exact ⟨hsum_b0, hsum_A, hsum_B, hcross, hdisc⟩

/-- Isotropic hexagonal eigenvalues Eq. (818), independent of lattice orientation `θ`. -/
theorem isotropic_hex_eigenvalues_eq {aLen bLen kH n : ℝ}
    (ha : 0 < aLen) (hb : 0 < bLen) (hab : bLen < aLen)
    (hkH : 0 ≤ kH) (hn : 0 ≤ n) (v₁ θ s₁ s₂ : ℝ) :
    let a := isotropicHexVectors aLen θ
    let F := (bLen / aLen) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let ξ := aLen - bLen
    acousticEigenvalue kH n v₁ a F s₁ s₂ =
      (v₁ : ℂ) + (s₁ : ℂ) *
        ((((1 / 2 : ℝ) * bLen *
            Real.sqrt (3 * kH * (n + ξ / bLen) * ξ ^ (n - 1)) : ℝ) : ℂ) *
          Complex.sqrt ((1 + s₂ * (1 / 2 : ℝ) - 2 * ξ / (n * bLen + ξ) : ℝ) : ℂ)) := by
  dsimp only; let a := isotropicHexVectors aLen θ
  let F := (bLen / aLen) • (1 : Matrix (Fin 2) (Fin 2) ℝ); let ξ := aLen - bLen
  have hξ_pos : 0 < ξ := sub_pos.mpr hab; have hnbξ_pos : 0 < n * bLen + ξ := by positivity
  obtain ⟨_, hsum_A, hsum_B, _, hdisc⟩ := isotropic_hex_stiffness_sums ha hb hab n θ
  have hrad : (kH / 2 : ℝ) * ((∑ i : Fin 3, (stiffnessParallel n (a i) (matVec2 F (a i)) -
        stiffnessTransverse n (a i) (matVec2 F (a i)))) +
        s₂ * Real.sqrt (acousticDiscriminant n a F)) =
      (((1 / 2 : ℝ) * bLen) ^ 2 * (3 * kH * (n + ξ / bLen) * ξ ^ (n - 1))) *
        (1 + s₂ * (1 / 2 : ℝ) - 2 * ξ / (n * bLen + ξ)) := by
    rw [Finset.sum_sub_distrib, hsum_A, hsum_B, hdisc, Real.sqrt_sq (by positivity),
      rpow_eq_sub_one_mul hξ_pos n]; field_simp [hnbξ_pos.ne']; ring
  rw [acousticEigenvalue_def, hrad, complex_sqrt_ofReal_mul_nonneg (by positivity),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Chong et al. hyperbolicity thresholds for Hertzian (`n = 3/2`) isotropic hexagonal
compression: `ξ / aLen ≤ 1/3` (all 4 real), `1/3 < ξ / aLen ≤ 9/11` (2 real, 2 complex), and
`9/11 < ξ / aLen` (all 4 complex). -/
theorem isotropic_hex_hyperbolicity_thresholds {aLen bLen kH : ℝ}
    (ha : 0 < aLen) (hb : 0 < bLen) (hab : bLen < aLen) (hkH : 0 < kH) (v₁ θ : ℝ) :
    let a := isotropicHexVectors aLen θ
    let F := (bLen / aLen) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let ξ := aLen - bLen
    (ξ / aLen ≤ 1 / 3 → ∀ s₁ ∈ ({-1, 1} : Finset ℝ), ∀ s₂ ∈ ({-1, 1} : Finset ℝ),
      (acousticEigenvalue kH (3 / 2 : ℝ) v₁ a F s₁ s₂).im = 0) ∧
    (1 / 3 < ξ / aLen → ξ / aLen ≤ 9 / 11 →
      (∀ s₁ ∈ ({-1, 1} : Finset ℝ), (acousticEigenvalue kH (3 / 2 : ℝ) v₁ a F s₁ 1).im = 0) ∧
      (∀ s₁ ∈ ({-1, 1} : Finset ℝ), (acousticEigenvalue kH (3 / 2 : ℝ) v₁ a F s₁ (-1)).im ≠ 0)) ∧
    (9 / 11 < ξ / aLen → ∀ s₁ ∈ ({-1, 1} : Finset ℝ), ∀ s₂ ∈ ({-1, 1} : Finset ℝ),
      (acousticEigenvalue kH (3 / 2 : ℝ) v₁ a F s₁ s₂).im ≠ 0) := by
  dsimp only; let a := isotropicHexVectors aLen θ
  let F := (bLen / aLen) • (1 : Matrix (Fin 2) (Fin 2) ℝ); let ξ := aLen - bLen
  have hξ_pos : 0 < ξ := sub_pos.mpr hab
  let c : ℝ := (1 / 2 : ℝ) * bLen *
    Real.sqrt (3 * kH * ((3 / 2 : ℝ) + ξ / bLen) * ξ ^ ((3 / 2 : ℝ) - 1))
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) hb) (Real.sqrt_pos.mpr (by positivity))
  let rad : ℝ → ℝ := fun s₂ ↦ 1 + s₂ * (1 / 2 : ℝ) - 2 * ξ / ((3 / 2 : ℝ) * bLen + ξ)
  have him_iff : ∀ s₁ ∈ ({-1, 1} : Finset ℝ), ∀ s₂ : ℝ,
      (acousticEigenvalue kH (3 / 2 : ℝ) v₁ a F s₁ s₂).im = 0 ↔ 0 ≤ rad s₂ := by
    intro s₁ hs₁ s₂
    rw [isotropic_hex_eigenvalues_eq ha hb hab hkH.le (by norm_num) v₁ θ s₁ s₂]
    have hs₁_ne : s₁ ≠ 0 := by
      rcases (by simpa using hs₁ : s₁ = -1 ∨ s₁ = 1) with rfl | rfl <;> norm_num
    change ((v₁ : ℂ) + (s₁ : ℂ) * ((c : ℂ) * Complex.sqrt ((rad s₂ : ℝ) : ℂ))).im = 0 ↔ _
    rw [show ((v₁ : ℂ) + (s₁ : ℂ) * ((c : ℂ) * Complex.sqrt ((rad s₂ : ℝ) : ℂ))).im =
        (s₁ * c) * (Complex.sqrt ((rad s₂ : ℝ) : ℂ)).im by simp [mul_assoc],
      mul_eq_zero, or_iff_right (mul_ne_zero hs₁_ne hc_pos.ne'),
      complex_sqrt_ofReal_im_eq_zero_iff]
  have hden : (3 / 2 : ℝ) * bLen + ξ = (3 * aLen - ξ) / 2 := by dsimp only [ξ]; ring
  have hden_pos : 0 < 3 * aLen - ξ := by dsimp only [ξ]; linarith
  have hp : rad 1 = (9 * aLen - 11 * ξ) / (2 * (3 * aLen - ξ)) := by
    dsimp only [rad]; rw [hden]; field_simp; ring
  have hn : rad (-1) = (3 * aLen - 9 * ξ) / (2 * (3 * aLen - ξ)) := by
    dsimp only [rad]; rw [hden]; field_simp; ring
  refine ⟨fun hle s₁ hs₁ s₂ hs₂ ↦ ?_, fun hgt hle ↦ ?_, fun hgt s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · have h9 : 3 * ξ ≤ aLen := by linarith [(div_le_iff₀ ha).mp hle]
    rw [him_iff s₁ hs₁ s₂]
    rcases (by simpa using hs₂ : s₂ = -1 ∨ s₂ = 1) with rfl | rfl <;>
      [rw [hn]; rw [hp]] <;> exact div_nonneg (by linarith) (by positivity)
  · have h3 : aLen < 3 * ξ := by linarith [(lt_div_iff₀ ha).mp hgt]
    have h11 : 11 * ξ ≤ 9 * aLen := by linarith [(div_le_iff₀ ha).mp hle]
    exact ⟨fun s₁ hs₁ ↦ by
        rw [him_iff s₁ hs₁ 1, hp]; exact div_nonneg (by linarith) (by positivity),
      fun s₁ hs₁ ↦ by
        rw [ne_eq, him_iff s₁ hs₁ (-1), hn, not_le]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
  · have h11 : 9 * aLen < 11 * ξ := by linarith [(lt_div_iff₀ ha).mp hgt]
    rw [ne_eq, him_iff s₁ hs₁ s₂, not_le]
    rcases (by simpa using hs₂ : s₂ = -1 ∨ s₂ = 1) with rfl | rfl <;>
      [rw [hn]; rw [hp]] <;> exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Instability condition `A < B ↔ ‖b‖ < ‖a‖ / (n + 1)` (`main_text.tex:825`), giving `0.4 ‖a‖`
for Hertzian `n = 3/2`. -/
theorem stiffnessParallel_lt_stiffnessTransverse_iff {n : ℝ} (hn : 0 < n)
    {a b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) (hb0 : b 0 ≠ 0) (hξ : ‖b‖ < ‖a‖) :
    (stiffnessParallel n a b < stiffnessTransverse n a b ↔ ‖b‖ < ‖a‖ / (n + 1)) ∧
    (‖a‖ / ((3 / 2 : ℝ) + 1) = (2 / 5 : ℝ) * ‖a‖) ∧ ((2 / 5 : ℝ) = (0.4 : ℝ)) := by
  let ξ := compression a b
  have hξ_eq : ξ = ‖a‖ - ‖b‖ := by
    dsimp only [ξ]; rw [compression_def]; exact max_eq_left (sub_pos.mpr hξ).le
  have hξ_pos : 0 < ξ := by linarith
  refine ⟨?_, by ring, by norm_num⟩
  rw [stiffnessParallel_def, stiffnessTransverse_def]
  change n * b 0 ^ 2 * ξ ^ (n - 1) < b 0 ^ 2 / ‖b‖ * ξ ^ n ↔ ‖b‖ < ‖a‖ / (n + 1)
  rw [rpow_eq_sub_one_mul hξ_pos n,
    show n * b 0 ^ 2 * ξ ^ (n - 1) = (b 0 ^ 2 * ξ ^ (n - 1)) * n by ring,
    show b 0 ^ 2 / ‖b‖ * (ξ ^ (n - 1) * ξ) = (b 0 ^ 2 * ξ ^ (n - 1)) * (ξ / ‖b‖) by ring,
    mul_lt_mul_iff_right₀ (mul_pos (sq_pos_iff.mpr hb0) (Real.rpow_pos_of_pos hξ_pos _)),
    lt_div_iff₀ (norm_pos_iff.mpr hb), hξ_eq, lt_div_iff₀ (by linarith : 0 < n + 1)]
  constructor <;> intro h <;> linarith

/-! ### 6. Isotropic Sound Speed Ratio and `F^{1/6}` Scaling (Eqs. 991, 997) -/

/-- Leading-order isotropic longitudinal wave speed `c_L` from Eq. (991). -/
noncomputable def isotropicWaveSpeedLong (aLen kH n ξ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n * ξ ^ (n - 1)) * Real.sqrt (1 + 1 / 2)

lemma isotropicWaveSpeedLong_def (aLen kH n ξ : ℝ) :
    isotropicWaveSpeedLong aLen kH n ξ =
      (1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n * ξ ^ (n - 1)) * Real.sqrt (1 + 1 / 2) := by rfl

/-- Leading-order isotropic transverse wave speed `c_T` from Eq. (991). -/
noncomputable def isotropicWaveSpeedTrans (aLen kH n ξ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n * ξ ^ (n - 1)) * Real.sqrt (1 - 1 / 2)

lemma isotropicWaveSpeedTrans_def (aLen kH n ξ : ℝ) :
    isotropicWaveSpeedTrans aLen kH n ξ =
      (1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n * ξ ^ (n - 1)) * Real.sqrt (1 - 1 / 2) := by rfl

/-- Isotropic longitudinal-to-transverse sound speed ratio `c_L = √3 * c_T`
(`main_text.tex:995`). -/
theorem isotropicWaveSpeed_ratio (aLen kH n ξ : ℝ) :
    isotropicWaveSpeedLong aLen kH n ξ = Real.sqrt 3 * isotropicWaveSpeedTrans aLen kH n ξ := by
  rw [isotropicWaveSpeedLong_def, isotropicWaveSpeedTrans_def,
    show Real.sqrt (1 + 1 / 2 : ℝ) = Real.sqrt 3 * Real.sqrt (1 - 1 / 2 : ℝ) by
      rw [show (1 + 1 / 2 : ℝ) = 3 * (1 - 1 / 2) by norm_num, Real.sqrt_mul (by norm_num)]]; ring

/-- Power-law scaling `c_L, c_T ∝ F^{(n-1)/(2n)}` for `F = κ ξ^n`, specializing to `F^{1/6}` at
Hertzian `n = 3/2` (`main_text.tex:997`). -/
theorem isotropicWaveSpeed_power_law {aLen kH n κ : ℝ}
    (hkH : 0 ≤ kH) (hn : 0 < n) (hκ : 0 < κ) :
    (∃ C_L C_T : ℝ, (0 < aLen → 0 < kH → 0 < C_L ∧ 0 < C_T) ∧
      ∀ {ξ : ℝ}, 0 < ξ → let F := κ * ξ ^ n
        isotropicWaveSpeedLong aLen kH n ξ = C_L * F ^ ((n - 1) / (2 * n)) ∧
        isotropicWaveSpeedTrans aLen kH n ξ = C_T * F ^ ((n - 1) / (2 * n))) ∧
    (((3 / 2 : ℝ) - 1) / (2 * (3 / 2 : ℝ)) = (1 / 6 : ℝ)) := by
  refine ⟨⟨(1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n) * Real.sqrt (1 + 1 / 2) *
        κ ^ (-((n - 1) / (2 * n))),
      (1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n) * Real.sqrt (1 - 1 / 2) *
        κ ^ (-((n - 1) / (2 * n))), fun ha hk ↦ ⟨by positivity, by positivity⟩, ?_⟩, by norm_num⟩
  intro ξ hξ; dsimp only
  have hsqrt_xi : Real.sqrt (3 * kH * n * ξ ^ (n - 1)) =
      Real.sqrt (3 * kH * n) * ξ ^ ((n - 1) / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (ξ ^ (n - 1)), ← Real.rpow_mul hξ.le]
    congr 2; ring
  have hrpow_F : (κ * ξ ^ n) ^ ((n - 1) / (2 * n)) =
      κ ^ ((n - 1) / (2 * n)) * ξ ^ ((n - 1) / 2) := by
    rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hξ.le n), ← Real.rpow_mul hξ.le]
    congr 1; field_simp
  have hκ_inv : κ ^ (-((n - 1) / (2 * n))) * κ ^ ((n - 1) / (2 * n)) = 1 := by
    rw [← Real.rpow_add hκ, neg_add_cancel, Real.rpow_zero]
  have h1 : ∀ s : ℝ, (1 / 2 : ℝ) * aLen * (Real.sqrt (3 * kH * n) * ξ ^ ((n - 1) / 2)) * s =
      (1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n) * s * κ ^ (-((n - 1) / (2 * n))) *
        (κ ^ ((n - 1) / (2 * n)) * ξ ^ ((n - 1) / 2)) := fun s ↦ by
    linear_combination -((1 / 2 : ℝ) * aLen * Real.sqrt (3 * kH * n) * s *
      ξ ^ ((n - 1) / 2)) * hκ_inv
  exact ⟨by rw [isotropicWaveSpeedLong_def, hsqrt_xi, hrpow_F]; exact h1 _,
    by rw [isotropicWaveSpeedTrans_def, hsqrt_xi, hrpow_F]; exact h1 _⟩

end Papers.arxiv_2610_31738
