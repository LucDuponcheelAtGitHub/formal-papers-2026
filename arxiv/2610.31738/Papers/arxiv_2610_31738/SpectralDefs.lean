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

public import Papers.arxiv_2610_31738.Defs

/-!
# Spectral and Jacobian Definitions for 2D Granular Wave Model

Definitions of the 7x7 non-conservative Jacobians `A(U)` and `B(U)`, the quasi-conservative
Jacobian `Ã(U)`, the split mass-momentum Jacobians `A₁₁(U)` and `B₁₁(U)`, acoustic eigenvalues,
and Appendix A/B/C eigenvector families (both printed and sharply repaired forms) for
`arXiv:2610.31738v2`.

## Main declarations
- `Papers.«arxiv-2610.31738».jacobianA`, `Papers.«arxiv-2610.31738».jacobianAPrinted`,
  `Papers.«arxiv-2610.31738».jacobianB`: repaired, printed, and `y`-direction 7x7 Jacobians.
- `Papers.«arxiv-2610.31738».quasiConservativeJacobian`,
  `Papers.«arxiv-2610.31738».splitVelocityJacobian`,
  `Papers.«arxiv-2610.31738».splitVelocityJacobianY`: Appendix B and C Jacobians.
- `Papers.«arxiv-2610.31738».acousticDiscriminant`,
  `Papers.«arxiv-2610.31738».acousticEigenvalue`: general multi-contact eigenvalues.
- `Papers.«arxiv-2610.31738».appAR1Repaired`, `Papers.«arxiv-2610.31738».appAR2Repaired`,
  `Papers.«arxiv-2610.31738».appAR3Repaired`, `Papers.«arxiv-2610.31738».appARj`,
  `Papers.«arxiv-2610.31738».appARjScaled`, `Papers.«arxiv-2610.31738».appARjTransverse`,
  `Papers.«arxiv-2610.31738».appCYEigval`, `Papers.«arxiv-2610.31738».appCYEigvec`:
  repaired eigenvectors for `A(U)` and split block `B₁₁(U)`.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), Section 3, Section 3.3,
  and Appendices A–C.

## Formalization notes
- See `Papers/arxiv-2610.31738/README.md` (`## Formalization Notes`) for formula discrepancies in
  `main_text.tex` lines 1134, 1140–1184, 1195, and 1250–1251.
-/

public section

namespace Papers.arxiv_2610_31738

/-- Exact Jacobian entry `A_{2,4}` (row 2, col 4 in 1-based indexing). -/
noncomputable def jacA24 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
      ((‖b‖ ^ 2 + b 1 ^ 2) * ξ - b 0 ^ 2 * n * ‖b‖)

lemma jacA24_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA24 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
        ((‖b‖ ^ 2 + b 1 ^ 2) * ξ - b 0 ^ 2 * n * ‖b‖) := by rfl

/-- Exact Jacobian entry `A_{2,5}`. -/
noncomputable def jacA25 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 1 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
      ((‖b‖ ^ 2 + b 1 ^ 2) * ξ - n * b 0 ^ 2 * ‖b‖)

lemma jacA25_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA25 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 1 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
        ((‖b‖ ^ 2 + b 1 ^ 2) * ξ - n * b 0 ^ 2 * ‖b‖) := by rfl

/-- Exact Jacobian entry `A_{2,6}`. -/
noncomputable def jacA26 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 0 * b 1 * b 0 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ)

lemma jacA26_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA26 kH n a F = -kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 0 * b 1 * b 0 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ) := by rfl

/-- Exact Jacobian entry `A_{2,7}`. -/
noncomputable def jacA27 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 1 * b 1 * b 0 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ)

lemma jacA27_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA27 kH n a F = -kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 1 * b 1 * b 0 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ) := by rfl

/-- Exact Jacobian entry `A_{3,4}`. -/
noncomputable def jacA34 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 0 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 1 ^ 2 * ξ - b 0 ^ 2 * n * ‖b‖)

lemma jacA34_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA34 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 0 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 1 ^ 2 * ξ - b 0 ^ 2 * n * ‖b‖) := by rfl

/-- Exact Jacobian entry `A_{3,5}`. -/
noncomputable def jacA35 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 1 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 1 ^ 2 * ξ - n * b 0 ^ 2 * ‖b‖)

lemma jacA35_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA35 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 1 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 1 ^ 2 * ξ - n * b 0 ^ 2 * ‖b‖) := by rfl

/-- Exact Jacobian entry `A_{3,6}`. -/
noncomputable def jacA36 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖)

lemma jacA36_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA36 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖) := by rfl

/-- Repaired exact Jacobian entry `A_{3,7}` (denominator `‖b‖^3`). -/
noncomputable def jacA37 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 1 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖)

lemma jacA37_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA37 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 1 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖) := by rfl

/-- Printed Jacobian entry `A_{3,7}` in Appendix A (`main_text.tex:1134`, `‖b‖^2`). -/
noncomputable def jacA37Printed {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 1 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 2 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖)

lemma jacA37Printed_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacA37Printed kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 1 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 2 * (b 0 ^ 2 * ξ - n * b 1 ^ 2 * ‖b‖) := by rfl

/-- Leading-order non-conservative 7x7 Jacobian matrix `A(U)` along the `x`-axis. -/
noncomputable def jacobianA {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 1 => 1
    | 1, 0 => kH * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) - v₁ ^ 2
    | 1, 1 => 2 * v₁
    | 1, 3 => jacA24 kH n a F
    | 1, 4 => jacA25 kH n a F
    | 1, 5 => jacA26 kH n a F
    | 1, 6 => jacA27 kH n a F
    | 2, 0 =>
      kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
    | 2, 1 => v₂
    | 2, 2 => v₁
    | 2, 3 => jacA34 kH n a F
    | 2, 4 => jacA35 kH n a F
    | 2, 5 => jacA36 kH n a F
    | 2, 6 => jacA37 kH n a F
    | 3, 3 => v₁
    | 4, 4 => v₁
    | 5, 0 => F 0 0 * v₂ - F 1 0 * v₁
    | 5, 1 => F 1 0
    | 5, 2 => -F 0 0
    | 5, 5 => v₁
    | 6, 0 => F 0 1 * v₂ - F 1 1 * v₁
    | 6, 1 => F 1 1
    | 6, 2 => -F 0 1
    | 6, 6 => v₁
    | _, _ => 0

lemma jacobianA_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianA kH n v₁ v₂ a F =
      Matrix.of fun r c ↦ match r, c with
        | 0, 1 => 1
        | 1, 0 => kH * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) - v₁ ^ 2
        | 1, 1 => 2 * v₁
        | 1, 3 => jacA24 kH n a F
        | 1, 4 => jacA25 kH n a F
        | 1, 5 => jacA26 kH n a F
        | 1, 6 => jacA27 kH n a F
        | 2, 0 =>
          kH * (∑ i : Fin m,
            let b := matVec2 F (a i)
            n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
        | 2, 1 => v₂
        | 2, 2 => v₁
        | 2, 3 => jacA34 kH n a F
        | 2, 4 => jacA35 kH n a F
        | 2, 5 => jacA36 kH n a F
        | 2, 6 => jacA37 kH n a F
        | 3, 3 => v₁
        | 4, 4 => v₁
        | 5, 0 => F 0 0 * v₂ - F 1 0 * v₁
        | 5, 1 => F 1 0
        | 5, 2 => -F 0 0
        | 5, 5 => v₁
        | 6, 0 => F 0 1 * v₂ - F 1 1 * v₁
        | 6, 1 => F 1 1
        | 6, 2 => -F 0 1
        | 6, 6 => v₁
        | _, _ => 0 := by rfl

/-- Literal printed Appendix A matrix `A_printed` (using `jacA37Printed` at `(2, 6)`). -/
noncomputable def jacobianAPrinted {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r c ↦
    if r = 2 ∧ c = 6 then jacA37Printed kH n a F else jacobianA kH n v₁ v₂ a F r c

lemma jacobianAPrinted_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianAPrinted kH n v₁ v₂ a F =
      Matrix.of fun r c ↦
        if r = 2 ∧ c = 6 then jacA37Printed kH n a F else jacobianA kH n v₁ v₂ a F r c := by
  rfl

/-- Quasi-conservative 7x7 Jacobian `Ã` from Appendix B. -/
noncomputable def quasiConservativeJacobian {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 3, 3 => 0
    | 4, 4 => 0
    | 5, 3 => -v₂
    | 6, 4 => -v₂
    | _, _ => jacobianA kH n v₁ v₂ a F r c

lemma quasiConservativeJacobian_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    quasiConservativeJacobian kH n v₁ v₂ a F =
      Matrix.of fun r c ↦ match r, c with
        | 3, 3 => 0
        | 4, 4 => 0
        | 5, 3 => -v₂
        | 6, 4 => -v₂
        | _, _ => jacobianA kH n v₁ v₂ a F r c := by rfl

/-- Mass-momentum 3x3 Jacobian `A₁₁` of the Godunov-split system from Appendix C. -/
noncomputable def splitVelocityJacobian {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 1 => 1
    | 1, 0 => kH * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) - v₁ ^ 2
    | 1, 1 => 2 * v₁
    | 2, 0 =>
      kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
    | 2, 1 => v₂
    | 2, 2 => v₁
    | _, _ => 0

lemma splitVelocityJacobian_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    splitVelocityJacobian kH n v₁ v₂ a F =
      Matrix.of fun r c ↦ match r, c with
        | 0, 1 => 1
        | 1, 0 => kH * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) - v₁ ^ 2
        | 1, 1 => 2 * v₁
        | 2, 0 =>
          kH * (∑ i : Fin m,
            let b := matVec2 F (a i)
            n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
        | 2, 1 => v₂
        | 2, 2 => v₁
        | _, _ => 0 := by rfl

/-- Nested discriminant inside the general acoustic eigenvalue formula Eq. (3.15)/(752). -/
noncomputable def acousticDiscriminant {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (∑ i : Fin m, (stiffnessParallel n (a i) (matVec2 F (a i)) +
    stiffnessTransverse n (a i) (matVec2 F (a i)))) ^ 2 -
    4 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
      let bi := matVec2 F (a i)
      let bj := matVec2 F (a j)
      (stiffnessParallel n (a i) bi + stiffnessTransverse n (a i) bi) *
        (stiffnessParallel n (a j) bj + stiffnessTransverse n (a j) bj) *
        (cross2 bi bj / (‖bi‖ * ‖bj‖)) ^ 2

lemma acousticDiscriminant_def {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    acousticDiscriminant n a F =
      (∑ i : Fin m, (stiffnessParallel n (a i) (matVec2 F (a i)) +
        stiffnessTransverse n (a i) (matVec2 F (a i)))) ^ 2 -
        4 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          let bi := matVec2 F (a i)
          let bj := matVec2 F (a j)
          (stiffnessParallel n (a i) bi + stiffnessTransverse n (a i) bi) *
            (stiffnessParallel n (a j) bj + stiffnessTransverse n (a j) bj) *
            (cross2 bi bj / (‖bi‖ * ‖bj‖)) ^ 2 := by rfl

/-- General complex acoustic eigenvalues `v₁ + s₁ * √(k_H / 2 * (S_diff + s₂ * √Δ))`. -/
noncomputable def acousticEigenvalue {m : ℕ} (kH n v₁ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (s₁ s₂ : ℝ) : ℂ :=
  (v₁ : ℂ) + (s₁ : ℂ) * Complex.sqrt (((kH / 2 : ℝ) *
    ((∑ i : Fin m, (stiffnessParallel n (a i) (matVec2 F (a i)) -
        stiffnessTransverse n (a i) (matVec2 F (a i)))) +
      s₂ * Real.sqrt (acousticDiscriminant n a F)) : ℝ) : ℂ)

lemma acousticEigenvalue_def {m : ℕ} (kH n v₁ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (s₁ s₂ : ℝ) :
    acousticEigenvalue kH n v₁ a F s₁ s₂ =
      (v₁ : ℂ) + (s₁ : ℂ) * Complex.sqrt (((kH / 2 : ℝ) *
        ((∑ i : Fin m, (stiffnessParallel n (a i) (matVec2 F (a i)) -
            stiffnessTransverse n (a i) (matVec2 F (a i)))) +
          s₂ * Real.sqrt (acousticDiscriminant n a F)) : ℝ) : ℂ) := by rfl

/-- Scalar `C` in Appendix A (`C = A_{2,7} A_{3,5} - A_{2,5} A_{3,7}`). -/
noncomputable def appACcal {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  jacA27 kH n a F * jacA35 kH n a F - jacA25 kH n a F * jacA37 kH n a F

/-- Scalar `D` in Appendix A. -/
noncomputable def appADcal {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  jacA37 kH n a F * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) -
    jacA27 kH n a F *
      (∑ i : Fin m,
        let b := matVec2 F (a i)
        stiffnessParallel n (a i) b * (b 1 / b 0))

/-- Scalar `E` in Appendix A (repaired with `bᵢʸ / bᵢˣ`). -/
noncomputable def appAEcal {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -jacA35 kH n a F * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) +
    jacA25 kH n a F *
      (∑ i : Fin m,
        let b := matVec2 F (a i)
        stiffnessParallel n (a i) b * (b 1 / b 0))

/-- Literal printed scalar `E` from Appendix A (`main_text.tex:1183`, using `bᵢʸ * bᵢˣ`). -/
noncomputable def appAEcalPrinted {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -jacA35 kH n a F * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) +
    jacA25 kH n a F *
      (∑ i : Fin m,
        let b := matVec2 F (a i)
        stiffnessParallel n (a i) b * (b 1 * b 0))

/-- Scalar `F` in Appendix A (`k_H ∑ᵢ bᵢˣ bᵢʸ / ‖bᵢ‖² (Aᵢ + Bᵢ)`). -/
noncomputable def appAFcal {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    b 0 * b 1 / ‖b‖ ^ 2 *
      (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b)

/-- Complex scalar `G_j` in Appendix A for eigenvalue `λ`. -/
noncomputable def appAGcal {m : ℕ} (kH n v₁ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : ℂ) : ℂ :=
  (lam - (v₁ : ℂ)) ^ 2 +
    ((kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      (b 0 ^ 2 * stiffnessTransverse n (a i) b -
        b 1 ^ 2 * stiffnessParallel n (a i) b) / ‖b‖ ^ 2 : ℝ) : ℂ)

/-- Literal printed eigenvector `r₁` from Appendix A (`main_text.tex:1140-1145`). -/
noncomputable def appAR1Printed {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 7 → ℝ :=
  let c := appACcal kH n a F
  ![1, v₁, v₂, 0, appADcal kH n a F / c, 0, appAEcalPrinted kH n a F / c]

/-- Repaired eigenvector `r₁*` for eigenvalue `v₁` (`k_H * D / C`, `k_H * E / C`). -/
noncomputable def appAR1Repaired {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 7 → ℝ :=
  let c := appACcal kH n a F
  ![1, v₁, v₂, 0, kH * appADcal kH n a F / c, 0, kH * appAEcal kH n a F / c]

/-- Literal printed eigenvector `r₂` from Appendix A (`main_text.tex:1147-1153`). -/
noncomputable def appAR2Printed {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 7 → ℝ :=
  ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    (a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 7) •
      ![0, 0, 0, n * b 1 ^ 2 * ‖b‖ - b 0 ^ 2 * ξ, 0,
        (b 1 ^ 2 + ‖b‖ ^ 2) * ξ - n * b 0 ^ 2 * ‖b‖, 0]

/-- Repaired eigenvector `r₂*` in the `λ = v₁` eigenspace. -/
noncomputable def appAR2Repaired {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 7 → ℝ :=
  ![0, 0, 0, appACcal kH n a F,
    jacA24 kH n a F * jacA37 kH n a F - jacA34 kH n a F * jacA27 kH n a F,
    0,
    jacA34 kH n a F * jacA25 kH n a F - jacA24 kH n a F * jacA35 kH n a F]

/-- Literal printed eigenvector `r₃` from Appendix A (`main_text.tex:1155-1160`). -/
noncomputable def appAR3Printed {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 7 → ℝ :=
  ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    (a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3) •
      ![0, 0, 0,
        (a i 1 * b 1 / (a i 0 * b 0)) * (n * b 0 ^ 2 * ‖b‖ - b 1 ^ 2 * ξ),
        n * b 0 ^ 2 * ‖b‖ - (b 1 ^ 2 + ‖b‖ ^ 2) * ξ, 0, 0]

/-- Repaired eigenvector `r₃*` in the `λ = v₁` eigenspace. -/
noncomputable def appAR3Repaired {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 7 → ℝ :=
  ![0, 0, 0, 0,
    jacA26 kH n a F * jacA37 kH n a F - jacA36 kH n a F * jacA27 kH n a F,
    appACcal kH n a F,
    jacA36 kH n a F * jacA25 kH n a F - jacA26 kH n a F * jacA35 kH n a F]

/-- Acoustic eigenvector `r_j` in `Fin 7 → ℂ` for `j ∈ {4, 5, 6, 7}` (when `G_j ≠ 0`). -/
noncomputable def appARj {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : ℂ) : Fin 7 → ℂ :=
  let ratio : ℂ := (appAFcal kH n a F : ℂ) / appAGcal kH n v₁ a F lam
  ![1, lam, (v₂ : ℂ) + (lam - (v₁ : ℂ)) * ratio, 0, 0,
    (F 1 0 : ℂ) - (F 0 0 : ℂ) * ratio, (F 1 1 : ℂ) - (F 0 1 : ℂ) * ratio]

/-- Division-free scaled acoustic eigenvector `G_j • r_j` in `Fin 7 → ℂ`. -/
noncomputable def appARjScaled {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : ℂ) : Fin 7 → ℂ :=
  let f : ℂ := (appAFcal kH n a F : ℂ)
  let g : ℂ := appAGcal kH n v₁ a F lam
  ![g, lam * g, (v₂ : ℂ) * g + (lam - (v₁ : ℂ)) * f, 0, 0,
    (F 1 0 : ℂ) * g - (F 0 0 : ℂ) * f, (F 1 1 : ℂ) * g - (F 0 1 : ℂ) * f]

/-- Transverse acoustic eigenvector for the decoupled branch `F = 0, G_j = 0`. -/
noncomputable def appARjTransverse (v₁ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : ℂ) : Fin 7 → ℂ :=
  ![0, 0, lam - (v₁ : ℂ), 0, 0, -(F 0 0 : ℂ), -(F 0 1 : ℂ)]

/-- Printed split-system eigenvalue `v₁ + s √(∑ᵢ Aᵢ)` from Appendix C (`main_text.tex:1250`). -/
noncomputable def appCEigvalPrinted {m : ℕ} (n v₁ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  v₁ + s * Real.sqrt (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)))

/-- Printed split-system eigenvector from Appendix C (`main_text.tex:1251`). -/
noncomputable def appCEigvecPrinted {m : ℕ} (n v₁ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 3 → ℝ :=
  let sumA := ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))
  let sumCross := ∑ i : Fin m,
    let b := matVec2 F (a i)
    (b 1 / b 0) * stiffnessParallel n (a i) b
  ![1, appCEigvalPrinted n v₁ s a F, s * sumCross / sumA]

/-- Repaired split-system eigenvalue `v₁ + s √(k_H ∑ᵢ Aᵢ)` of `A₁₁`. -/
noncomputable def appCEigvalRepaired {m : ℕ} (kH n v₁ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  v₁ + s * Real.sqrt (kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i)))

/-- Repaired split-system eigenvector of `A₁₁`. -/
noncomputable def appCEigvecRepaired {m : ℕ} (kH n v₁ v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin 3 → ℝ :=
  let sumA := ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))
  let sumCross := ∑ i : Fin m,
    let b := matVec2 F (a i)
    (b 1 / b 0) * stiffnessParallel n (a i) b
  ![1, appCEigvalRepaired kH n v₁ s a F,
    v₂ + s * Real.sqrt kH * sumCross / Real.sqrt sumA]

lemma appACcal_def {m : ℕ} (kH n : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appACcal kH n a F =
      jacA27 kH n a F * jacA35 kH n a F - jacA25 kH n a F * jacA37 kH n a F := by rfl

lemma appADcal_def {m : ℕ} (kH n : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appADcal kH n a F =
      jacA37 kH n a F * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) -
        jacA27 kH n a F *
          (∑ i : Fin m,
            let b := matVec2 F (a i)
            stiffnessParallel n (a i) b * (b 1 / b 0)) := by rfl

lemma appAEcal_def {m : ℕ} (kH n : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAEcal kH n a F =
      -jacA35 kH n a F * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) +
        jacA25 kH n a F *
          (∑ i : Fin m,
            let b := matVec2 F (a i)
            stiffnessParallel n (a i) b * (b 1 / b 0)) := by rfl

lemma appAEcalPrinted_def {m : ℕ} (kH n : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAEcalPrinted kH n a F =
      -jacA35 kH n a F * (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) +
        jacA25 kH n a F *
          (∑ i : Fin m,
            let b := matVec2 F (a i)
            stiffnessParallel n (a i) b * (b 1 * b 0)) := by rfl

lemma appAFcal_def {m : ℕ} (kH n : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAFcal kH n a F =
      kH * ∑ i : Fin m,
        let b := matVec2 F (a i)
        b 0 * b 1 / ‖b‖ ^ 2 *
          (stiffnessParallel n (a i) b + stiffnessTransverse n (a i) b) := by rfl

lemma appAGcal_def {m : ℕ} (kH n v₁ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    appAGcal kH n v₁ a F lam =
      (lam - (v₁ : ℂ)) ^ 2 +
        ((kH * ∑ i : Fin m,
          let b := matVec2 F (a i)
          (b 0 ^ 2 * stiffnessTransverse n (a i) b -
            b 1 ^ 2 * stiffnessParallel n (a i) b) / ‖b‖ ^ 2 : ℝ) : ℂ) := by rfl

lemma appAR1Printed_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAR1Printed kH n v₁ v₂ a F =
      let c := appACcal kH n a F
      ![1, v₁, v₂, 0, appADcal kH n a F / c, 0, appAEcalPrinted kH n a F / c] := by rfl

lemma appAR1Repaired_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAR1Repaired kH n v₁ v₂ a F =
      let c := appACcal kH n a F
      ![1, v₁, v₂, 0, kH * appADcal kH n a F / c, 0, kH * appAEcal kH n a F / c] := by rfl

lemma appAR2Printed_def {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAR2Printed n a F =
      ∑ i : Fin m,
        let b := matVec2 F (a i)
        let ξ := compression (a i) b
        (a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 7) •
          ![0, 0, 0, n * b 1 ^ 2 * ‖b‖ - b 0 ^ 2 * ξ, 0,
            (b 1 ^ 2 + ‖b‖ ^ 2) * ξ - n * b 0 ^ 2 * ‖b‖, 0] := by rfl

lemma appAR2Repaired_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAR2Repaired kH n a F =
      ![0, 0, 0, appACcal kH n a F,
        jacA24 kH n a F * jacA37 kH n a F - jacA34 kH n a F * jacA27 kH n a F,
        0,
        jacA34 kH n a F * jacA25 kH n a F - jacA24 kH n a F * jacA35 kH n a F] := by rfl

lemma appAR3Printed_def {m : ℕ} (n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAR3Printed n a F =
      ∑ i : Fin m,
        let b := matVec2 F (a i)
        let ξ := compression (a i) b
        (a i 0 * b 0 * ξ ^ (n - 1) / ‖b‖ ^ 3) •
          ![0, 0, 0,
            (a i 1 * b 1 / (a i 0 * b 0)) * (n * b 0 ^ 2 * ‖b‖ - b 1 ^ 2 * ξ),
            n * b 0 ^ 2 * ‖b‖ - (b 1 ^ 2 + ‖b‖ ^ 2) * ξ, 0, 0] := by rfl

lemma appAR3Repaired_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appAR3Repaired kH n a F =
      ![0, 0, 0, 0,
        jacA26 kH n a F * jacA37 kH n a F - jacA36 kH n a F * jacA27 kH n a F,
        appACcal kH n a F,
        jacA36 kH n a F * jacA25 kH n a F - jacA26 kH n a F * jacA35 kH n a F] := by rfl

lemma appARj_def {m : ℕ} (kH n v₁ v₂ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin 2))
    (F : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    appARj kH n v₁ v₂ a F lam =
      let ratio : ℂ := (appAFcal kH n a F : ℂ) / appAGcal kH n v₁ a F lam
      ![1, lam, (v₂ : ℂ) + (lam - (v₁ : ℂ)) * ratio, 0, 0,
        (F 1 0 : ℂ) - (F 0 0 : ℂ) * ratio, (F 1 1 : ℂ) - (F 0 1 : ℂ) * ratio] := by rfl

lemma appARjScaled_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : ℂ) :
    appARjScaled kH n v₁ v₂ a F lam =
      let f : ℂ := (appAFcal kH n a F : ℂ)
      let g : ℂ := appAGcal kH n v₁ a F lam
      ![g, lam * g, (v₂ : ℂ) * g + (lam - (v₁ : ℂ)) * f, 0, 0,
        (F 1 0 : ℂ) * g - (F 0 0 : ℂ) * f, (F 1 1 : ℂ) * g - (F 0 1 : ℂ) * f] := by rfl

lemma appARjTransverse_def (v₁ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    appARjTransverse v₁ F lam =
      ![0, 0, lam - (v₁ : ℂ), 0, 0, -(F 0 0 : ℂ), -(F 0 1 : ℂ)] := by rfl

lemma appCEigvalPrinted_def {m : ℕ} (n v₁ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appCEigvalPrinted n v₁ s a F =
      v₁ + s * Real.sqrt (∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) := by rfl

lemma appCEigvecPrinted_def {m : ℕ} (n v₁ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appCEigvecPrinted n v₁ s a F =
      let sumA := ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))
      let sumCross := ∑ i : Fin m,
        let b := matVec2 F (a i)
        (b 1 / b 0) * stiffnessParallel n (a i) b
      ![1, appCEigvalPrinted n v₁ s a F, s * sumCross / sumA] := by rfl

lemma appCEigvalRepaired_def {m : ℕ} (kH n v₁ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appCEigvalRepaired kH n v₁ s a F =
      v₁ + s * Real.sqrt (kH * ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))) := by
  rfl

lemma appCEigvecRepaired_def {m : ℕ} (kH n v₁ v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appCEigvecRepaired kH n v₁ v₂ s a F =
      let sumA := ∑ i : Fin m, stiffnessParallel n (a i) (matVec2 F (a i))
      let sumCross := ∑ i : Fin m,
        let b := matVec2 F (a i)
        (b 1 / b 0) * stiffnessParallel n (a i) b
      ![1, appCEigvalRepaired kH n v₁ s a F,
        v₂ + s * Real.sqrt kH * sumCross / Real.sqrt sumA] := by rfl

/-- Exact `y`-direction Jacobian entry `B_{3,4}` (`(2, 3)` in 0-based indexing). -/
noncomputable def jacB34 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 0 * b 0 * b 1 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ)

lemma jacB34_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacB34 kH n a F = -kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 0 * b 0 * b 1 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ) := by rfl

/-- Exact `y`-direction Jacobian entry `B_{3,5}` (`(2, 4)` in 0-based indexing). -/
noncomputable def jacB35 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 1 * b 0 * b 1 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ)

lemma jacB35_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacB35 kH n a F = -kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 1 * b 0 * b 1 ^ 2 * ξ ^ (n - 1) / ‖b‖ ^ 3 * (n * ‖b‖ + ξ) := by rfl

/-- Exact `y`-direction Jacobian entry `B_{3,6}` (`(2, 5)` in 0-based indexing). -/
noncomputable def jacB36 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 0 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
      ((‖b‖ ^ 2 + b 0 ^ 2) * ξ - b 1 ^ 2 * n * ‖b‖)

lemma jacB36_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacB36 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 0 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
        ((‖b‖ ^ 2 + b 0 ^ 2) * ξ - b 1 ^ 2 * n * ‖b‖) := by rfl

/-- Exact `y`-direction Jacobian entry `B_{3,7}` (`(2, 6)` in 0-based indexing). -/
noncomputable def jacB37 {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  kH * ∑ i : Fin m,
    let b := matVec2 F (a i)
    let ξ := compression (a i) b
    a i 1 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
      ((‖b‖ ^ 2 + b 0 ^ 2) * ξ - n * b 1 ^ 2 * ‖b‖)

lemma jacB37_def {m : ℕ} (kH n : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacB37 kH n a F = kH * ∑ i : Fin m,
      let b := matVec2 F (a i)
      let ξ := compression (a i) b
      a i 1 * b 1 * ξ ^ (n - 1) / ‖b‖ ^ 3 *
        ((‖b‖ ^ 2 + b 0 ^ 2) * ξ - n * b 1 ^ 2 * ‖b‖) := by rfl

/-- Longitudinal wave stiffness quantity along the `y`-axis `A_i^y = n * (bᵢʸ)² * ξᵢ^{n-1}`. -/
noncomputable def stiffnessParallelY (n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  n * (b 1) ^ 2 * (compression a b) ^ (n - 1)

lemma stiffnessParallelY_def (n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    stiffnessParallelY n a b = n * (b 1) ^ 2 * (compression a b) ^ (n - 1) := by rfl

/-- Leading-order non-conservative 7x7 Jacobian matrix `B(U)` along the `y`-axis (`Eq. 564`). -/
noncomputable def jacobianB {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 2 => 1
    | 1, 0 =>
      kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
    | 1, 1 => v₂
    | 1, 2 => v₁
    | 1, 3 => jacA34 kH n a F
    | 1, 4 => jacA35 kH n a F
    | 1, 5 => jacA36 kH n a F
    | 1, 6 => jacA37 kH n a F
    | 2, 0 => kH * (∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) - v₂ ^ 2
    | 2, 2 => 2 * v₂
    | 2, 3 => jacB34 kH n a F
    | 2, 4 => jacB35 kH n a F
    | 2, 5 => jacB36 kH n a F
    | 2, 6 => jacB37 kH n a F
    | 3, 0 => F 1 0 * v₁ - F 0 0 * v₂
    | 3, 1 => -F 1 0
    | 3, 2 => F 0 0
    | 3, 3 => v₂
    | 4, 0 => F 1 1 * v₁ - F 0 1 * v₂
    | 4, 1 => -F 1 1
    | 4, 2 => F 0 1
    | 4, 4 => v₂
    | 5, 5 => v₂
    | 6, 6 => v₂
    | _, _ => 0

lemma jacobianB_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianB kH n v₁ v₂ a F =
      Matrix.of fun r c ↦ match r, c with
        | 0, 2 => 1
        | 1, 0 =>
          kH * (∑ i : Fin m,
            let b := matVec2 F (a i)
            n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
        | 1, 1 => v₂
        | 1, 2 => v₁
        | 1, 3 => jacA34 kH n a F
        | 1, 4 => jacA35 kH n a F
        | 1, 5 => jacA36 kH n a F
        | 1, 6 => jacA37 kH n a F
        | 2, 0 => kH * (∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) - v₂ ^ 2
        | 2, 2 => 2 * v₂
        | 2, 3 => jacB34 kH n a F
        | 2, 4 => jacB35 kH n a F
        | 2, 5 => jacB36 kH n a F
        | 2, 6 => jacB37 kH n a F
        | 3, 0 => F 1 0 * v₁ - F 0 0 * v₂
        | 3, 1 => -F 1 0
        | 3, 2 => F 0 0
        | 3, 3 => v₂
        | 4, 0 => F 1 1 * v₁ - F 0 1 * v₂
        | 4, 1 => -F 1 1
        | 4, 2 => F 0 1
        | 4, 4 => v₂
        | 5, 5 => v₂
        | 6, 6 => v₂
        | _, _ => 0 := by rfl

/-- Mass-momentum 3x3 Jacobian `B₁₁` of the Godunov-split `y`-system from Appendix C. -/
noncomputable def splitVelocityJacobianY {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 2 => 1
    | 1, 0 =>
      kH * (∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
    | 1, 1 => v₂
    | 1, 2 => v₁
    | 2, 0 => kH * (∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) - v₂ ^ 2
    | 2, 2 => 2 * v₂
    | _, _ => 0

lemma splitVelocityJacobianY_def {m : ℕ} (kH n v₁ v₂ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    splitVelocityJacobianY kH n v₁ v₂ a F =
      Matrix.of fun r c ↦ match r, c with
        | 0, 2 => 1
        | 1, 0 =>
          kH * (∑ i : Fin m,
            let b := matVec2 F (a i)
            n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)) - v₁ * v₂
        | 1, 1 => v₂
        | 1, 2 => v₁
        | 2, 0 => kH * (∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) - v₂ ^ 2
        | 2, 2 => 2 * v₂
        | _, _ => 0 := by rfl

/-- Acoustic eigenvalue `v₂ + s √(k_H ∑ᵢ Aᵢ^y)` of the split `y`-direction block `B₁₁`. -/
noncomputable def appCYEigval {m : ℕ} (kH n v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  v₂ + s * Real.sqrt (kH * ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i)))

lemma appCYEigval_def {m : ℕ} (kH n v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appCYEigval kH n v₂ s a F =
      v₂ + s * Real.sqrt (kH * ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))) := by
  rfl

/-- Acoustic eigenvector of the split `y`-direction block `B₁₁`. -/
noncomputable def appCYEigvec {m : ℕ} (kH n v₁ v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  let sumAy := ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))
  let sumCross := ∑ i : Fin m,
    let b := matVec2 F (a i)
    n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)
  ![1, v₁ + s * Real.sqrt kH * sumCross / Real.sqrt sumAy, appCYEigval kH n v₂ s a F]

lemma appCYEigvec_def {m : ℕ} (kH n v₁ v₂ s : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    appCYEigvec kH n v₁ v₂ s a F =
      let sumAy := ∑ i : Fin m, stiffnessParallelY n (a i) (matVec2 F (a i))
      let sumCross := ∑ i : Fin m,
        let b := matVec2 F (a i)
        n * (b 0 * b 1) * (compression (a i) b) ^ (n - 1)
      ![1, v₁ + s * Real.sqrt kH * sumCross / Real.sqrt sumAy,
        appCYEigval kH n v₂ s a F] := by rfl

end Papers.arxiv_2610_31738
