module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Xu, Jie Ren, Xingye Yue, "A
   Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation",
   arXiv:2601.10977 (v1), https://arxiv.org/abs/2601.10977. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Parabolic PDEs, Diffusion Factorization, Grids, and Discrete Branches

This module sets up the foundational PDE operator, diffusion factorization, uniform space-time
grid, and four discrete branches for the expectation-based non-compact schemes of Xu, Ren, and
Yue (`arXiv:2601.10977v1`, Section 2.1):

1. **Backward parabolic PDE operator**: `ParabolicOperator`, coordinate partial derivatives,
   `parabolicDifferentialOp`, admissibility, and `IsBackwardPDESolution`.
2. **Diffusion factorization**: the rotation angle `thetaAngle ρ = (1 / 2) * arcsin ρ`, the
   branch coefficients `alphaCoeff ρ` and `betaCoeff ρ`, the `2 × 2` square root matrix
   `diffusionMatrixA`, and the identity `A * Aᵀ = [[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]`.
3. **Uniform space-time grid & norms**: `SpaceTimeGrid`, grid nodes, `gridSupNorm`, and
   `gridL2Error`.
4. **Four discrete branches**: `branchDispX`, `branchDispY`, `branchX`, `branchY`, with exact
   first- and second-moment and antipodal-symmetry identities.

## Main declarations

- `Papers.arxiv_2601_10977.ParabolicOperator`,
  `Papers.arxiv_2601_10977.parabolicDifferentialOp`,
  `Papers.arxiv_2601_10977.IsBackwardPDESolution`.
- `Papers.arxiv_2601_10977.thetaAngle`, `Papers.arxiv_2601_10977.alphaCoeff`,
  `Papers.arxiv_2601_10977.betaCoeff`, `Papers.arxiv_2601_10977.diffusionMatrixA`,
  `Papers.arxiv_2601_10977.diffusionMatrixA_mul_transpose`.
- `Papers.arxiv_2601_10977.SpaceTimeGrid`, `Papers.arxiv_2601_10977.gridSupNorm`,
  `Papers.arxiv_2601_10977.gridL2Error`.
- `Papers.arxiv_2601_10977.branchDispX`, `Papers.arxiv_2601_10977.branchDispY`,
  `Papers.arxiv_2601_10977.branchX`, `Papers.arxiv_2601_10977.branchY`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.1 lines 208–337
  and Section 4 lines 1238–1246).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open scoped Matrix
open Set

/-! ### 1. Backward Parabolic PDE Operator -/

/-- Coefficients `(σ₁, σ₂, ρ, b₁, b₂, r)` of the two-dimensional linear backward parabolic PDE
`∂_t f + (1/2) Tr(A Aᵀ D²f) + B · ∇f - r f = 0`. -/
@[ext]
structure ParabolicOperator where
  /-- First diffusion coefficient `σ₁(x, y, t)`. -/
  σ₁ : ℝ → ℝ → ℝ → ℝ
  /-- Second diffusion coefficient `σ₂(x, y, t)`. -/
  σ₂ : ℝ → ℝ → ℝ → ℝ
  /-- Correlation coefficient `ρ(x, y, t) ∈ [-1, 1]`. -/
  ρ : ℝ → ℝ → ℝ → ℝ
  /-- First drift coefficient `b₁(x, y, t)`. -/
  b₁ : ℝ → ℝ → ℝ → ℝ
  /-- Second drift coefficient `b₂(x, y, t)`. -/
  b₂ : ℝ → ℝ → ℝ → ℝ
  /-- Discount/reaction coefficient `r(x, y, t) ≥ 0`. -/
  r : ℝ → ℝ → ℝ → ℝ

/-- First partial derivative `∂_t f(x, y, t)`. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ f x y s) t

theorem partialT_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT f x y t = deriv (fun s ↦ f x y s) t := rfl

/-- First partial derivative `∂_x f(x, y, t)`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun u ↦ f u y t) x

theorem partialX_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX f x y t = deriv (fun u ↦ f u y t) x := rfl

/-- First partial derivative `∂_y f(x, y, t)`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun v ↦ f x v t) y

theorem partialY_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY f x y t = deriv (fun v ↦ f x v t) y := rfl

/-- Second partial derivative `∂_{xx} f(x, y, t)`. -/
noncomputable def partialXX (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun u ↦ partialX f u y t) x

theorem partialXX_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialXX f x y t = deriv (fun u ↦ partialX f u y t) x := rfl

/-- Second partial derivative `∂_{yy} f(x, y, t)`. -/
noncomputable def partialYY (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun v ↦ partialY f x v t) y

theorem partialYY_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialYY f x y t = deriv (fun v ↦ partialY f x v t) y := rfl

/-- Mixed second partial derivative `∂_{xy} f(x, y, t)`. -/
noncomputable def partialXY (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun u ↦ partialY f u y t) x

theorem partialXY_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialXY f x y t = deriv (fun u ↦ partialY f u y t) x := rfl

/-- The backward parabolic differential operator
`∂_t f + (σ₁²/2) ∂_{xx} f + ρ σ₁ σ₂ ∂_{xy} f + (σ₂²/2) ∂_{yy} f + b₁ ∂_x f + b₂ ∂_y f - r f`. -/
noncomputable def parabolicDifferentialOp (L : ParabolicOperator) (f : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) : ℝ :=
  partialT f x y t
    + (L.σ₁ x y t) ^ 2 / 2 * partialXX f x y t
    + L.ρ x y t * L.σ₁ x y t * L.σ₂ x y t * partialXY f x y t
    + (L.σ₂ x y t) ^ 2 / 2 * partialYY f x y t
    + L.b₁ x y t * partialX f x y t
    + L.b₂ x y t * partialY f x y t
    - L.r x y t * f x y t

theorem parabolicDifferentialOp_def (L : ParabolicOperator) (f : ℝ → ℝ → ℝ → ℝ)
    (x y t : ℝ) :
    parabolicDifferentialOp L f x y t =
      partialT f x y t
        + (L.σ₁ x y t) ^ 2 / 2 * partialXX f x y t
        + L.ρ x y t * L.σ₁ x y t * L.σ₂ x y t * partialXY f x y t
        + (L.σ₂ x y t) ^ 2 / 2 * partialYY f x y t
        + L.b₁ x y t * partialX f x y t
        + L.b₂ x y t * partialY f x y t
        - L.r x y t * f x y t := rfl

/-- Pointwise admissibility of PDE coefficients on a space-time subset `S`:
`0 ≤ σ₁`, `0 ≤ σ₂`, `ρ ∈ [-1, 1]`, and `0 ≤ r`. -/
def ParabolicOperator.AdmissibleOn (L : ParabolicOperator) (S : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ S,
    0 ≤ L.σ₁ p.1 p.2.1 p.2.2 ∧
    0 ≤ L.σ₂ p.1 p.2.1 p.2.2 ∧
    L.ρ p.1 p.2.1 p.2.2 ∈ Icc (-1 : ℝ) 1 ∧
    0 ≤ L.r p.1 p.2.1 p.2.2

/-- Definitional expansion of `ParabolicOperator.AdmissibleOn`. -/
theorem ParabolicOperator.admissibleOn_def (L : ParabolicOperator) (S : Set (ℝ × ℝ × ℝ)) :
    L.AdmissibleOn S ↔
      ∀ p ∈ S, 0 ≤ L.σ₁ p.1 p.2.1 p.2.2 ∧ 0 ≤ L.σ₂ p.1 p.2.1 p.2.2 ∧
        L.ρ p.1 p.2.1 p.2.2 ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ L.r p.1 p.2.1 p.2.2 :=
  Iff.rfl

/-- `f` solves the backward parabolic PDE `parabolicDifferentialOp L f = 0` on `Ω × [0, T)`. -/
def IsBackwardPDESolution (L : ParabolicOperator) (Ω : Set (ℝ × ℝ)) (T : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, (x, y) ∈ Ω → t ∈ Ico (0 : ℝ) T → parabolicDifferentialOp L f x y t = 0

/-- Definitional expansion of `IsBackwardPDESolution`. -/
theorem isBackwardPDESolution_def (L : ParabolicOperator) (Ω : Set (ℝ × ℝ)) (T : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) :
    IsBackwardPDESolution L Ω T f ↔
      ∀ x y t, (x, y) ∈ Ω → t ∈ Ico (0 : ℝ) T → parabolicDifferentialOp L f x y t = 0 :=
  Iff.rfl

/-! ### 2. Diffusion Factorization -/

/-- Rotation angle `θ = (1/2) arcsin ρ` used to factor the `2 × 2` covariance matrix `A Aᵀ`. -/
noncomputable def thetaAngle (ρ : ℝ) : ℝ := (1 / 2 : ℝ) * Real.arcsin ρ

/-- Branch parameter `α = sin θ + cos θ`. -/
noncomputable def alphaCoeff (ρ : ℝ) : ℝ := Real.sin (thetaAngle ρ) + Real.cos (thetaAngle ρ)

/-- Branch parameter `β = sin θ - cos θ`. -/
noncomputable def betaCoeff (ρ : ℝ) : ℝ := Real.sin (thetaAngle ρ) - Real.cos (thetaAngle ρ)

/-- Square-root diffusion factor `A = [[σ₁ cos θ, σ₁ sin θ], [σ₂ sin θ, σ₂ cos θ]]`. -/
noncomputable def diffusionMatrixA (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => σ₁ * Real.cos (thetaAngle ρ)
    | 0, 1 => σ₁ * Real.sin (thetaAngle ρ)
    | 1, 0 => σ₂ * Real.sin (thetaAngle ρ)
    | 1, 1 => σ₂ * Real.cos (thetaAngle ρ)

/-- The rotation angle `thetaAngle ρ` lies in `[-π/4, π/4]`. -/
theorem thetaAngle_mem_Icc (ρ : ℝ) :
    thetaAngle ρ ∈ Icc (-Real.pi / 4) (Real.pi / 4) := by
  have h := Real.arcsin_mem_Icc ρ
  constructor <;> simp only [thetaAngle] <;> linarith [h.1, h.2]

/-- The branch parameter `α(ρ)` lies in `[0, √2]`. -/
theorem alphaCoeff_mem_Icc (ρ : ℝ) :
    alphaCoeff ρ ∈ Icc (0 : ℝ) (Real.sqrt 2) := by
  have hθ := thetaAngle_mem_Icc ρ
  have h1 : thetaAngle ρ + Real.pi / 4 ∈ Icc 0 (Real.pi / 2) := by
    constructor <;> linarith [hθ.1, hθ.2]
  have hsin : Real.sin (thetaAngle ρ + Real.pi / 4) ∈ Icc 0 1 :=
    ⟨Real.sin_nonneg_of_mem_Icc ⟨h1.1, by linarith [h1.2, Real.pi_pos]⟩, Real.sin_le_one _⟩
  have hid : alphaCoeff ρ = Real.sqrt 2 * Real.sin (thetaAngle ρ + Real.pi / 4) := by
    rw [alphaCoeff, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    calc
      Real.sin (thetaAngle ρ) + Real.cos (thetaAngle ρ)
          = Real.sin (thetaAngle ρ) * (Real.sqrt 2 * (Real.sqrt 2 / 2)) +
            Real.cos (thetaAngle ρ) * (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by rw [hsq]; ring
      _ = Real.sqrt 2 * (Real.sin (thetaAngle ρ) * (Real.sqrt 2 / 2) +
            Real.cos (thetaAngle ρ) * (Real.sqrt 2 / 2)) := by ring
  rw [hid]
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg 2) hsin.1
  · calc
      Real.sqrt 2 * Real.sin (thetaAngle ρ + Real.pi / 4) ≤ Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left hsin.2 (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := mul_one _

/-- The branch parameter `β(ρ)` lies in `[-√2, 0]`. -/
theorem betaCoeff_mem_Icc (ρ : ℝ) :
    betaCoeff ρ ∈ Icc (-Real.sqrt 2) 0 := by
  have hθ := thetaAngle_mem_Icc ρ
  have h1 : Real.pi / 4 - thetaAngle ρ ∈ Icc 0 (Real.pi / 2) := by
    constructor <;> linarith [hθ.1, hθ.2]
  have hsin : Real.sin (Real.pi / 4 - thetaAngle ρ) ∈ Icc 0 1 :=
    ⟨Real.sin_nonneg_of_mem_Icc ⟨h1.1, by linarith [h1.2, Real.pi_pos]⟩, Real.sin_le_one _⟩
  have hid : betaCoeff ρ = -Real.sqrt 2 * Real.sin (Real.pi / 4 - thetaAngle ρ) := by
    rw [betaCoeff, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    calc
      Real.sin (thetaAngle ρ) - Real.cos (thetaAngle ρ)
          = Real.sin (thetaAngle ρ) * (Real.sqrt 2 * (Real.sqrt 2 / 2)) -
            Real.cos (thetaAngle ρ) * (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by rw [hsq]; ring
      _ = -Real.sqrt 2 * (Real.sqrt 2 / 2 * Real.cos (thetaAngle ρ) -
            Real.sqrt 2 / 2 * Real.sin (thetaAngle ρ)) := by ring
  rw [hid]
  constructor
  · nlinarith [Real.sqrt_nonneg 2, hsin.2]
  · nlinarith [Real.sqrt_nonneg 2, hsin.1]

/-- Algebraic identity `α² + β² = 2`. -/
theorem alphaCoeff_sq_add_betaCoeff_sq (ρ : ℝ) :
    alphaCoeff ρ ^ 2 + betaCoeff ρ ^ 2 = 2 := by
  simp only [alphaCoeff, betaCoeff]
  have h := Real.sin_sq_add_cos_sq (thetaAngle ρ)
  linarith [show (Real.sin (thetaAngle ρ) + Real.cos (thetaAngle ρ)) ^ 2 +
      (Real.sin (thetaAngle ρ) - Real.cos (thetaAngle ρ)) ^ 2 =
      2 * (Real.sin (thetaAngle ρ) ^ 2 + Real.cos (thetaAngle ρ) ^ 2) by ring]

/-- Algebraic identity `α² - β² = 2 ρ` for `ρ ∈ [-1, 1]`. -/
theorem alphaCoeff_sq_sub_betaCoeff_sq {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    alphaCoeff ρ ^ 2 - betaCoeff ρ ^ 2 = 2 * ρ := by
  simp only [alphaCoeff, betaCoeff]
  have h1 : (Real.sin (thetaAngle ρ) + Real.cos (thetaAngle ρ)) ^ 2 -
      (Real.sin (thetaAngle ρ) - Real.cos (thetaAngle ρ)) ^ 2 =
      2 * (2 * Real.sin (thetaAngle ρ) * Real.cos (thetaAngle ρ)) := by ring
  rw [h1, ← Real.sin_two_mul, show 2 * thetaAngle ρ = Real.arcsin ρ by simp [thetaAngle],
    Real.sin_arcsin hρ.1 hρ.2]

/-- Algebraic identity `α * β = -√(1 - ρ²)`. -/
theorem alphaCoeff_mul_betaCoeff (ρ : ℝ) :
    alphaCoeff ρ * betaCoeff ρ = -Real.sqrt (1 - ρ ^ 2) := by
  simp only [alphaCoeff, betaCoeff]
  have h1 : (Real.sin (thetaAngle ρ) + Real.cos (thetaAngle ρ)) *
      (Real.sin (thetaAngle ρ) - Real.cos (thetaAngle ρ)) =
      -(2 * Real.cos (thetaAngle ρ) ^ 2 -
        (Real.sin (thetaAngle ρ) ^ 2 + Real.cos (thetaAngle ρ) ^ 2)) := by ring
  rw [h1, Real.sin_sq_add_cos_sq, ← Real.cos_two_mul,
    show 2 * thetaAngle ρ = Real.arcsin ρ by simp [thetaAngle], Real.cos_arcsin]

/-- Covariance factorization `A * Aᵀ = [[σ₁², ρσ₁σ₂], [ρσ₁σ₂, σ₂²]]` for `ρ ∈ [-1, 1]`. -/
theorem diffusionMatrixA_mul_transpose (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    diffusionMatrixA σ₁ σ₂ ρ * (diffusionMatrixA σ₁ σ₂ ρ)ᵀ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => σ₁ ^ 2
        | 0, 1 => ρ * σ₁ * σ₂
        | 1, 0 => ρ * σ₁ * σ₂
        | 1, 1 => σ₂ ^ 2 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, diffusionMatrixA,
    Matrix.of_apply]
  have h2 : Real.sin (thetaAngle ρ) ^ 2 + Real.cos (thetaAngle ρ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hsin2 : 2 * Real.sin (thetaAngle ρ) * Real.cos (thetaAngle ρ) = ρ := by
    rw [← Real.sin_two_mul, show 2 * thetaAngle ρ = Real.arcsin ρ by simp [thetaAngle],
      Real.sin_arcsin hρ.1 hρ.2]
  fin_cases i <;> fin_cases j
  · calc
      σ₁ * Real.cos (thetaAngle ρ) * (σ₁ * Real.cos (thetaAngle ρ)) +
          σ₁ * Real.sin (thetaAngle ρ) * (σ₁ * Real.sin (thetaAngle ρ))
          = σ₁ ^ 2 * (Real.sin (thetaAngle ρ) ^ 2 + Real.cos (thetaAngle ρ) ^ 2) := by ring
      _ = σ₁ ^ 2 := by rw [h2, mul_one]
  · calc
      σ₁ * Real.cos (thetaAngle ρ) * (σ₂ * Real.sin (thetaAngle ρ)) +
          σ₁ * Real.sin (thetaAngle ρ) * (σ₂ * Real.cos (thetaAngle ρ))
          = (2 * Real.sin (thetaAngle ρ) * Real.cos (thetaAngle ρ)) * σ₁ * σ₂ := by ring
      _ = ρ * σ₁ * σ₂ := by rw [hsin2]
  · calc
      σ₂ * Real.sin (thetaAngle ρ) * (σ₁ * Real.cos (thetaAngle ρ)) +
          σ₂ * Real.cos (thetaAngle ρ) * (σ₁ * Real.sin (thetaAngle ρ))
          = (2 * Real.sin (thetaAngle ρ) * Real.cos (thetaAngle ρ)) * σ₁ * σ₂ := by ring
      _ = ρ * σ₁ * σ₂ := by rw [hsin2]
  · calc
      σ₂ * Real.sin (thetaAngle ρ) * (σ₂ * Real.sin (thetaAngle ρ)) +
          σ₂ * Real.cos (thetaAngle ρ) * (σ₂ * Real.cos (thetaAngle ρ))
          = σ₂ ^ 2 * (Real.sin (thetaAngle ρ) ^ 2 + Real.cos (thetaAngle ρ) ^ 2) := by ring
      _ = σ₂ ^ 2 := by rw [h2, mul_one]

/-! ### 3. Uniform Space-Time Grid and Norms -/

/-- A uniform rectangular grid on `(x₀, xₘ₁) × (y₀, yₘ₂) × [0, T]` with `M₁, M₂, N ≥ 1`. -/
@[ext]
structure SpaceTimeGrid where
  /-- Left x-endpoint `x₀`. -/
  x₀ : ℝ
  /-- Right x-endpoint `x_{M₁}`. -/
  xₘ₁ : ℝ
  /-- Bottom y-endpoint `y₀`. -/
  y₀ : ℝ
  /-- Top y-endpoint `y_{M₂}`. -/
  yₘ₂ : ℝ
  /-- Terminal time `T`. -/
  T : ℝ
  /-- Number of x-intervals `M₁ ≥ 1`. -/
  M₁ : ℕ
  /-- Number of y-intervals `M₂ ≥ 1`. -/
  M₂ : ℕ
  /-- Number of time steps `N ≥ 1`. -/
  N : ℕ
  /-- `x₀ < x_{M₁}`. -/
  hx : x₀ < xₘ₁
  /-- `y₀ < y_{M₂}`. -/
  hy : y₀ < yₘ₂
  /-- `0 < T`. -/
  hT : 0 < T
  /-- `1 ≤ M₁`. -/
  hM₁ : 1 ≤ M₁
  /-- `1 ≤ M₂`. -/
  hM₂ : 1 ≤ M₂
  /-- `1 ≤ N`. -/
  hN : 1 ≤ N

namespace SpaceTimeGrid

/-- Domain width `L_x = x_{M₁} - x₀`. -/
def Lx (g : SpaceTimeGrid) : ℝ := g.xₘ₁ - g.x₀

theorem Lx_def (g : SpaceTimeGrid) : g.Lx = g.xₘ₁ - g.x₀ := rfl

/-- Domain height `L_y = y_{M₂} - y₀`. -/
def Ly (g : SpaceTimeGrid) : ℝ := g.yₘ₂ - g.y₀

theorem Ly_def (g : SpaceTimeGrid) : g.Ly = g.yₘ₂ - g.y₀ := rfl

/-- Spatial mesh size `h₁ = L_x / M₁`. -/
noncomputable def h₁ (g : SpaceTimeGrid) : ℝ := g.Lx / g.M₁

theorem h₁_def (g : SpaceTimeGrid) : g.h₁ = g.Lx / g.M₁ := rfl

/-- Spatial mesh size `h₂ = L_y / M₂`. -/
noncomputable def h₂ (g : SpaceTimeGrid) : ℝ := g.Ly / g.M₂

theorem h₂_def (g : SpaceTimeGrid) : g.h₂ = g.Ly / g.M₂ := rfl

/-- Time step `Δt = T / N`. -/
noncomputable def dt (g : SpaceTimeGrid) : ℝ := g.T / g.N

theorem dt_def (g : SpaceTimeGrid) : g.dt = g.T / g.N := rfl

/-- Grid coordinate `x_i = x₀ + i h₁`. -/
noncomputable def xNode (g : SpaceTimeGrid) (i : ℕ) : ℝ := g.x₀ + i * g.h₁

theorem xNode_def (g : SpaceTimeGrid) (i : ℕ) : g.xNode i = g.x₀ + i * g.h₁ := rfl

/-- Grid coordinate `y_j = y₀ + j h₂`. -/
noncomputable def yNode (g : SpaceTimeGrid) (j : ℕ) : ℝ := g.y₀ + j * g.h₂

theorem yNode_def (g : SpaceTimeGrid) (j : ℕ) : g.yNode j = g.y₀ + j * g.h₂ := rfl

/-- Time level `t_n = n Δt`. -/
noncomputable def tNode (g : SpaceTimeGrid) (n : ℕ) : ℝ := n * g.dt

theorem tNode_def (g : SpaceTimeGrid) (n : ℕ) : g.tNode n = n * g.dt := rfl

/-- Open spatial domain `Ω = (x₀, x_{M₁}) × (y₀, y_{M₂})`. -/
def rectOmega (g : SpaceTimeGrid) : Set (ℝ × ℝ) := Ioo g.x₀ g.xₘ₁ ×ˢ Ioo g.y₀ g.yₘ₂

theorem rectOmega_def (g : SpaceTimeGrid) :
    g.rectOmega = Ioo g.x₀ g.xₘ₁ ×ˢ Ioo g.y₀ g.yₘ₂ := rfl

@[simp]
theorem mem_rectOmega_iff (g : SpaceTimeGrid) (p : ℝ × ℝ) :
    p ∈ g.rectOmega ↔ p.1 ∈ Ioo g.x₀ g.xₘ₁ ∧ p.2 ∈ Ioo g.y₀ g.yₘ₂ := Iff.rfl

/-- Closed spatial domain `Ω̄ = [x₀, x_{M₁}] × [y₀, y_{M₂}]`. -/
def closedOmega (g : SpaceTimeGrid) : Set (ℝ × ℝ) := Icc g.x₀ g.xₘ₁ ×ˢ Icc g.y₀ g.yₘ₂

theorem closedOmega_def (g : SpaceTimeGrid) :
    g.closedOmega = Icc g.x₀ g.xₘ₁ ×ˢ Icc g.y₀ g.yₘ₂ := rfl

@[simp]
theorem mem_closedOmega_iff (g : SpaceTimeGrid) (p : ℝ × ℝ) :
    p ∈ g.closedOmega ↔ p.1 ∈ Icc g.x₀ g.xₘ₁ ∧ p.2 ∈ Icc g.y₀ g.yₘ₂ := Iff.rfl

theorem rectOmega_subset_closedOmega (g : SpaceTimeGrid) : g.rectOmega ⊆ g.closedOmega :=
  fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

/-- Closed space-time box `[x₀, x_{M₁}] × [y₀, y_{M₂}] × [0, T]`. -/
def spaceTimeBox (g : SpaceTimeGrid) : Set (ℝ × ℝ × ℝ) :=
  Icc g.x₀ g.xₘ₁ ×ˢ Icc g.y₀ g.yₘ₂ ×ˢ Icc 0 g.T

theorem spaceTimeBox_def (g : SpaceTimeGrid) :
    g.spaceTimeBox = Icc g.x₀ g.xₘ₁ ×ˢ Icc g.y₀ g.yₘ₂ ×ˢ Icc 0 g.T := rfl

@[simp]
theorem mem_spaceTimeBox_iff (g : SpaceTimeGrid) (p : ℝ × ℝ × ℝ) :
    p ∈ g.spaceTimeBox ↔
      p.1 ∈ Icc g.x₀ g.xₘ₁ ∧ p.2.1 ∈ Icc g.y₀ g.yₘ₂ ∧ p.2.2 ∈ Icc 0 g.T := Iff.rfl

theorem Lx_pos (g : SpaceTimeGrid) : 0 < g.Lx := sub_pos.mpr g.hx
theorem Ly_pos (g : SpaceTimeGrid) : 0 < g.Ly := sub_pos.mpr g.hy
theorem M₁_pos (g : SpaceTimeGrid) : (0 : ℝ) < g.M₁ :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one g.hM₁)
theorem M₂_pos (g : SpaceTimeGrid) : (0 : ℝ) < g.M₂ :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one g.hM₂)
theorem N_pos (g : SpaceTimeGrid) : (0 : ℝ) < g.N :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one g.hN)
theorem h₁_pos (g : SpaceTimeGrid) : 0 < g.h₁ := div_pos g.Lx_pos g.M₁_pos
theorem h₂_pos (g : SpaceTimeGrid) : 0 < g.h₂ := div_pos g.Ly_pos g.M₂_pos
theorem dt_pos (g : SpaceTimeGrid) : 0 < g.dt := div_pos g.hT g.N_pos

theorem dt_le_T (g : SpaceTimeGrid) : g.dt ≤ g.T := by
  have hN1 : (1 : ℝ) ≤ g.N := Nat.one_le_cast.mpr g.hN
  rw [dt_def]
  exact div_le_self g.hT.le hN1

@[simp] theorem xNode_zero (g : SpaceTimeGrid) : g.xNode 0 = g.x₀ := by simp [xNode]
@[simp] theorem yNode_zero (g : SpaceTimeGrid) : g.yNode 0 = g.y₀ := by simp [yNode]
@[simp] theorem tNode_zero (g : SpaceTimeGrid) : g.tNode 0 = 0 := by simp [tNode]

@[simp] theorem xNode_M₁ (g : SpaceTimeGrid) : g.xNode g.M₁ = g.xₘ₁ := by
  simp [xNode, h₁, Lx, mul_div_cancel₀ _ g.M₁_pos.ne']

@[simp] theorem yNode_M₂ (g : SpaceTimeGrid) : g.yNode g.M₂ = g.yₘ₂ := by
  simp [yNode, h₂, Ly, mul_div_cancel₀ _ g.M₂_pos.ne']

@[simp] theorem tNode_N (g : SpaceTimeGrid) : g.tNode g.N = g.T := by
  simp [tNode, dt, mul_div_cancel₀ _ g.N_pos.ne']

theorem xNode_succ (g : SpaceTimeGrid) (i : ℕ) : g.xNode (i + 1) = g.xNode i + g.h₁ := by
  simp [xNode]; ring

theorem yNode_succ (g : SpaceTimeGrid) (j : ℕ) : g.yNode (j + 1) = g.yNode j + g.h₂ := by
  simp [yNode]; ring

theorem tNode_succ (g : SpaceTimeGrid) (n : ℕ) : g.tNode (n + 1) = g.tNode n + g.dt := by
  simp [tNode]; ring

theorem xNode_mem_Icc (g : SpaceTimeGrid) {i : ℕ} (hi : i ≤ g.M₁) :
    g.xNode i ∈ Icc g.x₀ g.xₘ₁ := by
  have hi' : (i : ℝ) ≤ g.M₁ := Nat.cast_le.mpr hi
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) g.h₁_pos.le)
  · calc
      g.x₀ + (i : ℝ) * g.h₁ ≤ g.x₀ + (g.M₁ : ℝ) * g.h₁ := by
        gcongr; exact g.h₁_pos.le
      _ = g.xₘ₁ := g.xNode_M₁

theorem yNode_mem_Icc (g : SpaceTimeGrid) {j : ℕ} (hj : j ≤ g.M₂) :
    g.yNode j ∈ Icc g.y₀ g.yₘ₂ := by
  have hj' : (j : ℝ) ≤ g.M₂ := Nat.cast_le.mpr hj
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) g.h₂_pos.le)
  · calc
      g.y₀ + (j : ℝ) * g.h₂ ≤ g.y₀ + (g.M₂ : ℝ) * g.h₂ := by
        gcongr; exact g.h₂_pos.le
      _ = g.yₘ₂ := g.yNode_M₂

theorem tNode_mem_Icc (g : SpaceTimeGrid) {n : ℕ} (hn : n ≤ g.N) :
    g.tNode n ∈ Icc (0 : ℝ) g.T := by
  have hn' : (n : ℝ) ≤ g.N := Nat.cast_le.mpr hn
  constructor
  · exact mul_nonneg (Nat.cast_nonneg n) g.dt_pos.le
  · calc
      (n : ℝ) * g.dt ≤ (g.N : ℝ) * g.dt := by gcongr; exact g.dt_pos.le
      _ = g.T := g.tNode_N

theorem tNode_add_dt_le (g : SpaceTimeGrid) {n : ℕ} (hn : n < g.N) :
    g.tNode n + g.dt ≤ g.T := by
  rw [← g.tNode_succ]
  exact (g.tNode_mem_Icc hn).2

theorem tNode_mem_Ico (g : SpaceTimeGrid) {n : ℕ} (hn : n < g.N) :
    g.tNode n ∈ Ico (0 : ℝ) g.T := by
  have hn' : (n : ℝ) < g.N := Nat.cast_lt.mpr hn
  constructor
  · exact mul_nonneg (Nat.cast_nonneg n) g.dt_pos.le
  · calc
      (n : ℝ) * g.dt < (g.N : ℝ) * g.dt := mul_lt_mul_of_pos_right hn' g.dt_pos
      _ = g.T := g.tNode_N

theorem xNode_mem_Ioo (g : SpaceTimeGrid) {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < g.M₁) :
    g.xNode i ∈ Ioo g.x₀ g.xₘ₁ := by
  have hi0' : (0 : ℝ) < i := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hi0)
  have hi1' : (i : ℝ) < g.M₁ := Nat.cast_lt.mpr hi1
  constructor
  · exact lt_add_of_pos_right _ (mul_pos hi0' g.h₁_pos)
  · calc
      g.x₀ + (i : ℝ) * g.h₁ < g.x₀ + (g.M₁ : ℝ) * g.h₁ := by gcongr; exact g.h₁_pos
      _ = g.xₘ₁ := g.xNode_M₁

theorem yNode_mem_Ioo (g : SpaceTimeGrid) {j : ℕ} (hj0 : 1 ≤ j) (hj1 : j < g.M₂) :
    g.yNode j ∈ Ioo g.y₀ g.yₘ₂ := by
  have hj0' : (0 : ℝ) < j := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hj0)
  have hj1' : (j : ℝ) < g.M₂ := Nat.cast_lt.mpr hj1
  constructor
  · exact lt_add_of_pos_right _ (mul_pos hj0' g.h₂_pos)
  · calc
      g.y₀ + (j : ℝ) * g.h₂ < g.y₀ + (g.M₂ : ℝ) * g.h₂ := by gcongr; exact g.h₂_pos
      _ = g.yₘ₂ := g.yNode_M₂

end SpaceTimeGrid

/-- Discrete `L^∞` grid norm `max_{0 ≤ i ≤ M₁, 0 ≤ j ≤ M₂} |u i j|`. -/
noncomputable def gridSupNorm (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1) ↦ |u p.1 p.2|

/-- Definitional expansion of `gridSupNorm`. -/
theorem gridSupNorm_def (g : SpaceTimeGrid) (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) :
    gridSupNorm g u =
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1) ↦
        |u p.1 p.2| :=
  rfl

theorem gridSupNorm_nonneg (g : SpaceTimeGrid) (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) :
    0 ≤ gridSupNorm g u :=
  (abs_nonneg _).trans (Finset.le_sup' (fun p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1) ↦ |u p.1 p.2|)
    (Finset.mem_univ (0, 0)))

theorem abs_apply_le_gridSupNorm (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    |u i j| ≤ gridSupNorm g u :=
  Finset.le_sup' (fun p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1) ↦ |u p.1 p.2|) (Finset.mem_univ (i, j))

theorem gridSupNorm_le_of_forall (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {B : ℝ}
    (hB : ∀ i j, |u i j| ≤ B) : gridSupNorm g u ≤ B :=
  Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ hB p.1 p.2

/-- Discrete `L²` grid error `(h₁ h₂ ∑_{i,j} |u i j|^2)^(1/2)`. -/
noncomputable def gridL2Error (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) : ℝ :=
  Real.sqrt (g.h₁ * g.h₂ * ∑ i : Fin (g.M₁ + 1), ∑ j : Fin (g.M₂ + 1), (u i j) ^ 2)

theorem gridL2Error_nonneg (g : SpaceTimeGrid) (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) :
    0 ≤ gridL2Error g u :=
  Real.sqrt_nonneg _

/-! ### 4. Four Discrete Branches and Moment Identities -/

/-- Diffusive x-displacement of branch `k ∈ Fin 4` over increment `ds ≥ 0`. -/
noncomputable def branchDispX (σ₁ ρ ds : ℝ) (k : Fin 4) : ℝ :=
  match k with
  | 0 => alphaCoeff ρ * σ₁ * Real.sqrt ds
  | 1 => -betaCoeff ρ * σ₁ * Real.sqrt ds
  | 2 => -alphaCoeff ρ * σ₁ * Real.sqrt ds
  | 3 => betaCoeff ρ * σ₁ * Real.sqrt ds

theorem branchDispX_def (σ₁ ρ ds : ℝ) (k : Fin 4) :
    branchDispX σ₁ ρ ds k =
      match k with
      | 0 => alphaCoeff ρ * σ₁ * Real.sqrt ds
      | 1 => -betaCoeff ρ * σ₁ * Real.sqrt ds
      | 2 => -alphaCoeff ρ * σ₁ * Real.sqrt ds
      | 3 => betaCoeff ρ * σ₁ * Real.sqrt ds :=
  rfl

/-- Diffusive y-displacement of branch `k ∈ Fin 4` over increment `ds ≥ 0`. -/
noncomputable def branchDispY (σ₂ ρ ds : ℝ) (k : Fin 4) : ℝ :=
  match k with
  | 0 => alphaCoeff ρ * σ₂ * Real.sqrt ds
  | 1 => betaCoeff ρ * σ₂ * Real.sqrt ds
  | 2 => -alphaCoeff ρ * σ₂ * Real.sqrt ds
  | 3 => -betaCoeff ρ * σ₂ * Real.sqrt ds

theorem branchDispY_def (σ₂ ρ ds : ℝ) (k : Fin 4) :
    branchDispY σ₂ ρ ds k =
      match k with
      | 0 => alphaCoeff ρ * σ₂ * Real.sqrt ds
      | 1 => betaCoeff ρ * σ₂ * Real.sqrt ds
      | 2 => -alphaCoeff ρ * σ₂ * Real.sqrt ds
      | 3 => -betaCoeff ρ * σ₂ * Real.sqrt ds :=
  rfl

/-- Branch x-coordinate `x + b₁ ds + branchDispX σ₁ ρ ds k`. -/
noncomputable def branchX (b₁ σ₁ ρ ds x : ℝ) (k : Fin 4) : ℝ :=
  x + b₁ * ds + branchDispX σ₁ ρ ds k

theorem branchX_def (b₁ σ₁ ρ ds x : ℝ) (k : Fin 4) :
    branchX b₁ σ₁ ρ ds x k = x + b₁ * ds + branchDispX σ₁ ρ ds k := rfl

/-- Branch y-coordinate `y + b₂ ds + branchDispY σ₂ ρ ds k`. -/
noncomputable def branchY (b₂ σ₂ ρ ds y : ℝ) (k : Fin 4) : ℝ :=
  y + b₂ * ds + branchDispY σ₂ ρ ds k

theorem branchY_def (b₂ σ₂ ρ ds y : ℝ) (k : Fin 4) :
    branchY b₂ σ₂ ρ ds y k = y + b₂ * ds + branchDispY σ₂ ρ ds k := rfl

@[simp]
theorem branchDispX_zero (σ₁ ρ : ℝ) (k : Fin 4) :
    branchDispX σ₁ ρ 0 k = 0 := by
  fin_cases k <;> simp [branchDispX]

@[simp]
theorem branchDispY_zero (σ₂ ρ : ℝ) (k : Fin 4) :
    branchDispY σ₂ ρ 0 k = 0 := by
  fin_cases k <;> simp [branchDispY]

@[simp]
theorem branchX_zero (b₁ σ₁ ρ x : ℝ) (k : Fin 4) :
    branchX b₁ σ₁ ρ 0 x k = x := by
  simp [branchX]

@[simp]
theorem branchY_zero (b₂ σ₂ ρ y : ℝ) (k : Fin 4) :
    branchY b₂ σ₂ ρ 0 y k = y := by
  simp [branchY]

theorem continuous_branchDispX (σ₁ ρ : ℝ) (k : Fin 4) :
    Continuous fun ds : ℝ ↦ branchDispX σ₁ ρ ds k := by
  fin_cases k <;> simp only [branchDispX] <;> fun_prop

theorem continuous_branchDispY (σ₂ ρ : ℝ) (k : Fin 4) :
    Continuous fun ds : ℝ ↦ branchDispY σ₂ ρ ds k := by
  fin_cases k <;> simp only [branchDispY] <;> fun_prop

theorem continuous_branchX (b₁ σ₁ ρ x : ℝ) (k : Fin 4) :
    Continuous fun ds : ℝ ↦ branchX b₁ σ₁ ρ ds x k := by
  have h := continuous_branchDispX σ₁ ρ k
  simp only [branchX]
  fun_prop

theorem continuous_branchY (b₂ σ₂ ρ y : ℝ) (k : Fin 4) :
    Continuous fun ds : ℝ ↦ branchY b₂ σ₂ ρ ds y k := by
  have h := continuous_branchDispY σ₂ ρ k
  simp only [branchY]
  fun_prop

theorem branchDispX_antipodal_zero_two (σ₁ ρ ds : ℝ) :
    branchDispX σ₁ ρ ds 2 = -branchDispX σ₁ ρ ds 0 := by
  simp [branchDispX]

theorem branchDispX_antipodal_one_three (σ₁ ρ ds : ℝ) :
    branchDispX σ₁ ρ ds 3 = -branchDispX σ₁ ρ ds 1 := by
  simp [branchDispX]

theorem branchDispY_antipodal_zero_two (σ₂ ρ ds : ℝ) :
    branchDispY σ₂ ρ ds 2 = -branchDispY σ₂ ρ ds 0 := by
  simp [branchDispY]

theorem branchDispY_antipodal_one_three (σ₂ ρ ds : ℝ) :
    branchDispY σ₂ ρ ds 3 = -branchDispY σ₂ ρ ds 1 := by
  simp [branchDispY]

theorem sum_branchDispX (σ₁ ρ ds : ℝ) :
    ∑ k : Fin 4, branchDispX σ₁ ρ ds k = 0 := by
  simp [Fin.sum_univ_four, branchDispX]

theorem sum_branchDispY (σ₂ ρ ds : ℝ) :
    ∑ k : Fin 4, branchDispY σ₂ ρ ds k = 0 := by
  simp [Fin.sum_univ_four, branchDispY]

theorem sum_branchDispX_sq (σ₁ ρ : ℝ) {ds : ℝ} (hds : 0 ≤ ds) :
    ∑ k : Fin 4, branchDispX σ₁ ρ ds k ^ 2 = 4 * σ₁ ^ 2 * ds := by
  have hsq : Real.sqrt ds ^ 2 = ds := Real.sq_sqrt hds
  have hab := alphaCoeff_sq_add_betaCoeff_sq ρ
  simp only [Fin.sum_univ_four, branchDispX]
  calc
    (alphaCoeff ρ * σ₁ * Real.sqrt ds) ^ 2 + (-betaCoeff ρ * σ₁ * Real.sqrt ds) ^ 2 +
        (-alphaCoeff ρ * σ₁ * Real.sqrt ds) ^ 2 + (betaCoeff ρ * σ₁ * Real.sqrt ds) ^ 2
        = 2 * (alphaCoeff ρ ^ 2 + betaCoeff ρ ^ 2) * σ₁ ^ 2 * (Real.sqrt ds ^ 2) := by ring
    _ = 2 * 2 * σ₁ ^ 2 * ds := by rw [hab, hsq]
    _ = 4 * σ₁ ^ 2 * ds := by ring

theorem sum_branchDispY_sq (σ₂ ρ : ℝ) {ds : ℝ} (hds : 0 ≤ ds) :
    ∑ k : Fin 4, branchDispY σ₂ ρ ds k ^ 2 = 4 * σ₂ ^ 2 * ds := by
  have hsq : Real.sqrt ds ^ 2 = ds := Real.sq_sqrt hds
  have hab := alphaCoeff_sq_add_betaCoeff_sq ρ
  simp only [Fin.sum_univ_four, branchDispY]
  calc
    (alphaCoeff ρ * σ₂ * Real.sqrt ds) ^ 2 + (betaCoeff ρ * σ₂ * Real.sqrt ds) ^ 2 +
        (-alphaCoeff ρ * σ₂ * Real.sqrt ds) ^ 2 + (-betaCoeff ρ * σ₂ * Real.sqrt ds) ^ 2
        = 2 * (alphaCoeff ρ ^ 2 + betaCoeff ρ ^ 2) * σ₂ ^ 2 * (Real.sqrt ds ^ 2) := by ring
    _ = 2 * 2 * σ₂ ^ 2 * ds := by rw [hab, hsq]
    _ = 4 * σ₂ ^ 2 * ds := by ring

theorem sum_branchDispX_mul_branchDispY (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {ds : ℝ} (hds : 0 ≤ ds) :
    ∑ k : Fin 4, branchDispX σ₁ ρ ds k * branchDispY σ₂ ρ ds k = 4 * ρ * σ₁ * σ₂ * ds := by
  have hsq : Real.sqrt ds ^ 2 = ds := Real.sq_sqrt hds
  have hab := alphaCoeff_sq_sub_betaCoeff_sq hρ
  simp only [Fin.sum_univ_four, branchDispX, branchDispY]
  calc
    alphaCoeff ρ * σ₁ * Real.sqrt ds * (alphaCoeff ρ * σ₂ * Real.sqrt ds) +
        -betaCoeff ρ * σ₁ * Real.sqrt ds * (betaCoeff ρ * σ₂ * Real.sqrt ds) +
        -alphaCoeff ρ * σ₁ * Real.sqrt ds * (-alphaCoeff ρ * σ₂ * Real.sqrt ds) +
        betaCoeff ρ * σ₁ * Real.sqrt ds * (-betaCoeff ρ * σ₂ * Real.sqrt ds)
        = 2 * (alphaCoeff ρ ^ 2 - betaCoeff ρ ^ 2) * σ₁ * σ₂ * (Real.sqrt ds ^ 2) := by ring
    _ = 2 * (2 * ρ) * σ₁ * σ₂ * ds := by rw [hab, hsq]
    _ = 4 * ρ * σ₁ * σ₂ * ds := by ring

theorem abs_branchDispX_le (σ₁ ρ ds : ℝ) (k : Fin 4) :
    |branchDispX σ₁ ρ ds k| ≤ Real.sqrt 2 * |σ₁| * Real.sqrt ds := by
  have ha := alphaCoeff_mem_Icc ρ
  have hb := betaCoeff_mem_Icc ρ
  have ha_abs : |alphaCoeff ρ| ≤ Real.sqrt 2 :=
    abs_le.mpr ⟨by linarith [ha.1, Real.sqrt_nonneg 2], ha.2⟩
  have hb_abs : |betaCoeff ρ| ≤ Real.sqrt 2 :=
    abs_le.mpr ⟨hb.1, by linarith [hb.2, Real.sqrt_nonneg 2]⟩
  fin_cases k <;> simp only [branchDispX, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg ds)]
  · gcongr
  · gcongr
  · gcongr
  · gcongr

theorem abs_branchDispY_le (σ₂ ρ ds : ℝ) (k : Fin 4) :
    |branchDispY σ₂ ρ ds k| ≤ Real.sqrt 2 * |σ₂| * Real.sqrt ds := by
  have ha := alphaCoeff_mem_Icc ρ
  have hb := betaCoeff_mem_Icc ρ
  have ha_abs : |alphaCoeff ρ| ≤ Real.sqrt 2 :=
    abs_le.mpr ⟨by linarith [ha.1, Real.sqrt_nonneg 2], ha.2⟩
  have hb_abs : |betaCoeff ρ| ≤ Real.sqrt 2 :=
    abs_le.mpr ⟨hb.1, by linarith [hb.2, Real.sqrt_nonneg 2]⟩
  fin_cases k <;> simp only [branchDispY, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg ds)]
  · gcongr
  · gcongr
  · gcongr
  · gcongr

end Papers.arxiv_2601_10977
