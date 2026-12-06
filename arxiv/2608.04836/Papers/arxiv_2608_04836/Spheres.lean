module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Otten, Nam Nguyen, Thomas Watts,
   "Preservation of Positive-Definiteness by Bernstein Operators on the Circle",
   arXiv:2608.04836, https://arxiv.org/abs/2608.04836v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Spheres, the $S^2$ Counterexample, and Power-Bernstein Operators on $S^\infty$

Formalizes Section 4 of Otten, Nguyen, and Watts (`arXiv:2608.04836v1`):

- `Papers.arxiv_2608_04836.IsZonalPositiveDefiniteOnSphere`: zonal positive-definite kernel
  $\varphi : \mathbb{R} \to \mathbb{R}$ on the unit sphere of a real inner product space.
- `Papers.arxiv_2608_04836.affineBernsteinOp`,
  `Papers.arxiv_2608_04836.affineBernsteinOp_four_legendreSix_eval`,
  `Papers.arxiv_2608_04836.affineBernsteinOp_four_legendreSix_eq_legendre`, and
  `not_isZonalPositiveDefiniteOnSphere_affineBernsteinOp_four_legendreSix`:
  the $S^2$ counterexample showing that the naive affine Bernstein operator $B_4^{[-1,1]}$ maps
  $P_6$ (which is zonal positive-definite on $S^2$) to
  $\frac{239}{512}P_0 + \frac{291}{512}P_2 - \frac{9}{256}P_4$, which fails to be positive
  semidefinite on an explicit regular-octagon point configuration on $S^2$.
- `Papers.arxiv_2608_04836.powerBernsteinOp`,
  `Papers.arxiv_2608_04836.powerBernsteinCoeff`,
  `Papers.arxiv_2608_04836.powerBernsteinOp_eq_sum_powerBernsteinCoeff`, and
  `Papers.arxiv_2608_04836.powerBernsteinOp_isZonalPositiveDefiniteOnSphere`:
  Proposition 2, proving that for every integer
  $\alpha \ge 1$, the power-Bernstein operator $B_{\alpha, n}$ preserves nonnegativity of
  power-series coefficients via Stirling numbers of the second kind and preserves zonal
  positive-definiteness on unit spheres of arbitrary real inner product spaces ($S^d$, $S^\infty$).

## Source correspondence

* `main.tex` (`arXiv:2608.04836v1`, Section 4):
  - `\label{conj:spheres}`: `IsZonalPositiveDefiniteOnSphere`, `affineBernsteinOp`,
    `affineBernsteinOp_four_legendreSix_eval`, `affineBernsteinOp_four_legendreSix_eq_legendre`,
    `not_isZonalPositiveDefiniteOnSphere_affineBernsteinOp_four_legendreSix`.
  - `\label{prop:power-bernstein-sinfty}`: `powerBernsteinOp`, `powerBernsteinCoeff`,
    `powerBernsteinOp_eq_sum_powerBernsteinCoeff`,
    `powerBernsteinOp_isZonalPositiveDefiniteOnSphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04836

open scoped BigOperators Matrix
open Finset Matrix Polynomial

/-! ### Zonal positive-definite kernels on unit spheres -/

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ defines a zonal positive-definite kernel on the
unit sphere `Metric.sphere (0 : E) 1` of a real inner product space $E$ if for every finite tuple
of unit vectors $x_1, \dots, x_m \in S$, the Gram kernel matrix $(\varphi(\langle x_i, x_j\rangle))$
is positive semidefinite. -/
def IsZonalPositiveDefiniteOnSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → Metric.sphere (0 : E) 1),
    (Matrix.of fun i j : Fin m ↦ φ (inner ℝ (x i : E) (x j : E))).PosSemidef

/-! ### Closed forms of $P_4, P_6$, positivity of $P_6$ on $S^2$, and $B_4$ counterexample -/

/-- Closed-form polynomial evaluation of the degree-$4$ Legendre polynomial:
$P_4(t) = \frac{1}{8}(35t^4 - 30t^2 + 3)$. -/
theorem legendre_four_eval (t : ℝ) :
    (Polynomial.legendre 4).eval t = (35 * t ^ 4 - 30 * t ^ 2 + 3) / 8 := by
  rw [Polynomial.legendre_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.natDegree_shiftedLegendre]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.coeff_shiftedLegendre]
  norm_num [Nat.choose]
  ring

/-- Closed-form polynomial evaluation of the degree-$6$ Legendre polynomial:
$P_6(t) = \frac{1}{16}(231t^6 - 315t^4 + 105t^2 - 5)$. -/
theorem legendre_six_eval (t : ℝ) :
    (Polynomial.legendre 6).eval t = (231 * t ^ 6 - 315 * t ^ 4 + 105 * t ^ 2 - 5) / 16 := by
  rw [Polynomial.legendre_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.natDegree_shiftedLegendre]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.coeff_shiftedLegendre]
  norm_num [Nat.choose]
  ring

/-- Helper lemma: any real symmetric matrix of the form $(v_i v_j)_{i,j}$ is positive
semidefinite. -/
private lemma posSemidef_of_mul_vec {m : ℕ} (v : Fin m → ℝ) :
    (Matrix.of fun i j : Fin m ↦ v i * v j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · ext i j
    simp [mul_comm]
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
    have hsq : ∑ i : Fin m, w i * ∑ j : Fin m, v i * v j * w j =
        (∑ i : Fin m, w i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul Finset.univ (fun i ↦ w i * v i) (∑ i : Fin m, w i * v i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : w i * ∑ j : Fin m, v i * v j * w j = ∑ j : Fin m, w i * (v i * v j * w j) :=
        Finset.mul_sum Finset.univ (fun j ↦ v i * v j * w j) (w i)
      rw [hi]
      simp_rw [mul_assoc, mul_comm (v _) (w _), ← Finset.mul_sum]
    rw [hsq]
    exact sq_nonneg _

/-- Explicit 13-dimensional spherical harmonic Gram decomposition of $P_6(x \cdot y)$ for unit
vectors $x, y \in S^2 \subset \mathbb{R}^3$. -/
private lemma legendre_six_inner_eq_sum (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (Polynomial.legendre 6).eval (inner ℝ x y) =
      let x0 := x 0; let x1 := x 1; let x2 := x 2
      let y0 := y 0; let y1 := y 1; let y2 := y 2
      let p0 := fun z : ℝ ↦ (231 * z ^ 6 - 315 * z ^ 4 + 105 * z ^ 2 - 5) / 16
      let q1 := fun z : ℝ ↦ (33 * z ^ 5 - 30 * z ^ 3 + 5 * z) * (Real.sqrt 21 / 8)
      let q2 := fun z : ℝ ↦ (33 * z ^ 4 - 18 * z ^ 2 + 1) * (Real.sqrt 210 / 32)
      let q3 := fun z : ℝ ↦ (11 * z ^ 3 - 3 * z) * (Real.sqrt 210 / 16)
      let q4 := fun z : ℝ ↦ (11 * z ^ 2 - 1) * (3 * Real.sqrt 7 / 16)
      let q5 := fun z : ℝ ↦ z * (3 * Real.sqrt 154 / 16)
      let c6 := Real.sqrt 462 / 32
      let r1 := fun a _ : ℝ ↦ a
      let i1 := fun _ b : ℝ ↦ b
      let r2 := fun a b : ℝ ↦ a ^ 2 - b ^ 2
      let i2 := fun a b : ℝ ↦ 2 * a * b
      let r3 := fun a b : ℝ ↦ a ^ 3 - 3 * a * b ^ 2
      let i3 := fun a b : ℝ ↦ 3 * a ^ 2 * b - b ^ 3
      let r4 := fun a b : ℝ ↦ a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4
      let i4 := fun a b : ℝ ↦ 4 * a ^ 3 * b - 4 * a * b ^ 3
      let r5 := fun a b : ℝ ↦ a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4
      let i5 := fun a b : ℝ ↦ 5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5
      let r6 := fun a b : ℝ ↦ a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6
      let i6 := fun a b : ℝ ↦ 6 * a ^ 5 * b - 20 * a ^ 3 * b ^ 3 + 6 * a * b ^ 5
      p0 x2 * p0 y2 +
        (r1 x0 x1 * q1 x2) * (r1 y0 y1 * q1 y2) + (i1 x0 x1 * q1 x2) * (i1 y0 y1 * q1 y2) +
        (r2 x0 x1 * q2 x2) * (r2 y0 y1 * q2 y2) + (i2 x0 x1 * q2 x2) * (i2 y0 y1 * q2 y2) +
        (r3 x0 x1 * q3 x2) * (r3 y0 y1 * q3 y2) + (i3 x0 x1 * q3 x2) * (i3 y0 y1 * q3 y2) +
        (r4 x0 x1 * q4 x2) * (r4 y0 y1 * q4 y2) + (i4 x0 x1 * q4 x2) * (i4 y0 y1 * q4 y2) +
        (r5 x0 x1 * q5 x2) * (r5 y0 y1 * q5 y2) + (i5 x0 x1 * q5 x2) * (i5 y0 y1 * q5 y2) +
        (r6 x0 x1 * c6) * (r6 y0 y1 * c6) + (i6 x0 x1 * c6) * (i6 y0 y1 * c6) := by
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hy_sq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h1 : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hinner : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  rw [legendre_six_eval, hinner]
  dsimp only
  have hs21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hs210 : Real.sqrt 210 ^ 2 = 210 := Real.sq_sqrt (by norm_num)
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs154 : Real.sqrt 154 ^ 2 = 154 := Real.sq_sqrt (by norm_num)
  have hs462 : Real.sqrt 462 ^ 2 = 462 := Real.sq_sqrt (by norm_num)
  let u := x 0 * y 0 + x 1 * y 1
  let p := x 0 ^ 2 + x 1 ^ 2
  let q := y 0 ^ 2 + y 1 ^ 2
  have hp : p = 1 - x 2 ^ 2 := by dsimp only [p]; linarith
  have hq : q = 1 - y 2 ^ 2 := by dsimp only [q]; linarith
  have hre1 : x 0 * y 0 + x 1 * y 1 = u := rfl
  have hre2 : (x 0 ^ 2 - x 1 ^ 2) * (y 0 ^ 2 - y 1 ^ 2) + (2 * x 0 * x 1) * (2 * y 0 * y 1) =
      2 * u ^ 2 - p * q := by dsimp only [u, p, q]; ring
  have hre3 : (x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) * (y 0 ^ 3 - 3 * y 0 * y 1 ^ 2) +
      (3 * x 0 ^ 2 * x 1 - x 1 ^ 3) * (3 * y 0 ^ 2 * y 1 - y 1 ^ 3) =
      4 * u ^ 3 - 3 * p * q * u := by dsimp only [u, p, q]; ring
  have hre4 : (x 0 ^ 4 - 6 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4) *
      (y 0 ^ 4 - 6 * y 0 ^ 2 * y 1 ^ 2 + y 1 ^ 4) +
      (4 * x 0 ^ 3 * x 1 - 4 * x 0 * x 1 ^ 3) * (4 * y 0 ^ 3 * y 1 - 4 * y 0 * y 1 ^ 3) =
      8 * u ^ 4 - 8 * p * q * u ^ 2 + p ^ 2 * q ^ 2 := by dsimp only [u, p, q]; ring
  have hre5 : (x 0 ^ 5 - 10 * x 0 ^ 3 * x 1 ^ 2 + 5 * x 0 * x 1 ^ 4) *
      (y 0 ^ 5 - 10 * y 0 ^ 3 * y 1 ^ 2 + 5 * y 0 * y 1 ^ 4) +
      (5 * x 0 ^ 4 * x 1 - 10 * x 0 ^ 2 * x 1 ^ 3 + x 1 ^ 5) *
      (5 * y 0 ^ 4 * y 1 - 10 * y 0 ^ 2 * y 1 ^ 3 + y 1 ^ 5) =
      16 * u ^ 5 - 20 * p * q * u ^ 3 + 5 * p ^ 2 * q ^ 2 * u := by dsimp only [u, p, q]; ring
  have hre6 : (x 0 ^ 6 - 15 * x 0 ^ 4 * x 1 ^ 2 + 15 * x 0 ^ 2 * x 1 ^ 4 - x 1 ^ 6) *
      (y 0 ^ 6 - 15 * y 0 ^ 4 * y 1 ^ 2 + 15 * y 0 ^ 2 * y 1 ^ 4 - y 1 ^ 6) +
      (6 * x 0 ^ 5 * x 1 - 20 * x 0 ^ 3 * x 1 ^ 3 + 6 * x 0 * x 1 ^ 5) *
      (6 * y 0 ^ 5 * y 1 - 20 * y 0 ^ 3 * y 1 ^ 3 + 6 * y 0 * y 1 ^ 5) =
      32 * u ^ 6 - 48 * p * q * u ^ 4 + 18 * p ^ 2 * q ^ 2 * u ^ 2 - p ^ 3 * q ^ 3 := by
    dsimp only [u, p, q]; ring
  have ht1 :
      (x 0 * ((33 * x 2 ^ 5 - 30 * x 2 ^ 3 + 5 * x 2) * (Real.sqrt 21 / 8))) *
          (y 0 * ((33 * y 2 ^ 5 - 30 * y 2 ^ 3 + 5 * y 2) * (Real.sqrt 21 / 8))) +
        (x 1 * ((33 * x 2 ^ 5 - 30 * x 2 ^ 3 + 5 * x 2) * (Real.sqrt 21 / 8))) *
          (y 1 * ((33 * y 2 ^ 5 - 30 * y 2 ^ 3 + 5 * y 2) * (Real.sqrt 21 / 8))) =
      u * ((33 * x 2 ^ 5 - 30 * x 2 ^ 3 + 5 * x 2) * (33 * y 2 ^ 5 - 30 * y 2 ^ 3 + 5 * y 2) *
          (Real.sqrt 21 ^ 2 / 64)) := by
    rw [← hre1]; ring
  have ht2 :
      ((x 0 ^ 2 - x 1 ^ 2) * ((33 * x 2 ^ 4 - 18 * x 2 ^ 2 + 1) * (Real.sqrt 210 / 32))) *
          ((y 0 ^ 2 - y 1 ^ 2) * ((33 * y 2 ^ 4 - 18 * y 2 ^ 2 + 1) * (Real.sqrt 210 / 32))) +
        ((2 * x 0 * x 1) * ((33 * x 2 ^ 4 - 18 * x 2 ^ 2 + 1) * (Real.sqrt 210 / 32))) *
          ((2 * y 0 * y 1) * ((33 * y 2 ^ 4 - 18 * y 2 ^ 2 + 1) * (Real.sqrt 210 / 32))) =
      (2 * u ^ 2 - p * q) * ((33 * x 2 ^ 4 - 18 * x 2 ^ 2 + 1) *
          (33 * y 2 ^ 4 - 18 * y 2 ^ 2 + 1) * (Real.sqrt 210 ^ 2 / 1024)) := by
    rw [← hre2]; ring
  have ht3 :
      ((x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) * ((11 * x 2 ^ 3 - 3 * x 2) * (Real.sqrt 210 / 16))) *
          ((y 0 ^ 3 - 3 * y 0 * y 1 ^ 2) * ((11 * y 2 ^ 3 - 3 * y 2) * (Real.sqrt 210 / 16))) +
        ((3 * x 0 ^ 2 * x 1 - x 1 ^ 3) * ((11 * x 2 ^ 3 - 3 * x 2) * (Real.sqrt 210 / 16))) *
          ((3 * y 0 ^ 2 * y 1 - y 1 ^ 3) * ((11 * y 2 ^ 3 - 3 * y 2) * (Real.sqrt 210 / 16))) =
      (4 * u ^ 3 - 3 * p * q * u) * ((11 * x 2 ^ 3 - 3 * x 2) *
          (11 * y 2 ^ 3 - 3 * y 2) * (Real.sqrt 210 ^ 2 / 256)) := by
    rw [← hre3]; ring
  have ht4 :
      ((x 0 ^ 4 - 6 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4) *
            ((11 * x 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16))) *
          ((y 0 ^ 4 - 6 * y 0 ^ 2 * y 1 ^ 2 + y 1 ^ 4) *
            ((11 * y 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16))) +
        ((4 * x 0 ^ 3 * x 1 - 4 * x 0 * x 1 ^ 3) *
            ((11 * x 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16))) *
          ((4 * y 0 ^ 3 * y 1 - 4 * y 0 * y 1 ^ 3) *
            ((11 * y 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16))) =
      (8 * u ^ 4 - 8 * p * q * u ^ 2 + p ^ 2 * q ^ 2) * ((11 * x 2 ^ 2 - 1) *
          (11 * y 2 ^ 2 - 1) * (9 * Real.sqrt 7 ^ 2 / 256)) := by
    rw [← hre4]; ring
  have ht5 :
      ((x 0 ^ 5 - 10 * x 0 ^ 3 * x 1 ^ 2 + 5 * x 0 * x 1 ^ 4) *
            (x 2 * (3 * Real.sqrt 154 / 16))) *
          ((y 0 ^ 5 - 10 * y 0 ^ 3 * y 1 ^ 2 + 5 * y 0 * y 1 ^ 4) *
            (y 2 * (3 * Real.sqrt 154 / 16))) +
        ((5 * x 0 ^ 4 * x 1 - 10 * x 0 ^ 2 * x 1 ^ 3 + x 1 ^ 5) *
            (x 2 * (3 * Real.sqrt 154 / 16))) *
          ((5 * y 0 ^ 4 * y 1 - 10 * y 0 ^ 2 * y 1 ^ 3 + y 1 ^ 5) *
            (y 2 * (3 * Real.sqrt 154 / 16))) =
      (16 * u ^ 5 - 20 * p * q * u ^ 3 + 5 * p ^ 2 * q ^ 2 * u) *
          (x 2 * y 2 * (9 * Real.sqrt 154 ^ 2 / 256)) := by
    rw [← hre5]; ring
  have ht6 :
      ((x 0 ^ 6 - 15 * x 0 ^ 4 * x 1 ^ 2 + 15 * x 0 ^ 2 * x 1 ^ 4 - x 1 ^ 6) *
            (Real.sqrt 462 / 32)) *
          ((y 0 ^ 6 - 15 * y 0 ^ 4 * y 1 ^ 2 + 15 * y 0 ^ 2 * y 1 ^ 4 - y 1 ^ 6) *
            (Real.sqrt 462 / 32)) +
        ((6 * x 0 ^ 5 * x 1 - 20 * x 0 ^ 3 * x 1 ^ 3 + 6 * x 0 * x 1 ^ 5) *
            (Real.sqrt 462 / 32)) *
          ((6 * y 0 ^ 5 * y 1 - 20 * y 0 ^ 3 * y 1 ^ 3 + 6 * y 0 * y 1 ^ 5) *
            (Real.sqrt 462 / 32)) =
      (32 * u ^ 6 - 48 * p * q * u ^ 4 + 18 * p ^ 2 * q ^ 2 * u ^ 2 - p ^ 3 * q ^ 3) *
          (Real.sqrt 462 ^ 2 / 1024) := by
    rw [← hre6]; ring
  have hgoal_rw :
      ((231 * x 2 ^ 6 - 315 * x 2 ^ 4 + 105 * x 2 ^ 2 - 5) / 16) *
          ((231 * y 2 ^ 6 - 315 * y 2 ^ 4 + 105 * y 2 ^ 2 - 5) / 16) +
        (((x 0 * ((33 * x 2 ^ 5 - 30 * x 2 ^ 3 + 5 * x 2) * (Real.sqrt 21 / 8))) *
            (y 0 * ((33 * y 2 ^ 5 - 30 * y 2 ^ 3 + 5 * y 2) * (Real.sqrt 21 / 8))) +
          (x 1 * ((33 * x 2 ^ 5 - 30 * x 2 ^ 3 + 5 * x 2) * (Real.sqrt 21 / 8))) *
            (y 1 * ((33 * y 2 ^ 5 - 30 * y 2 ^ 3 + 5 * y 2) * (Real.sqrt 21 / 8)))) +
        (((x 0 ^ 2 - x 1 ^ 2) * ((33 * x 2 ^ 4 - 18 * x 2 ^ 2 + 1) * (Real.sqrt 210 / 32))) *
            ((y 0 ^ 2 - y 1 ^ 2) * ((33 * y 2 ^ 4 - 18 * y 2 ^ 2 + 1) * (Real.sqrt 210 / 32))) +
          ((2 * x 0 * x 1) * ((33 * x 2 ^ 4 - 18 * x 2 ^ 2 + 1) * (Real.sqrt 210 / 32))) *
            ((2 * y 0 * y 1) * ((33 * y 2 ^ 4 - 18 * y 2 ^ 2 + 1) * (Real.sqrt 210 / 32)))) +
        (((x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) * ((11 * x 2 ^ 3 - 3 * x 2) * (Real.sqrt 210 / 16))) *
            ((y 0 ^ 3 - 3 * y 0 * y 1 ^ 2) * ((11 * y 2 ^ 3 - 3 * y 2) * (Real.sqrt 210 / 16))) +
          ((3 * x 0 ^ 2 * x 1 - x 1 ^ 3) * ((11 * x 2 ^ 3 - 3 * x 2) * (Real.sqrt 210 / 16))) *
            ((3 * y 0 ^ 2 * y 1 - y 1 ^ 3) * ((11 * y 2 ^ 3 - 3 * y 2) * (Real.sqrt 210 / 16)))) +
        (((x 0 ^ 4 - 6 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4) *
              ((11 * x 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16))) *
            ((y 0 ^ 4 - 6 * y 0 ^ 2 * y 1 ^ 2 + y 1 ^ 4) *
              ((11 * y 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16))) +
          ((4 * x 0 ^ 3 * x 1 - 4 * x 0 * x 1 ^ 3) *
              ((11 * x 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16))) *
            ((4 * y 0 ^ 3 * y 1 - 4 * y 0 * y 1 ^ 3) *
              ((11 * y 2 ^ 2 - 1) * (3 * Real.sqrt 7 / 16)))) +
        (((x 0 ^ 5 - 10 * x 0 ^ 3 * x 1 ^ 2 + 5 * x 0 * x 1 ^ 4) *
              (x 2 * (3 * Real.sqrt 154 / 16))) *
            ((y 0 ^ 5 - 10 * y 0 ^ 3 * y 1 ^ 2 + 5 * y 0 * y 1 ^ 4) *
              (y 2 * (3 * Real.sqrt 154 / 16))) +
          ((5 * x 0 ^ 4 * x 1 - 10 * x 0 ^ 2 * x 1 ^ 3 + x 1 ^ 5) *
              (x 2 * (3 * Real.sqrt 154 / 16))) *
            ((5 * y 0 ^ 4 * y 1 - 10 * y 0 ^ 2 * y 1 ^ 3 + y 1 ^ 5) *
              (y 2 * (3 * Real.sqrt 154 / 16)))) +
        (((x 0 ^ 6 - 15 * x 0 ^ 4 * x 1 ^ 2 + 15 * x 0 ^ 2 * x 1 ^ 4 - x 1 ^ 6) *
              (Real.sqrt 462 / 32)) *
            ((y 0 ^ 6 - 15 * y 0 ^ 4 * y 1 ^ 2 + 15 * y 0 ^ 2 * y 1 ^ 4 - y 1 ^ 6) *
              (Real.sqrt 462 / 32)) +
          ((6 * x 0 ^ 5 * x 1 - 20 * x 0 ^ 3 * x 1 ^ 3 + 6 * x 0 * x 1 ^ 5) *
              (Real.sqrt 462 / 32)) *
            ((6 * y 0 ^ 5 * y 1 - 20 * y 0 ^ 3 * y 1 ^ 3 + 6 * y 0 * y 1 ^ 5) *
              (Real.sqrt 462 / 32)))) =
      (231 * (u + x 2 * y 2) ^ 6 - 315 * (u + x 2 * y 2) ^ 4 +
        105 * (u + x 2 * y 2) ^ 2 - 5) / 16 := by
    rw [ht1, ht2, ht3, ht4, ht5, ht6, hs21, hs210, hs7, hs154, hs462, hp, hq]
    generalize u = U
    ring
  calc (231 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 6 -
          315 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 4 +
          105 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 - 5) / 16
      = (231 * (u + x 2 * y 2) ^ 6 - 315 * (u + x 2 * y 2) ^ 4 +
          105 * (u + x 2 * y 2) ^ 2 - 5) / 16 := rfl
    _ = _ := by simpa only [add_assoc] using hgoal_rw.symm

/-- The degree-$6$ Legendre polynomial $P_6(x \cdot y)$ is zonal positive-definite on $S^2$. -/
theorem isZonalPositiveDefiniteOnSphere_legendreSix_S2 :
    IsZonalPositiveDefiniteOnSphere (E := EuclideanSpace ℝ (Fin 3))
      (fun t ↦ (Polynomial.legendre 6).eval t) := by
  intro m x
  have hunit : ∀ i : Fin m, ‖(x i : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    fun i ↦ mem_sphere_zero_iff_norm.mp (x i).2
  let v0 : Fin m → ℝ := fun i ↦
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (231 * z ^ 6 - 315 * z ^ 4 + 105 * z ^ 2 - 5) / 16
  let v1 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    a * ((33 * z ^ 5 - 30 * z ^ 3 + 5 * z) * (Real.sqrt 21 / 8))
  let v2 : Fin m → ℝ := fun i ↦
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    b * ((33 * z ^ 5 - 30 * z ^ 3 + 5 * z) * (Real.sqrt 21 / 8))
  let v3 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (a ^ 2 - b ^ 2) * ((33 * z ^ 4 - 18 * z ^ 2 + 1) * (Real.sqrt 210 / 32))
  let v4 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (2 * a * b) * ((33 * z ^ 4 - 18 * z ^ 2 + 1) * (Real.sqrt 210 / 32))
  let v5 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (a ^ 3 - 3 * a * b ^ 2) * ((11 * z ^ 3 - 3 * z) * (Real.sqrt 210 / 16))
  let v6 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (3 * a ^ 2 * b - b ^ 3) * ((11 * z ^ 3 - 3 * z) * (Real.sqrt 210 / 16))
  let v7 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) * ((11 * z ^ 2 - 1) * (3 * Real.sqrt 7 / 16))
  let v8 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (4 * a ^ 3 * b - 4 * a * b ^ 3) * ((11 * z ^ 2 - 1) * (3 * Real.sqrt 7 / 16))
  let v9 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4) * (z * (3 * Real.sqrt 154 / 16))
  let v10 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    let z := (x i : EuclideanSpace ℝ (Fin 3)) 2
    (5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5) * (z * (3 * Real.sqrt 154 / 16))
  let v11 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6) * (Real.sqrt 462 / 32)
  let v12 : Fin m → ℝ := fun i ↦
    let a := (x i : EuclideanSpace ℝ (Fin 3)) 0
    let b := (x i : EuclideanSpace ℝ (Fin 3)) 1
    (6 * a ^ 5 * b - 20 * a ^ 3 * b ^ 3 + 6 * a * b ^ 5) * (Real.sqrt 462 / 32)
  have hmat : (Matrix.of fun i j : Fin m ↦
      (Polynomial.legendre 6).eval
        (inner ℝ (x i : EuclideanSpace ℝ (Fin 3)) (x j : EuclideanSpace ℝ (Fin 3)))) =
      (Matrix.of fun i j ↦ v0 i * v0 j) +
      (Matrix.of fun i j ↦ v1 i * v1 j) +
      (Matrix.of fun i j ↦ v2 i * v2 j) +
      (Matrix.of fun i j ↦ v3 i * v3 j) +
      (Matrix.of fun i j ↦ v4 i * v4 j) +
      (Matrix.of fun i j ↦ v5 i * v5 j) +
      (Matrix.of fun i j ↦ v6 i * v6 j) +
      (Matrix.of fun i j ↦ v7 i * v7 j) +
      (Matrix.of fun i j ↦ v8 i * v8 j) +
      (Matrix.of fun i j ↦ v9 i * v9 j) +
      (Matrix.of fun i j ↦ v10 i * v10 j) +
      (Matrix.of fun i j ↦ v11 i * v11 j) +
      (Matrix.of fun i j ↦ v12 i * v12 j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    exact legendre_six_inner_eq_sum _ _ (hunit i) (hunit j)
  rw [hmat]
  exact ((((((((((((posSemidef_of_mul_vec v0).add (posSemidef_of_mul_vec v1)).add
    (posSemidef_of_mul_vec v2)).add (posSemidef_of_mul_vec v3)).add
    (posSemidef_of_mul_vec v4)).add (posSemidef_of_mul_vec v5)).add
    (posSemidef_of_mul_vec v6)).add (posSemidef_of_mul_vec v7)).add
    (posSemidef_of_mul_vec v8)).add (posSemidef_of_mul_vec v9)).add
    (posSemidef_of_mul_vec v10)).add (posSemidef_of_mul_vec v11)).add
    (posSemidef_of_mul_vec v12)

/-- The affine Bernstein operator of degree $n$ on $[-1, 1]$:
$$B_n^{[-1,1]}[f](t) = \sum_{j=0}^{n} f\!\left(-1 + \frac{2j}{n}\right)
  \binom{n}{j}\left(\frac{1+t}{2}\right)^j \left(\frac{1-t}{2}\right)^{n-j}.$$ -/
noncomputable def affineBernsteinOp (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    f (-1 + 2 * (j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) *
      ((1 + t) / 2) ^ j * ((1 - t) / 2) ^ (n - j)

/-- Explicit polynomial evaluation of $B_4^{[-1,1]}[P_6]$ (equation (20) of `arXiv:2608.04836`):
$$B_4^{[-1,1]}[P_6](t) = \frac{347}{2048} + \frac{63}{64}t^2 - \frac{315}{2048}t^4.$$ -/
theorem affineBernsteinOp_four_legendreSix_eval (t : ℝ) :
    affineBernsteinOp 4 (fun s ↦ (Polynomial.legendre 6).eval s) t =
      347 / 2048 + 63 / 64 * t ^ 2 - 315 / 2048 * t ^ 4 := by
  dsimp only [affineBernsteinOp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, legendre_six_eval]
  norm_num [Nat.choose]
  ring

/-- Legendre expansion of $B_4^{[-1,1]}[P_6]$ (equation (21) of `arXiv:2608.04836`):
$$B_4^{[-1,1]}[P_6](t) =
  \frac{239}{512} P_0(t) + \frac{291}{512} P_2(t) - \frac{9}{256} P_4(t).$$ -/
theorem affineBernsteinOp_four_legendreSix_eq_legendre (t : ℝ) :
    affineBernsteinOp 4 (fun s ↦ (Polynomial.legendre 6).eval s) t =
      239 / 512 * (Polynomial.legendre 0).eval t +
        291 / 512 * (Polynomial.legendre 2).eval t -
        9 / 256 * (Polynomial.legendre 4).eval t := by
  rw [affineBernsteinOp_four_legendreSix_eval, Polynomial.legendre_zero, Polynomial.legendre_two,
    legendre_four_eval]
  simp only [Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- **Counterexample on $S^2$** (`\label{conj:spheres}` discussion): although $P_6$ is zonal
positive-definite on $S^2$, its image $B_4^{[-1,1]}[P_6]$ under the naive affine Bernstein
operator on $[-1, 1]$ is **not** zonal positive-definite on $S^2$. Witnessed explicitly on the
$8$-point regular octagon on the equator of $S^2$ with alternating weights $w_k = (-1)^k$, where
the quadratic form evaluates to $-\frac{315}{256} < 0$. -/
theorem not_isZonalPositiveDefiniteOnSphere_affineBernsteinOp_four_legendreSix :
    ¬ IsZonalPositiveDefiniteOnSphere (E := EuclideanSpace ℝ (Fin 3))
      (affineBernsteinOp 4 (fun s ↦ (Polynomial.legendre 6).eval s)) := by
  intro hpsd
  let pts : Fin 8 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    !₂[Real.cos ((k : ℝ) * Real.pi / 4), Real.sin ((k : ℝ) * Real.pi / 4), 0]
  have hpts_mem : ∀ k : Fin 8, pts k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    norm_num
  let x : Fin 8 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun k ↦ ⟨pts k, hpts_mem k⟩
  have hinner : ∀ i j : Fin 8,
      inner ℝ (x i : EuclideanSpace ℝ (Fin 3)) (x j : EuclideanSpace ℝ (Fin 3)) =
        Real.cos (((i : ℝ) - (j : ℝ)) * Real.pi / 4) := by
    intro i j
    simp only [x, pts, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.vecHead, Matrix.vecTail, RCLike.inner_apply, conj_trivial]
    have hcos_sub := Real.cos_sub ((i : ℝ) * Real.pi / 4) ((j : ℝ) * Real.pi / 4)
    have harg : (i : ℝ) * Real.pi / 4 - (j : ℝ) * Real.pi / 4 =
        ((i : ℝ) - (j : ℝ)) * Real.pi / 4 := by ring
    rw [harg] at hcos_sub
    linarith
  have hmat_psd := hpsd 8 x
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hmat_psd
  let w : Fin 8 → ℝ := fun k ↦ (-1 : ℝ) ^ (k : ℕ)
  have hnonneg := hmat_psd.2 w
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, hinner,
    affineBernsteinOp_four_legendreSix_eval] at hnonneg
  have hcos_vals :
      Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 ∧
      Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
      Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
      Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    refine ⟨Real.cos_pi_div_four, ?_, ?_, ?_⟩
    · have h3 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h3, Real.cos_pi_sub, Real.cos_pi_div_four]
    · have h5 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
      rw [h5, Real.cos_add_pi, Real.cos_pi_div_four]
    · have h7 : 7 * Real.pi / 4 = -(Real.pi / 4) + 2 * Real.pi := by ring
      rw [h7, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_four]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_neg_pi : Real.cos (-Real.pi) = -1 := by rw [Real.cos_neg, Real.cos_pi]
  have hcos_neg_pi2 : Real.cos (-(Real.pi / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
  have hcos_3pi2 : Real.cos (3 * Real.pi / 2) = 0 := by
    have h32 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h32, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hcos_neg_3pi2 : Real.cos (-(3 * Real.pi / 2)) = 0 := by
    rw [Real.cos_neg, hcos_3pi2]
  have hcos_2pi4 : Real.cos (2 * Real.pi / 4) = 0 := by
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcos_6pi4 : Real.cos (6 * Real.pi / 4) = 0 := by
    rw [show 6 * Real.pi / 4 = 3 * Real.pi / 2 by ring, hcos_3pi2]
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two, w] at hnonneg
  norm_num [neg_div, Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, Real.cos_neg,
    hcos_vals.1, hcos_vals.2.1, hcos_vals.2.2.1, hcos_vals.2.2.2,
    hcos_neg_pi, hcos_neg_pi2, hcos_3pi2, hcos_neg_3pi2, hcos_2pi4, hcos_6pi4] at hnonneg
  nlinarith [hs2]

/-! ### Power-Bernstein operators on $S^\infty$ -/

/-- The power-Bernstein operator $B_{\alpha, n}$ of integer power $\alpha \ge 1$ and degree $n$
(equation (22) of `arXiv:2608.04836`):
$$B_{\alpha, n}[g](t) := \sum_{j=0}^{n} g\!\left(\frac{j}{n}\right)
  \binom{n}{j} t^{\alpha j} (1 - t^\alpha)^{n - j}.$$ -/
noncomputable def powerBernsteinOp (α n : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    g ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * (t ^ α) ^ j * (1 - t ^ α) ^ (n - j)

/-- The $\ell$-th output coefficient $\Gamma_\ell$ in the expansion of $B_{\alpha, n}[g](t)$
(equation (28) of `arXiv:2608.04836`):
$$\Gamma_\ell := \sum_{r=0}^{\infty} \beta_r \binom{n}{\ell} \frac{\ell! \, S(r, \ell)}{n^r}.$$ -/
noncomputable def powerBernsteinCoeff (n : ℕ) (β : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑' r : ℕ, β r * (n.choose l : ℝ) *
    ((l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) / (n : ℝ) ^ r)

/-- Nonnegativity of $\Gamma_\ell$ whenever $\beta_r \ge 0$ for all $r \ge 0$. -/
theorem powerBernsteinCoeff_nonneg (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ r, 0 ≤ β r) (l : ℕ) :
    0 ≤ powerBernsteinCoeff n β l := by
  refine tsum_nonneg fun r ↦ ?_
  have h1 : 0 ≤ β r := hβ r
  positivity

/-- Finite-difference identity for Stirling numbers of the second kind (equation (27) of
`arXiv:2608.04836`):
$$\sum_{j=0}^{\ell} (-1)^{\ell - j} \binom{\ell}{j} j^r = \ell! \, S(r, \ell).$$ -/
theorem sum_neg_one_pow_choose_mul_pow_eq_factorial_mul_stirlingSecond (r l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (j : ℝ) ^ r =
      (l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) := by
  induction r generalizing l with
  | zero =>
    cases l with
    | zero =>
      simp [Nat.stirlingSecond_zero]
    | succ l' =>
      rw [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero]
      have hbin := add_pow (1 : ℝ) (-1 : ℝ) (l' + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero _)] at hbin
      symm
      convert hbin using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [pow_zero, mul_one, one_pow]
      ring
  | succ r ih =>
    cases l with
    | zero =>
      simp [Nat.stirlingSecond_succ_zero]
    | succ l' =>
      rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hterm : ∀ j ∈ Finset.range (l' + 2),
          (-1 : ℝ) ^ (l' + 1 - j) * ((l' + 1).choose j : ℝ) * (j : ℝ) ^ (r + 1) =
            ((l' : ℝ) + 1) * ((-1 : ℝ) ^ (l' + 1 - j) * ((l' + 1).choose j : ℝ) * (j : ℝ) ^ r) +
              ((l' : ℝ) + 1) * ((-1 : ℝ) ^ (l' - j) * (l'.choose j : ℝ) * (j : ℝ) ^ r) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, mul_one,
            pow_succ]
          ring
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj1.ne'
          have hchoose : ((j' + 1) * (l' + 1).choose (j' + 1) : ℕ) =
              (l' + 1) * (l' + 1).choose (j' + 1) - (l' + 1) * l'.choose (j' + 1) := by
            have h1 : (j' + 1) * (l' + 1).choose (j' + 1) = (l' + 1) * l'.choose j' := by
              rw [mul_comm, ← Nat.add_one_mul_choose_eq]
            have h2 : (l' + 1) * (l' + 1).choose (j' + 1) =
                (l' + 1) * l'.choose j' + (l' + 1) * l'.choose (j' + 1) := by
              rw [Nat.choose_succ_succ, Nat.mul_add]
            omega
          have hchoose_r : ((j' : ℝ) + 1) * (((l' + 1).choose (j' + 1) : ℕ) : ℝ) =
              ((l' : ℝ) + 1) * (((l' + 1).choose (j' + 1) : ℕ) : ℝ) -
                ((l' : ℝ) + 1) * ((l'.choose (j' + 1) : ℕ) : ℝ) := by
            have hle : (l' + 1) * l'.choose (j' + 1) ≤ (l' + 1) * (l' + 1).choose (j' + 1) :=
              Nat.mul_le_mul_left _ (Nat.choose_le_succ l' (j' + 1))
            have hcast : (((j' + 1) * (l' + 1).choose (j' + 1) : ℕ) : ℝ) =
                (((l' + 1) * (l' + 1).choose (j' + 1) - (l' + 1) * l'.choose (j' + 1) : ℕ) : ℝ) :=
              congrArg Nat.cast hchoose
            rw [Nat.cast_sub hle] at hcast
            push_cast at hcast
            exact hcast
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with htop | hlt
          · have hch0 : l'.choose (j' + 1) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            have hsub0 : l' + 1 - (j' + 1) = 0 := by omega
            simp only [hch0, hsub0, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, add_zero]
            have heq : (j' : ℝ) + 1 = (l' : ℝ) + 1 := by exact_mod_cast htop
            push_cast
            rw [heq, pow_succ]
            ring
          · have hpow_neg : (-1 : ℝ) ^ (l' + 1 - (j' + 1)) = -((-1 : ℝ) ^ (l' - (j' + 1))) := by
              have hsub1 : l' + 1 - (j' + 1) = (l' - (j' + 1)) + 1 := by omega
              rw [hsub1, pow_succ]
              ring
            calc (-1 : ℝ) ^ (l' + 1 - (j' + 1)) * (((l' + 1).choose (j' + 1) : ℕ) : ℝ) *
                    ((j' + 1 : ℕ) : ℝ) ^ (r + 1)
                = (-1 : ℝ) ^ (l' + 1 - (j' + 1)) *
                    (((j' : ℝ) + 1) * (((l' + 1).choose (j' + 1) : ℕ) : ℝ)) *
                    ((j' + 1 : ℕ) : ℝ) ^ r := by
                  push_cast; rw [pow_succ]; ring
              _ = (-1 : ℝ) ^ (l' + 1 - (j' + 1)) *
                    (((l' : ℝ) + 1) * (((l' + 1).choose (j' + 1) : ℕ) : ℝ) -
                      ((l' : ℝ) + 1) * ((l'.choose (j' + 1) : ℕ) : ℝ)) *
                    ((j' + 1 : ℕ) : ℝ) ^ r := by rw [hchoose_r]
              _ = ((l' : ℝ) + 1) *
                    ((-1 : ℝ) ^ (l' + 1 - (j' + 1)) * (((l' + 1).choose (j' + 1) : ℕ) : ℝ) *
                      ((j' + 1 : ℕ) : ℝ) ^ r) +
                  ((l' : ℝ) + 1) *
                    ((-1 : ℝ) ^ (l' - (j' + 1)) * ((l'.choose (j' + 1) : ℕ) : ℝ) *
                      ((j' + 1 : ℕ) : ℝ) ^ r) := by
                  rw [hpow_neg]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsplit_last :
          ∑ j ∈ Finset.range (l' + 2),
            (-1 : ℝ) ^ (l' - j) * (l'.choose j : ℝ) * (j : ℝ) ^ r =
          ∑ j ∈ Finset.range (l' + 1),
            (-1 : ℝ) ^ (l' - j) * (l'.choose j : ℝ) * (j : ℝ) ^ r := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l')]
        simp
      rw [hsplit_last, ih (l' + 1), ih l', Nat.factorial_succ]
      push_cast
      ring

/-- **Proposition 2 (algebraic coefficient expansion)** (`\label{prop:power-bernstein-sinfty}`,
equations (23)–(28)): if $g(t) = \sum_{r=0}^{\infty} \beta_r t^r$ on $[-1, 1]$ with $\beta_r \ge 0$
and $\sum_{r=0}^{\infty} \beta_r < \infty$, then for every integer $\alpha \ge 1$ and $n \ge 1$,
$$B_{\alpha, n}[g](t) = \sum_{\ell=0}^{n} \Gamma_\ell t^{\alpha \ell},
  \qquad \Gamma_\ell \ge 0.$$ -/
theorem powerBernsteinOp_eq_sum_powerBernsteinCoeff {α n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} {β : ℕ → ℝ} (hβ_nonneg : ∀ r, 0 ≤ β r) (hβ_sum : Summable β)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g t = ∑' r : ℕ, β r * t ^ r)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    powerBernsteinOp α n g t =
      ∑ l ∈ Finset.range (n + 1), powerBernsteinCoeff n β l * t ^ (α * l) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let y : ℝ := t ^ α
  have hy_abs : |y| ≤ 1 := by
    dsimp only [y]
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht)
  -- Step 1: substitute the power series for g(j/n) and interchange finite sum and tsum (eq. (23))
  have hstep1 : powerBernsteinOp α n g t =
      ∑' r : ℕ, β r * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j) * ((j : ℝ) / (n : ℝ)) ^ r := by
    dsimp only [powerBernsteinOp]
    have hterm_j : ∀ j ∈ Finset.range (n + 1),
        g ((j : ℝ) / (n : ℝ)) * (n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j) =
          ∑' r : ℕ, β r * ((n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j) *
            ((j : ℝ) / (n : ℝ)) ^ r) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjn_mem : (j : ℝ) / (n : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
        refine ⟨by linarith [show (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) by positivity], ?_⟩
        rw [div_le_one hn_pos]
        exact Nat.cast_le.mpr (by omega)
      have hjn_abs : |(j : ℝ) / (n : ℝ)| ≤ 1 := abs_le.mpr hjn_mem
      have hs_r : Summable (fun r : ℕ ↦ β r * ((j : ℝ) / (n : ℝ)) ^ r) := by
        refine Summable.of_norm_bounded (g := β) hβ_sum (fun r ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ_nonneg r), abs_pow]
        exact mul_le_of_le_one_right (hβ_nonneg r) (pow_le_one₀ (abs_nonneg _) hjn_abs)
      rw [hg _ hjn_mem, mul_assoc, mul_assoc,
        ← tsum_mul_right (f := fun r ↦ β r * ((j : ℝ) / (n : ℝ)) ^ r)]
      refine tsum_congr fun r ↦ ?_
      ring
    rw [Finset.sum_congr rfl hterm_j]
    have hs_all : ∀ j ∈ Finset.range (n + 1),
        Summable (fun r : ℕ ↦ β r * ((n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j) *
          ((j : ℝ) / (n : ℝ)) ^ r)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjn_nonneg : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
      have hjn_le1 : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
      set Cj : ℝ := |(n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j)|
      refine Summable.of_norm_bounded (g := fun r ↦ Cj * β r) (hβ_sum.mul_left Cj) (fun r ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hβ_nonneg r), abs_pow,
        abs_of_nonneg hjn_nonneg, mul_comm Cj (β r)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hjn_nonneg hjn_le1))
        (hβ_nonneg r)
    rw [← Summable.tsum_finsetSum hs_all]
    refine tsum_congr fun r ↦ ?_
    rw [Finset.mul_sum]
  -- Step 2: for each r, expand (1 - y)^(n - j) and regroup powers of y (eqs. (24)-(28))
  have hpoly_r : ∀ r : ℕ,
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j) * ((j : ℝ) / (n : ℝ)) ^ r) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : ℝ) * ((l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) / (n : ℝ) ^ r)) *
          y ^ l := by
    intro r
    have hexp_j : ∀ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j) * ((j : ℝ) / (n : ℝ)) ^ r =
          ∑ m ∈ Finset.range (n - j + 1),
            ((n.choose j : ℝ) * ((n - j).choose m : ℝ) * (-1 : ℝ) ^ m *
              ((j : ℝ) / (n : ℝ)) ^ r) * y ^ (j + m) := by
      intro j _
      have hbin := add_pow (-y) (1 : ℝ) (n - j)
      have hsub : 1 - y = -y + 1 := by ring
      rw [hsub, hbin, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, neg_pow, pow_add]
      ring
    rw [Finset.sum_congr rfl hexp_j]
    have hreidx :
        (∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - j + 1),
          ((n.choose j : ℝ) * ((n - j).choose m : ℝ) * (-1 : ℝ) ^ m *
            ((j : ℝ) / (n : ℝ)) ^ r) * y ^ (j + m)) =
        ∑ l ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (l + 1),
            (n.choose j : ℝ) * ((n - j).choose (l - j) : ℝ) * (-1 : ℝ) ^ (l - j) *
              ((j : ℝ) / (n : ℝ)) ^ r) * y ^ l := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p : Σ _ : ℕ, ℕ ↦ ⟨p.1 + p.2, p.1⟩)
        (fun q : Σ _ : ℕ, ℕ ↦ ⟨q.2, q.1 - q.2⟩)
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      · obtain ⟨j, m⟩ := p
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        rcases hp with ⟨hj, hm⟩
        omega
      · obtain ⟨l, j⟩ := q
        simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
        rcases hq with ⟨hl, hj⟩
        omega
      · simp
      · cases q with
        | mk l j =>
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          rcases hq with ⟨hl, hj⟩
          dsimp only
          congr 1
          omega
      · obtain ⟨j, m⟩ := p
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hsub : j + m - j = m := Nat.add_sub_cancel_left j m
        simp [hsub]
    rw [hreidx]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    congr 1
    have hchoose_prod : ∀ j ∈ Finset.range (l + 1),
        (n.choose j : ℝ) * ((n - j).choose (l - j) : ℝ) * (-1 : ℝ) ^ (l - j) *
          ((j : ℝ) / (n : ℝ)) ^ r =
        ((n.choose l : ℝ) / (n : ℝ) ^ r) *
          ((-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (j : ℝ) ^ r) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hnat : n.choose l * l.choose j = n.choose j * (n - j).choose (l - j) :=
        Nat.choose_mul (by omega)
      have hcast : ((n.choose l * l.choose j : ℕ) : ℝ) =
          ((n.choose j * (n - j).choose (l - j) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast at hcast
      rw [div_pow, ← mul_assoc, ← hcast]
      ring
    rw [Finset.sum_congr rfl hchoose_prod, ← Finset.mul_sum,
      sum_neg_one_pow_choose_mul_pow_eq_factorial_mul_stirlingSecond]
    ring
  rw [hstep1]
  simp_rw [hpoly_r]
  have hs_l : ∀ l ∈ Finset.range (n + 1),
      Summable (fun r : ℕ ↦
        β r * (((n.choose l : ℝ) *
            ((l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) / (n : ℝ) ^ r)) * y ^ l)) := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hbound_r : ∀ r : ℕ,
        ‖β r * (((n.choose l : ℝ) *
            ((l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) / (n : ℝ) ^ r)) * y ^ l)‖ ≤
          ((n.choose l : ℝ) * (2 : ℝ) ^ l) * β r := by
      intro r
      have hstl :
          (l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) ≤ (2 : ℝ) ^ l * (n : ℝ) ^ r := by
        rw [← sum_neg_one_pow_choose_mul_pow_eq_factorial_mul_stirlingSecond]
        calc ∑ j ∈ Finset.range (l + 1),
                (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (j : ℝ) ^ r
            ≤ ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (n : ℝ) ^ r := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              have hjn_le : (j : ℝ) ^ r ≤ (n : ℝ) ^ r :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) r
              calc (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (j : ℝ) ^ r
                  ≤ |(-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (j : ℝ) ^ r| := le_abs_self _
                _ = (l.choose j : ℝ) * (j : ℝ) ^ r := by
                    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
                _ ≤ (l.choose j : ℝ) * (n : ℝ) ^ r :=
                    mul_le_mul_of_nonneg_left hjn_le (Nat.cast_nonneg _)
          _ = (∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ)) * (n : ℝ) ^ r :=
              (Finset.sum_mul _ _ _).symm
          _ = (2 : ℝ) ^ l * (n : ℝ) ^ r := by
              have hsum2 : (∑ j ∈ Finset.range (l + 1), l.choose j : ℕ) = 2 ^ l :=
                Nat.sum_range_choose l
              have hsum2_r : (∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ)) = (2 : ℝ) ^ l := by
                exact_mod_cast hsum2
              rw [hsum2_r]
      have hfrac_le :
          (l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) / (n : ℝ) ^ r ≤ (2 : ℝ) ^ l := by
        rw [div_le_iff₀ (by positivity)]
        exact hstl
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hβ_nonneg r),
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), abs_pow,
        mul_comm ((n.choose l : ℝ) * (2 : ℝ) ^ l) (β r)]
      refine mul_le_mul_of_nonneg_left ?_ (hβ_nonneg r)
      have h1 : (n.choose l : ℝ) *
          ((l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) / (n : ℝ) ^ r) ≤
          (n.choose l : ℝ) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg _)
      calc (n.choose l : ℝ) *
              ((l.factorial : ℝ) * (Nat.stirlingSecond r l : ℝ) / (n : ℝ) ^ r) * |y| ^ l
          ≤ (n.choose l : ℝ) * (2 : ℝ) ^ l * |y| ^ l :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg y) l)
        _ ≤ (n.choose l : ℝ) * (2 : ℝ) ^ l * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy_abs) (by positivity)
        _ = (n.choose l : ℝ) * (2 : ℝ) ^ l := mul_one _
    exact Summable.of_norm_bounded (hβ_sum.mul_left ((n.choose l : ℝ) * (2 : ℝ) ^ l)) hbound_r
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum hs_l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [powerBernsteinCoeff, ← tsum_mul_right]
  refine tsum_congr fun r ↦ ?_
  dsimp only [y]
  rw [← pow_mul]
  ring

/-- **Proposition 2 (positivity on $S^\infty$)**: for every
real inner product space $E$ (in particular, every finite-dimensional sphere $S^d$ and every
infinite-dimensional Hilbert sphere $S^\infty$), every integer $\alpha \ge 1$, every $n \ge 1$, and
every power series $g(t) = \sum_{r=0}^{\infty} \beta_r t^r$ on $[-1, 1]$ with $\beta_r \ge 0$ and
$\sum_{r=0}^{\infty} \beta_r < \infty$, the power-Bernstein image $B_{\alpha, n}[g]$ is zonal
positive-definite on the unit sphere of $E$. -/
theorem powerBernsteinOp_isZonalPositiveDefiniteOnSphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} {β : ℕ → ℝ} (hβ_nonneg : ∀ r, 0 ≤ β r) (hβ_sum : Summable β)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g t = ∑' r : ℕ, β r * t ^ r) :
    IsZonalPositiveDefiniteOnSphere (E := E) (powerBernsteinOp α n g) := by
  intro m x
  have hunit : ∀ i : Fin m, ‖(x i : E)‖ = 1 := fun i ↦ mem_sphere_zero_iff_norm.mp (x i).2
  have hinner_mem : ∀ i j : Fin m,
      inner ℝ (x i : E) (x j : E) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i j
    have habs : |inner ℝ (x i : E) (x j : E)| ≤ 1 := by
      calc |inner ℝ (x i : E) (x j : E)|
          = ‖inner ℝ (x i : E) (x j : E)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(x i : E)‖ * ‖(x j : E)‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hunit i, hunit j, mul_one]
    exact abs_le.mp habs
  have hgram1 : (Matrix.of fun i j : Fin m ↦ inner ℝ (x i : E) (x j : E)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext i j
      simp [real_inner_comm]
    · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
      have hnorm_sq : 0 ≤ ‖∑ i : Fin m, w i • (x i : E)‖ ^ 2 := sq_nonneg _
      have hexp : ‖∑ i : Fin m, w i • (x i : E)‖ ^ 2 =
          ∑ i : Fin m, w i * ∑ j : Fin m, inner ℝ (x i : E) (x j : E) * w j := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      rw [← hexp]
      exact hnorm_sq
  have hgram_pow : ∀ k : ℕ,
      (Matrix.of fun i j : Fin m ↦ inner ℝ (x i : E) (x j : E) ^ k).PosSemidef := by
    intro k
    exact hgram1.hadamard_pow k
  have hmat : (Matrix.of fun i j : Fin m ↦
      powerBernsteinOp α n g (inner ℝ (x i : E) (x j : E))) =
      ∑ l ∈ Finset.range (n + 1),
        powerBernsteinCoeff n β l •
          (Matrix.of fun i j : Fin m ↦ inner ℝ (x i : E) (x j : E) ^ (α * l)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact powerBernsteinOp_eq_sum_powerBernsteinCoeff hn hβ_nonneg hβ_sum hg (hinner_mem i j)
  rw [hmat]
  refine Finset.sum_induction _ (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero (fun l _ ↦ ?_)
  exact (hgram_pow (α * l)).smul (powerBernsteinCoeff_nonneg n hβ_nonneg l)

end Papers.arxiv_2608_04836
