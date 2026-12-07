module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Parrochia, "Descartes' Circle
   Theorem, Princess Elizabeth, and Spinors", arXiv:2609.22388 (v2),
   https://arxiv.org/abs/2609.22388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DescartesCircle.Basic

import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic

/-!
# Cayley--Menger Determinants, Multidimensional Extensions, Lorentzian Quadratic Forms, and
Clifford Algebras

This module formalizes the modern higher-dimensional, matrix, and Clifford-algebra extensions of
Descartes' circle theorem surveyed in Sections 3, 4, and 5.1 of Daniel Parrochia's *"Descartes'
Circle Theorem, Princess Elizabeth, and Spinors"* (`arXiv:2609.22388v2`) under standard Lean
axioms:

1. **Cayley--Menger determinant formulation** (Section 3 footnote):
   - `Papers.«arxiv-2609.22388».parrochia_cayleyMenger_descartes`: vanishing of the bordered
     `5 × 5` Cayley--Menger matrix determinant for four mutually externally tangent circles.

2. **Soddy--Gosset $n$-dimensional theorem and Apollonian gasket enumeration** (Section 4):
   - `Papers.«arxiv-2609.22388».parrochia_soddy_gosset`: for $n + 2$ mutually externally tangent
     hyperspheres in Euclidean $n$-space, $\sum_{j} b_j^2 = \frac{1}{n} (\sum_{j} b_j)^2$.
   - `Papers.«arxiv-2609.22388».parrochia_apollonian_gasket_circle_count`: step-by-step Apollonian
     gasket count $5 + \sum_{k=1}^n 2 \cdot 3^k = 3^{n+1} + 2$.

3. **Lagarias--Mallows--Wilks extensions, degenerate configurations, Lorentzian matrix form, and
   Clifford algebras** (Section 5.1):
   - `Papers.«arxiv-2609.22388».parrochia_enclosing_circle_descartes`,
     `Papers.«arxiv-2609.22388».parrochia_one_line_limit_descartes`, and
     `Papers.«arxiv-2609.22388».parrochia_two_parallel_lines_descartes`: internally tangent
     enclosing circle configuration, one straight-line limit ($b_4 = 0$), and two parallel
     straight-line limit ($b_3 = b_4 = 0$).
   - `Papers.«arxiv-2609.22388».parrochia_lagarias_curvature_flip`,
     `Papers.«arxiv-2609.22388».parrochia_lagarias_curvature_vieta`,
     `Papers.«arxiv-2609.22388».parrochia_lagarias_center_flip`, and
     `Papers.«arxiv-2609.22388».parrochia_lagarias_center_vieta`: linear and Vieta flipping laws
     $b_4 + b'_4 = 2(b_1 + b_2 + b_3)$ and $b_4 z_4 + b'_4 z'_4 = 2(b_1 z_1 + b_2 z_2 + b_3 z_3)$.
   - `Papers.«arxiv-2609.22388».parrochia_complex_descartes`: complex center-curvature Descartes
     theorem $\sum_{j=1}^4 (b_j z_j)^2 = \frac{1}{2} (\sum_{j=1}^4 b_j z_j)^2$.
   - `Papers.«arxiv-2609.22388».parrochia_matrix_form_real`,
     `Papers.«arxiv-2609.22388».parrochia_matrix_form_complex`,
     `Papers.«arxiv-2609.22388».parrochia_matrix_form_general`,
     `Papers.«arxiv-2609.22388».parrochia_lorentz_signature`, and
     `Papers.«arxiv-2609.22388».parrochia_matrix_Q2_printed_sign_counterexample`: matrix bilinear
     equations $\mathbf{b}^T \mathbf{Q}_2 \mathbf{b} = 0$,
     $\mathbf{c}^T \mathbf{Q}_2 \mathbf{c} = 0$, $\mathbf{b}^T \mathbf{Q}_n \mathbf{b} = 0$,
     determinant $\det(\mathbf{Q}_2) = -1$, orthonormal eigenbasis, Lorentzian signature $(3, 1)$
     eigenvalues $(1, 1, 1, -1)$ of $\mathbf{Q}_2 = I_4 - \frac{1}{2} \mathbf{1}_4 \mathbf{1}_4^T$,
     and counterexample to the negated $4 \times 4$ matrix printed in Section 5.1.
   - `Papers.«arxiv-2609.22388».parrochia_clifford_isotropic`,
     `Papers.«arxiv-2609.22388».parrochia_clifford_soddy_gosset`,
     `Papers.«arxiv-2609.22388».parrochia_clifford_orthogonal_counterexample`, and
     `Papers.«arxiv-2609.22388».parrochia_clifford_descartes_generators`: Clifford algebra
     isotropy and generator anticommutation analysis.

4. **Concrete intended-domain non-vacuity witnesses**:
   - `Papers.«arxiv-2609.22388».parrochia_descartes_witness`: instantiation of Cayley--Menger,
     complex Descartes, real/complex matrix forms, and Clifford isotropy on
     `EuclideanGeometry.descartesWitnessCircles`.
   - `Papers.«arxiv-2609.22388».parrochia_enclosing_circle_witness`: four-circle enclosing
     configuration with curvatures $(2, 3, 6, -1)$.
   - `Papers.«arxiv-2609.22388».parrochia_one_line_limit_witness`: three-circle real-axis tangent
     limit with curvatures $(1, 1, 4)$.
   - `Papers.«arxiv-2609.22388».parrochia_two_parallel_lines_witness`: two-circle parallel-line
     limit with radius $r = 1$.
   - `Papers.«arxiv-2609.22388».parrochia_soddy_gosset_dim3_witness` and
     `Papers.«arxiv-2609.22388».parrochia_clifford_soddy_gosset_dim3_witness`: five mutually
     externally tangent spheres in `EuclideanSpace ℝ (Fin 3)` with curvatures $(1, 1, 1, 3, 6)$.

## Source correspondence

- `Appolonius.tex` (`arXiv:2609.22388v2`), Section 3 Footnote 5
  (lines 344--349), Section 4 (lines 376--391), and Section 5.1 (lines 411--492, `\label{fig:
  circle11}`).
-/

@[expose] public section

namespace Papers.arxiv_2609_22388

open EuclideanGeometry
open scoped Matrix

/-- Bordered `5 × 5` Cayley--Menger determinant for four mutually externally tangent circles in
the plane equals `-32` times the quartic Descartes radii polynomial and therefore vanishes. -/
theorem parrochia_cayleyMenger_descartes (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    (circleCayleyMengerMatrix (c 0).radius (c 1).radius (c 2).radius (c 3).radius).det = 0 := by
  have hcurv : descartesQuadForm 2 ![(c 0).radius⁻¹, (c 1).radius⁻¹, (c 2).radius⁻¹,
      (c 3).radius⁻¹] = 0 := by
    have hc := (complex_descartes_of_extTangent c hr htan).1
    have hfun : (fun j : Fin 4 ↦ (c j).radius⁻¹) =
        ![(c 0).radius⁻¹, (c 1).radius⁻¹, (c 2).radius⁻¹, (c 3).radius⁻¹] := by
      ext j; fin_cases j <;> rfl
    exact hfun ▸ hc
  rw [det_circleCayleyMengerMatrix,
    (descartesRadiusPoly_eq_curvatures (hr 0).ne' (hr 1).ne' (hr 2).ne' (hr 3).ne').mpr hcurv,
    mul_zero]

/-- **Soddy--Gosset $n$-Dimensional Hypersphere Theorem**: for any $n \ge 1$ and $n + 2$
mutually externally tangent spheres in $\mathbb{R}^n$ with positive radii, their curvatures
$b_j = r_j^{-1}$ satisfy $\sum_{j=0}^{n+1} b_j^2 = \frac{1}{n} (\sum_{j=0}^{n+1} b_j)^2$. -/
theorem parrochia_soddy_gosset {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 2) → Sphere (EuclideanSpace ℝ (Fin n)))
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    ∑ j : Fin (n + 2), ((c j).radius⁻¹) ^ 2 =
      (1 / (n : ℝ)) * (∑ j : Fin (n + 2), (c j).radius⁻¹) ^ 2 := by
  have hsg := (soddy_gosset_of_extTangent n hn c hr htan).1
  rw [descartesQuadForm_def] at hsg
  exact sub_eq_zero.mp hsg

/-- **Lagarias Curvature-Flipping Relation**: if `(b₁, b₂, b₃, b₄)` and `(b₁, b₂, b₃, b₄')` are
two distinct Descartes curvature tuples sharing the first three curvatures, then
`b₄ + b₄' = 2 * (b₁ + b₂ + b₃)`. -/
theorem parrochia_lagarias_curvature_flip {b₁ b₂ b₃ b₄ b₄' : ℝ}
    (h4 : (b₁ + b₂ + b₃ + b₄) ^ 2 = 2 * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2))
    (h4' : (b₁ + b₂ + b₃ + b₄') ^ 2 = 2 * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄' ^ 2))
    (hne : b₄ ≠ b₄') :
    b₄ + b₄' = 2 * (b₁ + b₂ + b₃) := by
  have hlin : (b₄ + b₄' - 2 * (b₁ + b₂ + b₃)) * (b₄ - b₄') = 0 := by
    linear_combination h4' - h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hne))

/-- **Lagarias Vieta Curvature-Flipping Identity**: for any Descartes quadruple `(b₀, b₁, b₂, b₃)`
and its flipped curvature `b'₃ = 2 * (b₀ + b₁ + b₂) - b₃`, we have
`descartesQuadForm 2 ![b₀, b₁, b₂, b'₃] = descartesQuadForm 2 ![b₀, b₁, b₂, b₃]` and
`b₃ * b'₃ = b₀^2 + b₁^2 + b₂^2 - 2 * b₀ * b₁ - 2 * b₀ * b₂ - 2 * b₁ * b₂`. -/
theorem parrochia_lagarias_curvature_vieta {b₀ b₁ b₂ b₃ : ℝ}
    (hb : descartesQuadForm 2 ![b₀, b₁, b₂, b₃] = 0) :
    let b'₃ : ℝ := 2 * (b₀ + b₁ + b₂) - b₃
    descartesQuadForm 2 ![b₀, b₁, b₂, b'₃] = 0 ∧
      b₃ * b'₃ = b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 - 2 * b₀ * b₁ - 2 * b₀ * b₂ - 2 * b₁ * b₂ :=
  ⟨(vieta_curvature_flip b₀ b₁ b₂ b₃).trans hb, vieta_curvature_flip_mul hb⟩

/-- **Lagarias Complex Center-Curvature Flipping Relation**: if two distinct Descartes tangent
solutions `b₄ * z₄` and `b₄' * z₄'` share the first three tangent circles, then
`b₄ * z₄ + b₄' * z₄' = 2 * (b₁ * z₁ + b₂ * z₂ + b₃ * z₃)`. -/
theorem parrochia_lagarias_center_flip {b₁ b₂ b₃ b₄ b₄' : ℂ} {z₁ z₂ z₃ z₄ z₄' : ℂ}
    (h4 : (b₁ * z₁ + b₂ * z₂ + b₃ * z₃ + b₄ * z₄) ^ 2 =
      2 * ((b₁ * z₁) ^ 2 + (b₂ * z₂) ^ 2 + (b₃ * z₃) ^ 2 + (b₄ * z₄) ^ 2))
    (h4' : (b₁ * z₁ + b₂ * z₂ + b₃ * z₃ + b₄' * z₄') ^ 2 =
      2 * ((b₁ * z₁) ^ 2 + (b₂ * z₂) ^ 2 + (b₃ * z₃) ^ 2 + (b₄' * z₄') ^ 2))
    (hne : b₄ * z₄ ≠ b₄' * z₄') :
    b₄ * z₄ + b₄' * z₄' = 2 * (b₁ * z₁ + b₂ * z₂ + b₃ * z₃) := by
  have hlin : (b₄ * z₄ + b₄' * z₄' - 2 * (b₁ * z₁ + b₂ * z₂ + b₃ * z₃)) *
      (b₄ * z₄ - b₄' * z₄') = 0 := by
    linear_combination h4' - h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hne))

/-- **Lagarias Complex Center-Curvature Vieta Flip**: for any complex Descartes quadruple
`(c₀, c₁, c₂, c₃)` satisfying `descartesComplexQuadForm ![c₀, c₁, c₂, c₃] = 0`, the flipped
fourth curvature-weighted center `c'₃ = 2 * (c₀ + c₁ + c₂) - c₃` also satisfies
`descartesComplexQuadForm ![c₀, c₁, c₂, c'₃] = 0`. -/
theorem parrochia_lagarias_center_vieta {c₀ c₁ c₂ c₃ : ℂ}
    (hc : descartesComplexQuadForm ![c₀, c₁, c₂, c₃] = 0) :
    descartesComplexQuadForm ![c₀, c₁, c₂, 2 * (c₀ + c₁ + c₂) - c₃] = 0 :=
  (vieta_complex_center_flip c₀ c₁ c₂ c₃).trans hc

/-- **Lagarias Complex Descartes Theorem**: for any four mutually externally tangent circles in
`ℂ` with positive radii, their curvature-weighted centers `w_j = (c_j.radius)⁻¹ * c_j.center`
satisfy `∑ w_j ^ 2 = (1 / 2) * (∑ w_j) ^ 2`. -/
theorem parrochia_complex_descartes (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    ∑ j : Fin 4, (((c j).radius⁻¹ : ℂ) * (c j).center) ^ 2 =
      (1 / 2 : ℂ) * (∑ j : Fin 4, ((c j).radius⁻¹ : ℂ) * (c j).center) ^ 2 := by
  have hc := (complex_descartes_of_extTangent c hr htan).2.1
  rw [descartesComplexQuadForm_def] at hc
  exact sub_eq_zero.mp hc

/-- Real matrix bilinear form `dotProduct b (Matrix.mulVec (descartesMatrix 2) b) = 0` for
Parrochia's symmetric matrix `Q₂ = I₄ - (1 / 2) * 1 1^T`. -/
theorem parrochia_matrix_form_real (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    let b : Fin 4 → ℝ := fun j ↦ (c j).radius⁻¹
    dotProduct b (Matrix.mulVec (descartesMatrix 2) b) = 0 := by
  intro b
  rw [dotProduct_descartesMatrix_mulVec 2 b]
  exact (complex_descartes_of_extTangent c hr htan).1

/-- Complex matrix bilinear form `dotProduct w (Matrix.mulVec ((descartesMatrix 2).map
Complex.ofReal) w) = 0` for the curvature-weighted centers `w_j = b_j * z_j`. -/
theorem parrochia_matrix_form_complex (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    let w : Fin 4 → ℂ := fun j ↦ ((c j).radius⁻¹ : ℂ) * (c j).center
    dotProduct w (Matrix.mulVec ((descartesMatrix 2).map Complex.ofReal) w) = 0 := by
  intro w
  have hcomp := parrochia_complex_descartes c hr htan
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hcomp
  change ∑ i : Fin 4, w i * ∑ j : Fin 4, ((descartesMatrix 2 i j : ℝ) : ℂ) * w j = 0
  simp only [Fin.sum_univ_four, descartesMatrix_apply, Fin.isValue]
  norm_num
  linear_combination hcomp

/-- General $n$-dimensional matrix bilinear form `dotProduct b (Matrix.mulVec (descartesMatrix n)
b) = 0` ($\mathbf{b}^T \mathbf{Q}_n \mathbf{b} = 0$) for any $n \ge 1$ and $n + 2$ mutually
externally tangent spheres in `EuclideanSpace ℝ (Fin n)`. -/
theorem parrochia_matrix_form_general {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 2) → Sphere (EuclideanSpace ℝ (Fin n)))
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    let b : Fin (n + 2) → ℝ := fun j ↦ (c j).radius⁻¹
    dotProduct b (Matrix.mulVec (descartesMatrix n) b) = 0 := by
  intro b
  rw [dotProduct_descartesMatrix_mulVec n b]
  exact (soddy_gosset_of_extTangent n hn c hr htan).1

/-- Lorentzian signature `(3, 1)` of Parrochia's `4 × 4` matrix `Q₂`: `det Q₂ = -1`, the
Walsh--Hadamard eigenbasis `lorentzEigenbasis` is orthonormal, `Q₂` evaluates to
`(+1, +1, +1, -1)` on `lorentzEigenvec₀..₃`, and `lorentzEigenvec₀..₃` are exact eigenvectors
with eigenvalues `+1, +1, +1, -1`. -/
theorem parrochia_lorentz_signature :
    (descartesMatrix 2).det = -1 ∧
      (∀ i j : Fin 4, lorentzEigenbasis i ⬝ᵥ lorentzEigenbasis j = if i = j then 1 else 0) ∧
      (descartesQuadForm 2 lorentzEigenvec₀ = 1 ∧
        descartesQuadForm 2 lorentzEigenvec₁ = 1 ∧
        descartesQuadForm 2 lorentzEigenvec₂ = 1 ∧
        descartesQuadForm 2 lorentzEigenvec₃ = -1) ∧
      (descartesMatrix 2 *ᵥ lorentzEigenvec₀ = lorentzEigenvec₀ ∧
        descartesMatrix 2 *ᵥ lorentzEigenvec₁ = lorentzEigenvec₁ ∧
        descartesMatrix 2 *ᵥ lorentzEigenvec₂ = lorentzEigenvec₂ ∧
        descartesMatrix 2 *ᵥ lorentzEigenvec₃ = -lorentzEigenvec₃) :=
  ⟨det_descartesMatrix_two, lorentzEigenbasis_orthonormal, descartesQuadForm_two_eigenbasis,
    descartesMatrix_two_mulVec_eigenvec₀, descartesMatrix_two_mulVec_eigenvec₁,
    descartesMatrix_two_mulVec_eigenvec₂, descartesMatrix_two_mulVec_eigenvec₃⟩

/-- Counterexample showing that the `4 × 4` symmetric matrix `Q₂_printed` with `-1 / 2` on the
diagonal and `1 / 2` off the diagonal (`(1 / 2 : ℝ) • Matrix.of ![![-1, 1, 1, 1], ![1, -1, 1, 1],
![1, 1, -1, 1], ![1, 1, 1, -1]]`) equals `-descartesMatrix 2` rather than `descartesMatrix 2`,
and evaluates to `-1 ≠ 1` on `lorentzEigenvec₀`. -/
theorem parrochia_matrix_Q2_printed_sign_counterexample :
    let Q₂_printed : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 2 : ℝ) • Matrix.of ![![-1, 1, 1, 1], ![1, -1, 1, 1], ![1, 1, -1, 1], ![1, 1, 1, -1]]
    Q₂_printed = -descartesMatrix 2 ∧
      Q₂_printed ≠ descartesMatrix 2 ∧
      Q₂_printed *ᵥ lorentzEigenvec₀ = -lorentzEigenvec₀ ∧
      lorentzEigenvec₀ ⬝ᵥ (Q₂_printed *ᵥ lorentzEigenvec₀) = -1 ∧
      lorentzEigenvec₀ ⬝ᵥ (descartesMatrix 2 *ᵥ lorentzEigenvec₀) = 1 := by
  intro Q₂_printed
  have hneg : Q₂_printed = -descartesMatrix 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂_printed, descartesMatrix_apply] <;> norm_num
  have hne : Q₂_printed ≠ descartesMatrix 2 := fun h ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h
    simp [Q₂_printed, descartesMatrix_apply] at h00; norm_num at h00
  have hmv : Q₂_printed *ᵥ lorentzEigenvec₀ = -lorentzEigenvec₀ := by
    rw [hneg, Matrix.neg_mulVec, descartesMatrix_two_mulVec_eigenvec₀]
  have hpos : lorentzEigenvec₀ ⬝ᵥ (descartesMatrix 2 *ᵥ lorentzEigenvec₀) = 1 := by
    rw [dotProduct_descartesMatrix_mulVec, descartesQuadForm_two_eigenbasis.1]
  refine ⟨hneg, hne, hmv, ?_, hpos⟩
  rw [hneg, Matrix.neg_mulVec, dotProduct_neg, hpos]

/-- Clifford algebra isotropy realization of Descartes' curvature identity. -/
theorem parrochia_clifford_isotropic (b : Fin 4 → ℝ)
    (hcurv : (b 0 + b 1 + b 2 + b 3) ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2)) :
    CliffordAlgebra.ι (descartesQuadraticMap 2) b *
      CliffordAlgebra.ι (descartesQuadraticMap 2) b = 0 := by
  refine clifford_descartes_isotropic 2 b ?_
  rw [descartesQuadForm_def, Fin.sum_univ_four, Fin.sum_univ_four]
  linear_combination -1 / 2 * hcurv

/-- Clifford algebra isotropy for any `n + 2` mutually externally tangent spheres in `ℝ^n`. -/
theorem parrochia_clifford_soddy_gosset {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 2) → Sphere (EuclideanSpace ℝ (Fin n)))
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    CliffordAlgebra.ι (descartesQuadraticMap n) (fun j ↦ (c j).radius⁻¹) *
      CliffordAlgebra.ι (descartesQuadraticMap n) (fun j ↦ (c j).radius⁻¹) = 0 :=
  clifford_soddy_gosset_isotropic n hn c hr htan

/-- **Internally Tangent Enclosing Circle Configuration**: for three mutually externally tangent
circles `c 0, c 1, c 2` internally tangent to an enclosing fourth circle `c 3` with signed
curvatures `b = ![r₀⁻¹, r₁⁻¹, r₂⁻¹, -r₃⁻¹]`, both the real curvature identity and the complex
center-curvature identity hold. -/
theorem parrochia_enclosing_circle_descartes (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (hext : ∀ j k : Fin 3, j ≠ k → (c j.castSucc).IsExtTangent (c k.castSucc))
    (hint : ∀ j : Fin 3, (c j.castSucc).IsIntTangent (c 3)) :
    let b : Fin 4 → ℝ := fun j ↦ if j = 3 then -(c 3).radius⁻¹ else (c j).radius⁻¹
    (b 0 + b 1 + b 2 + b 3) ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) ∧
      ∑ j : Fin 4, ((b j : ℂ) * (c j).center) ^ 2 =
        (1 / 2 : ℂ) * (∑ j : Fin 4, (b j : ℂ) * (c j).center) ^ 2 := by
  intro b
  have h := complex_descartes_of_intTangent c hr hext hint
  dsimp only at h
  have hr_eq : descartesQuadForm 2 b = 0 := h.1
  have hc_eq : descartesComplexQuadForm (fun j ↦ (b j : ℂ) * (c j).center) = 0 := h.2
  rw [descartesQuadForm_def, Fin.sum_univ_four, Fin.sum_univ_four] at hr_eq
  rw [descartesComplexQuadForm_def] at hc_eq
  exact ⟨by linear_combination -2 * hr_eq, sub_eq_zero.mp hc_eq⟩

/-- **Degenerate One-Line Limit**: three mutually externally tangent circles `c 0, c 1, c 2` in
the upper half-plane tangent to the real axis (`(c j).center.im = (c j).radius`) satisfy the
degenerate Descartes equation `b₀^2 + b₁^2 + b₂^2 = 2*(b₀*b₁ + b₁*b₂ + b₂*b₀)`, the complex
center-normal equation with limiting fourth vector `-Complex.I`, and (when `c 2` is nestled between
`c 0` and `c 1` along the real axis) `√b₂ = √b₀ + √b₁`. -/
theorem parrochia_one_line_limit_descartes (c : Fin 3 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (hline : ∀ j, (c j).center.im = (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    let b : Fin 3 → ℝ := fun j ↦ (c j).radius⁻¹
    (b 0 + b 1 + b 2) ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) ∧
      ((b 0 : ℂ) * (c 0).center) ^ 2 + ((b 1 : ℂ) * (c 1).center) ^ 2 +
          ((b 2 : ℂ) * (c 2).center) ^ 2 + (-Complex.I) ^ 2 =
        (1 / 2 : ℂ) *
          ((b 0 : ℂ) * (c 0).center + (b 1 : ℂ) * (c 1).center +
            (b 2 : ℂ) * (c 2).center + (-Complex.I)) ^ 2 ∧
      ((c 0).center.re ≤ (c 2).center.re → (c 2).center.re ≤ (c 1).center.re →
        Real.sqrt (b 2) = Real.sqrt (b 0) + Real.sqrt (b 1)) := by
  intro b
  have hdx : ∀ j k : Fin 3, j ≠ k →
      ((c j).center.re - (c k).center.re) ^ 2 = 4 * (c j).radius * (c k).radius := by
    intro j k hjk
    have hd : dist (c j).center (c k).center = (c j).radius + (c k).radius :=
      (htan j k hjk).dist_center
    have hsq : ((c j).center.re - (c k).center.re) ^ 2 +
        ((c j).center.im - (c k).center.im) ^ 2 = ((c j).radius + (c k).radius) ^ 2 := by
      have hnorm : ‖(c j).center - (c k).center‖ ^ 2 = ((c j).radius + (c k).radius) ^ 2 := by
        rw [← Complex.dist_eq, hd]
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hnorm
      linarith
    rw [hline j, hline k] at hsq
    linarith
  have h01 := hdx 0 1 (by decide)
  have h02 := hdx 0 2 (by decide)
  have h12 := hdx 1 2 (by decide)
  set x2 : ℝ := (c 2).center.re
  set d0 : ℝ := (c 0).center.re - x2
  set d1 : ℝ := (c 1).center.re - x2
  have hd0_sq : d0 ^ 2 = 4 * (c 0).radius * (c 2).radius := h02
  have hd1_sq : d1 ^ 2 = 4 * (c 1).radius * (c 2).radius := h12
  have hd01_sq : (d0 - d1) ^ 2 = 4 * (c 0).radius * (c 1).radius := by
    have hsub : d0 - d1 = (c 0).center.re - (c 1).center.re := by dsimp only [d0, d1]; ring
    rw [hsub, h01]
  have hr0 := (hr 0).ne'
  have hr1 := (hr 1).ne'
  have hr2 := (hr 2).ne'
  have hpoly : ((b 0 + b 1 + b 2) ^ 2 - 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) *
      ((c 0).radius * (c 1).radius * (c 2).radius) ^ 2 = 0 := by
    have hvan : (d0 ^ 2 + d1 ^ 2 - (d0 - d1) ^ 2) ^ 2 - 4 * d0 ^ 2 * d1 ^ 2 = 0 := by ring
    rw [hd0_sq, hd1_sq, hd01_sq] at hvan
    dsimp only [b]
    field_simp [hr0, hr1, hr2]
    linear_combination -(1 / 16 : ℝ) * hvan
  have hprod_ne : ((c 0).radius * (c 1).radius * (c 2).radius) ^ 2 ≠ 0 := by
    have h0p := hr 0; have h1p := hr 1; have h2p := hr 2; positivity
  have hreal : (b 0 + b 1 + b 2) ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hprod_ne)
  refine ⟨hreal, ?_, ?_⟩
  · set S_re : ℝ := b 0 * (c 0).center.re + b 1 * (c 1).center.re + b 2 * (c 2).center.re
    set Q_re : ℝ :=
      (b 0 * (c 0).center.re) ^ 2 + (b 1 * (c 1).center.re) ^ 2 + (b 2 * (c 2).center.re) ^ 2
    set linCoeff : ℝ :=
      2 * (b 0 * d0 * (b 0 - b 1 - b 2) + b 1 * d1 * (b 1 - b 0 - b 2))
    have hlin_sq : linCoeff ^ 2 = 0 := by
      have hid : linCoeff ^ 2 =
          4 * (b 0 ^ 2 * (b 0 - b 1 - b 2) ^ 2 * d0 ^ 2 +
            b 1 ^ 2 * (b 1 - b 0 - b 2) ^ 2 * d1 ^ 2 +
            b 0 * b 1 * (b 0 - b 1 - b 2) * (b 1 - b 0 - b 2) *
              (d0 ^ 2 + d1 ^ 2 - (d0 - d1) ^ 2)) := by
        dsimp only [linCoeff]; ring
      rw [hid, hd0_sq, hd1_sq, hd01_sq]
      have hfac : 4 * (b 0 ^ 2 * (b 0 - b 1 - b 2) ^ 2 * (4 * (c 0).radius * (c 2).radius) +
          b 1 ^ 2 * (b 1 - b 0 - b 2) ^ 2 * (4 * (c 1).radius * (c 2).radius) +
          b 0 * b 1 * (b 0 - b 1 - b 2) * (b 1 - b 0 - b 2) *
            (4 * (c 0).radius * (c 2).radius + 4 * (c 1).radius * (c 2).radius -
              4 * (c 0).radius * (c 1).radius)) =
          16 * ((b 0 + b 1 + b 2) ^ 2 - 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) := by
        dsimp only [b]
        field_simp [hr0, hr1, hr2]
        ring
      rw [hfac, hreal, sub_self, mul_zero]
    have hlin : linCoeff = 0 := sq_eq_zero_iff.mp hlin_sq
    have hconst : b 0 ^ 2 * d0 ^ 2 + b 1 ^ 2 * d1 ^ 2 -
        b 0 * b 1 * (d0 ^ 2 + d1 ^ 2 - (d0 - d1) ^ 2) - 4 = 0 := by
      rw [hd0_sq, hd1_sq, hd01_sq]
      dsimp only [b]
      field_simp [hr0, hr1, hr2]
      ring
    have hx0 : (c 0).center.re = x2 + d0 := by dsimp only [x2, d0]; ring
    have hx1 : (c 1).center.re = x2 + d1 := by dsimp only [x2, d1]; ring
    have hquad_re : 2 * Q_re - S_re ^ 2 - 4 = 0 := by
      have hdecomp : 2 * Q_re - S_re ^ 2 - 4 =
          x2 ^ 2 * (2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) - (b 0 + b 1 + b 2) ^ 2) +
          x2 * linCoeff +
          (b 0 ^ 2 * d0 ^ 2 + b 1 ^ 2 * d1 ^ 2 -
            b 0 * b 1 * (d0 ^ 2 + d1 ^ 2 - (d0 - d1) ^ 2) - 4) := by
        dsimp only [Q_re, S_re, linCoeff]
        rw [hx0, hx1]
        ring
      rw [hdecomp, hreal, sub_self, mul_zero, hlin, mul_zero, hconst]
      norm_num
    have him_eq : ∀ j : Fin 3, (b j : ℂ) * (c j).center =
        ((b j * (c j).center.re : ℝ) : ℂ) + Complex.I := fun j ↦ by
      apply Complex.ext
      · simp
      · simp [b, hline j, (hr j).ne']
    rw [him_eq 0, him_eq 1, him_eq 2]
    apply Complex.ext
    · norm_num [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      linear_combination (1 / 2 : ℝ) * hquad_re
    · norm_num [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
  · intro h02_le h21_le
    have hr0p := hr 0; have hr1p := hr 1; have hr2p := hr 2
    have hd01 : (c 1).center.re - (c 0).center.re = 2 * Real.sqrt ((c 0).radius * (c 1).radius) :=
      (sq_eq_sq₀ (by linarith) (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linear_combination h01)
    have hd02 : (c 2).center.re - (c 0).center.re = 2 * Real.sqrt ((c 0).radius * (c 2).radius) :=
      (sq_eq_sq₀ (by linarith) (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linear_combination h02)
    have hd21 : (c 1).center.re - (c 2).center.re = 2 * Real.sqrt ((c 1).radius * (c 2).radius) :=
      (sq_eq_sq₀ (by linarith) (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linear_combination h12)
    have hrad_sum : Real.sqrt ((c 0).radius * (c 1).radius) =
        Real.sqrt ((c 0).radius * (c 2).radius) + Real.sqrt ((c 1).radius * (c 2).radius) := by
      linarith
    have s0 : Real.sqrt (c 0).radius ≠ 0 := (Real.sqrt_pos.mpr hr0p).ne'
    have s1 : Real.sqrt (c 1).radius ≠ 0 := (Real.sqrt_pos.mpr hr1p).ne'
    have s2 : Real.sqrt (c 2).radius ≠ 0 := (Real.sqrt_pos.mpr hr2p).ne'
    dsimp only [b]
    rw [Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_inv]
    rw [Real.sqrt_mul hr0p.le, Real.sqrt_mul hr0p.le, Real.sqrt_mul hr1p.le] at hrad_sum
    field_simp [s0, s1, s2]
    linear_combination hrad_sum

/-- **Degenerate Two-Parallel-Lines Limit**: two externally tangent circles `c 0, c 1` of equal
radius `r > 0` resting between two parallel horizontal lines (`Im z = 0` and `Im z = 2 * r`, so
`c 0.center.im = r`, `c 1.center.im = r`) satisfy both the real degenerate Descartes equation
`descartesQuadForm 2 ![r⁻¹, r⁻¹, 0, 0] = 0` and the complex center-normal equation with limiting
vectors `-Complex.I` and `Complex.I`. -/
theorem parrochia_two_parallel_lines_descartes (c : Fin 2 → Sphere ℂ) (r : ℝ) (hr : 0 < r)
    (hr0 : (c 0).radius = r) (hr1 : (c 1).radius = r)
    (him0 : (c 0).center.im = r) (him1 : (c 1).center.im = r)
    (htan : (c 0).IsExtTangent (c 1)) :
    let b : ℝ := r⁻¹
    descartesQuadForm 2 ![b, b, 0, 0] = 0 ∧
      ((b : ℂ) * (c 0).center) ^ 2 + ((b : ℂ) * (c 1).center) ^ 2 +
          (-Complex.I) ^ 2 + Complex.I ^ 2 =
        (1 / 2 : ℂ) *
          ((b : ℂ) * (c 0).center + (b : ℂ) * (c 1).center + (-Complex.I) + Complex.I) ^ 2 := by
  intro b
  refine ⟨by rw [descartesQuadForm_def, Fin.sum_univ_four, Fin.sum_univ_four]; simp; ring, ?_⟩
  have hd : dist (c 0).center (c 1).center = r + r := by
    have h := htan.dist_center; rwa [hr0, hr1] at h
  have hdx : ((c 0).center.re - (c 1).center.re) ^ 2 = 4 * r ^ 2 := by
    have hsq : ((c 0).center.re - (c 1).center.re) ^ 2 +
        ((c 0).center.im - (c 1).center.im) ^ 2 = (r + r) ^ 2 := by
      have hnorm : ‖(c 0).center - (c 1).center‖ ^ 2 = (r + r) ^ 2 := by
        rw [← Complex.dist_eq, hd]
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hnorm
      linarith
    rw [him0, him1] at hsq; linarith
  have hz0 : (b : ℂ) * (c 0).center = ((b * (c 0).center.re : ℝ) : ℂ) + Complex.I := by
    apply Complex.ext <;> simp [b, him0, hr.ne']
  have hz1 : (b : ℂ) * (c 1).center = ((b * (c 1).center.re : ℝ) : ℂ) + Complex.I := by
    apply Complex.ext <;> simp [b, him1, hr.ne']
  rw [hz0, hz1]
  have hre_sq : (b * (c 0).center.re - b * (c 1).center.re) ^ 2 = 4 := by
    dsimp only [b]; field_simp [hr.ne']; rw [hdx]; ring
  apply Complex.ext
  · norm_num [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    linear_combination (1 / 2 : ℝ) * hre_sq
  · norm_num [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring

/-- **Apollonian Gasket Circle Enumeration**: starting from `5` initial circles (three mutually
tangent circles together with their two Soddy tangent circles) and adding `2 * 3 ^ k` circles at
each generation `k = 1, ..., n`, the total number of circles after `n` steps is
`5 + ∑ k ∈ Finset.Icc 1 n, 2 * 3 ^ k = 3 ^ (n + 1) + 2`. -/
theorem parrochia_apollonian_gasket_circle_count (n : ℕ) :
    5 + ∑ k ∈ Finset.Icc 1 n, 2 * 3 ^ k = 3 ^ (n + 1) + 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ih]; ring

private lemma clifford_sum_single {Q : QuadraticMap ℝ (Fin 4 → ℝ) ℝ} (k : Fin 4 → ℝ) :
    (∑ i : Fin 4, k i • CliffordAlgebra.ι Q (Pi.single i 1)) = CliffordAlgebra.ι Q k := by
  simp_rw [← map_smul, ← map_sum]
  congr 1; ext i
  change (∑ x : Fin 4, k x • Pi.single x (1 : ℝ)) i = k i
  rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp

/-- Counterexample showing that in a Euclidean Clifford algebra whose generators `e₀, e₁, e₂, e₃`
satisfy `e_i^2 = 2` and `e_i * e_j + e_j * e_i = 0` for `i ≠ j`, the element `K = ∑ i, k_i • e_i`
satisfies `K^2 = 2 * ∑ i, k_i^2`, which is nonzero for every nonzero Descartes curvature tuple
such as `![1, 1 / 3, 1 / 12, 1 / 12]`. -/
theorem parrochia_clifford_orthogonal_counterexample :
    let Q : QuadraticMap ℝ (Fin 4 → ℝ) ℝ :=
      (Matrix.toBilin' ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))).toQuadraticMap
    let e : Fin 4 → CliffordAlgebra Q := fun i ↦ CliffordAlgebra.ι Q (Pi.single i 1)
    let k : Fin 4 → ℝ := ![1, 1 / 3, 1 / 12, 1 / 12]
    let K : CliffordAlgebra Q := ∑ i : Fin 4, k i • e i
    (∀ i, e i * e i = algebraMap ℝ (CliffordAlgebra Q) 2) ∧
      (∀ i j, i ≠ j → e i * e j + e j * e i = 0) ∧
      (k 0 + k 1 + k 2 + k 3) ^ 2 = 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) ∧
      K * K ≠ 0 := by
  intro Q e k K
  have hQ_apply : ∀ v : Fin 4 → ℝ, Q v = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := fun v ↦ by
    simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply', dotProduct,
      Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four, Fin.isValue]; norm_num; ring
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, by dsimp only [k]; norm_num, ?_⟩
  · rw [CliffordAlgebra.ι_sq_scalar, hQ_apply]; fin_cases i <;> simp
  · rw [CliffordAlgebra.ι_mul_ι_add_swap]
    change algebraMap ℝ (CliffordAlgebra Q)
        (Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1)) = 0
    rw [← map_zero (algebraMap ℝ (CliffordAlgebra Q))]; congr 1
    rw [hQ_apply, hQ_apply, hQ_apply]
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  · have hK_eq : K = CliffordAlgebra.ι Q k := clifford_sum_single k
    rw [hK_eq, CliffordAlgebra.ι_sq_scalar, hQ_apply]
    have hval : 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) = 9 / 4 := by dsimp only [k]; norm_num
    rw [hval]; intro hzero
    have hunit : algebraMap ℝ (CliffordAlgebra Q) (4 / 9 : ℝ) *
        algebraMap ℝ (CliffordAlgebra Q) (9 / 4 : ℝ) = 1 := by rw [← map_mul]; norm_num
    rw [hzero, mul_zero] at hunit
    exact zero_ne_one hunit

/-- Repaired Clifford algebra generator realization of Descartes' curvature quadratic form: in
`CliffordAlgebra (2 • descartesQuadraticMap 2)`, the generators `e_i = ι(Pi.single i 1)` satisfy
`e_i^2 = 1` and `e_i * e_j + e_j * e_i = -2` for `i ≠ j`, and `(∑ i, k_i • e_i)^2 = 0` whenever
`(k₀ + k₁ + k₂ + k₃)^2 = 2 * (k₀^2 + k₁^2 + k₂^2 + k₃^2)`. -/
theorem parrochia_clifford_descartes_generators :
    let Q : QuadraticMap ℝ (Fin 4 → ℝ) ℝ := (2 : ℝ) • descartesQuadraticMap 2
    let e : Fin 4 → CliffordAlgebra Q := fun i ↦ CliffordAlgebra.ι Q (Pi.single i 1)
    (∀ i, e i * e i = 1) ∧
      (∀ i j, i ≠ j → e i * e j + e j * e i = algebraMap ℝ (CliffordAlgebra Q) (-2)) ∧
      (∀ k : Fin 4 → ℝ,
        (k 0 + k 1 + k 2 + k 3) ^ 2 = 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) →
        (∑ i : Fin 4, k i • e i) * (∑ i : Fin 4, k i • e i) = 0) := by
  intro Q e
  have hQ_apply : ∀ v : Fin 4 → ℝ,
      Q v = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2 := fun v ↦ by
    simp only [Q, smul_apply, smul_eq_mul, descartesQuadraticMap_apply, descartesQuadForm_def]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; ring
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun k hk ↦ ?_⟩
  · rw [CliffordAlgebra.ι_sq_scalar, hQ_apply, ← map_one (algebraMap ℝ (CliffordAlgebra Q))]
    congr 1; fin_cases i <;> simp <;> norm_num
  · rw [CliffordAlgebra.ι_mul_ι_add_swap]
    change algebraMap ℝ (CliffordAlgebra Q)
        (Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1)) =
      algebraMap ℝ (CliffordAlgebra Q) (-2)
    congr 1; rw [hQ_apply, hQ_apply, hQ_apply]
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  · have hK_eq : ∑ i : Fin 4, k i • e i = CliffordAlgebra.ι Q k := clifford_sum_single k
    rw [hK_eq, CliffordAlgebra.ι_sq_scalar, hQ_apply]
    have hzero : 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) -
        (k 0 + k 1 + k 2 + k 3) ^ 2 = 0 := by linarith
    rw [hzero, map_zero]

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

private lemma complex_dist_eq_of_sq {w z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 = r ^ 2) :
    dist w z = r := by
  rw [Complex.dist_eq]
  have hnorm_sq : ‖w - z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hnorm_sq

private lemma complex_isExtTangent_of_sq {c₁ c₂ : Sphere ℂ}
    (hr₁ : 0 ≤ c₁.radius) (hr₂ : 0 ≤ c₂.radius)
    (hsq : (c₁.center.re - c₂.center.re) ^ 2 + (c₁.center.im - c₂.center.im) ^ 2 =
      (c₁.radius + c₂.radius) ^ 2) :
    c₁.IsExtTangent c₂ :=
  Sphere.isExtTangent_iff_dist_center.mpr
    ⟨complex_dist_eq_of_sq (add_nonneg hr₁ hr₂) hsq, hr₁, hr₂⟩

private lemma complex_isIntTangent_of_sq {c₁ c₂ : Sphere ℂ}
    (hr₁ : 0 ≤ c₁.radius) (hr₂ : 0 ≤ c₂.radius) (hle : c₁.radius ≤ c₂.radius)
    (hsq : (c₁.center.re - c₂.center.re) ^ 2 + (c₁.center.im - c₂.center.im) ^ 2 =
      (c₂.radius - c₁.radius) ^ 2) :
    c₁.IsIntTangent c₂ :=
  Sphere.isIntTangent_iff_dist_center.mpr
    ⟨complex_dist_eq_of_sq (sub_nonneg.mpr hle) hsq, hr₁, hr₂⟩

private lemma euclid3_isExtTangent_of_sq {c₁ c₂ : Sphere (EuclideanSpace ℝ (Fin 3))}
    (hr₁ : 0 ≤ c₁.radius) (hr₂ : 0 ≤ c₂.radius)
    (hsq : (c₁.center 0 - c₂.center 0) ^ 2 + (c₁.center 1 - c₂.center 1) ^ 2 +
      (c₁.center 2 - c₂.center 2) ^ 2 = (c₁.radius + c₂.radius) ^ 2) :
    c₁.IsExtTangent c₂ := by
  rw [Sphere.isExtTangent_iff_dist_center]
  refine ⟨?_, hr₁, hr₂⟩
  have hnorm_sq : dist c₁.center c₂.center ^ 2 = (c₁.radius + c₂.radius) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_three, PiLp.sub_apply]; linarith
  exact (sq_eq_sq₀ dist_nonneg (add_nonneg hr₁ hr₂)).mp hnorm_sq

/-- Concrete intended-domain witness on `EuclideanGeometry.descartesWitnessCircles` (radii
`(3, 12, 12, 1)`, curvatures `(1 / 3, 1 / 12, 1 / 12, 1)`) instantiating
`parrochia_cayleyMenger_descartes`, `parrochia_complex_descartes`, `parrochia_matrix_form_real`,
`parrochia_matrix_form_complex`, and `parrochia_clifford_isotropic`. -/
theorem parrochia_descartes_witness :
    let c := descartesWitnessCircles
    let b : Fin 4 → ℝ := fun j ↦ (c j).radius⁻¹
    let w : Fin 4 → ℂ := fun j ↦ ((c j).radius⁻¹ : ℂ) * (c j).center
    (∀ j, 0 < (c j).radius) ∧
      (∀ j k, j ≠ k → (c j).IsExtTangent (c k)) ∧
      (circleCayleyMengerMatrix (c 0).radius (c 1).radius (c 2).radius (c 3).radius).det = 0 ∧
      ∑ j : Fin 4, w j ^ 2 = (1 / 2 : ℂ) * (∑ j : Fin 4, w j) ^ 2 ∧
      dotProduct b (Matrix.mulVec (descartesMatrix 2) b) = 0 ∧
      dotProduct w (Matrix.mulVec ((descartesMatrix 2).map Complex.ofReal) w) = 0 ∧
      CliffordAlgebra.ι (descartesQuadraticMap 2) b *
        CliffordAlgebra.ι (descartesQuadraticMap 2) b = 0 := by
  intro c b w
  have hr : ∀ j, 0 < (c j).radius := fun j ↦ by
    fin_cases j <;> norm_num [c, descartesWitnessRadii_def]
  have htan := descartesWitnessCircles_isExtTangent
  have hmat_real := parrochia_matrix_form_real c hr htan
  have hcurv : (b 0 + b 1 + b 2 + b 3) ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) := by
    have hq := hmat_real
    change b ⬝ᵥ descartesMatrix 2 *ᵥ b = 0 at hq
    rw [dotProduct_descartesMatrix_mulVec, descartesQuadForm_def,
      Fin.sum_univ_four, Fin.sum_univ_four] at hq
    linear_combination -2 * hq
  exact ⟨hr, htan, parrochia_cayleyMenger_descartes c hr htan,
    parrochia_complex_descartes c hr htan, hmat_real,
    parrochia_matrix_form_complex c hr htan, parrochia_clifford_isotropic b hcurv⟩

/-- Concrete intended-domain witness for `parrochia_enclosing_circle_descartes`: three mutually
externally tangent circles of radii `(1 / 2, 1 / 3, 1 / 6)` and curvatures `(2, 3, 6)` internally
tangent to the enclosing unit circle `⟨0, 1⟩` (signed curvature `-1`). -/
theorem parrochia_enclosing_circle_witness :
    let c : Fin 4 → Sphere ℂ :=
      ![⟨(-1 / 2 : ℂ), 1 / 2⟩, ⟨(2 / 3 : ℂ) * Complex.I, 1 / 3⟩,
        ⟨(-1 / 2 : ℂ) + (2 / 3 : ℂ) * Complex.I, 1 / 6⟩, ⟨0, 1⟩]
    let b : Fin 4 → ℝ := fun j ↦ if j = 3 then -(c 3).radius⁻¹ else (c j).radius⁻¹
    (∀ j, 0 < (c j).radius) ∧
      (∀ j k : Fin 3, j ≠ k → (c j.castSucc).IsExtTangent (c k.castSucc)) ∧
      (∀ j : Fin 3, (c j.castSucc).IsIntTangent (c 3)) ∧
      b = ![2, 3, 6, -1] ∧
      (b 0 + b 1 + b 2 + b 3) ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) ∧
      ∑ j : Fin 4, ((b j : ℂ) * (c j).center) ^ 2 =
        (1 / 2 : ℂ) * (∑ j : Fin 4, (b j : ℂ) * (c j).center) ^ 2 := by
  intro c b
  have hr : ∀ j, 0 < (c j).radius := fun j ↦ by fin_cases j <;> norm_num [c]
  have hext : ∀ j k : Fin 3, j ≠ k → (c j.castSucc).IsExtTangent (c k.castSucc) := by
    intro j k hjk; fin_cases j <;> fin_cases k <;> simp only [c]
    all_goals first
      | exact absurd rfl hjk
      | (refine complex_isExtTangent_of_sq (by norm_num) (by norm_num) ?_; norm_num)
  have hint : ∀ j : Fin 3, (c j.castSucc).IsIntTangent (c 3) := fun j ↦ by
    fin_cases j <;> simp only [c] <;>
      exact complex_isIntTangent_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb : b = ![2, 3, 6, -1] := by ext j; fin_cases j <;> norm_num [b, c]
  exact ⟨hr, hext, hint, hb, parrochia_enclosing_circle_descartes c hr hext hint⟩

/-- Concrete intended-domain witness for `parrochia_one_line_limit_descartes`: three mutually
externally tangent circles resting on the real axis with radii `(1, 1, 1 / 4)` (curvatures
`(1, 1, 4)`), with `c 2` nestled between `c 0` and `c 1` so `√4 = √1 + √1`. -/
theorem parrochia_one_line_limit_witness :
    let c : Fin 3 → Sphere ℂ :=
      ![⟨-1 + Complex.I, 1⟩, ⟨1 + Complex.I, 1⟩, ⟨(1 / 4 : ℂ) * Complex.I, 1 / 4⟩]
    let b : Fin 3 → ℝ := fun j ↦ (c j).radius⁻¹
    (∀ j, 0 < (c j).radius) ∧
      (∀ j, (c j).center.im = (c j).radius) ∧
      (∀ j k, j ≠ k → (c j).IsExtTangent (c k)) ∧
      ((c 0).center.re ≤ (c 2).center.re ∧ (c 2).center.re ≤ (c 1).center.re) ∧
      b = ![1, 1, 4] ∧
      (b 0 + b 1 + b 2) ^ 2 = 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) ∧
      ((b 0 : ℂ) * (c 0).center) ^ 2 + ((b 1 : ℂ) * (c 1).center) ^ 2 +
          ((b 2 : ℂ) * (c 2).center) ^ 2 + (-Complex.I) ^ 2 =
        (1 / 2 : ℂ) *
          ((b 0 : ℂ) * (c 0).center + (b 1 : ℂ) * (c 1).center +
            (b 2 : ℂ) * (c 2).center + (-Complex.I)) ^ 2 ∧
      Real.sqrt (b 2) = Real.sqrt (b 0) + Real.sqrt (b 1) := by
  intro c b
  have hr : ∀ j, 0 < (c j).radius := fun j ↦ by fin_cases j <;> norm_num [c]
  have hline : ∀ j, (c j).center.im = (c j).radius := fun j ↦ by fin_cases j <;> norm_num [c]
  have htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k) := by
    intro j k hjk; fin_cases j <;> fin_cases k <;> simp only [c]
    all_goals first
      | exact absurd rfl hjk
      | (refine complex_isExtTangent_of_sq (by norm_num) (by norm_num) ?_; norm_num)
  have h02 : (c 0).center.re ≤ (c 2).center.re := by norm_num [c]
  have h21 : (c 2).center.re ≤ (c 1).center.re := by norm_num [c]
  have hb : b = ![1, 1, 4] := by ext j; fin_cases j <;> norm_num [b, c]
  have hdes := parrochia_one_line_limit_descartes c hr hline htan
  exact ⟨hr, hline, htan, ⟨h02, h21⟩, hb, hdes.1, hdes.2.1, hdes.2.2 h02 h21⟩

/-- Concrete intended-domain witness for `parrochia_two_parallel_lines_descartes`: two externally
tangent unit circles resting between the horizontal lines `Im z = 0` and `Im z = 2`. -/
theorem parrochia_two_parallel_lines_witness :
    let c : Fin 2 → Sphere ℂ := ![⟨-1 + Complex.I, 1⟩, ⟨1 + Complex.I, 1⟩]
    let r : ℝ := 1
    let b : ℝ := r⁻¹
    0 < r ∧ (c 0).radius = r ∧ (c 1).radius = r ∧
      (c 0).center.im = r ∧ (c 1).center.im = r ∧ (c 0).IsExtTangent (c 1) ∧
      descartesQuadForm 2 ![b, b, 0, 0] = 0 ∧
      ((b : ℂ) * (c 0).center) ^ 2 + ((b : ℂ) * (c 1).center) ^ 2 +
          (-Complex.I) ^ 2 + Complex.I ^ 2 =
        (1 / 2 : ℂ) *
          ((b : ℂ) * (c 0).center + (b : ℂ) * (c 1).center + (-Complex.I) + Complex.I) ^ 2 := by
  intro c r b
  have hr : 0 < r := by norm_num [r]
  have hr0 : (c 0).radius = r := by simp [c, r]
  have hr1 : (c 1).radius = r := by simp [c, r]
  have him0 : (c 0).center.im = r := by simp [c, r]
  have him1 : (c 1).center.im = r := by simp [c, r]
  have htan : (c 0).IsExtTangent (c 1) := by
    simp only [c]; exact complex_isExtTangent_of_sq (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hr, hr0, hr1, him0, him1, htan,
    parrochia_two_parallel_lines_descartes c r hr hr0 hr1 him0 him1 htan⟩

private noncomputable def soddyGossetDim3Spheres :
    Fin 5 → Sphere (EuclideanSpace ℝ (Fin 3)) :=
  ![⟨!₂[-1, 0, 0], 1⟩, ⟨!₂[1, 0, 0], 1⟩, ⟨!₂[0, Real.sqrt 3, 0], 1⟩,
    ⟨!₂[0, Real.sqrt 3 / 3, 2 / 3], 1 / 3⟩, ⟨!₂[0, Real.sqrt 3 / 3, 1 / 6], 1 / 6⟩]

private lemma soddyGossetDim3Spheres_pos :
    ∀ j, 0 < (soddyGossetDim3Spheres j).radius := fun j ↦ by
  fin_cases j <;> norm_num [soddyGossetDim3Spheres]

private lemma soddyGossetDim3Spheres_isExtTangent :
    ∀ j k, j ≠ k → (soddyGossetDim3Spheres j).IsExtTangent (soddyGossetDim3Spheres k) := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp only [soddyGossetDim3Spheres]
  all_goals first
    | exact absurd rfl hjk
    | (refine euclid3_isExtTangent_of_sq (by norm_num) (by norm_num) ?_
       first
       | (norm_num; done)
       | (norm_num; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num))

/-- Concrete 3-dimensional intended-domain witness for `parrochia_soddy_gosset`: five mutually
externally tangent spheres in `EuclideanSpace ℝ (Fin 3)` with curvatures `(1, 1, 1, 3, 6)`
satisfy `∑ b_j^2 = (1 / 3) * (∑ b_j)^2` (equal to `48`). -/
theorem parrochia_soddy_gosset_dim3_witness :
    let c : Fin 5 → Sphere (EuclideanSpace ℝ (Fin 3)) :=
      ![⟨!₂[-1, 0, 0], 1⟩, ⟨!₂[1, 0, 0], 1⟩, ⟨!₂[0, Real.sqrt 3, 0], 1⟩,
        ⟨!₂[0, Real.sqrt 3 / 3, 2 / 3], 1 / 3⟩, ⟨!₂[0, Real.sqrt 3 / 3, 1 / 6], 1 / 6⟩]
    let b : Fin 5 → ℝ := fun j ↦ (c j).radius⁻¹
    (∀ j, 0 < (c j).radius) ∧
      (∀ j k, j ≠ k → (c j).IsExtTangent (c k)) ∧
      b = ![1, 1, 1, 3, 6] ∧
      ∑ j : Fin 5, b j ^ 2 = (1 / (3 : ℝ)) * (∑ j : Fin 5, b j) ^ 2 := by
  intro c b
  have hr : ∀ j, 0 < (c j).radius := soddyGossetDim3Spheres_pos
  have htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k) := soddyGossetDim3Spheres_isExtTangent
  have hb : b = ![1, 1, 1, 3, 6] := by ext j; fin_cases j <;> norm_num [b, c]
  exact ⟨hr, htan, hb, parrochia_soddy_gosset (n := 3) (by decide) c hr htan⟩

/-- Concrete 3-dimensional witness for `parrochia_clifford_soddy_gosset` on the five mutually
externally tangent spheres in `EuclideanSpace ℝ (Fin 3)` with curvatures `(1, 1, 1, 3, 6)`. -/
theorem parrochia_clifford_soddy_gosset_dim3_witness :
    let c : Fin 5 → Sphere (EuclideanSpace ℝ (Fin 3)) :=
      ![⟨!₂[-1, 0, 0], 1⟩, ⟨!₂[1, 0, 0], 1⟩, ⟨!₂[0, Real.sqrt 3, 0], 1⟩,
        ⟨!₂[0, Real.sqrt 3 / 3, 2 / 3], 1 / 3⟩, ⟨!₂[0, Real.sqrt 3 / 3, 1 / 6], 1 / 6⟩]
    CliffordAlgebra.ι (descartesQuadraticMap 3) (fun j ↦ (c j).radius⁻¹) *
      CliffordAlgebra.ι (descartesQuadraticMap 3) (fun j ↦ (c j).radius⁻¹) = 0 :=
  parrochia_clifford_soddy_gosset (n := 3) (by decide) soddyGossetDim3Spheres
    soddyGossetDim3Spheres_pos soddyGossetDim3Spheres_isExtTangent

end Papers.arxiv_2609_22388
