module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_15328.ResistanceMetric
public import Papers.arxiv_2602_15328.StieltjesIntegrals
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.Order
import Papers.arxiv_2602_15328.GaussianConvolution
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Vector-Valued Non-Stationary GRFs and Weighted Local Likelihood on Linear Networks

Formalizes non-stationary matrix-valued covariance functions for vector-valued Gaussian random
fields on linear networks, their positive semidefiniteness via Gaussian convolution and
Kronecker–Hadamard matrix products under standard Lean axioms, colocated cross-correlation and
order-`1/2` generalized Stieltjes representations, constant-parameter isotropic specializations,
and weighted local likelihood estimation with compactly supported and Gaussian resistance weights.

## Main declarations

* `crossScaleAvg`, `unitMatrixNonstationaryKernel`, `matrixNonstationaryKernel`:
  cross-component scale average, unit-weight kernel, and matrix-valued covariance function.
* `unitMatrixNonstationaryKernel_eq_expectation_convolution`,
  `posSemidef_unitMatrixNonstationaryKernel`, `posSemidef_unitBlockMatrix`,
  `matrixNonstationaryBlock`, `matrixNonstationaryBlock_eq_kronecker_hadamard`,
  `posSemidef_matrixNonstationaryBlock`, `posSemidef_matrixNonstationaryKernel`:
  normal-convolution representation, Kronecker–Hadamard factorization, and positive
  semidefiniteness of finite-location block matrices and the global kernel.
* `matrixNonstationaryKernel_diag`, `matrixNonstationaryKernel_of_ne`,
  `matrixNonstationaryKernel_dirac`, `matrixNonstationaryKernel_diag_pos`,
  `colocatedCorrelation_matrixNonstationaryKernel`, `isotropicMatrixProfile`,
  `matrixNonstationaryKernel_const_eq_isotropicMatrixProfile`,
  `matrixNonstationaryKernel_const_eq_of_resistanceMetric_eq`,
  `posSemidef_isotropicMatrixProfile_comp_resistanceMetric`:
  diagonal/Stieltjes formulas, colocated correlation, and isotropic specialization.
* `gaussianLogLikelihood`, `exp_gaussianLogLikelihood`,
  `exp_gaussianLogLikelihood_eq_multivariateGaussianPDFReal`, `weightedLocalLikelihood`,
  `localIsotropicCovMatrix`, `localIsotropicLogLikelihood`, `compactSupportWeight`,
  `gaussianWeight`, `weightedLocalLikelihood_compactSupport_filter`:
  centered Gaussian log-likelihood, weighted local likelihood, and active-neighborhood filtering.

## Source correspondence

Section 4.2 (`\label{teo2}`, `\eqref{cova_mult}`, lines 499–534), Appendix C (`\label{app3}`,
`\eqref{eq4_multi}`, `\eqref{matrix1}`, `\eqref{matrix2}`, lines 738–781), and Section 5
(`\label{sec:simulation}`, `\eqref{weight:cs}`, `\eqref{weight:gauss}`, lines 549–584) of Alfredo
Alegría, *Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Kronecker RealInnerProductSpace LinearNetwork

/-! ### 1. Matrix-Valued Non-Stationary Covariance Kernels and Positive Semidefiniteness -/

/-- Pairwise arithmetic mean `(a i s + a j t) / 2` of component-indexed local scale functions. -/
def crossScaleAvg {α ι : Type*} (a : ι → α → ℝ) (i j : ι) (s t : α) : ℝ :=
  (a i s + a j t) / 2

/-- Definitional formula for `crossScaleAvg`. -/
theorem crossScaleAvg_def {α ι : Type*} (a : ι → α → ℝ) (i j : ι) (s t : α) :
    crossScaleAvg a i j s t = (a i s + a j t) / 2 := by rfl

@[simp, grind =] theorem crossScaleAvg_self {α ι : Type*} (a : ι → α → ℝ) (i : ι) (s : α) :
    crossScaleAvg a i i s s = a i s := by rw [crossScaleAvg_def]; ring

/-- Joint index-and-location symmetry of `crossScaleAvg`. -/
theorem crossScaleAvg_symm {α ι : Type*} (a : ι → α → ℝ) (i j : ι) (s t : α) :
    crossScaleAvg a i j s t = crossScaleAvg a j i t s := by
  rw [crossScaleAvg_def, crossScaleAvg_def, add_comm]

/-- Strict positivity of `crossScaleAvg` for positive component scales. -/
theorem crossScaleAvg_pos {α ι : Type*} {a : ι → α → ℝ} {i j : ι} {s t : α}
    (hi : 0 < a i s) (hj : 0 < a j t) : 0 < crossScaleAvg a i j s t := by
  rw [crossScaleAvg_def]; linarith

/-- Cross-covariance kernel entry with unit cross-component weights:
`∫ w > 0, √(b_i(s) b_j(t)) / √(crossScaleAvg a i j s t + d_R(s, t) * w) dF(w)`. -/
def unitMatrixNonstationaryKernel {ι : Type*} (L : LinearNetwork) (a b : ι → L.Point → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) (i j : ι) : ℝ :=
  ∫ w : Set.Ioi (0 : ℝ),
    Real.sqrt (b i s * b j t) /
      Real.sqrt (crossScaleAvg a i j s t + L.resistanceMetric s t * w.1) ∂F

/-- Definitional integral formula for `unitMatrixNonstationaryKernel`. -/
theorem unitMatrixNonstationaryKernel_def {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) (i j : ι) :
    unitMatrixNonstationaryKernel L a b F s t i j =
      ∫ w : Set.Ioi (0 : ℝ),
        Real.sqrt (b i s * b j t) /
          Real.sqrt (crossScaleAvg a i j s t + L.resistanceMetric s t * w.1) ∂F := by rfl

/-- Joint symmetry of `unitMatrixNonstationaryKernel` under swapping `(s, i)` and `(t, j)`. -/
theorem unitMatrixNonstationaryKernel_symm {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) (i j : ι) :
    unitMatrixNonstationaryKernel L a b F s t i j =
      unitMatrixNonstationaryKernel L a b F t s j i := by
  rw [unitMatrixNonstationaryKernel_def, unitMatrixNonstationaryKernel_def]
  congr 1 with w
  rw [mul_comm (b i s) (b j t), crossScaleAvg_symm a i j s t, L.resistanceMetric_symm s t]

/-- Non-stationary matrix-valued covariance function on a linear network `L` with `(i, j)` entry
`∫ w > 0, β_{ij} √(b_i(s) b_j(t)) / √(crossScaleAvg a i j s t + d_R(s, t) * w) dF(w)`. -/
def matrixNonstationaryKernel {ι : Type*} (L : LinearNetwork) (a b : ι → L.Point → ℝ)
    (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ w : Set.Ioi (0 : ℝ),
      β i j * Real.sqrt (b i s * b j t) /
        Real.sqrt (crossScaleAvg a i j s t + L.resistanceMetric s t * w.1) ∂F

@[simp, grind =] theorem matrixNonstationaryKernel_apply {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    (s t : L.Point) (i j : ι) :
    matrixNonstationaryKernel L a b β F s t i j =
      ∫ w : Set.Ioi (0 : ℝ),
        β i j * Real.sqrt (b i s * b j t) /
          Real.sqrt (crossScaleAvg a i j s t + L.resistanceMetric s t * w.1) ∂F := by rfl

/-- Entrywise factorization of `matrixNonstationaryKernel` into `β i j` times
`unitMatrixNonstationaryKernel`. -/
theorem matrixNonstationaryKernel_eq_mul_unit {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    (s t : L.Point) (i j : ι) :
    matrixNonstationaryKernel L a b β F s t i j =
      β i j * unitMatrixNonstationaryKernel L a b F s t i j := by
  rw [matrixNonstationaryKernel_apply, unitMatrixNonstationaryKernel_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Transpose symmetry `(K(s, t))ᵀ = K(t, s)` whenever `β` is symmetric. -/
theorem matrixNonstationaryKernel_transpose {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) {β : Matrix ι ι ℝ} (hβ : β.IsSymm)
    (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) :
    (matrixNonstationaryKernel L a b β F s t)ᵀ = matrixNonstationaryKernel L a b β F t s := by
  ext i j
  rw [Matrix.transpose_apply, matrixNonstationaryKernel_eq_mul_unit,
    matrixNonstationaryKernel_eq_mul_unit, hβ.apply j i,
    unitMatrixNonstationaryKernel_symm L a b F s t j i]

/-- Representation of `unitMatrixNonstationaryKernel` as `√π` times the expectation under
`auxMeasure L vStar` of the convolved normal densities along `auxGRF L` weighted by `w ^ (-1/2)`. -/
theorem unitMatrixNonstationaryKernel_eq_expectation_convolution {ι : Type*} (L : LinearNetwork)
    (vStar : L.vertices) {a : ι → L.Point → ℝ} (b : ι → L.Point → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] {s t : L.Point} {i j : ι}
    (hai : 0 < a i s) (haj : 0 < a j t) :
    unitMatrixNonstationaryKernel L a b F s t i j =
      Real.sqrt Real.pi *
        ∫ ω, (∫ w : Set.Ioi (0 : ℝ),
          (∫ z : ℝ,
            Real.sqrt (b i s * b j t) *
              gaussianPDFReal (auxGRF L s ω / Real.sqrt 2)
                (NNReal.mk (a i s / (4 * w.1))
                  (div_nonneg hai.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
              gaussianPDFReal (auxGRF L t ω / Real.sqrt 2)
                (NNReal.mk (a j t / (4 * w.1))
                  (div_nonneg haj.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
            (w.1) ^ (-(1 / 2 : ℝ)) ∂F) ∂auxMeasure L vStar := by
  have hlhs : unitMatrixNonstationaryKernel L a b F s t i j =
      Real.sqrt (b i s * b j t) *
        ∫ w : Set.Ioi (0 : ℝ),
          (Real.sqrt ((a i s + a j t) / 2 + L.resistanceMetric s t * w.1))⁻¹ ∂F := by
    rw [unitMatrixNonstationaryKernel_def, crossScaleAvg_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ div_eq_mul_inv _ _)
  rw [hlhs, kernel_integral_eq_expectation_double (measurable_auxGRF L s) (measurable_auxGRF L t)
    hai haj (L.resistanceMetric_nonneg s t) (hasLaw_sub_auxGRF L vStar s t)]
  rw [← mul_assoc, mul_comm (Real.sqrt (b i s * b j t)) (Real.sqrt Real.pi), mul_assoc,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only; rw [← mul_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Positive semidefiniteness of the global unit-weight cross-covariance kernel on `L.Point × ι`
for positive scale and amplitude functions and any finite measure `F` on `(0, ∞)`. -/
theorem posSemidef_unitMatrixNonstationaryKernel {ι : Type*} (L : LinearNetwork)
    {a b : ι → L.Point → ℝ} (ha : ∀ i s, 0 < a i s) (hb : ∀ i s, 0 < b i s)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] :
    Matrix.PosSemidef (fun p q : L.Point × ι ↦
      unitMatrixNonstationaryKernel L a b F p.1 q.1 p.2 q.2) := by
  refine ⟨Matrix.IsHermitian.ext fun p q ↦ by
      simpa using unitMatrixNonstationaryKernel_symm L a b F q.1 p.1 q.2 p.2, fun x ↦ ?_⟩
  obtain ⟨vStar⟩ := L.connected.nonempty
  let I : (L.Point × ι) → (L.Point × ι) → ℝ := fun p q ↦
    ∫ ω, (∫ w : Set.Ioi (0 : ℝ),
      (∫ z : ℝ,
        gaussianPDFReal (auxGRF L p.1 ω / Real.sqrt 2)
          (NNReal.mk (a p.2 p.1 / (4 * w.1))
            (div_nonneg (ha p.2 p.1).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z *
          gaussianPDFReal (auxGRF L q.1 ω / Real.sqrt 2)
            (NNReal.mk (a q.2 q.1 / (4 * w.1))
              (div_nonneg (ha q.2 q.1).le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z) *
        (w.1) ^ (-(1 / 2 : ℝ)) ∂F) ∂auxMeasure L vStar
  have hK : ∀ p q : L.Point × ι,
      unitMatrixNonstationaryKernel L a b F p.1 q.1 p.2 q.2 =
        Real.sqrt Real.pi * (Real.sqrt (b p.2 p.1) * Real.sqrt (b q.2 q.1) * I p q) := fun p q ↦ by
    have h1 : unitMatrixNonstationaryKernel L a b F p.1 q.1 p.2 q.2 =
        Real.sqrt (b p.2 p.1 * b q.2 q.1) *
          ∫ w : Set.Ioi (0 : ℝ),
            (Real.sqrt ((a p.2 p.1 + a q.2 q.1) / 2 + L.resistanceMetric p.1 q.1 * w.1))⁻¹ ∂F := by
      rw [unitMatrixNonstationaryKernel_def, crossScaleAvg_def, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ div_eq_mul_inv _ _)
    rw [h1, Real.sqrt_mul (hb p.2 p.1).le,
      kernel_integral_eq_expectation_double (measurable_auxGRF L p.1) (measurable_auxGRF L q.1)
        (ha p.2 p.1) (ha q.2 q.1) (L.resistanceMetric_nonneg p.1 q.1)
        (hasLaw_sub_auxGRF L vStar p.1 q.1)]
    dsimp only [I]; ring
  have hsum : (x.sum fun p xp ↦ x.sum fun q xq ↦
      star xp * unitMatrixNonstationaryKernel L a b F p.1 q.1 p.2 q.2 * xq) =
      Real.sqrt Real.pi * ∑ p ∈ x.support, ∑ q ∈ x.support,
        (x p * Real.sqrt (b p.2 p.1)) * (x q * Real.sqrt (b q.2 q.1)) * I p q := by
    simp only [Finsupp.sum, star_trivial, hK, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (sum_mul_expectation_double_nonneg x.support (fun p ↦ x p * Real.sqrt (b p.2 p.1))
      (fun p ↦ a p.2 p.1) (fun p ↦ ha p.2 p.1) (fun p ↦ auxGRF L p.1)
      (fun p ↦ measurable_auxGRF L p.1))

/-- Positive semidefiniteness of the `N`-location block matrix on `Fin N × ι` assembled from
`unitMatrixNonstationaryKernel`. -/
theorem posSemidef_unitBlockMatrix {ι : Type*} (L : LinearNetwork)
    {a b : ι → L.Point → ℝ} (ha : ∀ i s, 0 < a i s) (hb : ∀ i s, 0 < b i s)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] (N : ℕ) (s : Fin N → L.Point) :
    Matrix.PosSemidef (Matrix.of fun p q : Fin N × ι ↦
      unitMatrixNonstationaryKernel L a b F (s p.1) (s q.1) p.2 q.2) :=
  (posSemidef_unitMatrixNonstationaryKernel L ha hb F).submatrix (Prod.map s id)

/-- Block covariance matrix on `Fin N × ι` at locations `s : Fin N → L.Point` with entries
`matrixNonstationaryKernel L a b β F (s p.1) (s q.1) p.2 q.2`. -/
def matrixNonstationaryBlock {ι : Type*} (L : LinearNetwork) (a b : ι → L.Point → ℝ)
    (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ))) {N : ℕ} (s : Fin N → L.Point) :
    Matrix (Fin N × ι) (Fin N × ι) ℝ :=
  Matrix.of fun p q ↦ matrixNonstationaryKernel L a b β F (s p.1) (s q.1) p.2 q.2

@[simp, grind =] theorem matrixNonstationaryBlock_apply {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    {N : ℕ} (s : Fin N → L.Point) (p q : Fin N × ι) :
    matrixNonstationaryBlock L a b β F s p q =
      matrixNonstationaryKernel L a b β F (s p.1) (s q.1) p.2 q.2 := by rfl

/-- Kronecker–Hadamard decomposition of the `N`-location block covariance matrix into
`(1_N 1_Nᵀ ⊗ β)` Hadamard-multiplied with the unit-weight block matrix. -/
theorem matrixNonstationaryBlock_eq_kronecker_hadamard {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    {N : ℕ} (s : Fin N → L.Point) :
    matrixNonstationaryBlock L a b β F s =
      ((Matrix.vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))) ⊗ₖ β) ⊙
        (Matrix.of fun p q : Fin N × ι ↦
          unitMatrixNonstationaryKernel L a b F (s p.1) (s q.1) p.2 q.2) := by
  ext p q
  rw [matrixNonstationaryBlock_apply, Matrix.hadamard_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, matrixNonstationaryKernel_eq_mul_unit]
  ring

private lemma posSemidef_kronecker_arbitrary {α ι : Type*} {A : Matrix α α ℝ}
    {B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  classical
  refine TauCeti.posSemidef_of_support_posSemidef (A ⊗ₖ B) ?_ fun x ↦ ?_
  · refine Matrix.IsHermitian.ext fun p q ↦ ?_
    have h1 : A q.1 p.1 = A p.1 q.1 := by simpa using hA.isHermitian.apply p.1 q.1
    have h2 : B q.2 p.2 = B p.2 q.2 := by simpa using hB.isHermitian.apply p.2 q.2
    simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, star_trivial, h1, h2]
  · let S₁ : Finset α := x.support.image Prod.fst
    let S₂ : Finset ι := x.support.image Prod.snd
    have hkr := (hA.submatrix ((↑) : S₁ → α)).kronecker (hB.submatrix ((↑) : S₂ → ι))
    exact hkr.submatrix fun p : x.support ↦
      (⟨p.1.1, Finset.mem_image_of_mem Prod.fst p.2⟩,
       ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩)

/-- Positive semidefiniteness of the `N`-location block covariance matrix
`matrixNonstationaryBlock L a b β F s` for positive component scales and amplitudes, positive
semidefinite cross-component matrix `β`, and finite measure `F` on `(0, ∞)`. -/
theorem posSemidef_matrixNonstationaryBlock {ι : Type*} (L : LinearNetwork)
    {a b : ι → L.Point → ℝ} (ha : ∀ i s, 0 < a i s) (hb : ∀ i s, 0 < b i s)
    {β : Matrix ι ι ℝ} (hβ : β.PosSemidef) (F : Measure (Set.Ioi (0 : ℝ)))
    [IsFiniteMeasure F] (N : ℕ) (s : Fin N → L.Point) :
    (matrixNonstationaryBlock L a b β F s).PosSemidef := by
  rw [matrixNonstationaryBlock_eq_kronecker_hadamard]
  have hone : (Matrix.vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ))).PosSemidef :=
    by simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin N ↦ (1 : ℝ))
  exact (posSemidef_kronecker_arbitrary hone hβ).hadamard (posSemidef_unitBlockMatrix L ha hb F N s)

/-- Global positive semidefiniteness of the matrix-valued non-stationary covariance kernel on
`L.Point × ι` for positive component scales `a`, positive component amplitudes `b`, positive
semidefinite `β`, and finite measure `F` on `(0, ∞)`. -/
theorem posSemidef_matrixNonstationaryKernel {ι : Type*} (L : LinearNetwork)
    {a b : ι → L.Point → ℝ} (ha : ∀ i s, 0 < a i s) (hb : ∀ i s, 0 < b i s)
    {β : Matrix ι ι ℝ} (hβ : β.PosSemidef) (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] :
    Matrix.PosSemidef (fun p q : L.Point × ι ↦
      matrixNonstationaryKernel L a b β F p.1 q.1 p.2 q.2) := by
  have heq : (fun p q : L.Point × ι ↦ matrixNonstationaryKernel L a b β F p.1 q.1 p.2 q.2) =
      (((Matrix.of fun _ _ : L.Point ↦ (1 : ℝ)) ⊗ₖ β) ⊙
        (Matrix.of fun p q : L.Point × ι ↦
          unitMatrixNonstationaryKernel L a b F p.1 q.1 p.2 q.2)) := by
    funext p q
    rw [Matrix.hadamard_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.of_apply,
      matrixNonstationaryKernel_eq_mul_unit, one_mul]
  rw [heq]
  exact (posSemidef_kronecker_arbitrary TauCeti.posSemidef_const_one hβ).hadamard
    (posSemidef_unitMatrixNonstationaryKernel L ha hb F)

/-! ### 2. Colocated Correlation, Multivariate Stieltjes & Isotropic Specialization -/

/-- Diagonal (`s = t`) evaluation of `matrixNonstationaryKernel`:
`β_{ij} √(b_i(s) b_j(s) / crossScaleAvg a i j s s) * F((0, ∞))`. -/
theorem matrixNonstationaryKernel_diag {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    (s : L.Point) {i j : ι} (hbi : 0 ≤ b i s) (hbj : 0 ≤ b j s) :
    matrixNonstationaryKernel L a b β F s s i j =
      β i j * Real.sqrt (b i s * b j s / crossScaleAvg a i j s s) * F.real Set.univ := by
  rw [matrixNonstationaryKernel_apply]
  simp only [L.resistanceMetric_self, zero_mul, add_zero, integral_const, smul_eq_mul]
  rw [Real.sqrt_div (mul_nonneg hbi hbj)]; ring

/-- Off-diagonal (`s ≠ t`) order-`1/2` generalized Stieltjes representation of
`matrixNonstationaryKernel` in terms of `genStieltjesHalf`. -/
theorem matrixNonstationaryKernel_of_ne {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    {s t : L.Point} (hst : s ≠ t) {i j : ι} (hbi : 0 ≤ b i s) (hbj : 0 ≤ b j t) :
    matrixNonstationaryKernel L a b β F s t i j =
      β i j * Real.sqrt (b i s * b j t / L.resistanceMetric s t) *
        genStieltjesHalf F (crossScaleAvg a i j s t / L.resistanceMetric s t) := by
  have hd : 0 < L.resistanceMetric s t := L.resistanceMetric_pos_of_ne hst
  rw [matrixNonstationaryKernel_apply, genStieltjesHalf_def, Real.sqrt_div (mul_nonneg hbi hbj),
    ← integral_const_mul
      (β i j * (Real.sqrt (b i s * b j t) / Real.sqrt (L.resistanceMetric s t)))]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  have hfactor : crossScaleAvg a i j s t + L.resistanceMetric s t * w.1 =
      L.resistanceMetric s t * (crossScaleAvg a i j s t / L.resistanceMetric s t + w.1) := by
    field_simp [hd.ne']
  rw [hfactor, Real.sqrt_mul hd.le, div_eq_mul_inv, mul_inv]; ring

/-- Closed-form multivariate Cauchy covariance kernel obtained when `F` is the Dirac measure at
`η > 0`. -/
theorem matrixNonstationaryKernel_dirac {ι : Type*} (L : LinearNetwork)
    (a b : ι → L.Point → ℝ) (β : Matrix ι ι ℝ) {η : ℝ} (hη : 0 < η)
    (s t : L.Point) (i j : ι) :
    matrixNonstationaryKernel L a b β (Measure.dirac ⟨η, hη⟩) s t i j =
      β i j * Real.sqrt (b i s * b j t) /
        Real.sqrt (crossScaleAvg a i j s t + L.resistanceMetric s t * η) := by
  rw [matrixNonstationaryKernel_apply, integral_dirac]

/-- Strict positivity of the marginal variance entry `matrixNonstationaryKernel L a b β F s s i i`
when `F` is a nonzero finite measure and `β i i > 0`, `a i s > 0`, `b i s > 0`. -/
theorem matrixNonstationaryKernel_diag_pos {ι : Type*} (L : LinearNetwork)
    {a b : ι → L.Point → ℝ} {β : Matrix ι ι ℝ} {F : Measure (Set.Ioi (0 : ℝ))}
    [IsFiniteMeasure F] (hF : F ≠ 0) {s : L.Point} {i : ι}
    (hβ : 0 < β i i) (ha : 0 < a i s) (hb : 0 < b i s) :
    0 < matrixNonstationaryKernel L a b β F s s i i := by
  rw [matrixNonstationaryKernel_diag L a b β F s hb.le hb.le, crossScaleAvg_self]
  exact mul_pos (mul_pos hβ (Real.sqrt_pos.mpr (div_pos (mul_pos hb hb) ha)))
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hF) (measure_ne_top F Set.univ))

/-- Colocated cross-correlation formula at site `s`: for positive diagonal weights `β i i, β j j`,
positive scales `a i s, a j s`, positive amplitudes `b i s, b j s`, and nonzero finite mixing
measure `F`, the colocated correlation between components `i` and `j` equals
`(β i j / √(β i i * β j j)) * ((a i s * a j s) ^ (1 / 4) / √(crossScaleAvg a i j s s))`. -/
theorem colocatedCorrelation_matrixNonstationaryKernel {ι : Type*} (L : LinearNetwork)
    {a b : ι → L.Point → ℝ} {β : Matrix ι ι ℝ} {F : Measure (Set.Ioi (0 : ℝ))}
    [IsFiniteMeasure F] (hF : F ≠ 0) {s : L.Point} {i j : ι}
    (hβi : 0 < β i i) (hβj : 0 < β j j) (hai : 0 < a i s) (haj : 0 < a j s)
    (hbi : 0 < b i s) (hbj : 0 < b j s) :
    matrixNonstationaryKernel L a b β F s s i j /
        Real.sqrt (matrixNonstationaryKernel L a b β F s s i i *
          matrixNonstationaryKernel L a b β F s s j j) =
      (β i j / Real.sqrt (β i i * β j j)) *
        ((a i s * a j s) ^ (1 / 4 : ℝ) / Real.sqrt (crossScaleAvg a i j s s)) := by
  have hcF : 0 < F.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hF) (measure_ne_top F Set.univ)
  have hα : 0 < crossScaleAvg a i j s s := crossScaleAvg_pos hai haj
  have hdiag_i : matrixNonstationaryKernel L a b β F s s i i =
      β i i * (b i s / Real.sqrt (a i s)) * F.real Set.univ := by
    rw [matrixNonstationaryKernel_diag L a b β F s hbi.le hbi.le, crossScaleAvg_self,
      Real.sqrt_div (mul_nonneg hbi.le hbi.le), Real.sqrt_mul_self hbi.le]
  have hdiag_j : matrixNonstationaryKernel L a b β F s s j j =
      β j j * (b j s / Real.sqrt (a j s)) * F.real Set.univ := by
    rw [matrixNonstationaryKernel_diag L a b β F s hbj.le hbj.le, crossScaleAvg_self,
      Real.sqrt_div (mul_nonneg hbj.le hbj.le), Real.sqrt_mul_self hbj.le]
  have hnum : matrixNonstationaryKernel L a b β F s s i j =
      β i j * (Real.sqrt (b i s * b j s) / Real.sqrt (crossScaleAvg a i j s s)) *
        F.real Set.univ := by
    rw [matrixNonstationaryKernel_diag L a b β F s hbi.le hbj.le,
      Real.sqrt_div (mul_nonneg hbi.le hbj.le)]
  have ha_mul : 0 < a i s * a j s := mul_pos hai haj
  have hquarter : Real.sqrt (Real.sqrt (a i s * a j s)) = (a i s * a j s) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha_mul.le]; norm_num
  have hprod : matrixNonstationaryKernel L a b β F s s i i *
      matrixNonstationaryKernel L a b β F s s j j =
      (β i i * β j j) * ((b i s * b j s) / Real.sqrt (a i s * a j s)) *
        (F.real Set.univ * F.real Set.univ) := by
    rw [hdiag_i, hdiag_j, Real.sqrt_mul hai.le]
    have hsai : Real.sqrt (a i s) ≠ 0 := (Real.sqrt_pos.mpr hai).ne'
    have hsaj : Real.sqrt (a j s) ≠ 0 := (Real.sqrt_pos.mpr haj).ne'
    field_simp [hsai, hsaj]
  have hden : Real.sqrt (matrixNonstationaryKernel L a b β F s s i i *
      matrixNonstationaryKernel L a b β F s s j j) =
      Real.sqrt (β i i * β j j) *
        (Real.sqrt (b i s * b j s) / (a i s * a j s) ^ (1 / 4 : ℝ)) * F.real Set.univ := by
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_mul (mul_nonneg hβi.le hβj.le),
      Real.sqrt_div (mul_nonneg hbi.le hbj.le), Real.sqrt_mul_self hcF.le, hquarter]
  rw [hnum, hden]
  have hsβ : Real.sqrt (β i i * β j j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hβi hβj)).ne'
  have hsb : Real.sqrt (b i s * b j s) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hbi hbj)).ne'
  have hsα : Real.sqrt (crossScaleAvg a i j s s) ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hq_ne : (a i s * a j s) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_mul _).ne'
  field_simp [hsβ, hsb, hsα, hq_ne, hcF.ne']

/-- Isotropic radial matrix profile depending solely on scalar resistance distance `d ≥ 0` when
component scale and amplitude parameters `a₀, b₀ : ι → ℝ` are spatially constant. -/
def isotropicMatrixProfile {ι : Type*} (a₀ b₀ : ι → ℝ) (β : Matrix ι ι ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (d : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ w : Set.Ioi (0 : ℝ),
      β i j * Real.sqrt (b₀ i * b₀ j) / Real.sqrt ((a₀ i + a₀ j) / 2 + d * w.1) ∂F

@[simp, grind =] theorem isotropicMatrixProfile_apply {ι : Type*} (a₀ b₀ : ι → ℝ)
    (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ))) (d : ℝ) (i j : ι) :
    isotropicMatrixProfile a₀ b₀ β F d i j =
      ∫ w : Set.Ioi (0 : ℝ),
        β i j * Real.sqrt (b₀ i * b₀ j) / Real.sqrt ((a₀ i + a₀ j) / 2 + d * w.1) ∂F := by rfl

/-- When `a i` and `b i` are constant functions `fun _ ↦ a₀ i` and `fun _ ↦ b₀ i`,
`matrixNonstationaryKernel` reduces to `isotropicMatrixProfile` at `L.resistanceMetric s t`. -/
theorem matrixNonstationaryKernel_const_eq_isotropicMatrixProfile {ι : Type*} (L : LinearNetwork)
    (a₀ b₀ : ι → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ))) (s t : L.Point) :
    matrixNonstationaryKernel L (fun i _ ↦ a₀ i) (fun i _ ↦ b₀ i) β F s t =
      isotropicMatrixProfile a₀ b₀ β F (L.resistanceMetric s t) := by
  ext i j
  rw [matrixNonstationaryKernel_apply, isotropicMatrixProfile_apply, crossScaleAvg_def]

/-- Isotropic invariance under constant component parameters: any two point pairs with equal
resistance distance have identical `matrixNonstationaryKernel` matrices. -/
theorem matrixNonstationaryKernel_const_eq_of_resistanceMetric_eq {ι : Type*} (L : LinearNetwork)
    (a₀ b₀ : ι → ℝ) (β : Matrix ι ι ℝ) (F : Measure (Set.Ioi (0 : ℝ)))
    {s₁ t₁ s₂ t₂ : L.Point} (hd : L.resistanceMetric s₁ t₁ = L.resistanceMetric s₂ t₂) :
    matrixNonstationaryKernel L (fun i _ ↦ a₀ i) (fun i _ ↦ b₀ i) β F s₁ t₁ =
      matrixNonstationaryKernel L (fun i _ ↦ a₀ i) (fun i _ ↦ b₀ i) β F s₂ t₂ := by
  rw [matrixNonstationaryKernel_const_eq_isotropicMatrixProfile,
    matrixNonstationaryKernel_const_eq_isotropicMatrixProfile, hd]

/-- Positive semidefiniteness of the isotropic matrix-valued covariance family
`(p, q) ↦ isotropicMatrixProfile a₀ b₀ β F (L.resistanceMetric p.1 q.1) p.2 q.2`. -/
theorem posSemidef_isotropicMatrixProfile_comp_resistanceMetric {ι : Type*} (L : LinearNetwork)
    {a₀ b₀ : ι → ℝ} (ha₀ : ∀ i, 0 < a₀ i) (hb₀ : ∀ i, 0 < b₀ i)
    {β : Matrix ι ι ℝ} (hβ : β.PosSemidef) (F : Measure (Set.Ioi (0 : ℝ))) [IsFiniteMeasure F] :
    Matrix.PosSemidef (fun p q : L.Point × ι ↦
      isotropicMatrixProfile a₀ b₀ β F (L.resistanceMetric p.1 q.1) p.2 q.2) := by
  have heq : (fun p q : L.Point × ι ↦
      isotropicMatrixProfile a₀ b₀ β F (L.resistanceMetric p.1 q.1) p.2 q.2) =
      fun p q : L.Point × ι ↦
        matrixNonstationaryKernel L (fun i _ ↦ a₀ i) (fun i _ ↦ b₀ i) β F p.1 q.1 p.2 q.2 := by
    funext p q; rw [matrixNonstationaryKernel_const_eq_isotropicMatrixProfile]
  rw [heq]
  exact posSemidef_matrixNonstationaryKernel L (fun i _ ↦ ha₀ i) (fun i _ ↦ hb₀ i) hβ F

/-! ### 3. Weighted Local Likelihood and Resistance-Metric Weighting Schemes -/

/-- Centered `k`-variate Gaussian log-likelihood of observation vector `y : Fin k → ℝ` under
covariance matrix `S : Matrix (Fin k) (Fin k) ℝ`, equal to `0` for empty neighborhood `k = 0`. -/
def gaussianLogLikelihood {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) : ℝ :=
  if k = 0 then 0
  else -((k : ℝ) / 2) * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * Real.log S.det - (1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹.mulVec y)

/-- Definitional formula for `gaussianLogLikelihood`. -/
theorem gaussianLogLikelihood_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) :
    gaussianLogLikelihood S y =
      if k = 0 then 0
      else -((k : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S.det - (1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹.mulVec y) := by rfl

/-- At `k = 0`, `gaussianLogLikelihood` evaluates to `0` for the empty neighborhood. -/
@[simp, grind =] theorem gaussianLogLikelihood_zero (S : Matrix (Fin 0) (Fin 0) ℝ)
    (y : Fin 0 → ℝ) : gaussianLogLikelihood S y = 0 := by simp [gaussianLogLikelihood_def]

/-- Formula for `gaussianLogLikelihood` on a nonempty sample `k > 0`. -/
theorem gaussianLogLikelihood_of_pos {k : ℕ} (hk : 0 < k) (S : Matrix (Fin k) (Fin k) ℝ)
    (y : Fin k → ℝ) :
    gaussianLogLikelihood S y =
      -((k : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S.det - (1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹.mulVec y) := by
  simp [gaussianLogLikelihood_def, hk.ne']

/-- Exponentiating `gaussianLogLikelihood S y` for `k > 0` and positive definite `S` recovers the
explicit centered `k`-variate normal probability density. -/
theorem exp_gaussianLogLikelihood {k : ℕ} (hk : 0 < k) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (y : Fin k → ℝ) :
    Real.exp (gaussianLogLikelihood S y) =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * S.det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ S⁻¹ *ᵥ y)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [gaussianLogLikelihood_of_pos hk S y, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add,
    Real.exp_add, Real.rpow_def_of_pos h2pi, Real.rpow_def_of_pos hS.det_pos]
  congr 2 <;> [congr 1; congr 1; skip] <;> ring

/-- Agreement of `Real.exp (gaussianLogLikelihood S y)` with the canonical centered multivariate
Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 y)` for every
`k : ℕ` and positive definite `S`. -/
theorem exp_gaussianLogLikelihood_eq_multivariateGaussianPDFReal {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (y : Fin k → ℝ) :
    Real.exp (gaussianLogLikelihood S y) =
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin k)) S
        (WithLp.toLp 2 y) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [gaussianLogLikelihood_zero, Matrix.det_isEmpty, PiLp.inner_apply]
  · rw [exp_gaussianLogLikelihood hk hS y]
    have hquad : ⟪WithLp.toLp 2 y - 0, S⁻¹.toEuclideanLin (WithLp.toLp 2 y - 0)⟫ =
        y ⬝ᵥ S⁻¹ *ᵥ y := by
      simp only [sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact dotProduct_comm _ _
    have h1 : (-(1 / 2 : ℝ)) = -(1 : ℝ) / 2 := by ring
    rw [Fintype.card_fin, hquad, h1]
    congr 2; ring

/-- Expanding-neighborhood weighted local likelihood objective
`∑ k : Fin N, weights k * (lik (k + 1) - lik k)`. -/
def weightedLocalLikelihood {N : ℕ} (weights : Fin N → ℝ) (lik : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin N, weights k * (lik k.succ - lik k.castSucc)

/-- Definitional formula for `weightedLocalLikelihood`. -/
theorem weightedLocalLikelihood_def {N : ℕ} (weights : Fin N → ℝ) (lik : Fin (N + 1) → ℝ) :
    weightedLocalLikelihood weights lik =
      ∑ k : Fin N, weights k * (lik k.succ - lik k.castSucc) := by rfl

/-- Under constant weights `c` and `lik 0 = 0`, `weightedLocalLikelihood` telescopes to the scaled
full-sample log-likelihood `c * lik (Fin.last N)`. -/
theorem weightedLocalLikelihood_const {N : ℕ} (c : ℝ) (lik : Fin (N + 1) → ℝ) (h0 : lik 0 = 0) :
    weightedLocalLikelihood (fun _ : Fin N ↦ c) lik = c * lik (Fin.last N) := by
  induction N with
  | zero => simp [weightedLocalLikelihood_def, h0]
  | succ n ih =>
    rw [weightedLocalLikelihood_def, Fin.sum_univ_castSucc]
    have prev := ih (fun j ↦ lik j.castSucc) (by simpa using h0)
    rw [weightedLocalLikelihood_def] at prev
    simp only [Fin.succ_castSucc] at prev ⊢
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast] at ⊢; linarith

/-- Local isotropic covariance matrix on the first `k` ordered sites for candidate parameters
`(a₀, b₀)`. -/
def localIsotropicCovMatrix {N : ℕ} (L : LinearNetwork) (F : Measure (Set.Ioi (0 : ℝ)))
    (sites : Fin N → L.Point) (a₀ b₀ : ℝ) (k : Fin (N + 1)) :
    Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) ℝ :=
  Matrix.of fun i j ↦
    ∫ w : Set.Ioi (0 : ℝ),
      b₀ / Real.sqrt (a₀ +
        L.resistanceMetric (sites (Fin.castLE (Nat.le_of_lt_succ k.2) i))
          (sites (Fin.castLE (Nat.le_of_lt_succ k.2) j)) * w.1) ∂F

@[simp, grind =] theorem localIsotropicCovMatrix_apply {N : ℕ} (L : LinearNetwork)
    (F : Measure (Set.Ioi (0 : ℝ))) (sites : Fin N → L.Point) (a₀ b₀ : ℝ) (k : Fin (N + 1))
    (i j : Fin (k : ℕ)) :
    localIsotropicCovMatrix L F sites a₀ b₀ k i j =
      ∫ w : Set.Ioi (0 : ℝ),
        b₀ / Real.sqrt (a₀ +
          L.resistanceMetric (sites (Fin.castLE (Nat.le_of_lt_succ k.2) i))
            (sites (Fin.castLE (Nat.le_of_lt_succ k.2) j)) * w.1) ∂F := by rfl

/-- Centered Gaussian log-likelihood on the `k`-nearest-neighbor prefix of `sites` with
observations `obs : Fin N → ℝ` under local isotropic parameters `(a₀, b₀)`. -/
def localIsotropicLogLikelihood {N : ℕ} (L : LinearNetwork) (F : Measure (Set.Ioi (0 : ℝ)))
    (sites : Fin N → L.Point) (obs : Fin N → ℝ) (a₀ b₀ : ℝ) (k : Fin (N + 1)) : ℝ :=
  gaussianLogLikelihood (localIsotropicCovMatrix L F sites a₀ b₀ k)
    (fun i : Fin (k : ℕ) ↦ obs (Fin.castLE (Nat.le_of_lt_succ k.2) i))

/-- Definitional formula for `localIsotropicLogLikelihood`. -/
theorem localIsotropicLogLikelihood_def {N : ℕ} (L : LinearNetwork)
    (F : Measure (Set.Ioi (0 : ℝ))) (sites : Fin N → L.Point) (obs : Fin N → ℝ)
    (a₀ b₀ : ℝ) (k : Fin (N + 1)) :
    localIsotropicLogLikelihood L F sites obs a₀ b₀ k =
      gaussianLogLikelihood (localIsotropicCovMatrix L F sites a₀ b₀ k)
        (fun i : Fin (k : ℕ) ↦ obs (Fin.castLE (Nat.le_of_lt_succ k.2) i)) := by rfl

@[simp, grind =] theorem localIsotropicLogLikelihood_zero {N : ℕ} (L : LinearNetwork)
    (F : Measure (Set.Ioi (0 : ℝ))) (sites : Fin N → L.Point) (obs : Fin N → ℝ) (a₀ b₀ : ℝ) :
    localIsotropicLogLikelihood L F sites obs a₀ b₀ 0 = 0 :=
  gaussianLogLikelihood_zero _ _

/-- Compactly supported linear-Bartlett weight `(1 - d_R(s, t) / τ)_+` on a linear network. -/
def compactSupportWeight (L : LinearNetwork) (τ : ℝ) (s t : L.Point) : ℝ :=
  max 0 (1 - L.resistanceMetric s t / τ)

/-- Definitional formula for `compactSupportWeight`. -/
theorem compactSupportWeight_def (L : LinearNetwork) (τ : ℝ) (s t : L.Point) :
    compactSupportWeight L τ s t = max 0 (1 - L.resistanceMetric s t / τ) := by rfl

/-- Nonnegativity of `compactSupportWeight`. -/
theorem compactSupportWeight_nonneg (L : LinearNetwork) (τ : ℝ) (s t : L.Point) :
    0 ≤ compactSupportWeight L τ s t := le_max_left 0 _

/-- Upper bound `compactSupportWeight L τ s t ≤ 1` for nonnegative bandwidth `τ ≥ 0`. -/
theorem compactSupportWeight_le_one (L : LinearNetwork) {τ : ℝ} (hτ : 0 ≤ τ) (s t : L.Point) :
    compactSupportWeight L τ s t ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (div_nonneg (L.resistanceMetric_nonneg s t) hτ))

@[simp, grind =] theorem compactSupportWeight_self (L : LinearNetwork) (τ : ℝ) (s : L.Point) :
    compactSupportWeight L τ s s = 1 := by simp [compactSupportWeight_def]

/-- Symmetry of `compactSupportWeight`. -/
theorem compactSupportWeight_symm (L : LinearNetwork) (τ : ℝ) (s t : L.Point) :
    compactSupportWeight L τ s t = compactSupportWeight L τ t s := by
  rw [compactSupportWeight_def, compactSupportWeight_def, L.resistanceMetric_symm s t]

/-- Compactly supported weight vanishes whenever `L.resistanceMetric s t ≥ τ` (`τ > 0`). -/
theorem compactSupportWeight_eq_zero_of_le (L : LinearNetwork) {τ : ℝ} (hτ : 0 < τ)
    {s t : L.Point} (hd : τ ≤ L.resistanceMetric s t) :
    compactSupportWeight L τ s t = 0 := by
  rw [compactSupportWeight_def, max_eq_left_iff, sub_nonpos, one_le_div hτ]; exact hd

/-- Characterization of strictly positive `compactSupportWeight` for bandwidth `τ > 0`:
`0 < compactSupportWeight L τ s t ↔ L.resistanceMetric s t < τ`. -/
theorem compactSupportWeight_pos_iff (L : LinearNetwork) {τ : ℝ} (hτ : 0 < τ) (s t : L.Point) :
    0 < compactSupportWeight L τ s t ↔ L.resistanceMetric s t < τ := by
  rw [compactSupportWeight_def, lt_max_iff]
  simp only [lt_irrefl, false_or, sub_pos, div_lt_one hτ]

/-- When sites are ordered by nondecreasing resistance distance to `s`, `compactSupportWeight` is
antitone in the neighbor index. -/
theorem compactSupportWeight_antitone_of_monotone {N : ℕ} (L : LinearNetwork) {τ : ℝ}
    (hτ : 0 ≤ τ) (s : L.Point) {sites : Fin N → L.Point}
    (hord : Monotone (fun k ↦ L.resistanceMetric s (sites k))) :
    Antitone (fun k ↦ compactSupportWeight L τ s (sites k)) := by
  intro i j hij; dsimp only
  rw [compactSupportWeight_def, compactSupportWeight_def]
  exact max_le_max_left 0 (sub_le_sub_left (div_le_div_of_nonneg_right (hord hij) hτ) 1)

/-- Gaussian resistance-distance weight `exp (-d_R(s, t)² / η²)` on a linear network. -/
def gaussianWeight (L : LinearNetwork) (η : ℝ) (s t : L.Point) : ℝ :=
  Real.exp (-(L.resistanceMetric s t ^ 2 / η ^ 2))

/-- Definitional formula for `gaussianWeight`. -/
theorem gaussianWeight_def (L : LinearNetwork) (η : ℝ) (s t : L.Point) :
    gaussianWeight L η s t = Real.exp (-(L.resistanceMetric s t ^ 2 / η ^ 2)) := by rfl

/-- Strict positivity of `gaussianWeight`. -/
theorem gaussianWeight_pos (L : LinearNetwork) (η : ℝ) (s t : L.Point) :
    0 < gaussianWeight L η s t := Real.exp_pos _

/-- Upper bound `gaussianWeight L η s t ≤ 1`. -/
theorem gaussianWeight_le_one (L : LinearNetwork) (η : ℝ) (s t : L.Point) :
    gaussianWeight L η s t ≤ 1 := by
  rw [gaussianWeight_def, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp, grind =] theorem gaussianWeight_self (L : LinearNetwork) (η : ℝ) (s : L.Point) :
    gaussianWeight L η s s = 1 := by simp [gaussianWeight_def]

/-- Symmetry of `gaussianWeight`. -/
theorem gaussianWeight_symm (L : LinearNetwork) (η : ℝ) (s t : L.Point) :
    gaussianWeight L η s t = gaussianWeight L η t s := by
  rw [gaussianWeight_def, gaussianWeight_def, L.resistanceMetric_symm s t]

/-- Active-neighborhood truncation under compactly supported weights (`τ > 0`): neighborhoods whose
site lies at resistance distance `≥ τ` from `s` contribute zero to `weightedLocalLikelihood`. -/
theorem weightedLocalLikelihood_compactSupport_filter {N : ℕ} (L : LinearNetwork) {τ : ℝ}
    (hτ : 0 < τ) (s : L.Point) (sites : Fin N → L.Point) (lik : Fin (N + 1) → ℝ) :
    weightedLocalLikelihood (fun k ↦ compactSupportWeight L τ s (sites k)) lik =
      ∑ k ∈ Finset.univ.filter (fun k ↦ L.resistanceMetric s (sites k) < τ),
        compactSupportWeight L τ s (sites k) * (lik k.succ - lik k.castSucc) := by
  rw [weightedLocalLikelihood_def]
  refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hk ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
  rw [compactSupportWeight_eq_zero_of_le L hτ hk, zero_mul]

end Papers.arxiv_2602_15328

end
