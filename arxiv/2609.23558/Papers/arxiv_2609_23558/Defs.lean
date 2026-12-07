module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Papers.arxiv_2609_23558.MatrixBilin
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Defect
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.OddMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Bilinear Gaussian Widths, Support Seminorms, and Convex Separation

Core definitions and foundational inequalities for the operator-norm Sudakov minoration for
homogeneous Gaussian chaos of order two (`arXiv:2609.23558v2`):

1. **Standard Gaussian product law and bilinear form**: `stdGaussianPair` on
   `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)` and `bilinearForm A g h = g^T A h`,
   with algebraic linearity, Euclidean operator-norm bound, transpose identity, and rank-one
   Frobenius pairing bridge.
2. **Bilinear Gaussian widths**: signed width `bilinearGaussianWidth` ($S(T)$) and absolute width
   `absBilinearGaussianWidth` ($\mathcal{W}(T)$) on finite matrix families `T`, together with
   integrability, nonnegativity, monotonicity, translation/scaling/negation/transpose invariances,
   the comparison `S(T) ≤ W(T) ≤ 2 S(T)` when `0 ∈ T`, and contraction of `W` under left or right
   contractive matrix compression.
3. **One-matrix and two-point lower bounds**: exact expectation `𝔼|g^T A h| = √(2/π) 𝔼‖A h‖₂`,
   operator-norm lower bounds `(2/π) ‖A‖ ≤ 𝔼|g^T A h|` and `(1/π) ‖A - B‖ ≤ S({A, B})`, second and
   fourth Gaussian chaos moments (`𝔼(g^T D h)^2 = ‖D‖_HS^2`, `𝔼(g^T D h)^4 ≤ 9 ‖D‖_HS^4`), and the
   Hilbert–Schmidt two-point bound `(1/6) ‖A - B‖_HS ≤ S({A, B})`.
4. **Support seminorm on symmetric convex bodies**: `supportSup K` and `supportSeminorm K` for a
   nonempty, compact, convex, negation-symmetric set `K ⊆ Matrix (Fin d) (Fin n) ℝ`, plus the
   identity `∫ supportSup (conv(T ∪ -T)) (g h^T) = W(T)`.
5. **Convex separation and convex packing numbers**: `IsConvexlySeparated` and
   `convexPackingNumber` ($\widehat{P}(E, a)$) with respect to the Euclidean operator norm,
   including pairwise separation, subsequence invariance, comparison with `Metric.packingNumber`,
   boundedness finiteness, monotonicity/antitonicity, and `ℕ`-witness extraction.

## Main declarations

- `Papers.arxiv_2609_23558.stdGaussianPair`, `Papers.arxiv_2609_23558.bilinearForm`,
  `Papers.arxiv_2609_23558.bilinearGaussianWidth`,
  `Papers.arxiv_2609_23558.absBilinearGaussianWidth`
- `Papers.arxiv_2609_23558.bilinearGaussianWidth_le_absBilinearGaussianWidth`,
  `Papers.arxiv_2609_23558.absBilinearGaussianWidth_le_two_mul_bilinearGaussianWidth`,
  `Papers.arxiv_2609_23558.absBilinearGaussianWidth_image_mul_left_le`,
  `Papers.arxiv_2609_23558.absBilinearGaussianWidth_image_mul_right_le`
- `Papers.arxiv_2609_23558.integral_abs_bilinearForm_eq`,
  `Papers.arxiv_2609_23558.two_div_pi_mul_opNorm_le_integral_abs_bilinearForm`,
  `Papers.arxiv_2609_23558.bilinearGaussianWidth_pair_eq`,
  `Papers.arxiv_2609_23558.one_div_pi_mul_opNorm_sub_le_bilinearGaussianWidth_pair`,
  `Papers.arxiv_2609_23558.integral_sq_bilinearForm`,
  `Papers.arxiv_2609_23558.integral_pow_four_bilinearForm_le`,
  `Papers.arxiv_2609_23558.one_div_six_mul_frobNorm_sub_le_bilinearGaussianWidth_pair`
- `Papers.arxiv_2609_23558.supportSup`, `Papers.arxiv_2609_23558.supportSeminorm`,
  `Papers.arxiv_2609_23558.integral_supportSup_symConvexHull_eq`
- `Papers.arxiv_2609_23558.IsConvexlySeparated`,
  `Papers.arxiv_2609_23558.convexPackingNumber`,
  `Papers.arxiv_2609_23558.convexPackingNumber_le_packingNumber`,
  `Papers.arxiv_2609_23558.convexPackingNumber_lt_top`,
  `Papers.arxiv_2609_23558.exists_isConvexlySeparated_toNat`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`:
  - Section 1, `\label{eq:widths}` (lines 91–101): `stdGaussianPair`, `bilinearForm`,
    `bilinearGaussianWidth`, `absBilinearGaussianWidth`, and basic width invariances.
  - Section 1, `\label{eq:convex-packing-definition}` (lines 124–133): `IsConvexlySeparated`,
    `convexPackingNumber`, and packing/finiteness properties.
  - Section 1,
    `\label{eq:two-point}` (lines 142–158): elementary width comparisons, compression contraction,
    and one-matrix / two-point lower bounds.
  - Section 4 setup (lines 508–517, 637–639): `supportSup`, `supportSeminorm`, and symmetric
    convex hull preservation of `absBilinearGaussianWidth`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace MatrixOrder ENNReal NNReal
  Pointwise

namespace Papers.arxiv_2609_23558

/-! ### 1. Standard Gaussian Pair and Bilinear Form -/

/-- Product measure of independent standard Gaussian vectors on `ℝ^d` and `ℝ^n`. -/
def stdGaussianPair (d n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- Definitional expansion of `stdGaussianPair`. -/
theorem stdGaussianPair_def (d n : ℕ) :
    stdGaussianPair d n =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) := rfl

/-- `stdGaussianPair d n` is a probability measure. -/
instance isProbabilityMeasure_stdGaussianPair (d n : ℕ) :
    IsProbabilityMeasure (stdGaussianPair d n) := by rw [stdGaussianPair_def]; infer_instance

/-- The Euclidean bilinear form `g^T A h = ⟪g, A h⟫_ℝ` associated with a `d × n` real matrix `A`. -/
def bilinearForm {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪g, A.toEuclideanLin h⟫

/-- Definitional expansion of `bilinearForm`. -/
theorem bilinearForm_def {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin n)) :
    bilinearForm A g h = ⟪g, A.toEuclideanLin h⟫ := rfl

/-- Coordinate sum formula for `bilinearForm`. -/
@[grind =]
theorem bilinearForm_apply {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin n)) :
    bilinearForm A g h = ∑ i : Fin d, ∑ j : Fin n, g.ofLp i * A i j * h.ofLp j := by
  rw [bilinearForm_def, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : (A.toEuclideanLin h).ofLp i = ∑ j : Fin n, A i j * h.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [RCLike.inner_apply, conj_trivial, hlin, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

section BilinearAlgebra
variable {d n : ℕ} (A B : Matrix (Fin d) (Fin n) ℝ)
  (g g₁ g₂ : EuclideanSpace ℝ (Fin d)) (h h₁ h₂ : EuclideanSpace ℝ (Fin n)) (c : ℝ)

@[simp] theorem bilinearForm_zero_matrix :
    bilinearForm (0 : Matrix (Fin d) (Fin n) ℝ) g h = 0 := by simp [bilinearForm_apply]
@[simp] theorem bilinearForm_zero_left : bilinearForm A 0 h = 0 := by simp [bilinearForm_apply]
@[simp] theorem bilinearForm_zero_right : bilinearForm A g 0 = 0 := by simp [bilinearForm_apply]

/-- Linearity of `bilinearForm` in the matrix argument under addition. -/
theorem bilinearForm_add_matrix :
    bilinearForm (A + B) g h = bilinearForm A g h + bilinearForm B g h := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, map_add, LinearMap.add_apply,
    inner_add_right]

/-- Linearity of `bilinearForm` in the matrix argument under subtraction. -/
theorem bilinearForm_sub_matrix :
    bilinearForm (A - B) g h = bilinearForm A g h - bilinearForm B g h := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, map_sub, LinearMap.sub_apply,
    inner_sub_right]

/-- Linearity of `bilinearForm` in the matrix argument under negation. -/
theorem bilinearForm_neg_matrix : bilinearForm (-A) g h = -bilinearForm A g h := by
  rw [bilinearForm_def, bilinearForm_def, map_neg, LinearMap.neg_apply, inner_neg_right]

/-- Linearity of `bilinearForm` in the matrix argument under scalar multiplication. -/
theorem bilinearForm_smul_matrix : bilinearForm (c • A) g h = c * bilinearForm A g h := by
  rw [bilinearForm_def, bilinearForm_def, map_smul, LinearMap.smul_apply, real_inner_smul_right]

/-- Linearity of `bilinearForm` in the left vector `g` under addition. -/
theorem bilinearForm_add_left :
    bilinearForm A (g₁ + g₂) h = bilinearForm A g₁ h + bilinearForm A g₂ h := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, inner_add_left]

/-- Linearity of `bilinearForm` in the left vector `g` under subtraction. -/
theorem bilinearForm_sub_left :
    bilinearForm A (g₁ - g₂) h = bilinearForm A g₁ h - bilinearForm A g₂ h := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, inner_sub_left]

/-- Linearity of `bilinearForm` in the left vector `g` under negation. -/
theorem bilinearForm_neg_left : bilinearForm A (-g) h = -bilinearForm A g h := by
  rw [bilinearForm_def, bilinearForm_def, inner_neg_left]

/-- Linearity of `bilinearForm` in the left vector `g` under scalar multiplication. -/
theorem bilinearForm_smul_left : bilinearForm A (c • g) h = c * bilinearForm A g h := by
  rw [bilinearForm_def, bilinearForm_def, real_inner_smul_left]

/-- Linearity of `bilinearForm` in the right vector `h` under addition. -/
theorem bilinearForm_add_right :
    bilinearForm A g (h₁ + h₂) = bilinearForm A g h₁ + bilinearForm A g h₂ := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, map_add, inner_add_right]

/-- Linearity of `bilinearForm` in the right vector `h` under subtraction. -/
theorem bilinearForm_sub_right :
    bilinearForm A g (h₁ - h₂) = bilinearForm A g h₁ - bilinearForm A g h₂ := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, map_sub, inner_sub_right]

/-- Linearity of `bilinearForm` in the right vector `h` under negation. -/
theorem bilinearForm_neg_right : bilinearForm A g (-h) = -bilinearForm A g h := by
  rw [bilinearForm_def, bilinearForm_def, map_neg, inner_neg_right]

/-- Linearity of `bilinearForm` in the right vector `h` under scalar multiplication. -/
theorem bilinearForm_smul_right : bilinearForm A g (c • h) = c * bilinearForm A g h := by
  rw [bilinearForm_def, bilinearForm_def, map_smul, real_inner_smul_right]
end BilinearAlgebra

private lemma norm_toEuclideanLin_le {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin h‖ ≤ ‖A‖ * ‖h‖ :=
  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm h

private lemma toEuclideanLin_mul_apply {d' d n : ℕ} (U : Matrix (Fin d') (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    (U * A).toEuclideanLin h = U.toEuclideanLin (A.toEuclideanLin h) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]

/-- Left matrix multiplication identity `(Uᵀ g)^T A h = g^T (U A) h`. -/
theorem bilinearForm_mul_left {d' d n : ℕ} (U : Matrix (Fin d') (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin d'))
    (h : EuclideanSpace ℝ (Fin n)) :
    bilinearForm (U * A) g h = bilinearForm A (Uᵀ.toEuclideanLin g) h := by
  rw [bilinearForm_def, bilinearForm_def, toEuclideanLin_mul_apply,
    ← Matrix.conjTranspose_eq_transpose_of_trivial U,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Right matrix multiplication identity `g^T (A V) h = g^T A (V h)`. -/
theorem bilinearForm_mul_right {d n n' : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n') ℝ) (g : EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin n')) :
    bilinearForm (A * V) g h = bilinearForm A g (V.toEuclideanLin h) := by
  rw [bilinearForm_def, bilinearForm_def, toEuclideanLin_mul_apply]

/-- Operator-norm Cauchy–Schwarz bound `|g^T A h| ≤ ‖A‖ * ‖g‖ * ‖h‖`. -/
theorem abs_bilinearForm_le {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin n)) :
    |bilinearForm A g h| ≤ ‖A‖ * ‖g‖ * ‖h‖ := by
  calc |bilinearForm A g h| ≤ ‖g‖ * ‖A.toEuclideanLin h‖ := abs_real_inner_le_norm g _
    _ ≤ ‖g‖ * (‖A‖ * ‖h‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A h) (norm_nonneg g)
    _ = ‖A‖ * ‖g‖ * ‖h‖ := by ring

/-- Transpose symmetry `h^T A^T g = g^T A h`. -/
theorem bilinearForm_transpose {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin n)) :
    bilinearForm Aᵀ h g = bilinearForm A g h := by
  simp only [bilinearForm_apply, Matrix.transpose_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one Frobenius pairing identity `g^T A h = ⟨A, g h^T⟩`. -/
theorem bilinearForm_eq_frobeniusBilin_vecMulVec {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin n)) :
    bilinearForm A g h =
      frobeniusBilin (Fin d) (Fin n) A (Matrix.vecMulVec g.ofLp h.ofLp) := by
  simp only [bilinearForm_apply, frobeniusBilin_apply, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Joint continuity of `(g, h) ↦ bilinearForm A g h`. -/
theorem continuous_bilinearForm {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Continuous (fun gh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      bilinearForm A gh.1 gh.2) := by simp only [bilinearForm_apply]; fun_prop

/-! ### 2. Bilinear Gaussian Widths and Basic Invariances -/

/-- Signed bilinear Gaussian width `S(T) = 𝔼 sup_{A ∈ T} g^T A h` for a finite matrix family `T`
(and `0` when `T = ∅`). -/
def bilinearGaussianWidth {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) : ℝ :=
  if hT : T.Nonempty then
    ∫ gh, T.sup' hT (fun A ↦ bilinearForm A gh.1 gh.2) ∂(stdGaussianPair d n) else 0

/-- Absolute bilinear Gaussian width `W(T) = 𝔼 sup_{A ∈ T} |g^T A h|` for a finite matrix family `T`
(and `0` when `T = ∅`). -/
def absBilinearGaussianWidth {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) : ℝ :=
  if hT : T.Nonempty then
    ∫ gh, T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|) ∂(stdGaussianPair d n) else 0

/-- Definitional expansion of `bilinearGaussianWidth`. -/
theorem bilinearGaussianWidth_def {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    bilinearGaussianWidth T = if hT : T.Nonempty then
      ∫ gh, T.sup' hT (fun A ↦ bilinearForm A gh.1 gh.2) ∂(stdGaussianPair d n) else 0 := rfl

/-- Definitional expansion of `absBilinearGaussianWidth`. -/
theorem absBilinearGaussianWidth_def {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    absBilinearGaussianWidth T = if hT : T.Nonempty then
      ∫ gh, T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|) ∂(stdGaussianPair d n) else 0 := rfl

/-- Unfolding `bilinearGaussianWidth` on a nonempty finite set `T`. -/
theorem bilinearGaussianWidth_of_nonempty {d n : ℕ} {T : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hT : T.Nonempty) : bilinearGaussianWidth T =
      ∫ gh, T.sup' hT (fun A ↦ bilinearForm A gh.1 gh.2) ∂(stdGaussianPair d n) := by
  rw [bilinearGaussianWidth_def, dite_eq_left hT]

/-- Unfolding `absBilinearGaussianWidth` on a nonempty finite set `T`. -/
theorem absBilinearGaussianWidth_of_nonempty {d n : ℕ} {T : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hT : T.Nonempty) : absBilinearGaussianWidth T =
      ∫ gh, T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|) ∂(stdGaussianPair d n) := by
  rw [absBilinearGaussianWidth_def, dite_eq_left hT]

@[simp] theorem bilinearGaussianWidth_empty {d n : ℕ} :
    bilinearGaussianWidth (∅ : Finset (Matrix (Fin d) (Fin n) ℝ)) = 0 := by
  simp [bilinearGaussianWidth_def]

@[simp] theorem absBilinearGaussianWidth_empty {d n : ℕ} :
    absBilinearGaussianWidth (∅ : Finset (Matrix (Fin d) (Fin n) ℝ)) = 0 := by
  simp [absBilinearGaussianWidth_def]

private lemma integrable_norm_stdGaussian (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖) (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
  IsGaussian.integrable_id.norm

/-- Integrability of `(g, h) ↦ bilinearForm A g h` under `stdGaussianPair d n`. -/
theorem integrable_bilinearForm {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Integrable (fun gh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      bilinearForm A gh.1 gh.2) (stdGaussianPair d n) := by
  rw [stdGaussianPair_def]
  refine (((integrable_norm_stdGaussian d).const_mul ‖A‖).mul_prod
    (integrable_norm_stdGaussian n)).mono' (continuous_bilinearForm A).aestronglyMeasurable
    (Eventually.of_forall fun gh ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_bilinearForm_le A gh.1 gh.2

/-- Integrability of `(g, h) ↦ |bilinearForm A g h|` under `stdGaussianPair d n`. -/
theorem integrable_abs_bilinearForm {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Integrable (fun gh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      |bilinearForm A gh.1 gh.2|) (stdGaussianPair d n) := (integrable_bilinearForm A).abs

/-- Integrability of the pointwise supremum `sup_{A ∈ T} g^T A h` under `stdGaussianPair d n`. -/
theorem integrable_sup'_bilinearForm {d n : ℕ} {T : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hT : T.Nonempty) :
    Integrable (fun gh ↦ T.sup' hT (fun A ↦ bilinearForm A gh.1 gh.2)) (stdGaussianPair d n) :=
  integrable_finset_sup' hT fun A _ ↦ integrable_bilinearForm A

/-- Integrability of the pointwise supremum `sup_{A ∈ T} |g^T A h|` under `stdGaussianPair d n`. -/
theorem integrable_sup'_abs_bilinearForm {d n : ℕ} {T : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hT : T.Nonempty) :
    Integrable (fun gh ↦ T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|)) (stdGaussianPair d n) :=
  integrable_finset_sup' hT fun A _ ↦ integrable_abs_bilinearForm A

/-- Centered expectation `𝔼[g^T A h] = 0` under `stdGaussianPair d n`. -/
@[simp]
theorem integral_bilinearForm {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    ∫ gh, bilinearForm A gh.1 gh.2 ∂(stdGaussianPair d n) = 0 := by
  have hint := integrable_bilinearForm A; rw [stdGaussianPair_def] at hint ⊢
  rw [integral_prod_symm _ hint]
  have hzero : ∀ h : EuclideanSpace ℝ (Fin n),
      (∫ g, bilinearForm A g h ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := fun h ↦ by
    have hL : (fun g : EuclideanSpace ℝ (Fin d) ↦ bilinearForm A g h) =
        ⇑(innerSL ℝ (A.toEuclideanLin h)) := by ext g; rw [bilinearForm_def, real_inner_comm]; rfl
    rw [hL, integral_strongDual_stdGaussian]
  simp_rw [hzero]; exact integral_zero _ _

@[simp] theorem bilinearGaussianWidth_singleton {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    bilinearGaussianWidth {A} = 0 := by
  rw [bilinearGaussianWidth_of_nonempty (Finset.singleton_nonempty A)]
  simp only [Finset.sup'_singleton]; exact integral_bilinearForm A

@[simp] theorem absBilinearGaussianWidth_singleton {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    absBilinearGaussianWidth {A} = ∫ gh, |bilinearForm A gh.1 gh.2| ∂(stdGaussianPair d n) := by
  rw [absBilinearGaussianWidth_of_nonempty (Finset.singleton_nonempty A)]
  simp only [Finset.sup'_singleton]

theorem absBilinearGaussianWidth_singleton_zero {d n : ℕ} :
    absBilinearGaussianWidth ({0} : Finset (Matrix (Fin d) (Fin n) ℝ)) = 0 := by simp

/-- Nonnegativity of `bilinearGaussianWidth` for every finite family `T`. -/
theorem bilinearGaussianWidth_nonneg {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    0 ≤ bilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hT
    rw [bilinearGaussianWidth_of_nonempty ⟨A₀, hA₀⟩, ← integral_bilinearForm A₀]
    exact integral_mono (integrable_bilinearForm A₀) (integrable_sup'_bilinearForm ⟨A₀, hA₀⟩)
      fun gh ↦ Finset.le_sup' (fun A ↦ bilinearForm A gh.1 gh.2) hA₀
  · simp [bilinearGaussianWidth_def, hT]

/-- Nonnegativity of `absBilinearGaussianWidth` for every finite family `T`. -/
theorem absBilinearGaussianWidth_nonneg {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    0 ≤ absBilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hT; rw [absBilinearGaussianWidth_of_nonempty ⟨A₀, hA₀⟩]
    exact integral_nonneg fun gh ↦ (abs_nonneg _).trans
      (Finset.le_sup' (fun A ↦ |bilinearForm A gh.1 gh.2|) hA₀)
  · simp [absBilinearGaussianWidth_def, hT]

/-- Monotonicity of `bilinearGaussianWidth` on nonempty finite matrix families. -/
theorem bilinearGaussianWidth_mono {d n : ℕ} {T₁ T₂ : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hT₁ : T₁.Nonempty) (hsub : T₁ ⊆ T₂) :
    bilinearGaussianWidth T₁ ≤ bilinearGaussianWidth T₂ := by
  rw [bilinearGaussianWidth_of_nonempty hT₁, bilinearGaussianWidth_of_nonempty (hT₁.mono hsub)]
  exact integral_mono (integrable_sup'_bilinearForm hT₁)
    (integrable_sup'_bilinearForm (hT₁.mono hsub))
    fun gh ↦ Finset.sup'_mono (fun A ↦ bilinearForm A gh.1 gh.2) hsub hT₁

/-- Unconditional monotonicity of `absBilinearGaussianWidth` under subset inclusion. -/
theorem absBilinearGaussianWidth_mono {d n : ℕ} {T₁ T₂ : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hsub : T₁ ⊆ T₂) : absBilinearGaussianWidth T₁ ≤ absBilinearGaussianWidth T₂ := by
  by_cases hT₁ : T₁.Nonempty
  · rw [absBilinearGaussianWidth_of_nonempty hT₁,
      absBilinearGaussianWidth_of_nonempty (hT₁.mono hsub)]
    exact integral_mono (integrable_sup'_abs_bilinearForm hT₁)
      (integrable_sup'_abs_bilinearForm (hT₁.mono hsub))
      fun gh ↦ Finset.sup'_mono (fun A ↦ |bilinearForm A gh.1 gh.2|) hsub hT₁
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT₁, absBilinearGaussianWidth_empty]
    exact absBilinearGaussianWidth_nonneg T₂

/-- Right translation invariance `S(T + A₀) = S(T)`. -/
theorem bilinearGaussianWidth_image_add_right {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) (A₀ : Matrix (Fin d) (Fin n) ℝ) :
    bilinearGaussianWidth (T.image (· + A₀)) = bilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · have himg : (T.image (· + A₀)).Nonempty := hT.image _
    rw [bilinearGaussianWidth_of_nonempty himg, bilinearGaussianWidth_of_nonempty hT]
    have hpt : ∀ gh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n),
        (T.image (· + A₀)).sup' himg (fun A ↦ bilinearForm A gh.1 gh.2) =
          T.sup' hT (fun A ↦ bilinearForm A gh.1 gh.2) + bilinearForm A₀ gh.1 gh.2 := fun gh ↦ by
      rw [Finset.sup'_image, Finset.apply_sup'_eq_sup'_comp hT
        (g := (· + bilinearForm A₀ gh.1 gh.2)) (fun x y ↦ (max_add_add_right x y _).symm)]
      simp_rw [Function.comp_def, bilinearForm_add_matrix]
    simp_rw [hpt]; rw [integral_add (integrable_sup'_bilinearForm hT) (integrable_bilinearForm A₀),
      integral_bilinearForm, add_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Left translation invariance `S(A₀ + T) = S(T)`. -/
theorem bilinearGaussianWidth_image_add_left {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) (A₀ : Matrix (Fin d) (Fin n) ℝ) :
    bilinearGaussianWidth (T.image (A₀ + ·)) = bilinearGaussianWidth T := by
  have heq : T.image (A₀ + ·) = T.image (· + A₀) := by ext B; simp [add_comm]
  rw [heq, bilinearGaussianWidth_image_add_right]

/-- Subtraction translation invariance `S(T - A₀) = S(T)`. -/
theorem bilinearGaussianWidth_image_sub {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) (A₀ : Matrix (Fin d) (Fin n) ℝ) :
    bilinearGaussianWidth (T.image (· - A₀)) = bilinearGaussianWidth T := by
  have heq : T.image (· - A₀) = T.image (· + -A₀) := by ext B; simp [sub_eq_add_neg]
  rw [heq, bilinearGaussianWidth_image_add_right]

/-- Positive homogeneity `S(c • T) = c * S(T)` for `c ≥ 0`. -/
theorem bilinearGaussianWidth_image_smul {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {c : ℝ} (hc : 0 ≤ c) :
    bilinearGaussianWidth (T.image (c • ·)) = c * bilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · rw [bilinearGaussianWidth_of_nonempty (hT.image _), bilinearGaussianWidth_of_nonempty hT,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only; rw [Finset.sup'_image, Finset.apply_sup'_eq_sup'_comp hT (g := (c * ·))
      (fun x y ↦ mul_max_of_nonneg x y hc)]
    simp_rw [Function.comp_def, bilinearForm_smul_matrix]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Absolute homogeneity `W(c • T) = |c| * W(T)` for every `c : ℝ`. -/
theorem absBilinearGaussianWidth_image_smul {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) (c : ℝ) :
    absBilinearGaussianWidth (T.image (c • ·)) = |c| * absBilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · rw [absBilinearGaussianWidth_of_nonempty (hT.image _), absBilinearGaussianWidth_of_nonempty hT,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only; rw [Finset.sup'_image, Finset.apply_sup'_eq_sup'_comp hT (g := (|c| * ·))
      (fun x y ↦ mul_max_of_nonneg x y (abs_nonneg c))]
    simp_rw [Function.comp_def, bilinearForm_smul_matrix, abs_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Negation invariance `W(-T) = W(T)`. -/
theorem absBilinearGaussianWidth_image_neg {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    absBilinearGaussianWidth (T.image (- ·)) = absBilinearGaussianWidth T := by
  have heq : T.image (- ·) = T.image ((-1 : ℝ) • ·) := by ext B; simp
  rw [heq, absBilinearGaussianWidth_image_smul]; simp

private lemma measurePreserving_neg_fst_stdGaussianPair (d n : ℕ) :
    MeasurePreserving ((MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).prodCongr
      (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin n))))
      (stdGaussianPair d n) (stdGaussianPair d n) := by
  rw [stdGaussianPair_def]
  exact MeasurePreserving.prod
    ⟨(MeasurableEquiv.neg _).measurable, IsGaussian.map_neg_eq_self _ integral_id_stdGaussian⟩
    (MeasurePreserving.id _)

/-- Negation invariance `S(-T) = S(T)` by symmetry of the standard Gaussian vector `g`. -/
theorem bilinearGaussianWidth_image_neg {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    bilinearGaussianWidth (T.image (- ·)) = bilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · have himg : (T.image (- ·)).Nonempty := hT.image _
    rw [bilinearGaussianWidth_of_nonempty himg, bilinearGaussianWidth_of_nonempty hT,
      ← (measurePreserving_neg_fst_stdGaussianPair d n).integral_comp'
        (g := fun gh ↦ T.sup' hT (fun A ↦ bilinearForm A gh.1 gh.2))]
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only; rw [Finset.sup'_image]; refine Finset.sup'_congr himg.of_image rfl fun A _ ↦ ?_
    change bilinearForm (-A) gh.1 gh.2 = bilinearForm A (-gh.1) gh.2
    rw [bilinearForm_neg_matrix, bilinearForm_neg_left]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Transpose invariance `S(T^T) = S(T)`. -/
theorem bilinearGaussianWidth_image_transpose {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    bilinearGaussianWidth (T.image Matrix.transpose) = bilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · have himg : (T.image Matrix.transpose).Nonempty := hT.image _
    rw [bilinearGaussianWidth_of_nonempty himg, bilinearGaussianWidth_of_nonempty hT]
    have hswap : MeasurePreserving MeasurableEquiv.prodComm
        (stdGaussianPair d n) (stdGaussianPair n d) := by
      rw [stdGaussianPair_def, stdGaussianPair_def]; exact Measure.measurePreserving_swap
    rw [← hswap.integral_comp'
      (g := fun hg ↦ (T.image Matrix.transpose).sup' himg (fun B ↦ bilinearForm B hg.1 hg.2))]
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only; rw [Finset.sup'_image]
    exact Finset.sup'_congr hT rfl fun A _ ↦ bilinearForm_transpose A gh.1 gh.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Transpose invariance `W(T^T) = W(T)`. -/
theorem absBilinearGaussianWidth_image_transpose {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    absBilinearGaussianWidth (T.image Matrix.transpose) = absBilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · have himg : (T.image Matrix.transpose).Nonempty := hT.image _
    rw [absBilinearGaussianWidth_of_nonempty himg, absBilinearGaussianWidth_of_nonempty hT]
    have hswap : MeasurePreserving MeasurableEquiv.prodComm
        (stdGaussianPair d n) (stdGaussianPair n d) := by
      rw [stdGaussianPair_def, stdGaussianPair_def]; exact Measure.measurePreserving_swap
    rw [← hswap.integral_comp'
      (g := fun hg ↦ (T.image Matrix.transpose).sup' himg (fun B ↦ |bilinearForm B hg.1 hg.2|))]
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only; rw [Finset.sup'_image]; refine Finset.sup'_congr hT rfl fun A _ ↦ ?_
    change |bilinearForm Aᵀ gh.2 gh.1| = |bilinearForm A gh.1 gh.2|; rw [bilinearForm_transpose]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-! ### 3. Elementary Width Inequalities and Contraction Bounds -/

/-- Upper bound `S(T) ≤ W(T)` for every finite matrix family `T`. -/
theorem bilinearGaussianWidth_le_absBilinearGaussianWidth {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    bilinearGaussianWidth T ≤ absBilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · rw [bilinearGaussianWidth_of_nonempty hT, absBilinearGaussianWidth_of_nonempty hT]
    exact integral_mono (integrable_sup'_bilinearForm hT) (integrable_sup'_abs_bilinearForm hT)
      fun gh ↦ Finset.sup'_le hT _ fun A hA ↦
        (le_abs_self _).trans (Finset.le_sup' (fun B ↦ |bilinearForm B gh.1 gh.2|) hA)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Symmetry comparison `W(T) ≤ 2 * S(T)` when `0 ∈ T`. -/
theorem absBilinearGaussianWidth_le_two_mul_bilinearGaussianWidth {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} (h0 : 0 ∈ T) :
    absBilinearGaussianWidth T ≤ 2 * bilinearGaussianWidth T := by
  have hT : T.Nonempty := ⟨0, h0⟩
  rw [absBilinearGaussianWidth_of_nonempty hT, bilinearGaussianWidth_of_nonempty hT]
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun gh ↦ T.sup' hT (fun B ↦ bilinearForm B gh.1 gh.2)
  have hf_int : Integrable f (stdGaussianPair d n) := integrable_sup'_bilinearForm hT
  let negPair := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).prodCongr
    (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin n)))
  have hmp := measurePreserving_neg_fst_stdGaussianPair d n
  have hf_neg_int : Integrable (fun gh ↦ f (negPair gh)) (stdGaussianPair d n) :=
    hmp.integrable_comp_emb negPair.measurableEmbedding |>.mpr hf_int
  have hpt : ∀ gh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n),
      T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|) ≤ f gh + f (negPair gh) := fun gh ↦ by
    have h0_pos : 0 ≤ f gh := by
      have hle := Finset.le_sup' (fun B ↦ bilinearForm B gh.1 gh.2) h0
      rwa [bilinearForm_zero_matrix] at hle
    have h0_neg : 0 ≤ f (negPair gh) := by
      have hle := Finset.le_sup' (fun B ↦ bilinearForm B (negPair gh).1 (negPair gh).2) h0
      rwa [bilinearForm_zero_matrix] at hle
    refine Finset.sup'_le hT _ fun A hA ↦ ?_
    have hpos : bilinearForm A gh.1 gh.2 ≤ f gh :=
      Finset.le_sup' (fun B ↦ bilinearForm B gh.1 gh.2) hA
    have hneg : -bilinearForm A gh.1 gh.2 ≤ f (negPair gh) := by
      have hle := Finset.le_sup' (fun B ↦ bilinearForm B (-gh.1) gh.2) hA
      rwa [bilinearForm_neg_left] at hle
    by_cases hsgn : 0 ≤ bilinearForm A gh.1 gh.2
    · rw [abs_of_nonneg hsgn]; linarith
    · rw [abs_of_neg (lt_of_not_ge hsgn)]; linarith
  calc ∫ gh, T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|) ∂(stdGaussianPair d n)
      ≤ ∫ gh, (f gh + f (negPair gh)) ∂(stdGaussianPair d n) :=
        integral_mono (integrable_sup'_abs_bilinearForm hT) (hf_int.add hf_neg_int) hpt
    _ = (∫ gh, f gh ∂(stdGaussianPair d n)) + ∫ gh, f (negPair gh) ∂(stdGaussianPair d n) :=
        integral_add hf_int hf_neg_int
    _ = 2 * ∫ gh, f gh ∂(stdGaussianPair d n) := by rw [hmp.integral_comp']; ring

/-- Left contractive compression contracts `absBilinearGaussianWidth`:
for `U : Matrix (Fin d') (Fin d) ℝ` with `‖U‖ ≤ 1`, `W(U T) ≤ W(T)`. -/
theorem absBilinearGaussianWidth_image_mul_left_le {d' d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {U : Matrix (Fin d') (Fin d) ℝ} (hU : ‖U‖ ≤ 1) :
    absBilinearGaussianWidth (T.image (fun A ↦ U * A)) ≤ absBilinearGaussianWidth T := by
  by_cases hT : T.Nonempty
  · have himg : (T.image (fun A ↦ U * A)).Nonempty := hT.image _
    rw [absBilinearGaussianWidth_of_nonempty himg, absBilinearGaussianWidth_of_nonempty hT]
    let D : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Uᵀ
    have hD_norm : ‖D‖ ≤ 1 := by
      have hUt : ‖Uᵀ‖ ≤ 1 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        exact hU
      rwa [Matrix.l2_opNorm_def] at hUt
    let S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      CFC.sqrt (1 - D ∘L D.adjoint)
    let Tplus : EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) := D.comp (.fst ℝ _ _) + S.comp (.snd ℝ _ _)
    let negSnd := (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin d'))).prodCongr
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)))
    let Tminus : EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) := fun p ↦ Tplus (negSnd p)
    let μ₁ := stdGaussian (EuclideanSpace ℝ (Fin d'))
    let μ₂ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μ₃ := stdGaussian (EuclideanSpace ℝ (Fin n))
    have hmap_plus : (μ₁.prod μ₂).map Tplus = μ₂ := D.map_add_defect_stdGaussian hD_norm
    have hmp_negSnd : MeasurePreserving negSnd (μ₁.prod μ₂) (μ₁.prod μ₂) :=
      (MeasurePreserving.id μ₁).prod
        ⟨(MeasurableEquiv.neg _).measurable, IsGaussian.map_neg_eq_self _ integral_id_stdGaussian⟩
    have hmap_minus : (μ₁.prod μ₂).map Tminus = μ₂ := by
      change (μ₁.prod μ₂).map (Tplus ∘ negSnd) = μ₂
      rw [← Measure.map_map Tplus.measurable negSnd.measurable, hmp_negSnd.map_eq, hmap_plus]
    let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun gh ↦ T.sup' hT (fun A ↦ |bilinearForm A gh.1 gh.2|)
    have hφ_meas : AEStronglyMeasurable φ (μ₂.prod μ₃) :=
      (Continuous.finset_sup'_apply hT fun A _ ↦
        (continuous_bilinearForm A).abs).aestronglyMeasurable
    have hφ_int : Integrable φ (μ₂.prod μ₃) := integrable_sup'_abs_bilinearForm hT
    have hmp_plus : MeasurePreserving (Prod.map Tplus id)
        ((μ₁.prod μ₂).prod μ₃) (μ₂.prod μ₃) :=
      MeasurePreserving.prod ⟨Tplus.measurable, hmap_plus⟩ (MeasurePreserving.id μ₃)
    have hmp_minus : MeasurePreserving (Prod.map Tminus id)
        ((μ₁.prod μ₂).prod μ₃) (μ₂.prod μ₃) :=
      MeasurePreserving.prod ⟨Tplus.measurable.comp negSnd.measurable, hmap_minus⟩
        (MeasurePreserving.id μ₃)
    have hint_plus : Integrable (fun q ↦ φ (Prod.map Tplus id q)) ((μ₁.prod μ₂).prod μ₃) :=
      hmp_plus.integrable_comp hφ_meas |>.mpr hφ_int
    have hint_minus : Integrable (fun q ↦ φ (Prod.map Tminus id q)) ((μ₁.prod μ₂).prod μ₃) :=
      hmp_minus.integrable_comp hφ_meas |>.mpr hφ_int
    let ψ : EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun g₁h ↦ (T.image (fun A ↦ U * A)).sup' himg (fun B ↦ |bilinearForm B g₁h.1 g₁h.2|)
    have hψ_meas : AEStronglyMeasurable ψ (μ₁.prod μ₃) :=
      (Continuous.finset_sup'_apply himg fun B _ ↦
        (continuous_bilinearForm B).abs).aestronglyMeasurable
    let π₁₃ : (EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin n) := fun q ↦ (q.1.1, q.2)
    have hmp_π₁₃ : MeasurePreserving π₁₃ ((μ₁.prod μ₂).prod μ₃) (μ₁.prod μ₃) :=
      MeasurePreserving.prod measurePreserving_fst (MeasurePreserving.id μ₃)
    have hint_ψ : Integrable (fun q ↦ ψ (π₁₃ q)) ((μ₁.prod μ₂).prod μ₃) :=
      hmp_π₁₃.integrable_comp hψ_meas |>.mpr (integrable_sup'_abs_bilinearForm himg)
    have hpt : ∀ q : (EuclideanSpace ℝ (Fin d') × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin n),
        2 * ψ (π₁₃ q) ≤ φ (Prod.map Tplus id q) + φ (Prod.map Tminus id q) := fun q ↦ by
      dsimp only [ψ]
      rw [Finset.apply_sup'_eq_sup'_comp himg (g := (2 * ·))
        (fun x y ↦ mul_max_of_nonneg x y (by norm_num))]
      refine Finset.sup'_le himg _ fun B hB ↦ ?_
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      have hTp : Tplus q.1 = Uᵀ.toEuclideanLin q.1.1 + S q.1.2 := rfl
      have hTm : Tminus q.1 = Uᵀ.toEuclideanLin q.1.1 - S q.1.2 := by
        change D q.1.1 + S (-q.1.2) = Uᵀ.toEuclideanLin q.1.1 - S q.1.2
        rw [map_neg, ← sub_eq_add_neg]; rfl
      have hmid : 2 * |bilinearForm (U * A) q.1.1 q.2| ≤
          |bilinearForm A (Tplus q.1) q.2| + |bilinearForm A (Tminus q.1) q.2| := by
        have hsum : 2 * bilinearForm (U * A) q.1.1 q.2 =
            bilinearForm A (Tplus q.1) q.2 + bilinearForm A (Tminus q.1) q.2 := by
          rw [bilinearForm_mul_left, hTp, hTm, bilinearForm_add_left, bilinearForm_sub_left]; ring
        calc 2 * |bilinearForm (U * A) q.1.1 q.2|
            = |(2 : ℝ)| * |bilinearForm (U * A) q.1.1 q.2| := by
                rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ = |2 * bilinearForm (U * A) q.1.1 q.2| := (abs_mul 2 _).symm
          _ = |bilinearForm A (Tplus q.1) q.2 + bilinearForm A (Tminus q.1) q.2| := by rw [hsum]
          _ ≤ |bilinearForm A (Tplus q.1) q.2| + |bilinearForm A (Tminus q.1) q.2| :=
                abs_add_le _ _
      exact hmid.trans (add_le_add
        (Finset.le_sup' (fun C ↦ |bilinearForm C (Tplus q.1) q.2|) hA)
        (Finset.le_sup' (fun C ↦ |bilinearForm C (Tminus q.1) q.2|) hA))
    have hint_ineq : ∫ q, 2 * ψ (π₁₃ q) ∂((μ₁.prod μ₂).prod μ₃) ≤
        ∫ q, (φ (Prod.map Tplus id q) + φ (Prod.map Tminus id q)) ∂((μ₁.prod μ₂).prod μ₃) :=
      integral_mono (hint_ψ.const_mul 2) (hint_plus.add hint_minus) hpt
    have heq_π₁₃ : ∫ q, ψ (π₁₃ q) ∂((μ₁.prod μ₂).prod μ₃) = ∫ g₁h, ψ g₁h ∂(μ₁.prod μ₃) := by
      rw [← hmp_π₁₃.map_eq, integral_map hmp_π₁₃.measurable.aemeasurable (by rwa [hmp_π₁₃.map_eq])]
    have heq_plus : ∫ q, φ (Prod.map Tplus id q) ∂((μ₁.prod μ₂).prod μ₃) =
        ∫ gh, φ gh ∂(μ₂.prod μ₃) := by
      rw [← hmp_plus.map_eq, integral_map hmp_plus.measurable.aemeasurable
        (by rwa [hmp_plus.map_eq])]
    have heq_minus : ∫ q, φ (Prod.map Tminus id q) ∂((μ₁.prod μ₂).prod μ₃) =
        ∫ gh, φ gh ∂(μ₂.prod μ₃) := by
      rw [← hmp_minus.map_eq, integral_map hmp_minus.measurable.aemeasurable
        (by rwa [hmp_minus.map_eq])]
    rw [integral_const_mul, heq_π₁₃,
      integral_add (f := fun q ↦ φ (Prod.map Tplus id q))
        (g := fun q ↦ φ (Prod.map Tminus id q)) hint_plus hint_minus,
      heq_plus, heq_minus] at hint_ineq
    have hgoal : ∫ g₁h, ψ g₁h ∂(μ₁.prod μ₃) ≤ ∫ gh, φ gh ∂(μ₂.prod μ₃) := by linarith
    exact hgoal
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Right contractive compression contracts `absBilinearGaussianWidth`:
for `V : Matrix (Fin n) (Fin n') ℝ` with `‖V‖ ≤ 1`, `W(T V) ≤ W(T)`. -/
theorem absBilinearGaussianWidth_image_mul_right_le {d n n' : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {V : Matrix (Fin n) (Fin n') ℝ} (hV : ‖V‖ ≤ 1) :
    absBilinearGaussianWidth (T.image (fun A ↦ A * V)) ≤ absBilinearGaussianWidth T := by
  have hVt : ‖Vᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; exact hV
  have himg : (T.image (fun A ↦ A * V)).image Matrix.transpose =
      (T.image Matrix.transpose).image (fun B ↦ Vᵀ * B) := by
    ext C; simp [Finset.mem_image, Matrix.transpose_mul]
  rw [← absBilinearGaussianWidth_image_transpose (T.image (fun A ↦ A * V)), himg,
    ← absBilinearGaussianWidth_image_transpose T]
  exact absBilinearGaussianWidth_image_mul_left_le (T.image Matrix.transpose) hVt

/-! ### 4. One-Matrix and Two-Point Operator & Hilbert–Schmidt Lower Bounds -/

private lemma integral_abs_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ g, |⟪v, g⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = Real.sqrt (2 / Real.pi) * ‖v‖ := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ ⟪v, g⟫) =
      gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    rw [← multivariateGaussian_zero_one]
    have h := TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) v Matrix.PosSemidef.one
    have hq : ⟪v, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v⟫ = ‖v‖ ^ 2 := by
      rw [show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v by
        ext i; simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq]
    simpa [hq] using h
  calc ∫ g, |⟪v, g⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      = ∫ x : ℝ, |x| ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ ⟪v, g⟫)) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ x : ℝ, |x| ∂gaussianReal 0 (‖v‖ ^ 2).toNNReal := by rw [hmap]
    _ = Real.sqrt (2 * ((‖v‖ ^ 2).toNNReal : ℝ) / Real.pi) :=
        TauCeti.Probability.integral_abs_gaussianReal _
    _ = Real.sqrt (2 / Real.pi) * ‖v‖ := by
        rw [Real.coe_toNNReal _ (sq_nonneg ‖v‖),
          show 2 * ‖v‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖v‖ ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)]

/-- Exact one-matrix absolute width identity `𝔼|g^T A h| = √(2 / π) * 𝔼‖A h‖₂`. -/
theorem integral_abs_bilinearForm_eq {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    ∫ gh, |bilinearForm A gh.1 gh.2| ∂(stdGaussianPair d n) =
      Real.sqrt (2 / Real.pi) *
        ∫ h, ‖A.toEuclideanLin h‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hint := integrable_abs_bilinearForm A
  rw [stdGaussianPair_def] at hint ⊢
  rw [integral_prod_symm _ hint, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only
  have hcomm : ∀ g : EuclideanSpace ℝ (Fin d), |bilinearForm A g h| = |⟪A.toEuclideanLin h, g⟫| :=
    fun g ↦ by rw [bilinearForm_def, real_inner_comm]
  simp_rw [hcomm]; exact integral_abs_inner_stdGaussian (A.toEuclideanLin h)

/-- One-matrix operator-norm lower bound `(2 / π) * ‖A‖ ≤ 𝔼|g^T A h|`. -/
theorem two_div_pi_mul_opNorm_le_integral_abs_bilinearForm {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) :
    (2 / Real.pi) * ‖A‖ ≤ ∫ gh, |bilinearForm A gh.1 gh.2| ∂(stdGaussianPair d n) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A
  have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hint_Ah : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin h‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((integrable_norm_stdGaussian n).const_mul ‖A‖).mono' (by fun_prop)
      (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_toEuclideanLin_le A h)
  have hbound : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖L x‖ ≤ (∫ gh, |bilinearForm A gh.1 gh.2| ∂(stdGaussianPair d n)) / (2 / Real.pi) * ‖x‖ := by
    intro x
    by_cases hLx : ‖L x‖ = 0
    · rw [hLx]
      exact mul_nonneg (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hpos.le) (norm_nonneg x)
    · let v : EuclideanSpace ℝ (Fin d) := ‖L x‖⁻¹ • L x
      have hv_norm : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hLx]
      have hadj : ∀ h : EuclideanSpace ℝ (Fin n),
          ⟪Aᵀ.toEuclideanLin v, h⟫ = ⟪v, A.toEuclideanLin h⟫ := fun h ↦ by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      have hLx_le : ‖L x‖ ≤ ‖Aᵀ.toEuclideanLin v‖ * ‖x‖ := by
        calc ‖L x‖ = ‖L x‖⁻¹ * ‖L x‖ ^ 2 := by field_simp [hLx]
          _ = ‖L x‖⁻¹ * ⟪L x, L x⟫ := by rw [real_inner_self_eq_norm_sq]
          _ = ⟪v, A.toEuclideanLin x⟫ := by rw [← real_inner_smul_left]; rfl
          _ = ⟪Aᵀ.toEuclideanLin v, x⟫ := (hadj x).symm
          _ ≤ |⟪Aᵀ.toEuclideanLin v, x⟫| := le_abs_self _
          _ ≤ ‖Aᵀ.toEuclideanLin v‖ * ‖x‖ := abs_real_inner_le_norm _ _
      have hint_in : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ |⟪Aᵀ.toEuclideanLin v, h⟫|)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        (TauCeti.Probability.memLp_inner_stdGaussian (Aᵀ.toEuclideanLin v) 1 (by simp)
          |>.integrable le_rfl).abs
      have hmono : Real.sqrt (2 / Real.pi) * ‖Aᵀ.toEuclideanLin v‖ ≤
          ∫ h, ‖A.toEuclideanLin h‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        rw [← integral_abs_inner_stdGaussian]
        refine integral_mono hint_in hint_Ah fun h ↦ ?_
        rw [hadj h]
        calc |⟪v, A.toEuclideanLin h⟫|
            ≤ ‖v‖ * ‖A.toEuclideanLin h‖ := abs_real_inner_le_norm _ _
          _ = ‖A.toEuclideanLin h‖ := by rw [hv_norm, one_mul]
      have hAt_le : (2 / Real.pi) * ‖Aᵀ.toEuclideanLin v‖ ≤
          ∫ gh, |bilinearForm A gh.1 gh.2| ∂(stdGaussianPair d n) := by
        rw [integral_abs_bilinearForm_eq]
        calc (2 / Real.pi) * ‖Aᵀ.toEuclideanLin v‖
            = Real.sqrt (2 / Real.pi) * (Real.sqrt (2 / Real.pi) * ‖Aᵀ.toEuclideanLin v‖) := by
                rw [← mul_assoc, Real.mul_self_sqrt hpos.le]
          _ ≤ Real.sqrt (2 / Real.pi) *
                ∫ h, ‖A.toEuclideanLin h‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
                mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)
      exact hLx_le.trans
        (mul_le_mul_of_nonneg_right ((le_div_iff₀' hpos).mpr hAt_le) (norm_nonneg x))
  rw [Matrix.l2_opNorm_def, ← le_div_iff₀' hpos]
  exact ContinuousLinearMap.opNorm_le_bound L
    (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hpos.le) hbound

private lemma max_eq_half_add_abs_sub (x y : ℝ) :
    max x y = (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]; ring

/-- Two-point signed width identity `S({A, B}) = (1 / 2) * 𝔼|g^T (A - B) h|`. -/
theorem bilinearGaussianWidth_pair_eq {d n : ℕ} [DecidableEq (Matrix (Fin d) (Fin n) ℝ)]
    (A B : Matrix (Fin d) (Fin n) ℝ) :
    bilinearGaussianWidth {A, B} =
      (1 / 2 : ℝ) * ∫ gh, |bilinearForm (A - B) gh.1 gh.2| ∂(stdGaussianPair d n) := by
  have hne : ({A, B} : Finset (Matrix (Fin d) (Fin n) ℝ)).Nonempty :=
    ⟨A, Finset.mem_insert_self A {B}⟩
  rw [bilinearGaussianWidth_of_nonempty hne]
  have hcongr : (∫ gh, ({A, B} : Finset (Matrix (Fin d) (Fin n) ℝ)).sup' hne
        (fun C ↦ bilinearForm C gh.1 gh.2) ∂(stdGaussianPair d n)) =
      ∫ gh, (((1 / 2 : ℝ) * bilinearForm A gh.1 gh.2 + (1 / 2 : ℝ) * bilinearForm B gh.1 gh.2) +
        (1 / 2 : ℝ) * |bilinearForm (A - B) gh.1 gh.2|) ∂(stdGaussianPair d n) := by
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only
    rw [Finset.sup'_insert (Finset.singleton_nonempty B), Finset.sup'_singleton,
      max_eq_half_add_abs_sub, bilinearForm_sub_matrix]
  rw [hcongr]
  have hA := (integrable_bilinearForm A).const_mul (1 / 2 : ℝ)
  have hB := (integrable_bilinearForm B).const_mul (1 / 2 : ℝ)
  have hAB := (integrable_abs_bilinearForm (A - B)).const_mul (1 / 2 : ℝ)
  have h1 : ∫ gh, ((1 / 2 : ℝ) * bilinearForm A gh.1 gh.2 +
      (1 / 2 : ℝ) * bilinearForm B gh.1 gh.2 +
      (1 / 2 : ℝ) * |bilinearForm (A - B) gh.1 gh.2|) ∂(stdGaussianPair d n) =
      (∫ gh, ((1 / 2 : ℝ) * bilinearForm A gh.1 gh.2 +
        (1 / 2 : ℝ) * bilinearForm B gh.1 gh.2) ∂(stdGaussianPair d n)) +
      ∫ gh, (1 / 2 : ℝ) * |bilinearForm (A - B) gh.1 gh.2| ∂(stdGaussianPair d n) :=
    integral_add (hA.add hB) hAB
  have h2 : ∫ gh, ((1 / 2 : ℝ) * bilinearForm A gh.1 gh.2 +
      (1 / 2 : ℝ) * bilinearForm B gh.1 gh.2) ∂(stdGaussianPair d n) =
      (∫ gh, (1 / 2 : ℝ) * bilinearForm A gh.1 gh.2 ∂(stdGaussianPair d n)) +
      ∫ gh, (1 / 2 : ℝ) * bilinearForm B gh.1 gh.2 ∂(stdGaussianPair d n) :=
    integral_add hA hB
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_bilinearForm, integral_bilinearForm]
  ring

/-- Two-point operator-norm lower bound `(1 / π) * ‖A - B‖ ≤ S({A, B})`. -/
theorem one_div_pi_mul_opNorm_sub_le_bilinearGaussianWidth_pair {d n : ℕ}
    [DecidableEq (Matrix (Fin d) (Fin n) ℝ)] (A B : Matrix (Fin d) (Fin n) ℝ) :
    (1 / Real.pi) * ‖A - B‖ ≤ bilinearGaussianWidth {A, B} := by
  rw [bilinearGaussianWidth_pair_eq]
  have hhalf := mul_le_mul_of_nonneg_left
    (two_div_pi_mul_opNorm_le_integral_abs_bilinearForm (A - B)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc (1 / Real.pi) * ‖A - B‖ = (1 / 2 : ℝ) * ((2 / Real.pi) * ‖A - B‖) := by ring
    _ ≤ (1 / 2 : ℝ) * ∫ gh, |bilinearForm (A - B) gh.1 gh.2| ∂(stdGaussianPair d n) := hhalf

private lemma integrable_pow_bilinearForm {d n : ℕ} (D : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    Integrable (fun gh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦
      bilinearForm D gh.1 gh.2 ^ k) (stdGaussianPair d n) := by
  rw [stdGaussianPair_def]
  have hgk : ∀ m : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := fun m ↦ by
    cases k with
    | zero => simp
    | succ j =>
      exact (IsGaussian.memLp_id _ ((j + 1 : ℕ) : ℝ≥0) (by simp)).integrable_norm_pow
        (Nat.succ_ne_zero j)
  refine (((hgk d).const_mul (‖D‖ ^ k)).mul_prod (hgk n)).mono'
    ((continuous_bilinearForm D).pow k).aestronglyMeasurable (Eventually.of_forall fun gh ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc |bilinearForm D gh.1 gh.2| ^ k
      ≤ (‖D‖ * ‖gh.1‖ * ‖gh.2‖) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_bilinearForm_le D gh.1 gh.2) k
    _ = (‖D‖ ^ k * ‖gh.1‖ ^ k) * ‖gh.2‖ ^ k := by ring

private lemma rowVec_inner_eq {d n : ℕ} (D : Matrix (Fin d) (Fin n) ℝ) (i : Fin d)
    (h : EuclideanSpace ℝ (Fin n)) :
    (D.toEuclideanLin h).ofLp i = ⟪WithLp.toLp 2 (fun j ↦ D i j), h⟫ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_rowVec_norm_sq {d n : ℕ} (D : Matrix (Fin d) (Fin n) ℝ) :
    ∑ i : Fin d, ‖WithLp.toLp 2 (fun j ↦ D i j)‖ ^ 2 = Matrix.matrixFrobNorm D ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; simp

private lemma integral_norm_toEuclideanLin_sq_stdGaussian {d n : ℕ}
    (D : Matrix (Fin d) (Fin n) ℝ) :
    ∫ h, ‖D.toEuclideanLin h‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      Matrix.matrixFrobNorm D ^ 2 := by
  have hrow_int : ∀ i : Fin d, Integrable
      (fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪WithLp.toLp 2 (fun j ↦ D i j), h⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian (WithLp.toLp 2 (fun j ↦ D i j)) 2 (by simp)
        |>.integrable_norm_pow two_ne_zero)
  have hpt : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖D.toEuclideanLin h‖ ^ 2 = ∑ i : Fin d, ⟪WithLp.toLp 2 (fun j ↦ D i j), h⟫ ^ 2 := fun h ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [rowVec_inner_eq D i h]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ hrow_int i, ← sum_rowVec_norm_sq D]
  exact Finset.sum_congr rfl fun i _ ↦ TauCeti.Probability.integral_sq_inner_stdGaussian _

/-- Second moment of the homogeneous Gaussian chaos `𝔼[(g^T D h)^2] = ‖D‖_HS^2`. -/
theorem integral_sq_bilinearForm {d n : ℕ} (D : Matrix (Fin d) (Fin n) ℝ) :
    ∫ gh, bilinearForm D gh.1 gh.2 ^ 2 ∂(stdGaussianPair d n) =
      Matrix.matrixFrobNorm D ^ 2 := by
  have hint := integrable_pow_bilinearForm D 2
  rw [stdGaussianPair_def] at hint ⊢
  rw [integral_prod_symm _ hint]
  have hinner : ∀ h : EuclideanSpace ℝ (Fin n),
      (∫ g, bilinearForm D g h ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ‖D.toEuclideanLin h‖ ^ 2 := fun h ↦ by
    have hcomm : ∀ g : EuclideanSpace ℝ (Fin d),
        bilinearForm D g h ^ 2 = ⟪D.toEuclideanLin h, g⟫ ^ 2 :=
      fun g ↦ by rw [bilinearForm_def, real_inner_comm]
    simp_rw [hcomm]
    exact TauCeti.Probability.integral_sq_inner_stdGaussian (D.toEuclideanLin h)
  simp_rw [hinner]; exact integral_norm_toEuclideanLin_sq_stdGaussian D

/-- Fourth-moment upper bound `𝔼[(g^T D h)^4] ≤ 9 * ‖D‖_HS^4`. -/
theorem integral_pow_four_bilinearForm_le {d n : ℕ} (D : Matrix (Fin d) (Fin n) ℝ) :
    ∫ gh, bilinearForm D gh.1 gh.2 ^ 4 ∂(stdGaussianPair d n) ≤
      9 * Matrix.matrixFrobNorm D ^ 4 := by
  have hint := integrable_pow_bilinearForm D 4
  rw [stdGaussianPair_def] at hint ⊢
  rw [integral_prod_symm _ hint]
  have hinner : ∀ h : EuclideanSpace ℝ (Fin n),
      (∫ g, bilinearForm D g h ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        3 * ‖D.toEuclideanLin h‖ ^ 4 := fun h ↦ by
    have hcomm : ∀ g : EuclideanSpace ℝ (Fin d),
        bilinearForm D g h ^ 4 = ⟪D.toEuclideanLin h, g⟫ ^ 4 :=
      fun g ↦ by rw [bilinearForm_def, real_inner_comm]
    simp_rw [hcomm]
    exact TauCeti.Probability.integral_pow_four_inner_stdGaussian (D.toEuclideanLin h)
  simp_rw [hinner]; rw [integral_const_mul]
  let r : Fin d → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (fun j ↦ D i j)
  have hrow4 : ∀ i : Fin d, Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪r i, h⟫ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian (r i) 4 (by simp)
        |>.integrable_norm_pow (by norm_num))
  have hpair_int : ∀ i k : Fin d,
      Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪r i, h⟫ ^ 2 * ⟪r k, h⟫ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i k ↦ by
    refine ((hrow4 i).add (hrow4 k)).mono' (by fun_prop) (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Pi.add_apply]
    nlinarith [sq_nonneg (⟪r i, h⟫ ^ 2 - ⟪r k, h⟫ ^ 2)]
  have hpair_le : ∀ i k : Fin d,
      (∫ h, ⟪r i, h⟫ ^ 2 * ⟪r k, h⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        3 * (‖r i‖ ^ 2 * ‖r k‖ ^ 2) := fun i k ↦ by
    by_cases hri : ‖r i‖ = 0
    · simp [norm_eq_zero.mp hri]
    · by_cases hrk : ‖r k‖ = 0
      · simp [norm_eq_zero.mp hrk]
      · have hpos : 0 < 2 * ‖r i‖ ^ 2 * ‖r k‖ ^ 2 :=
          mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hri)) (sq_pos_of_ne_zero hrk)
        have hmul_le : 2 * ‖r i‖ ^ 2 * ‖r k‖ ^ 2 *
            (∫ h, ⟪r i, h⟫ ^ 2 * ⟪r k, h⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            ∫ h, (‖r k‖ ^ 4 * ⟪r i, h⟫ ^ 4 + ‖r i‖ ^ 4 * ⟪r k, h⟫ ^ 4)
              ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
          rw [← integral_const_mul]
          refine integral_mono ((hpair_int i k).const_mul _)
            (((hrow4 i).const_mul _).add ((hrow4 k).const_mul _)) fun h ↦ ?_
          dsimp only
          nlinarith [sq_nonneg (‖r k‖ ^ 2 * ⟪r i, h⟫ ^ 2 - ‖r i‖ ^ 2 * ⟪r k, h⟫ ^ 2)]
        rw [integral_add ((hrow4 i).const_mul _) ((hrow4 k).const_mul _),
          integral_const_mul, integral_const_mul,
          TauCeti.Probability.integral_pow_four_inner_stdGaussian,
          TauCeti.Probability.integral_pow_four_inner_stdGaussian] at hmul_le
        nlinarith
  have hexpand : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖D.toEuclideanLin h‖ ^ 4 = ∑ i : Fin d, ∑ k : Fin d, ⟪r i, h⟫ ^ 2 * ⟪r k, h⟫ ^ 2 := fun h ↦ by
    have hsq : ‖D.toEuclideanLin h‖ ^ 2 = ∑ i : Fin d, ⟪r i, h⟫ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [rowVec_inner_eq D i h]
    calc ‖D.toEuclideanLin h‖ ^ 4 = (‖D.toEuclideanLin h‖ ^ 2) ^ 2 := by ring
      _ = (∑ i : Fin d, ⟪r i, h⟫ ^ 2) * ∑ k : Fin d, ⟪r k, h⟫ ^ 2 := by rw [hsq, sq]
      _ = ∑ i : Fin d, ∑ k : Fin d, ⟪r i, h⟫ ^ 2 * ⟪r k, h⟫ ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have h4_le : ∫ h, ‖D.toEuclideanLin h‖ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      3 * Matrix.matrixFrobNorm D ^ 4 := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hpair_int i k]
    have hsum_sq : ∑ i : Fin d, ∑ k : Fin d, 3 * (‖r i‖ ^ 2 * ‖r k‖ ^ 2) =
        3 * (∑ i : Fin d, ‖r i‖ ^ 2) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sq]
    calc ∑ i : Fin d, ∫ h, (∑ k : Fin d, ⟪r i, h⟫ ^ 2 * ⟪r k, h⟫ ^ 2)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        = ∑ i : Fin d, ∑ k : Fin d,
            ∫ h, ⟪r i, h⟫ ^ 2 * ⟪r k, h⟫ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun k _ ↦ hpair_int i k
      _ ≤ ∑ i : Fin d, ∑ k : Fin d, 3 * (‖r i‖ ^ 2 * ‖r k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hpair_le i k
      _ = 3 * (∑ i : Fin d, ‖r i‖ ^ 2) ^ 2 := hsum_sq
      _ = 3 * Matrix.matrixFrobNorm D ^ 4 := by
          rw [sum_rowVec_norm_sq D]; ring
  linarith

/-- One-matrix Hilbert–Schmidt lower bound `(1 / 3) * ‖D‖_HS ≤ 𝔼|g^T D h|`. -/
theorem one_div_three_mul_frobNorm_le_integral_abs_bilinearForm {d n : ℕ}
    (D : Matrix (Fin d) (Fin n) ℝ) :
    (1 / 3 : ℝ) * Matrix.matrixFrobNorm D ≤
      ∫ gh, |bilinearForm D gh.1 gh.2| ∂(stdGaussianPair d n) := by
  let Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun gh ↦ |bilinearForm D gh.1 gh.2|
  have hZ_nn : ∀ gh, 0 ≤ Z gh := fun _ ↦ abs_nonneg _
  have hZ_meas : AEStronglyMeasurable Z (stdGaussianPair d n) :=
    (continuous_bilinearForm D).abs.aestronglyMeasurable
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) → ℝ := fun gh ↦ Z gh ^ (2 / 3 : ℝ)
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) → ℝ := fun gh ↦ Z gh ^ (4 / 3 : ℝ)
  have hf_pow : ∀ gh, |f gh| ^ (3 / 2 : ℝ) = Z gh := fun gh ↦ by
    dsimp only [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (hZ_nn gh) _), ← Real.rpow_mul (hZ_nn gh)]; norm_num
  have hg_pow : ∀ gh, |g gh| ^ (3 : ℝ) = bilinearForm D gh.1 gh.2 ^ 4 := fun gh ↦ by
    dsimp only [g, Z]
    rw [abs_of_nonneg (Real.rpow_nonneg (hZ_nn gh) _), ← Real.rpow_mul (hZ_nn gh),
      show (4 / 3 : ℝ) * 3 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    exact (by decide : Even 4).pow_abs (bilinearForm D gh.1 gh.2)
  have hf_mem : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) (stdGaussianPair d n) := by
    have hint : Integrable (fun gh ↦ ‖f gh‖ ^ (ENNReal.ofReal (3 / 2 : ℝ)).toReal)
        (stdGaussianPair d n) := by
      rw [ENNReal.toReal_ofReal (by norm_num)]
      simpa only [Real.norm_eq_abs, hf_pow] using integrable_abs_bilinearForm D
    rwa [integrable_norm_rpow_iff (hZ_meas.aemeasurable.pow_const _).aestronglyMeasurable
      (by positivity) ENNReal.ofReal_ne_top] at hint
  have hg_mem : MemLp g (ENNReal.ofReal (3 : ℝ)) (stdGaussianPair d n) := by
    have hint : Integrable (fun gh ↦ ‖g gh‖ ^ (ENNReal.ofReal (3 : ℝ)).toReal)
        (stdGaussianPair d n) := by
      rw [ENNReal.toReal_ofReal (by norm_num)]
      simpa only [Real.norm_eq_abs, hg_pow] using integrable_pow_bilinearForm D 4
    rwa [integrable_norm_rpow_iff (hZ_meas.aemeasurable.pow_const _).aestronglyMeasurable
      (by positivity) ENNReal.ofReal_ne_top] at hint
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun gh ↦ Real.rpow_nonneg (hZ_nn gh) _)
    (Eventually.of_forall fun gh ↦ Real.rpow_nonneg (hZ_nn gh) _) hf_mem hg_mem
  have hfg : (∫ gh, f gh * g gh ∂(stdGaussianPair d n)) = Matrix.matrixFrobNorm D ^ 2 := by
    rw [← integral_sq_bilinearForm D]
    refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
    dsimp only [f, g, Z]
    rw [← Real.rpow_add' (hZ_nn gh) (by norm_num),
      show (2 / 3 : ℝ) + 4 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  have hfp : (∫ gh, f gh ^ (3 / 2 : ℝ) ∂(stdGaussianPair d n)) =
      ∫ gh, Z gh ∂(stdGaussianPair d n) :=
    integral_congr_ae (Eventually.of_forall fun gh ↦ by
      have := hf_pow gh; rwa [abs_of_nonneg (Real.rpow_nonneg (hZ_nn gh) _)] at this)
  have hgq : (∫ gh, g gh ^ (3 : ℝ) ∂(stdGaussianPair d n)) =
      ∫ gh, bilinearForm D gh.1 gh.2 ^ 4 ∂(stdGaussianPair d n) :=
    integral_congr_ae (Eventually.of_forall fun gh ↦ by
      have := hg_pow gh; rwa [abs_of_nonneg (Real.rpow_nonneg (hZ_nn gh) _)] at this)
  rw [hfg, hfp, hgq] at hholder
  set I₁ := ∫ gh, Z gh ∂(stdGaussianPair d n)
  set I₄ := ∫ gh, bilinearForm D gh.1 gh.2 ^ 4 ∂(stdGaussianPair d n)
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg hZ_nn
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun gh ↦ by positivity
  have hcube : (Matrix.matrixFrobNorm D ^ 2) ^ 3 ≤ I₁ ^ 2 * I₄ := by
    have hp3 : (I₁ ^ (1 / (3 / 2 : ℝ)) * I₄ ^ (1 / (3 : ℝ))) ^ (3 : ℝ) = I₁ ^ 2 * I₄ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hI₁_nn _) (Real.rpow_nonneg hI₄_nn _),
        ← Real.rpow_mul hI₁_nn, ← Real.rpow_mul hI₄_nn]; norm_num
    calc (Matrix.matrixFrobNorm D ^ 2) ^ 3
        = (Matrix.matrixFrobNorm D ^ 2) ^ (3 : ℝ) := by norm_cast
      _ ≤ (I₁ ^ (1 / (3 / 2 : ℝ)) * I₄ ^ (1 / (3 : ℝ))) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) hholder (by norm_num)
      _ = I₁ ^ 2 * I₄ := hp3
  have hI₄_le : I₄ ≤ 9 * Matrix.matrixFrobNorm D ^ 4 := integral_pow_four_bilinearForm_le D
  by_cases hD0 : Matrix.matrixFrobNorm D = 0
  · rw [hD0, mul_zero]; exact hI₁_nn
  · have hD4_pos : 0 < Matrix.matrixFrobNorm D ^ 4 :=
      pow_pos (lt_of_le_of_ne (Matrix.matrixFrobNorm_nonneg D) (Ne.symm hD0)) 4
    have hmul : Matrix.matrixFrobNorm D ^ 6 ≤ 9 * I₁ ^ 2 * Matrix.matrixFrobNorm D ^ 4 := by
      calc Matrix.matrixFrobNorm D ^ 6 = (Matrix.matrixFrobNorm D ^ 2) ^ 3 := by ring
        _ ≤ I₁ ^ 2 * I₄ := hcube
        _ ≤ I₁ ^ 2 * (9 * Matrix.matrixFrobNorm D ^ 4) :=
            mul_le_mul_of_nonneg_left hI₄_le (sq_nonneg I₁)
        _ = 9 * I₁ ^ 2 * Matrix.matrixFrobNorm D ^ 4 := by ring
    have hsq_le : Matrix.matrixFrobNorm D ^ 2 ≤ 9 * I₁ ^ 2 :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hD4_pos)
    nlinarith [Matrix.matrixFrobNorm_nonneg D]

/-- Hilbert–Schmidt two-point lower bound `(1 / 6) * ‖A - B‖_HS ≤ S({A, B})`. -/
theorem one_div_six_mul_frobNorm_sub_le_bilinearGaussianWidth_pair {d n : ℕ}
    [DecidableEq (Matrix (Fin d) (Fin n) ℝ)] (A B : Matrix (Fin d) (Fin n) ℝ) :
    (1 / 6 : ℝ) * Matrix.matrixFrobNorm (A - B) ≤ bilinearGaussianWidth {A, B} := by
  rw [bilinearGaussianWidth_pair_eq]
  have h := mul_le_mul_of_nonneg_left
    (one_div_three_mul_frobNorm_le_integral_abs_bilinearForm (A - B))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc (1 / 6 : ℝ) * Matrix.matrixFrobNorm (A - B)
      = (1 / 2 : ℝ) * ((1 / 3 : ℝ) * Matrix.matrixFrobNorm (A - B)) := by ring
    _ ≤ (1 / 2 : ℝ) * ∫ gh, |bilinearForm (A - B) gh.1 gh.2| ∂(stdGaussianPair d n) := h

/-! ### 5. Support Seminorm on Symmetric Convex Bodies -/

/-- Support functional `α(X) = sup_{A ∈ K} ⟨A, X⟩` of a matrix set `K` with respect to the
Frobenius inner product. -/
def supportSup {d n : ℕ} (K : Set (Matrix (Fin d) (Fin n) ℝ))
    (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  sSup ((fun A ↦ frobeniusBilin (Fin d) (Fin n) A X) '' K)

/-- Definitional expansion of `supportSup`. -/
theorem supportSup_def {d n : ℕ} (K : Set (Matrix (Fin d) (Fin n) ℝ))
    (X : Matrix (Fin d) (Fin n) ℝ) :
    supportSup K X = sSup ((fun A ↦ frobeniusBilin (Fin d) (Fin n) A X) '' K) := rfl

private lemma continuous_frobeniusBilin_left {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Continuous (fun A : Matrix (Fin d) (Fin n) ℝ ↦ frobeniusBilin (Fin d) (Fin n) A X) := by
  simp only [frobeniusBilin_apply]; fun_prop

private lemma bddAbove_image_frobeniusBilin {d n : ℕ}
    {K : Set (Matrix (Fin d) (Fin n) ℝ)} (hK_cpt : IsCompact K)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    BddAbove ((fun A ↦ frobeniusBilin (Fin d) (Fin n) A X) '' K) :=
  (hK_cpt.image (continuous_frobeniusBilin_left X)).bddAbove

/-- Zero belongs to every nonempty, convex, negation-symmetric set `K`. -/
theorem zero_mem_of_nonempty_convex_symm {d n : ℕ}
    {K : Set (Matrix (Fin d) (Fin n) ℝ)} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ A ∈ K, -A ∈ K) :
    (0 : Matrix (Fin d) (Fin n) ℝ) ∈ K := by
  obtain ⟨A, hA⟩ := hK_ne
  have hmid := hK_conv hA (hK_sym A hA) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A) = 0 := by ext i j; simp
  rwa [hzero] at hmid

/-- Evaluation at `0` vanishes on any nonempty set `K`: `supportSup K 0 = 0`. -/
theorem supportSup_zero {d n : ℕ} {K : Set (Matrix (Fin d) (Fin n) ℝ)} (hK_ne : K.Nonempty) :
    supportSup K 0 = 0 := by
  have himg : ((fun A ↦ frobeniusBilin (Fin d) (Fin n) A 0) '' K) = {0} := by
    ext t; obtain ⟨A₀, hA₀⟩ := hK_ne
    simp only [Set.mem_image, map_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, ht⟩ ↦ ht.symm, fun ht ↦ ⟨A₀, hA₀, ht.symm⟩⟩
  rw [supportSup_def, himg, csSup_singleton]

/-- Pointwise domination `⟨A, X⟩ ≤ supportSup K X` for `A ∈ K` when `K` is compact. -/
theorem le_supportSup {d n : ℕ} {K : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hK_cpt : IsCompact K) {A : Matrix (Fin d) (Fin n) ℝ} (hA : A ∈ K)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusBilin (Fin d) (Fin n) A X ≤ supportSup K X :=
  le_csSup (bddAbove_image_frobeniusBilin hK_cpt X) (Set.mem_image_of_mem _ hA)

/-- Symmetric domination `|⟨A, X⟩| ≤ supportSup K X` for `A ∈ K` when `K` is compact and
negation-symmetric. -/
theorem abs_frobeniusBilin_le_supportSup {d n : ℕ} {K : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hK_cpt : IsCompact K) (hK_sym : ∀ B ∈ K, -B ∈ K)
    {A : Matrix (Fin d) (Fin n) ℝ} (hA : A ∈ K) (X : Matrix (Fin d) (Fin n) ℝ) :
    |frobeniusBilin (Fin d) (Fin n) A X| ≤ supportSup K X := by
  refine abs_le.mpr ⟨?_, le_supportSup hK_cpt hA X⟩
  have hneg := le_supportSup hK_cpt (hK_sym A hA) X
  rw [map_neg, LinearMap.neg_apply] at hneg; linarith

/-- Nonnegativity of `supportSup K` on a nonempty, compact, negation-symmetric set `K`. -/
theorem supportSup_nonneg {d n : ℕ} {K : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sym : ∀ B ∈ K, -B ∈ K)
    (X : Matrix (Fin d) (Fin n) ℝ) : 0 ≤ supportSup K X := by
  obtain ⟨A, hA⟩ := hK_ne
  exact (abs_nonneg _).trans (abs_frobeniusBilin_le_supportSup hK_cpt hK_sym hA X)

/-- Subadditivity of `supportSup K` on a nonempty compact set `K`. -/
theorem supportSup_add_le {d n : ℕ} {K : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (X Y : Matrix (Fin d) (Fin n) ℝ) :
    supportSup K (X + Y) ≤ supportSup K X + supportSup K Y := by
  rw [supportSup_def]; refine csSup_le (hK_ne.image _) ?_
  rintro _ ⟨A, hA, rfl⟩; dsimp only; rw [map_add]
  exact add_le_add (le_supportSup hK_cpt hA X) (le_supportSup hK_cpt hA Y)

/-- Absolute scalar homogeneity of `supportSup K` on a nonempty, compact, negation-symmetric `K`. -/
theorem supportSup_smul {d n : ℕ} {K : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sym : ∀ B ∈ K, -B ∈ K)
    (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    supportSup K (c • X) = |c| * supportSup K X := by
  have hle : ∀ r : ℝ, ∀ Z : Matrix (Fin d) (Fin n) ℝ,
      supportSup K (r • Z) ≤ |r| * supportSup K Z := fun r Z ↦ by
    rw [supportSup_def]; refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨A, hA, rfl⟩; dsimp only; rw [map_smul, smul_eq_mul]
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left (le_supportSup hK_cpt hA Z) hr
    · rw [abs_of_neg (lt_of_not_ge hr)]
      have hneg := le_supportSup hK_cpt (hK_sym A hA) Z
      rw [map_neg, LinearMap.neg_apply] at hneg; nlinarith
  refine le_antisymm (hle c X) ?_
  by_cases hc : c = 0
  · simp [hc, supportSup_zero hK_ne]
  · have hinv := hle c⁻¹ (c • X); rw [inv_smul_smul₀ hc, abs_inv] at hinv
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Bundled `Seminorm ℝ (Matrix (Fin d) (Fin n) ℝ)` for the support functional `supportSup K`
of a nonempty, compact, negation-symmetric set `K`. -/
def supportSeminorm {d n : ℕ} (K : Set (Matrix (Fin d) (Fin n) ℝ))
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sym : ∀ B ∈ K, -B ∈ K) :
    Seminorm ℝ (Matrix (Fin d) (Fin n) ℝ) :=
  Seminorm.of (supportSup K) (supportSup_add_le hK_ne hK_cpt) (fun c X ↦ by
    rw [Real.norm_eq_abs]; exact supportSup_smul hK_ne hK_cpt hK_sym c X)

@[simp, grind =] theorem supportSeminorm_apply {d n : ℕ} (K : Set (Matrix (Fin d) (Fin n) ℝ))
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sym : ∀ B ∈ K, -B ∈ K)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    supportSeminorm K hK_ne hK_cpt hK_sym X = supportSup K X := rfl

/-- Continuity of `supportSeminorm` on finite-dimensional matrices. -/
theorem continuous_supportSeminorm {d n : ℕ} (K : Set (Matrix (Fin d) (Fin n) ℝ))
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sym : ∀ B ∈ K, -B ∈ K) :
    Continuous (supportSeminorm K hK_ne hK_cpt hK_sym) :=
  Seminorm.continuous_of_finiteDimensional (𝕜 := ℝ) (supportSeminorm K hK_ne hK_cpt hK_sym)

/-- Continuity of `supportSup K` when `K` is nonempty, compact, and negation-symmetric. -/
theorem continuous_supportSup {d n : ℕ} {K : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_sym : ∀ B ∈ K, -B ∈ K) :
    Continuous (supportSup K) := continuous_supportSeminorm K hK_ne hK_cpt hK_sym

/-- Nonemptiness of the symmetric convex hull `conv(T ∪ -T)` for nonempty `T`. -/
theorem nonempty_symConvexHull {d n : ℕ} {T : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hT : T.Nonempty) : (convexHull ℝ ((T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪
      -(T : Set (Matrix (Fin d) (Fin n) ℝ)))).Nonempty := by
  obtain ⟨A, hA⟩ := hT; exact ⟨A, subset_convexHull ℝ _ (Or.inl hA)⟩

/-- Compactness of the symmetric convex hull `conv(T ∪ -T)` of a finite matrix family `T`. -/
theorem isCompact_symConvexHull {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    IsCompact (convexHull ℝ ((T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪
      -(T : Set (Matrix (Fin d) (Fin n) ℝ)))) :=
  (T.finite_toSet.union T.finite_toSet.neg).isCompact_convexHull ℝ

/-- Convexity of the symmetric convex hull `conv(T ∪ -T)`. -/
theorem convex_symConvexHull {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    Convex ℝ (convexHull ℝ ((T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪
      -(T : Set (Matrix (Fin d) (Fin n) ℝ)))) := convex_convexHull ℝ _

/-- Negation symmetry of the symmetric convex hull `conv(T ∪ -T)`. -/
theorem symm_symConvexHull {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) :
    ∀ A ∈ convexHull ℝ ((T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪
      -(T : Set (Matrix (Fin d) (Fin n) ℝ))),
      -A ∈ convexHull ℝ ((T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪
        -(T : Set (Matrix (Fin d) (Fin n) ℝ))) := by
  let S : Set (Matrix (Fin d) (Fin n) ℝ) :=
    (T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪ -(T : Set (Matrix (Fin d) (Fin n) ℝ))
  have hS_neg : -S = S := by ext B; simp [S, Set.mem_neg, neg_neg, or_comm]
  have hsub : convexHull ℝ S ⊆ -(convexHull ℝ S) :=
    convexHull_min (fun B hB ↦ Set.mem_neg.mpr <|
      subset_convexHull ℝ S (hS_neg ▸ Set.neg_mem_neg.mpr hB)) (convex_convexHull ℝ S).neg
  exact fun A hA ↦ Set.mem_neg.mp (hsub hA)

/-- Pointwise evaluation of `supportSup (conv(T ∪ -T))` on any matrix `X`. -/
theorem supportSup_symConvexHull_eq {d n : ℕ} {T : Finset (Matrix (Fin d) (Fin n) ℝ)}
    (hT : T.Nonempty) (X : Matrix (Fin d) (Fin n) ℝ) :
    supportSup (convexHull ℝ ((T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪
      -(T : Set (Matrix (Fin d) (Fin n) ℝ)))) X =
      T.sup' hT (fun A ↦ |frobeniusBilin (Fin d) (Fin n) A X|) := by
  let S : Set (Matrix (Fin d) (Fin n) ℝ) :=
    (T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪ -(T : Set (Matrix (Fin d) (Fin n) ℝ))
  set M := T.sup' hT (fun A ↦ |frobeniusBilin (Fin d) (Fin n) A X|)
  refine le_antisymm ?_ ?_
  · have hK_sub : convexHull ℝ S ⊆ {B | frobeniusBilin (Fin d) (Fin n) B X ≤ M} := by
      refine convexHull_min ?_ ?_
      · intro B hB; change frobeniusBilin (Fin d) (Fin n) B X ≤ M
        rcases hB with hBT | hBnegT
        · exact (le_abs_self _).trans
            (Finset.le_sup' (fun A ↦ |frobeniusBilin (Fin d) (Fin n) A X|) hBT)
        · have hle := Finset.le_sup' (fun A ↦ |frobeniusBilin (Fin d) (Fin n) A X|)
            (Set.mem_neg.mp hBnegT)
          rw [map_neg, LinearMap.neg_apply, abs_neg] at hle; exact (le_abs_self _).trans hle
      · intro B₁ h₁ B₂ h₂ a b ha hb hab
        change frobeniusBilin (Fin d) (Fin n) (a • B₁ + b • B₂) X ≤ M
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        calc a * frobeniusBilin (Fin d) (Fin n) B₁ X +
              b * frobeniusBilin (Fin d) (Fin n) B₂ X
            ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
                (mul_le_mul_of_nonneg_left h₂ hb)
          _ = M := by rw [← add_mul, hab, one_mul]
    rw [supportSup_def]; refine csSup_le ((nonempty_symConvexHull hT).image _) ?_
    rintro _ ⟨B, hB, rfl⟩; exact hK_sub hB
  · refine Finset.sup'_le hT _ fun A hA ↦ abs_frobeniusBilin_le_supportSup
      (isCompact_symConvexHull T) (symm_symConvexHull T) (subset_convexHull ℝ S (Or.inl hA)) X

/-- Passing from a nonempty finite family `T` to its symmetric convex hull `K = conv(T ∪ -T)`
preserves the Gaussian width: `∫ supportSup K (g h^T) = W(T)`. -/
theorem integral_supportSup_symConvexHull_eq {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} (hT : T.Nonempty) :
    ∫ gh, supportSup (convexHull ℝ ((T : Set (Matrix (Fin d) (Fin n) ℝ)) ∪
      -(T : Set (Matrix (Fin d) (Fin n) ℝ))))
      (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair d n) =
      absBilinearGaussianWidth T := by
  rw [absBilinearGaussianWidth_of_nonempty hT]
  refine integral_congr_ae (Eventually.of_forall fun gh ↦ ?_)
  dsimp only; rw [supportSup_symConvexHull_eq hT]
  exact Finset.sup'_congr hT rfl fun A _ ↦ by rw [← bilinearForm_eq_frobeniusBilin_vecMulVec]

/-! ### 6. Convex Separation and Convex Packing Numbers -/

/-- A sequence `x : Fin N → Matrix (Fin d) (Fin n) ℝ` is convexly `a`-separated (with respect to
the Euclidean operator norm) if for every `j` with `1 ≤ j`, the operator distance from `x j` to
`convexHull ℝ {x i | i < j}` is at least `a`. -/
def IsConvexlySeparated {d n : ℕ} (a : ℝ) {N : ℕ}
    (x : Fin N → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ j : Fin N, 1 ≤ j.1 → ∀ y ∈ convexHull ℝ {x i | (i : Fin N) (_ : i < j)}, a ≤ ‖x j - y‖

/-- Definitional expansion of `IsConvexlySeparated`. -/
theorem isConvexlySeparated_def {d n : ℕ} (a : ℝ) {N : ℕ}
    (x : Fin N → Matrix (Fin d) (Fin n) ℝ) : IsConvexlySeparated a x =
      (∀ j : Fin N, 1 ≤ j.1 →
        ∀ y ∈ convexHull ℝ {x i | (i : Fin N) (_ : i < j)}, a ≤ ‖x j - y‖) := rfl

/-- Equivalence expanding `IsConvexlySeparated`. -/
@[simp, grind =] theorem isConvexlySeparated_iff {d n : ℕ} {a : ℝ} {N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} : IsConvexlySeparated a x ↔
      ∀ j : Fin N, 1 ≤ j.1 →
        ∀ y ∈ convexHull ℝ {x i | (i : Fin N) (_ : i < j)}, a ≤ ‖x j - y‖ := Iff.rfl

/-- Any sequence of length `N ≤ 1` is vacuously convexly separated. -/
theorem isConvexlySeparated_of_le_one {d n : ℕ} (a : ℝ) {N : ℕ} (hN : N ≤ 1)
    (x : Fin N → Matrix (Fin d) (Fin n) ℝ) : IsConvexlySeparated a x := fun j hj ↦ by omega

/-- Monotonicity of `IsConvexlySeparated` as the separation threshold decreases. -/
theorem IsConvexlySeparated.anti {d n : ℕ} {a b : ℝ} (hab : b ≤ a) {N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} (hx : IsConvexlySeparated a x) :
    IsConvexlySeparated b x := fun j hj y hy ↦ hab.trans (hx j hj y hy)

/-- Convex `a`-separation implies pairwise `a`-separation in operator norm
(`i ≠ j → a ≤ ‖x i - x j‖`). -/
theorem IsConvexlySeparated.norm_sub_ge_of_ne {d n : ℕ} {a : ℝ} {N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} (hx : IsConvexlySeparated a x)
    {i j : Fin N} (hij : i ≠ j) : a ≤ ‖x i - x j‖ := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [norm_sub_rev]
    exact hx j (Nat.one_le_of_lt hlt) (x i) (subset_convexHull ℝ _ ⟨i, hlt, rfl⟩)
  · exact absurd rfl hij
  · exact hx i (Nat.one_le_of_lt hgt) (x j) (subset_convexHull ℝ _ ⟨j, hgt, rfl⟩)

/-- Injectivity of any convexly `a`-separated sequence when `0 < a`. -/
theorem IsConvexlySeparated.injective {d n : ℕ} {a : ℝ} (ha : 0 < a) {N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} (hx : IsConvexlySeparated a x) :
    Function.Injective x := by
  intro i j hij; by_contra hne
  have hle := hx.norm_sub_ge_of_ne hne; rw [hij, sub_self, norm_zero] at hle; linarith

/-- Convex separation is preserved along any strictly monotone index map `f : Fin M → Fin N`. -/
theorem IsConvexlySeparated.comp_strictMono {d n : ℕ} {a : ℝ} {M N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} (hx : IsConvexlySeparated a x)
    {f : Fin M → Fin N} (hf : StrictMono f) : IsConvexlySeparated a (x ∘ f) := by
  intro j hj y hy
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hfj1 : 1 ≤ (f j).1 := Nat.one_le_of_lt (hf (show (⟨0, hM⟩ : Fin M) < j from hj))
  have hsub : {x (f i) | (i : Fin M) (_ : i < j)} ⊆ {x k | (k : Fin N) (_ : k < f j)} := by
    rintro _ ⟨i, hij, rfl⟩; exact ⟨f i, hf hij, rfl⟩
  exact hx (f j) hfj1 y (convexHull_mono hsub hy)

/-- Scalar homogeneity of `IsConvexlySeparated` under `c • x`. -/
theorem IsConvexlySeparated.smul {d n : ℕ} {a : ℝ} {N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} (hx : IsConvexlySeparated a x) (c : ℝ) :
    IsConvexlySeparated (|c| * a) (fun i ↦ c • x i) := by
  intro j hj y hy
  let S : Set (Matrix (Fin d) (Fin n) ℝ) := {x i | (i : Fin N) (_ : i < j)}
  have himg : {(c • x i) | (i : Fin N) (_ : i < j)} = c • S := by
    ext z; simp only [Set.mem_smul_set, S]
    exact ⟨fun ⟨i, hij, h⟩ ↦ ⟨x i, ⟨i, hij, rfl⟩, h⟩, fun ⟨_, ⟨i, hij, rfl⟩, h⟩ ↦ ⟨i, hij, h⟩⟩
  rw [himg, convexHull_smul] at hy; rcases Set.mem_smul_set.mp hy with ⟨y₀, hy₀, rfl⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hx j hj y₀ hy₀) (abs_nonneg c)

/-- Translation invariance of `IsConvexlySeparated`. -/
theorem IsConvexlySeparated.add_const {d n : ℕ} {a : ℝ} {N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} (hx : IsConvexlySeparated a x)
    (A₀ : Matrix (Fin d) (Fin n) ℝ) : IsConvexlySeparated a (fun i ↦ x i + A₀) := by
  intro j hj y hy
  let S : Set (Matrix (Fin d) (Fin n) ℝ) := {x i | (i : Fin N) (_ : i < j)}
  have himg : {x i + A₀ | (i : Fin N) (_ : i < j)} = A₀ +ᵥ S := by
    ext z; simp only [Set.mem_vadd_set, vadd_eq_add, S, add_comm A₀]
    exact ⟨fun ⟨i, hij, h⟩ ↦ ⟨x i, ⟨i, hij, rfl⟩, h⟩, fun ⟨_, ⟨i, hij, rfl⟩, h⟩ ↦ ⟨i, hij, h⟩⟩
  rw [himg, convexHull_vadd] at hy; rcases Set.mem_vadd_set.mp hy with ⟨y₀, hy₀, rfl⟩
  have hsub : x j + A₀ - (A₀ +ᵥ y₀) = x j - y₀ := by simp [vadd_eq_add, add_comm A₀]
  rw [hsub]; exact hx j hj y₀ hy₀

/-- Convex packing (separation) number `P̂(E, a)` of a matrix subset `E` at operator-norm scale `a`:
the supremum in `ℕ∞` of lengths `N` of convexly `a`-separated sequences inside `E`. -/
def convexPackingNumber {d n : ℕ} (E : Set (Matrix (Fin d) (Fin n) ℝ)) (a : ℝ) : ℕ∞ :=
  ⨆ (N : ℕ) (_ : ∃ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
    (∀ i, x i ∈ E) ∧ IsConvexlySeparated a x), (N : ℕ∞)

/-- Definitional expansion of `convexPackingNumber`. -/
theorem convexPackingNumber_def {d n : ℕ} (E : Set (Matrix (Fin d) (Fin n) ℝ)) (a : ℝ) :
    convexPackingNumber E a = ⨆ (N : ℕ) (_ : ∃ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
      (∀ i, x i ∈ E) ∧ IsConvexlySeparated a x), (N : ℕ∞) := rfl

/-- Any convexly `a`-separated sequence in `E` of length `N` witnesses `(N : ℕ∞) ≤ P̂(E, a)`. -/
theorem le_convexPackingNumber_of_isConvexlySeparated {d n : ℕ}
    {E : Set (Matrix (Fin d) (Fin n) ℝ)} {a : ℝ} {N : ℕ}
    {x : Fin N → Matrix (Fin d) (Fin n) ℝ} (hxE : ∀ i, x i ∈ E)
    (hx : IsConvexlySeparated a x) : (N : ℕ∞) ≤ convexPackingNumber E a :=
  le_iSup₂_of_le N ⟨x, hxE, hx⟩ le_rfl

/-- For `E = ∅`, the only vacuous sequence has length `0`, so `P̂(∅, a) = 0`. -/
@[simp] theorem convexPackingNumber_empty {d n : ℕ} (a : ℝ) :
    convexPackingNumber (∅ : Set (Matrix (Fin d) (Fin n) ℝ)) a = 0 := by
  rw [convexPackingNumber_def]; refine le_antisymm ?_ bot_le
  simp only [iSup_le_iff]; rintro N ⟨_, hxE, _⟩
  by_cases hN : N = 0
  · simp [hN]
  · exact False.elim (hxE ⟨0, Nat.pos_of_ne_zero hN⟩)

/-- If `E` is nonempty, `1 ≤ P̂(E, a)`. -/
theorem one_le_convexPackingNumber {d n : ℕ} {E : Set (Matrix (Fin d) (Fin n) ℝ)}
    (hE : E.Nonempty) (a : ℝ) : 1 ≤ convexPackingNumber E a := by
  obtain ⟨A, hA⟩ := hE
  simpa using le_convexPackingNumber_of_isConvexlySeparated
    (N := 1) (x := fun _ ↦ A) (fun _ ↦ hA) (isConvexlySeparated_of_le_one a le_rfl _)

/-- Monotonicity of `convexPackingNumber` in the set `E`. -/
theorem convexPackingNumber_mono_set {d n : ℕ}
    {E₁ E₂ : Set (Matrix (Fin d) (Fin n) ℝ)} (hsub : E₁ ⊆ E₂) (a : ℝ) :
    convexPackingNumber E₁ a ≤ convexPackingNumber E₂ a := by
  rw [convexPackingNumber_def]; simp only [iSup_le_iff]; rintro N ⟨_, hxE, hx⟩
  exact le_convexPackingNumber_of_isConvexlySeparated (fun i ↦ hsub (hxE i)) hx

/-- Antitonicity of `convexPackingNumber` in the separation scale `a`. -/
theorem convexPackingNumber_anti_scale {d n : ℕ}
    (E : Set (Matrix (Fin d) (Fin n) ℝ)) {a b : ℝ} (hab : a ≤ b) :
    convexPackingNumber E b ≤ convexPackingNumber E a := by
  rw [convexPackingNumber_def]; simp only [iSup_le_iff]; rintro N ⟨_, hxE, hx⟩
  exact le_convexPackingNumber_of_isConvexlySeparated hxE (hx.anti hab)

/-- Comparison with Mathlib's strict `Metric.packingNumber`: for every `ε : ℝ≥0` with `(ε : ℝ) < a`,
`convexPackingNumber E a ≤ Metric.packingNumber ε E`. -/
theorem convexPackingNumber_le_packingNumber {d n : ℕ}
    (E : Set (Matrix (Fin d) (Fin n) ℝ)) {a : ℝ} {ε : ℝ≥0} (hεa : (ε : ℝ) < a) :
    convexPackingNumber E a ≤ Metric.packingNumber ε E := by
  have ha : 0 < a := lt_of_le_of_lt ε.coe_nonneg hεa
  rw [convexPackingNumber_def]; simp only [iSup_le_iff]; rintro N ⟨x, hxE, hx⟩
  let C : Set (Matrix (Fin d) (Fin n) ℝ) := Set.range x
  have hsep : Metric.IsSeparated ε C := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hdist : (ε : ℝ) < dist (x i) (x j) := by
      rw [dist_eq_norm]; exact hεa.trans_le (hx.norm_sub_ge_of_ne fun h ↦ hne (congrArg x h))
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ε.coe_nonneg hdist)).mpr hdist
  have hcard : C.encard = (N : ℕ∞) := by
    rw [(hx.injective ha).encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact hcard ▸ hsep.encard_le_packingNumber (Set.range_subset_iff.mpr hxE)

/-- At scale `a > 0`, `convexPackingNumber E a ≤ Metric.packingNumber (a / 2).toNNReal E`. -/
theorem convexPackingNumber_le_packingNumber_half {d n : ℕ}
    (E : Set (Matrix (Fin d) (Fin n) ℝ)) {a : ℝ} (ha : 0 < a) :
    convexPackingNumber E a ≤ Metric.packingNumber (a / 2).toNNReal E := by
  refine convexPackingNumber_le_packingNumber E ?_
  rw [Real.coe_toNNReal _ (half_pos ha).le]; exact half_lt_self ha

/-- On any bounded set `E ⊆ Matrix (Fin d) (Fin n) ℝ` and any positive scale `a > 0`, the convex
packing number `P̂(E, a)` is strictly finite (`< ⊤`). -/
theorem convexPackingNumber_lt_top {d n : ℕ}
    {E : Set (Matrix (Fin d) (Fin n) ℝ)} (hE : Bornology.IsBounded E) {a : ℝ} (ha : 0 < a) :
    convexPackingNumber E a < ⊤ := by
  obtain ⟨r, hsub⟩ := hE.subset_closedBall (0 : Matrix (Fin d) (Fin n) ℝ)
  let r₀ : ℝ≥0 := (max r 0).toNNReal
  have hsub₀ : E ⊆ Metric.closedBall (0 : Matrix (Fin d) (Fin n) ℝ) r₀ :=
    hsub.trans (Metric.closedBall_subset_closedBall <| by
      rw [Real.coe_toNNReal _ (le_max_right r 0)]; exact le_max_left r 0)
  have hε : (a / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (half_pos ha)).ne'
  have hpack_top : Metric.packingNumber (a / 2).toNNReal E ≠ ⊤ :=
    ENat.toENNReal_ne_top.mp <| ne_top_of_le_ne_top
      (ENNReal.pow_ne_top (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, hε]))
      (TauCeti.packingNumber_le_of_subset_closedBall hε hsub₀)
  exact lt_of_le_of_lt (convexPackingNumber_le_packingNumber_half E ha) hpack_top.lt_top

/-- When `convexPackingNumber E a < ⊤`, the supremum is attained by an explicit convexly
`a`-separated sequence in `E` of length `(convexPackingNumber E a).toNat`. -/
theorem exists_isConvexlySeparated_toNat {d n : ℕ}
    {E : Set (Matrix (Fin d) (Fin n) ℝ)} {a : ℝ} (hlt : convexPackingNumber E a < ⊤) :
    ∃ x : Fin (convexPackingNumber E a).toNat → Matrix (Fin d) (Fin n) ℝ,
      (∀ i, x i ∈ E) ∧ IsConvexlySeparated a x := by
  let S := {N : ℕ // ∃ x : Fin N → Matrix (Fin d) (Fin n) ℝ,
    (∀ i, x i ∈ E) ∧ IsConvexlySeparated a x}
  have _ : Nonempty S :=
    ⟨⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, isConvexlySeparated_of_le_one a (Nat.zero_le 1) _⟩⟩
  have heq : convexPackingNumber E a = ⨆ s : S, (s.1 : ℕ∞) := by
    rw [convexPackingNumber_def, iSup_subtype]
  obtain ⟨⟨N, x, hxE, hx⟩, hN⟩ := ENat.exists_eq_iSup_of_lt_top (heq ▸ hlt)
  have htoNat : (convexPackingNumber E a).toNat = N := by rw [heq, ← hN, ENat.toNat_natCast]
  exact htoNat ▸ ⟨x, hxE, hx⟩

end Papers.arxiv_2609_23558
