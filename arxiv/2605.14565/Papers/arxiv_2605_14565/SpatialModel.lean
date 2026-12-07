module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. T. Korley, "A Bayesian Longitudinal
   Spatial Normative Model for Individualized Brain Deviation Mapping", arXiv:2605.14565 (v2),
   https://arxiv.org/abs/2605.14565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Spatial Precision Structure and Hierarchical Longitudinal Normative Model

This module formalizes the foundational definitions, conditional autoregressive (CAR) spatial
precision matrix, posterior and predictive algebraic operators, deviation summaries, and
hierarchical Gaussian model assumptions of J. T. Korley, *A Bayesian Longitudinal Spatial
Normative Model for Individualized Brain Deviation Mapping* (`arXiv:2605.14565v2`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.14565».degreeMatrix`, `Papers.«arxiv-2605.14565».carPrecision`,
  `Papers.«arxiv-2605.14565».admissibleRho`: diagonal degree matrix $\bm{D}$, proper conditional
  autoregressive spatial precision matrix $\bm{Q}(\rho) = \bm{D} - \rho \bm{W}$, and the admissible
  parameter space of $\rho$ where $\bm{Q}(\rho)$ is positive definite, together with bridges to
  `SimpleGraph.degMatrix` and `SimpleGraph.lapMatrix`, positive definiteness on $(-1, 1)$ for
  symmetric nonnegative adjacency matrices without isolated regions, and boundary singularity at
  $\rho = 1$.
- `Papers.«arxiv-2605.14565».onesVec`, `Papers.«arxiv-2605.14565».normativeScalarMean`,
  `Papers.«arxiv-2605.14565».normativeVectorMean`,
  `Papers.«arxiv-2605.14565».normativeScalarResponse`,
  `Papers.«arxiv-2605.14565».normativeVectorResponse`,
  `Papers.«arxiv-2605.14565».residualizedVisit`: scalar and vector longitudinal spatial normative
  mean/response formulations and residualized visit vectors $\widetilde{\bm{Y}}_{it}$.
- `Papers.«arxiv-2605.14565».posteriorPrecision`, `Papers.«arxiv-2605.14565».posteriorCov`,
  `Papers.«arxiv-2605.14565».posteriorMeanResidual`, `Papers.«arxiv-2605.14565».posteriorMean`,
  `Papers.«arxiv-2605.14565».posteriorPredictiveMean`,
  `Papers.«arxiv-2605.14565».posteriorPredictiveCov`: posterior precision, covariance $\bm{S}_i$,
  posterior mean $\bm{m}_i$, and predictive mean and covariance operators with positive-definiteness
  guarantees.
- `Papers.«arxiv-2605.14565».standardizedScore`, `Papers.«arxiv-2605.14565».abnormalityBurden`,
  `Papers.«arxiv-2605.14565».abnormalResponse`, `Papers.«arxiv-2605.14565».mapMSE`: standardized
  normative deviation scores $Z_{itr}$, top-$m$ pooled subject-level abnormality burden
  $A_i^{(m)}$, abnormal-subgroup shifted responses $Y_{itr}^\ast$, and deviation-map mean squared
  error.
- `Papers.«arxiv-2605.14565».NormativeHierarchy`,
  `Papers.«arxiv-2605.14565».exists_normativeHierarchy`: hierarchical Gaussian longitudinal spatial
  model specification and canonical product-measure existence theorem.

## Source correspondence

From `main.tex` (`arXiv:2605.14565v2`):

- `\label{eq:scalar_model}` (`main.tex:301-321`): `normativeScalarResponse`, `NormativeHierarchy`.
- `\label{eq:Qrho}` (`main.tex:323-329`, `1659-1684`): `degreeMatrix`, `carPrecision`,
  `admissibleRho`, `posDef_carPrecision_of_abs_lt_one`, `not_mem_admissibleRho_one`.
- `\label{eq:vector_model}` (`main.tex:330-348`, `424-433`): `normativeVectorResponse`,
  `normativeVectorResponse_apply`, `residualizedVisit`.
- Section 2.2 (`main.tex:358-376`): `standardizedScore`, `abnormalityBurden`.
- `\label{ass:regularity}`, `\label{ass:indep}`, `\label{ass:adj}` (`main.tex:382-395`):
  `admissibleRho`, `NormativeHierarchy`, `exists_normativeHierarchy`.
- `\label{eq:Si}`, `\label{eq:mi}` (`main.tex:453-470`, `1360-1379`): `posteriorPrecision`,
  `posteriorCov`, `posteriorMeanResidual`, `posteriorMean`.
- `\label{eq:abnormal_signal}` & Section 3.5 (`main.tex:548-553`, `658-669`): `abnormalResponse`,
  `abnormalVectorResponse`, `mapMSE`.
-/

@[expose] public section

namespace Papers.arxiv_2605_14565

open MeasureTheory ProbabilityTheory Matrix BigOperators
open scoped ENNReal NNReal

/-! ### Conditional autoregressive spatial precision matrix -/

section SpatialPrecision

variable {R : Type*} [Fintype R]

/-- Diagonal row-sum degree matrix $\bm{D}$ associated with a region-level adjacency matrix
$\bm{W}$, with diagonal entries $D_{rr} = \sum_{s} W_{rs}$. -/
def degreeMatrix [DecidableEq R] (W : Matrix R R ℝ) : Matrix R R ℝ :=
  Matrix.diagonal fun r ↦ ∑ s : R, W r s

theorem degreeMatrix_def [DecidableEq R] (W : Matrix R R ℝ) :
    degreeMatrix W = Matrix.diagonal fun r ↦ ∑ s : R, W r s :=
  rfl

@[simp]
theorem degreeMatrix_apply_same [DecidableEq R] (W : Matrix R R ℝ) (r : R) :
    degreeMatrix W r r = ∑ s : R, W r s := by
  simp [degreeMatrix]

theorem degreeMatrix_apply_ne [DecidableEq R] (W : Matrix R R ℝ) {r s : R} (h : r ≠ s) :
    degreeMatrix W r s = 0 :=
  Matrix.diagonal_apply_ne _ h

theorem isSymm_degreeMatrix [DecidableEq R] (W : Matrix R R ℝ) : (degreeMatrix W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- For the $0$–$1$ adjacency matrix of a simple graph, `degreeMatrix` coincides with
`SimpleGraph.degMatrix`. -/
theorem degreeMatrix_adjMatrix [DecidableEq R] (G : SimpleGraph R) [DecidableRel G.Adj] :
    degreeMatrix (G.adjMatrix ℝ) = G.degMatrix ℝ := by
  ext r s
  by_cases h : r = s
  · subst h
    simp [degreeMatrix, SimpleGraph.degMatrix, SimpleGraph.degree, SimpleGraph.neighborFinset]
  · simp [degreeMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ h]

/-- Proper conditional autoregressive (CAR) spatial precision matrix
$\bm{Q}(\rho) = \bm{D} - \rho \bm{W}$ associated with region-level adjacency matrix $\bm{W}$ and
spatial dependence parameter $\rho \in \mathbb{R}$. -/
def carPrecision [DecidableEq R] (W : Matrix R R ℝ) (ρ : ℝ) : Matrix R R ℝ :=
  degreeMatrix W - ρ • W

theorem carPrecision_def [DecidableEq R] (W : Matrix R R ℝ) (ρ : ℝ) :
    carPrecision W ρ = degreeMatrix W - ρ • W :=
  rfl

@[simp]
theorem carPrecision_apply [DecidableEq R] (W : Matrix R R ℝ) (ρ : ℝ) (r s : R) :
    carPrecision W ρ r s = degreeMatrix W r s - ρ * W r s :=
  rfl

@[simp]
theorem carPrecision_zero [DecidableEq R] (W : Matrix R R ℝ) :
    carPrecision W 0 = degreeMatrix W := by
  simp [carPrecision]

/-- At $\rho = 1$, the CAR precision matrix of a simple graph's adjacency matrix coincides with
its combinatorial Laplacian `SimpleGraph.lapMatrix`. -/
theorem carPrecision_adjMatrix_one [DecidableEq R] (G : SimpleGraph R) [DecidableRel G.Adj] :
    carPrecision (G.adjMatrix ℝ) 1 = G.lapMatrix ℝ := by
  rw [carPrecision_def, one_smul, degreeMatrix_adjMatrix, SimpleGraph.lapMatrix]

/-- If the adjacency matrix $\bm{W}$ is symmetric, then $\bm{Q}(\rho) = \bm{D} - \rho \bm{W}$ is
symmetric for every $\rho \in \mathbb{R}$. -/
theorem isSymm_carPrecision [DecidableEq R] {W : Matrix R R ℝ} (hW : W.IsSymm) (ρ : ℝ) :
    (carPrecision W ρ).IsSymm :=
  (isSymm_degreeMatrix W).sub (hW.smul ρ)

/-- Admissible spatial-dependence parameter set $\{\rho \in \mathbb{R} \mid \bm{Q}(\rho) \succ 0\}$
on which the CAR precision matrix $\bm{Q}(\rho)$ is symmetric positive definite. -/
def admissibleRho [DecidableEq R] (W : Matrix R R ℝ) : Set ℝ :=
  {ρ : ℝ | (carPrecision W ρ).PosDef}

@[simp]
theorem mem_admissibleRho_iff [DecidableEq R] (W : Matrix R R ℝ) (ρ : ℝ) :
    ρ ∈ admissibleRho W ↔ (carPrecision W ρ).PosDef :=
  Iff.rfl

/-- Exact quadratic-form decomposition of $\bm{x}^\top \bm{Q}(\rho) \bm{x}$ into a weighted degree
sum and pairwise squared differences for any symmetric matrix $\bm{W}$. -/
theorem dotProduct_carPrecision_mulVec_eq_sub_sq [DecidableEq R] {W : Matrix R R ℝ}
    (hW : W.IsSymm) (ρ : ℝ) (x : R → ℝ) :
    x ⬝ᵥ (carPrecision W ρ *ᵥ x) =
      (1 - ρ) * (∑ r : R, (∑ s : R, W r s) * x r ^ 2) +
        (ρ / 2) * ∑ r : R, ∑ s : R, W r s * (x r - x s) ^ 2 := by
  have hdeg : x ⬝ᵥ (degreeMatrix W *ᵥ x) = ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
    simp only [dotProduct, degreeMatrix, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hadj : x ⬝ᵥ (W *ᵥ x) = ∑ r : R, ∑ s : R, W r s * (x r * x s) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hsymm_sum : ∑ r : R, ∑ s : R, W r s * x s ^ 2 =
      ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hWrs : W r s = W s r := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hW s) r
    rw [hWrs]
  have hdiff : ∑ r : R, ∑ s : R, W r s * (x r - x s) ^ 2 =
      2 * (∑ r : R, (∑ s : R, W r s) * x r ^ 2) -
        2 * ∑ r : R, ∑ s : R, W r s * (x r * x s) := by
    have hexp : ∑ r : R, ∑ s : R, W r s * (x r - x s) ^ 2 =
        (∑ r : R, ∑ s : R, W r s * x r ^ 2) -
          2 * (∑ r : R, ∑ s : R, W r s * (x r * x s)) +
          ∑ r : R, ∑ s : R, W r s * x s ^ 2 := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have hrow : ∑ r : R, ∑ s : R, W r s * x r ^ 2 =
        ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
      refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hexp, hrow, hsymm_sum]
    ring
  rw [carPrecision_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hdeg, hadj, hdiff]
  ring

/-- Dual quadratic-form decomposition of $\bm{x}^\top \bm{Q}(\rho) \bm{x}$ into a $(1 + \rho)$
degree term and pairwise squared sums, suited to negative $\rho \in (-1, 0]$. -/
theorem dotProduct_carPrecision_mulVec_eq_add_sq [DecidableEq R] {W : Matrix R R ℝ}
    (hW : W.IsSymm) (ρ : ℝ) (x : R → ℝ) :
    x ⬝ᵥ (carPrecision W ρ *ᵥ x) =
      (1 + ρ) * (∑ r : R, (∑ s : R, W r s) * x r ^ 2) +
        (-ρ / 2) * ∑ r : R, ∑ s : R, W r s * (x r + x s) ^ 2 := by
  have hneg := dotProduct_carPrecision_mulVec_eq_sub_sq hW (-ρ) x
  have hsum_car : x ⬝ᵥ (carPrecision W ρ *ᵥ x) + x ⬝ᵥ (carPrecision W (-ρ) *ᵥ x) =
      2 * ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
    have hmat : carPrecision W ρ + carPrecision W (-ρ) = 2 • degreeMatrix W := by
      ext r s
      simp only [carPrecision, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [← dotProduct_add, ← Matrix.add_mulVec, hmat, Matrix.smul_mulVec, dotProduct_smul,
      nsmul_eq_mul, Nat.cast_ofNat]
    congr 1
    simp only [dotProduct, degreeMatrix, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have h1 := dotProduct_carPrecision_mulVec_eq_sub_sq hW ρ x
  have hsum_sq : ∑ r : R, ∑ s : R, W r s * (x r + x s) ^ 2 +
      ∑ r : R, ∑ s : R, W r s * (x r - x s) ^ 2 =
      4 * ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
    have hsymm_sum : ∑ r : R, ∑ s : R, W r s * x s ^ 2 =
        ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hWrs : W r s = W s r := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hW s) r
      rw [hWrs]
    have hrow : ∑ r : R, ∑ s : R, W r s * x r ^ 2 =
        ∑ r : R, (∑ s : R, W r s) * x r ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    calc
      ∑ r : R, ∑ s : R, W r s * (x r + x s) ^ 2 +
          ∑ r : R, ∑ s : R, W r s * (x r - x s) ^ 2
        = ∑ r : R, ∑ s : R, (2 * (W r s * x r ^ 2) + 2 * (W r s * x s ^ 2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      _ = 2 * (∑ r : R, ∑ s : R, W r s * x r ^ 2) +
            2 * ∑ r : R, ∑ s : R, W r s * x s ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
          rw [hrow, hsymm_sum]
          ring
  rw [h1]
  linear_combination (ρ / 2) * hsum_sq

/-- For any symmetric entrywise-nonnegative adjacency matrix $\bm{W}$ with strictly positive row
sums (no isolated regions), $\bm{Q}(\rho) = \bm{D} - \rho \bm{W}$ is symmetric positive definite
for every $\rho \in (-1, 1)$. -/
theorem posDef_carPrecision_of_abs_lt_one [DecidableEq R] {W : Matrix R R ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ r s, 0 ≤ W r s) (hdeg : ∀ r, 0 < ∑ s : R, W r s) {ρ : ℝ} (hρ : |ρ| < 1) :
    (carPrecision W ρ).PosDef := by
  have hHerm : (carPrecision W ρ).IsHermitian := by
    ext r s
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (isSymm_carPrecision hW ρ) r) s
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : R, x r₀ ≠ 0 := Function.ne_iff.mp hx
  have hdeg_pos : 0 < ∑ r : R, (∑ s : R, W r s) * x r ^ 2 := by
    refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (hdeg r).le (sq_nonneg (x r))) ⟨r₀, ?_⟩
    exact ⟨Finset.mem_univ r₀, mul_pos (hdeg r₀) (sq_pos_of_ne_zero hr₀)⟩
  simp only [star_trivial]
  rcases le_total 0 ρ with hρ0 | hρ0
  · have hρ1 : 0 < 1 - ρ := by linarith [(abs_lt.mp hρ).2]
    have hpair_nonneg : 0 ≤ ∑ r : R, ∑ s : R, W r s * (x r - x s) ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hW_nonneg r s) (sq_nonneg _)
    rw [dotProduct_carPrecision_mulVec_eq_sub_sq hW ρ x]
    exact add_pos_of_pos_of_nonneg (mul_pos hρ1 hdeg_pos)
      (mul_nonneg (by positivity) hpair_nonneg)
  · have hρ1 : 0 < 1 + ρ := by linarith [(abs_lt.mp hρ).1]
    have hpair_nonneg : 0 ≤ ∑ r : R, ∑ s : R, W r s * (x r + x s) ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hW_nonneg r s) (sq_nonneg _)
    rw [dotProduct_carPrecision_mulVec_eq_add_sq hW ρ x]
    exact add_pos_of_pos_of_nonneg (mul_pos hρ1 hdeg_pos)
      (mul_nonneg (by linarith) hpair_nonneg)

/-- The open interval $(-1, 1)$ lies inside `admissibleRho W` whenever $\bm{W}$ is symmetric,
entrywise nonnegative, and free of isolated regions. -/
theorem mem_admissibleRho_of_abs_lt_one [DecidableEq R] {W : Matrix R R ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ r s, 0 ≤ W r s) (hdeg : ∀ r, 0 < ∑ s : R, W r s) {ρ : ℝ} (hρ : |ρ| < 1) :
    ρ ∈ admissibleRho W :=
  posDef_carPrecision_of_abs_lt_one hW hW_nonneg hdeg hρ

/-- At the upper boundary $\rho = 1$, the all-ones vector lies in the kernel of
$\bm{Q}(1) = \bm{D} - \bm{W}$. -/
theorem carPrecision_one_mulVec_ones [DecidableEq R] (W : Matrix R R ℝ) :
    carPrecision W 1 *ᵥ (1 : R → ℝ) = 0 := by
  ext r
  simp [carPrecision, degreeMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Boundary sharpness: on any nonempty region set, $\rho = 1$ never belongs to `admissibleRho W`
because $\bm{Q}(1) \bm{1}_R = \bm{0}$. -/
theorem not_mem_admissibleRho_one [DecidableEq R] [Nonempty R] (W : Matrix R R ℝ) :
    (1 : ℝ) ∉ admissibleRho W := by
  intro hpos
  have hone_ne : (1 : R → ℝ) ≠ 0 := by
    obtain ⟨r₀⟩ := ‹Nonempty R›
    intro h0
    have : (1 : ℝ) = 0 := congr_fun h0 r₀
    norm_num at this
  have hgt := hpos.dotProduct_mulVec_pos hone_ne
  simp [carPrecision_one_mulVec_ones] at hgt

end SpatialPrecision

/-! ### Normative mean, scalar/vector model equations, and residualized visits -/

section ModelEquations

/-- The $R$-dimensional vector of ones $\bm{1}_R \in \mathbb{R}^R$ in Euclidean $L^2$ space. -/
def onesVec (R : Type*) : EuclideanSpace ℝ R :=
  WithLp.toLp 2 (fun _ : R ↦ (1 : ℝ))

theorem onesVec_def (R : Type*) :
    onesVec R = WithLp.toLp 2 (fun _ : R ↦ (1 : ℝ)) :=
  rfl

@[simp]
theorem onesVec_apply (R : Type*) (r : R) : onesVec R r = 1 :=
  rfl

theorem norm_onesVec_sq {R : Type*} [Fintype R] :
    ‖onesVec R‖ ^ 2 = (Fintype.card R : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Scalar normative mean $\bm{X}_{it}^\top \bm{\beta}_r$ for covariate vector $\bm{X}_{it}$ and
region-specific regression vector $\bm{\beta}_r$. -/
def normativeScalarMean {P_cov : Type*} [Fintype P_cov] (β_r X_it : P_cov → ℝ) : ℝ :=
  X_it ⬝ᵥ β_r

theorem normativeScalarMean_def {P_cov : Type*} [Fintype P_cov] (β_r X_it : P_cov → ℝ) :
    normativeScalarMean β_r X_it = X_it ⬝ᵥ β_r :=
  rfl

/-- Vector normative mean $\bm{B}^\top \bm{X}_{it} \in \mathbb{R}^R$ for coefficient matrix
$\bm{B} = (\bm{\beta}_1, \dots, \bm{\beta}_R)$ and covariate vector $\bm{X}_{it}$. -/
def normativeVectorMean {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) : EuclideanSpace ℝ R :=
  WithLp.toLp 2 (Bᵀ *ᵥ X_it)

theorem normativeVectorMean_def {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) :
    normativeVectorMean B X_it = WithLp.toLp 2 (Bᵀ *ᵥ X_it) :=
  rfl

@[simp]
theorem normativeVectorMean_apply {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) (r : R) :
    normativeVectorMean B X_it r = normativeScalarMean (fun k ↦ B k r) X_it := by
  simp only [normativeVectorMean, normativeScalarMean, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Scalar longitudinal spatial normative response
$Y_{itr} = \bm{X}_{it}^\top \bm{\beta}_r + b_i + u_{ir} + \varepsilon_{itr}$. -/
def normativeScalarResponse {P_cov : Type*} [Fintype P_cov] (β_r X_it : P_cov → ℝ)
    (b_i u_ir ε_itr : ℝ) : ℝ :=
  normativeScalarMean β_r X_it + b_i + u_ir + ε_itr

theorem normativeScalarResponse_def {P_cov : Type*} [Fintype P_cov] (β_r X_it : P_cov → ℝ)
    (b_i u_ir ε_itr : ℝ) :
    normativeScalarResponse β_r X_it b_i u_ir ε_itr =
      normativeScalarMean β_r X_it + b_i + u_ir + ε_itr :=
  rfl

/-- Vector longitudinal spatial normative response
$\bm{Y}_{it} = \bm{B}^\top \bm{X}_{it} + b_i \bm{1}_R + \bm{u}_i + \bm{\varepsilon}_{it}$. -/
def normativeVectorResponse {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) (b_i : ℝ) (u_i ε_it : EuclideanSpace ℝ R) : EuclideanSpace ℝ R :=
  normativeVectorMean B X_it + b_i • onesVec R + u_i + ε_it

theorem normativeVectorResponse_def {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) (b_i : ℝ) (u_i ε_it : EuclideanSpace ℝ R) :
    normativeVectorResponse B X_it b_i u_i ε_it =
      normativeVectorMean B X_it + b_i • onesVec R + u_i + ε_it :=
  rfl

/-- Exact coordinatewise equivalence between the vector normative model and the scalar normative
model across all regions $r \in R$. -/
@[simp]
theorem normativeVectorResponse_apply {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) (b_i : ℝ) (u_i ε_it : EuclideanSpace ℝ R) (r : R) :
    normativeVectorResponse B X_it b_i u_i ε_it r =
      normativeScalarResponse (fun k ↦ B k r) X_it b_i (u_i r) (ε_it r) := by
  simp [normativeVectorResponse, normativeScalarResponse]

/-- Residualized visit vector
$\widetilde{\bm{Y}}_{it} = \bm{Y}_{it} - \bm{B}^\top \bm{X}_{it} - b_i \bm{1}_R$. -/
def residualizedVisit {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) (b_i : ℝ) (Y_it : EuclideanSpace ℝ R) : EuclideanSpace ℝ R :=
  Y_it - normativeVectorMean B X_it - b_i • onesVec R

theorem residualizedVisit_def {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) (b_i : ℝ) (Y_it : EuclideanSpace ℝ R) :
    residualizedVisit B X_it b_i Y_it = Y_it - normativeVectorMean B X_it - b_i • onesVec R :=
  rfl

@[simp]
theorem residualizedVisit_apply {P_cov R : Type*} [Fintype P_cov] (B : Matrix P_cov R ℝ)
    (X_it : P_cov → ℝ) (b_i : ℝ) (Y_it : EuclideanSpace ℝ R) (r : R) :
    residualizedVisit B X_it b_i Y_it r =
      Y_it r - normativeScalarMean (fun k ↦ B k r) X_it - b_i := by
  simp [residualizedVisit]

/-- Under the vector normative model, residualizing by $(\bm{B}, b_i)$ isolates the latent spatial
deviation plus visit noise $\bm{u}_i + \bm{\varepsilon}_{it}$. -/
@[simp]
theorem residualizedVisit_normativeVectorResponse {P_cov R : Type*} [Fintype P_cov]
    (B : Matrix P_cov R ℝ) (X_it : P_cov → ℝ) (b_i : ℝ) (u_i ε_it : EuclideanSpace ℝ R) :
    residualizedVisit B X_it b_i (normativeVectorResponse B X_it b_i u_i ε_it) = u_i + ε_it := by
  ext r
  simp [residualizedVisit, normativeVectorResponse]
  ring

end ModelEquations

/-! ### Posterior precision, covariance, mean, predictive moments, and summary metrics -/

section PosteriorAndSummaries

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Conditional posterior precision matrix
$\tau_u^{-2} \bm{Q}(\rho) + T_i \sigma^{-2} \bm{I}_R$ of subject $i$'s spatial deviation map given
$T_i$ observed visits. -/
noncomputable def posteriorPrecision (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (numVisits : ℕ) :
    Matrix R R ℝ :=
  (τ_u ^ 2)⁻¹ • carPrecision W ρ + ((numVisits : ℝ) * (σ ^ 2)⁻¹) • (1 : Matrix R R ℝ)

theorem posteriorPrecision_def (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (numVisits : ℕ) :
    posteriorPrecision W ρ τ_u σ numVisits =
      (τ_u ^ 2)⁻¹ • carPrecision W ρ + ((numVisits : ℝ) * (σ ^ 2)⁻¹) • (1 : Matrix R R ℝ) :=
  rfl

/-- Conditional posterior covariance matrix
$\bm{S}_i = (\tau_u^{-2} \bm{Q}(\rho) + T_i \sigma^{-2} \bm{I}_R)^{-1}$ of subject $i$'s spatial
deviation map. -/
noncomputable def posteriorCov (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (numVisits : ℕ) :
    Matrix R R ℝ :=
  (posteriorPrecision W ρ τ_u σ numVisits)⁻¹

theorem posteriorCov_def (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (numVisits : ℕ) :
    posteriorCov W ρ τ_u σ numVisits = (posteriorPrecision W ρ τ_u σ numVisits)⁻¹ :=
  rfl

/-- Whenever $\bm{Q}(\rho)$ is positive definite and $\tau_u \ne 0$, the posterior precision matrix
$\tau_u^{-2} \bm{Q}(\rho) + T_i \sigma^{-2} \bm{I}_R$ is symmetric positive definite for every
visit count $T_i \in \mathbb{N}$ and noise scale $\sigma \in \mathbb{R}$. -/
theorem posDef_posteriorPrecision {W : Matrix R R ℝ} {ρ τ_u : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    (posteriorPrecision W ρ τ_u σ numVisits).PosDef := by
  have hprior : ((τ_u ^ 2)⁻¹ • carPrecision W ρ).PosDef :=
    hQ.smul (inv_pos.mpr (sq_pos_of_ne_zero hτ))
  have hlik : (((numVisits : ℝ) * (σ ^ 2)⁻¹) • (1 : Matrix R R ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (by positivity)
  exact hprior.add_posSemidef hlik

/-- Whenever $\bm{Q}(\rho)$ is positive definite and $\tau_u \ne 0$, the posterior covariance
matrix $\bm{S}_i$ is symmetric positive definite. -/
theorem posDef_posteriorCov {W : Matrix R R ℝ} {ρ τ_u : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    (posteriorCov W ρ τ_u σ numVisits).PosDef :=
  (posDef_posteriorPrecision hQ hτ σ numVisits).inv

theorem isSymm_posteriorPrecision {W : Matrix R R ℝ} {ρ τ_u : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    (posteriorPrecision W ρ τ_u σ numVisits).IsSymm :=
  (posDef_posteriorPrecision hQ hτ σ numVisits).isHermitian.isSymm

theorem isSymm_posteriorCov {W : Matrix R R ℝ} {ρ τ_u : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    (posteriorCov W ρ τ_u σ numVisits).IsSymm :=
  (posDef_posteriorCov hQ hτ σ numVisits).isHermitian.isSymm

theorem posteriorPrecision_mul_posteriorCov {W : Matrix R R ℝ} {ρ τ_u : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    posteriorPrecision W ρ τ_u σ numVisits * posteriorCov W ρ τ_u σ numVisits = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_posteriorPrecision hQ hτ σ numVisits).isUnit)

theorem posteriorCov_mul_posteriorPrecision {W : Matrix R R ℝ} {ρ τ_u : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    posteriorCov W ρ τ_u σ numVisits * posteriorPrecision W ρ τ_u σ numVisits = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_posteriorPrecision hQ hτ σ numVisits).isUnit)

theorem inv_posteriorCov {W : Matrix R R ℝ} {ρ τ_u : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    (posteriorCov W ρ τ_u σ numVisits)⁻¹ = posteriorPrecision W ρ τ_u σ numVisits :=
  Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_posteriorPrecision hQ hτ σ numVisits).isUnit)

/-- Conditional posterior mean vector
$\bm{m}_i = \bm{S}_i (\sigma^{-2} \sum_{t} \widetilde{\bm{Y}}_{it})$ expressed as a function of
subject $i$'s residualized visit vectors $\widetilde{\bm{Y}}_{it}$. -/
noncomputable def posteriorMeanResidual {V : Type*} [Fintype V] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (Y_tilde : V → EuclideanSpace ℝ R) : EuclideanSpace ℝ R :=
  (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin ((σ ^ 2)⁻¹ • ∑ t : V, Y_tilde t)

theorem posteriorMeanResidual_def {V : Type*} [Fintype V] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (Y_tilde : V → EuclideanSpace ℝ R) :
    posteriorMeanResidual W ρ τ_u σ Y_tilde =
      (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin ((σ ^ 2)⁻¹ • ∑ t : V, Y_tilde t) :=
  rfl

/-- Conditional posterior mean vector
$\bm{m}_i = \bm{S}_i (\sigma^{-2} \sum_{t} (\bm{Y}_{it} - \bm{B}^\top \bm{X}_{it} - b_i \bm{1}_R))$
expressed directly in terms of subject $i$'s observed visits $\bm{Y}_{it}$. -/
noncomputable def posteriorMean {P_cov V : Type*} [Fintype P_cov] [Fintype V]
    (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (Y_i : V → EuclideanSpace ℝ R) : EuclideanSpace ℝ R :=
  posteriorMeanResidual W ρ τ_u σ (fun t ↦ residualizedVisit B (X_i t) b_i (Y_i t))

theorem posteriorMean_def {P_cov V : Type*} [Fintype P_cov] [Fintype V]
    (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (Y_i : V → EuclideanSpace ℝ R) :
    posteriorMean W ρ τ_u σ B X_i b_i Y_i =
      posteriorMeanResidual W ρ τ_u σ (fun t ↦ residualizedVisit B (X_i t) b_i (Y_i t)) :=
  rfl

/-- Posterior predictive mean vector
$\bm{B}^\top \bm{X}_{it^\star} + b_i \bm{1}_R + \bm{m}_i$ for a future visit $t^\star$ of subject
$i$ with covariates $\bm{X}_{it^\star}$. -/
noncomputable def posteriorPredictiveMean {P_cov V : Type*} [Fintype P_cov] [Fintype V]
    (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ) (Y_i : V → EuclideanSpace ℝ R) : EuclideanSpace ℝ R :=
  normativeVectorMean B X_new + b_i • onesVec R + posteriorMean W ρ τ_u σ B X_i b_i Y_i

theorem posteriorPredictiveMean_def {P_cov V : Type*} [Fintype P_cov] [Fintype V]
    (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (X_new : P_cov → ℝ) (Y_i : V → EuclideanSpace ℝ R) :
    posteriorPredictiveMean W ρ τ_u σ B X_i b_i X_new Y_i =
      normativeVectorMean B X_new + b_i • onesVec R + posteriorMean W ρ τ_u σ B X_i b_i Y_i :=
  rfl

/-- Posterior predictive covariance matrix $\bm{S}_i + \sigma^2 \bm{I}_R$ for a future visit of
subject $i$. -/
noncomputable def posteriorPredictiveCov (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (numVisits : ℕ) :
    Matrix R R ℝ :=
  posteriorCov W ρ τ_u σ numVisits + σ ^ 2 • (1 : Matrix R R ℝ)

theorem posteriorPredictiveCov_def (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (numVisits : ℕ) :
    posteriorPredictiveCov W ρ τ_u σ numVisits =
      posteriorCov W ρ τ_u σ numVisits + σ ^ 2 • (1 : Matrix R R ℝ) :=
  rfl

/-- Whenever $\bm{Q}(\rho)$ is positive definite and $\tau_u \ne 0$, the posterior predictive
covariance matrix $\bm{S}_i + \sigma^2 \bm{I}_R$ is symmetric positive definite. -/
theorem posDef_posteriorPredictiveCov {W : Matrix R R ℝ} {ρ τ_u : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) :
    (posteriorPredictiveCov W ρ τ_u σ numVisits).PosDef :=
  (posDef_posteriorCov hQ hτ σ numVisits).add_posSemidef
    (Matrix.PosDef.one.posSemidef.smul (sq_nonneg σ))

/-- Every diagonal predictive variance entry $v_{it^\star r} = (\bm{S}_i + \sigma^2 \bm{I}_R)_{rr}$
is strictly positive whenever $\bm{Q}(\rho) \succ 0$ and $\tau_u \ne 0$. -/
theorem posteriorPredictiveCov_diag_pos {W : Matrix R R ℝ} {ρ τ_u : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (σ : ℝ) (numVisits : ℕ) (r : R) :
    0 < posteriorPredictiveCov W ρ τ_u σ numVisits r r :=
  (posDef_posteriorPredictiveCov hQ hτ σ numVisits).diag_pos

end PosteriorAndSummaries

section AbnormalAndMetrics

/-- Standardized normative deviation score
$Z_{itr} = (Y_{itr} - \widehat{\mu}_{itr}) / \sqrt{\widehat{v}_{itr}}$. -/
noncomputable def standardizedScore (y μ v : ℝ) : ℝ :=
  (y - μ) / √v

theorem standardizedScore_def (y μ v : ℝ) :
    standardizedScore y μ v = (y - μ) / √v :=
  rfl

/-- Subject-level deviation burden summary
$A_i^{(m)} = \frac{1}{m} \sum_{k=1}^m |Z_i|_{(k)}$ pooling the $m$ largest absolute standardized
deviation scores across visits and regions for subject $i$. -/
noncomputable def abnormalityBurden {L : Type*} [Fintype L] (Z : L → ℝ) (m : ℕ) : ℝ :=
  (((Finset.univ.val.map fun l ↦ |Z l|).sort (· ≥ ·)).take m).sum / (m : ℝ)

theorem abnormalityBurden_def {L : Type*} [Fintype L] (Z : L → ℝ) (m : ℕ) :
    abnormalityBurden Z m =
      (((Finset.univ.val.map fun l ↦ |Z l|).sort (· ≥ ·)).take m).sum / (m : ℝ) :=
  rfl

/-- Abnormal-subgroup scalar response $Y_{itr}^\ast = Y_{itr} + \delta_r$ shifted by region-level
abnormality signal $\delta_r$. -/
def abnormalResponse (y δ : ℝ) : ℝ :=
  y + δ

@[simp]
theorem abnormalResponse_apply (y δ : ℝ) : abnormalResponse y δ = y + δ :=
  rfl

/-- Abnormal-subgroup regional visit vector $\bm{Y}_{it}^\ast = \bm{Y}_{it} + \bm{\delta}$ shifted
by abnormality vector $\bm{\delta} \in \mathbb{R}^R$. -/
def abnormalVectorResponse {R : Type*} (Y_it δ : EuclideanSpace ℝ R) : EuclideanSpace ℝ R :=
  Y_it + δ

@[simp]
theorem abnormalVectorResponse_apply {R : Type*} (Y_it δ : EuclideanSpace ℝ R) (r : R) :
    abnormalVectorResponse Y_it δ r = abnormalResponse (Y_it r) (δ r) :=
  rfl

/-- Deviation-map mean squared error
$\mathrm{Map\text{-}MSE} = \frac{1}{n R} \sum_{i=1}^n \|\widehat{\bm{u}}_i - \bm{u}_i\|_2^2$. -/
noncomputable def mapMSE {I R : Type*} [Fintype I] [Fintype R]
    (u_hat u_true : I → EuclideanSpace ℝ R) : ℝ :=
  (∑ i : I, ‖u_hat i - u_true i‖ ^ 2) / ((Fintype.card I : ℝ) * (Fintype.card R : ℝ))

theorem mapMSE_def {I R : Type*} [Fintype I] [Fintype R]
    (u_hat u_true : I → EuclideanSpace ℝ R) :
    mapMSE u_hat u_true =
      (∑ i : I, ‖u_hat i - u_true i‖ ^ 2) / ((Fintype.card I : ℝ) * (Fintype.card R : ℝ)) :=
  rfl

end AbnormalAndMetrics

/-! ### Hierarchical Gaussian longitudinal spatial model and canonical existence -/

section HierarchicalModel

universe uI uR uT

/-- Disjoint index type for the three mutually independent stochastic layers of the hierarchical
normative model: subject intercepts $b_i$, subject spatial deviations $\bm{u}_i$, and visit
residuals $\bm{\varepsilon}_{it}$. -/
abbrev LatentIndex (I : Type uI) (T : I → Type uT) : Type (max uI uT) :=
  I ⊕ I ⊕ (Σ i : I, T i)

/-- Target space of each stochastic component indexed by `LatentIndex I T`. -/
abbrev LatentCarrier (R : Type uR) {I : Type uI} {T : I → Type uT} :
    LatentIndex I T → Type uR
  | Sum.inl _ => ULift.{uR} ℝ
  | Sum.inr (Sum.inl _) => EuclideanSpace ℝ R
  | Sum.inr (Sum.inr _) => EuclideanSpace ℝ R

instance instMeasurableSpaceLatentCarrier {I : Type uI} (R : Type uR) {T : I → Type uT} :
    (idx : LatentIndex I T) → MeasurableSpace (LatentCarrier R idx)
  | Sum.inl _ => inferInstance
  | Sum.inr (Sum.inl _) => inferInstance
  | Sum.inr (Sum.inr _) => inferInstance

/-- Bundled family of all subject intercepts $b_i$, subject spatial deviations $\bm{u}_i$, and
visit residuals $\bm{\varepsilon}_{it}$, used to state mutual independence across all subjects,
visits, and latent layers simultaneously. -/
def latentFamily {I : Type uI} {R : Type uR} {Ω : Type*} {T : I → Type uT} (b : I → Ω → ℝ)
    (u : I → Ω → EuclideanSpace ℝ R) (ε : (i : I) → T i → Ω → EuclideanSpace ℝ R) :
    (idx : LatentIndex I T) → Ω → LatentCarrier R idx
  | Sum.inl i => fun ω ↦ ULift.up (b i ω)
  | Sum.inr (Sum.inl i) => u i
  | Sum.inr (Sum.inr p) => ε p.1 p.2

@[simp]
theorem latentFamily_inl {I : Type uI} {R : Type uR} {Ω : Type*} {T : I → Type uT}
    (b : I → Ω → ℝ) (u : I → Ω → EuclideanSpace ℝ R)
    (ε : (i : I) → T i → Ω → EuclideanSpace ℝ R) (i : I) :
    latentFamily b u ε (Sum.inl i) = fun ω ↦ ULift.up (b i ω) :=
  rfl

@[simp]
theorem latentFamily_inr_inl {I : Type uI} {R : Type uR} {Ω : Type*} {T : I → Type uT}
    (b : I → Ω → ℝ) (u : I → Ω → EuclideanSpace ℝ R)
    (ε : (i : I) → T i → Ω → EuclideanSpace ℝ R) (i : I) :
    latentFamily b u ε (Sum.inr (Sum.inl i)) = u i :=
  rfl

@[simp]
theorem latentFamily_inr_inr {I : Type uI} {R : Type uR} {Ω : Type*} {T : I → Type uT}
    (b : I → Ω → ℝ) (u : I → Ω → EuclideanSpace ℝ R)
    (ε : (i : I) → T i → Ω → EuclideanSpace ℝ R) (p : Σ i : I, T i) :
    latentFamily b u ε (Sum.inr (Sum.inr p)) = ε p.1 p.2 :=
  rfl

/-- Standing probabilistic specification of the Bayesian longitudinal spatial normative model
(scalar/vector hierarchical Gaussian formulation together with Reference-model regularity,
Conditional independence, and Known adjacency):
1. `posDef_precision`: $\bm{Q}(\rho) = \bm{D} - \rho \bm{W}$ is symmetric positive definite,
2. `hasLaw_intercept`: $b_i \sim \mathcal{N}(0, \sigma_b^2)$,
3. `hasLaw_deviation`: $\bm{u}_i \sim \mathcal{N}(\bm{0}, \tau_u^2 \bm{Q}(\rho)^{-1})$,
4. `hasLaw_residual`: $\bm{\varepsilon}_{it} \sim \mathcal{N}(\bm{0}, \sigma^2 \bm{I}_R)$,
5. `indep_latent`: mutual independence across all $b_i$, $\bm{u}_i$, and $\bm{\varepsilon}_{it}$,
6. `response_eq`: $\bm{Y}_{it} = \bm{B}^\top \bm{X}_{it} + b_i \bm{1}_R + \bm{u}_i +
   \bm{\varepsilon}_{it}$. -/
structure NormativeHierarchy {I : Type uI} {P_cov : Type*} {R : Type uR} {Ω : Type*}
    {T : I → Type uT} [Fintype P_cov] [Fintype R]
    [DecidableEq R] [MeasurableSpace Ω] (P : Measure Ω) (W : Matrix R R ℝ) (ρ : ℝ)
    (B : Matrix P_cov R ℝ) (X : (i : I) → T i → P_cov → ℝ) (σ_b τ_u σ : ℝ)
    (b : I → Ω → ℝ) (u : I → Ω → EuclideanSpace ℝ R)
    (ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R) : Prop where
  /-- Positive definiteness of $\bm{Q}(\rho) = \bm{D} - \rho \bm{W}$. -/
  posDef_precision : (carPrecision W ρ).PosDef
  /-- Gaussian subject-level random intercept law $b_i \sim \mathcal{N}(0, \sigma_b^2)$. -/
  hasLaw_intercept : ∀ i : I, HasLaw (b i) (gaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩) P
  /-- Multivariate Gaussian spatial deviation law
  $\bm{u}_i \sim \mathcal{N}(\bm{0}, \tau_u^2 \bm{Q}(\rho)^{-1})$. -/
  hasLaw_deviation :
    ∀ i : I, HasLaw (u i) (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P
  /-- Multivariate Gaussian visit residual law
  $\bm{\varepsilon}_{it} \sim \mathcal{N}(\bm{0}, \sigma^2 \bm{I}_R)$. -/
  hasLaw_residual :
    ∀ (i : I) (t : T i), HasLaw (ε i t) (multivariateGaussian 0 (σ ^ 2 • 1)) P
  /-- Mutual independence across all subject intercepts, spatial deviations, and visit residuals. -/
  indep_latent : iIndepFun (latentFamily b u ε) P
  /-- Vector normative response decomposition across subjects and visits. -/
  response_eq :
    ∀ (i : I) (t : T i) (ω : Ω),
      Y i t ω = normativeVectorResponse B (X i t) (b i ω) (u i ω) (ε i t ω)

/-- Componentwise law of each latent index in the canonical product-measure realization. -/
noncomputable def latentComponentMeasure {I : Type uI} {R : Type uR} {T : I → Type uT}
    [Fintype R] [DecidableEq R] (W : Matrix R R ℝ) (ρ σ_b τ_u σ : ℝ) :
    (idx : LatentIndex I T) → Measure (LatentCarrier R idx)
  | Sum.inl _ => (gaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩).map MeasurableEquiv.ulift.symm
  | Sum.inr (Sum.inl _) => multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)
  | Sum.inr (Sum.inr _) => multivariateGaussian 0 (σ ^ 2 • 1)

instance instIsProbabilityMeasureLatentComponent {I : Type uI} {R : Type uR} {T : I → Type uT}
    [Fintype R] [DecidableEq R] (W : Matrix R R ℝ) (ρ σ_b τ_u σ : ℝ) (idx : LatentIndex I T) :
    IsProbabilityMeasure (latentComponentMeasure W ρ σ_b τ_u σ idx) := by
  cases idx with
  | inl _ =>
    exact ⟨by
      rw [latentComponentMeasure.eq_def,
        Measure.map_apply MeasurableEquiv.ulift.symm.measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact (instIsProbabilityMeasureGaussianReal _ _).measure_univ⟩
  | inr s =>
    cases s <;> exact inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))

/-- Canonical product-space existence theorem: for any finite subject index type, finite visit
schedules, covariate design, regression matrix $\bm{B}$, variance scales $(\sigma_b, \tau_u,
\sigma)$, and admissible CAR precision $\bm{Q}(\rho) \succ 0$, there exists a probability space
realizing `NormativeHierarchy`. -/
theorem exists_normativeHierarchy {I : Type uI} {P_cov : Type*} {R : Type uR} {T : I → Type uT}
    [Finite I] [∀ i, Finite (T i)] [Fintype P_cov] [Fintype R] [DecidableEq R]
    {W : Matrix R R ℝ} {ρ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (B : Matrix P_cov R ℝ) (X : (i : I) → T i → P_cov → ℝ) (σ_b τ_u σ : ℝ) :
    ∃ (Ω : Type (max uI uR uT)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (b : I → Ω → ℝ) (u : I → Ω → EuclideanSpace ℝ R)
      (ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R),
      NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y := by
  have : Fintype I := Fintype.ofFinite I
  have : ∀ i, Fintype (T i) := fun i ↦ Fintype.ofFinite (T i)
  let μFam : (idx : LatentIndex I T) → Measure (LatentCarrier R idx) :=
    latentComponentMeasure (T := T) W ρ σ_b τ_u σ
  let Ω := (idx : LatentIndex I T) → LatentCarrier R idx
  let P : Measure Ω := Measure.pi μFam
  let b : I → Ω → ℝ := fun i ω ↦ (ω (Sum.inl i)).down
  let u : I → Ω → EuclideanSpace ℝ R := fun i ω ↦ ω (Sum.inr (Sum.inl i))
  let ε : (i : I) → T i → Ω → EuclideanSpace ℝ R := fun i t ω ↦ ω (Sum.inr (Sum.inr ⟨i, t⟩))
  let Y : (i : I) → T i → Ω → EuclideanSpace ℝ R :=
    fun i t ω ↦ normativeVectorResponse B (X i t) (b i ω) (u i ω) (ε i t ω)
  refine ⟨Ω, inferInstance, P, inferInstance, b, u, ε, Y, ?_⟩
  have hlaw : ∀ idx : LatentIndex I T, HasLaw (fun ω : Ω ↦ ω idx) (μFam idx) P := fun idx ↦
    { aemeasurable := (measurable_pi_apply idx).aemeasurable
      map_eq := (MeasureTheory.measurePreserving_eval μFam idx).map_eq }
  have hintercept : ∀ i : I, HasLaw (b i) (gaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩) P := by
    intro i
    refine
      { aemeasurable :=
          MeasurableEquiv.ulift.measurable.comp_aemeasurable (hlaw (Sum.inl i)).aemeasurable
        map_eq := ?_ }
    have h1 : P.map (fun ω : Ω ↦ (ω (Sum.inl i) : ULift.{uR} ℝ)) =
        (gaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩).map MeasurableEquiv.ulift.symm :=
      (hlaw (Sum.inl i)).map_eq
    calc
      P.map (b i) =
          (P.map (fun ω : Ω ↦ (ω (Sum.inl i) : ULift.{uR} ℝ))).map MeasurableEquiv.ulift := by
        rw [Measure.map_map MeasurableEquiv.ulift.measurable (measurable_pi_apply (Sum.inl i))]
        rfl
      _ = ((gaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩).map MeasurableEquiv.ulift.symm).map
            MeasurableEquiv.ulift := by
        rw [h1]
      _ = gaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩ := by
        rw [Measure.map_map MeasurableEquiv.ulift.measurable MeasurableEquiv.ulift.symm.measurable]
        simp
  refine
    { posDef_precision := hQ
      hasLaw_intercept := hintercept
      hasLaw_deviation := fun i ↦ hlaw (Sum.inr (Sum.inl i))
      hasLaw_residual := fun i t ↦ hlaw (Sum.inr (Sum.inr ⟨i, t⟩))
      indep_latent := ?_
      response_eq := fun _ _ _ ↦ rfl }
  have hid : latentFamily b u ε = fun (idx : LatentIndex I T) (ω : Ω) ↦ ω idx := by
    funext idx ω
    cases idx with
    | inl _ => rfl
    | inr s => cases s <;> rfl
  rw [hid]
  exact ProbabilityTheory.iIndepFun_pi (μ := μFam) fun _ ↦ aemeasurable_id

end HierarchicalModel

end Papers.arxiv_2605_14565
