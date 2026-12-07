module
/-
Source paper attribution (adapted work):
Authors: Jinglong Zhao
Title: "Optimal Control Variates for Survey Sampling and Causal Inference"
Source: arXiv:2608.15333 (v2), https://arxiv.org/abs/2608.15333v2
Copyright: Copyright (c) 2026 Jinglong Zhao. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided on an "AS IS" and "AS AVAILABLE" basis without
  warranties or conditions of any kind (see Section 5 of CC BY 4.0).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source paper above. Modifications: translated informal mathematical definitions,
  statements, and proofs into Lean 4 syntax, types, and proof terms.
Non-endorsement: Nothing in this adaptation constitutes or implies permission to assert
  or imply that the original author(s) or licensor endorse, sponsor, or are connected
  with this adaptation or its use.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2608_15333.DependencyNeighborhoodCLT
public import Papers.arxiv_2608_15333.MatrixPreliminaries

import Mathlib.Probability.Independence.Integration

/-!
# Control Variate Quadratic Optimality, Covariance Matrix Bounds, and i.i.d. Outer Moments

This module formalizes the pairwise covariance matrix of an indexed family of random variables,
its positive-semidefiniteness and sparsity bounds under `[0, 1]`-boundedness and dependency
neighborhoods, the general `p`-variate control variate estimator and its unconditional Moore–Penrose
pseudoinverse variance minimization identities, and i.i.d. second-moment outer expectation formulas
from Jinglong Zhao, *"Optimal Control Variates for Survey Sampling and Causal Inference"*
(`arXiv:2608.15333v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_15333.covMatrixOfRV`: pairwise covariance matrix
  `Σ_{i,j} = Cov(D_i, D_j)` of a family of real random variables `D : ι → Ω → ℝ`, together with
  `isSymm_covMatrixOfRV`, `covariance_sum_mul_eq_dotProduct_covMatrixOfRV`,
  `variance_sum_mul_eq_dotProduct_covMatrixOfRV`, and `posSemidef_covMatrixOfRV`.
- `Papers.arxiv_2608_15333.covMatrixOfRV_eq_zero_of_not_mem`,
  `Papers.arxiv_2608_15333.sum_abs_covMatrixOfRV_le`,
  `Papers.arxiv_2608_15333.abs_mulVec_covMatrixOfRV_le`, and
  `Papers.arxiv_2608_15333.dotProduct_covMatrixOfRV_mulVec_le`: entrywise, rowwise, and quadratic
  form bounds for `[0, 1]`-valued random variables under `HasDependencyNeighborhoods`.
- `Papers.arxiv_2608_15333.controlVariate` and
  `Papers.arxiv_2608_15333.optControlVariateCoeff`: general `p`-variate control variate estimator
  `θ̂ - ∑_{r=1}^p γ_r (X̂_r - E[X̂_r])` and Moore–Penrose optimal coefficient vector
  `γ* = Cov(X̂)^+ Cov(θ̂, X̂)`.
- `Papers.arxiv_2608_15333.covMatrixOfRV_mulVec_optControlVariateCoeff`,
  `Papers.arxiv_2608_15333.variance_controlVariate_sub_opt`,
  `Papers.arxiv_2608_15333.variance_controlVariate_opt_le`, and
  `Papers.arxiv_2608_15333.variance_controlVariate_opt_eq`: unconditional normal equations,
  exact quadratic variance regret decomposition, global variance optimality, and optimal variance
  reduction formula, valid even when `Cov(X̂)` is singular.
- `Papers.arxiv_2608_15333.integral_mul_iid_eq` and
  `Papers.arxiv_2608_15333.integral_mul_iid_pair_eq`: outer second-moment expectation identities
  for i.i.d. real and `ℝ × ℝ`-valued superpopulation outcomes.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Pairwise design covariance matrix and dependency-neighborhood bounds in Sections 2, 3, EC.1, and
  EC.4: `covMatrixOfRV`, `posSemidef_covMatrixOfRV`, `memLp_two_of_mem_Icc`,
  `sum_abs_covMatrixOfRV_le`, `abs_mulVec_covMatrixOfRV_le`, `dotProduct_covMatrixOfRV_mulVec_le`.
- General `p`-variate control variate quadratic expansion (Eq. (EC.49), `main.tex:3909`),
  Moore–Penrose optimal coefficients (Eq. (EC.5), `main.tex:1797`), optimal
  variance formula (Eq. (EC.42), `main.tex:3883`), and quadratic regret comparison
  (Eq. (EC.59), `main.tex:4886`): `controlVariate`, `variance_controlVariate_eq`,
  `optControlVariateCoeff`, `covMatrixOfRV_mulVec_optControlVariateCoeff`,
  `variance_controlVariate_sub_opt`, `variance_controlVariate_opt_le`,
  `variance_controlVariate_opt_eq`.
- Superpopulation i.i.d. outer expectations in the proofs of Theorems 2, 4, and EC.2:
  `integral_mul_iid_eq`, `integral_mul_iid_pair_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ProbabilityTheory

namespace Papers.arxiv_2608_15333

/-! ### 1. Pairwise Covariance Matrix & Bilinear/Quadratic Variance Identities -/

section CovarianceMatrix

/-- Pairwise covariance matrix $\Sigma_{i,j} = \mathrm{Cov}(D_i, D_j)$ of a family of real-valued
random variables `D : ι → Ω → ℝ` under a measure `P`. -/
noncomputable def covMatrixOfRV {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ covariance (D i) (D j) P

/-- Definitional unfolding of `covMatrixOfRV`. -/
theorem covMatrixOfRV_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : ι → Ω → ℝ) :
    covMatrixOfRV P D = fun i j ↦ covariance (D i) (D j) P := by
  rfl

/-- Entrywise evaluation of `covMatrixOfRV`. -/
@[simp, grind =]
theorem covMatrixOfRV_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : ι → Ω → ℝ)
    (i j : ι) :
    covMatrixOfRV P D i j = covariance (D i) (D j) P := by
  rfl

/-- The pairwise covariance matrix `covMatrixOfRV P D` is symmetric. -/
theorem isSymm_covMatrixOfRV {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ι → Ω → ℝ) : (covMatrixOfRV P D).IsSymm := by
  ext i j
  simp [covariance_comm]

/-- Bilinear covariance identity: for square-integrable random variables `D_i`, the covariance of
linear combinations `∑ i, u_i D_i` and `∑ j, v_j D_j` equals `u ⬝ᵥ (covMatrixOfRV P D *ᵥ v)`. -/
theorem covariance_sum_mul_eq_dotProduct_covMatrixOfRV {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → ℝ}
    (hD : ∀ i, MemLp (D i) 2 P) (u v : ι → ℝ) :
    covariance (fun ω ↦ ∑ i : ι, u i * D i ω) (fun ω ↦ ∑ j : ι, v j * D j ω) P =
      dotProduct u ((covMatrixOfRV P D).mulVec v) := by
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hD i).const_mul (u i))
    (fun j ↦ (hD j).const_mul (v j))]
  simp only [dotProduct, Matrix.mulVec, covMatrixOfRV_apply, covariance_const_mul_left,
    covariance_const_mul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic variance identity: for square-integrable random variables `D_i`, the variance of a
linear combination `∑ i, u_i D_i` equals `u ⬝ᵥ (covMatrixOfRV P D *ᵥ u)`. -/
theorem variance_sum_mul_eq_dotProduct_covMatrixOfRV {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → ℝ}
    (hD : ∀ i, MemLp (D i) 2 P) (u : ι → ℝ) :
    variance (fun ω ↦ ∑ i : ι, u i * D i ω) P =
      dotProduct u ((covMatrixOfRV P D).mulVec u) := by
  have hmem : MemLp (fun ω ↦ ∑ i : ι, u i * D i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hD i).const_mul (u i)
  rw [← covariance_self hmem.aemeasurable, covariance_sum_mul_eq_dotProduct_covMatrixOfRV hD u u]

/-- The pairwise covariance matrix `covMatrixOfRV P D` of square-integrable random variables is
positive semidefinite. -/
theorem posSemidef_covMatrixOfRV {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → ℝ} (hD : ∀ i, MemLp (D i) 2 P) :
    (covMatrixOfRV P D).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_covMatrixOfRV P D).eq
  · have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * covMatrixOfRV P D i j * xj) =
        variance (fun ω ↦ ∑ i ∈ x.support, x i * D i ω) P := by
      rw [variance_fun_sum' fun i _ ↦ (hD i).const_mul (x i)]
      simp only [Finsupp.sum, star_trivial, covMatrixOfRV_apply, covariance_const_mul_left,
        covariance_const_mul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    exact variance_nonneg _ P

/-- Any measurable `[0, 1]`-valued random variable on a probability space belongs to `ℒ²(P)`. -/
theorem memLp_two_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : Measurable X)
    (hbdd : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) : MemLp X 2 P := by
  exact memLp_of_bounded (Filter.Eventually.of_forall hbdd) hmeas.aestronglyMeasurable 2

/-- Centering a measurable `[0, 1]`-valued random variable on a probability space produces
deviations bounded in absolute value by `1`. -/
theorem abs_sub_integral_le_one_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : Measurable X)
    (hbdd : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    |X ω - ∫ ω', X ω' ∂P| ≤ 1 := by
  have hint : Integrable X P := (memLp_two_of_mem_Icc hmeas hbdd).integrable one_le_two
  have h0 : 0 ≤ ∫ ω', X ω' ∂P := integral_nonneg fun ω' ↦ (hbdd ω').1
  have h1 : ∫ ω', X ω' ∂P ≤ 1 :=
    (integral_mono hint (integrable_const (1 : ℝ)) fun ω' ↦ (hbdd ω').2).trans_eq
      (by simp [probReal_univ])
  exact abs_le.mpr ⟨by linarith [(hbdd ω).1], by linarith [(hbdd ω).2]⟩

/-- Subtracting coordinatewise expectations preserves `HasDependencyNeighborhoods` with the same
neighborhood structure `N`. -/
theorem hasDependencyNeighborhoods_sub_integral {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {D : ι → Ω → ℝ} {N : ι → Finset ι}
    (h : HasDependencyNeighborhoods P D N) :
    HasDependencyNeighborhoods P (fun i ω ↦ D i ω - ∫ ω', D i ω' ∂P) N := by
  exact h.comp fun i ↦ measurable_id.sub_const (∫ ω', D i ω' ∂P)

/-- Under `HasDependencyNeighborhoods P D N` for `[0, 1]`-valued random variables, `covMatrixOfRV`
vanishes outside each dependency neighborhood: `covMatrixOfRV P D i j = 0` whenever `j ∉ N i`. -/
theorem covMatrixOfRV_eq_zero_of_not_mem {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → ℝ} {N : ι → Finset ι}
    (h : HasDependencyNeighborhoods P D N) (hbdd : ∀ i ω, D i ω ∈ Set.Icc (0 : ℝ) 1)
    {i j : ι} (hj : j ∉ N i) : covMatrixOfRV P D i j = 0 := by
  exact (h.indepFun_of_not_mem hj).covariance_eq_zero
    (memLp_two_of_mem_Icc (h.measurable i) (hbdd i))
    (memLp_two_of_mem_Icc (h.measurable j) (hbdd j))

/-- Every entry of the pairwise covariance matrix of measurable `[0, 1]`-valued random variables on
a probability space has absolute value at most `1`. -/
theorem abs_covMatrixOfRV_apply_le_one {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (D i))
    (hbdd : ∀ i ω, D i ω ∈ Set.Icc (0 : ℝ) 1) (i j : ι) :
    |covMatrixOfRV P D i j| ≤ 1 := by
  rw [covMatrixOfRV_apply, covariance]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
    (by simp [probReal_univ])
  dsimp only
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_sub_integral_le_one_of_mem_Icc (hmeas i) (hbdd i) ω)
    (abs_sub_integral_le_one_of_mem_Icc (hmeas j) (hbdd j) ω) (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- Under `HasDependencyNeighborhoods P D N` with `D i ω ∈ [0, 1]` and `|N i| ≤ d`, the sum of
absolute entries of `covMatrixOfRV P D` is at most `|ι| * d`. -/
theorem sum_abs_covMatrixOfRV_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → ℝ}
    {N : ι → Finset ι} {d : ℝ} (h : HasDependencyNeighborhoods P D N)
    (hbdd : ∀ i ω, D i ω ∈ Set.Icc (0 : ℝ) 1) (hcard : ∀ i, ((N i).card : ℝ) ≤ d) :
    ∑ i : ι, ∑ j : ι, |covMatrixOfRV P D i j| ≤ (Fintype.card ι : ℝ) * d := by
  have hrow (i : ι) : ∑ j : ι, |covMatrixOfRV P D i j| ≤ d := by
    have hsub : ∑ j : ι, |covMatrixOfRV P D i j| = ∑ j ∈ N i, |covMatrixOfRV P D i j| := by
      refine (Finset.sum_subset (Finset.subset_univ (N i)) fun j _ hj ↦ ?_).symm
      rw [covMatrixOfRV_eq_zero_of_not_mem h hbdd hj, abs_zero]
    rw [hsub]
    calc ∑ j ∈ N i, |covMatrixOfRV P D i j|
      _ ≤ ∑ _j ∈ N i, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ abs_covMatrixOfRV_apply_le_one h.measurable hbdd i j
      _ = ((N i).card : ℝ) := by simp
      _ ≤ d := hcard i
  calc ∑ i : ι, ∑ j : ι, |covMatrixOfRV P D i j|
    _ ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (Fintype.card ι : ℝ) * d := by simp

/-- Under `HasDependencyNeighborhoods P D N` with `D i ω ∈ [0, 1]`, `|N i| ≤ d`, and `|u j| ≤ U`
(`0 ≤ U`), each coordinate of `(covMatrixOfRV P D).mulVec u` is bounded in absolute value by
`d * U`. -/
theorem abs_mulVec_covMatrixOfRV_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → ℝ}
    {N : ι → Finset ι} {d U : ℝ} (h : HasDependencyNeighborhoods P D N)
    (hbdd : ∀ i ω, D i ω ∈ Set.Icc (0 : ℝ) 1) (hcard : ∀ i, ((N i).card : ℝ) ≤ d)
    {u : ι → ℝ} (hU : 0 ≤ U) (hu : ∀ j, |u j| ≤ U) (i : ι) :
    |((covMatrixOfRV P D).mulVec u) i| ≤ d * U := by
  have hsub : ((covMatrixOfRV P D).mulVec u) i =
      ∑ j ∈ N i, covMatrixOfRV P D i j * u j := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ (N i)) fun j _ hj ↦ ?_).symm
    rw [covMatrixOfRV_eq_zero_of_not_mem h hbdd hj, zero_mul]
  rw [hsub]
  calc |∑ j ∈ N i, covMatrixOfRV P D i j * u j|
    _ ≤ ∑ j ∈ N i, |covMatrixOfRV P D i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ N i, U := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_mul (abs_covMatrixOfRV_apply_le_one h.measurable hbdd i j) (hu j)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul U)
    _ = ((N i).card : ℝ) * U := by simp
    _ ≤ d * U := mul_le_mul_of_nonneg_right (hcard i) hU

/-- Under `HasDependencyNeighborhoods P D N` with `D i ω ∈ [0, 1]`, `|N i| ≤ d`, and `|u j| ≤ U`
(`0 ≤ U`), the quadratic form `u ⬝ᵥ (covMatrixOfRV P D *ᵥ u)` is at most `|ι| * d * U ^ 2`. -/
theorem dotProduct_covMatrixOfRV_mulVec_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {D : ι → Ω → ℝ}
    {N : ι → Finset ι} {d U : ℝ} (h : HasDependencyNeighborhoods P D N)
    (hbdd : ∀ i ω, D i ω ∈ Set.Icc (0 : ℝ) 1) (hcard : ∀ i, ((N i).card : ℝ) ≤ d)
    {u : ι → ℝ} (hU : 0 ≤ U) (hu : ∀ j, |u j| ≤ U) :
    dotProduct u ((covMatrixOfRV P D).mulVec u) ≤ (Fintype.card ι : ℝ) * d * U ^ 2 := by
  refine (le_abs_self _).trans ?_
  rw [dotProduct]
  calc |∑ i : ι, u i * ((covMatrixOfRV P D).mulVec u) i|
    _ ≤ ∑ i : ι, |u i * ((covMatrixOfRV P D).mulVec u) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, U * (d * U) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (hu i) (abs_mulVec_covMatrixOfRV_le h hbdd hcard hU hu i)
        (abs_nonneg _) hU
    _ = (Fintype.card ι : ℝ) * d * U ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end CovarianceMatrix

/-! ### 2. General `p`-Variate Control Variate Quadratic Optimality -/

section ControlVariateOptimality

/-- General `p`-variate control variate estimator
$\widehat{\theta}^{\mathrm{CV}}(\gamma)(\omega) = \widehat{\theta}(\omega) -
\sum_{r=1}^p \gamma_r (\widehat{X}_r(\omega) - \mathbb{E}_P[\widehat{X}_r])$. -/
noncomputable def controlVariate {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (θHat : Ω → ℝ) (XHat : Fin p → Ω → ℝ) (γ : Fin p → ℝ) (ω : Ω) : ℝ :=
  θHat ω - ∑ r : Fin p, γ r * (XHat r ω - ∫ ω', XHat r ω' ∂P)

/-- Definitional unfolding of `controlVariate`. -/
theorem controlVariate_def {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (θHat : Ω → ℝ) (XHat : Fin p → Ω → ℝ) (γ : Fin p → ℝ) :
    controlVariate P θHat XHat γ =
      fun ω ↦ θHat ω - ∑ r : Fin p, γ r * (XHat r ω - ∫ ω', XHat r ω' ∂P) := by
  rfl

/-- Pointwise evaluation of `controlVariate`. -/
@[simp, grind =]
theorem controlVariate_apply {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (θHat : Ω → ℝ) (XHat : Fin p → Ω → ℝ) (γ : Fin p → ℝ) (ω : Ω) :
    controlVariate P θHat XHat γ ω =
      θHat ω - ∑ r : Fin p, γ r * (XHat r ω - ∫ ω', XHat r ω' ∂P) := by
  rfl

/-- Unbiasedness invariance: for any coefficient vector `γ : Fin p → ℝ`, `controlVariate` has the
same expectation under `P` as the base estimator `θHat`. -/
theorem integral_controlVariate {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θHat : Ω → ℝ} {XHat : Fin p → Ω → ℝ}
    (hθ : Integrable θHat P) (hX : ∀ r, Integrable (XHat r) P) (γ : Fin p → ℝ) :
    ∫ ω, controlVariate P θHat XHat γ ω ∂P = ∫ ω, θHat ω ∂P := by
  have hterm_int (r : Fin p) :
      Integrable (fun ω ↦ γ r * (XHat r ω - ∫ ω', XHat r ω' ∂P)) P :=
    ((hX r).sub (integrable_const _)).const_mul (γ r)
  simp only [controlVariate_apply]
  rw [integral_sub hθ (integrable_finsetSum Finset.univ fun r _ ↦ hterm_int r),
    integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
  have hzero : ∑ r : Fin p, ∫ ω, γ r * (XHat r ω - ∫ ω', XHat r ω' ∂P) ∂P = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_const_mul, integral_sub (hX r) (integrable_const _), integral_const]
    simp [probReal_univ]
  rw [hzero, sub_zero]

/-- If `θHat` and every `XHat r` belong to `ℒ²(P)`, then `controlVariate P θHat XHat γ` belongs to
`ℒ²(P)` for every `γ : Fin p → ℝ`. -/
theorem memLp_two_controlVariate {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θHat : Ω → ℝ} {XHat : Fin p → Ω → ℝ}
    (hθ : MemLp θHat 2 P) (hX : ∀ r, MemLp (XHat r) 2 P) (γ : Fin p → ℝ) :
    MemLp (controlVariate P θHat XHat γ) 2 P := by
  exact hθ.sub (memLp_finsetSum Finset.univ fun r _ ↦ ((hX r).sub (memLp_const _)).const_mul (γ r))

/-- Quadratic expansion of the variance of `controlVariate P θHat XHat γ` with respect to the
coefficient vector `γ`. -/
theorem variance_controlVariate_eq {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θHat : Ω → ℝ} {XHat : Fin p → Ω → ℝ}
    (hθ : MemLp θHat 2 P) (hX : ∀ r, MemLp (XHat r) 2 P) (γ : Fin p → ℝ) :
    variance (controlVariate P θHat XHat γ) P =
      variance θHat P - 2 * dotProduct γ (fun r ↦ covariance θHat (XHat r) P) +
        dotProduct γ ((covMatrixOfRV P XHat).mulVec γ) := by
  let S : Ω → ℝ := fun ω ↦ ∑ r : Fin p, γ r * XHat r ω
  have hS : MemLp S 2 P := memLp_finsetSum Finset.univ fun r _ ↦ (hX r).const_mul (γ r)
  have hshift : controlVariate P θHat XHat γ =
      fun ω ↦ (θHat - S) ω + ∑ r : Fin p, γ r * ∫ ω', XHat r ω' ∂P := by
    ext ω
    simp only [controlVariate_apply, S, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hcov : covariance θHat S P = dotProduct γ (fun r ↦ covariance θHat (XHat r) P) := by
    dsimp only [S]
    rw [covariance_fun_sum_right (fun r ↦ (hX r).const_mul (γ r)) hθ]
    simp only [dotProduct, covariance_const_mul_right]
  rw [hshift, variance_add_const (hθ.sub hS).aestronglyMeasurable, variance_sub hθ hS, hcov,
    variance_sum_mul_eq_dotProduct_covMatrixOfRV hX γ]

/-- Moore–Penrose optimal control variate coefficient vector
$\gamma^* = \mathrm{Cov}(\widehat{X})^+ \mathrm{Cov}(\widehat{\theta}, \widehat{X})$. -/
noncomputable def optControlVariateCoeff {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (θHat : Ω → ℝ) (XHat : Fin p → Ω → ℝ) : Fin p → ℝ :=
  (psdPinv (covMatrixOfRV P XHat)).mulVec (fun r ↦ covariance θHat (XHat r) P)

/-- Definitional unfolding of `optControlVariateCoeff`. -/
theorem optControlVariateCoeff_def {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (θHat : Ω → ℝ) (XHat : Fin p → Ω → ℝ) :
    optControlVariateCoeff P θHat XHat =
      (psdPinv (covMatrixOfRV P XHat)).mulVec (fun r ↦ covariance θHat (XHat r) P) := by
  rfl

private lemma covariance_eq_zero_of_variance_right_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ℝ) {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hvar : variance Y P = 0) : covariance X Y P = 0 := by
  have hae : ∀ᵐ ω ∂P, Y ω = ∫ ω', Y ω' ∂P := ae_eq_integral_of_variance_eq_zero hY hvar
  rw [covariance]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  simp [hω]

/-- Unconditional normal equations for the optimal control variate coefficients:
`covMatrixOfRV P XHat *ᵥ optControlVariateCoeff P θHat XHat = Cov(θHat, XHat)`, holding without
any nonsingularity assumption on `covMatrixOfRV P XHat`. -/
theorem covMatrixOfRV_mulVec_optControlVariateCoeff {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → ℝ} {XHat : Fin p → Ω → ℝ}
    (hθ : MemLp θHat 2 P) (hX : ∀ r, MemLp (XHat r) 2 P) :
    (covMatrixOfRV P XHat).mulVec (optControlVariateCoeff P θHat XHat) =
      fun r ↦ covariance θHat (XHat r) P := by
  let H : Matrix (Fin p) (Fin p) ℝ := covMatrixOfRV P XHat
  let c : Fin p → ℝ := fun r ↦ covariance θHat (XHat r) P
  let U : Matrix (Fin p) (Fin p) ℝ := sortedEigenmatrix H
  let lam : Fin p → ℝ := sortedEigenvalue H
  have hH_psd : H.PosSemidef := posSemidef_covMatrixOfRV hX
  have hH_symm : H.IsSymm := isSymm_covMatrixOfRV P XHat
  have hUUt : U * Uᵀ = 1 := by
    have hU := sortedEigenmatrix_mem_orthogonalGroup hH_symm
    rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hdiag_c :
      (Matrix.diagonal (fun l : Fin p ↦ if 0 < lam l then (1 : ℝ) else 0)).mulVec
        (Uᵀ.mulVec c) = Uᵀ.mulVec c := by
    ext l
    simp only [Matrix.mulVec_diagonal]
    split_ifs with hpos
    · exact one_mul _
    · rw [zero_mul]
      have hlam0 : lam l = 0 :=
        le_antisymm (not_lt.mp hpos) (sortedEigenvalue_nonneg_of_posSemidef hH_psd l)
      let u := sortedEigenvector H l
      have hvar0 : variance (fun ω ↦ ∑ r : Fin p, u r * XHat r ω) P = 0 := by
        rw [variance_sum_mul_eq_dotProduct_covMatrixOfRV hX u]
        change dotProduct u (H.mulVec u) = 0
        rw [mulVec_sortedEigenvector hH_symm l]
        change dotProduct u (lam l • u) = 0
        rw [hlam0, zero_smul, dotProduct_zero]
      have hcov_u : (Uᵀ.mulVec c) l = covariance θHat (fun ω ↦ ∑ r : Fin p, u r * XHat r ω) P := by
        rw [covariance_fun_sum_right (fun r ↦ (hX r).const_mul (u r)) hθ]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, covariance_const_mul_right,
          U, c, u, sortedEigenvector_apply]
      rw [hcov_u]
      exact (covariance_eq_zero_of_variance_right_eq_zero θHat
        (memLp_finsetSum Finset.univ fun r _ ↦ (hX r).const_mul (u r)) hvar0).symm
  change H.mulVec ((psdPinv H).mulVec c) = c
  calc H.mulVec ((psdPinv H).mulVec c)
    _ = (psdRangeProj H).mulVec c := by
      rw [Matrix.mulVec_mulVec, self_mul_psdPinv hH_psd]
    _ = (U * (Matrix.diagonal (fun l : Fin p ↦ if 0 < lam l then (1 : ℝ) else 0) * Uᵀ)).mulVec
          c := by
      rw [psdRangeProj_eq_of_isSortedEigenDecomp hH_psd
        (isSortedEigenDecomp_sortedEigenmatrix hH_symm), Matrix.mul_assoc]
    _ = U.mulVec
          ((Matrix.diagonal (fun l : Fin p ↦ if 0 < lam l then (1 : ℝ) else 0)).mulVec
            (Uᵀ.mulVec c)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (U * Uᵀ).mulVec c := by rw [hdiag_c, Matrix.mulVec_mulVec]
    _ = c := by rw [hUUt, Matrix.one_mulVec]

/-- Exact quadratic variance regret identity: for any coefficient vector `γ : Fin p → ℝ`,
`Var(controlVariate γ) - Var(controlVariate γ*) = (γ - γ*) ⬝ᵥ (Cov(XHat) *ᵥ (γ - γ*))`. -/
theorem variance_controlVariate_sub_opt {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → ℝ} {XHat : Fin p → Ω → ℝ}
    (hθ : MemLp θHat 2 P) (hX : ∀ r, MemLp (XHat r) 2 P) (γ : Fin p → ℝ) :
    variance (controlVariate P θHat XHat γ) P -
        variance (controlVariate P θHat XHat (optControlVariateCoeff P θHat XHat)) P =
      dotProduct (γ - optControlVariateCoeff P θHat XHat)
        ((covMatrixOfRV P XHat).mulVec (γ - optControlVariateCoeff P θHat XHat)) := by
  let H := covMatrixOfRV P XHat
  let c : Fin p → ℝ := fun r ↦ covariance θHat (XHat r) P
  let γOpt := optControlVariateCoeff P θHat XHat
  have hnorm : H.mulVec γOpt = c := covMatrixOfRV_mulVec_optControlVariateCoeff hθ hX
  have hsymm : dotProduct γOpt (H.mulVec γ) = dotProduct γ c := by
    calc dotProduct γOpt (H.mulVec γ)
      _ = dotProduct (Matrix.vecMul γOpt H) γ := Matrix.dotProduct_mulVec γOpt H γ
      _ = dotProduct (H.mulVec γOpt) γ := by
        rw [← Matrix.mulVec_transpose, (isSymm_covMatrixOfRV P XHat).eq]
      _ = dotProduct γ c := by rw [hnorm, dotProduct_comm]
  rw [variance_controlVariate_eq hθ hX γ, variance_controlVariate_eq hθ hX γOpt]
  change (variance θHat P - 2 * dotProduct γ c + dotProduct γ (H.mulVec γ)) -
      (variance θHat P - 2 * dotProduct γOpt c + dotProduct γOpt (H.mulVec γOpt)) =
    dotProduct (γ - γOpt) (H.mulVec (γ - γOpt))
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hnorm, hsymm]
  ring

/-- Global variance optimality of `optControlVariateCoeff`: for every coefficient vector
`γ : Fin p → ℝ`, `Var(controlVariate γ*) ≤ Var(controlVariate γ)`. -/
theorem variance_controlVariate_opt_le {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → ℝ} {XHat : Fin p → Ω → ℝ}
    (hθ : MemLp θHat 2 P) (hX : ∀ r, MemLp (XHat r) 2 P) (γ : Fin p → ℝ) :
    variance (controlVariate P θHat XHat (optControlVariateCoeff P θHat XHat)) P ≤
      variance (controlVariate P θHat XHat γ) P := by
  refine sub_nonneg.mp ?_
  rw [variance_controlVariate_sub_opt hθ hX γ,
    ← variance_sum_mul_eq_dotProduct_covMatrixOfRV hX (γ - optControlVariateCoeff P θHat XHat)]
  exact variance_nonneg _ P

/-- Closed-form variance of the optimal control variate estimator:
`Var(controlVariate γ*) = Var(θHat) - Cov(θHat, XHat) ⬝ᵥ optControlVariateCoeff P θHat XHat`. -/
theorem variance_controlVariate_opt_eq {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θHat : Ω → ℝ} {XHat : Fin p → Ω → ℝ}
    (hθ : MemLp θHat 2 P) (hX : ∀ r, MemLp (XHat r) 2 P) :
    variance (controlVariate P θHat XHat (optControlVariateCoeff P θHat XHat)) P =
      variance θHat P -
        dotProduct (fun r ↦ covariance θHat (XHat r) P) (optControlVariateCoeff P θHat XHat) := by
  rw [variance_controlVariate_eq hθ hX (optControlVariateCoeff P θHat XHat),
    covMatrixOfRV_mulVec_optControlVariateCoeff hθ hX,
    dotProduct_comm (optControlVariateCoeff P θHat XHat)]
  ring

end ControlVariateOptimality

/-! ### 3. i.i.d. Second-Moment Outer Expectation Lemmas -/

section IIDSecondMoments

/-- Second-moment outer expectation identity for an i.i.d. family `Y : Fin n → ΩY → ℝ` in `ℒ²`:
`E[Y_i Y_j] = (if i = j then Var(Y_0) else 0) + E[Y_0]^2`. -/
theorem integral_mul_iid_eq {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY] {PY : Measure ΩY}
    [IsProbabilityMeasure PY] {Y : Fin n → ΩY → ℝ} (hn : 0 < n) (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y PY) (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem : MemLp (Y ⟨0, hn⟩) 2 PY) (i j : Fin n) :
    ∫ ωY, Y i ωY * Y j ωY ∂PY =
      (if i = j then variance (Y ⟨0, hn⟩) PY else 0) + (∫ ωY, Y ⟨0, hn⟩ ωY ∂PY) ^ 2 := by
  by_cases hij : i = j
  · subst hij
    have hsq : ∫ ωY, Y i ωY * Y i ωY ∂PY = ∫ ωY, (Y ⟨0, hn⟩ ωY) ^ 2 ∂PY := by
      simpa only [sq] using (hident i).sq.integral_eq
    have hvar : variance (Y ⟨0, hn⟩) PY =
        (∫ ωY, (Y ⟨0, hn⟩ ωY) ^ 2 ∂PY) - (∫ ωY, Y ⟨0, hn⟩ ωY ∂PY) ^ 2 :=
      variance_eq_sub hmem
    simp only [↓reduceIte, hsq, hvar]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, zero_add,
      (hindep.indepFun hij).integral_fun_mul_eq_mul_integral (hmeas i).aestronglyMeasurable
        (hmeas j).aestronglyMeasurable,
      (hident i).integral_eq, (hident j).integral_eq, sq]

/-- First-coordinate second-moment outer expectation identity for an i.i.d. pair family
`Y : Fin n → ΩY → ℝ × ℝ`. -/
theorem integral_fst_mul_fst_iid_pair_eq {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y PY)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ω ↦ (Y ⟨0, hn⟩ ω).1) 2 PY) (i j : Fin n) :
    ∫ ωY, (Y i ωY).1 * (Y j ωY).1 ∂PY =
      (if i = j then variance (fun ω ↦ (Y ⟨0, hn⟩ ω).1) PY else 0) +
        (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY) ^ 2 := by
  exact integral_mul_iid_eq (Y := fun k ω ↦ (Y k ω).1) hn
    (fun k ↦ measurable_fst.comp (hmeas k))
    (hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
    (fun k ↦ (hident k).comp measurable_fst) hmem1 i j

/-- Second-coordinate second-moment outer expectation identity for an i.i.d. pair family
`Y : Fin n → ΩY → ℝ × ℝ`. -/
theorem integral_snd_mul_snd_iid_pair_eq {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y PY)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem2 : MemLp (fun ω ↦ (Y ⟨0, hn⟩ ω).2) 2 PY) (i j : Fin n) :
    ∫ ωY, (Y i ωY).2 * (Y j ωY).2 ∂PY =
      (if i = j then variance (fun ω ↦ (Y ⟨0, hn⟩ ω).2) PY else 0) +
        (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY) ^ 2 := by
  exact integral_mul_iid_eq (Y := fun k ω ↦ (Y k ω).2) hn
    (fun k ↦ measurable_snd.comp (hmeas k))
    (hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
    (fun k ↦ (hident k).comp measurable_snd) hmem2 i j

/-- Cross-coordinate second-moment outer expectation identity for an i.i.d. pair family
`Y : Fin n → ΩY → ℝ × ℝ`:
`E[Y_{i,1} Y_{j,2}] = (if i = j then Cov(Y_{0,1}, Y_{0,2}) else 0) + E[Y_{0,1}] E[Y_{0,2}]`. -/
theorem integral_fst_mul_snd_iid_pair_eq {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y PY)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ω ↦ (Y ⟨0, hn⟩ ω).1) 2 PY)
    (hmem2 : MemLp (fun ω ↦ (Y ⟨0, hn⟩ ω).2) 2 PY) (i j : Fin n) :
    ∫ ωY, (Y i ωY).1 * (Y j ωY).2 ∂PY =
      (if i = j then covariance (fun ω ↦ (Y ⟨0, hn⟩ ω).1) (fun ω ↦ (Y ⟨0, hn⟩ ω).2) PY else 0) +
        (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY) * (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY) := by
  by_cases hij : i = j
  · subst hij
    have hprod : ∫ ωY, (Y i ωY).1 * (Y i ωY).2 ∂PY =
        ∫ ωY, (Y ⟨0, hn⟩ ωY).1 * (Y ⟨0, hn⟩ ωY).2 ∂PY :=
      ((hident i).comp (measurable_fst.mul measurable_snd)).integral_eq
    have hcov : covariance (fun ω ↦ (Y ⟨0, hn⟩ ω).1) (fun ω ↦ (Y ⟨0, hn⟩ ω).2) PY =
        (∫ ωY, (Y ⟨0, hn⟩ ωY).1 * (Y ⟨0, hn⟩ ωY).2 ∂PY) -
          (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY) * (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY) :=
      covariance_eq_sub hmem1 hmem2
    simp only [↓reduceIte, hprod, hcov]
    ring
  · have hindep12 : IndepFun (fun ω ↦ (Y i ω).1) (fun ω ↦ (Y j ω).2) PY :=
      (hindep.indepFun hij).comp measurable_fst measurable_snd
    have hi1 : ∫ ωY, (Y i ωY).1 ∂PY = ∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY :=
      ((hident i).comp measurable_fst).integral_eq
    have hj2 : ∫ ωY, (Y j ωY).2 ∂PY = ∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY :=
      ((hident j).comp measurable_snd).integral_eq
    rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, zero_add,
      hindep12.integral_fun_mul_eq_mul_integral (measurable_fst.comp (hmeas i)).aestronglyMeasurable
        (measurable_snd.comp (hmeas j)).aestronglyMeasurable,
      hi1, hj2]

/-- Combined second-moment outer expectation identities (both marginal and cross-coordinate) for an
i.i.d. pair family `Y : Fin n → ΩY → ℝ × ℝ` with square-integrable coordinates. -/
theorem integral_mul_iid_pair_eq {ΩY : Type*} {n : ℕ} [MeasurableSpace ΩY] {PY : Measure ΩY}
    [IsProbabilityMeasure PY] {Y : Fin n → ΩY → ℝ × ℝ} (hn : 0 < n)
    (hmeas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y PY)
    (hident : ∀ i, IdentDistrib (Y i) (Y ⟨0, hn⟩) PY PY)
    (hmem1 : MemLp (fun ω ↦ (Y ⟨0, hn⟩ ω).1) 2 PY)
    (hmem2 : MemLp (fun ω ↦ (Y ⟨0, hn⟩ ω).2) 2 PY) (i j : Fin n) :
    (∫ ωY, (Y i ωY).1 * (Y j ωY).1 ∂PY =
      (if i = j then variance (fun ω ↦ (Y ⟨0, hn⟩ ω).1) PY else 0) +
        (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY) ^ 2) ∧
    (∫ ωY, (Y i ωY).2 * (Y j ωY).2 ∂PY =
      (if i = j then variance (fun ω ↦ (Y ⟨0, hn⟩ ω).2) PY else 0) +
        (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY) ^ 2) ∧
    (∫ ωY, (Y i ωY).1 * (Y j ωY).2 ∂PY =
      (if i = j then covariance (fun ω ↦ (Y ⟨0, hn⟩ ω).1) (fun ω ↦ (Y ⟨0, hn⟩ ω).2) PY else 0) +
        (∫ ωY, (Y ⟨0, hn⟩ ωY).1 ∂PY) * (∫ ωY, (Y ⟨0, hn⟩ ωY).2 ∂PY)) := by
  exact ⟨integral_fst_mul_fst_iid_pair_eq hn hmeas hindep hident hmem1 i j,
    integral_snd_mul_snd_iid_pair_eq hn hmeas hindep hident hmem2 i j,
    integral_fst_mul_snd_iid_pair_eq hn hmeas hindep hident hmem1 hmem2 i j⟩

end IIDSecondMoments

end Papers.arxiv_2608_15333
