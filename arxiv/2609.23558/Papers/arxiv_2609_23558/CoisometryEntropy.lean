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
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# A Weighted Entropy Inequality for Separated Coisometries

This module formalizes the weighted conditional-entropy bound for operator-norm separated families
of real coisometries $U_1, \ldots, U_m \in \mathbb{R}^{r \times n}$ satisfying $U_i U_i^T = I_r$
and $\|U_i - U_j\|_{\mathrm{op}} \ge \delta$ ($i \ne j$), proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_23558.IsSeparatedCoisometryFamily`: operator-norm separated coisometry
  family predicate.
- `Papers.arxiv_2609_23558.coisometryCondCov`, `Papers.arxiv_2609_23558.coisometryOpWeight`:
  conditional difference covariance $\Lambda_i$ and operator energy weight $\lambda_i$.
- `Papers.arxiv_2609_23558.weightedEntropyPotential`: posterior weighted entropy potential
  $\phi(\nu) = \sum_i \nu_i \lambda_i \log(1 / \nu_i)$.
- `Papers.arxiv_2609_23558.sourcewise_klDiv_ge`,
  `Papers.arxiv_2609_23558.toReal_sourcewise_klDiv_ge`: sourcewise Gaussian relative-entropy
  lower bound for mixtures of unit-norm shifted standard Gaussians.
- `Papers.arxiv_2609_23558.coisometry_condEntropy_le`,
  `Papers.arxiv_2609_23558.coisometry_condEntropyReal_le`,
  `Papers.arxiv_2609_23558.coisometry_stationary_condEntropy_le`,
  `Papers.arxiv_2609_23558.coisometry_stationary_matrix_entropy_le`: weighted and stationary
  conditional-entropy inequalities for separated coisometries.

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`,
  `\label{sec:information}`:
  - `\label{eq:coisometries}`, `\label{eq:lambda}`: `IsSeparatedCoisometryFamily`,
    `coisometryCondCov`, `coisometryOpWeight`.
  - `\label{eq:weighted-drop}`, `\label{eq:sourcewise-kl}`:
    `weightedEntropyPotential`, `weightedEntropyPotential_sub_discrete`,
    `weightedEntropyPotential_sub_density`, `sourcewise_klDiv_ge`, `toReal_sourcewise_klDiv_ge`.
  - `\label{thm:entropy}`,
    `\label{eq:stationary-entropy}`: `coisometry_condEntropy_le`,
    `coisometry_condEntropyReal_le`, `coisometry_stationary_condEntropy_le`,
    `coisometry_stationary_matrix_entropy_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

/-! ### 1. Separated Coisometries and Conditional Operator Energy -/

/-- A family $U : \mathrm{Fin}\,m \to \mathbb{R}^{r \times n}$ is a $\delta$-separated coisometry
family if $U_i U_i^T = I_r$ for all $i$ and $\|U_i - U_j\|_{\mathrm{op}} \ge \delta$ for $i \ne j$.
-/
def IsSeparatedCoisometryFamily (δ : ℝ) {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) : Prop :=
  (∀ i, U i * (U i)ᵀ = 1) ∧ (∀ i j, i ≠ j → δ ≤ ‖U i - U j‖)

/-- Definitional expansion of `IsSeparatedCoisometryFamily`. -/
theorem isSeparatedCoisometryFamily_def (δ : ℝ) {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) :
    IsSeparatedCoisometryFamily δ U =
      ((∀ i, U i * (U i)ᵀ = 1) ∧ (∀ i j, i ≠ j → δ ≤ ‖U i - U j‖)) := rfl

@[simp, grind =]
theorem isSeparatedCoisometryFamily_iff {δ : ℝ} {r n m : ℕ}
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} :
    IsSeparatedCoisometryFamily δ U ↔
      (∀ i, U i * (U i)ᵀ = 1) ∧ (∀ i j, i ≠ j → δ ≤ ‖U i - U j‖) := Iff.rfl

/-- For a real coisometry $U \in \mathbb{R}^{r \times n}$ satisfying $U U^T = I_r$, $U^T$ is an
isometry on $\mathbb{R}^r$: $\|U^T x\|_2 = \|x\|_2$ for every $x$. -/
theorem norm_transpose_toEuclideanLin_of_coisometry {r n : ℕ}
    {U : Matrix (Fin r) (Fin n) ℝ} (hU : U * Uᵀ = 1) (x : EuclideanSpace ℝ (Fin r)) :
    ‖Uᵀ.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin Uᵀ (1 : Matrix (Fin n) (Fin n) ℝ) x
  have htr : Uᵀᴴ = U := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial Uᵀ, Matrix.transpose_transpose]
  have hone : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
    intro v; ext k; simp
  have hone_r : ∀ v : EuclideanSpace ℝ (Fin r),
      (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin v = v := by
    intro v; ext k; simp
  rw [hone, htr, Matrix.mul_one, hU, hone_r] at hquad
  exact hquad

/-- If $U U^T = I_r$ and $\|x\|_2 = 1$, then $\|U^T x\|_2 = 1$. -/
private lemma norm_transpose_toEuclideanLin_eq_one_of_coisometry {r n : ℕ}
    {U : Matrix (Fin r) (Fin n) ℝ} (hU : U * Uᵀ = 1) {x : EuclideanSpace ℝ (Fin r)}
    (hx : ‖x‖ = 1) : ‖Uᵀ.toEuclideanLin x‖ = 1 := by
  rw [norm_transpose_toEuclideanLin_of_coisometry hU, hx]

/-- Every real coisometry $U \in \mathbb{R}^{r \times n}$ ($U U^T = I_r$) has Euclidean operator
norm at most $1$. -/
theorem norm_le_one_of_coisometry {r n : ℕ} {U : Matrix (Fin r) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) : ‖U‖ ≤ 1 := by
  have htr : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have htr2 : Uᵀᴴ = U := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial Uᵀ, Matrix.transpose_transpose]
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    calc ‖U‖ * ‖U‖ = ‖Uᵀ‖ * ‖Uᵀ‖ := by rw [← htr, Matrix.l2_opNorm_conjTranspose]
      _ = ‖Uᵀᴴ * Uᵀ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Uᵀ).symm
      _ = ‖U * Uᵀ‖ := by rw [htr2]
      _ = ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ := by rw [hU]
      _ ≤ 1 := Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- If $1 \le r$ and $U \in \mathbb{R}^{r \times n}$ satisfies $U U^T = I_r$, then $\|U\| = 1$. -/
theorem norm_eq_one_of_coisometry {r n : ℕ} (hr : 1 ≤ r) {U : Matrix (Fin r) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) : ‖U‖ = 1 := by
  refine le_antisymm (norm_le_one_of_coisometry hU) ?_
  let i₀ : Fin r := ⟨0, by omega⟩
  let e : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hUe : ‖Uᵀ.toEuclideanLin e‖ = 1 :=
    norm_transpose_toEuclideanLin_eq_one_of_coisometry hU he
  have hle : ‖Uᵀ.toEuclideanLin e‖ ≤ ‖Uᵀ‖ * ‖e‖ := Uᵀ.l2_opNorm_mulVec e
  have htr : ‖Uᵀ‖ = ‖U‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial U, Matrix.l2_opNorm_conjTranspose]
  rw [hUe, he, mul_one, htr] at hle
  exact hle

/-- For $U \in \mathbb{R}^{r \times n}$ with $U U^T = I_r$, the squared Frobenius norm equals $r$.
-/
theorem matrixFrobNorm_sq_of_coisometry {r n : ℕ} {U : Matrix (Fin r) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) : Matrix.matrixFrobNorm U ^ 2 = (r : ℝ) := by
  have htr : Uᵀᴴ = U := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial Uᵀ, Matrix.transpose_transpose]
  calc Matrix.matrixFrobNorm U ^ 2
      = Matrix.matrixFrobNorm Uᵀ ^ 2 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial U, Matrix.matrixFrobNorm_conjTranspose]
    _ = RCLike.re (Uᵀᴴ * Uᵀ).trace := Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul Uᵀ
    _ = ((1 : Matrix (Fin r) (Fin r) ℝ)).trace := by rw [htr, hU, RCLike.re_to_real]
    _ = (r : ℝ) := by simp

/-- Conditional difference covariance $\Lambda_i = \frac{1}{2} \mathbb{E}[(U_i - U_J)(U_i - U_J)^T
\mid I = i]$ associated to a joint measure $\rho$ on $\mathrm{Fin}\,m \times \mathrm{Fin}\,m$,
defined as $0$ when $\rho_{\mathrm{fst}}\{i\} = 0$. -/
def coisometryCondCov {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ρ : Measure (Fin m × Fin m)) (i : Fin m) : Matrix (Fin r) (Fin r) ℝ :=
  if ρ.fst.real {i} = 0 then 0
  else (1 / 2 : ℝ) • ∑ j : Fin m, (ρ.real {(i, j)} / ρ.fst.real {i}) •
    ((U i - U j) * (U i - U j)ᵀ)

/-- Definitional expansion of `coisometryCondCov`. -/
theorem coisometryCondCov_def {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ρ : Measure (Fin m × Fin m)) (i : Fin m) :
    coisometryCondCov U ρ i =
      if ρ.fst.real {i} = 0 then 0
      else (1 / 2 : ℝ) • ∑ j : Fin m, (ρ.real {(i, j)} / ρ.fst.real {i}) •
        ((U i - U j) * (U i - U j)ᵀ) := rfl

/-- Conditional operator weight $\lambda_i = \|\Lambda_i\|_{\mathrm{op}}$. -/
def coisometryOpWeight {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ρ : Measure (Fin m × Fin m)) (i : Fin m) : ℝ :=
  ‖coisometryCondCov U ρ i‖

/-- Definitional expansion of `coisometryOpWeight`. -/
theorem coisometryOpWeight_def {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ρ : Measure (Fin m × Fin m)) (i : Fin m) :
    coisometryOpWeight U ρ i = ‖coisometryCondCov U ρ i‖ := rfl

/-- The operator weight `coisometryOpWeight U ρ i` is nonnegative. -/
theorem coisometryOpWeight_nonneg {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ρ : Measure (Fin m × Fin m)) (i : Fin m) :
    0 ≤ coisometryOpWeight U ρ i :=
  norm_nonneg _

private lemma fst_real_singleton_eq_sum_fin {m : ℕ} (ρ : Measure (Fin m × Fin m))
    [IsFiniteMeasure ρ] (i : Fin m) :
    ρ.fst.real {i} = ∑ j : Fin m, ρ.real {(i, j)} := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton i)]
  have hpre : Prod.fst ⁻¹' ({i} : Set (Fin m)) =
      ((({i} : Finset (Fin m)) ×ˢ Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)) := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [hpre, ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

private lemma snd_real_singleton_eq_sum_fin {m : ℕ} (ρ : Measure (Fin m × Fin m))
    [IsFiniteMeasure ρ] (j : Fin m) :
    ρ.snd.real {j} = ∑ i : Fin m, ρ.real {(i, j)} := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton j)]
  have hpre : Prod.snd ⁻¹' ({j} : Set (Fin m)) =
      ((Finset.univ ×ˢ ({j} : Finset (Fin m)) : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)) := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [hpre, ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

/-- Exact marginal scaling identity: $\mu_i \lambda_i = \|\frac{1}{2} \sum_j \rho_{i j}
(U_i - U_j)(U_i - U_j)^T\|_{\mathrm{op}}$, valid whether $\mu_i = 0$ or $\mu_i > 0$. -/
theorem fst_real_mul_coisometryOpWeight {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ρ : Measure (Fin m × Fin m)) [IsFiniteMeasure ρ] (i : Fin m) :
    ρ.fst.real {i} * coisometryOpWeight U ρ i =
      ‖(1 / 2 : ℝ) • ∑ j : Fin m, ρ.real {(i, j)} • ((U i - U j) * (U i - U j)ᵀ)‖ := by
  rw [coisometryOpWeight_def, coisometryCondCov_def]
  split_ifs with h0
  · have hall : ∀ j : Fin m, ρ.real {(i, j)} = 0 := by
      have hsum : ∑ j : Fin m, ρ.real {(i, j)} = 0 := by
        rw [← fst_real_singleton_eq_sum_fin ρ i, h0]
      exact fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hsum j
        (Finset.mem_univ j)
    simp [h0, hall]
  · have hpos : 0 < ρ.fst.real {i} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    calc ρ.fst.real {i} *
            ‖(1 / 2 : ℝ) • ∑ j : Fin m, (ρ.real {(i, j)} / ρ.fst.real {i}) •
              ((U i - U j) * (U i - U j)ᵀ)‖
        = ‖ρ.fst.real {i} • ((1 / 2 : ℝ) • ∑ j : Fin m, (ρ.real {(i, j)} / ρ.fst.real {i}) •
            ((U i - U j) * (U i - U j)ᵀ))‖ := by
          rw [norm_smul (ρ.fst.real {i}), Real.norm_of_nonneg hpos.le]
      _ = ‖(1 / 2 : ℝ) • ∑ j : Fin m, ρ.real {(i, j)} • ((U i - U j) * (U i - U j)ᵀ)‖ := by
          congr 1
          rw [smul_comm, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ h0]

/-- For coisometries $U_k U_k^T = I_r$ and a finite measure $\rho$, the conditional operator weight
satisfies $\lambda_i \le 2$. -/
theorem coisometryOpWeight_le_two {r n m : ℕ} {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
    (hU : ∀ k, U k * (U k)ᵀ = 1) (ρ : Measure (Fin m × Fin m)) [IsFiniteMeasure ρ] (i : Fin m) :
    coisometryOpWeight U ρ i ≤ 2 := by
  rw [coisometryOpWeight_def, coisometryCondCov_def]
  split_ifs with h0
  · simp
  · have hpos : 0 < ρ.fst.real {i} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hdiff : ∀ j, ‖(U i - U j) * (U i - U j)ᵀ‖ ≤ 4 := fun j ↦ by
      have hUi : ‖U i‖ ≤ 1 := norm_le_one_of_coisometry (hU i)
      have hUj : ‖U j‖ ≤ 1 := norm_le_one_of_coisometry (hU j)
      have hsub : ‖U i - U j‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have htr : ‖(U i - U j)ᵀ‖ = ‖U i - U j‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial (U i - U j),
          Matrix.l2_opNorm_conjTranspose]
      calc ‖(U i - U j) * (U i - U j)ᵀ‖
          ≤ ‖U i - U j‖ * ‖(U i - U j)ᵀ‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖U i - U j‖ * ‖U i - U j‖ := by rw [htr]
        _ ≤ 2 * 2 := mul_le_mul hsub hsub (norm_nonneg _) (by positivity)
        _ = 4 := by norm_num
    calc ‖(1 / 2 : ℝ) • ∑ j : Fin m, (ρ.real {(i, j)} / ρ.fst.real {i}) •
            ((U i - U j) * (U i - U j)ᵀ)‖
        = (1 / 2 : ℝ) * ‖∑ j : Fin m, (ρ.real {(i, j)} / ρ.fst.real {i}) •
            ((U i - U j) * (U i - U j)ᵀ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * ∑ j : Fin m, ‖(ρ.real {(i, j)} / ρ.fst.real {i}) •
            ((U i - U j) * (U i - U j)ᵀ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * ∑ j : Fin m, (ρ.real {(i, j)} / ρ.fst.real {i}) * 4 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg measureReal_nonneg hpos.le)]
          exact mul_le_mul_of_nonneg_left (hdiff j) (div_nonneg measureReal_nonneg hpos.le)
      _ = 2 := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← fst_real_singleton_eq_sum_fin ρ i,
            div_self h0]
          norm_num

/-! ### 2. Bayesian Weighted Potential Identity and Sourcewise Gaussian KL Bound -/

/-- Weighted posterior entropy potential $\phi(\nu) = \sum_i \nu_i \lambda_i \log(1 / \nu_i)$. -/
def weightedEntropyPotential {m : ℕ} (lam ν : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ν i * lam i * Real.log (1 / ν i)

/-- Definitional expansion of `weightedEntropyPotential`. -/
theorem weightedEntropyPotential_def {m : ℕ} (lam ν : Fin m → ℝ) :
    weightedEntropyPotential lam ν = ∑ i : Fin m, ν i * lam i * Real.log (1 / ν i) := rfl

/-- When $0 \le \lambda_i$ and $\nu_i \in [0, 1]$, the weighted entropy potential is nonnegative. -/
theorem weightedEntropyPotential_nonneg {m : ℕ} {lam ν : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hν0 : ∀ i, 0 ≤ ν i) (hν1 : ∀ i, ν i ≤ 1) :
    0 ≤ weightedEntropyPotential lam ν := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases (hν0 i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact mul_nonneg (mul_nonneg hpos.le (hlam i))
      (Real.log_nonneg (one_le_div hpos |>.mpr (hν1 i)))

/-- Bayesian posterior update under discrete likelihoods $L(i, s) \ge 0$. -/
def discreteBayesUpdate {m : ℕ} {α : Type*} (ν : Fin m → ℝ) (L : Fin m → α → ℝ)
    (s : α) : Fin m → ℝ :=
  let Z := ∑ i : Fin m, ν i * L i s
  if Z = 0 then ν else fun i ↦ (ν i * L i s) / Z

/-- **Discrete Bayesian weighted potential identity**: for a probability vector $\nu$, nonnegative
weights $\lambda_i$, and discrete observation channels $L(i, \cdot)$ on a finite alphabet $\alpha$,
$\phi(\nu) - \sum_s Z(s) \phi(\nu_{\mathrm{new}}(s)) = \sum_i \nu_i \lambda_i \sum_s L(i, s)
\log(L(i, s) / Z(s)) \ge 0$. -/
theorem weightedEntropyPotential_sub_discrete {m : ℕ} {α : Type*} [Fintype α]
    {lam ν : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hν0 : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    {L : Fin m → α → ℝ} (hL0 : ∀ i s, 0 ≤ L i s) (hL1 : ∀ i, ∑ s : α, L i s = 1) :
    weightedEntropyPotential lam ν -
        ∑ s : α, (∑ i : Fin m, ν i * L i s) *
          weightedEntropyPotential lam (discreteBayesUpdate ν L s) =
      ∑ i : Fin m, ν i * lam i *
        (∑ s : α, L i s * Real.log (L i s / ∑ i' : Fin m, ν i' * L i' s)) ∧
    0 ≤ weightedEntropyPotential lam ν -
        ∑ s : α, (∑ i : Fin m, ν i * L i s) *
          weightedEntropyPotential lam (discreteBayesUpdate ν L s) := by
  set Z : α → ℝ := fun s ↦ ∑ i' : Fin m, ν i' * L i' s
  have hZ0 : ∀ s, 0 ≤ Z s := fun s ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν0 i) (hL0 i s)
  have hZ_zero : ∀ i s, Z s = 0 → ν i * L i s = 0 := fun i s hZs ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hν0 j) (hL0 j s)).mp hZs i
      (Finset.mem_univ i)
  have hid : weightedEntropyPotential lam ν -
      ∑ s : α, Z s * weightedEntropyPotential lam (discreteBayesUpdate ν L s) =
      ∑ i : Fin m, ν i * lam i * ∑ s : α, L i s * Real.log (L i s / Z s) := by
    have hterm : ∀ s, Z s * weightedEntropyPotential lam (discreteBayesUpdate ν L s) =
        ∑ i : Fin m, ν i * L i s * lam i * Real.log (Z s / (ν i * L i s)) := fun s ↦ by
      by_cases hZs : Z s = 0
      · simp [hZs, hZ_zero _ s hZs]
      · rw [weightedEntropyPotential_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show discreteBayesUpdate ν L s i = (ν i * L i s) / Z s by
          simp [discreteBayesUpdate, Z, hZs], one_div_div]; field_simp [hZs]
    simp_rw [hterm]; rw [Finset.sum_comm, weightedEntropyPotential_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hν0 i).eq_or_lt with hνi0 | hνipos
    · simp [← hνi0]
    · rw [show ν i * lam i * Real.log (1 / ν i) =
          ∑ s : α, ν i * L i s * lam i * Real.log (1 / ν i) by
        calc ν i * lam i * Real.log (1 / ν i) = ν i * (∑ s : α, L i s) * lam i * Real.log (1 / ν i)
              := by rw [hL1 i, mul_one]
          _ = ∑ s : α, ν i * L i s * lam i * Real.log (1 / ν i) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul],
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases (hL0 i s).eq_or_lt with hLis0 | hLis_pos
      · simp [← hLis0]
      · have hZs_pos : 0 < Z s := lt_of_lt_of_le (mul_pos hνipos hLis_pos)
          (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν0 j) (hL0 j s)) (Finset.mem_univ i))
        have hlog : Real.log (1 / ν i) - Real.log (Z s / (ν i * L i s)) =
            Real.log (L i s / Z s) := by
          rw [Real.log_div one_ne_zero hνipos.ne', Real.log_one, zero_sub,
            Real.log_div hZs_pos.ne' (mul_pos hνipos hLis_pos).ne',
            Real.log_mul hνipos.ne' hLis_pos.ne', Real.log_div hLis_pos.ne' hZs_pos.ne']; ring
        rw [show ν i * L i s * lam i * Real.log (1 / ν i) -
            ν i * L i s * lam i * Real.log (Z s / (ν i * L i s)) =
          ν i * L i s * lam i * (Real.log (1 / ν i) - Real.log (Z s / (ν i * L i s))) by ring,
          hlog]; ring
  refine ⟨hid, hid ▸ Finset.sum_nonneg fun i _ ↦ ?_⟩
  rcases (hν0 i).eq_or_lt with hνi0 | hνipos
  · simp [← hνi0]
  · refine mul_nonneg (mul_nonneg hνipos.le (hlam i)) ?_
    have hsumZ : ∑ s : α, Z s = 1 := by
      simp_rw [Z]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hL1, mul_one, hν1]
    classical
    let S := Finset.univ.filter (fun s : α ↦ 0 < L i s)
    have hS_sum : ∑ s ∈ S, L i s = 1 := by
      rw [← hL1 i, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ 0 < L i s)]
      linarith [Finset.sum_eq_zero (s := Finset.univ.filter fun s ↦ ¬ 0 < L i s) fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
        exact le_antisymm hs (hL0 i s)]
    have hS_nonempty : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hS_sum
      norm_num at hS_sum
    rw [show ∑ s : α, L i s * Real.log (L i s / Z s) =
        ∑ s ∈ S, L i s * Real.log (L i s / Z s) by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ 0 < L i s)]
      linarith [Finset.sum_eq_zero (s := Finset.univ.filter fun s ↦ ¬ 0 < L i s)
        (f := fun s ↦ L i s * Real.log (L i s / Z s)) fun s hs ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
          rw [le_antisymm hs (hL0 i s), zero_mul]]]
    have hZ_pos_S : ∀ s ∈ S, 0 < Z s := fun s hs ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact lt_of_lt_of_le (mul_pos hνipos hs)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν0 j) (hL0 j s)) (Finset.mem_univ i))
    have hls := InformationTheory.sum_mul_log_div_le hS_nonempty (fun s _ ↦ hL0 i s) hZ_pos_S
    rw [hS_sum, one_mul] at hls
    exact le_trans (Real.log_nonneg ((one_le_div (Finset.sum_pos hZ_pos_S hS_nonempty)).mpr
      (hsumZ ▸ Finset.sum_le_univ_sum_of_nonneg hZ0))) hls

/-- Bayesian posterior update under strictly positive continuous densities $g_i(y) > 0$. -/
def densityBayesUpdate {m : ℕ} {E : Type*} (ν : Fin m → ℝ) (g : Fin m → E → ℝ)
    (y : E) : Fin m → ℝ :=
  let gν := ∑ i : Fin m, ν i * g i y
  if gν = 0 then ν else fun i ↦ (ν i * g i y) / gν

/-- **Continuous-density Bayesian weighted potential identity**: for a probability vector $\nu$,
weights $\lambda_i$, and positive probability densities $g_i$ on a measure space $(E, \mu)$,
$\phi(\nu) - \int \phi(\nu_{\mathrm{new}}(y)) g_\nu(y) \, d\mu(y) =
\sum_i \nu_i \lambda_i D(R_i \Vert R)$. -/
theorem weightedEntropyPotential_sub_density {m : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] {lam ν : Fin m → ℝ}
    (hν0 : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    {g : Fin m → E → ℝ} (hg_meas : ∀ i, Measurable (g i)) (hg_pos : ∀ i y, 0 < g i y)
    (hg_int : ∀ i, Integrable (g i) μ) (hg_mass : ∀ i, ∫ y, g i y ∂μ = 1) :
    weightedEntropyPotential lam ν -
        ∫ y, weightedEntropyPotential lam (densityBayesUpdate ν g y) *
          (∑ j : Fin m, ν j * g j y) ∂μ =
      ∑ i : Fin m, ν i * lam i *
        (klDiv (μ.withDensity fun y ↦ ENNReal.ofReal (g i y))
          (μ.withDensity fun y ↦ ENNReal.ofReal (∑ j : Fin m, ν j * g j y))).toReal := by
  set gν : E → ℝ := fun y ↦ ∑ j : Fin m, ν j * g j y
  have hgν_pos : ∀ y, 0 < gν y := fun y ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < ν i₀ := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ le_antisymm (hall i) (hν0 i)]
    exact lt_of_lt_of_le (mul_pos hi₀ (hg_pos i₀ y))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν0 j) (hg_pos j y).le) (Finset.mem_univ i₀))
  have hgν_int : Integrable gν μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hg_int j).const_mul (ν j)
  have hgν_meas : Measurable gν :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hg_meas j)
  have hterm_int : ∀ i : Fin m, Integrable (fun y ↦
      densityBayesUpdate ν g y i * lam i * Real.log (1 / densityBayesUpdate ν g y i) * gν y) μ := by
    intro i
    have hupd_pt : ∀ y, densityBayesUpdate ν g y i = (ν i * g i y) / gν y := fun y ↦ by
      simp [densityBayesUpdate, gν, (hgν_pos y).ne']
    have hmeas : Measurable (fun y ↦
        densityBayesUpdate ν g y i * lam i *
          Real.log (1 / densityBayesUpdate ν g y i) * gν y) := by simp_rw [hupd_pt]; fun_prop
    refine (hgν_int.const_mul |lam i|).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hgνy := hgν_pos y
    rw [hupd_pt y]
    set p := (ν i * g i y) / gν y
    have hp0 : 0 ≤ p := div_nonneg (mul_nonneg (hν0 i) (hg_pos i y).le) hgνy.le
    have hp1 : p ≤ 1 := (div_le_one hgνy).mpr <|
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν0 j) (hg_pos j y).le) (Finset.mem_univ i)
    have hplog : |p * Real.log (1 / p)| ≤ 1 := by
      rcases hp0.eq_or_lt with hp_eq | hp_pos
      · simp [← hp_eq]
      · rw [abs_of_nonneg (mul_nonneg hp_pos.le (Real.log_nonneg ((one_le_div hp_pos).mpr hp1))),
          one_div, Real.log_inv]
        linarith [Real.self_sub_one_le_mul_log hp_pos.le]
    have heq_abs : ‖p * lam i * Real.log (1 / p) * gν y‖ =
        |lam i| * |p * Real.log (1 / p)| * gν y := by
      rw [show p * lam i * Real.log (1 / p) * gν y = lam i * (p * Real.log (1 / p)) * gν y by ring,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hgνy]
    calc ‖p * lam i * Real.log (1 / p) * gν y‖
        = |lam i| * |p * Real.log (1 / p)| * gν y := heq_abs
      _ ≤ |lam i| * 1 * gν y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hplog (abs_nonneg _)) hgνy.le
      _ = |lam i| * gν y := by ring
  have hsum_int : ∫ y, weightedEntropyPotential lam (densityBayesUpdate ν g y) * gν y ∂μ =
      ∑ i : Fin m, ∫ y, densityBayesUpdate ν g y i * lam i *
        Real.log (1 / densityBayesUpdate ν g y i) * gν y ∂μ := by
    simp_rw [weightedEntropyPotential_def, Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun i _ ↦ hterm_int i
  rw [hsum_int, weightedEntropyPotential_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hν0 i).eq_or_lt with hνi0 | hνi_pos
  · have hupd0 : ∀ y, densityBayesUpdate ν g y i = 0 := fun y ↦ by
      simp [densityBayesUpdate, gν, (hgν_pos y).ne', ← hνi0]
    simp [← hνi0, hupd0]
  · set R_i := μ.withDensity fun y ↦ ENNReal.ofReal (g i y)
    set R := μ.withDensity fun y ↦ ENNReal.ofReal (gν y)
    have hRi_prob : IsProbabilityMeasure R_i := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hg_int i) (ae_of_all _ fun y ↦ (hg_pos i y).le),
        hg_mass i, ENNReal.ofReal_one]⟩
    have hR_prob : IsProbabilityMeasure R := ⟨by
      have hmassR : ∫ y, gν y ∂μ = 1 := by
        simp_rw [gν]; rw [integral_finsetSum Finset.univ fun j _ ↦ (hg_int j).const_mul (ν j)]
        simp_rw [integral_const_mul, hg_mass, mul_one, hν1]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgν_int (ae_of_all _ fun y ↦ (hgν_pos y).le),
        hmassR, ENNReal.ofReal_one]⟩
    have hac_R_μ : R ≪ μ := withDensity_absolutelyContinuous _ _
    have hac_μ_R : μ ≪ R := absolutelyContinuous_withDensity_ofReal hgν_meas.aemeasurable
      (ae_of_all _ hgν_pos)
    have hac_Ri_R : R_i ≪ R := (withDensity_absolutelyContinuous _ _).trans hac_μ_R
    have hllr_ae_μ : llr R_i R =ᵐ[μ] fun y ↦ Real.log (g i y / gν y) := by
      have hdiv : R_i.rnDeriv R =ᵐ[μ] fun y ↦ R_i.rnDeriv μ y / R.rnDeriv μ y :=
        hac_μ_R.ae_le (Measure.rnDeriv_eq_div (withDensity_absolutelyContinuous _ _) hac_R_μ)
      filter_upwards [hdiv, Measure.rnDeriv_withDensity μ (hg_meas i).ennreal_ofReal,
        Measure.rnDeriv_withDensity μ hgν_meas.ennreal_ofReal] with y hy h1 h2
      rw [llr, hy, h1, h2, ENNReal.toReal_div, ENNReal.toReal_ofReal (hg_pos i y).le,
        ENNReal.toReal_ofReal (hgν_pos y).le]
    have hkl_eq : (klDiv R_i R).toReal = ∫ y, g i y * Real.log (g i y / gν y) ∂μ := by
      rw [toReal_klDiv_of_measure_eq hac_Ri_R (by rw [measure_univ, measure_univ]),
        integral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le hllr_ae_μ),
        integral_withDensity_eq_integral_toReal_smul (hg_meas i).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hg_pos i y).le, smul_eq_mul]
    rw [hkl_eq]
    have hpt : ∀ y, ν i * g i y * lam i * Real.log (1 / ν i) -
        densityBayesUpdate ν g y i * lam i *
          Real.log (1 / densityBayesUpdate ν g y i) * gν y =
        ν i * lam i * (g i y * Real.log (g i y / gν y)) := fun y ↦ by
      have hgνy := hgν_pos y; have hgiy := hg_pos i y
      rw [show densityBayesUpdate ν g y i = (ν i * g i y) / gν y by
          simp [densityBayesUpdate, gν, hgνy.ne'], one_div_div,
        show (ν i * g i y) / gν y * lam i * Real.log (gν y / (ν i * g i y)) * gν y =
          ν i * g i y * lam i * Real.log (gν y / (ν i * g i y)) by field_simp [hgνy.ne']]
      have hlog : Real.log (1 / ν i) - Real.log (gν y / (ν i * g i y)) =
          Real.log (g i y / gν y) := by
        rw [Real.log_div one_ne_zero hνi_pos.ne', Real.log_one, zero_sub,
          Real.log_div hgνy.ne' (mul_pos hνi_pos hgiy).ne',
          Real.log_mul hνi_pos.ne' hgiy.ne', Real.log_div hgiy.ne' hgνy.ne']; ring
      calc ν i * g i y * lam i * Real.log (1 / ν i) -
            ν i * g i y * lam i * Real.log (gν y / (ν i * g i y))
          = ν i * g i y * lam i * (Real.log (1 / ν i) - Real.log (gν y / (ν i * g i y))) := by
            ring
        _ = ν i * lam i * (g i y * Real.log (g i y / gν y)) := by rw [hlog]; ring
    have h1 : ν i * lam i * Real.log (1 / ν i) =
        ∫ y, ν i * g i y * lam i * Real.log (1 / ν i) ∂μ := by
      rw [show (fun y ↦ ν i * g i y * lam i * Real.log (1 / ν i)) =
          fun y ↦ (ν i * lam i * Real.log (1 / ν i)) * g i y by ext y; ring,
        integral_const_mul, hg_mass i, mul_one]
    rw [h1, ← integral_sub ((hg_int i).const_mul (ν i * lam i * Real.log (1 / ν i)) |>.congr
        (ae_of_all _ fun y ↦ by ring)) (hterm_int i),
      integral_congr_ae (ae_of_all _ hpt), integral_const_mul]

/-- Scalar MGF of $\langle z, Y - c\rangle$ under `multivariateGaussian a 1`. -/
private lemma integral_exp_inner_multivariateGaussian_one {n : ℕ}
    (a c z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ Real.exp ⟪z, y - c⟫) (multivariateGaussian a 1) ∧
      ∫ y, Real.exp ⟪z, y - c⟫ ∂multivariateGaussian a 1 =
        Real.exp (⟪z, a - c⟫ + ‖z‖ ^ 2 / 2) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ z
  have hLaw : HasGaussianLaw (fun y : EuclideanSpace ℝ (Fin n) ↦ L y)
      (multivariateGaussian a 1) := IsGaussian.hasGaussianLaw_id.map_fun L
  have hmean : (multivariateGaussian a 1)[fun y ↦ L y] = ⟪z, a⟫ := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian]; rfl
  have hvar : Var[fun y ↦ L y; multivariateGaussian a 1] = ‖z‖ ^ 2 := by
    have hpos : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := Matrix.PosSemidef.one
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ L y) = fun y ↦ ⟪z, y⟫ from rfl,
      ← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hpos, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hhas : HasLaw (fun y ↦ L y) (gaussianReal ⟪z, a⟫ (‖z‖ ^ 2).toNNReal)
      (multivariateGaussian a 1) := ⟨by fun_prop, by rw [hLaw.map_eq_gaussianReal, hmean, hvar]⟩
  have hint_L : Integrable (fun y ↦ Real.exp (1 * L y)) (multivariateGaussian a 1) := by
    rw [← mgf_pos_iff, mgf_gaussianReal hhas 1]; exact Real.exp_pos _
  have hmgf := mgf_gaussianReal hhas 1
  simp only [mgf, mul_one, one_mul, one_pow, Real.coe_toNNReal _ (sq_nonneg ‖z‖)] at hmgf hint_L
  have hsplit : ∀ y : EuclideanSpace ℝ (Fin n),
      Real.exp ⟪z, y - c⟫ = Real.exp (-⟪z, c⟫) * Real.exp (L y) := fun y ↦ by
    rw [← Real.exp_add, inner_sub_right]; dsimp [L]; ring_nf
  refine ⟨(hint_L.const_mul (Real.exp (-⟪z, c⟫))).congr (ae_of_all _ fun y ↦ (hsplit y).symm), ?_⟩
  simp_rw [hsplit, integral_const_mul, hmgf, ← Real.exp_add, inner_sub_right]; congr 1; ring

private lemma isProbabilityMeasure_finset_sum {m : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Fin m → ℝ} (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∑ j, ν j = 1)
    (P_j : Fin m → Measure α) [∀ j, IsProbabilityMeasure (P_j j)] :
    IsProbabilityMeasure (∑ j : Fin m, ENNReal.ofReal (ν j) • P_j j) := by
  refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  have h1 : ∀ j : Fin m, (ENNReal.ofReal (ν j) • P_j j) Set.univ = ENNReal.ofReal (ν j) :=
    fun j ↦ by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hν0 j, hν1, ENNReal.ofReal_one]

/-- **Sourcewise Gaussian mixture relative-entropy lower bound**: let $a_i \in \mathbb{R}^n$ have
unit Euclidean norm $\|a_i\|_2 = 1$, let $\nu$ be a probability vector on $\mathrm{Fin}\,m$, and
put $\bar{a} = \sum_i \nu_i a_i$, $v = 1 - \|\bar{a}\|_2^2$, $P_i = N(a_i, I_n)$, and
$P = \sum_i \nu_i P_i$. If $0 < \kappa < v$, then for every $i$ with $\nu_i > 0$,
$D(P_i \Vert P) \ge \kappa^2 / 16$. -/
theorem sourcewise_klDiv_ge {n m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, ‖a i‖ = 1) {ν : Fin m → ℝ} (hν0 : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκv : κ < 1 - ‖∑ j : Fin m, ν j • a j‖ ^ 2)
    {i : Fin m} (_hνi : 0 < ν i) :
    ENNReal.ofReal (κ ^ 2 / 16) ≤
      klDiv (multivariateGaussian (a i) 1)
        (∑ j : Fin m, ENNReal.ofReal (ν j) • multivariateGaussian (a j) 1) := by
  set ā : EuclideanSpace ℝ (Fin n) := ∑ j : Fin m, ν j • a j
  set v : ℝ := 1 - ‖ā‖ ^ 2
  set P_j : Fin m → Measure (EuclideanSpace ℝ (Fin n)) := fun j ↦ multivariateGaussian (a j) 1
  set P : Measure (EuclideanSpace ℝ (Fin n)) := ∑ j : Fin m, ENNReal.ofReal (ν j) • P_j j
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_finset_sum hν0 hν1 P_j
  set Q : Measure (Fin m) := ∑ j : Fin m, ENNReal.ofReal (ν j) • Measure.dirac j
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_finset_sum hν0 hν1 Measure.dirac
  have hcgf_le : ∀ z : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ Real.exp ⟪z, y - ā⟫) P ∧
        Real.log (∫ y, Real.exp ⟪z, y - ā⟫ ∂P) ≤ ‖z‖ ^ 2 := fun z ↦ by
    have hint_each : ∀ j, Integrable (fun y ↦ Real.exp ⟪z, y - ā⟫) (P_j j) :=
      fun j ↦ (integral_exp_inner_multivariateGaussian_one (a j) ā z).1
    have hint_P : Integrable (fun y ↦ Real.exp ⟪z, y - ā⟫) P :=
      integrable_finsetSum_measure.mpr fun j _ ↦
        (hint_each j).smul_measure ENNReal.ofReal_ne_top
    have hint_val : ∫ y, Real.exp ⟪z, y - ā⟫ ∂P =
        Real.exp (-⟪z, ā⟫ + ‖z‖ ^ 2 / 2) * ∫ j, Real.exp (1 * ⟪z, a j⟫) ∂Q := by
      rw [integral_finsetSum_measure (fun j _ ↦ (hint_each j).smul_measure ENNReal.ofReal_ne_top)]
      have hQ_int : ∫ j, Real.exp (1 * ⟪z, a j⟫) ∂Q =
          ∑ j : Fin m, ν j * Real.exp ⟪z, a j⟫ := by
        rw [integral_finsetSum_measure (fun j _ ↦ (integrable_dirac (by simp)).smul_measure
          ENNReal.ofReal_ne_top)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hν0 j),
          smul_eq_mul, one_mul]
      rw [hQ_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_smul_measure, (integral_exp_inner_multivariateGaussian_one (a j) ā z).2,
        ENNReal.toReal_ofReal (hν0 j), smul_eq_mul]
      calc ν j * Real.exp (⟪z, a j - ā⟫ + ‖z‖ ^ 2 / 2)
          = ν j * (Real.exp (-⟪z, ā⟫ + ‖z‖ ^ 2 / 2) * Real.exp ⟪z, a j⟫) := by
            rw [← Real.exp_add, inner_sub_right]; ring_nf
        _ = Real.exp (-⟪z, ā⟫ + ‖z‖ ^ 2 / 2) * (ν j * Real.exp ⟪z, a j⟫) := by ring
    have hX_meas : AEMeasurable (fun j : Fin m ↦ ⟪z, a j⟫) Q :=
      (Measurable.of_discrete (f := fun j : Fin m ↦ ⟪z, a j⟫)).aemeasurable
    have hX_Icc : ∀ᵐ j ∂Q, ⟪z, a j⟫ ∈ Icc (-‖z‖) ‖z‖ :=
      ae_of_all _ fun j ↦ abs_le.mp <|
        (abs_real_inner_le_norm z (a j)).trans_eq (by rw [ha j, mul_one])
    have hX_mean : ∫ j, ⟪z, a j⟫ ∂Q = ⟪z, ā⟫ := by
      rw [integral_finsetSum_measure (fun j _ ↦ (integrable_dirac (by simp)).smul_measure
        ENNReal.ofReal_ne_top)]
      simp only [ā, inner_sum, real_inner_smul_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hν0 j), smul_eq_mul]
    have hhoeff := InformationTheory.integral_exp_mul_le_of_mem_Icc hX_meas hX_Icc 1
    rw [hX_mean, one_mul, one_pow, one_mul, show (‖z‖ - -‖z‖) ^ 2 / 8 = ‖z‖ ^ 2 / 2 by ring]
      at hhoeff
    have hmgf_P_le : ∫ y, Real.exp ⟪z, y - ā⟫ ∂P ≤ Real.exp (‖z‖ ^ 2) := by
      rw [hint_val]
      calc Real.exp (-⟪z, ā⟫ + ‖z‖ ^ 2 / 2) * ∫ j, Real.exp (1 * ⟪z, a j⟫) ∂Q
          ≤ Real.exp (-⟪z, ā⟫ + ‖z‖ ^ 2 / 2) * Real.exp (⟪z, ā⟫ + ‖z‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le
        _ = Real.exp (‖z‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    exact ⟨hint_P, (Real.log_le_iff_le_exp (integral_exp_pos hint_P)).mpr hmgf_P_le⟩
  let z₀ : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (a i - ā)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪z₀, y - ā⟫
  have hid_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y) (P_j i) :=
    IsGaussian.integrable_id
  have hf_int : Integrable f (P_j i) := (hid_int.sub (integrable_const ā)).const_inner z₀
  have hf_mean : ∫ y, f y ∂P_j i = (1 / 2 : ℝ) * ‖a i - ā‖ ^ 2 := by
    have hsub : ∫ y, (y - ā) ∂P_j i = a i - ā := by
      rw [integral_sub hid_int (integrable_const ā),
        integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul]
    have hlin : ∫ y, ⟪z₀, y - ā⟫ ∂P_j i = ⟪z₀, ∫ y, (y - ā) ∂P_j i⟫ := by
      simpa using (innerSL ℝ z₀).integral_comp_comm (hid_int.sub (integrable_const ā))
    rw [hlin, hsub]; simp only [z₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int (hcgf_le z₀).1
  have hz₀_sq : ‖z₀‖ ^ 2 = (1 / 4 : ℝ) * ‖a i - ā‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
  have hv_pos : 0 < v := lt_trans hκ0 hκv
  have hnorm_ā : ‖ā‖ = Real.sqrt (1 - v) := by
    rw [show 1 - v = ‖ā‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg ā)]
  have hsqrt_le : Real.sqrt (1 - v) ≤ 1 - v / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith [sub_le_self 1 (sq_nonneg ‖ā‖)], by nlinarith [sq_nonneg v]⟩
  have hdist_ge : κ / 2 ≤ ‖a i - ā‖ := by
    have htri := norm_sub_norm_le (a i) ā; rw [ha i, hnorm_ā] at htri; linarith
  have hquarter_ge : κ ^ 2 / 16 ≤ ∫ y, f y ∂P_j i - Real.log (∫ y, Real.exp (f y) ∂P) := by
    have hlog := (hcgf_le z₀).2
    rw [hf_mean]
    have hsq_ge : (κ / 2) ^ 2 ≤ ‖a i - ā‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdist_ge 2
    nlinarith [hz₀_sq]
  exact le_trans (ENNReal.ofReal_le_ofReal hquarter_ge) hdv

private lemma multivariateGaussianPDFReal_one_eq {n : ℕ} (a y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal a 1 y =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - a‖ ^ 2 / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  have hone : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹.toEuclideanLin v = v := by
    intro v; rw [inv_one]; ext k; simp
  rw [Matrix.det_one, Real.one_rpow, mul_one, hone, real_inner_self_eq_norm_sq, Fintype.card_fin]

private lemma gaussianMixture_eq_withDensity {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    {ν : Fin m → ℝ} (hν0 : ∀ j, 0 ≤ ν j) :
    (∑ j : Fin m, ENNReal.ofReal (ν j) • multivariateGaussian (a j) 1) =
      volume.withDensity fun y ↦ ENNReal.ofReal
        (∑ j : Fin m, ν j * TauCeti.Probability.multivariateGaussianPDFReal (a j) 1 y) := by
  have hpos1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  let g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j ↦ TauCeti.Probability.multivariateGaussianPDFReal (a j) 1
  have hg_pos : ∀ j y, 0 < g j y :=
    fun j y ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hpos1.det_pos (a j) y
  have hg_meas : ∀ j, Measurable (g j) :=
    fun j ↦ TauCeti.Probability.measurable_multivariateGaussianPDFReal (a j) 1
  ext s hs
  rw [FunLike.coe_sum, Finset.sum_apply, withDensity_apply _ hs]
  have h1 : ∀ j : Fin m, (ENNReal.ofReal (ν j) • multivariateGaussian (a j) 1) s =
      ∫⁻ y in s, ENNReal.ofReal (ν j * g j y) ∂volume := fun j ↦ by
    rw [smul_apply, smul_eq_mul,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hpos1 (a j),
      withDensity_apply _ hs, TauCeti.Probability.multivariateGaussianPDF_def,
      ← lintegral_const_mul _ (hg_meas j).ennreal_ofReal]
    exact lintegral_congr_ae (ae_of_all _ fun y ↦ (ENNReal.ofReal_mul (hν0 j)).symm)
  simp_rw [h1]
  rw [← lintegral_finsetSum' Finset.univ
    (fun j _ ↦ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable)]
  exact lintegral_congr_ae (ae_of_all _ fun y ↦
    (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hν0 j) (hg_pos j y).le)).symm)

private lemma klDiv_multivariateGaussian_one_mixture_ne_top {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) {ν : Fin m → ℝ}
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∑ j, ν j = 1) {i : Fin m} (hνi : 0 < ν i) :
    klDiv (multivariateGaussian (a i) 1)
      (∑ j : Fin m, ENNReal.ofReal (ν j) • multivariateGaussian (a j) 1) ≠ ∞ := by
  set P_j : Fin m → Measure (EuclideanSpace ℝ (Fin n)) := fun j ↦ multivariateGaussian (a j) 1
  set P : Measure (EuclideanSpace ℝ (Fin n)) := ∑ j : Fin m, ENNReal.ofReal (ν j) • P_j j
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_finset_sum hν0 hν1 P_j
  have hpos1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  let g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j ↦ TauCeti.Probability.multivariateGaussianPDFReal (a j) 1
  set gν : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j : Fin m, ν j * g j y
  have hg_pos : ∀ j y, 0 < g j y :=
    fun j y ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hpos1.det_pos (a j) y
  have hgν_pos : ∀ y, 0 < gν y := fun y ↦
    lt_of_lt_of_le (mul_pos hνi (hg_pos i y))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν0 j) (hg_pos j y).le) (Finset.mem_univ i))
  have hg_meas : ∀ j, Measurable (g j) :=
    fun j ↦ TauCeti.Probability.measurable_multivariateGaussianPDFReal (a j) 1
  have hgν_meas : Measurable gν :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hg_meas j)
  have hP_wd : P = volume.withDensity (fun y ↦ ENNReal.ofReal (gν y)) :=
    gaussianMixture_eq_withDensity a hν0
  have hac : P_j i ≪ P := by
    rw [hP_wd]
    exact (InformationTheory.multivariateGaussian_absolutelyContinuous_volume (a i) hpos1).trans
      (absolutelyContinuous_withDensity_ofReal hgν_meas.aemeasurable (ae_of_all _ hgν_pos))
  have hllr_ae : llr (P_j i) P =ᵐ[P_j i] fun y ↦ Real.log (g i y / gν y) := by
    have hac_vol_P : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ P := by
      rw [hP_wd]
      exact absolutelyContinuous_withDensity_ofReal hgν_meas.aemeasurable (ae_of_all _ hgν_pos)
    have hac_P_vol : P ≪ volume := by rw [hP_wd]; exact withDensity_absolutelyContinuous _ _
    have hac_Pi_vol :=
      InformationTheory.multivariateGaussian_absolutelyContinuous_volume (a i) hpos1
    have hdiv : (P_j i).rnDeriv P =ᵐ[volume]
        fun y ↦ (P_j i).rnDeriv volume y / P.rnDeriv volume y :=
      hac_vol_P.ae_le (Measure.rnDeriv_eq_div hac_Pi_vol hac_P_vol)
    have hP_rn : P.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (gν y) := by
      rw [hP_wd]; exact Measure.rnDeriv_withDensity volume hgν_meas.ennreal_ofReal
    refine hac_Pi_vol.ae_le ?_
    filter_upwards [hdiv, TauCeti.Probability.rnDeriv_multivariateGaussian hpos1 (a i),
      hP_rn] with y hy h1 h2
    rw [llr, hy, h1, h2, ENNReal.toReal_div, TauCeti.Probability.toReal_multivariateGaussianPDF,
      ENNReal.toReal_ofReal (hgν_pos y).le]
  refine klDiv_ne_top hac ((integrable_congr hllr_ae).mpr ?_)
  set C : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hg_le_C : ∀ j y, g j y ≤ C := fun j y ↦ by
    change TauCeti.Probability.multivariateGaussianPDFReal (a j) 1 y ≤ C
    rw [multivariateGaussianPDFReal_one_eq]
    calc C * Real.exp (-‖y - a j‖ ^ 2 / 2) ≤ C * Real.exp 0 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖y - a j‖]))
            hC_pos.le
      _ = C := by simp
  have hgν_le_C : ∀ y, gν y ≤ C := fun y ↦ by
    calc gν y ≤ ∑ j : Fin m, ν j * C :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hg_le_C j y) (hν0 j)
      _ = C := by rw [← Finset.sum_mul, hν1, one_mul]
  have hbound : ∀ y, |Real.log (g i y / gν y)| ≤
      |Real.log (1 / ν i)| + ‖y - a i‖ ^ 2 / 2 := fun y ↦ by
    have h_upper : Real.log (g i y / gν y) ≤ Real.log (1 / ν i) := by
      refine Real.log_le_log (div_pos (hg_pos i y) (hgν_pos y)) ?_
      rw [div_le_div_iff₀ (hgν_pos y) hνi, one_mul, mul_comm (g i y)]
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν0 j) (hg_pos j y).le)
        (Finset.mem_univ i)
    have h_lower : -‖y - a i‖ ^ 2 / 2 ≤ Real.log (g i y / gν y) := by
      have h1 : C * Real.exp (-‖y - a i‖ ^ 2 / 2) / C ≤ g i y / gν y := by
        rw [← show g i y = C * Real.exp (-‖y - a i‖ ^ 2 / 2) from
          multivariateGaussianPDFReal_one_eq (a i) y]
        exact div_le_div_of_nonneg_left (hg_pos i y).le (hgν_pos y) (hgν_le_C y)
      rw [mul_div_cancel_left₀ _ hC_pos.ne'] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    rw [abs_le]
    exact ⟨by linarith [abs_nonneg (Real.log (1 / ν i))],
      by linarith [sq_nonneg ‖y - a i‖, le_abs_self (Real.log (1 / ν i))]⟩
  have hmem_id : MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ y) 2 (P_j i) :=
    IsGaussian.memLp_two_id
  have hquad_int : Integrable (fun y ↦ |Real.log (1 / ν i)| + ‖y - a i‖ ^ 2 / 2) (P_j i) :=
    (integrable_const _).add
      ((hmem_id.sub (memLp_const (a i))).integrable_norm_pow two_ne_zero |>.div_const 2)
  have hlog_meas : Measurable (fun y ↦ Real.log (g i y / gν y)) :=
    Real.measurable_log.comp ((hg_meas i).div hgν_meas)
  exact hquad_int.mono' hlog_meas.aestronglyMeasurable (ae_of_all _ hbound)

/-- Real-valued form of `sourcewise_klDiv_ge`: for every $i$ with $\nu_i > 0$,
$(D(P_i \Vert P))_{\mathbb{R}} \ge \kappa^2 / 16$. -/
theorem toReal_sourcewise_klDiv_ge {n m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, ‖a i‖ = 1) {ν : Fin m → ℝ} (hν0 : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκv : κ < 1 - ‖∑ j : Fin m, ν j • a j‖ ^ 2)
    {i : Fin m} (hνi : 0 < ν i) :
    κ ^ 2 / 16 ≤
      (klDiv (multivariateGaussian (a i) 1)
        (∑ j : Fin m, ENNReal.ofReal (ν j) • multivariateGaussian (a j) 1)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal
    (klDiv_multivariateGaussian_one_mixture_ne_top a hν0 hν1 hνi)).mp
    (sourcewise_klDiv_ge ha hν0 hν1 hκ0 hκv hνi)

/-! ### 3. Adaptive Gaussian Experiment Primitives -/

section AdaptiveExperiment

/-- Closed probability simplex on `Fin m`: nonnegative vectors summing to `1`. -/
def IsProbVec {m : ℕ} (ν : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1

theorem isProbVec_le_one {m : ℕ} {ν : Fin m → ℝ} (hν : IsProbVec ν) (i : Fin m) :
    ν i ≤ 1 :=
  hν.2 ▸ Finset.single_le_sum (fun j _ ↦ hν.1 j) (Finset.mem_univ i)

theorem isProbVec_single {m : ℕ} (i₀ : Fin m) :
    IsProbVec (fun i : Fin m ↦ if i = i₀ then (1 : ℝ) else 0) :=
  ⟨fun i ↦ by dsimp only; split_ifs <;> positivity, by simp⟩

theorem exists_pos_of_isProbVec {m : ℕ} {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    ∃ i₀ : Fin m, 0 < ν i₀ := by
  by_contra hall; push Not at hall
  have h0 : ∑ i : Fin m, ν i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hν.1 i)
  linarith [hν.2]

theorem isProbVec_densityBayesUpdate {m : ℕ} {E : Type*}
    {ν : Fin m → ℝ} (hν : IsProbVec ν) {g : Fin m → E → ℝ}
    (hg_pos : ∀ i y, 0 < g i y) (y : E) :
    IsProbVec (densityBayesUpdate ν g y) := by
  have hgν_pos : 0 < ∑ i : Fin m, ν i * g i y := by
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_isProbVec hν
    exact lt_of_lt_of_le (mul_pos hi₀ (hg_pos i₀ y))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν.1 j) (hg_pos j y).le) (Finset.mem_univ i₀))
  dsimp only [densityBayesUpdate]
  rw [ite_eq_right hgν_pos.ne']
  exact ⟨fun i ↦ div_nonneg (mul_nonneg (hν.1 i) (hg_pos i y).le) hgν_pos.le,
    by rw [← Finset.sum_div, div_self hgν_pos.ne']⟩

/-- Posterior conditional entropy $H_W(\nu) = \sum_{i, j} \nu_i W_{i j} \log\frac{\sum_{i'} \nu_{i'}
W_{i' j}}{\nu_i W_{i j}}$ for a fixed Markov kernel $W_{j \mid i}$. -/
def posteriorCondEnt {m : ℕ} (W : Fin m → Fin m → ℝ) (ν : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, ∑ i : Fin m,
    (ν i * W i j) * Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j))

theorem posteriorCondEnt_nonneg {m : ℕ} {W : Fin m → Fin m → ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    0 ≤ posteriorCondEnt W ν := by
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  rcases (mul_nonneg (hν.1 i) (hW0 i j)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine mul_nonneg hpos.le (Real.log_nonneg ((one_le_div hpos).mpr ?_))
    exact Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hν.1 i') (hW0 i' j)) (Finset.mem_univ i)

theorem posteriorCondEnt_le_log {m : ℕ} (hm : 1 ≤ m) {W : Fin m → Fin m → ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j, W i j = 1)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    posteriorCondEnt W ν ≤ Real.log m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h_col : ∀ j : Fin m,
      ∑ i : Fin m, (ν i * W i j) * Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j)) ≤
        (∑ i' : Fin m, ν i' * W i' j) * Real.log m := fun j ↦ by
    set q := ∑ i' : Fin m, ν i' * W i' j
    have hq0 : 0 ≤ q := Finset.sum_nonneg fun i' _ ↦ mul_nonneg (hν.1 i') (hW0 i' j)
    rcases hq0.eq_or_lt with hq_eq | hq_pos
    · have hall : ∀ i, ν i * W i j = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ mul_nonneg (hν.1 i') (hW0 i' j)).mp
          hq_eq.symm i (Finset.mem_univ i)
      simp [← hq_eq, hall]
    · have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      have hls := InformationTheory.sum_mul_log_div_le huniv_ne
        (a := fun i : Fin m ↦ ν i * W i j) (b := fun _ : Fin m ↦ (1 : ℝ))
        (fun i _ ↦ mul_nonneg (hν.1 i) (hW0 i j)) (fun _ _ ↦ zero_lt_one)
      have hb_sum : ∑ _ : Fin m, (1 : ℝ) = (m : ℝ) := by simp
      rw [hb_sum] at hls; simp only [div_one] at hls
      have hsplit : ∑ i : Fin m, (ν i * W i j) * Real.log (q / (ν i * W i j)) =
          q * Real.log q - ∑ i : Fin m, (ν i * W i j) * Real.log (ν i * W i j) := by
        rw [show q * Real.log q = ∑ i : Fin m, (ν i * W i j) * Real.log q by rw [← Finset.sum_mul],
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases (mul_nonneg (hν.1 i) (hW0 i j)).eq_or_lt with hp0 | hp_pos
        · simp [← hp0]
        · rw [Real.log_div hq_pos.ne' hp_pos.ne']; ring
      rw [hsplit, Real.log_div hq_pos.ne' hm_pos.ne'] at *
      linarith
  calc posteriorCondEnt W ν
      ≤ ∑ j : Fin m, (∑ i' : Fin m, ν i' * W i' j) * Real.log m :=
        Finset.sum_le_sum fun j _ ↦ h_col j
    _ = (∑ i' : Fin m, ν i' * ∑ j : Fin m, W i' j) * Real.log m := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun i' _ ↦ (Finset.mul_sum _ _ _).symm
    _ = Real.log m := by simp_rw [hW1, mul_one, hν.2, one_mul]

theorem posteriorCondEnt_single {m : ℕ} (W : Fin m → Fin m → ℝ) (i₀ : Fin m) :
    posteriorCondEnt W (fun i : Fin m ↦ if i = i₀ then (1 : ℝ) else 0) = 0 := by
  rw [posteriorCondEnt]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    rw [show (∑ i' : Fin m, (if i' = i then (1 : ℝ) else 0) * W i' j) = W i j by simp]
    simp only [ite_true, one_mul]
    by_cases hWij : W i j = 0 <;> simp [hWij]
  · simp [hi]

theorem measurable_posteriorCondEnt {m : ℕ} (W : Fin m → Fin m → ℝ) :
    Measurable (posteriorCondEnt W) := by
  unfold posteriorCondEnt; fun_prop

/-- Discrete Shannon entropy $S(\nu) = \sum_i \nu_i \log(1 / \nu_i)$ of a posterior vector. -/
def posteriorShannon {m : ℕ} (ν : Fin m → ℝ) : ℝ :=
  weightedEntropyPotential (fun _ ↦ 1) ν

theorem posteriorShannon_nonneg {m : ℕ} {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    0 ≤ posteriorShannon ν :=
  weightedEntropyPotential_nonneg (fun _ ↦ zero_le_one) hν.1 (isProbVec_le_one hν)

theorem posteriorShannon_le_log {m : ℕ} (hm : 1 ≤ m) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    posteriorShannon ν ≤ Real.log m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hls := InformationTheory.sum_mul_log_div_le huniv_ne
    (a := ν) (b := fun _ : Fin m ↦ (1 : ℝ)) (fun i _ ↦ hν.1 i) (fun _ _ ↦ zero_lt_one)
  simp only [div_one, hν.2, one_mul, show ∑ _ : Fin m, (1 : ℝ) = (m : ℝ) by simp] at hls
  have hrew : posteriorShannon ν = -∑ i : Fin m, ν i * Real.log (ν i) := by
    simp only [posteriorShannon, weightedEntropyPotential_def, mul_one, one_div, Real.log_inv,
      mul_neg, Finset.sum_neg_distrib]
  rw [hrew, Real.log_div one_ne_zero hm_pos.ne', Real.log_one, zero_sub] at *
  linarith

theorem measurable_weightedEntropyPotential {m : ℕ} (lam : Fin m → ℝ) :
    Measurable (weightedEntropyPotential lam) := by
  unfold weightedEntropyPotential; fun_prop

/-- Posterior matrix mean $M(\nu) = \sum_i \nu_i U_i$. -/
def posteriorMeanMat {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ν : Fin m → ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  ∑ i : Fin m, ν i • U i

/-- Posterior matrix Frobenius variance $V(\nu) = r - \|M(\nu)\|_{\mathrm{HS}}^2$. -/
def posteriorMatVar {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ν : Fin m → ℝ) : ℝ :=
  (r : ℝ) - Matrix.matrixFrobNorm (posteriorMeanMat U ν) ^ 2

theorem measurable_posteriorMeanMat {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ) :
    Measurable (posteriorMeanMat U) := by
  unfold posteriorMeanMat; fun_prop

theorem measurable_posteriorMatVar {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ) :
    Measurable (posteriorMatVar U) := by
  have hcont : Continuous (posteriorMatVar U) := by
    unfold posteriorMatVar posteriorMeanMat
    exact continuous_const.sub ((Matrix.continuous_matrixFrobNorm.comp (by fun_prop)).pow 2)
  exact hcont.measurable

theorem matrixFrobNorm_posteriorMeanMat_le {r n m : ℕ}
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    Matrix.matrixFrobNorm (posteriorMeanMat U ν) ^ 2 ≤ (r : ℝ) := by
  have h_each : ∀ i, Matrix.matrixFrobNorm (U i) ≤ Real.sqrt r := fun i ↦ by
    rw [← Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg (U i)), matrixFrobNorm_sq_of_coisometry (hU i)]
  have htri : Matrix.matrixFrobNorm (posteriorMeanMat U ν) ≤ Real.sqrt r := by
    have hsum : ∀ s : Finset (Fin m),
        Matrix.matrixFrobNorm (∑ i ∈ s, ν i • U i) ≤ ∑ i ∈ s, ν i * Real.sqrt r := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        calc Matrix.matrixFrobNorm (ν a • U a + ∑ i ∈ s, ν i • U i)
            ≤ Matrix.matrixFrobNorm (ν a • U a) + Matrix.matrixFrobNorm (∑ i ∈ s, ν i • U i) :=
              Matrix.matrixFrobNorm_add_le _ _
          _ ≤ ν a * Real.sqrt r + ∑ i ∈ s, ν i * Real.sqrt r := by
              rw [Matrix.matrixFrobNorm_smul, Real.norm_of_nonneg (hν.1 a)]
              exact add_le_add (mul_le_mul_of_nonneg_left (h_each a) (hν.1 a)) ih
    calc Matrix.matrixFrobNorm (posteriorMeanMat U ν)
        ≤ ∑ i : Fin m, ν i * Real.sqrt r := hsum Finset.univ
      _ = Real.sqrt r := by rw [← Finset.sum_mul, hν.2, one_mul]
  calc Matrix.matrixFrobNorm (posteriorMeanMat U ν) ^ 2
      ≤ Real.sqrt r ^ 2 := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) htri 2
    _ = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)

theorem posteriorMatVar_bounds {r n m : ℕ}
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    0 ≤ posteriorMatVar U ν ∧ posteriorMatVar U ν ≤ (r : ℝ) :=
  ⟨sub_nonneg.mpr (matrixFrobNorm_posteriorMeanMat_le hU hν),
    sub_le_self _ (sq_nonneg _)⟩

/-- Frobenius bias-variance identity for coisometries: for any center matrix $C$,
$\sum_i \nu_i \|U_i - C\|_{\mathrm{HS}}^2 = V(\nu) + \|M(\nu) - C\|_{\mathrm{HS}}^2$. -/
theorem sum_frob_sub_sq_eq_posteriorMatVar_add {r n m : ℕ}
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) (C : Matrix (Fin r) (Fin n) ℝ) :
    (∑ i : Fin m, ν i * Matrix.matrixFrobNorm (U i - C) ^ 2) =
      posteriorMatVar U ν + Matrix.matrixFrobNorm (posteriorMeanMat U ν - C) ^ 2 := by
  have hpt : ∀ A : Matrix (Fin r) (Fin n) ℝ,
      Matrix.matrixFrobNorm A ^ 2 = ∑ k : Fin r, ∑ l : Fin n, (A k l) ^ 2 := fun A ↦ by
    rw [Matrix.matrixFrobNorm_sq]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  have hMkl : ∀ (k : Fin r) (l : Fin n),
      posteriorMeanMat U ν k l = ∑ i : Fin m, ν i * U i k l := fun k l ↦ by
    simp [posteriorMeanMat, Matrix.sum_apply]
  have hcomm3 : ∀ f : Fin m → Fin r → Fin n → ℝ,
      (∑ i : Fin m, ∑ k : Fin r, ∑ l : Fin n, f i k l) =
        ∑ k : Fin r, ∑ l : Fin n, ∑ i : Fin m, f i k l := fun f ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  have hsumU : ∑ k : Fin r, ∑ l : Fin n, ∑ i : Fin m, ν i * (U i k l) ^ 2 = (r : ℝ) := by
    rw [← hcomm3]
    calc ∑ i : Fin m, ∑ k : Fin r, ∑ l : Fin n, ν i * (U i k l) ^ 2
        = ∑ i : Fin m, ν i * (∑ k : Fin r, ∑ l : Fin n, (U i k l) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin m, ν i * (r : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [← hpt (U i), matrixFrobNorm_sq_of_coisometry (hU i)]
      _ = (r : ℝ) := by rw [← Finset.sum_mul, hν.2, one_mul]
  have hLHS : (∑ i : Fin m, ν i * Matrix.matrixFrobNorm (U i - C) ^ 2) =
      ∑ k : Fin r, ∑ l : Fin n, ∑ i : Fin m, ν i * (U i k l - C k l) ^ 2 := by
    have h1 : ∀ i : Fin m, ν i * Matrix.matrixFrobNorm (U i - C) ^ 2 =
        ∑ k : Fin r, ∑ l : Fin n, ν i * (U i k l - C k l) ^ 2 := fun i ↦ by
      rw [hpt (U i - C)]
      simp_rw [Matrix.sub_apply, Finset.mul_sum]
    simp_rw [h1]
    exact hcomm3 _
  rw [hLHS, posteriorMatVar, hpt (posteriorMeanMat U ν), hpt (posteriorMeanMat U ν - C),
    ← hsumU, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.sub_apply, hMkl k l]
  have hscalar : ∀ (u : Fin m → ℝ) (c : ℝ),
      (∑ i : Fin m, ν i * (u i - c) ^ 2) =
        (∑ i : Fin m, ν i * u i ^ 2) - (∑ i : Fin m, ν i * u i) ^ 2 +
          ((∑ i : Fin m, ν i * u i) - c) ^ 2 := fun u c ↦ by
    have hexp : ∀ i : Fin m, ν i * (u i - c) ^ 2 =
        ν i * u i ^ 2 - 2 * c * (ν i * u i) + c ^ 2 * ν i := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hν.2]
    ring
  exact hscalar (fun i ↦ U i k l) (C k l)

/-- Euclidean vector bias-variance identity for unit vectors $a_i = U_i^T x$:
for any center $c \in \mathbb{R}^n$, $\sum_i \nu_i \|a_i - c\|_2^2 = (1 - \|\bar{a}\|_2^2) +
\|\bar{a} - c\|_2^2$. -/
theorem sum_norm_sub_sq_unit_eq {n m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, ‖a i‖ = 1) {ν : Fin m → ℝ} (hν : IsProbVec ν)
    (c : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin m, ν i * ‖a i - c‖ ^ 2) =
      (1 - ‖∑ i : Fin m, ν i • a i‖ ^ 2) + ‖(∑ i : Fin m, ν i • a i) - c‖ ^ 2 := by
  set ā := ∑ i : Fin m, ν i • a i
  have hexp : ∀ i : Fin m, ν i * ‖a i - c‖ ^ 2 =
      ν i - 2 * ⟪ν i • a i, c⟫ + ν i * ‖c‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, ha i, one_pow, real_inner_smul_left]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hν.2, one_mul]
  have hinner : ∑ i : Fin m, 2 * ⟪ν i • a i, c⟫ = 2 * ⟪ā, c⟫ := by
    rw [← Finset.mul_sum, ← sum_inner]
  rw [hinner, norm_sub_sq_real]
  ring

theorem integrable_and_mass_multivariateGaussianPDFReal_one {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal a 1) volume ∧
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal a 1 y ∂volume = 1 := by
  have hpos1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  set g := TauCeti.Probability.multivariateGaussianPDFReal a 1
  have hg_pos : ∀ y, 0 < g y :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hpos1.det_pos a
  have hg_meas : Measurable g :=
    TauCeti.Probability.measurable_multivariateGaussianPDFReal a 1
  have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hpos1 a
  have h1 : ∫⁻ y, ENNReal.ofReal (g y) ∂volume = 1 := by
    have hu : (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) Set.univ = 1 := by
      rw [← TauCeti.Probability.multivariateGaussianPDF_def, ← hwd, measure_univ]
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hint_toReal : Integrable (fun y ↦ (ENNReal.ofReal (g y)).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hg_meas.ennreal_ofReal.aemeasurable
      (by rw [h1]; exact ENNReal.one_ne_top)
  have hint : Integrable g volume :=
    hint_toReal.congr (ae_of_all _ fun y ↦ ENNReal.toReal_ofReal (hg_pos y).le)
  have hmass : ∫ y, g y ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ (hg_pos y).le)] at h1
    exact (ENNReal.ofReal_eq_one.mp h1)
  exact ⟨hint, hmass⟩

/-- Standard Gaussian density family along query directions `a i = (U i)ᵀ x`. -/
def queryDirDensity {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) (i : Fin m) : EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal ((U i)ᵀ.toEuclideanLin x) 1

theorem queryDirDensity_pos {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) (i : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    0 < queryDirDensity U x i y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one (n := Fin n)).det_pos _ y

/-- Single-query Markov operator $\mathcal{B}_{x, Q}(F)(\nu)$ for up to $Q$ Gaussian queries along
unit direction $x \in \mathbb{R}^r$ at row-variance threshold $\kappa$. -/
def queryBlockOp {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) : ℕ → ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → ℝ
  | 0, F, ν => F ν
  | q + 1, F, ν =>
    if 1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2 ≤ κ then F ν
    else
      ∫ y, queryBlockOp U κ x q F (densityBayesUpdate ν (queryDirDensity U x) y) *
        (∑ i : Fin m, ν i * queryDirDensity U x i y) ∂volume

theorem queryBlockOp_preserves_bounded_measurable {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    ∀ (q : ℕ) {F : (Fin m → ℝ) → ℝ} {B : ℝ},
      0 ≤ B → Measurable F → (∀ ν, IsProbVec ν → |F ν| ≤ B) →
      Measurable (queryBlockOp U κ x q F) ∧
        (∀ ν, IsProbVec ν → |queryBlockOp U κ x q F ν| ≤ B)
  | 0, F, B, _, hFm, hFB => ⟨hFm, hFB⟩
  | q + 1, F, B, hB0, hFm, hFB => by
    obtain ⟨hq_meas, hq_bound⟩ :=
      queryBlockOp_preserves_bounded_measurable U κ x q hB0 hFm hFB
    let G := queryBlockOp U κ x q F
    let g := queryDirDensity U x
    have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
    have hg_meas : ∀ i, Measurable (g i) :=
      fun i ↦ TauCeti.Probability.measurable_multivariateGaussianPDFReal _ 1
    have hg_int : ∀ i, Integrable (g i) volume :=
      fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).1
    have hg_mass : ∀ i, ∫ y, g i y ∂volume = 1 :=
      fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).2
    have hint_meas : Measurable (fun ν : Fin m → ℝ ↦
        ∫ y, G (densityBayesUpdate ν g y) * (∑ i : Fin m, ν i * g i y) ∂volume) := by
      have hden_meas : Measurable (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦
          ∑ j : Fin m, p.1 j * g j p.2) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_pi_apply j |>.comp measurable_fst).mul ((hg_meas j).comp measurable_snd)
      have hupd_meas : Measurable (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦
          densityBayesUpdate p.1 g p.2) := by
        rw [measurable_pi_iff]; intro i
        have h_ite : (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦
            densityBayesUpdate p.1 g p.2 i) =
            fun p ↦ if ∑ j : Fin m, p.1 j * g j p.2 = 0 then p.1 i
              else (p.1 i * g i p.2) / (∑ j : Fin m, p.1 j * g j p.2) := by
          ext p; dsimp only [densityBayesUpdate]; split_ifs <;> rfl
        rw [h_ite]
        exact Measurable.ite (measurableSet_eq_fun hden_meas measurable_const)
          (measurable_pi_apply i |>.comp measurable_fst)
          (((measurable_pi_apply i |>.comp measurable_fst).mul
            ((hg_meas i).comp measurable_snd)).div hden_meas)
      have hjoint : Measurable (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin n) ↦
          G (densityBayesUpdate p.1 g p.2) * (∑ i : Fin m, p.1 i * g i p.2)) :=
        (hq_meas.comp hupd_meas).mul hden_meas
      exact (hjoint.stronglyMeasurable.integral_prod_right').measurable
    have hcond_meas : MeasurableSet
        {ν : Fin m → ℝ | 1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2 ≤ κ} := by
      have hcont : Continuous (fun ν : Fin m → ℝ ↦
          1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2) := by
        have hlin : Continuous (fun ν : Fin m → ℝ ↦
            (posteriorMeanMat U ν)ᵀ.toEuclideanLin x) := by
          simp only [posteriorMeanMat, Matrix.transpose_sum, Matrix.transpose_smul, map_sum,
            LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
          fun_prop
        exact continuous_const.sub ((continuous_norm.comp hlin).pow 2)
      exact isClosed_le hcont continuous_const |>.measurableSet
    refine ⟨Measurable.ite hcond_meas hFm hint_meas, fun ν hν ↦ ?_⟩
    dsimp only [queryBlockOp]
    split_ifs with hstop
    · exact hFB ν hν
    · set gν : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ i : Fin m, ν i * g i y
      have hgν_nonneg : ∀ y, 0 ≤ gν y :=
        fun y ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.1 i) (hg_pos i y).le
      have hgν_int : Integrable gν volume :=
        integrable_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν i)
      have hgν_mass : ∫ y, gν y ∂volume = 1 := by
        simp_rw [gν]
        rw [integral_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν i)]
        simp_rw [integral_const_mul, hg_mass, mul_one, hν.2]
      calc |∫ y, G (densityBayesUpdate ν g y) * gν y ∂volume|
          = ‖∫ y, G (densityBayesUpdate ν g y) * gν y ∂volume‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖G (densityBayesUpdate ν g y) * gν y‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ y, B * gν y ∂volume := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hgν_int.const_mul B) (ae_of_all _ fun y ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgν_nonneg y)]
            exact mul_le_mul_of_nonneg_right
              (hq_bound _ (isProbVec_densityBayesUpdate hν hg_pos y)) (hgν_nonneg y)
        _ = B := by rw [integral_const_mul, hgν_mass, mul_one]

theorem queryBlockOp_integrable {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r))
    (q : ℕ) {F : (Fin m → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hFm : Measurable F)
    (hFB : ∀ ν, IsProbVec ν → |F ν| ≤ B) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    Integrable (fun y ↦ queryBlockOp U κ x q F (densityBayesUpdate ν (queryDirDensity U x) y) *
      (∑ i : Fin m, ν i * queryDirDensity U x i y)) volume := by
  let g := queryDirDensity U x
  obtain ⟨hq_meas, hq_bound⟩ :=
    queryBlockOp_preserves_bounded_measurable U κ x q hB0 hFm hFB
  have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
  have hg_meas : ∀ i, Measurable (g i) :=
    fun i ↦ TauCeti.Probability.measurable_multivariateGaussianPDFReal _ 1
  have hg_int : ∀ i, Integrable (g i) volume :=
    fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).1
  set gν : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ i : Fin m, ν i * g i y
  have hgν_pos : ∀ y, 0 < gν y := by
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_isProbVec hν
    exact fun y ↦ lt_of_lt_of_le (mul_pos hi₀ (hg_pos i₀ y))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν.1 j) (hg_pos j y).le) (Finset.mem_univ i₀))
  have hgν_int : Integrable gν volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν i)
  have hupd_meas : Measurable (fun y ↦ densityBayesUpdate ν g y) := by
    rw [measurable_pi_iff]; intro i
    have hpt : (fun y ↦ densityBayesUpdate ν g y i) = fun y ↦ (ν i * g i y) / gν y := by
      ext y; simp [densityBayesUpdate, gν, (hgν_pos y).ne']
    rw [hpt]
    exact (measurable_const.mul (hg_meas i)).div
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hg_meas j))
  refine (hgν_int.const_mul B).mono'
    ((hq_meas.comp hupd_meas).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (hg_meas j))).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hgν_pos y)]
  exact mul_le_mul_of_nonneg_right
    (hq_bound _ (isProbVec_densityBayesUpdate hν hg_pos y)) (hgν_pos y).le

theorem queryBlockOp_mono {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    ∀ (q : ℕ) {F G : (Fin m → ℝ) → ℝ} {B : ℝ},
      0 ≤ B → Measurable F → Measurable G →
      (∀ ν, IsProbVec ν → |F ν| ≤ B) → (∀ ν, IsProbVec ν → |G ν| ≤ B) →
      (∀ ν, IsProbVec ν → F ν ≤ G ν) →
      ∀ ν, IsProbVec ν → queryBlockOp U κ x q F ν ≤ queryBlockOp U κ x q G ν
  | 0, _, _, _, _, _, _, _, _, hFG, ν, hν => hFG ν hν
  | q + 1, F, G, B, hB0, hFm, hGm, hFB, hGB, hFG, ν, hν => by
    dsimp only [queryBlockOp]
    split_ifs with hstop
    · exact hFG ν hν
    · refine integral_mono (queryBlockOp_integrable U κ x q hB0 hFm hFB hν)
        (queryBlockOp_integrable U κ x q hB0 hGm hGB hν) fun y ↦ ?_
      have hgν_nn : 0 ≤ ∑ i : Fin m, ν i * queryDirDensity U x i y :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.1 i) (queryDirDensity_pos U x i y).le
      exact mul_le_mul_of_nonneg_right
        (queryBlockOp_mono U κ x q hB0 hFm hGm hFB hGB hFG _
          (isProbVec_densityBayesUpdate hν (queryDirDensity_pos U x) y)) hgν_nn

theorem queryBlockOp_add {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    ∀ (q : ℕ) {F G : (Fin m → ℝ) → ℝ} {BF BG : ℝ},
      0 ≤ BF → 0 ≤ BG → Measurable F → Measurable G →
      (∀ ν, IsProbVec ν → |F ν| ≤ BF) → (∀ ν, IsProbVec ν → |G ν| ≤ BG) →
      ∀ ν, IsProbVec ν →
        queryBlockOp U κ x q (fun ν' ↦ F ν' + G ν') ν =
          queryBlockOp U κ x q F ν + queryBlockOp U κ x q G ν
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | q + 1, F, G, BF, BG, hBF0, hBG0, hFm, hGm, hFB, hGB, ν, hν => by
    dsimp only [queryBlockOp]
    split_ifs with hstop
    · rfl
    · rw [← integral_add (queryBlockOp_integrable U κ x q hBF0 hFm hFB hν)
        (queryBlockOp_integrable U κ x q hBG0 hGm hGB hν)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [queryBlockOp_add U κ x q hBF0 hBG0 hFm hGm hFB hGB _
        (isProbVec_densityBayesUpdate hν (queryDirDensity_pos U x) y), add_mul]

theorem queryBlockOp_const_mul {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r))
    (c : ℝ) :
    ∀ (q : ℕ) {F : (Fin m → ℝ) → ℝ},
      ∀ ν, IsProbVec ν →
        queryBlockOp U κ x q (fun ν' ↦ c * F ν') ν = c * queryBlockOp U κ x q F ν
  | 0, _, _, _ => rfl
  | q + 1, F, ν, hν => by
    dsimp only [queryBlockOp]
    split_ifs with hstop
    · rfl
    · have hcongr : ∀ y, queryBlockOp U κ x q (fun ν' ↦ c * F ν')
          (densityBayesUpdate ν (queryDirDensity U x) y) *
          (∑ i : Fin m, ν i * queryDirDensity U x i y) =
          c * (queryBlockOp U κ x q F (densityBayesUpdate ν (queryDirDensity U x) y) *
            (∑ i : Fin m, ν i * queryDirDensity U x i y)) := fun y ↦ by
        rw [queryBlockOp_const_mul U κ x c q _
          (isProbVec_densityBayesUpdate hν (queryDirDensity_pos U x) y), mul_assoc]
      simp_rw [hcongr, integral_const_mul]

theorem queryBlockOp_const {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r))
    (c : ℝ) :
    ∀ (q : ℕ) (ν : Fin m → ℝ), IsProbVec ν → queryBlockOp U κ x q (fun _ ↦ c) ν = c
  | 0, _, _ => rfl
  | q + 1, ν, hν => by
    dsimp only [queryBlockOp]
    split_ifs with hstop
    · rfl
    · have hg_int : ∀ i, Integrable (queryDirDensity U x i) volume :=
        fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).1
      have hg_mass : ∀ i, ∫ y, queryDirDensity U x i y ∂volume = 1 :=
        fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).2
      have hcongr : ∀ y, queryBlockOp U κ x q (fun _ ↦ c)
          (densityBayesUpdate ν (queryDirDensity U x) y) *
          (∑ i : Fin m, ν i * queryDirDensity U x i y) =
          c * (∑ i : Fin m, ν i * queryDirDensity U x i y) := fun y ↦ by
        rw [queryBlockOp_const U κ x c q _
          (isProbVec_densityBayesUpdate hν (queryDirDensity_pos U x) y)]
      simp_rw [hcongr]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν i)]
      simp_rw [integral_const_mul, hg_mass, mul_one, hν.2, mul_one]

/-- One density Bayes step decreases `posteriorCondEnt W`: conditional entropy can only drop under
observation. -/
theorem posteriorCondEnt_step_le {m : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {W : Fin m → Fin m → ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j, W i j = 1)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) {g : Fin m → E → ℝ}
    (hg_meas : ∀ i, Measurable (g i)) (hg_pos : ∀ i y, 0 < g i y)
    (hg_int : ∀ i, Integrable (g i) μ) (hg_mass : ∀ i, ∫ y, g i y ∂μ = 1) :
    ∫ y, posteriorCondEnt W (densityBayesUpdate ν g y) * (∑ i : Fin m, ν i * g i y) ∂μ ≤
      posteriorCondEnt W ν := by
  by_cases hm0 : m = 0
  · subst hm0; simp [posteriorCondEnt]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  set gν : E → ℝ := fun y ↦ ∑ i : Fin m, ν i * g i y
  have hgν_pos : ∀ y, 0 < gν y := by
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_isProbVec hν
    exact fun y ↦ lt_of_lt_of_le (mul_pos hi₀ (hg_pos i₀ y))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν.1 j) (hg_pos j y).le) (Finset.mem_univ i₀))
  have hgν_int : Integrable gν μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν i)
  have hterm_int : ∀ (j i : Fin m), Integrable (fun y ↦
      (densityBayesUpdate ν g y i * W i j) *
        Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
          (densityBayesUpdate ν g y i * W i j)) * gν y) μ := fun j i ↦ by
    have hupd_meas : Measurable (fun y ↦ densityBayesUpdate ν g y) := by
      rw [measurable_pi_iff]; intro k
      have hpt : (fun y ↦ densityBayesUpdate ν g y k) = fun y ↦ (ν k * g k y) / gν y := by
        ext y; simp [densityBayesUpdate, gν, (hgν_pos y).ne']
      rw [hpt]
      exact (measurable_const.mul (hg_meas k)).div
        (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hg_meas l))
    have hmeas : Measurable (fun y ↦
        (densityBayesUpdate ν g y i * W i j) *
          Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
            (densityBayesUpdate ν g y i * W i j)) * gν y) := by
      have hf1 : Measurable (fun y ↦ densityBayesUpdate ν g y i * W i j) :=
        ((measurable_pi_apply i).comp hupd_meas).mul measurable_const
      have hf2 : Measurable (fun y ↦ ∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) :=
        Finset.measurable_sum Finset.univ fun i' _ ↦
          ((measurable_pi_apply i').comp hupd_meas).mul measurable_const
      exact (hf1.mul (Real.measurable_log.comp (hf2.div hf1))).mul
        (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hg_meas l))
    refine hgν_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hgνy := hgν_pos y
    have hνy := isProbVec_densityBayesUpdate hν hg_pos y
    set p := densityBayesUpdate ν g y i * W i j
    set q := ∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j
    have hp0 : 0 ≤ p := mul_nonneg (hνy.1 i) (hW0 i j)
    have hpq : p ≤ q := Finset.single_le_sum
      (fun i' _ ↦ mul_nonneg (hνy.1 i') (hW0 i' j)) (Finset.mem_univ i)
    have hq1 : q ≤ 1 := by
      calc q ≤ ∑ i' : Fin m, densityBayesUpdate ν g y i' * 1 :=
            Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_left
              (hW1 i' ▸ Finset.single_le_sum (fun j' _ ↦ hW0 i' j') (Finset.mem_univ j)) (hνy.1 i')
        _ = 1 := by simp [hνy.2]
    have hbound : |p * Real.log (q / p)| ≤ 1 := by
      rcases hp0.eq_or_lt with hp_eq | hp_pos
      · simp [← hp_eq]
      · have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hpq
        have hnn : 0 ≤ p * Real.log (q / p) :=
          mul_nonneg hp_pos.le (Real.log_nonneg ((one_le_div hp_pos).mpr hpq))
        rw [abs_of_nonneg hnn]
        have hlt := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        have hmul := mul_le_mul_of_nonneg_left hlt hp_pos.le
        rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hgνy]
    exact le_trans (mul_le_mul_of_nonneg_right hbound hgνy.le) (by linarith)
  have hsum_int : ∫ y, posteriorCondEnt W (densityBayesUpdate ν g y) * gν y ∂μ =
      ∑ j : Fin m, ∑ i : Fin m, ∫ y, (densityBayesUpdate ν g y i * W i j) *
        Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
          (densityBayesUpdate ν g y i * W i j)) * gν y ∂μ := by
    simp_rw [posteriorCondEnt, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hterm_int j i]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun i _ ↦ hterm_int j i
  rw [hsum_int, posteriorCondEnt]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  set A := ν i * W i j
  set B := ∑ i' : Fin m, ν i' * W i' j
  have hA0 : 0 ≤ A := mul_nonneg (hν.1 i) (hW0 i j)
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · have hzero : ∀ y, densityBayesUpdate ν g y i * W i j = 0 := fun y ↦ by
      have hupd : densityBayesUpdate ν g y i * W i j = A * g i y / gν y := by
        simp [densityBayesUpdate, gν, (hgν_pos y).ne', A]; ring
      rw [hupd, ← hA_eq, zero_mul, zero_div]
    simp [← hA_eq, hzero]
  · have hAB : A ≤ B := Finset.single_le_sum
      (fun i' _ ↦ mul_nonneg (hν.1 i') (hW0 i' j)) (Finset.mem_univ i)
    have hB_pos : 0 < B := lt_of_lt_of_le hA_pos hAB
    set b : E → ℝ := fun y ↦ ∑ i' : Fin m, ν i' * W i' j * g i' y
    have hb_pos : ∀ y, 0 < b y := fun y ↦
      lt_of_lt_of_le (mul_pos hA_pos (hg_pos i y))
        (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (mul_nonneg (hν.1 i') (hW0 i' j))
          (hg_pos i' y).le) (Finset.mem_univ i))
    have hb_int : Integrable b μ :=
      integrable_finsetSum Finset.univ fun i' _ ↦ (hg_int i').const_mul (ν i' * W i' j)
    have hb_mass : ∫ y, b y ∂μ = B := by
      simp_rw [b]
      rw [integral_finsetSum Finset.univ fun i' _ ↦ (hg_int i').const_mul (ν i' * W i' j)]
      simp_rw [integral_const_mul, hg_mass, mul_one]; rfl
    have hpt_le : ∀ y, (densityBayesUpdate ν g y i * W i j) *
        Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
          (densityBayesUpdate ν g y i * W i j)) * gν y ≤
        A * Real.log (B / A) * g i y + (A / B) * b y - A * g i y := fun y ↦ by
      have hgνy := hgν_pos y; have hgiy := hg_pos i y; have hby := hb_pos y
      have hupd_i : densityBayesUpdate ν g y i * W i j = A * g i y / gν y := by
        simp [densityBayesUpdate, gν, hgνy.ne', A]; ring
      have hupd_sum : (∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) = b y / gν y := by
        simp_rw [show ∀ i', densityBayesUpdate ν g y i' * W i' j =
          (ν i' * W i' j * g i' y) / gν y from fun i' ↦ by
            simp [densityBayesUpdate, gν, hgνy.ne']; ring]
        rw [← Finset.sum_div]
      rw [hupd_i, hupd_sum, div_div_div_cancel_right₀ hgνy.ne']
      have hcancel : A * g i y / gν y * Real.log (b y / (A * g i y)) * gν y =
          (A * g i y) * Real.log (b y / (A * g i y)) := by field_simp [hgνy.ne']
      rw [hcancel]
      have hlog_split : Real.log (b y / (A * g i y)) =
          Real.log (B / A) + Real.log ((b y * A) / (B * (A * g i y))) := by
        rw [← Real.log_mul (div_pos hB_pos hA_pos).ne'
          (div_pos (mul_pos hby hA_pos) (mul_pos hB_pos (mul_pos hA_pos hgiy))).ne']
        congr 1; field_simp [hA_pos.ne', hB_pos.ne', hgiy.ne']
      have hlog_ub := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos hby hA_pos) (mul_pos hB_pos (mul_pos hA_pos hgiy)))
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hlog_ub (Real.log (B / A)))
        (mul_pos hA_pos hgiy).le
      rw [hlog_split]
      calc (A * g i y) * (Real.log (B / A) + Real.log (b y * A / (B * (A * g i y))))
          ≤ (A * g i y) * (Real.log (B / A) + (b y * A / (B * (A * g i y)) - 1)) := by
            linarith
        _ = A * Real.log (B / A) * g i y + (A / B) * b y - A * g i y := by
            field_simp [hA_pos.ne', hB_pos.ne', hgiy.ne']; ring
    have hrhs_int : Integrable
        (fun y ↦ A * Real.log (B / A) * g i y + (A / B) * b y - A * g i y) μ :=
      (((hg_int i).const_mul (A * Real.log (B / A))).add (hb_int.const_mul (A / B))).sub
        ((hg_int i).const_mul A)
    calc ∫ y, (densityBayesUpdate ν g y i * W i j) *
            Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
              (densityBayesUpdate ν g y i * W i j)) * gν y ∂μ
        ≤ ∫ y, (A * Real.log (B / A) * g i y + (A / B) * b y - A * g i y) ∂μ :=
          integral_mono (hterm_int j i) hrhs_int hpt_le
      _ = A * Real.log (B / A) := by
          have h1 : ∫ y, (A * Real.log (B / A) * g i y + A / B * b y - A * g i y) ∂μ =
              (∫ y, (A * Real.log (B / A) * g i y + A / B * b y) ∂μ) - ∫ y, A * g i y ∂μ :=
            integral_sub (((hg_int i).const_mul (A * Real.log (B / A))).add
              (hb_int.const_mul (A / B))) ((hg_int i).const_mul A)
          have h2 : ∫ y, (A * Real.log (B / A) * g i y + A / B * b y) ∂μ =
              (∫ y, A * Real.log (B / A) * g i y ∂μ) + ∫ y, A / B * b y ∂μ :=
            integral_add ((hg_int i).const_mul (A * Real.log (B / A)))
              (hb_int.const_mul (A / B))
          rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul,
            hg_mass i, hb_mass, div_mul_cancel₀ _ hB_pos.ne']
          ring

end AdaptiveExperiment

end Papers.arxiv_2609_23558
