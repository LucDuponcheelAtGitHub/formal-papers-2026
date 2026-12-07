module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Multi-Type Branching Diffusions: Foundations, Generators, and Exact Laplace Duality

This module formalizes the foundational definitions, generators, exact Laplace transform duality,
and mutation-rate parameterization for Conrad J. Burden, *Multi-type branching diffusions with
small mutation rates* (`arXiv:2610.05804`), under standard Lean axioms.

## Main declarations

* `IsNormalizedMutationGenerator`,
  `isNormalizedMutationGenerator_iff_maxDepartureRate`,
  `isStochasticMatrix_uniformizedChain_one`, `mutationRateMatrix`,
  `exists_normalizedMutationGenerator_eq`, `IsLeftStationaryDist`:
  normalized mutation generators, discrete-time uniformized transition matrices, rate matrix
  parameterization $\gamma = \frac{1}{2}\theta Q$, and stationary left eigenvectors.
* `multitypeBranchingGen`, `scaledBranchingGen`,
  `laplaceDualOp`: multi-type branching diffusion generator
  $\mathcal{L}_{\mathbf{X}}$, exponentially scaled generator $\mathcal{L}_{\mathbf{Z}}$,
  $d = 1$ and total-population Feller reductions, exponential Laplace duality identity, and
  forward-equation LT-PDE bridge.
* `fellerMu`, `fellerBeta`: Feller Poisson-mean and
  exponential-family scale functions $\mu(t; \alpha)$ and $\beta(t; \alpha)$ with positivity,
  product/inverse identities, derivatives, $\alpha \to 0$ continuity, and $t \to \infty$ limits.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 1 & Section 2, Section 5.1 lines 579–580:
  `IsNormalizedMutationGenerator`, `mutationRateMatrix`,
  `IsLeftStationaryDist`.
* Section 1, Section 2.1: `multitypeBranchingGen`,
  `scaledBranchingGen`, `laplaceDualOp`.
* Section 2: `fellerMu`, `fellerBeta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05804

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Matrix Nat NNReal Topology

/-! ## Section 1: Mutation Rate Matrix Parameterization & Stationary Left Eigenvectors -/


section MutationGenerators

variable {S : Type*} [Fintype S]

/-- A real square matrix `Q : Matrix S S ℝ` is a **normalized mutation generator** if it is a
Markov generator (`Q.IsMarkovGenerator`) with diagonal entries satisfying `-1 ≤ Q i i` for all
`i : S`. -/
def IsNormalizedMutationGenerator (Q : Matrix S S ℝ) : Prop :=
  Q.IsMarkovGenerator ∧ ∀ i, -1 ≤ Q i i

/-- Definitional expansion of `IsNormalizedMutationGenerator`. -/
theorem isNormalizedMutationGenerator_def (Q : Matrix S S ℝ) :
    IsNormalizedMutationGenerator Q ↔ Q.IsMarkovGenerator ∧ ∀ i, -1 ≤ Q i i := Iff.rfl

/-- Logical characterization of `IsNormalizedMutationGenerator`. -/
@[grind =] theorem isNormalizedMutationGenerator_iff {Q : Matrix S S ℝ} :
    IsNormalizedMutationGenerator Q ↔ Q.IsMarkovGenerator ∧ ∀ i, -1 ≤ Q i i := Iff.rfl

/-- Diagonal entries of a normalized mutation generator are nonpositive. -/
theorem IsNormalizedMutationGenerator.diag_nonpos {Q : Matrix S S ℝ}
    (hQ : IsNormalizedMutationGenerator Q) (i : S) : Q i i ≤ 0 :=
  hQ.1.diag_nonpos i

/-- Characterization of `IsNormalizedMutationGenerator` in terms of the maximum departure
rate `Q.maxDepartureRate ≤ 1` on a nonempty finite state space. -/
theorem isNormalizedMutationGenerator_iff_maxDepartureRate [Nonempty S] [DecidableEq S]
    {Q : Matrix S S ℝ} :
    IsNormalizedMutationGenerator Q ↔ Q.IsMarkovGenerator ∧ Q.maxDepartureRate ≤ 1 := by
  rw [isNormalizedMutationGenerator_iff]
  refine ⟨fun ⟨hM, hdiag⟩ ↦ ⟨hM, (Matrix.maxDepartureRate_le_iff Q 1).mpr fun i ↦ ?_⟩,
    fun ⟨hM, hmax⟩ ↦ ⟨hM, fun i ↦ ?_⟩⟩
  · rw [hM.departureRate_eq_neg_diag i]; linarith [hdiag i]
  · have hle := (Matrix.maxDepartureRate_le_iff Q 1).mp hmax i
    rw [hM.departureRate_eq_neg_diag i] at hle; linarith

/-- For any normalized mutation generator `Q`, the unit-rate uniformized chain
`Q.uniformizedChain 1 = 1 + Q` is a row-stochastic matrix. -/
theorem isStochasticMatrix_uniformizedChain_one [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsNormalizedMutationGenerator Q) :
    ProbabilityTheory.IsStochasticMatrix (Q.uniformizedChain 1) :=
  Matrix.isStochasticMatrix_uniformizedChain hQ.1 zero_lt_one fun i ↦ by
    rw [hQ.1.departureRate_eq_neg_diag i]; linarith [hQ.2 i]

/-- A vector `π : S → ℝ` is a **stationary left distribution** of `Q : Matrix S S ℝ` if `π` is
entrywise nonnegative, sums to `1`, and satisfies `π ᵥ* Q = 0`. -/
def IsLeftStationaryDist (Q : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* Q = 0

/-- Definitional expansion of `IsLeftStationaryDist`. -/
theorem isLeftStationaryDist_def (Q : Matrix S S ℝ) (π : S → ℝ) :
    IsLeftStationaryDist Q π ↔ (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* Q = 0 := Iff.rfl

/-- Logical characterization of `IsLeftStationaryDist`. -/
@[grind =] theorem isLeftStationaryDist_iff {Q : Matrix S S ℝ} {π : S → ℝ} :
    IsLeftStationaryDist Q π ↔ (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* Q = 0 := Iff.rfl

/-- Off-diagonal stationary balance identity: for any stationary left distribution `π` of `Q` and
any state `i : S`, `∑ j ∈ Finset.univ.erase i, π j * Q j i = - π i * Q i i`. -/
theorem IsLeftStationaryDist.sum_erase_mul_eq_neg_mul_diag [DecidableEq S]
    {Q : Matrix S S ℝ} {π : S → ℝ} (hπ : IsLeftStationaryDist Q π) (i : S) :
    (∑ j ∈ Finset.univ.erase i, π j * Q j i) = -π i * Q i i := by
  have hrow := congr_fun hπ.2.2 i
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hrow
  have hsplit : π i * Q i i + ∑ j ∈ Finset.univ.erase i, π j * Q j i = 0 := by
    rw [Finset.add_sum_erase _ (fun j ↦ π j * Q j i) (Finset.mem_univ i)]; exact hrow
  linarith

/-- Concrete non-degenerate `Fin 2` asymmetric generator witness with normalized mutation rates and
a unique interior stationary distribution `(2/3, 1/3)`. -/
noncomputable def finTwoAsymmGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (-1 / 3 : ℝ) else 1 / 3)
    else (if j = 0 then 2 / 3 else -2 / 3)

/-- Entrywise evaluation of `finTwoAsymmGenerator`. -/
@[simp, grind =] theorem finTwoAsymmGenerator_apply (i j : Fin 2) :
    finTwoAsymmGenerator i j =
      if i = 0 then (if j = 0 then (-1 / 3 : ℝ) else 1 / 3)
      else (if j = 0 then 2 / 3 else -2 / 3) := by rfl

/-- Non-degenerate `Fin 2` witness: `finTwoAsymmGenerator` is a normalized mutation
generator and `![2 / 3, 1 / 3]` is its stationary left distribution. -/
theorem finTwoAsymmGenerator_witness :
    IsNormalizedMutationGenerator finTwoAsymmGenerator ∧
      IsLeftStationaryDist finTwoAsymmGenerator ![2 / 3, 1 / 3] := by
  refine ⟨⟨⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩,
    ⟨fun i ↦ ?_, ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [finTwoAsymmGenerator_apply]; norm_num
  · fin_cases i <;> norm_num [finTwoAsymmGenerator_apply, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [finTwoAsymmGenerator_apply]
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · ext j; fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, finTwoAsymmGenerator_apply]

end MutationGenerators


section MutationRateMatrix

variable {S : Type*}

/-- Mutation rate matrix parameterization $\gamma = \frac{1}{2}\theta Q$ of Burden. -/
noncomputable def mutationRateMatrix (θ : ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  (θ / 2) • Q

/-- Definitional expansion of `mutationRateMatrix`. -/
theorem mutationRateMatrix_def (θ : ℝ) (Q : Matrix S S ℝ) :
    mutationRateMatrix θ Q = (θ / 2) • Q := by rfl

/-- Entrywise evaluation of `mutationRateMatrix`. -/
@[simp, grind =] theorem mutationRateMatrix_apply (θ : ℝ) (Q : Matrix S S ℝ) (i j : S) :
    mutationRateMatrix θ Q i j = (θ / 2) * Q i j := by rfl

/-- For `0 ≤ θ` and a Markov generator `Q`, `mutationRateMatrix θ Q` is a Markov generator. -/
theorem isMarkovGenerator_mutationRateMatrix [Fintype S] {θ : ℝ} (hθ : 0 ≤ θ)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    (mutationRateMatrix θ Q).IsMarkovGenerator :=
  hQ.smul (div_nonneg hθ zero_le_two)

/-- Converse parameterization existence: for any Markov generator `γ : Matrix S S ℝ` on a nonempty
finite state space and any `θ > 0` with `2 * γ.maxDepartureRate ≤ θ`, setting `Q = (2 / θ) • γ`
gives a normalized mutation generator with `mutationRateMatrix θ Q = γ`. -/
theorem exists_normalizedMutationGenerator_eq [Fintype S] [Nonempty S] [DecidableEq S]
    {γ : Matrix S S ℝ} (hγ : γ.IsMarkovGenerator) {θ : ℝ} (hθ : 0 < θ)
    (hbound : 2 * γ.maxDepartureRate ≤ θ) :
    ∃ Q : Matrix S S ℝ, IsNormalizedMutationGenerator Q ∧ mutationRateMatrix θ Q = γ := by
  refine ⟨(2 / θ) • γ, ⟨hγ.smul (div_nonneg zero_le_two hθ.le), fun i ↦ ?_⟩, ?_⟩
  · have hdep := Matrix.departureRate_le_maxDepartureRate γ i
    rw [hγ.departureRate_eq_neg_diag i] at hdep
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (2 / θ) * γ i i = (2 * γ i i) / θ by ring, le_div_iff₀ hθ]
    linarith
  · ext i j; simp only [mutationRateMatrix_apply, Matrix.smul_apply, smul_eq_mul]; field_simp

end MutationRateMatrix

/-! ## Section 2: Multi-Type Branching Diffusion Generators & Laplace PDE Duality -/

section GeneratorsAndDuality

/-- Generator $\mathcal{L}_{\mathbf{X}}$ of the neutral multi-type branching diffusion: `(1 / 2)
* ∑ i, x i * ∂_i^2 g(x) + α * ∑ i, x i * ∂_i g(x) +
∑ i, ∑ j, γ j i * x j * ∂_i g(x)`. -/
noncomputable def multitypeBranchingGen {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, x i * coordPartial i (coordPartial i g) x +
    α * ∑ i, x i * coordPartial i g x +
    ∑ i, ∑ j, γ j i * x j * coordPartial i g x

/-- Definitional expansion of `multitypeBranchingGen`. -/
theorem multitypeBranchingGen_def {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    multitypeBranchingGen α γ g = fun x ↦
      (1 / 2 : ℝ) * ∑ i, x i * coordPartial i (coordPartial i g) x +
        α * ∑ i, x i * coordPartial i g x +
        ∑ i, ∑ j, γ j i * x j * coordPartial i g x := by rfl

/-- Pointwise evaluation of `multitypeBranchingGen`. -/
@[simp, grind =] theorem multitypeBranchingGen_apply {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multitypeBranchingGen α γ g x =
      (1 / 2 : ℝ) * ∑ i, x i * coordPartial i (coordPartial i g) x +
        α * ∑ i, x i * coordPartial i g x +
        ∑ i, ∑ j, γ j i * x j * coordPartial i g x := by rfl

/-- Bridge to `ProbabilityTheory.multivariateDiffusionGenerator`: `multitypeBranchingGen α γ`
coincides with the multivariate diffusion generator having drift
`x ↦ (i ↦ α * x i + ∑ j, γ j i * x j)` and diagonal diffusion matrix
`x ↦ Matrix.diagonal x`. -/
theorem multitypeBranchingGen_eq_multivariateDiffusionGenerator {d : ℕ} (α : ℝ)
    (γ : Matrix (Fin d) (Fin d) ℝ) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multitypeBranchingGen α γ g x =
      multivariateDiffusionGenerator (fun y i ↦ α * y i + ∑ j, γ j i * y j)
        (fun y ↦ Matrix.diagonal y) g x := by
  rw [multitypeBranchingGen_apply, multivariateDiffusionGenerator_apply]
  have h1 : (∑ i : Fin d, (α * x i + ∑ j : Fin d, γ j i * x j) * coordPartial i g x) =
      α * ∑ i : Fin d, x i * coordPartial i g x +
        ∑ i : Fin d, ∑ j : Fin d, γ j i * x j * coordPartial i g x := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have h2 : (∑ i : Fin d, ∑ j : Fin d,
      Matrix.diagonal x i j * coordPartial i (coordPartial j g) x) =
      ∑ i : Fin d, x i * coordPartial i (coordPartial i g) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [Matrix.diagonal_apply_ne x (Ne.symm hji), zero_mul]) (by simp), Matrix.diagonal_apply_eq]
  rw [h1, h2]; ring

/-- Every `1 × 1` Markov generator on `Fin 1` is identically zero. -/
theorem eq_zero_of_isMarkovGenerator_fin_one {γ : Matrix (Fin 1) (Fin 1) ℝ}
    (hγ : γ.IsMarkovGenerator) : γ = 0 := by
  ext i j; fin_cases i; fin_cases j; simpa using hγ.row_sum 0

private lemma coordPartial_comp_eval {d : ℕ} (i k : Fin d) (h : ℝ → ℝ) (x : Fin d → ℝ) :
    coordPartial i (fun y ↦ h (y k)) x = if i = k then deriv h (x k) else 0 := by
  rw [coordPartial_eq_deriv_update]
  by_cases hik : i = k
  · subst hik; simp
  · have hc : (fun t : ℝ ↦ h (Function.update x i t k)) = fun _ ↦ h (x k) :=
      funext fun t ↦ by simp [Ne.symm hik]
    simp [hc, hik]

/-- One-dimensional (`d = 1`) reduction: for any Markov generator `γ : Matrix (Fin 1) (Fin 1) ℝ`,
`multitypeBranchingGen α γ` applied to `x ↦ h (x 0)` equals the 1D Feller diffusion generator
`diffusionGenerator (fun u ↦ α * u) id h (x 0)`. -/
theorem multitypeBranchingGen_fin_one_eq_diffusionGenerator {α : ℝ}
    {γ : Matrix (Fin 1) (Fin 1) ℝ} (hγ : γ.IsMarkovGenerator) (h : ℝ → ℝ) (x : Fin 1 → ℝ) :
    multitypeBranchingGen α γ (fun y ↦ h (y 0)) x =
      diffusionGenerator (fun u ↦ α * u) id h (x 0) := by
  rw [eq_zero_of_isMarkovGenerator_fin_one hγ, multitypeBranchingGen_apply,
    diffusionGenerator_apply]
  have h1 : coordPartial (0 : Fin 1) (fun y ↦ h (y 0)) = fun y ↦ deriv h (y 0) := by
    ext y; simpa using coordPartial_comp_eval (0 : Fin 1) (0 : Fin 1) h y
  have h2 : coordPartial (0 : Fin 1) (coordPartial (0 : Fin 1) (fun y ↦ h (y 0))) x =
      deriv (deriv h) (x 0) := by
    rw [h1]; simpa using coordPartial_comp_eval (0 : Fin 1) (0 : Fin 1) (deriv h) x
  simp only [Fin.sum_univ_one, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, id_eq]
  rw [congr_fun h1 x, h2]; ring

/-- Total-population Feller projection (neutrality): for any `d : ℕ`, any Markov generator `γ`,
and any observable `h : ℝ → ℝ`, `multitypeBranchingGen α γ` acting on the total-population
observable `x ↦ h (∑ i, x i)` equals `diffusionGenerator (fun s ↦ α * s) id h (∑ i, x i)`. -/
theorem multitypeBranchingGen_sum_eq_diffusionGenerator {d : ℕ} (α : ℝ)
    {γ : Matrix (Fin d) (Fin d) ℝ} (hγ : γ.IsMarkovGenerator) (h : ℝ → ℝ) (x : Fin d → ℝ) :
    multitypeBranchingGen α γ (fun y ↦ h (∑ k, y k)) x =
      diffusionGenerator (fun s ↦ α * s) id h (∑ k, x k) := by
  have hsum_upd : ∀ (i : Fin d) (y : Fin d → ℝ) (t : ℝ),
      (∑ k, Function.update y i t k) = (∑ k, y k) - y i + t := fun i y t ↦ by
    have h1 : (∑ k, Function.update y i t k) = t + ∑ k ∈ Finset.univ.erase i, y k := by
      rw [← Finset.add_sum_erase _ (fun k ↦ Function.update y i t k) (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    have h2 : y i + ∑ k ∈ Finset.univ.erase i, y k = ∑ k, y k :=
      Finset.add_sum_erase _ y (Finset.mem_univ i)
    linarith
  have hc1 : ∀ i : Fin d, coordPartial i (fun y ↦ h (∑ k, y k)) =
      fun y ↦ deriv h (∑ k, y k) := fun i ↦ funext fun y ↦ by
    rw [coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ h (∑ k, Function.update y i t k)) =
        fun t ↦ h ((∑ k, y k) - y i + t) := funext fun t ↦ by rw [hsum_upd]
    rw [heq, deriv_comp_const_add h ((∑ k, y k) - y i) (y i)]; ring_nf
  have hc2 : ∀ i : Fin d, coordPartial i (coordPartial i (fun y ↦ h (∑ k, y k))) x =
      deriv (deriv h) (∑ k, x k) := fun i ↦ by
    rw [hc1 i, coordPartial_eq_deriv_update]
    have heq : (fun t : ℝ ↦ deriv h (∑ k, Function.update x i t k)) =
        fun t ↦ deriv h ((∑ k, x k) - x i + t) := funext fun t ↦ by rw [hsum_upd]
    rw [heq, deriv_comp_const_add (deriv h) ((∑ k, x k) - x i) (x i)]; ring_nf
  rw [multitypeBranchingGen_apply, diffusionGenerator_apply]
  have hmut : (∑ i : Fin d, ∑ j : Fin d,
      γ j i * x j * coordPartial i (fun y ↦ h (∑ k, y k)) x) = 0 := by
    simp_rw [hc1, ← Finset.sum_mul]
    have hsum0 : (∑ i : Fin d, ∑ j : Fin d, γ j i * x j) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hγ.row_sum j, zero_mul]
    rw [hsum0, zero_mul]
  rw [hmut, add_zero]
  have hs1 : (∑ i : Fin d, x i * coordPartial i (fun y ↦ h (∑ k, y k)) x) =
      (∑ k, x k) * deriv h (∑ k, x k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc1 i]
  have hs2 : (∑ i : Fin d, x i * coordPartial i (coordPartial i (fun y ↦ h (∑ k, y k))) x) =
      (∑ k, x k) * deriv (deriv h) (∑ k, x k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc2 i]
  rw [hs1, hs2]
  dsimp only [id]
  ring

/-- Generator $\mathcal{L}_{\mathbf{Z}}$ of the exponentially scaled process
$\mathbf{Z}(t) = e^{-\alpha t}\mathbf{X}(t)$:
`(1 / 2) * exp (-α * t) * ∑ i, z i * ∂_i^2 g(z) + ∑ i, ∑ j, γ j i * z j * ∂_i g(z)`. -/
noncomputable def scaledBranchingGen {d : ℕ} (α t : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-α * t) * ∑ i, z i * coordPartial i (coordPartial i g) z +
    ∑ i, ∑ j, γ j i * z j * coordPartial i g z

/-- Definitional expansion of `scaledBranchingGen`. -/
theorem scaledBranchingGen_def {d : ℕ} (α t : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    scaledBranchingGen α t γ g = fun z ↦
      (1 / 2 : ℝ) * Real.exp (-α * t) * ∑ i, z i * coordPartial i (coordPartial i g) z +
        ∑ i, ∑ j, γ j i * z j * coordPartial i g z := by rfl

/-- Pointwise evaluation of `scaledBranchingGen`. -/
@[simp, grind =] theorem scaledBranchingGen_apply {d : ℕ} (α t : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    scaledBranchingGen α t γ g z =
      (1 / 2 : ℝ) * Real.exp (-α * t) * ∑ i, z i * coordPartial i (coordPartial i g) z +
        ∑ i, ∑ j, γ j i * z j * coordPartial i g z := by rfl

private lemma coordPartial_const_mul_fn {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ c * f y) x = c * coordPartial i f x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, deriv_const_mul_field]

/-- Intertwining between $\mathcal{L}_{\mathbf{X}}$ and $\mathcal{L}_{\mathbf{Z}}$ under the
exponential scaling $\mathbf{z} = e^{-\alpha t}\mathbf{x}$: acting on
$x \mapsto g(e^{-\alpha t} x)$ equals $\mathcal{L}_{\mathbf{Z}}(g)(e^{-\alpha t} x)$ plus the
drift term $\alpha \sum_i z_i \partial_i g(z)$ absorbed by the time-rescaling derivative. -/
theorem multitypeBranchingGen_comp_exp_smul {d : ℕ} (α t : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multitypeBranchingGen α γ (fun y ↦ g (Real.exp (-α * t) • y)) x =
      scaledBranchingGen α t γ g (Real.exp (-α * t) • x) +
        α * ∑ i, (Real.exp (-α * t) • x) i * coordPartial i g (Real.exp (-α * t) • x) := by
  set c : ℝ := Real.exp (-α * t)
  have hc1 : ∀ i : Fin d, coordPartial i (fun y ↦ g (c • y)) =
      fun y ↦ c * coordPartial i g (c • y) := fun i ↦ funext fun y ↦ by
    rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
    have heq : (fun s : ℝ ↦ g (c • Function.update y i s)) =
        fun s : ℝ ↦ (fun u : ℝ ↦ g (Function.update (c • y) i u)) (c * s) :=
      funext fun s ↦ congrArg g <| funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rw [heq, deriv_comp_mul_left c (fun u ↦ g (Function.update (c • y) i u)) (y i)]
    simp [Pi.smul_apply, smul_eq_mul]
  have hc2 : ∀ i : Fin d, coordPartial i (coordPartial i (fun y ↦ g (c • y))) x =
      c ^ 2 * coordPartial i (coordPartial i g) (c • x) := fun i ↦ by
    rw [hc1 i, coordPartial_const_mul_fn i c (fun y ↦ coordPartial i g (c • y)) x]
    rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
    have heq : (fun s : ℝ ↦ coordPartial i g (c • Function.update x i s)) =
        fun s : ℝ ↦ (fun u : ℝ ↦ coordPartial i g (Function.update (c • x) i u)) (c * s) :=
      funext fun s ↦ congrArg (coordPartial i g) <| funext fun j ↦ by
        by_cases hj : j = i <;> simp [hj]
    rw [heq, deriv_comp_mul_left c (fun u ↦ coordPartial i g (Function.update (c • x) i u)) (x i)]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [multitypeBranchingGen_apply, scaledBranchingGen_apply]
  have hsec : (∑ i : Fin d, x i * coordPartial i (coordPartial i (fun y ↦ g (c • y))) x) =
      c * ∑ i : Fin d, (c • x) i * coordPartial i (coordPartial i g) (c • x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc2 i]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hfirst : (∑ i : Fin d, x i * coordPartial i (fun y ↦ g (c • y)) x) =
      ∑ i : Fin d, (c • x) i * coordPartial i g (c • x) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hc1 i]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hmut : (∑ i : Fin d, ∑ j : Fin d, γ j i * x j * coordPartial i (fun y ↦ g (c • y)) x) =
      ∑ i : Fin d, ∑ j : Fin d, γ j i * (c • x) j * coordPartial i g (c • x) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hc1 i]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsec, hfirst, hmut]; ring

/-- Dual Laplace-transform differential operator:
`-(1 / 2) * exp (-α * t) * ∑ i, (φ i) ^ 2 * ∂_i ζ(φ) + ∑ i, ∑ j, γ j i * φ i * ∂_j ζ(φ)`. -/
noncomputable def laplaceDualOp {d : ℕ} (α t : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (ζ : (Fin d → ℝ) → ℝ) (phi : Fin d → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.exp (-α * t) * ∑ i, (phi i) ^ 2 * coordPartial i ζ phi +
    ∑ i, ∑ j, γ j i * phi i * coordPartial j ζ phi

/-- Definitional expansion of `laplaceDualOp`. -/
theorem laplaceDualOp_def {d : ℕ} (α t : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (ζ : (Fin d → ℝ) → ℝ) :
    laplaceDualOp α t γ ζ = fun phi ↦
      -(1 / 2 : ℝ) * Real.exp (-α * t) * ∑ i, (phi i) ^ 2 * coordPartial i ζ phi +
        ∑ i, ∑ j, γ j i * phi i * coordPartial j ζ phi := by rfl

/-- Pointwise evaluation of `laplaceDualOp`. -/
@[simp, grind =] theorem laplaceDualOp_apply {d : ℕ} (α t : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (ζ : (Fin d → ℝ) → ℝ) (phi : Fin d → ℝ) :
    laplaceDualOp α t γ ζ phi =
      -(1 / 2 : ℝ) * Real.exp (-α * t) * ∑ i, (phi i) ^ 2 * coordPartial i ζ phi +
        ∑ i, ∑ j, γ j i * phi i * coordPartial j ζ phi := by rfl

private lemma coordPartial_exp_neg_dotProduct_right {d : ℕ} (i : Fin d) (phi z : Fin d → ℝ) :
    coordPartial i (fun w ↦ Real.exp (-dotProduct phi w)) z =
      -phi i * Real.exp (-dotProduct phi z) := by
  rw [coordPartial_eq_deriv_update]
  have hdot : ∀ s : ℝ, -dotProduct phi (Function.update z i s) =
      (-dotProduct phi z + phi i * z i) + (-phi i) * s := fun s ↦ by
    simp only [dotProduct]
    have h1 : (∑ k : Fin d, phi k * Function.update z i s k) =
        phi i * s + ∑ k ∈ Finset.univ.erase i, phi k * z k := by
      rw [← Finset.add_sum_erase _ (fun k ↦ phi k * Function.update z i s k) (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    have h2 : phi i * z i + ∑ k ∈ Finset.univ.erase i, phi k * z k = ∑ k : Fin d, phi k * z k :=
      Finset.add_sum_erase _ (fun k ↦ phi k * z k) (Finset.mem_univ i)
    linarith
  have heq : (fun s : ℝ ↦ Real.exp (-dotProduct phi (Function.update z i s))) =
      fun s ↦ Real.exp (-dotProduct phi z + phi i * z i) * Real.exp ((-phi i) * s) :=
    funext fun s ↦ by rw [hdot s, Real.exp_add]
  rw [heq, deriv_const_mul_field]
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp ((-phi i) * s))
      (Real.exp ((-phi i) * z i) * (-phi i)) (z i) := by
    simpa using ((hasDerivAt_id (z i)).const_mul (-phi i)).exp
  rw [hd.deriv]
  calc Real.exp (-(phi ⬝ᵥ z) + phi i * z i) * (Real.exp (-phi i * z i) * -phi i)
    _ = -phi i * (Real.exp (-(phi ⬝ᵥ z) + phi i * z i) * Real.exp (-phi i * z i)) := by ring
    _ = -phi i * Real.exp (-(phi ⬝ᵥ z)) := by rw [← Real.exp_add]; congr 2; ring

private lemma coordPartial_exp_neg_dotProduct_left {d : ℕ} (i : Fin d) (phi z : Fin d → ℝ) :
    coordPartial i (fun psi ↦ Real.exp (-dotProduct psi z)) phi =
      -z i * Real.exp (-dotProduct phi z) := by
  have hcomm : (fun psi ↦ Real.exp (-dotProduct psi z)) =
      fun psi ↦ Real.exp (-dotProduct z psi) := funext fun psi ↦ by rw [dotProduct_comm]
  rw [hcomm, coordPartial_exp_neg_dotProduct_right, dotProduct_comm]

/-- Exact exponential duality identity (Burden Section 2.1, unnumbered display before
Eq. (7)): applying `scaledBranchingGen α t γ` in `z` to `z ↦ exp (-phi ⬝ᵥ z)` equals
applying `laplaceDualOp α t γ` in `phi` to `psi ↦ exp (-psi ⬝ᵥ z)`. -/
theorem scaledBranchingGen_exp_eq_laplaceDualOp {d : ℕ} (α t : ℝ)
    (γ : Matrix (Fin d) (Fin d) ℝ) (phi z : Fin d → ℝ) :
    scaledBranchingGen α t γ (fun w ↦ Real.exp (-dotProduct phi w)) z =
      laplaceDualOp α t γ (fun psi ↦ Real.exp (-dotProduct psi z)) phi := by
  have hc1 : ∀ i : Fin d, coordPartial i (fun w ↦ Real.exp (-dotProduct phi w)) =
      fun w ↦ -phi i * Real.exp (-dotProduct phi w) := fun i ↦ funext fun w ↦
    coordPartial_exp_neg_dotProduct_right i phi w
  have hc2 : ∀ i : Fin d,
      coordPartial i (coordPartial i (fun w ↦ Real.exp (-dotProduct phi w))) z =
      (phi i) ^ 2 * Real.exp (-dotProduct phi z) := fun i ↦ by
    rw [hc1 i, coordPartial_const_mul_fn, coordPartial_exp_neg_dotProduct_right]; ring
  rw [scaledBranchingGen_apply, laplaceDualOp_apply]
  have h1 : (∑ i : Fin d,
      z i * coordPartial i (coordPartial i (fun w ↦ Real.exp (-dotProduct phi w))) z) =
      -(∑ i : Fin d, (phi i) ^ 2 *
        coordPartial i (fun psi ↦ Real.exp (-dotProduct psi z)) phi) := by
    simp only [hc2, coordPartial_exp_neg_dotProduct_left]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin d, ∑ j : Fin d,
      γ j i * z j * coordPartial i (fun w ↦ Real.exp (-dotProduct phi w)) z) =
      ∑ i : Fin d, ∑ j : Fin d,
        γ j i * phi i * coordPartial j (fun psi ↦ Real.exp (-dotProduct psi z)) phi := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordPartial_exp_neg_dotProduct_right, coordPartial_exp_neg_dotProduct_left]; ring
  rw [h1, h2]; ring

/-- Forward-equation to Laplace-transform PDE bridge: if
`ζ s psi = ∫ w, exp (-psi ⬝ᵥ w) ∂(ν s)` satisfies the forward Kolmogorov equation on
`g := exp (-phi ⬝ᵥ ·)` at `t` and differentiation under the integral gives
`∂_j (ζ t) phi = ∫ z, (-z j) * exp (-phi ⬝ᵥ z) ∂(ν t)`, then `s ↦ ζ s phi` satisfies
`∂_t ζ = laplaceDualOp α t γ (ζ t)` at `(t, phi)`. -/
theorem hasDerivAt_laplaceTransform_of_forward {d : ℕ} (α t : ℝ)
    (γ : Matrix (Fin d) (Fin d) ℝ) (ν : ℝ → Measure (Fin d → ℝ))
    (ζ : ℝ → (Fin d → ℝ) → ℝ) (phi : Fin d → ℝ)
    (h_fwd : HasDerivAt (fun s ↦ ζ s phi)
      (∫ z, scaledBranchingGen α t γ (fun w ↦ Real.exp (-dotProduct phi w)) z ∂(ν t)) t)
    (h_d1 : ∀ j : Fin d, coordPartial j (ζ t) phi =
      ∫ z, (-z j) * Real.exp (-dotProduct phi z) ∂(ν t))
    (h_int : ∀ j : Fin d, Integrable (fun z ↦ (-z j) * Real.exp (-dotProduct phi z)) (ν t)) :
    HasDerivAt (fun s ↦ ζ s phi) (laplaceDualOp α t γ (ζ t) phi) t := by
  have heq : (∫ z, scaledBranchingGen α t γ (fun w ↦ Real.exp (-dotProduct phi w)) z ∂(ν t)) =
      laplaceDualOp α t γ (ζ t) phi := by
    have hfun : (fun z ↦ scaledBranchingGen α t γ (fun w ↦ Real.exp (-dotProduct phi w)) z) =
        fun z ↦ -(1 / 2 : ℝ) * Real.exp (-α * t) *
            ∑ i : Fin d, (phi i) ^ 2 * ((-z i) * Real.exp (-dotProduct phi z)) +
          ∑ i : Fin d, ∑ j : Fin d,
            γ j i * phi i * ((-z j) * Real.exp (-dotProduct phi z)) := by
      ext z; rw [scaledBranchingGen_exp_eq_laplaceDualOp, laplaceDualOp_apply]
      simp_rw [coordPartial_exp_neg_dotProduct_left]
    rw [hfun, integral_add]
    · rw [integral_const_mul, integral_finsetSum Finset.univ
        (fun i _ ↦ (h_int i).const_mul ((phi i) ^ 2))]
      have hterm1 : (∑ i : Fin d,
          ∫ z, (phi i) ^ 2 * ((-z i) * Real.exp (-dotProduct phi z)) ∂(ν t)) =
          ∑ i : Fin d, (phi i) ^ 2 * coordPartial i (ζ t) phi :=
        Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, h_d1 i]
      have hint2 : ∀ i : Fin d, Integrable (fun z ↦ ∑ j : Fin d, γ j i * phi i *
          ((-z j) * Real.exp (-dotProduct phi z))) (ν t) := fun i ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (h_int j).const_mul (γ j i * phi i)
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hint2 i)]
      have hterm2 : (∑ i : Fin d, ∫ z, ∑ j : Fin d, γ j i * phi i *
            ((-z j) * Real.exp (-dotProduct phi z)) ∂(ν t)) =
          ∑ i : Fin d, ∑ j : Fin d, γ j i * phi i * coordPartial j (ζ t) phi :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finsetSum Finset.univ (fun j _ ↦ (h_int j).const_mul (γ j i * phi i))]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, h_d1 j]
      rw [hterm1, hterm2, laplaceDualOp_apply]
    · exact (integrable_finsetSum Finset.univ fun i _ ↦
        (h_int i).const_mul ((phi i) ^ 2)).const_mul _
    · exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (h_int j).const_mul (γ j i * phi i)
  exact heq ▸ h_fwd

end GeneratorsAndDuality

/-! ## Section 3: Feller 1-Allele Scale Functions $\mu(t; \alpha)$ and $\beta(t; \alpha)$ -/

section FellerScaleFunctions

/-- Feller Poisson-mean scale function $\mu(t; \alpha)$: equals `2 / t` when
`α = 0`, and `2 * α * exp (α * t) / (exp (α * t) - 1)` when `α ≠ 0`. -/
noncomputable def fellerMu (α t : ℝ) : ℝ :=
  if α = 0 then 2 / t else 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1)

/-- Definitional expansion of `fellerMu`. -/
theorem fellerMu_def (α t : ℝ) :
    fellerMu α t =
      if α = 0 then 2 / t else 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1) := by rfl

/-- Evaluation of `fellerMu` at `α = 0`. -/
@[simp, grind =] theorem fellerMu_zero (t : ℝ) : fellerMu 0 t = 2 / t := by
  simp [fellerMu_def]

/-- Evaluation of `fellerMu` when `α ≠ 0`. -/
theorem fellerMu_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    fellerMu α t = 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1) := by
  simp [fellerMu_def, hα]

/-- Feller exponential-family scale function $\beta(t; \alpha)$: equals
`t / 2` when `α = 0`, and `(exp (α * t) - 1) / (2 * α)` when `α ≠ 0`. -/
noncomputable def fellerBeta (α t : ℝ) : ℝ :=
  if α = 0 then t / 2 else (Real.exp (α * t) - 1) / (2 * α)

/-- Definitional expansion of `fellerBeta`. -/
theorem fellerBeta_def (α t : ℝ) :
    fellerBeta α t = if α = 0 then t / 2 else (Real.exp (α * t) - 1) / (2 * α) := by rfl

/-- Evaluation of `fellerBeta` at `α = 0`. -/
@[simp, grind =] theorem fellerBeta_zero (t : ℝ) : fellerBeta 0 t = t / 2 := by
  simp [fellerBeta_def]

/-- Evaluation of `fellerBeta` when `α ≠ 0`. -/
theorem fellerBeta_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    fellerBeta α t = (Real.exp (α * t) - 1) / (2 * α) := by
  simp [fellerBeta_def, hα]

/-- For every `α : ℝ` and `0 < t`, `0 < fellerBeta α t`. -/
theorem fellerBeta_pos (α : ℝ) {t : ℝ} (ht : 0 < t) : 0 < fellerBeta α t := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [fellerBeta_of_ne_zero hα.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos hα ht))) (by linarith)
  · simp [fellerBeta_zero, ht]
  · rw [fellerBeta_of_ne_zero hα.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα ht))) (by linarith)

/-- For every `α : ℝ` and `0 < t`, `0 < fellerMu α t`. -/
theorem fellerMu_pos (α : ℝ) {t : ℝ} (ht : 0 < t) : 0 < fellerMu α t := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [fellerMu_of_ne_zero hα.ne]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα ht)))
  · simp [fellerMu_zero, ht]
  · rw [fellerMu_of_ne_zero hα.ne']
    exact div_pos (mul_pos (by linarith) (Real.exp_pos _))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα ht)))

/-- Exact product identity `fellerMu α t * fellerBeta α t = exp (α * t)` for `0 < t`. -/
theorem fellerMu_mul_fellerBeta (α : ℝ) {t : ℝ} (ht : 0 < t) :
    fellerMu α t * fellerBeta α t = Real.exp (α * t) := by
  by_cases hα : α = 0
  · subst hα; simp only [fellerMu_zero, fellerBeta_zero, zero_mul, Real.exp_zero]; field_simp
  · rw [fellerMu_of_ne_zero hα, fellerBeta_of_ne_zero hα]
    have hne : Real.exp (α * t) - 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hα with h | h
      · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos h ht)).ne
      · exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos h ht)).ne'
    field_simp

/-- Inverse-scale identity `(fellerMu α t)⁻¹ = exp (-α * t) * fellerBeta α t` for `0 < t`. -/
theorem fellerMu_inv (α : ℝ) {t : ℝ} (ht : 0 < t) :
    (fellerMu α t)⁻¹ = Real.exp (-α * t) * fellerBeta α t := by
  have hmul := fellerMu_mul_fellerBeta α ht
  have hb : fellerBeta α t ≠ 0 := (fellerBeta_pos α ht).ne'
  have hexp : Real.exp (-α * t) = (Real.exp (α * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [hexp, ← hmul]; field_simp

/-- Derivative of `t ↦ fellerMu α t` on `t > 0`. -/
theorem hasDerivAt_fellerMu (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fellerMu α) (-(1 / 2 : ℝ) * Real.exp (-α * t) * (fellerMu α t) ^ 2) t := by
  by_cases hα : α = 0
  · subst hα; rw [show fellerMu 0 = fun s ↦ 2 / s from funext fellerMu_zero]
    convert ((hasDerivAt_inv ht.ne').const_mul 2) using 1
    · ext s; ring
    · simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]; field_simp
  · have hpos : Real.exp (α * t) - 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hα with h | h
      · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos h ht)).ne
      · exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos h ht)).ne'
    have hnum : HasDerivAt (fun s ↦ 2 * α * Real.exp (α * s))
        (2 * α * (Real.exp (α * t) * α)) t := by
      simpa using (((hasDerivAt_id t).const_mul α).exp).const_mul (2 * α)
    have hden : HasDerivAt (fun s ↦ Real.exp (α * s) - 1) (Real.exp (α * t) * α) t := by
      simpa using (((hasDerivAt_id t).const_mul α).exp).sub_const 1
    have hquot := (hnum.div hden hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ fellerMu_of_ne_zero hα s)
    convert hquot using 1
    rw [fellerMu_of_ne_zero hα t]
    have hexp : Real.exp (-α * t) = (Real.exp (α * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [hexp]; field_simp; ring

/-- Derivative of `t ↦ (fellerMu α t)⁻¹` is `(1 / 2) * exp (-α * t)` for `0 < t`. -/
theorem hasDerivAt_fellerMu_inv (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (fellerMu α s)⁻¹) ((1 / 2 : ℝ) * Real.exp (-α * t)) t := by
  have hd := (hasDerivAt_fellerMu α ht).inv (fellerMu_pos α ht).ne'
  convert hd using 1
  have hne := (fellerMu_pos α ht).ne'; field_simp

/-- Continuity of `α ↦ fellerBeta α t` at `α = 0` for any `t : ℝ`. -/
theorem tendsto_fellerBeta_zero (t : ℝ) :
    Tendsto (fun α ↦ fellerBeta α t) (𝓝 0) (𝓝 (fellerBeta 0 t)) := by
  rw [fellerBeta_zero]
  have hd : HasDerivAt (fun β : ℝ ↦ Real.exp (β * t) - 1) t 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const t).exp).sub_const 1
  have hslope := hd.tendsto_slope_zero
  have hquot : Tendsto (fun α : ℝ ↦ (Real.exp (α * t) - 1) / (2 * α)) (𝓝[≠] 0) (𝓝 (t / 2)) := by
    have hdiv := hslope.div_const (2 : ℝ)
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
    simp only [smul_eq_mul, zero_add, zero_mul, Real.exp_zero, sub_self, sub_zero]
    field_simp
  have hcongr : Tendsto (fun α : ℝ ↦ fellerBeta α t) (𝓝[≠] 0) (𝓝 (t / 2)) :=
    hquot.congr' (eventually_nhdsWithin_of_forall fun α (hα : α ≠ 0) ↦
      (fellerBeta_of_ne_zero hα t).symm)
  rw [← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
  exact ⟨hcongr, tendsto_pure_left.mpr fun s hs ↦ by
    simpa [fellerBeta_zero] using mem_of_mem_nhds hs⟩

/-- Continuity of `α ↦ fellerMu α t` at `α = 0` for `0 < t`. -/
theorem tendsto_fellerMu_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α ↦ fellerMu α t) (𝓝 0) (𝓝 (fellerMu 0 t)) := by
  have hinv_eq : ∀ α : ℝ, fellerMu α t = Real.exp (α * t) / fellerBeta α t := fun α ↦
    eq_div_of_mul_eq (fellerBeta_pos α ht).ne' (fellerMu_mul_fellerBeta α ht)
  simp_rw [hinv_eq]
  have hnum : Tendsto (fun α : ℝ ↦ Real.exp (α * t)) (𝓝 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun α : ℝ ↦ Real.exp (α * t)).continuousAt
      (x := (0 : ℝ))).tendsto
  have hdiv : Tendsto (fun α : ℝ ↦ Real.exp (α * t) / fellerBeta α t) (𝓝 0)
      (𝓝 (1 / fellerBeta 0 t)) :=
    hnum.div (tendsto_fellerBeta_zero t) (by rw [fellerBeta_zero]; linarith)
  simpa [fellerBeta_zero, fellerMu_zero, div_div_eq_mul_div] using hdiv

/-- Supercritical (`α > 0`) large-time limit of `fellerMu α t`:
`fellerMu α t → 2 * α` as `t → ∞`. -/
theorem tendsto_fellerMu_atTop_of_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fellerMu α) atTop (𝓝 (2 * α)) := by
  have heq : fellerMu α = fun t ↦ 2 * α / (1 - Real.exp (-α * t)) := funext fun t ↦ by
    rw [fellerMu_of_ne_zero hα.ne']
    have hmul : Real.exp (α * t) * (1 - Real.exp (-α * t)) = Real.exp (α * t) - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero]
    rw [← hmul]; have hexp : Real.exp (α * t) ≠ 0 := (Real.exp_pos _).ne'; field_simp
  rw [heq]
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hden : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-α * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp0
  have hdiv : Tendsto (fun t : ℝ ↦ 2 * α / (1 - Real.exp (-α * t))) atTop
      (𝓝 (2 * α / (1 - 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  simpa using hdiv

/-- Supercritical (`α > 0`) extinction probability limit
(`exp (-x₀ * fellerMu α t) → exp (-2 * α * x₀)` as `t → ∞`, line 115). -/
theorem tendsto_fellerExtinctionProb_atTop_of_pos {α : ℝ} (hα : 0 < α) (x₀ : ℝ) :
    Tendsto (fun t ↦ Real.exp (-x₀ * fellerMu α t)) atTop (𝓝 (Real.exp (-2 * α * x₀))) :=
  Real.continuous_exp.continuousAt.tendsto.comp <| by
    convert (tendsto_fellerMu_atTop_of_pos hα).const_mul (-x₀) using 2; ring

/-- Subcritical (`α < 0`) large-time decay of `fellerMu α t → 0` as `t → ∞`. -/
theorem tendsto_fellerMu_atTop_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fellerMu α) atTop (𝓝 0) := by
  have heq : fellerMu α = fun t ↦ 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1) :=
    funext fun t ↦ fellerMu_of_ne_zero hα.ne t
  rw [heq]
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα)
  have hden : Tendsto (fun t : ℝ ↦ Real.exp (α * t) - 1) atTop (𝓝 (0 - 1)) :=
    hexp0.sub tendsto_const_nhds
  have hdiv : Tendsto (fun t : ℝ ↦ 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1)) atTop
      (𝓝 (2 * α * 0 / (0 - 1))) :=
    (hexp0.const_mul (2 * α)).div hden (by norm_num)
  simpa using hdiv

/-- Subcritical (`α < 0`) scale limit `fellerBeta α t → 1 / (2 * |α|)` as `t → ∞` (line 119). -/
theorem tendsto_fellerBeta_atTop_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fellerBeta α) atTop (𝓝 (1 / (2 * |α|))) := by
  have heq : fellerBeta α = fun t ↦ (Real.exp (α * t) - 1) / (2 * α) :=
    funext fun t ↦ fellerBeta_of_ne_zero hα.ne t
  rw [heq]
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα)
  rw [show 1 / (2 * |α|) = (0 - 1) / (2 * α) by rw [abs_of_neg hα]; ring]
  exact (hexp0.sub tendsto_const_nhds).div tendsto_const_nhds (by linarith)

end FellerScaleFunctions

end Papers.arxiv_2610_05804
