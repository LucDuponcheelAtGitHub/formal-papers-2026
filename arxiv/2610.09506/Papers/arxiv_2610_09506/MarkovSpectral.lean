module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.ReversibleSpectral

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Finite Reversible Markov Operators, Dirichlet Energy, and Variational Spectral Gaps

This module develops the $\ell^2(\pi)$ inner-product, variance, Dirichlet-energy, and variational
spectral-gap background from `v4.tex` (`arXiv:2610.09506`), built on top of the canonical matrix
and probability-vector carriers in `PaperLib.Probability.MarkovChain.FiniteMixing`,
`PaperLib.Probability.MarkovChain.RelaxationTime`, and
`PaperLib.Probability.MarkovChain.ReversibleSpectral`:

1. **Weighted norms, variance, and Dirichlet energy**:
   `weightedNormSq`, `euclidNormSq`, `probExpect`, `probVar`, `dirichletEnergy`, and the quadratic
   identity $\mathcal{E}_{\mathbf{Q}}(f, f) = \langle f, (\mathbf{I} - \mathbf{Q}) f \rangle_\pi$.
2. **Variational characterizations of $1 - \lambda_2(\mathbf{Q})$**:
   `spectral_gap_variational_var`, `spectral_gap_variational_mean_zero`, the Poincaré inequality
   `spectralGap_mul_probVar_le_dirichletEnergy`, and the Rayleigh converse criteria
   `le_one_sub_secondEigenvalue_of_poincare` and `secondEigenvalue_le_of_meanZero_rayleigh`.
3. **Positive semidefinite Markov operators**:
   `IsPSDMarkov`, spectral nonnegativity `nonneg_of_mem_spectrum_of_isPSDMarkov`, and diagonal
   laziness criterion `isPSDMarkov_of_diag_ge_half`.

## Main declarations

- `Papers.arxiv_2610_09506.weightedNormSq`, `Papers.arxiv_2610_09506.probExpect`,
  `Papers.arxiv_2610_09506.probVar`, `Papers.arxiv_2610_09506.dirichletEnergy`,
  `Papers.arxiv_2610_09506.dirichletEnergy_eq_l2Inner_sub`.
- `Papers.arxiv_2610_09506.spectral_gap_variational_var`,
  `Papers.arxiv_2610_09506.spectral_gap_variational_mean_zero`.
- `Papers.arxiv_2610_09506.IsPSDMarkov`,
  `Papers.arxiv_2610_09506.nonneg_of_mem_spectrum_of_isPSDMarkov`,
  `Papers.arxiv_2610_09506.isPSDMarkov_of_diag_ge_half`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{sec:background}`, `\label{eq:spectral-gap-variational-characterization-2}`:
    weighted $\ell^2(\pi)$ norms, variance, Dirichlet energy, and variational characterizations of
    $1 - \lambda_2(\mathbf{Q})$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Weighted Norms, Variance, and Dirichlet Energy -/

section WeightedL2
variable {Y : Type*} [Fintype Y]

/-- Squared weighted $\ell^2(h)$ norm $\|f\|_h^2 = \sum_{x \in \mathcal{Y}} h(x) f(x)^2$. -/
def weightedNormSq (h f : Y → ℝ) : ℝ := ∑ x : Y, h x * f x ^ 2

@[grind =]
lemma weightedNormSq_def (h f : Y → ℝ) : weightedNormSq h f = ∑ x : Y, h x * f x ^ 2 := by
  unfold weightedNormSq; rfl

/-- Connection between `weightedNormSq` and `ProbabilityTheory.l2Inner`. -/
lemma weightedNormSq_eq_l2Inner (h f : Y → ℝ) :
    weightedNormSq h f = l2Inner h f f := by
  rw [weightedNormSq_def, l2Inner_def]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma weightedNormSq_nonneg {h : Y → ℝ} (hh : ∀ x, 0 ≤ h x) (f : Y → ℝ) :
    0 ≤ weightedNormSq h f := by
  rw [weightedNormSq_def]
  exact sum_nonneg fun x _ ↦ mul_nonneg (hh x) (sq_nonneg (f x))

@[simp]
lemma weightedNormSq_zero (h : Y → ℝ) : weightedNormSq h 0 = 0 := by
  simp [weightedNormSq_def]

lemma weightedNormSq_smul (h : Y → ℝ) (c : ℝ) (f : Y → ℝ) :
    weightedNormSq h (c • f) = c ^ 2 * weightedNormSq h f := by
  simp only [weightedNormSq_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma weightedNormSq_eq_zero_iff {h : Y → ℝ} (hh : ∀ x, 0 < h x) {f : Y → ℝ} :
    weightedNormSq h f = 0 ↔ f = 0 := by
  rw [weightedNormSq_def, sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg (hh x).le (sq_nonneg _)]
  refine ⟨fun hz ↦ funext fun x ↦ ?_, fun hf x _ ↦ by simp [hf]⟩
  have hmul := hz x (mem_univ x)
  rcases mul_eq_zero.mp hmul with h0 | hf0
  · exact absurd h0 (hh x).ne'
  · exact sq_eq_zero_iff.mp hf0

lemma weightedNormSq_pos_of_ne_zero {h : Y → ℝ} (hh : ∀ x, 0 < h x) {f : Y → ℝ} (hf : f ≠ 0) :
    0 < weightedNormSq h f :=
  lt_of_le_of_ne (weightedNormSq_nonneg (fun x ↦ (hh x).le) f)
    (fun heq ↦ hf ((weightedNormSq_eq_zero_iff hh).mp heq.symm))

/-- Ordinary unweighted squared $\ell^2$ norm $\|f\|_2^2 = \sum_{x \in \mathcal{Y}} f(x)^2$. -/
def euclidNormSq (f : Y → ℝ) : ℝ := ∑ x : Y, f x ^ 2

@[grind =]
lemma euclidNormSq_def (f : Y → ℝ) : euclidNormSq f = ∑ x : Y, f x ^ 2 := by
  unfold euclidNormSq; rfl

lemma euclidNormSq_nonneg (f : Y → ℝ) : 0 ≤ euclidNormSq f := by
  rw [euclidNormSq_def]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expectation $\mathbb{E}_{x \sim \mu}[f(x)] = \sum_{x \in \mathcal{Y}} \mu(x) f(x)$ of a
real-valued function on a finite space. -/
def probExpect (μ f : Y → ℝ) : ℝ := ∑ x : Y, μ x * f x

@[grind =]
lemma probExpect_def (μ f : Y → ℝ) : probExpect μ f = ∑ x : Y, μ x * f x := by
  unfold probExpect; rfl

lemma probExpect_eq_l2Inner_one (μ f : Y → ℝ) :
    probExpect μ f = l2Inner μ f (fun _ ↦ 1) := by
  simp [probExpect_def, l2Inner_def]

lemma probExpect_const {μ : Y → ℝ} (hμ : IsProbDist μ) (c : ℝ) :
    probExpect μ (fun _ ↦ c) = c := by
  rw [probExpect_def, ← sum_mul, hμ.sum_eq_one, one_mul]

lemma probExpect_add (μ f g : Y → ℝ) :
    probExpect μ (f + g) = probExpect μ f + probExpect μ g := by
  simp only [probExpect_def, Pi.add_apply, mul_add, sum_add_distrib]

lemma probExpect_sub (μ f g : Y → ℝ) :
    probExpect μ (f - g) = probExpect μ f - probExpect μ g := by
  simp only [probExpect_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma probExpect_smul (μ : Y → ℝ) (c : ℝ) (f : Y → ℝ) :
    probExpect μ (c • f) = c * probExpect μ f := by
  simp only [probExpect_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma probExpect_mono {μ f g : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hfg : ∀ x, f x ≤ g x) :
    probExpect μ f ≤ probExpect μ g := by
  rw [probExpect_def, probExpect_def]
  exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (hμ x)

/-- Variance $\mathrm{Var}_{x \sim \mu}(f(x)) = \sum_{x \in \mathcal{Y}} \mu(x)
(f(x) - \mathbb{E}_{y \sim \mu}[f(y)])^2$. -/
def probVar (μ f : Y → ℝ) : ℝ :=
  ∑ x : Y, μ x * (f x - probExpect μ f) ^ 2

@[grind =]
lemma probVar_def (μ f : Y → ℝ) :
    probVar μ f = ∑ x : Y, μ x * (f x - probExpect μ f) ^ 2 := by
  unfold probVar; rfl

lemma probVar_nonneg {μ : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : Y → ℝ) :
    0 ≤ probVar μ f := by
  rw [probVar_def]
  exact sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (sq_nonneg _)

@[simp]
lemma probVar_zero (μ : Y → ℝ) : probVar μ 0 = 0 := by
  simp [probVar_def, probExpect_def]

/-- Variance equals the second moment minus the squared expectation for any probability law. -/
theorem probVar_eq_weightedNormSq_sub_sq {μ : Y → ℝ} (hμ : IsProbDist μ) (f : Y → ℝ) :
    probVar μ f = weightedNormSq μ f - (probExpect μ f) ^ 2 := by
  set m := probExpect μ f
  calc probVar μ f
      = ∑ x : Y, (μ x * f x ^ 2 - 2 * m * (μ x * f x) + m ^ 2 * μ x) := by
        rw [probVar_def]; exact sum_congr rfl fun x _ ↦ by ring
    _ = weightedNormSq μ f - 2 * m * probExpect μ f + m ^ 2 * ∑ x : Y, μ x := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
          weightedNormSq_def, probExpect_def]
    _ = weightedNormSq μ f - m ^ 2 := by
        rw [hμ.sum_eq_one]; change weightedNormSq μ f - 2 * m * m + m ^ 2 * 1 = _; ring

lemma probVar_le_weightedNormSq {μ : Y → ℝ} (hμ : IsProbDist μ) (f : Y → ℝ) :
    probVar μ f ≤ weightedNormSq μ f := by
  rw [probVar_eq_weightedNormSq_sub_sq hμ]; linarith [sq_nonneg (probExpect μ f)]

lemma probVar_eq_weightedNormSq_of_mean_zero {μ : Y → ℝ} (hμ : IsProbDist μ) {f : Y → ℝ}
    (hf : probExpect μ f = 0) :
    probVar μ f = weightedNormSq μ f := by
  rw [probVar_eq_weightedNormSq_sub_sq hμ, hf, sq, mul_zero, sub_zero]

lemma probVar_add_const {μ : Y → ℝ} (hμ : IsProbDist μ) (f : Y → ℝ) (c : ℝ) :
    probVar μ (fun x ↦ f x + c) = probVar μ f := by
  have hexp : probExpect μ (fun x ↦ f x + c) = probExpect μ f + c := by
    change probExpect μ (f + fun _ ↦ c) = _
    rw [probExpect_add, probExpect_const hμ]
  simp only [probVar_def, hexp]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma probVar_sub_const {μ : Y → ℝ} (hμ : IsProbDist μ) (f : Y → ℝ) (c : ℝ) :
    probVar μ (fun x ↦ f x - c) = probVar μ f := by
  simpa [sub_eq_add_neg] using probVar_add_const hμ f (-c)

/-- Double-sum formula $\mathrm{Var}_{x \sim \mu}(f(x)) =
\frac{1}{2} \sum_{x, y} \mu(x) \mu(y) (f(x) - f(y))^2$ for a probability distribution $\mu$. -/
theorem probVar_eq_half_sum_sq_sub {μ : Y → ℝ} (hμ : IsProbDist μ) (f : Y → ℝ) :
    probVar μ f = (1 / 2 : ℝ) * ∑ x : Y, ∑ y : Y, μ x * μ y * (f x - f y) ^ 2 := by
  have ht1 : ∑ x : Y, ∑ y : Y, μ x * f x ^ 2 * μ y = weightedNormSq μ f := by
    calc ∑ x : Y, ∑ y : Y, μ x * f x ^ 2 * μ y
        = ∑ x : Y, (μ x * f x ^ 2) * ∑ y : Y, μ y :=
          sum_congr rfl fun x _ ↦ (mul_sum ..).symm
      _ = weightedNormSq μ f := by
          rw [hμ.sum_eq_one, weightedNormSq_def]
          exact sum_congr rfl fun _ _ ↦ mul_one _
  have ht2 : ∑ x : Y, ∑ y : Y, μ x * (μ y * f y ^ 2) = weightedNormSq μ f := by
    calc ∑ x : Y, ∑ y : Y, μ x * (μ y * f y ^ 2)
        = (∑ x : Y, μ x) * ∑ y : Y, μ y * f y ^ 2 := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
      _ = weightedNormSq μ f := by rw [hμ.sum_eq_one, one_mul, weightedNormSq_def]
  have ht3 : ∑ x : Y, ∑ y : Y, 2 * (μ x * f x) * (μ y * f y) = 2 * (probExpect μ f) ^ 2 := by
    have hpull2 : ∑ x : Y, 2 * (μ x * f x) = 2 * ∑ x : Y, μ x * f x := (mul_sum ..).symm
    calc ∑ x : Y, ∑ y : Y, 2 * (μ x * f x) * (μ y * f y)
        = ∑ x : Y, (2 * (μ x * f x)) * ∑ y : Y, μ y * f y :=
          sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
      _ = (∑ x : Y, 2 * (μ x * f x)) * ∑ y : Y, μ y * f y :=
          (sum_mul univ (fun x ↦ 2 * (μ x * f x)) (∑ y : Y, μ y * f y)).symm
      _ = (2 * ∑ x : Y, μ x * f x) * ∑ y : Y, μ y * f y := by rw [hpull2]
      _ = 2 * (probExpect μ f) ^ 2 := by rw [probExpect_def]; ring
  have hexp : ∑ x : Y, ∑ y : Y, μ x * μ y * (f x - f y) ^ 2 =
      2 * weightedNormSq μ f - 2 * (probExpect μ f) ^ 2 := by
    calc ∑ x : Y, ∑ y : Y, μ x * μ y * (f x - f y) ^ 2
        = ∑ x : Y, ∑ y : Y, (μ x * f x ^ 2 * μ y + μ x * (μ y * f y ^ 2) -
            2 * (μ x * f x) * (μ y * f y)) :=
          sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ x : Y, ∑ y : Y, μ x * f x ^ 2 * μ y) +
            (∑ x : Y, ∑ y : Y, μ x * (μ y * f y ^ 2)) -
            ∑ x : Y, ∑ y : Y, 2 * (μ x * f x) * (μ y * f y) := by
          simp only [sum_sub_distrib, sum_add_distrib]
      _ = 2 * weightedNormSq μ f - 2 * (probExpect μ f) ^ 2 := by rw [ht1, ht2, ht3]; ring
  rw [hexp, probVar_eq_weightedNormSq_sub_sq hμ]; ring

/-- Cauchy–Schwarz inequality $|\langle f, g \rangle_\pi| \le \|f\|_\pi \|g\|_\pi$ for
nonnegative weights $\pi$. -/
theorem abs_l2Inner_le_sqrt_weightedNormSq {π : Y → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : Y → ℝ) :
    |l2Inner π f g| ≤ Real.sqrt (weightedNormSq π f) * Real.sqrt (weightedNormSq π g) := by
  rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ]
  set u : EuclideanSpace ℝ Y := WithLp.toLp 2 (fun x ↦ √(π x) * f x)
  set v : EuclideanSpace ℝ Y := WithLp.toLp 2 (fun x ↦ √(π x) * g x)
  have hu : ‖u‖ = Real.sqrt (weightedNormSq π f) := by
    rw [weightedNormSq_eq_l2Inner, Matrix.l2Inner_eq_inner_mul_sqrt hπ,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]
  have hv : ‖v‖ = Real.sqrt (weightedNormSq π g) := by
    rw [weightedNormSq_eq_l2Inner, Matrix.l2Inner_eq_inner_mul_sqrt hπ,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  rw [← hu, ← hv]
  exact abs_real_inner_le_norm u v

/-- Dirichlet energy $\mathcal{E}_{\mathbf{Q}}(f, f) =
\frac{1}{2} \sum_{x, y \in \mathcal{Y}} \pi(x) \mathbf{Q}(x, y) (f(x) - f(y))^2$. -/
noncomputable def dirichletEnergy (π : Y → ℝ) (Q : Matrix Y Y ℝ) (f : Y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Y, ∑ y : Y, π x * Q x y * (f x - f y) ^ 2

@[grind =]
lemma dirichletEnergy_def (π : Y → ℝ) (Q : Matrix Y Y ℝ) (f : Y → ℝ) :
    dirichletEnergy π Q f =
      (1 / 2 : ℝ) * ∑ x : Y, ∑ y : Y, π x * Q x y * (f x - f y) ^ 2 := by
  unfold dirichletEnergy; rfl

lemma dirichletEnergy_nonneg {π : Y → ℝ} {Q : Matrix Y Y ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (f : Y → ℝ) :
    0 ≤ dirichletEnergy π Q f := by
  rw [dirichletEnergy_def]
  exact mul_nonneg (by norm_num) <| sum_nonneg fun x _ ↦
    sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (hπ x) (hQ x y)) (sq_nonneg _)

@[simp]
lemma dirichletEnergy_const (π : Y → ℝ) (Q : Matrix Y Y ℝ) (c : ℝ) :
    dirichletEnergy π Q (fun _ ↦ c) = 0 := by
  simp [dirichletEnergy_def]

lemma dirichletEnergy_add_const (π : Y → ℝ) (Q : Matrix Y Y ℝ) (f : Y → ℝ) (c : ℝ) :
    dirichletEnergy π Q (fun x ↦ f x + c) = dirichletEnergy π Q f := by
  simp only [dirichletEnergy_def]
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma dirichletEnergy_sub_const (π : Y → ℝ) (Q : Matrix Y Y ℝ) (f : Y → ℝ) (c : ℝ) :
    dirichletEnergy π Q (fun x ↦ f x - c) = dirichletEnergy π Q f := by
  simpa [sub_eq_add_neg] using dirichletEnergy_add_const π Q f (-c)

lemma dirichletEnergy_smul (π : Y → ℝ) (Q : Matrix Y Y ℝ) (c : ℝ) (f : Y → ℝ) :
    dirichletEnergy π Q (c • f) = c ^ 2 * dirichletEnergy π Q f := by
  simp only [dirichletEnergy_def, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (c ^ 2), mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- For any stochastic matrix $\mathbf{Q}$ with stationary measure $\pi$, the Dirichlet energy
equals $\langle f, (\mathbf{I} - \mathbf{Q}) f \rangle_\pi = \|f\|_\pi^2 - \langle f, \mathbf{Q} f
\rangle_\pi$. -/
theorem dirichletEnergy_eq_l2Inner_sub {π : Y → ℝ} {Q : Matrix Y Y ℝ}
    (hQ : IsStochasticMatrix Q) (hstat : IsStationaryMeasure Q π) (f : Y → ℝ) :
    dirichletEnergy π Q f = l2Inner π f (f - Q *ᵥ f) := by
  have h1 : ∑ x : Y, ∑ y : Y, π x * Q x y * f x ^ 2 = weightedNormSq π f := by
    calc ∑ x : Y, ∑ y : Y, π x * Q x y * f x ^ 2
        = ∑ x : Y, (π x * f x ^ 2) * ∑ y : Y, Q x y :=
          sum_congr rfl fun x _ ↦ by rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
      _ = weightedNormSq π f := by
          rw [weightedNormSq_def]
          exact sum_congr rfl fun x _ ↦ by rw [hQ.row_sum x, mul_one]
  have h2 : ∑ x : Y, ∑ y : Y, π x * Q x y * f y ^ 2 = weightedNormSq π f := by
    rw [sum_comm]
    calc ∑ y : Y, ∑ x : Y, π x * Q x y * f y ^ 2
        = ∑ y : Y, (∑ x : Y, π x * Q x y) * f y ^ 2 :=
          sum_congr rfl fun y _ ↦ by rw [sum_mul]
      _ = weightedNormSq π f := by
          rw [weightedNormSq_def]
          refine sum_congr rfl fun y _ ↦ ?_
          have hy := congrFun hstat y
          simp only [Matrix.vecMul, dotProduct] at hy
          rw [hy]
  have h3 : ∑ x : Y, ∑ y : Y, π x * Q x y * (2 * f x * f y) = 2 * l2Inner π f (Q *ᵥ f) := by
    rw [l2Inner_def, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have hmv : (Q *ᵥ f) x = ∑ y : Y, Q x y * f y := rfl
    rw [hmv, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  calc dirichletEnergy π Q f
      = (1 / 2 : ℝ) * (∑ x : Y, ∑ y : Y, π x * Q x y * f x ^ 2 +
          ∑ x : Y, ∑ y : Y, π x * Q x y * f y ^ 2 -
          ∑ x : Y, ∑ y : Y, π x * Q x y * (2 * f x * f y)) := by
        rw [dirichletEnergy_def, ← sum_add_distrib, ← sum_sub_distrib]
        congr 1; exact sum_congr rfl fun x _ ↦ by
          rw [← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun y _ ↦ by ring
    _ = weightedNormSq π f - l2Inner π f (Q *ᵥ f) := by rw [h1, h2, h3]; ring
    _ = l2Inner π f (f - Q *ᵥ f) := by
        rw [weightedNormSq_eq_l2Inner, l2Inner_def, l2Inner_def, l2Inner_def, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by simp [Pi.sub_apply]; ring

theorem dirichletEnergy_eq_weightedNormSq_sub {π : Y → ℝ} {Q : Matrix Y Y ℝ}
    (hQ : IsStochasticMatrix Q) (hstat : IsStationaryMeasure Q π) (f : Y → ℝ) :
    dirichletEnergy π Q f = weightedNormSq π f - l2Inner π f (Q *ᵥ f) := by
  rw [dirichletEnergy_eq_l2Inner_sub hQ hstat, weightedNormSq_eq_l2Inner]
  simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

end WeightedL2

/-! ### 2. Variational Characterizations of the Spectral Gap -/

section VariationalGap
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Rayleigh quotient bound $\langle f, \mathbf{Q} f \rangle_\pi \le \lambda_2(\mathbf{Q})
\|f\|_\pi^2$ for every $\pi$-centered function $f$ on a finite space with at least two states. -/
theorem l2Inner_mulVec_le_secondEigenvalue [Nontrivial Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {f : Y → ℝ}
    (hf : probExpect π f = 0) :
    l2Inner π f (Q *ᵥ f) ≤ Q.secondEigenvalue * weightedNormSq π f := by
  have hf_inner : l2Inner π f (fun _ ↦ 1) = 0 := by rwa [← probExpect_eq_l2Inner_one]
  set v : EuclideanSpace ℝ Y := WithLp.toLp 2 (fun x ↦ √(π x) * f x)
  have hv_mem : v ∈ Matrix.meanZeroSubmodule π :=
    (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mpr hf_inner
  let w : Matrix.meanZeroSubmodule π := ⟨v, hv_mem⟩
  let b := Matrix.meanZeroEigenvectorBasis hQ hrev hπ
  let T := Matrix.symmetrizedMarkovRestrict hQ hrev hπ
  have hQv : WithLp.toLp 2 (fun x ↦ √(π x) * (Q *ᵥ f) x) = (T w : EuclideanSpace ℝ Y) := by
    rw [Matrix.coe_symmetrizedMarkovRestrict_apply]
    ext x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.symmetrizedMarkov_apply,
      PiLp.toLp_apply, mul_sum, v, w]
    exact sum_congr rfl fun y _ ↦ by
      have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
      field_simp [hsy]
  have hinner_eq : l2Inner π f (Q *ᵥ f) = ⟪w, T w⟫ := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f (Q *ᵥ f), hQv]
    rfl
  have hnorm_eq : weightedNormSq π f = ‖w‖ ^ 2 := by
    rw [weightedNormSq_eq_l2Inner, Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f f,
      real_inner_self_eq_norm_sq]
    rfl
  have hexp_w : w = ∑ j, ⟪b j, w⟫ • b j := (b.sum_repr' w).symm
  have hTw : T w = ∑ j, (Matrix.meanZeroEigenvalues hQ hrev hπ j * ⟪b j, w⟫) • b j := by
    conv_lhs => rw [hexp_w, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.apply_meanZeroEigenvectorBasis hQ hrev hπ j, smul_smul, mul_comm]
  have hquad : ⟪w, T w⟫ = ∑ j, Matrix.meanZeroEigenvalues hQ hrev hπ j * ⟪b j, w⟫ ^ 2 := by
    rw [hTw, inner_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, real_inner_comm w (b j)]
    ring
  have hparseval : ‖w‖ ^ 2 = ∑ j, ⟪b j, w⟫ ^ 2 := by
    have h := b.sum_inner_mul_inner w w
    rw [real_inner_self_eq_norm_sq] at h
    simpa [sq, real_inner_comm w] using h.symm
  rw [hinner_eq, hnorm_eq, hquad, hparseval,
    Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hQ hrev hπ_prob hπ, mul_sum]
  refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (le_sup' (Matrix.meanZeroEigenvalues hQ hrev hπ) (mem_univ j)) (sq_nonneg _)

/-- Attainment of $\lambda_2(\mathbf{Q})$ by a nonzero $\pi$-centered eigenfunction on a nontrivial
state space. -/
theorem exists_meanZero_eigenvector_eq_secondEigenvalue [Nontrivial Y]
    {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    ∃ f : Y → ℝ, f ≠ 0 ∧ probExpect π f = 0 ∧ Q *ᵥ f = Q.secondEigenvalue • f := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (Matrix.meanZeroFin_nonempty hπ_prob)
    (Matrix.meanZeroEigenvalues hQ hrev hπ)
  set u : EuclideanSpace ℝ Y := (Matrix.meanZeroEigenvectorBasis hQ hrev hπ j : EuclideanSpace ℝ Y)
  have hmul (x : Y) : √(π x) * (u x / √(π x)) = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  refine ⟨fun x ↦ u x / √(π x), fun hf ↦ ?_, ?_, ?_⟩
  · have hu0 : u = 0 := by
      ext x; rw [← hmul x, congrFun hf x, Pi.zero_apply, mul_zero]; rfl
    have hnorm : ‖u‖ = 1 :=
      (Matrix.meanZeroEigenvectorBasis hQ hrev hπ).orthonormal.norm_eq_one j
    simp [hu0] at hnorm
  · rw [probExpect_eq_l2Inner_one]
    refine (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg _).mp ?_
    rw [show (WithLp.toLp 2 (fun x ↦ √(π x) * (u x / √(π x))) : EuclideanSpace ℝ Y) = u by
      ext x; exact hmul x]
    exact (Matrix.meanZeroEigenvectorBasis hQ hrev hπ j).2
  · rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hQ hrev hπ_prob hπ, hj,
      Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
    exact Matrix.mulVec_meanZeroEigenvectorBasis hQ hrev hπ j

/-- Poincaré inequality $(1 - \lambda_2(\mathbf{Q})) \mathrm{Var}_\pi(f) \le
\mathcal{E}_{\mathbf{Q}}(f, f)$ for any reversible Markov kernel on at least two states. -/
theorem spectralGap_mul_probVar_le_dirichletEnergy [Nontrivial Y]
    {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (f : Y → ℝ) :
    (1 - Q.secondEigenvalue) * probVar π f ≤ dirichletEnergy π Q f := by
  set g : Y → ℝ := fun x ↦ f x - probExpect π f
  have hg_mean : probExpect π g = 0 := by
    change probExpect π (f - fun _ ↦ probExpect π f) = 0
    rw [probExpect_sub, probExpect_const hπ_prob, sub_self]
  have hvar : probVar π f = weightedNormSq π g := by
    rw [← probVar_sub_const hπ_prob f (probExpect π f)]
    exact probVar_eq_weightedNormSq_of_mean_zero hπ_prob hg_mean
  have henergy : dirichletEnergy π Q f = dirichletEnergy π Q g :=
    (dirichletEnergy_sub_const π Q f (probExpect π f)).symm
  rw [hvar, henergy, dirichletEnergy_eq_weightedNormSq_sub hQ (hrev.isStationaryMeasure hQ)]
  linarith [l2Inner_mulVec_le_secondEigenvalue hQ hrev hπ_prob hπ hg_mean]

/-- Converse Rayleigh criterion: if $\gamma \, \mathrm{Var}_\pi(f) \le \mathcal{E}_{\mathbf{Q}}(f,
f)$ for every $f$, then $\gamma \le 1 - \lambda_2(\mathbf{Q})$. -/
theorem le_one_sub_secondEigenvalue_of_poincare [Nontrivial Y]
    {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {γ : ℝ}
    (hγ : ∀ f : Y → ℝ, γ * probVar π f ≤ dirichletEnergy π Q f) :
    γ ≤ 1 - Q.secondEigenvalue := by
  obtain ⟨f, hf_ne, hf_mean, hf_eig⟩ :=
    exists_meanZero_eigenvector_eq_secondEigenvalue hQ hrev hπ_prob hπ
  have hnorm_pos : 0 < weightedNormSq π f := weightedNormSq_pos_of_ne_zero hπ hf_ne
  have hvar : probVar π f = weightedNormSq π f :=
    probVar_eq_weightedNormSq_of_mean_zero hπ_prob hf_mean
  have henergy : dirichletEnergy π Q f = (1 - Q.secondEigenvalue) * weightedNormSq π f := by
    rw [dirichletEnergy_eq_weightedNormSq_sub hQ (hrev.isStationaryMeasure hQ), hf_eig,
      l2Inner_comm, l2Inner_smul_left, ← weightedNormSq_eq_l2Inner]
    ring
  have hineq := hγ f
  rw [hvar, henergy] at hineq
  exact le_of_mul_le_mul_right hineq hnorm_pos

/-- Converse centered Rayleigh criterion: if $\langle f, \mathbf{Q} f \rangle_\pi \le \beta
\|f\|_\pi^2$ for every nonzero $\pi$-centered $f$, then $\lambda_2(\mathbf{Q}) \le \beta$. -/
theorem secondEigenvalue_le_of_meanZero_rayleigh [Nontrivial Y]
    {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {β : ℝ}
    (hβ : ∀ f : Y → ℝ, f ≠ 0 → probExpect π f = 0 →
      l2Inner π f (Q *ᵥ f) ≤ β * weightedNormSq π f) :
    Q.secondEigenvalue ≤ β := by
  obtain ⟨f, hf_ne, hf_mean, hf_eig⟩ :=
    exists_meanZero_eigenvector_eq_secondEigenvalue hQ hrev hπ_prob hπ
  have hnorm_pos : 0 < weightedNormSq π f := weightedNormSq_pos_of_ne_zero hπ hf_ne
  have hineq := hβ f hf_ne hf_mean
  rw [hf_eig, l2Inner_comm, l2Inner_smul_left, ← weightedNormSq_eq_l2Inner] at hineq
  exact le_of_mul_le_mul_right hineq hnorm_pos

/-- First variational characterization of the spectral gap:
$1 - \lambda_2(\mathbf{Q}) = \inf_{f : \mathrm{Var}_\pi(f) > 0}
\frac{\mathcal{E}_{\mathbf{Q}}(f, f)}{\mathrm{Var}_\pi(f)}$. -/
theorem spectral_gap_variational_var [Nontrivial Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    1 - Q.secondEigenvalue =
      sInf ((fun f : Y → ℝ ↦ dirichletEnergy π Q f / probVar π f) ''
        {f : Y → ℝ | 0 < probVar π f}) := by
  obtain ⟨f₀, hf₀_ne, hf₀_mean, hf₀_eig⟩ :=
    exists_meanZero_eigenvector_eq_secondEigenvalue hQ hrev hπ_prob hπ
  have hf₀_var_eq : probVar π f₀ = weightedNormSq π f₀ :=
    probVar_eq_weightedNormSq_of_mean_zero hπ_prob hf₀_mean
  have hf₀_pos : 0 < probVar π f₀ := hf₀_var_eq ▸ weightedNormSq_pos_of_ne_zero hπ hf₀_ne
  have hf₀_val : dirichletEnergy π Q f₀ / probVar π f₀ = 1 - Q.secondEigenvalue := by
    rw [hf₀_var_eq, dirichletEnergy_eq_weightedNormSq_sub hQ (hrev.isStationaryMeasure hQ),
      hf₀_eig, l2Inner_comm, l2Inner_smul_left, ← weightedNormSq_eq_l2Inner,
      show weightedNormSq π f₀ - Q.secondEigenvalue * weightedNormSq π f₀ =
        (1 - Q.secondEigenvalue) * weightedNormSq π f₀ by ring,
      mul_div_cancel_right₀ _ (hf₀_var_eq ▸ hf₀_pos).ne']
  have hbdd : BddBelow ((fun f : Y → ℝ ↦ dirichletEnergy π Q f / probVar π f) ''
      {f : Y → ℝ | 0 < probVar π f}) := by
    refine ⟨1 - Q.secondEigenvalue, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (le_div_iff₀ hf).mpr (spectralGap_mul_probVar_le_dirichletEnergy hQ hrev hπ_prob hπ f)
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨f₀, hf₀_pos, rfl⟩⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (le_div_iff₀ hf).mpr (spectralGap_mul_probVar_le_dirichletEnergy hQ hrev hπ_prob hπ f)
  · exact hf₀_val ▸ csInf_le hbdd ⟨f₀, hf₀_pos, rfl⟩

/-- Second variational characterization of the spectral gap:
$1 - \lambda_2(\mathbf{Q}) = \inf_{\mathbb{E}_\pi[f] = 0, f \ne 0}
\frac{\mathcal{E}_{\mathbf{Q}}(f, f)}{\|f\|_\pi^2}$. -/
theorem spectral_gap_variational_mean_zero [Nontrivial Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    1 - Q.secondEigenvalue =
      sInf ((fun f : Y → ℝ ↦ dirichletEnergy π Q f / weightedNormSq π f) ''
        {f : Y → ℝ | probExpect π f = 0 ∧ f ≠ 0}) := by
  obtain ⟨f₀, hf₀_ne, hf₀_mean, hf₀_eig⟩ :=
    exists_meanZero_eigenvector_eq_secondEigenvalue hQ hrev hπ_prob hπ
  have hf₀_pos : 0 < weightedNormSq π f₀ := weightedNormSq_pos_of_ne_zero hπ hf₀_ne
  have hf₀_val : dirichletEnergy π Q f₀ / weightedNormSq π f₀ = 1 - Q.secondEigenvalue := by
    rw [dirichletEnergy_eq_weightedNormSq_sub hQ (hrev.isStationaryMeasure hQ),
      hf₀_eig, l2Inner_comm, l2Inner_smul_left, ← weightedNormSq_eq_l2Inner,
      show weightedNormSq π f₀ - Q.secondEigenvalue * weightedNormSq π f₀ =
        (1 - Q.secondEigenvalue) * weightedNormSq π f₀ by ring,
      mul_div_cancel_right₀ _ hf₀_pos.ne']
  have hlb : ∀ f : Y → ℝ, probExpect π f = 0 ∧ f ≠ 0 →
      1 - Q.secondEigenvalue ≤ dirichletEnergy π Q f / weightedNormSq π f := by
    rintro f ⟨hmean, hne⟩
    rw [le_div_iff₀ (weightedNormSq_pos_of_ne_zero hπ hne),
      ← probVar_eq_weightedNormSq_of_mean_zero hπ_prob hmean]
    exact spectralGap_mul_probVar_le_dirichletEnergy hQ hrev hπ_prob hπ f
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨f₀, ⟨hf₀_mean, hf₀_ne⟩, rfl⟩⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; exact hlb f hf
  · exact hf₀_val ▸ csInf_le ⟨1 - Q.secondEigenvalue, by rintro _ ⟨f, hf, rfl⟩; exact hlb f hf⟩
      ⟨f₀, ⟨hf₀_mean, hf₀_ne⟩, rfl⟩

end VariationalGap

/-! ### 3. Positive Semidefinite Markov Operators -/

section PSDMarkov
variable {Y : Type*} [Fintype Y]

/-- Positive semidefiniteness of a Markov operator with respect to $\langle \cdot, \cdot
\rangle_\pi$: $\langle f, \mathbf{Q} f \rangle_\pi \ge 0$ for all $f \in \mathbb{R}^{\mathcal{Y}}$.
-/
def IsPSDMarkov (π : Y → ℝ) (Q : Matrix Y Y ℝ) : Prop :=
  ∀ f : Y → ℝ, 0 ≤ l2Inner π f (Q *ᵥ f)

@[grind =]
lemma isPSDMarkov_def (π : Y → ℝ) (Q : Matrix Y Y ℝ) :
    IsPSDMarkov π Q = ∀ f : Y → ℝ, 0 ≤ l2Inner π f (Q *ᵥ f) := by
  unfold IsPSDMarkov; rfl

lemma isPSDMarkov_iff (π : Y → ℝ) (Q : Matrix Y Y ℝ) :
    IsPSDMarkov π Q ↔ ∀ f : Y → ℝ, 0 ≤ l2Inner π f (Q *ᵥ f) := by
  rw [isPSDMarkov_def]

/-- The identity Markov operator is positive semidefinite for any nonnegative weight vector. -/
theorem isPSDMarkov_one [DecidableEq Y] {π : Y → ℝ} (hπ : ∀ x, 0 ≤ π x) :
    IsPSDMarkov π (1 : Matrix Y Y ℝ) := by
  rw [isPSDMarkov_iff]
  intro f
  rw [Matrix.one_mulVec, ← weightedNormSq_eq_l2Inner]
  exact weightedNormSq_nonneg hπ f

/-- Every real eigenvalue of a $\pi$-reversible positive semidefinite stochastic matrix is
nonnegative. -/
theorem nonneg_of_mem_spectrum_of_isPSDMarkov [DecidableEq Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, 0 < π x) (hpsd : IsPSDMarkov π Q)
    {r : ℝ} (hr : r ∈ spectrum ℝ Q) :
    0 ≤ r := by
  have _ := hrev
  rw [← Matrix.spectrum_symmetrizedMarkov_real hπ] at hr
  obtain ⟨v, hv_ne, hQv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
  set f : Y → ℝ := fun x ↦ v x / √(π x)
  have hf_ne : f ≠ 0 := by
    intro hf0; apply hv_ne; ext x
    have hs : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
    have hx := congrFun hf0 x
    simp only [f, Pi.zero_apply, div_eq_zero_iff] at hx
    exact hx.resolve_right hs
  have hmul : ∀ x, √(π x) * f x = v x := fun x ↦
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hQf : Q *ᵥ f = r • f := by
    rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]; exact hQv
  have h0 := (isPSDMarkov_iff π Q).mp hpsd f
  rw [hQf, l2Inner_comm, l2Inner_smul_left, ← weightedNormSq_eq_l2Inner] at h0
  exact nonneg_of_mul_nonneg_left h0 (weightedNormSq_pos_of_ne_zero hπ hf_ne)

/-- Any reversible stochastic matrix with holding probabilities $Q(x, x) \ge 1/2$ is positive
semidefinite. -/
theorem isPSDMarkov_of_diag_ge_half {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hrev : IsReversibleMeasure Q π)
    (hπ : ∀ x, 0 ≤ π x) (hdiag : ∀ x : Y, 1 / 2 ≤ Q x x) :
    IsPSDMarkov π Q := by
  classical
  rw [isPSDMarkov_iff]
  intro f
  set R : Matrix Y Y ℝ := (2 : ℝ) • Q - 1
  have hR_nn : ∀ x y : Y, 0 ≤ R x y := fun x y ↦ by
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; linarith [hdiag x]
    · simp only [hxy, ↓reduceIte]; linarith [hQ.nonneg x y]
  have hR_stoch : IsStochasticMatrix R := by
    refine ⟨hR_nn, fun x ↦ ?_⟩
    have hsum : ∑ y : Y, R x y = 2 * (∑ y : Y, Q x y) - ∑ y : Y, (1 : Matrix Y Y ℝ) x y := by
      simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
    have hone : ∑ y : Y, (1 : Matrix Y Y ℝ) x y = 1 := by simp [Matrix.one_apply]
    rw [hsum, hQ.row_sum x, hone]
    ring
  have hR_rev : IsReversibleMeasure R π := fun x y ↦ by
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; ring
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]; linarith [hrev x y]
  have hE_le : dirichletEnergy π R f ≤ 2 * weightedNormSq π f := by
    rw [dirichletEnergy_def]
    have hsq : ∀ x y : Y, (f x - f y) ^ 2 ≤ 2 * f x ^ 2 + 2 * f y ^ 2 :=
      fun x y ↦ by nlinarith [sq_nonneg (f x + f y)]
    have hsum_le : ∑ x : Y, ∑ y : Y, π x * R x y * (f x - f y) ^ 2 ≤
        ∑ x : Y, ∑ y : Y, π x * R x y * (2 * f x ^ 2 + 2 * f y ^ 2) :=
      sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hsq x y) (mul_nonneg (hπ x) (hR_nn x y))
    have ha : ∑ x : Y, ∑ y : Y, π x * R x y * (2 * f x ^ 2) = 2 * weightedNormSq π f := by
      calc ∑ x : Y, ∑ y : Y, π x * R x y * (2 * f x ^ 2)
          = ∑ x : Y, (2 * (π x * f x ^ 2)) * ∑ y : Y, R x y :=
            sum_congr rfl fun x _ ↦ by rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
        _ = ∑ x : Y, 2 * (π x * f x ^ 2) :=
            sum_congr rfl fun x _ ↦ by rw [hR_stoch.row_sum x, mul_one]
        _ = 2 * weightedNormSq π f := by rw [weightedNormSq_def, mul_sum]
    have hb : ∑ x : Y, ∑ y : Y, π x * R x y * (2 * f y ^ 2) = 2 * weightedNormSq π f := by
      rw [sum_comm]
      calc ∑ y : Y, ∑ x : Y, π x * R x y * (2 * f y ^ 2)
          = ∑ y : Y, (∑ x : Y, π x * R x y) * (2 * f y ^ 2) :=
            sum_congr rfl fun y _ ↦ by rw [sum_mul]
        _ = ∑ y : Y, 2 * (π y * f y ^ 2) := sum_congr rfl fun y _ ↦ by
            have hy := congrFun (hR_rev.isStationaryMeasure hR_stoch) y
            simp only [Matrix.vecMul, dotProduct] at hy
            rw [hy]; ring
        _ = 2 * weightedNormSq π f := by rw [weightedNormSq_def, mul_sum]
    have hsum_eq : ∑ x : Y, ∑ y : Y, π x * R x y * (2 * f x ^ 2 + 2 * f y ^ 2) =
        4 * weightedNormSq π f := by
      simp only [mul_add, sum_add_distrib, ha, hb]; ring
    linarith
  have hQR : dirichletEnergy π R f = 2 * weightedNormSq π f - 2 * l2Inner π f (Q *ᵥ f) := by
    rw [dirichletEnergy_eq_weightedNormSq_sub hR_stoch (hR_rev.isStationaryMeasure hR_stoch)]
    have hRf : ∀ x : Y, (R *ᵥ f) x = 2 * (Q *ᵥ f) x - f x := fun x ↦ by
      have hsub := congrFun (Matrix.sub_mulVec ((2 : ℝ) • Q) (1 : Matrix Y Y ℝ) f) x
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
      exact hsub
    have hinner : l2Inner π f (R *ᵥ f) = 2 * l2Inner π f (Q *ᵥ f) - weightedNormSq π f := by
      rw [l2Inner_def, l2Inner_def, weightedNormSq_def, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ ↦ by rw [hRf x]; ring
    linarith
  linarith

end PSDMarkov

end Papers.arxiv_2610_09506
