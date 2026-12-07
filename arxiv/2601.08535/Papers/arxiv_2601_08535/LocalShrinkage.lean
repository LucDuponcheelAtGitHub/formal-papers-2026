module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.EmpiricalEstimator

/-!
# Section III-A & Section VI-A: Local $\ell_2$-Ball Shrinkage Upper Bound

This module formalizes the local $\ell_2$-ball shrinkage (interpolation) upper bound from
Section III-A (equations (10)–(14), Theorem III.1 lines 135–164) and its
proof in Section VI-A (equations (27)–(30) and
lines 321–350) of Haricharan Balasundaram and Andrew
Thangaraj, *"Distribution Estimation with Side Information"* (`arXiv:2601.08535v2`), stated
directly on canonical carriers:

* Closed and open local $\ell_2$-balls `probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ` and
  `probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ` in `EuclideanSpace ℝ (Fin d)`
  (`Convex.probSimplex`, `Convex.probSimplexInt`, `Metric.closedBall`, `‖π₀‖`, `dist π π₀`).
* Pointwise, worst-case, and minimax squared $\ell_2$ risks `estimatorL2Risk`,
  `worstCaseL2Risk`, and `minimaxL2Risk` (`Papers.arxiv_2601_08535.IIDRisk`).
* The shrinkage/interpolation estimator $\hat\pi^{(\mathrm{ip})} = \alpha \hat\pi^{(\mathrm{em})}
  + (1 - \alpha)\pi^{(0)}$ (eq. (13)), its bias-variance decomposition (eq. (28)), the empirical
  risk bound on the local ball (eq. (27)), harmonic-mean minimization (eqs. (29)–(30)), and
  Theorem III.1 (eq. (14)) in both its verbatim regime
  $0 \le \Delta \le \|\pi^{(0)}\|$ and its sharp unconditional clipped form for all $\Delta \ge 0$.

## Main declarations

* `Papers.arxiv_2601_08535.interpEstimator`,
  `Papers.arxiv_2601_08535.interpEstimator_mem_probSimplex`,
  `Papers.arxiv_2601_08535.optimalInterpAlpha`, `Papers.arxiv_2601_08535.clippedInterpAlpha`.
* `Papers.arxiv_2601_08535.worstCaseL2Risk_empiricalEstimator_le_clipped`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_empiricalEstimator_le_of_le_norm`,
  `Papers.arxiv_2601_08535.estimatorL2Risk_interpEstimator_eq`,
  `Papers.arxiv_2601_08535.estimatorL2Risk_interpEstimator`.
* `Papers.arxiv_2601_08535.worstCaseL2Risk_interpEstimator_le_clipped`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_interpEstimator_le_of_le_norm`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_interpEstimator_clipped_le_harmonic`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_interpEstimator_optimal_le_harmonic`.
* `Papers.arxiv_2601_08535.worstCaseL2Risk_interpEstimator_clipped_le`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_le_min_clipped`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_open_le_min_clipped`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_interpEstimator_optimal_le`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_le_min_of_le_norm`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_open_le_min_of_le_norm`.
* `Papers.arxiv_2601_08535.exists_counterexample_thm_ub_unclipped`.

## Source correspondence

* `main.tex`:
  - Section III-A (lines 135–164): eqs. (10)–(14), Theorem III.1.
  - Section VI-A (lines 321–350): eq. (27), eqs. (28)–(30).

## Formalization notes

* **Theorem III.1 (eq. (14)) and Section VI-A eq. (27b)
  (line 330) when $\Delta > \|\pi^{(0)}\|$**: Step (b) of equation
  (27) deduces $\|\pi\|^2 \ge (\|\pi^{(0)}\| - \Delta)^2$ from the reverse triangle inequality
  $\|\pi\| \ge \|\pi^{(0)}\| - \Delta$ for $\pi \in B(\pi^{(0)}, \Delta)$. Squaring
  $\|\pi\| \ge \|\pi^{(0)}\| - \Delta$ requires $\Delta \le \|\pi^{(0)}\|$ so that the
  right-hand side is nonnegative; in general one only has
  $\|\pi\| \ge \max(\|\pi^{(0)}\| - \Delta, 0)$, giving
  $\|\pi\|^2 \ge \max(\|\pi^{(0)}\| - \Delta, 0)^2$. When $\Delta > \|\pi^{(0)}\|$, the
  unclipped bound $(1 - (\|\pi^{(0)}\| - \Delta)^2)/n$ can underestimate the true risk at
  $\pi = \pi^{(0)} \in B(\pi^{(0)}, \Delta)$. We formalize both the verbatim statement under
  `0 ≤ Δ ≤ ‖π₀‖` (`worstCaseL2Risk_interpEstimator_optimal_le`) and the unconditional clipped
  bound for all `0 ≤ Δ` (`worstCaseL2Risk_interpEstimator_clipped_le`), together with a concrete
  counterexample at $d = 9$, $n = 3$, $\pi^{(0)} = \mathrm{Unif}[9]$, $\Delta = 1$
  (`exists_counterexample_thm_ub_unclipped`).
-/

public section

open scoped BigOperators
open Convex

namespace Papers.arxiv_2601_08535

section LocalBallHelpers

/-- Squared distance bound `dist π π₀ ^ 2 ≤ Δ ^ 2` inside a closed ball of radius `Δ`. -/
lemma dist_sq_le_of_mem_closedBall {d : ℕ} {π π₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ}
    (hπ : π ∈ Metric.closedBall π₀ Δ) : dist π π₀ ^ 2 ≤ Δ ^ 2 :=
  pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp hπ) 2

/-- Reverse triangle inequality on a closed ball: `‖π₀‖ - Δ ≤ ‖π‖` whenever
`π ∈ Metric.closedBall π₀ Δ`. -/
lemma sub_le_norm_of_mem_closedBall {d : ℕ} {π π₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ}
    (hπ : π ∈ Metric.closedBall π₀ Δ) : ‖π₀‖ - Δ ≤ ‖π‖ := by
  have h1 : ‖π₀‖ - ‖π‖ ≤ dist π π₀ := by
    rw [dist_comm, dist_eq_norm]
    exact norm_sub_norm_le π₀ π
  linarith [Metric.mem_closedBall.mp hπ]

/-- Unconditional clipped squared-norm lower bound `max (‖π₀‖ - Δ) 0 ^ 2 ≤ ‖π‖ ^ 2` on a closed
ball. -/
lemma sq_max_sub_le_norm_sq_of_mem_closedBall {d : ℕ} {π π₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ}
    (hπ : π ∈ Metric.closedBall π₀ Δ) : max (‖π₀‖ - Δ) 0 ^ 2 ≤ ‖π‖ ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_norm_of_mem_closedBall hπ) (norm_nonneg π)) 2

/-- When `Δ ≤ ‖π₀‖` and `π ∈ Metric.closedBall π₀ Δ`, `(‖π₀‖ - Δ) ^ 2 ≤ ‖π‖ ^ 2`. -/
lemma sq_sub_le_norm_sq_of_mem_closedBall {d : ℕ} {π π₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ}
    (hΔ : Δ ≤ ‖π₀‖) (hπ : π ∈ Metric.closedBall π₀ Δ) : (‖π₀‖ - Δ) ^ 2 ≤ ‖π‖ ^ 2 := by
  have hmax : max (‖π₀‖ - Δ) 0 = ‖π₀‖ - Δ := max_eq_left (sub_nonneg.mpr hΔ)
  simpa [hmax] using sq_max_sub_le_norm_sq_of_mem_closedBall hπ

/-- Worst-case risk on the open-simplex local ball is bounded above by worst-case risk on the
closed-simplex local ball. -/
lemma worstCaseL2Risk_probSimplexInt_le_probSimplex {d n : ℕ}
    (π₀ : EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    worstCaseL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) πhat ≤
      worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) πhat := by
  by_cases hne : (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ).Nonempty
  · exact worstCaseL2Risk_mono
      (Set.inter_subset_inter_left _ (probSimplexInt_subset_probSimplex (Fin d)))
      Set.inter_subset_left hne πhat
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [worstCaseL2Risk_def, hne, Set.image_empty, Real.sSup_empty]
    exact worstCaseL2Risk_nonneg Set.inter_subset_left πhat

end LocalBallHelpers

section ShrinkageUpperBound

/-- The shrinkage (linear interpolation) estimator interpolating between the empirical distribution
`empiricalEstimator` and a prior guess `π₀` with weight `α`. -/
noncomputable def interpEstimator {d n : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x : Fin n → Fin d) : EuclideanSpace ℝ (Fin d) :=
  α • empiricalEstimator x + (1 - α) • π₀

/-- Unfolding formula for `interpEstimator`. -/
lemma interpEstimator_def {d n : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x : Fin n → Fin d) :
    interpEstimator π₀ α x = α • empiricalEstimator x + (1 - α) • π₀ := by rfl

/-- Coordinate evaluation of `interpEstimator`. -/
@[simp, grind =]
lemma interpEstimator_apply {d n : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x : Fin n → Fin d) (i : Fin d) :
    interpEstimator π₀ α x i = α * empiricalEstimator x i + (1 - α) * π₀ i := by rfl

/-- For `n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `α ∈ [0, 1]`, `interpEstimator π₀ α x` lies in
`probSimplex (Fin d)`. -/
lemma interpEstimator_mem_probSimplex {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x : Fin n → Fin d) :
    interpEstimator π₀ α x ∈ probSimplex (Fin d) := by
  rw [interpEstimator_def]
  exact convex_probSimplex (Fin d) (empiricalEstimator_mem_probSimplex hn x) hπ₀ hα₀
    (sub_nonneg.mpr hα₁) (by ring)

/-- Pointwise clipped empirical risk bound on a local $\ell_2$-ball around `π₀`. -/
theorem estimatorL2Risk_empiricalEstimator_le_clipped {d n : ℕ} (hn : 0 < n)
    {π π₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ}
    (hπ : π ∈ probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) :
    estimatorL2Risk (n := n) π empiricalEstimator ≤
      (1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ) := by
  rw [estimatorL2Risk_empiricalEstimator hn hπ.1]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (sq_max_sub_le_norm_sq_of_mem_closedBall hπ.2) 1) (Nat.cast_nonneg n)

/-- Unconditional clipped worst-case empirical risk bound on the closed-simplex local ball. -/
theorem worstCaseL2Risk_empiricalEstimator_le_clipped {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        empiricalEstimator ≤
      (1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ) := by
  rw [worstCaseL2Risk_le_iff Set.inter_subset_left ⟨π₀, hπ₀, Metric.mem_closedBall_self hΔ⟩]
  exact fun _ hπ ↦ estimatorL2Risk_empiricalEstimator_le_clipped hn hπ

/-- Pointwise empirical risk bound on a local $\ell_2$-ball when `Δ ≤ ‖π₀‖`. -/
theorem estimatorL2Risk_empiricalEstimator_le_of_le_norm {d n : ℕ} (hn : 0 < n)
    {π π₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ} (hΔ : Δ ≤ ‖π₀‖)
    (hπ : π ∈ probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) :
    estimatorL2Risk (n := n) π empiricalEstimator ≤
      (1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ) := by
  rw [estimatorL2Risk_empiricalEstimator hn hπ.1]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (sq_sub_le_norm_sq_of_mem_closedBall hΔ hπ.2) 1) (Nat.cast_nonneg n)

/-- Worst-case empirical risk bound on the closed-simplex local ball when `0 ≤ Δ ≤ ‖π₀‖`. -/
theorem worstCaseL2Risk_empiricalEstimator_le_of_le_norm {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        empiricalEstimator ≤
      (1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ) := by
  rw [worstCaseL2Risk_le_iff Set.inter_subset_left ⟨π₀, hπ₀, Metric.mem_closedBall_self hΔ₀⟩]
  exact fun _ hπ ↦ estimatorL2Risk_empiricalEstimator_le_of_le_norm hn hΔ₁ hπ

/-- Bias–variance decomposition of the squared $\ell_2$-risk of `interpEstimator` in terms of the
empirical risk and squared distance to `π₀`. -/
theorem estimatorL2Risk_interpEstimator_eq {d n : ℕ} (hn : 0 < n)
    {π π₀ : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) (α : ℝ) :
    estimatorL2Risk (n := n) π (interpEstimator π₀ α) =
      α ^ 2 * estimatorL2Risk (n := n) π empiricalEstimator +
        (1 - α) ^ 2 * dist π π₀ ^ 2 := by
  rw [estimatorL2Risk_def, estimatorL2Risk_def]
  have hpoint : (fun x : Fin n → Fin d ↦ dist π (interpEstimator π₀ α x) ^ 2) =
      fun x ↦ α ^ 2 * dist π (empiricalEstimator x) ^ 2 +
        2 * α * (1 - α) * (∑ i : Fin d, (π i - empiricalEstimator x i) * (π - π₀) i) +
        (1 - α) ^ 2 * dist π π₀ ^ 2 := by
    ext x
    simp only [dist_sq_eq_sum_sq_sub, interpEstimator_apply, PiLp.sub_apply]
    have h1 : ∀ i : Fin d,
        (π i - (α * empiricalEstimator x i + (1 - α) * π₀ i)) ^ 2 =
          α ^ 2 * (π i - empiricalEstimator x i) ^ 2 +
            (2 * α * (1 - α) * ((π i - empiricalEstimator x i) * (π i - π₀ i)) +
              (1 - α) ^ 2 * (π i - π₀ i) ^ 2) := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hpoint, iidExpect_add, iidExpect_add, iidExpect_const_mul, iidExpect_const_mul,
    iidExpect_sub_empiricalEstimator_mul_const hn hπ (π - π₀), iidExpect_const hπ]
  ring

/-- Exact squared $\ell_2$-risk identity for `interpEstimator`:
`α ^ 2 * ((1 - ‖π‖ ^ 2) / n) + (1 - α) ^ 2 * dist π π₀ ^ 2`. -/
theorem estimatorL2Risk_interpEstimator {d n : ℕ} (hn : 0 < n)
    {π π₀ : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) (α : ℝ) :
    estimatorL2Risk (n := n) π (interpEstimator π₀ α) =
      α ^ 2 * ((1 - ‖π‖ ^ 2) / (n : ℝ)) + (1 - α) ^ 2 * dist π π₀ ^ 2 := by
  rw [estimatorL2Risk_interpEstimator_eq hn hπ α, estimatorL2Risk_empiricalEstimator hn hπ]

/-- Clipped worst-case risk upper bound for `interpEstimator` with arbitrary `α` and `Δ ≥ 0`. -/
theorem worstCaseL2Risk_interpEstimator_le_clipped {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (α : ℝ) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ α) ≤
      α ^ 2 * ((1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ)) + (1 - α) ^ 2 * Δ ^ 2 := by
  rw [worstCaseL2Risk_le_iff Set.inter_subset_left ⟨π₀, hπ₀, Metric.mem_closedBall_self hΔ⟩]
  intro π hπ
  rw [estimatorL2Risk_interpEstimator_eq hn hπ.1 α]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (estimatorL2Risk_empiricalEstimator_le_clipped hn hπ) (sq_nonneg α))
    (mul_le_mul_of_nonneg_left (dist_sq_le_of_mem_closedBall hπ.2) (sq_nonneg (1 - α)))

/-- Unclipped worst-case risk upper bound for `interpEstimator` when `0 ≤ Δ ≤ ‖π₀‖`. -/
theorem worstCaseL2Risk_interpEstimator_le_of_le_norm {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) (α : ℝ) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ α) ≤
      α ^ 2 * ((1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ)) + (1 - α) ^ 2 * Δ ^ 2 := by
  rw [worstCaseL2Risk_le_iff Set.inter_subset_left ⟨π₀, hπ₀, Metric.mem_closedBall_self hΔ₀⟩]
  intro π hπ
  rw [estimatorL2Risk_interpEstimator_eq hn hπ.1 α]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (estimatorL2Risk_empiricalEstimator_le_of_le_norm hn hΔ₁ hπ) (sq_nonneg α))
    (mul_le_mul_of_nonneg_left (dist_sq_le_of_mem_closedBall hπ.2) (sq_nonneg (1 - α)))

/-- Optimal interpolation weight `n * Δ ^ 2 / (n * Δ ^ 2 + (1 - (‖π₀‖ - Δ) ^ 2))`. -/
noncomputable def optimalInterpAlpha {d : ℕ} (n : ℕ) (π₀ : EuclideanSpace ℝ (Fin d))
    (Δ : ℝ) : ℝ :=
  (n : ℝ) * Δ ^ 2 / ((n : ℝ) * Δ ^ 2 + (1 - (‖π₀‖ - Δ) ^ 2))

/-- Unfolding formula for `optimalInterpAlpha`. -/
lemma optimalInterpAlpha_def {d : ℕ} (n : ℕ) (π₀ : EuclideanSpace ℝ (Fin d)) (Δ : ℝ) :
    optimalInterpAlpha n π₀ Δ =
      (n : ℝ) * Δ ^ 2 / ((n : ℝ) * Δ ^ 2 + (1 - (‖π₀‖ - Δ) ^ 2)) := by rfl

/-- Clipped optimal interpolation weight
`n * Δ ^ 2 / (n * Δ ^ 2 + (1 - max (‖π₀‖ - Δ) 0 ^ 2))`. -/
noncomputable def clippedInterpAlpha {d : ℕ} (n : ℕ) (π₀ : EuclideanSpace ℝ (Fin d))
    (Δ : ℝ) : ℝ :=
  (n : ℝ) * Δ ^ 2 / ((n : ℝ) * Δ ^ 2 + (1 - max (‖π₀‖ - Δ) 0 ^ 2))

/-- Unfolding formula for `clippedInterpAlpha`. -/
lemma clippedInterpAlpha_def {d : ℕ} (n : ℕ) (π₀ : EuclideanSpace ℝ (Fin d)) (Δ : ℝ) :
    clippedInterpAlpha n π₀ Δ =
      (n : ℝ) * Δ ^ 2 / ((n : ℝ) * Δ ^ 2 + (1 - max (‖π₀‖ - Δ) 0 ^ 2)) := by rfl

/-- When `Δ ≤ ‖π₀‖`, `clippedInterpAlpha` coincides with `optimalInterpAlpha`. -/
lemma clippedInterpAlpha_eq_optimalInterpAlpha {d : ℕ} (n : ℕ)
    {π₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ} (hΔ : Δ ≤ ‖π₀‖) :
    clippedInterpAlpha n π₀ Δ = optimalInterpAlpha n π₀ Δ := by
  rw [clippedInterpAlpha_def, optimalInterpAlpha_def, max_eq_left (sub_nonneg.mpr hΔ)]

/-- For `π₀ ∈ probSimplex (Fin d)` and `Δ ≥ 0`, `0 ≤ 1 - max (‖π₀‖ - Δ) 0 ^ 2`. -/
lemma sub_sq_max_norm_sub_nonneg {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ 1 - max (‖π₀‖ - Δ) 0 ^ 2 := by
  have h1 : max (‖π₀‖ - Δ) 0 ≤ 1 :=
    max_le (by linarith [norm_le_one_of_mem_probSimplex hπ₀]) zero_le_one
  nlinarith [le_max_right (‖π₀‖ - Δ) 0]

/-- For `π₀ ∈ probSimplex (Fin d)` and `0 ≤ Δ ≤ ‖π₀‖`, `0 ≤ 1 - (‖π₀‖ - Δ) ^ 2`. -/
lemma sub_sq_norm_sub_nonneg {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    0 ≤ 1 - (‖π₀‖ - Δ) ^ 2 := by
  have hmax : max (‖π₀‖ - Δ) 0 = ‖π₀‖ - Δ := max_eq_left (sub_nonneg.mpr hΔ₁)
  simpa [hmax] using sub_sq_max_norm_sub_nonneg hπ₀ hΔ₀

/-- For `π₀ ∈ probSimplex (Fin d)` and `Δ ≥ 0`, `0 ≤ clippedInterpAlpha n π₀ Δ`. -/
lemma clippedInterpAlpha_nonneg {d : ℕ} (n : ℕ) {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ clippedInterpAlpha n π₀ Δ := by
  rw [clippedInterpAlpha_def]
  have h1 : 0 ≤ (n : ℝ) * Δ ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg Δ)
  exact div_nonneg h1 (add_nonneg h1 (sub_sq_max_norm_sub_nonneg hπ₀ hΔ))

/-- For `π₀ ∈ probSimplex (Fin d)` and `Δ ≥ 0`, `clippedInterpAlpha n π₀ Δ ≤ 1`. -/
lemma clippedInterpAlpha_le_one {d : ℕ} (n : ℕ) {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    clippedInterpAlpha n π₀ Δ ≤ 1 := by
  rw [clippedInterpAlpha_def]
  have h1 : 0 ≤ (n : ℝ) * Δ ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg Δ)
  have h2 : 0 ≤ 1 - max (‖π₀‖ - Δ) 0 ^ 2 := sub_sq_max_norm_sub_nonneg hπ₀ hΔ
  exact div_le_one_of_le₀ (le_add_of_nonneg_right h2) (add_nonneg h1 h2)

/-- For `π₀ ∈ probSimplex (Fin d)` and `0 ≤ Δ ≤ ‖π₀‖`, `0 ≤ optimalInterpAlpha n π₀ Δ`. -/
lemma optimalInterpAlpha_nonneg {d : ℕ} (n : ℕ) {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    0 ≤ optimalInterpAlpha n π₀ Δ := by
  rw [← clippedInterpAlpha_eq_optimalInterpAlpha n hΔ₁]
  exact clippedInterpAlpha_nonneg n hπ₀ hΔ₀

/-- For `π₀ ∈ probSimplex (Fin d)` and `0 ≤ Δ ≤ ‖π₀‖`, `optimalInterpAlpha n π₀ Δ ≤ 1`. -/
lemma optimalInterpAlpha_le_one {d : ℕ} (n : ℕ) {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    optimalInterpAlpha n π₀ Δ ≤ 1 := by
  rw [← clippedInterpAlpha_eq_optimalInterpAlpha n hΔ₁]
  exact clippedInterpAlpha_le_one n hπ₀ hΔ₀

/-- For `n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `Δ ≥ 0`, the clipped shrinkage estimator takes
values in `probSimplex (Fin d)`. -/
lemma interpEstimator_clippedInterpAlpha_mem_probSimplex {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (x : Fin n → Fin d) :
    interpEstimator π₀ (clippedInterpAlpha n π₀ Δ) x ∈ probSimplex (Fin d) :=
  interpEstimator_mem_probSimplex hn hπ₀ (clippedInterpAlpha_nonneg n hπ₀ hΔ)
    (clippedInterpAlpha_le_one n hπ₀ hΔ) x

/-- For `n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `0 ≤ Δ ≤ ‖π₀‖`, the optimal shrinkage estimator
takes values in `probSimplex (Fin d)`. -/
lemma interpEstimator_optimalInterpAlpha_mem_probSimplex {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ}
    (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) (x : Fin n → Fin d) :
    interpEstimator π₀ (optimalInterpAlpha n π₀ Δ) x ∈ probSimplex (Fin d) :=
  interpEstimator_mem_probSimplex hn hπ₀ (optimalInterpAlpha_nonneg n hπ₀ hΔ₀ hΔ₁)
    (optimalInterpAlpha_le_one n hπ₀ hΔ₀ hΔ₁) x

/-- Quadratic minimization identity: for `n > 0` and `B, W ≥ 0` with `α = n * B / (n * B + W)`,
`α ^ 2 * (W / n) + (1 - α) ^ 2 * B = B * (W / n) / (B + W / n)`. -/
lemma quad_opt_eq_harmonic {n : ℕ} (hn : 0 < n) {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) :
    ((n : ℝ) * B / ((n : ℝ) * B + W)) ^ 2 * (W / (n : ℝ)) +
        (1 - (n : ℝ) * B / ((n : ℝ) * B + W)) ^ 2 * B =
      B * (W / (n : ℝ)) / (B + W / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hBW : (n : ℝ) * B + W = 0
  · simp [show B = 0 by nlinarith, show W = 0 by nlinarith]
  · have hBW' : B + W / (n : ℝ) ≠ 0 := fun h0 ↦ hBW <| by
      have : (n : ℝ) * (B + W / (n : ℝ)) = 0 := by rw [h0, mul_zero]
      linarith [mul_div_cancel₀ W hn0]
    field_simp; ring

/-- Harmonic-mean inequality `A * B / (A + B) ≤ min A B` for `A, B ≥ 0`. -/
lemma mul_div_add_le_min {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * B / (A + B) ≤ min A B := by
  by_cases hAB : A + B = 0
  · simp [show A = 0 by linarith, show B = 0 by linarith]
  · have hpos : 0 < A + B := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm hAB)
    exact le_min (by rw [div_le_iff₀ hpos]; nlinarith) (by rw [div_le_iff₀ hpos]; nlinarith)

/-- Clipped harmonic-mean worst-case risk bound for `interpEstimator` at `clippedInterpAlpha`. -/
theorem worstCaseL2Risk_interpEstimator_clipped_le_harmonic {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ (clippedInterpAlpha n π₀ Δ)) ≤
      Δ ^ 2 * ((1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ)) /
        (Δ ^ 2 + (1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ)) := by
  refine (worstCaseL2Risk_interpEstimator_le_clipped hn hπ₀ hΔ
    (clippedInterpAlpha n π₀ Δ)).trans_eq ?_
  rw [clippedInterpAlpha_def]
  exact quad_opt_eq_harmonic hn (sq_nonneg Δ) (sub_sq_max_norm_sub_nonneg hπ₀ hΔ)

/-- Unclipped harmonic-mean worst-case risk bound for `interpEstimator` at `optimalInterpAlpha`
when `0 ≤ Δ ≤ ‖π₀‖`. -/
theorem worstCaseL2Risk_interpEstimator_optimal_le_harmonic {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ (optimalInterpAlpha n π₀ Δ)) ≤
      Δ ^ 2 * ((1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ)) /
        (Δ ^ 2 + (1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ)) := by
  refine (worstCaseL2Risk_interpEstimator_le_of_le_norm hn hπ₀ hΔ₀ hΔ₁
    (optimalInterpAlpha n π₀ Δ)).trans_eq ?_
  rw [optimalInterpAlpha_def]
  exact quad_opt_eq_harmonic hn (sq_nonneg Δ) (sub_sq_norm_sub_nonneg hπ₀ hΔ₀ hΔ₁)

/-- Sharp unconditional clipped worst-case risk upper bound on the closed-simplex local ball:
for all `n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `Δ ≥ 0`, the clipped shrinkage estimator
achieves risk at most `min (Δ ^ 2) ((1 - max (‖π₀‖ - Δ) 0 ^ 2) / n)`. -/
theorem worstCaseL2Risk_interpEstimator_clipped_le {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ (clippedInterpAlpha n π₀ Δ)) ≤
      min (Δ ^ 2) ((1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ)) :=
  (worstCaseL2Risk_interpEstimator_clipped_le_harmonic hn hπ₀ hΔ).trans
    (mul_div_add_le_min (sq_nonneg Δ)
      (div_nonneg (sub_sq_max_norm_sub_nonneg hπ₀ hΔ) (Nat.cast_nonneg n)))

/-- Sharp unconditional clipped worst-case risk upper bound on the open-simplex local ball. -/
theorem worstCaseL2Risk_open_interpEstimator_clipped_le {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    worstCaseL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ (clippedInterpAlpha n π₀ Δ)) ≤
      min (Δ ^ 2) ((1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ)) :=
  (worstCaseL2Risk_probSimplexInt_le_probSimplex π₀ Δ _).trans
    (worstCaseL2Risk_interpEstimator_clipped_le hn hπ₀ hΔ)

/-- Unconditional clipped minimax risk upper bound on the closed-simplex local ball. -/
theorem minimaxL2Risk_le_min_clipped {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) ≤
      min (Δ ^ 2) ((1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ)) :=
  (minimaxL2Risk_le_worstCaseL2Risk Set.inter_subset_left
    (interpEstimator π₀ (clippedInterpAlpha n π₀ Δ))).trans
    (worstCaseL2Risk_interpEstimator_clipped_le hn hπ₀ hΔ)

/-- Unconditional clipped minimax risk upper bound on the open-simplex local ball. -/
theorem minimaxL2Risk_open_le_min_clipped {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    minimaxL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) ≤
      min (Δ ^ 2) ((1 - max (‖π₀‖ - Δ) 0 ^ 2) / (n : ℝ)) := by
  rw [minimaxL2Risk_probSimplexInt_eq_probSimplex hπ₀ hΔ]
  exact minimaxL2Risk_le_min_clipped hn hπ₀ hΔ

/-- Worst-case risk upper bound on the closed-simplex local ball for the optimal shrinkage
estimator when `0 ≤ Δ ≤ ‖π₀‖`. -/
theorem worstCaseL2Risk_interpEstimator_optimal_le {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ (optimalInterpAlpha n π₀ Δ)) ≤
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ)) :=
  (worstCaseL2Risk_interpEstimator_optimal_le_harmonic hn hπ₀ hΔ₀ hΔ₁).trans
    (mul_div_add_le_min (sq_nonneg Δ)
      (div_nonneg (sub_sq_norm_sub_nonneg hπ₀ hΔ₀ hΔ₁) (Nat.cast_nonneg n)))

/-- Worst-case risk upper bound on the open-simplex local ball for the optimal shrinkage
estimator when `0 ≤ Δ ≤ ‖π₀‖`. -/
theorem worstCaseL2Risk_open_interpEstimator_optimal_le {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    worstCaseL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ)
        (interpEstimator π₀ (optimalInterpAlpha n π₀ Δ)) ≤
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ)) :=
  (worstCaseL2Risk_probSimplexInt_le_probSimplex π₀ Δ _).trans
    (worstCaseL2Risk_interpEstimator_optimal_le hn hπ₀ hΔ₀ hΔ₁)

/-- Minimax risk upper bound on the closed-simplex local ball when `0 ≤ Δ ≤ ‖π₀‖`. -/
theorem minimaxL2Risk_le_min_of_le_norm {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) ≤
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ)) :=
  (minimaxL2Risk_le_worstCaseL2Risk Set.inter_subset_left
    (interpEstimator π₀ (optimalInterpAlpha n π₀ Δ))).trans
    (worstCaseL2Risk_interpEstimator_optimal_le hn hπ₀ hΔ₀ hΔ₁)

/-- Minimax risk upper bound on the open-simplex local ball when `0 ≤ Δ ≤ ‖π₀‖`. -/
theorem minimaxL2Risk_open_le_min_of_le_norm {d n : ℕ} (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ ‖π₀‖) :
    minimaxL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) ≤
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (n : ℝ)) := by
  rw [minimaxL2Risk_probSimplexInt_eq_probSimplex hπ₀ hΔ₀]
  exact minimaxL2Risk_le_min_of_le_norm hn hπ₀ hΔ₀ hΔ₁

/-- Explicit counterexample showing that the unclipped shrinkage upper bound fails when
`Δ > ‖π₀‖`: at dimension `9`, sample size `3`, center `π₀ = simplexBarycenter (Fin 9)`, and
radius `Δ = 1`, the unclipped bound evaluates to `5 / 27`, whereas the actual risk at `π₀`
(hence the worst-case risk on both the open and closed local balls) equals `27 / 128 > 5 / 27`. -/
theorem exists_counterexample_thm_ub_unclipped :
    ∃ (π₀ : EuclideanSpace ℝ (Fin 9)) (Δ : ℝ),
      π₀ ∈ probSimplexInt (Fin 9) ∧
      0 < Δ ∧ Δ ≤ 1 ∧
      π₀ ∈ probSimplexInt (Fin 9) ∩ Metric.closedBall π₀ Δ ∧
      π₀ ∈ probSimplex (Fin 9) ∩ Metric.closedBall π₀ Δ ∧
      estimatorL2Risk (n := 3) π₀ (interpEstimator π₀ (optimalInterpAlpha 3 π₀ Δ)) = 27 / 128 ∧
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (3 : ℝ)) = 5 / 27 ∧
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (3 : ℝ)) <
        estimatorL2Risk (n := 3) π₀ (interpEstimator π₀ (optimalInterpAlpha 3 π₀ Δ)) ∧
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (3 : ℝ)) <
        worstCaseL2Risk (n := 3) (probSimplexInt (Fin 9) ∩ Metric.closedBall π₀ Δ)
          (interpEstimator π₀ (optimalInterpAlpha 3 π₀ Δ)) ∧
      min (Δ ^ 2) ((1 - (‖π₀‖ - Δ) ^ 2) / (3 : ℝ)) <
        worstCaseL2Risk (n := 3) (probSimplex (Fin 9) ∩ Metric.closedBall π₀ Δ)
          (interpEstimator π₀ (optimalInterpAlpha 3 π₀ Δ)) := by
  let π₀ : EuclideanSpace ℝ (Fin 9) := simplexBarycenter (Fin 9)
  refine ⟨π₀, 1, ?_⟩
  have hπ₀_int : π₀ ∈ probSimplexInt (Fin 9) := simplexBarycenter_mem_probSimplexInt
  have hπ₀_prob : π₀ ∈ probSimplex (Fin 9) :=
    probSimplexInt_subset_probSimplex (Fin 9) hπ₀_int
  have hsq : ‖π₀‖ ^ 2 = (1 / 9 : ℝ) := by
    rw [norm_sq_eq_sum_sq]
    simp [π₀, simplexBarycenter_apply]
    norm_num
  have hnorm : ‖π₀‖ = (1 / 3 : ℝ) := by
    have h1 : ‖π₀‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [hsq]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg π₀), h1, Real.sqrt_sq (by norm_num)]
  have hα : optimalInterpAlpha 3 π₀ 1 = (27 / 32 : ℝ) := by
    rw [optimalInterpAlpha_def, hnorm]; norm_num
  have hrisk :
      estimatorL2Risk (n := 3) π₀ (interpEstimator π₀ (optimalInterpAlpha 3 π₀ 1)) =
        (27 / 128 : ℝ) := by
    rw [estimatorL2Risk_interpEstimator (by decide) hπ₀_prob, hα, hsq, dist_self]
    norm_num
  have hmin : min ((1 : ℝ) ^ 2) ((1 - (‖π₀‖ - 1) ^ 2) / (3 : ℝ)) = (5 / 27 : ℝ) := by
    rw [hnorm]
    have hle : (1 - ((1 / 3 : ℝ) - 1) ^ 2) / (3 : ℝ) ≤ (1 : ℝ) ^ 2 := by norm_num
    rw [min_eq_right hle]; norm_num
  have hmem_open : π₀ ∈ probSimplexInt (Fin 9) ∩ Metric.closedBall π₀ 1 :=
    ⟨hπ₀_int, Metric.mem_closedBall_self zero_le_one⟩
  have hmem_closed : π₀ ∈ probSimplex (Fin 9) ∩ Metric.closedBall π₀ 1 :=
    ⟨hπ₀_prob, Metric.mem_closedBall_self zero_le_one⟩
  have hlt : min ((1 : ℝ) ^ 2) ((1 - (‖π₀‖ - 1) ^ 2) / (3 : ℝ)) <
      estimatorL2Risk (n := 3) π₀ (interpEstimator π₀ (optimalInterpAlpha 3 π₀ 1)) := by
    rw [hmin, hrisk]; norm_num
  refine ⟨hπ₀_int, zero_lt_one, le_rfl, hmem_open, hmem_closed, hrisk, hmin, hlt, ?_, ?_⟩
  · exact hlt.trans_le (estimatorL2Risk_le_worstCaseL2Risk
      ((Set.inter_subset_inter_left _ (probSimplexInt_subset_probSimplex (Fin 9))).trans
        Set.inter_subset_left) hmem_open _)
  · exact hlt.trans_le (estimatorL2Risk_le_worstCaseL2Risk Set.inter_subset_left hmem_closed _)

end ShrinkageUpperBound

end Papers.arxiv_2601_08535
