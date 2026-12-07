module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.IIDRisk

/-!
# Section VI-D: Square-Root Coordinates and Householder Orthonormal Basis

This module formalizes the square-root coordinate perturbations and the diagonal-weighted trace
identity of Section VI-D in Haricharan Balasundaram and Andrew Thangaraj, *"Distribution
Estimation with Side Information"* (`arXiv:2601.08535v2`, lines 466–517):

* Square-root coordinates $\theta^{(0)} = \sqrt{\pi^{(0)}}$, shifted vector
  $\theta^{(g)} = \theta^{(0)} + \tau g$ (Lemma VI.4, eq. (41)), normalized simplex perturbation
  $\pi^{(g)} = (\theta^{(g)})^2 / (1 + \tau^2)$, difference expansion, and squared
  $\ell_2$-ball distance bounds (eqs. (41)–(43), lines 466–495) on
  `EuclideanSpace ℝ (Fin d)` and `Convex.probSimplex (Fin d)`.
* Diagonal-weighted quadratic form $g^T W g = \sum_{i=1}^d \pi^{(0)}_i g_i^2$, trace identity
  $\sum_{k=1}^{d-1} g_k^T W g_k = 1 - \|\pi^{(0)}\|^2$ (Lemma VI.5,
  eq. (44), lines 498–511), explicit Householder orthonormal basis of $(\theta^{(0)})^\perp$,
  and existence of a maximizing unit orthogonal perturbation direction $g_{\max}$ (eq. (45),
  lines 513–517).

## Main declarations

* `Papers.arxiv_2601_08535.sqrtCoord`, `Papers.arxiv_2601_08535.shiftedSqrtCoord`,
  `Papers.arxiv_2601_08535.norm_sq_shiftedSqrtCoord`,
  `Papers.arxiv_2601_08535.sqCoordPerturb`,
  `Papers.arxiv_2601_08535.sqCoordPerturb_mem_probSimplex`,
  `Papers.arxiv_2601_08535.sqCoordPerturb_sub_eq`,
  `Papers.arxiv_2601_08535.dist_sq_sqCoordPerturb_le_div`,
  `Papers.arxiv_2601_08535.dist_sq_sqCoordPerturb_le`,
  `Papers.arxiv_2601_08535.dist_sqCoordPerturb_le`,
  `Papers.arxiv_2601_08535.sqCoordPerturb_mem_closedBall`.
* `Papers.arxiv_2601_08535.diagWeightedQuad`,
  `Papers.arxiv_2601_08535.sum_diagWeightedQuad_eq_one_sub_norm_sq`,
  `Papers.arxiv_2601_08535.sum_diagWeightedQuad_of_orthonormal`,
  `Papers.arxiv_2601_08535.householderOrthBasis`,
  `Papers.arxiv_2601_08535.sum_householderOrthBasis_mul_sqrtCoord`,
  `Papers.arxiv_2601_08535.norm_sq_householderOrthBasis`,
  `Papers.arxiv_2601_08535.sum_householderOrthBasis_mul_eq`,
  `Papers.arxiv_2601_08535.sum_diagWeightedQuad_householderOrthBasis`,
  `Papers.arxiv_2601_08535.exists_unit_orth_diagWeightedQuad_ge`.

## Source correspondence

* `main.tex`, Section VI-D (Lemma VI.4,
  eqs. (41)–(43), lines 466–495; Lemma VI.5
  eqs. (44)–(45), lines 498–517).
-/

public section

open scoped BigOperators
open Convex

namespace Papers.arxiv_2601_08535

/-! ### 1. Square-Root Coordinates and Perturbation Distance Bounds -/

section SqrtCoordinates

/-- Element-wise square-root coordinate vector $\theta^{(0)}_i = \sqrt{\pi^{(0)}_i}$
in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sqrtCoord {d : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ √(π₀ i))

/-- Unfolding formula for `sqrtCoord`. -/
lemma sqrtCoord_def {d : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) :
    sqrtCoord π₀ = WithLp.toLp 2 (fun i : Fin d ↦ √(π₀ i)) := by rfl

/-- Evaluating `sqrtCoord π₀` at coordinate `i` gives `√(π₀ i)`. -/
@[simp, grind =] lemma sqrtCoord_apply {d : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sqrtCoord π₀ i = √(π₀ i) := by rfl

/-- Every coordinate of `sqrtCoord π₀` is nonnegative. -/
lemma sqrtCoord_nonneg {d : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ sqrtCoord π₀ i := Real.sqrt_nonneg _

/-- For `π₀ ∈ probSimplex (Fin d)`, `(sqrtCoord π₀ i) ^ 2 = π₀ i`. -/
lemma sq_sqrtCoord {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (i : Fin d) : sqrtCoord π₀ i ^ 2 = π₀ i :=
  Real.sq_sqrt (coord_nonneg_of_mem_probSimplex hπ₀ i)

/-- For `π₀ ∈ probSimplex (Fin d)`, `‖sqrtCoord π₀‖ ^ 2 = 1`. -/
lemma norm_sq_sqrtCoord {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) : ‖sqrtCoord π₀‖ ^ 2 = 1 := by
  rw [norm_sq_eq_sum_sq]
  have h1 : (∑ i : Fin d, sqrtCoord π₀ i ^ 2) = ∑ i : Fin d, π₀ i :=
    Finset.sum_congr rfl fun i _ ↦ sq_sqrtCoord hπ₀ i
  rw [h1, sum_eq_one_of_mem_probSimplex hπ₀]

/-- Shifted square-root vector $\theta^{(g)} = \theta^{(0)} + \tau g$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def shiftedSqrtCoord {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ sqrtCoord π₀ i + τ * g i)

/-- Unfolding formula for `shiftedSqrtCoord`. -/
lemma shiftedSqrtCoord_def {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    shiftedSqrtCoord π₀ g τ = WithLp.toLp 2 (fun i : Fin d ↦ sqrtCoord π₀ i + τ * g i) := by rfl

/-- Evaluating `shiftedSqrtCoord π₀ g τ` at coordinate `i`. -/
@[simp, grind =] lemma shiftedSqrtCoord_apply {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (i : Fin d) : shiftedSqrtCoord π₀ g τ i = √(π₀ i) + τ * g i := by rfl

/-- For `π₀ ∈ probSimplex (Fin d)` and a unit vector `g` orthogonal to `sqrtCoord π₀`,
`‖shiftedSqrtCoord π₀ g τ‖ ^ 2 = 1 + τ ^ 2`. -/
theorem norm_sq_shiftedSqrtCoord {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (horth : ∑ i : Fin d, g i * sqrtCoord π₀ i = 0)
    (hg : ‖g‖ ^ 2 = 1) (τ : ℝ) : ‖shiftedSqrtCoord π₀ g τ‖ ^ 2 = 1 + τ ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  have hexp : ∀ i : Fin d, shiftedSqrtCoord π₀ g τ i ^ 2 =
      sqrtCoord π₀ i ^ 2 + 2 * τ * (g i * sqrtCoord π₀ i) + τ ^ 2 * g i ^ 2 :=
    fun i ↦ by change (sqrtCoord π₀ i + τ * g i) ^ 2 = _; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← norm_sq_eq_sum_sq (sqrtCoord π₀), norm_sq_sqrtCoord hπ₀, horth,
    ← norm_sq_eq_sum_sq g, hg]
  ring

/-- Normalized square-root-coordinate perturbation
$\pi^{(g)}_i = (\theta^{(g)}_i)^2 / (1 + \tau^2)$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sqCoordPerturb {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ shiftedSqrtCoord π₀ g τ i ^ 2 / (1 + τ ^ 2))

/-- Unfolding formula for `sqCoordPerturb`. -/
lemma sqCoordPerturb_def {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    sqCoordPerturb π₀ g τ =
      WithLp.toLp 2 (fun i : Fin d ↦ shiftedSqrtCoord π₀ g τ i ^ 2 / (1 + τ ^ 2)) := by rfl

/-- Evaluating `sqCoordPerturb π₀ g τ` at coordinate `i`. -/
@[simp, grind =] lemma sqCoordPerturb_apply {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (i : Fin d) : sqCoordPerturb π₀ g τ i = (√(π₀ i) + τ * g i) ^ 2 / (1 + τ ^ 2) := by rfl

/-- For `π₀ ∈ probSimplex (Fin d)` and unit `g` orthogonal to `sqrtCoord π₀`,
`sqCoordPerturb π₀ g τ ∈ probSimplex (Fin d)`. -/
theorem sqCoordPerturb_mem_probSimplex {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (horth : ∑ i : Fin d, g i * sqrtCoord π₀ i = 0)
    (hg : ‖g‖ ^ 2 = 1) (τ : ℝ) : sqCoordPerturb π₀ g τ ∈ probSimplex (Fin d) := by
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  rw [mem_probSimplex_iff]; refine ⟨fun i ↦ div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  have hsum : (∑ i : Fin d, sqCoordPerturb π₀ g τ i) =
      (∑ i : Fin d, shiftedSqrtCoord π₀ g τ i ^ 2) / (1 + τ ^ 2) := by
    rw [Finset.sum_div]; rfl
  rw [hsum, ← norm_sq_eq_sum_sq (shiftedSqrtCoord π₀ g τ),
    norm_sq_shiftedSqrtCoord hπ₀ horth hg τ, div_self hpos.ne']

/-- Coordinatewise difference expansion for `sqCoordPerturb π₀ g τ i - π₀ i`. -/
theorem sqCoordPerturb_sub_eq {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (i : Fin d) :
    sqCoordPerturb π₀ g τ i - π₀ i =
      (2 * τ * g i * sqrtCoord π₀ i + τ ^ 2 * (g i ^ 2 - sqrtCoord π₀ i ^ 2)) / (1 + τ ^ 2) := by
  have hpos : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  change (sqrtCoord π₀ i + τ * g i) ^ 2 / (1 + τ ^ 2) - π₀ i = _
  rw [← sq_sqrtCoord hπ₀ i]
  field_simp; ring

/-- Rational upper bound on the squared distance `dist (sqCoordPerturb π₀ g τ) π₀ ^ 2`
for `π₀ ∈ probSimplex (Fin d)` and `‖g‖ ^ 2 = 1`. -/
theorem dist_sq_sqCoordPerturb_le_div {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (hg : ‖g‖ ^ 2 = 1) (τ : ℝ) :
    dist (sqCoordPerturb π₀ g τ) π₀ ^ 2 ≤ (8 * τ ^ 2 + 4 * τ ^ 4) / (1 + τ ^ 2) ^ 2 := by
  rw [dist_sq_eq_sum_sq_sub]
  have hpoint : ∀ i : Fin d,
      (sqCoordPerturb π₀ g τ i - π₀ i) ^ 2 ≤
        (8 * τ ^ 2 * g i ^ 2 + 2 * τ ^ 4 * (g i ^ 2 + π₀ i)) / (1 + τ ^ 2) ^ 2 := by
    intro i; rw [sqCoordPerturb_sub_eq hπ₀ g τ i, div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg (1 + τ ^ 2))
    have hθ_sq : sqrtCoord π₀ i ^ 2 = π₀ i := sq_sqrtCoord hπ₀ i
    have hπ_nonneg : 0 ≤ π₀ i := coord_nonneg_of_mem_probSimplex hπ₀ i
    have hπ_le_one : π₀ i ≤ 1 := coord_le_one_of_mem_probSimplex hπ₀ i
    have hg_sq_le_one : g i ^ 2 ≤ 1 := by
      rw [← hg, norm_sq_eq_sum_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) (Finset.mem_univ i)
    have h1 : (2 * τ * g i * sqrtCoord π₀ i + τ ^ 2 * (g i ^ 2 - sqrtCoord π₀ i ^ 2)) ^ 2 ≤
        2 * (2 * τ * g i * sqrtCoord π₀ i) ^ 2 +
          2 * (τ ^ 2 * (g i ^ 2 - sqrtCoord π₀ i ^ 2)) ^ 2 := by
      have := sq_nonneg (2 * τ * g i * sqrtCoord π₀ i - τ ^ 2 * (g i ^ 2 - sqrtCoord π₀ i ^ 2))
      linarith
    have h2 : (2 * τ * g i * sqrtCoord π₀ i) ^ 2 = 4 * τ ^ 2 * g i ^ 2 * π₀ i := by
      calc (2 * τ * g i * sqrtCoord π₀ i) ^ 2
          = 4 * τ ^ 2 * g i ^ 2 * sqrtCoord π₀ i ^ 2 := by ring
        _ = 4 * τ ^ 2 * g i ^ 2 * π₀ i := by rw [hθ_sq]
    have h3 : (g i ^ 2 - sqrtCoord π₀ i ^ 2) ^ 2 ≤ g i ^ 2 + π₀ i := by
      rw [hθ_sq]
      have hg4 : g i ^ 4 ≤ g i ^ 2 := by nlinarith [sq_nonneg (g i)]
      have hπ2 : π₀ i ^ 2 ≤ π₀ i := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (g i)) hπ_nonneg]
    have h4 : 4 * τ ^ 2 * g i ^ 2 * π₀ i ≤ 4 * τ ^ 2 * g i ^ 2 := by
      nlinarith [sq_nonneg (τ * g i)]
    have h5 : (τ ^ 2 * (g i ^ 2 - sqrtCoord π₀ i ^ 2)) ^ 2 ≤ τ ^ 4 * (g i ^ 2 + π₀ i) := by
      rw [show (τ ^ 2 * (g i ^ 2 - sqrtCoord π₀ i ^ 2)) ^ 2 =
        τ ^ 4 * (g i ^ 2 - sqrtCoord π₀ i ^ 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  refine (Finset.sum_le_sum fun i _ ↦ hpoint i).trans ?_
  rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg (1 + τ ^ 2))
  have hsum : (∑ i : Fin d, (8 * τ ^ 2 * g i ^ 2 + 2 * τ ^ 4 * (g i ^ 2 + π₀ i))) =
      (8 * τ ^ 2 + 2 * τ ^ 4) * (∑ i : Fin d, g i ^ 2) + 2 * τ ^ 4 * (∑ i : Fin d, π₀ i) := by
    simp_rw [show ∀ i : Fin d, 8 * τ ^ 2 * g i ^ 2 + 2 * τ ^ 4 * (g i ^ 2 + π₀ i) =
      (8 * τ ^ 2 + 2 * τ ^ 4) * g i ^ 2 + 2 * τ ^ 4 * π₀ i from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, ← norm_sq_eq_sum_sq g, hg, sum_eq_one_of_mem_probSimplex hπ₀]; linarith

/-- Quadratic distance bound `dist (sqCoordPerturb π₀ g τ) π₀ ^ 2 ≤ 12 * τ ^ 2` for
`π₀ ∈ probSimplex (Fin d)` and `‖g‖ ^ 2 = 1`. -/
theorem dist_sq_sqCoordPerturb_le {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (hg : ‖g‖ ^ 2 = 1) (τ : ℝ) :
    dist (sqCoordPerturb π₀ g τ) π₀ ^ 2 ≤ 12 * τ ^ 2 := by
  refine (dist_sq_sqCoordPerturb_le_div hπ₀ hg τ).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hdiff : 12 * τ ^ 2 * (1 + τ ^ 2) ^ 2 - (8 * τ ^ 2 + 4 * τ ^ 4) =
      4 * τ ^ 2 + 20 * τ ^ 4 + 12 * τ ^ 6 := by ring
  nlinarith [show 0 ≤ 4 * τ ^ 2 + 20 * τ ^ 4 + 12 * τ ^ 6 by positivity]

/-- Euclidean distance bound `dist (sqCoordPerturb π₀ g τ) π₀ ≤ Δ` whenever `0 ≤ τ ≤ Δ / √12`. -/
theorem dist_sqCoordPerturb_le {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (hg : ‖g‖ ^ 2 = 1) {τ Δ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτΔ : τ ≤ Δ / √12) : dist (sqCoordPerturb π₀ g τ) π₀ ≤ Δ := by
  have hsqrt12 : (0 : ℝ) < √12 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : √12 * τ ≤ Δ := by
    have := mul_le_mul_of_nonneg_left hτΔ hsqrt12.le; rwa [mul_div_cancel₀ _ hsqrt12.ne'] at this
  have hΔ₀ : 0 ≤ Δ := (mul_nonneg hsqrt12.le hτ₀).trans hmul
  have hsq : dist (sqCoordPerturb π₀ g τ) π₀ ^ 2 ≤ Δ ^ 2 := by
    refine (dist_sq_sqCoordPerturb_le hπ₀ hg τ).trans ?_
    have hpow := pow_le_pow_left₀ (mul_nonneg hsqrt12.le hτ₀) hmul 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hpow
  nlinarith [dist_nonneg (x := sqCoordPerturb π₀ g τ) (y := π₀)]

/-- Closed-ball membership `sqCoordPerturb π₀ g τ ∈ Metric.closedBall π₀ Δ` whenever
`0 ≤ τ ≤ Δ / √12`. -/
theorem sqCoordPerturb_mem_closedBall {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (hg : ‖g‖ ^ 2 = 1) {τ Δ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτΔ : τ ≤ Δ / √12) :
    sqCoordPerturb π₀ g τ ∈ Metric.closedBall π₀ Δ :=
  Metric.mem_closedBall.mpr (dist_sqCoordPerturb_le hπ₀ hg hτ₀ hτΔ)

end SqrtCoordinates

/-! ### 2. Diagonal-Weighted Trace Identity and Householder Orthonormal Basis -/

section EigenvalueTraceIdentity

/-- Diagonal-weighted quadratic form $\sum_{i=1}^d \pi^{(0)}_i g_i^2$. -/
def diagWeightedQuad {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, π₀ i * g i ^ 2

/-- Unfolding formula for `diagWeightedQuad`. -/
lemma diagWeightedQuad_def {d : ℕ} (π₀ g : EuclideanSpace ℝ (Fin d)) :
    diagWeightedQuad π₀ g = ∑ i : Fin d, π₀ i * g i ^ 2 := by rfl

/-- For `π₀ ∈ probSimplex (Fin d)`, `0 ≤ diagWeightedQuad π₀ g`. -/
lemma diagWeightedQuad_nonneg {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagWeightedQuad π₀ g :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (coord_nonneg_of_mem_probSimplex hπ₀ i) (sq_nonneg (g i))

/-- Trace identity for the diagonal-weighted quadratic form summed over a family
`g : Fin (d - 1) → EuclideanSpace ℝ (Fin d)` spanning the orthogonal projection
`I - θ^{(0)} (θ^{(0)})^T`. -/
theorem sum_diagWeightedQuad_eq_one_sub_norm_sq {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (g : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (hproj : ∀ i j : Fin d,
      (if i = j then (1 : ℝ) else 0) - sqrtCoord π₀ i * sqrtCoord π₀ j =
        ∑ k : Fin (d - 1), g k i * g k j) :
    (∑ k : Fin (d - 1), diagWeightedQuad π₀ (g k)) = 1 - ‖π₀‖ ^ 2 := by
  simp only [diagWeightedQuad_def]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin d, (∑ k : Fin (d - 1), π₀ i * g k i ^ 2) = π₀ i - π₀ i ^ 2 := by
    intro i; rw [← Finset.mul_sum]
    have hsq_k : (∑ k : Fin (d - 1), g k i ^ 2) = 1 - π₀ i := by
      simp_rw [sq, ← hproj i i, ite_true, ← sq, sq_sqrtCoord hπ₀ i]
    rw [hsq_k]; ring
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, sum_eq_one_of_mem_probSimplex hπ₀, norm_sq_eq_sum_sq]

/-- Trace identity for any orthonormal family `g : Fin (d - 1) → EuclideanSpace ℝ (Fin d)`
orthogonal to `sqrtCoord π₀`:
`∑ k : Fin (d - 1), diagWeightedQuad π₀ (g k) = 1 - ‖π₀‖ ^ 2`. -/
theorem sum_diagWeightedQuad_of_orthonormal {d : ℕ} (hd : 0 < d)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    (g : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (hg : Orthonormal ℝ g)
    (horth : ∀ k : Fin (d - 1), ∑ i : Fin d, g k i * sqrtCoord π₀ i = 0) :
    (∑ k : Fin (d - 1), diagWeightedQuad π₀ (g k)) = 1 - ‖π₀‖ ^ 2 := by
  let v : Option (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ Option.elim x (sqrtCoord π₀) g
  have hv_norm : ∀ x, ‖v x‖ = 1 := by
    intro x; cases x with
    | none =>
        change ‖sqrtCoord π₀‖ = 1
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sqrtCoord hπ₀, Real.sqrt_one]
    | some k => exact hg.norm_eq_one k
  have hv_inner : ∀ x y, x ≠ y → inner ℝ (v x) (v y) = 0 := by
    intro x y hxy
    have hdot : ∀ u w : EuclideanSpace ℝ (Fin d),
        inner ℝ u w = ∑ i : Fin d, u i * w i := by
      intro u w
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    cases x with
    | none =>
        cases y with
        | none => exact False.elim (hxy rfl)
        | some k =>
            rw [hdot]
            simpa [v, mul_comm] using horth k
    | some k =>
        cases y with
        | none =>
            rw [hdot]
            exact horth k
        | some k' =>
            exact hg.inner_eq_zero (fun h ↦ hxy (congrArg Option.some h))
  have hv_orth : Orthonormal ℝ v := ⟨hv_norm, hv_inner⟩
  have hv_li : LinearIndependent ℝ v := hv_orth.linearIndependent
  have hcard : Fintype.card (Option (Fin (d - 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Fintype.card_option, Fintype.card_fin, finrank_euclideanSpace_fin]
    omega
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    le_of_eq (hv_li.span_eq_top_of_card_eq_finrank hcard).symm
  let b : OrthonormalBasis (Option (Fin (d - 1))) ℝ (EuclideanSpace ℝ (Fin d)) :=
    OrthonormalBasis.mk hv_orth hspan
  have hproj : ∀ i j : Fin d,
      (if i = j then (1 : ℝ) else 0) - sqrtCoord π₀ i * sqrtCoord π₀ j =
        ∑ k : Fin (d - 1), g k i * g k j := by
    intro i j
    have hsum := b.sum_inner_mul_inner
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hinner_single : inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) = if i = j then (1 : ℝ) else 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hinner_single, Fintype.sum_option] at hsum
    have hnone : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (b none) *
        inner ℝ (b none) (EuclideanSpace.single j (1 : ℝ)) =
        sqrtCoord π₀ i * sqrtCoord π₀ j := by
      rw [OrthonormalBasis.coe_mk, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right]
      simp [v]
    have hsome : (∑ k : Fin (d - 1),
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (b (some k)) *
          inner ℝ (b (some k)) (EuclideanSpace.single j (1 : ℝ))) =
        ∑ k : Fin (d - 1), g k i * g k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [OrthonormalBasis.coe_mk, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right]
      simp [v]
    rw [hnone, hsome] at hsum
    linarith
  exact sum_diagWeightedQuad_eq_one_sub_norm_sq hπ₀ g hproj

/-- Explicit closed-form Householder orthonormal basis of the orthogonal complement of
`sqrtCoord π₀`. -/
noncomputable def householderOrthBasis {d : ℕ} (π₀ : EuclideanSpace ℝ (Fin d))
    (k : Fin (d - 1)) : EuclideanSpace ℝ (Fin d) :=
  let i₀ : Fin d := ⟨0, by have := k.isLt; omega⟩
  let ik : Fin d := ⟨k.val + 1, by have := k.isLt; omega⟩
  WithLp.toLp 2 fun i : Fin d ↦ (if i = ik then (1 : ℝ) else 0) -
    (sqrtCoord π₀ ik / (1 + sqrtCoord π₀ i₀)) * (sqrtCoord π₀ i + if i = i₀ then 1 else 0)

/-- Unfolding formula for `householderOrthBasis`. -/
lemma householderOrthBasis_def {d : ℕ} (π₀ : EuclideanSpace ℝ (Fin d)) (k : Fin (d - 1)) :
    householderOrthBasis π₀ k =
      WithLp.toLp 2 (fun i : Fin d ↦
        (if i = (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin d) then (1 : ℝ) else 0) -
          (sqrtCoord π₀ ⟨k.val + 1, by have := k.isLt; omega⟩ /
            (1 + sqrtCoord π₀ ⟨0, by have := k.isLt; omega⟩)) *
            (sqrtCoord π₀ i +
              if i = (⟨0, by have := k.isLt; omega⟩ : Fin d) then 1 else 0)) := by rfl

/-- Evaluating `householderOrthBasis π₀ k` at coordinate `i`. -/
@[simp, grind =] lemma householderOrthBasis_apply {d : ℕ} (π₀ : EuclideanSpace ℝ (Fin d))
    (k : Fin (d - 1)) (i : Fin d) :
    householderOrthBasis π₀ k i =
      (if i = (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin d) then (1 : ℝ) else 0) -
        (√(π₀ ⟨k.val + 1, by have := k.isLt; omega⟩) /
          (1 + √(π₀ ⟨0, by have := k.isLt; omega⟩))) *
          (√(π₀ i) + if i = (⟨0, by have := k.isLt; omega⟩ : Fin d) then 1 else 0) := by rfl

/-- Each Householder basis vector `householderOrthBasis π₀ k` is orthogonal to `sqrtCoord π₀`. -/
theorem sum_householderOrthBasis_mul_sqrtCoord {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (k : Fin (d - 1)) :
    (∑ i : Fin d, householderOrthBasis π₀ k i * sqrtCoord π₀ i) = 0 := by
  let i₀ : Fin d := ⟨0, by have := k.isLt; omega⟩
  let ik : Fin d := ⟨k.val + 1, by have := k.isLt; omega⟩
  have h1_pos : 0 < 1 + sqrtCoord π₀ i₀ := by linarith [sqrtCoord_nonneg π₀ i₀]
  have hterm : ∀ i : Fin d,
      householderOrthBasis π₀ k i * sqrtCoord π₀ i =
        (if i = ik then sqrtCoord π₀ i else 0) -
          (sqrtCoord π₀ ik / (1 + sqrtCoord π₀ i₀)) *
            (sqrtCoord π₀ i ^ 2 + if i = i₀ then sqrtCoord π₀ i else 0) := by
    intro i
    change ((if i = ik then (1 : ℝ) else 0) -
      (sqrtCoord π₀ ik / (1 + sqrtCoord π₀ i₀)) *
        (sqrtCoord π₀ i + if i = i₀ then 1 else 0)) * sqrtCoord π₀ i = _
    split_ifs <;> ring
  simp_rw [hterm]; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← norm_sq_eq_sum_sq (sqrtCoord π₀),
    norm_sq_sqrtCoord hπ₀]
  field_simp; ring

/-- Each Householder basis vector `householderOrthBasis π₀ k` has unit Euclidean norm. -/
theorem norm_sq_householderOrthBasis {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (k : Fin (d - 1)) :
    ‖householderOrthBasis π₀ k‖ ^ 2 = 1 := by
  let i₀ : Fin d := ⟨0, by have := k.isLt; omega⟩
  let ik : Fin d := ⟨k.val + 1, by have := k.isLt; omega⟩
  have hik0 : ik ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [ik, i₀] at this; omega
  have h1_pos : 0 < 1 + sqrtCoord π₀ i₀ := by linarith [sqrtCoord_nonneg π₀ i₀]
  rw [norm_sq_eq_sum_sq]
  let u : Fin d → ℝ := fun i ↦ sqrtCoord π₀ i + if i = i₀ then 1 else 0
  have hu_ik : u ik = sqrtCoord π₀ ik := by simp [u, hik0]
  have hterm : ∀ i : Fin d, householderOrthBasis π₀ k i ^ 2 =
      (if i = ik then (1 : ℝ) else 0) -
        2 * (sqrtCoord π₀ ik / (1 + sqrtCoord π₀ i₀)) * (if i = ik then u i else 0) +
        (sqrtCoord π₀ ik / (1 + sqrtCoord π₀ i₀)) ^ 2 *
          (sqrtCoord π₀ i ^ 2 + 2 * (if i = i₀ then sqrtCoord π₀ i else 0) +
            (if i = i₀ then (1 : ℝ) else 0)) := fun i ↦ by
    change ((if i = ik then (1 : ℝ) else 0) -
      (sqrtCoord π₀ ik / (1 + sqrtCoord π₀ i₀)) * u i) ^ 2 = _
    dsimp [u]; split_ifs <;> ring
  simp_rw [hterm]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hu_ik, ← norm_sq_eq_sum_sq (sqrtCoord π₀),
    norm_sq_sqrtCoord hπ₀]
  field_simp; ring

/-- Decomposing a sum over `Fin d` (for `0 < d`) into coordinate `0` and `Fin (d - 1)`. -/
lemma add_sum_fin_sub_one_eq_sum {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) :
    f ⟨0, hd⟩ + (∑ k : Fin (d - 1), f ⟨k.val + 1, by have := k.isLt; omega⟩) =
      ∑ m : Fin d, f m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'; exact (Fin.sum_univ_succ f).symm

/-- The Householder basis satisfies the orthogonal projection identity
`∑ k : Fin (d - 1), householderOrthBasis π₀ k i * householderOrthBasis π₀ k j =
  (if i = j then 1 else 0) - sqrtCoord π₀ i * sqrtCoord π₀ j`. -/
theorem sum_householderOrthBasis_mul_eq {d : ℕ} (hd : 0 < d) {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (i j : Fin d) :
    (∑ k : Fin (d - 1), householderOrthBasis π₀ k i * householderOrthBasis π₀ k j) =
      (if i = j then (1 : ℝ) else 0) - sqrtCoord π₀ i * sqrtCoord π₀ j := by
  let i₀ : Fin d := ⟨0, hd⟩
  have h1_pos : 0 < 1 + sqrtCoord π₀ i₀ := by linarith [sqrtCoord_nonneg π₀ i₀]
  set c : ℝ := (1 + sqrtCoord π₀ i₀)⁻¹
  set ui : ℝ := sqrtCoord π₀ i + if i = i₀ then 1 else 0
  set uj : ℝ := sqrtCoord π₀ j + if j = i₀ then 1 else 0
  let f : Fin d → ℝ := fun m ↦
    (if i = m then (1 : ℝ) else 0) * (if j = m then (1 : ℝ) else 0) -
      (uj * c) * (if i = m then sqrtCoord π₀ m else 0) -
      (ui * c) * (if j = m then sqrtCoord π₀ m else 0) +
      (ui * uj * c ^ 2) * sqrtCoord π₀ m ^ 2
  have hfk : ∀ k : Fin (d - 1), householderOrthBasis π₀ k i * householderOrthBasis π₀ k j =
      f ⟨k.val + 1, by have := k.isLt; omega⟩ := fun k ↦ by
    let ik : Fin d := ⟨k.val + 1, by have := k.isLt; omega⟩
    change ((if i = ik then (1 : ℝ) else 0) - (sqrtCoord π₀ ik * c) * ui) *
      ((if j = ik then (1 : ℝ) else 0) - (sqrtCoord π₀ ik * c) * uj) = f ik
    dsimp [f]; split_ifs <;> ring
  simp_rw [hfk]; have hsplit := add_sum_fin_sub_one_eq_sum hd f
  have hsum_f : (∑ m : Fin d, f m) = (if i = j then (1 : ℝ) else 0) -
      (uj * c) * sqrtCoord π₀ i - (ui * c) * sqrtCoord π₀ j + (ui * uj * c ^ 2) := by
    change (∑ m : Fin d, ((if i = m then (1 : ℝ) else 0) * (if j = m then (1 : ℝ) else 0) -
      (uj * c) * (if i = m then sqrtCoord π₀ m else 0) -
      (ui * c) * (if j = m then sqrtCoord π₀ m else 0) +
      (ui * uj * c ^ 2) * sqrtCoord π₀ m ^ 2)) = _
    simp_rw [show ∀ m : Fin d, (if i = m then (1 : ℝ) else 0) * (if j = m then (1 : ℝ) else 0) =
      if i = m then (if j = m then (1 : ℝ) else 0) else 0 from fun m ↦ by split_ifs <;> ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← norm_sq_eq_sum_sq (sqrtCoord π₀),
      norm_sq_sqrtCoord hπ₀, mul_one]
    by_cases hij : i = j <;> simp [hij, ne_comm]
  have hfi0 : f i₀ = (if i = i₀ then (1 : ℝ) else 0) * (if j = i₀ then (1 : ℝ) else 0) -
      (uj * c) * ((if i = i₀ then (1 : ℝ) else 0) * sqrtCoord π₀ i₀) -
      (ui * c) * ((if j = i₀ then (1 : ℝ) else 0) * sqrtCoord π₀ i₀) +
      (ui * uj * c ^ 2) * sqrtCoord π₀ i₀ ^ 2 := by dsimp [f]; split_ifs <;> ring
  have hres : (∑ k : Fin (d - 1), f ⟨k.val + 1, by have := k.isLt; omega⟩) =
      (∑ m : Fin d, f m) - f i₀ := by linarith
  rw [hres, hsum_f, hfi0]; dsimp [ui, uj, c]; have := h1_pos.ne'; field_simp; ring

/-- Trace identity specialized to `householderOrthBasis`:
`∑ k : Fin (d - 1), diagWeightedQuad π₀ (householderOrthBasis π₀ k) = 1 - ‖π₀‖ ^ 2`. -/
theorem sum_diagWeightedQuad_householderOrthBasis {d : ℕ} (hd : 0 < d)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) :
    (∑ k : Fin (d - 1), diagWeightedQuad π₀ (householderOrthBasis π₀ k)) = 1 - ‖π₀‖ ^ 2 :=
  sum_diagWeightedQuad_eq_one_sub_norm_sq hπ₀ (householderOrthBasis π₀)
    fun i j ↦ (sum_householderOrthBasis_mul_eq hd hπ₀ i j).symm

/-- For `d ≥ 2` and `π₀ ∈ probSimplex (Fin d)`, there exists a unit vector `g` orthogonal to
`sqrtCoord π₀` satisfying `(1 - ‖π₀‖ ^ 2) / (d - 1) ≤ diagWeightedQuad π₀ g`. -/
theorem exists_unit_orth_diagWeightedQuad_ge {d : ℕ} (hd : 2 ≤ d)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) :
    ∃ g : EuclideanSpace ℝ (Fin d),
      ‖g‖ ^ 2 = 1 ∧ (∑ i : Fin d, g i * sqrtCoord π₀ i = 0) ∧
        (1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1) ≤ diagWeightedQuad π₀ g := by
  have hd_pos : 0 < d := by omega
  have hd1_pos : 0 < d - 1 := by omega
  have : Nonempty (Fin (d - 1)) := Fin.pos_iff_nonempty.mp hd1_pos
  have hsum_le : (∑ _k : Fin (d - 1), (1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) ≤
      ∑ k : Fin (d - 1), diagWeightedQuad π₀ (householderOrthBasis π₀ k) := by
    rw [sum_diagWeightedQuad_householderOrthBasis hd_pos hπ₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ d)
    have hne : (d : ℝ) - 1 ≠ 0 := by rw [← hcast]; exact Nat.cast_ne_zero.mpr hd1_pos.ne'
    rw [hcast, mul_div_cancel₀ _ hne]
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_le
  exact ⟨householderOrthBasis π₀ k, norm_sq_householderOrthBasis hπ₀ k,
    sum_householderOrthBasis_mul_sqrtCoord hπ₀ k, hk⟩

end EigenvalueTraceIdentity

end Papers.arxiv_2601_08535
