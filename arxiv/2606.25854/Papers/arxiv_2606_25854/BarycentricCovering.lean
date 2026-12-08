module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.Prerequisites.Probability.Distributions.PivotalSampling
public import Papers.arxiv_2606_25854.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Covering Bound and Pivotal Sampling Estimate for Barycentric Refinement

Pivotal-sampling variance estimate (Lemma 4), sharp Euclidean simplex covering bound $1 / 2$ using
barycenters of at most four distinct vertices (Proposition 3), and exact regular-simplex covering
radii for cardinality-restricted face barycenters $Y_{\le k}$ (Remark 5) in `arXiv:2606.25854v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.exists_pivotal_measure_barycenter_bound`,
  `Papers.arxiv_2606_25854.exists_pivotal_measure_barycenter_bound_euclidean`,
  `Papers.arxiv_2606_25854.exists_finset_barycenter_norm_sub_sq_le`,
  `Papers.arxiv_2606_25854.exists_finset_barycenter_norm_sub_sq_le_euclidean`:
  unbiased pivotal-sampling law and deterministic $r$-subset existence with squared error at most
  $\frac{1}{r}(1 - \lVert y \rVert^2)$ when all barycentric weights satisfy $\lambda_i \le 1 / r$.
- `Papers.arxiv_2606_25854.exists_barycenter_card_le_four_norm_sub_le`,
  `Papers.arxiv_2606_25854.exists_barycenter_card_le_four_norm_sub_le_euclidean`,
  `Papers.arxiv_2606_25854.steiner_covering_barycentric_unitBall`,
  `Papers.arxiv_2606_25854.steiner_covering_barycentric_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_barycentric_steinerPoints_ball`,
  `Papers.arxiv_2606_25854.steiner_covering_barycentric`:
  every point in the convex hull of a unit-ball simplex lies within distance $1 / 2$ of the
  barycenter of some nonempty subset of at most $4$ distinct vertices (and scaled $(1 / 2)\,\delta$
  for closed balls of radius $\delta \ge 0$).
- `Papers.arxiv_2606_25854.boundedCardBarycenters`,
  `Papers.arxiv_2606_25854.regularSimplex_half_vertex_mem_convexHull`,
  `Papers.arxiv_2606_25854.regularSimplex_norm_half_vertex_sub_barycenter_sq`,
  `Papers.arxiv_2606_25854.regularSimplex_covering_boundedCardBarycenters`,
  `Papers.arxiv_2606_25854.exists_regularSimplex`:
  exact piecewise distance from $v_i / 2$ to face barycenters and exact covering radius
  $\sqrt{\max\{1 / 4, (d + 1 - K) / (K d)\}}$ ($K = \min\{k, d + 1\}$) on regular spherical
  simplices, together with explicit existence of regular simplices in $\mathbb{R}^d$ for $d \ge 1$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{lem:pivotal_sampling}`: `exists_pivotal_measure_barycenter_bound`,
    `exists_pivotal_measure_barycenter_bound_euclidean`,
    `exists_finset_barycenter_norm_sub_sq_le`,
    `exists_finset_barycenter_norm_sub_sq_le_euclidean`.
  - `\label{prop:steiner_covering_barycentric}`: `exists_barycenter_card_le_four_norm_sub_le`,
    `exists_barycenter_card_le_four_norm_sub_le_euclidean`,
    `steiner_covering_barycentric_unitBall`, `steiner_covering_barycentric_ball`,
    `steiner_covering_barycentric_steinerPoints_ball`, `steiner_covering_barycentric`.
  - `\label{rem:extremal_configuration_barycenter}`: `boundedCardBarycenters`,
    `regularSimplex_half_vertex_mem_convexHull`,
    `regularSimplex_norm_half_vertex_sub_barycenter_sq`,
    `regularSimplex_covering_boundedCardBarycenters`, `exists_regularSimplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset MeasureTheory
open scoped RealInnerProductSpace

/-! ### Private Convex-Combination and Inner-Product Helpers -/

private theorem mem_convexHull_range_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {v : Fin (m + 1) → E} {y : E} :
    y ∈ convexHull ℝ (Set.range v) ↔
      ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = y := by
  let S : Set E :=
    {z | ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = z}
  have hsub : Set.range v ⊆ S := by
    rintro _ ⟨i₀, rfl⟩
    refine ⟨Pi.single i₀ 1, fun i ↦ ?_, by simp, ?_⟩
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp [Pi.single_apply]
  have hconv : Convex ℝ S := by
    rintro z₁ ⟨lam₁, h0₁, h1₁, rfl⟩ z₂ ⟨lam₂, h0₂, h1₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * lam₁ i + b * lam₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (h0₁ i)) (mul_nonneg hb (h0₂ i)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  constructor
  · intro hy
    exact convexHull_min hsub hconv hy
  · rintro ⟨lam, h0, h1, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull Finset.univ (w := lam) (z := v)
      (fun i _ ↦ h0 i) (by linarith) (fun i _ ↦ Set.mem_range_self i)
    rwa [Finset.centerMass_eq_of_sum_1 Finset.univ v h1] at hcm

private theorem sum_weighted_norm_sq_le_one {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {v : ι → E} (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ∑ i ∈ s, w i * ‖v i‖ ^ 2 ≤ 1 := by
  calc
    ∑ i ∈ s, w i * ‖v i‖ ^ 2 ≤ ∑ i ∈ s, w i * 1 := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw0 i hi)
      nlinarith [hv i hi, norm_nonneg (v i)]
    _ = 1 := by simp [hw1]

private theorem norm_finset_comb_le_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {v : ι → E} (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∑ i ∈ s, w i • v i‖ ≤ 1 := by
  calc
    ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, ‖w i • v i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, w i * ‖v i‖ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i hi)]
    _ ≤ ∑ i ∈ s, w i * 1 :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hv i hi) (hw0 i hi)
    _ = 1 := by simp [hw1]

private theorem finset_variance_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw1 : ∑ i ∈ s, w i = 1)
    (x : ι → E) (m y : E) (hm : ∑ i ∈ s, w i • x i = m) :
    ∑ i ∈ s, w i * ‖x i - y‖ ^ 2 = (∑ i ∈ s, w i * ‖x i - m‖ ^ 2) + ‖m - y‖ ^ 2 := by
  have hterm : ∀ i ∈ s,
      w i * ‖x i - y‖ ^ 2 =
        w i * ‖x i - m‖ ^ 2 + w i * ‖m - y‖ ^ 2 + 2 * ⟪w i • (x i - m), m - y⟫ := by
    intro i _
    have hsplit : x i - y = (x i - m) + (m - y) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_smul_left]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum, ← sum_inner]
  have hzero : ∑ i ∈ s, w i • (x i - m) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hm, ← Finset.sum_smul, hw1, one_smul, sub_self]
  rw [hzero, inner_zero_left, mul_zero, add_zero]

private theorem exists_mem_of_weighted_sum_le {ι : Type*} {s : Finset ι} {w f : ι → ℝ} {B : ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hle : ∑ i ∈ s, w i * f i ≤ B) :
    ∃ i ∈ s, f i ≤ B := by
  by_contra! hall
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hw1
    norm_num at hw1
  obtain ⟨i₀, hi₀, hpos⟩ : ∃ i₀ ∈ s, 0 < w i₀ := by
    by_contra! hle0
    have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (hle0 i hi) (hw0 i hi)
    linarith
  have hstrict : B < ∑ i ∈ s, w i * f i := by
    calc
      B = ∑ i ∈ s, w i * B := by rw [← Finset.sum_mul, hw1, one_mul]
      _ < ∑ i ∈ s, w i * f i := by
        refine Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left
          (le_of_lt (hall i hi)) (hw0 i hi)) ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hall i₀ hi₀) hpos⟩
  linarith

/-! ### Section 3.3: Variance Estimate from Pivotal Sampling (Lemma 4) -/

/-- **Lemma 4 (`lem:pivotal_sampling`, probabilistic form)**: for any vertices
$v : \mathrm{Fin}(d + 1) \to E$ in the closed unit ball of a complete real inner product space $E$,
integer $r \ge 1$, and barycentric coordinates $\lambda : \mathrm{Fin}(d + 1) \to \mathbb{R}$
satisfying $0 \le \lambda_i \le 1 / r$, $\sum_i \lambda_i = 1$, and $y = \sum_i \lambda_i v_i$,
there exists a probability measure $\mu$ on $r$-element subsets $R \subseteq \mathrm{Fin}(d + 1)$
with $\mathbb{E}_\mu[\frac{1}{r}\sum_{i \in R} v_i] = y$ and
$\mathbb{E}_\mu\lVert \frac{1}{r}\sum_{i \in R} v_i - y \rVert^2 \le
\frac{1}{r}(1 - \lVert y \rVert^2)$. -/
theorem exists_pivotal_measure_barycenter_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d r : ℕ} (hr : 1 ≤ r)
    (v : Fin (d + 1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (lam : Fin (d + 1) → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hlam_le : ∀ i, lam i ≤ (r : ℝ)⁻¹) {y : E} (hy : ∑ i, lam i • v i = y) :
    ∃ (μ : Measure {R : Finset (Fin (d + 1)) // R.card = r}),
      ∃ (_ : IsProbabilityMeasure μ),
        ∫ R, ((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) ∂μ = y ∧
        ∫ R, ‖((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - y‖ ^ 2 ∂μ ≤
          (r : ℝ)⁻¹ * (1 - ‖y‖ ^ 2) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  let π : Fin (d + 1) → ℝ := fun i ↦ (r : ℝ) * lam i
  have hπ0 : ∀ i, 0 ≤ π i := fun i ↦ mul_nonneg hr_pos.le (hlam0 i)
  have hπ1 : ∀ i, π i ≤ 1 := fun i ↦ by
    calc
      (r : ℝ) * lam i ≤ (r : ℝ) * (r : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (hlam_le i) hr_pos.le
      _ = 1 := mul_inv_cancel₀ hr_pos.ne'
  have hsum : ∑ i, π i = r := by
    dsimp only [π]
    rw [← Finset.mul_sum, hlam1, mul_one]
  refine ⟨ProbabilityTheory.pivotalSamplingMeasure r π hπ0 hπ1 hsum, inferInstance, ?_, ?_⟩
  · rw [ProbabilityTheory.integral_barycenter_pivotalSamplingMeasure hr hπ0 hπ1 hsum
      (fun _ ↦ rfl) v, hy]
  · rw [← hy]
    refine (ProbabilityTheory.integral_norm_barycenter_sub_sq_pivotalSamplingMeasure_le
      hr hπ0 hπ1 hsum (fun _ ↦ rfl) v).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
    have hsq := sum_weighted_norm_sq_le_one Finset.univ (fun i _ ↦ hlam0 i) hlam1
      (fun i _ ↦ hv i)
    linarith

/-- Euclidean specialization of `exists_pivotal_measure_barycenter_bound` on `EucSpace d`. -/
theorem exists_pivotal_measure_barycenter_bound_euclidean {d r : ℕ} (hr : 1 ≤ r)
    (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    (lam : Fin (d + 1) → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hlam_le : ∀ i, lam i ≤ (r : ℝ)⁻¹) {y : EucSpace d} (hy : ∑ i, lam i • v i = y) :
    ∃ (μ : Measure {R : Finset (Fin (d + 1)) // R.card = r}),
      ∃ (_ : IsProbabilityMeasure μ),
        ∫ R, ((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) ∂μ = y ∧
        ∫ R, ‖((r : ℝ)⁻¹ • ∑ i ∈ R.1, v i) - y‖ ^ 2 ∂μ ≤
          (r : ℝ)⁻¹ * (1 - ‖y‖ ^ 2) :=
  exists_pivotal_measure_barycenter_bound hr v hv lam hlam0 hlam1 hlam_le hy

/-- **Lemma 4 (`lem:pivotal_sampling`, deterministic realization form)**: in any real inner product
space $E$, if $\lVert v_i \rVert \le 1$ and $y = \sum_i \lambda_i v_i$ with
$0 \le \lambda_i \le 1 / r$ ($r \ge 1$) and $\sum_i \lambda_i = 1$, there exists an $r$-element
subset $R \subseteq \mathrm{Fin}(d + 1)$ satisfying
$\lVert \frac{1}{r}\sum_{i \in R} v_i - y \rVert^2 \le \frac{1}{r}(1 - \lVert y \rVert^2)$. -/
theorem exists_finset_barycenter_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d r : ℕ} (hr : 1 ≤ r)
    (v : Fin (d + 1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (lam : Fin (d + 1) → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hlam_le : ∀ i, lam i ≤ (r : ℝ)⁻¹) {y : E} (hy : ∑ i, lam i • v i = y) :
    ∃ R : Finset (Fin (d + 1)), R.card = r ∧
      ‖((r : ℝ)⁻¹ • ∑ i ∈ R, v i) - y‖ ^ 2 ≤ (r : ℝ)⁻¹ * (1 - ‖y‖ ^ 2) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨R, hcard, hbound⟩ :=
    ProbabilityTheory.exists_finset_card_norm_barycenter_sub_sq_le hr hlam0 hlam_le hlam1 v
  refine ⟨R, hcard, ?_⟩
  rw [← hy]
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le))
  have hsq := sum_weighted_norm_sq_le_one Finset.univ (fun i _ ↦ hlam0 i) hlam1 (fun i _ ↦ hv i)
  linarith

/-- Euclidean specialization of `exists_finset_barycenter_norm_sub_sq_le` on `EucSpace d`. -/
theorem exists_finset_barycenter_norm_sub_sq_le_euclidean {d r : ℕ} (hr : 1 ≤ r)
    (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    (lam : Fin (d + 1) → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hlam_le : ∀ i, lam i ≤ (r : ℝ)⁻¹) {y : EucSpace d} (hy : ∑ i, lam i • v i = y) :
    ∃ R : Finset (Fin (d + 1)), R.card = r ∧
      ‖((r : ℝ)⁻¹ • ∑ i ∈ R, v i) - y‖ ^ 2 ≤ (r : ℝ)⁻¹ * (1 - ‖y‖ ^ 2) :=
  exists_finset_barycenter_norm_sub_sq_le hr v hv lam hlam0 hlam1 hlam_le hy

/-! ### Section 3.4: Covering Bound for Barycentric Refinement (Proposition 3) -/

/-- Case 1 of Proposition 3 ($\lambda_0 \ge 1 / 2$): $y$ lies within distance $1 / 2$ of $v_0$ or
some edge midpoint $(v_0 + v_i) / 2$ (using subsets of cardinality $1$ or $2$). -/
private theorem exists_barycenter_card_le_two_of_half_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (v : Fin (d + 1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (d + 1) → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hlarge : (1 : ℝ) / 2 ≤ lam 0) {y : E} (hy : ∑ i, lam i • v i = y) :
    ∃ R : Finset (Fin (d + 1)), 1 ≤ R.card ∧ R.card ≤ 2 ∧
      ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - y‖ ≤ 1 / 2 := by
  let μ : Fin (d + 1) → ℝ := fun i ↦ if i = 0 then 2 * lam 0 - 1 else 2 * lam i
  let z : Fin (d + 1) → E := fun i ↦ if i = 0 then v 0 else (2 : ℝ)⁻¹ • (v 0 + v i)
  have hμ0 : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ μ i := by
    intro i _
    dsimp only [μ]
    split_ifs with h0
    · linarith
    · linarith [hlam0 i]
  have herase_lam : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i = 1 - lam 0 := by
    have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ (0 : Fin (d + 1)))
    linarith [hlam1]
  have hμ1 : ∑ i : Fin (d + 1), μ i = 1 := by
    rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ 0)]
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), μ i =
        2 * ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [μ, (Finset.mem_erase.mp hi).1]
    simp only [μ, ↓reduceIte, herase, herase_lam]
    ring
  have hz_sum : ∑ i : Fin (d + 1), μ i • z i = y := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ μ i • z i) (Finset.mem_univ 0)]
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), μ i • z i =
        (∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i) • v 0 +
          ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i • v i := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp only [μ, z, hi0, ↓reduceIte]
      rw [smul_smul, show 2 * lam i * (2 : ℝ)⁻¹ = lam i by ring, smul_add]
    rw [herase, herase_lam]
    simp only [μ, z, ↓reduceIte]
    have hv0_comb : (2 * lam 0 - 1) • v 0 + ((1 - lam 0) • v 0 +
        ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i • v i) =
        lam 0 • v 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i • v i := by
      rw [← add_assoc, ← add_smul]
      congr 2
      ring
    rw [hv0_comb, Finset.add_sum_erase Finset.univ (fun i ↦ lam i • v i) (Finset.mem_univ 0), hy]
  have hz_ball : ∀ i : Fin (d + 1), ‖z i - (2 : ℝ)⁻¹ • v 0‖ ≤ 1 / 2 := by
    intro i
    dsimp only [z]
    split_ifs with hi0
    · have heq : v 0 - (2 : ℝ)⁻¹ • v 0 = (2 : ℝ)⁻¹ • v 0 := by
        calc
          v 0 - (2 : ℝ)⁻¹ • v 0 = (1 : ℝ) • v 0 - (2 : ℝ)⁻¹ • v 0 := by rw [one_smul]
          _ = (1 - (2 : ℝ)⁻¹) • v 0 := (sub_smul 1 (2 : ℝ)⁻¹ (v 0)).symm
          _ = (2 : ℝ)⁻¹ • v 0 := by norm_num
      rw [heq, norm_smul, Real.norm_eq_abs]
      nlinarith [hv 0, norm_nonneg (v 0)]
    · have heq : (2 : ℝ)⁻¹ • (v 0 + v i) - (2 : ℝ)⁻¹ • v 0 = (2 : ℝ)⁻¹ • v i := by
        rw [smul_add, add_sub_cancel_left]
      rw [heq, norm_smul, Real.norm_eq_abs]
      nlinarith [hv i, norm_nonneg (v i)]
  have hvar := finset_variance_decomp Finset.univ hμ1 z y ((2 : ℝ)⁻¹ • v 0) hz_sum
  have hsum_le : ∑ i : Fin (d + 1), μ i * ‖z i - y‖ ^ 2 ≤ 1 / 4 := by
    have hball_sq : ∑ i : Fin (d + 1), μ i * ‖z i - (2 : ℝ)⁻¹ • v 0‖ ^ 2 ≤ 1 / 4 := by
      calc
        ∑ i : Fin (d + 1), μ i * ‖z i - (2 : ℝ)⁻¹ • v 0‖ ^ 2
          ≤ ∑ i : Fin (d + 1), μ i * (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hμ0 i hi)
            nlinarith [hz_ball i, norm_nonneg (z i - (2 : ℝ)⁻¹ • v 0)]
        _ = 1 / 4 := by rw [← Finset.sum_mul, hμ1, one_mul]
    nlinarith [hvar, hball_sq, sq_nonneg ‖y - (2 : ℝ)⁻¹ • v 0‖]
  obtain ⟨i, _, hi_le⟩ := exists_mem_of_weighted_sum_le hμ0 hμ1 hsum_le
  have hnorm_le : ‖z i - y‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (z i - y)]
  by_cases hi0 : i = 0
  · subst hi0
    refine ⟨{0}, by simp, by simp, ?_⟩
    simpa [z] using hnorm_le
  · have h0i : (0 : Fin (d + 1)) ≠ i := Ne.symm hi0
    refine ⟨{0, i}, ?_, ?_, ?_⟩
    · rw [Finset.card_pair h0i]
      omega
    · rw [Finset.card_pair h0i]
    · rw [Finset.card_pair h0i, Finset.sum_pair h0i]
      simpa [z, hi0] using hnorm_le

/-- Subcase 3a of Proposition 3 ($1 / 4 < \lambda_0 < 1 / 2$ and $\mu_i \le 1 / 2$ for all
$i \ge 1$) in a complete real inner product space: $y$ lies within distance $1 / 2$ of a barycenter
of $2$ or $3$ vertices. -/
private theorem exists_barycenter_card_le_three_case3a {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {lam : Fin (d + 1) → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam1 : ∑ i, lam i = 1) (hgt : (1 : ℝ) / 4 < lam 0) (hlt : lam 0 < 1 / 2)
    {y : E} (hy : ∑ i, lam i • v i = y)
    (hμ_le : ∀ j : {i : Fin (d + 1) // i ≠ 0}, lam j.1 / (1 - lam 0) ≤ 1 / 2) :
    ∃ R : Finset (Fin (d + 1)), 1 ≤ R.card ∧ R.card ≤ 3 ∧
      ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - y‖ ≤ 1 / 2 := by
  let ι₁ := {i : Fin (d + 1) // i ≠ 0}
  have hden_pos : 0 < 1 - lam 0 := by linarith
  let μ : ι₁ → ℝ := fun j ↦ lam j.1 / (1 - lam 0)
  have hμ0 : ∀ j : ι₁, 0 ≤ μ j := fun j ↦ div_nonneg (hlam0 j.1) hden_pos.le
  have hsum_lam_sub : ∑ j : ι₁, lam j.1 = 1 - lam 0 := by
    have hsub : ∑ j : ι₁, lam j.1 = ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i :=
      (Finset.sum_subtype (Finset.univ.erase (0 : Fin (d + 1))) (fun i ↦ by simp) lam).symm
    have her := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ (0 : Fin (d + 1)))
    linarith [hsub, her, hlam1]
  have hμ1 : ∑ j : ι₁, μ j = 1 := by
    dsimp only [μ]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_lam_sub]
    exact mul_inv_cancel₀ hden_pos.ne'
  let w : E := ∑ j : ι₁, μ j • v j.1
  have hw_norm : ‖w‖ ≤ 1 :=
    norm_finset_comb_le_one Finset.univ (fun j _ ↦ hμ0 j) hμ1 (fun j _ ↦ hv j.1)
  have hy_split : lam 0 • v 0 + (1 - lam 0) • w = y := by
    have h1 : (1 - lam 0) • w = ∑ j : ι₁, lam j.1 • v j.1 := by
      dsimp only [w, μ]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hden_pos.ne']
    have h2 : ∑ j : ι₁, lam j.1 • v j.1 =
        ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), lam i • v i :=
      (Finset.sum_subtype (Finset.univ.erase (0 : Fin (d + 1)))
        (fun i ↦ by simp) (fun i ↦ lam i • v i)).symm
    rw [h1, h2, Finset.add_sum_erase Finset.univ (fun i ↦ lam i • v i) (Finset.mem_univ 0), hy]
  have hv0w_norm : ‖v 0 - w‖ ≤ 1 + ‖w‖ := by
    calc
      ‖v 0 - w‖ ≤ ‖v 0‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 1 + ‖w‖ := by linarith [hv 0]
  have hv0w_sq : ‖v 0 - w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
    nlinarith [hv0w_norm, norm_nonneg (v 0 - w), norm_nonneg w]
  -- Branch 1: edge midpoint estimate (`eq:proof_barycenter_gamma_1`)
  by_cases hedge : 1 / 2 - lam 0 ≤ ‖w‖ / (2 * (1 + ‖w‖))
  · let Ept : ι₁ → E := fun j ↦ (2 : ℝ)⁻¹ • (v 0 + v j.1)
    have hE_sub : ∀ j : ι₁, Ept j - y =
        (2 : ℝ)⁻¹ • (v j.1 - w) + (1 / 2 - lam 0) • (v 0 - w) := by
      intro j
      dsimp only [Ept]
      have hw2 : (1 : ℝ) • w = (2 : ℝ)⁻¹ • w + (2 : ℝ)⁻¹ • w := by
        rw [← add_smul]
        norm_num
      simp only [← hy_split, smul_add, smul_sub, sub_smul, one_div, hw2]
      abel
    have hE_term : ∀ j : ι₁, μ j * ‖Ept j - y‖ ^ 2 =
        (1 / 4 : ℝ) * (μ j * ‖v j.1 - w‖ ^ 2) +
          (1 / 2 - lam 0) * ⟪μ j • (v j.1 - w), v 0 - w⟫ +
          μ j * ((1 / 2 - lam 0) ^ 2 * ‖v 0 - w‖ ^ 2) := by
      intro j
      rw [hE_sub j, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left]
      ring
    have hcross : ∑ j : ι₁, ⟪μ j • (v j.1 - w), v 0 - w⟫ = 0 := by
      rw [← sum_inner]
      have hzero : ∑ j : ι₁, μ j • (v j.1 - w) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hμ1, one_smul]
        exact sub_self w
      rw [hzero, inner_zero_left]
    have hvar_w : ∑ j : ι₁, μ j * ‖v j.1 - w‖ ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
      have hd := finset_variance_decomp Finset.univ hμ1 (fun j : ι₁ ↦ v j.1) w 0 rfl
      have h1 := sum_weighted_norm_sq_le_one Finset.univ (fun j _ ↦ hμ0 j) hμ1
        (fun j _ ↦ hv j.1)
      simp only [sub_zero] at hd
      linarith
    have hgam_sq : (1 / 2 - lam 0) ^ 2 * (1 + ‖w‖) ^ 2 ≤ ‖w‖ ^ 2 / 4 := by
      have hpos : 0 < 2 * (1 + ‖w‖) := by positivity
      have hmul : (1 / 2 - lam 0) * (2 * (1 + ‖w‖)) ≤ ‖w‖ :=
        (le_div_iff₀ hpos).mp hedge
      have hnn : 0 ≤ (1 / 2 - lam 0) * (1 + ‖w‖) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hsum_E : ∑ j : ι₁, μ j * ‖Ept j - y‖ ^ 2 ≤ 1 / 4 := by
      simp_rw [hE_term]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcross, mul_zero, add_zero, ← Finset.sum_mul, hμ1, one_mul]
      have h3 : (1 / 2 - lam 0) ^ 2 * ‖v 0 - w‖ ^ 2 ≤ (1 / 2 - lam 0) ^ 2 * (1 + ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hv0w_sq (sq_nonneg _)
      linarith
    obtain ⟨j, _, hj_le⟩ :=
      exists_mem_of_weighted_sum_le (fun j _ ↦ hμ0 j) hμ1 hsum_E
    have hnorm_le : ‖Ept j - y‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (Ept j - y)]
    refine ⟨{0, j.1}, ?_, ?_, ?_⟩
    · rw [Finset.card_pair j.2.symm]
      omega
    · rw [Finset.card_pair j.2.symm]
      omega
    · rw [Finset.card_pair j.2.symm, Finset.sum_pair j.2.symm]
      simpa [Ept] using hnorm_le
  -- Branch 2: triple barycenter estimate (`eq:barycenter_estimate_triple`)
  · have hgt_edge : ‖w‖ / (2 * (1 + ‖w‖)) < 1 / 2 - lam 0 := lt_of_not_ge hedge
    let π : ι₁ → ℝ := fun j ↦ (2 : ℝ) * μ j
    have hπ0 : ∀ j : ι₁, 0 ≤ π j := fun j ↦ mul_nonneg (by norm_num) (hμ0 j)
    have hπ1 : ∀ j : ι₁, π j ≤ 1 := fun j ↦ by
      dsimp only [π]
      linarith [hμ_le j]
    have hsum_π : ∑ j : ι₁, π j = (2 : ℕ) := by
      dsimp only [π]
      rw [← Finset.mul_sum, hμ1]
      norm_num
    let p_law := ProbabilityTheory.pivotalSamplingPMF 2 π hπ0 hπ1 hsum_π
    let ν := ProbabilityTheory.pivotalSamplingMeasure 2 π hπ0 hπ1 hsum_π
    let ppt : {S : Finset ι₁ // S.card = 2} → E := fun S ↦ (2 : ℝ)⁻¹ • ∑ j ∈ S.1, v j.1
    let Bpt : {S : Finset ι₁ // S.card = 2} → E :=
      fun S ↦ (3 : ℝ)⁻¹ • (v 0 + ∑ j ∈ S.1, v j.1)
    have hp_mean : ∑ S : {S : Finset ι₁ // S.card = 2}, (p_law S).toReal • ppt S = w := by
      have hm := ProbabilityTheory.integral_barycenter_pivotalSamplingMeasure
        (by omega : 1 ≤ 2) hπ0 hπ1 hsum_π (fun _ ↦ rfl) (fun j : ι₁ ↦ v j.1)
      rw [ProbabilityTheory.integral_pivotalSamplingMeasure] at hm
      exact hm
    have hp_var : ∑ S : {S : Finset ι₁ // S.card = 2},
        (p_law S).toReal * ‖ppt S - w‖ ^ 2 ≤ (1 / 2 : ℝ) * (1 - ‖w‖ ^ 2) := by
      have hv_le := ProbabilityTheory.integral_norm_barycenter_sub_sq_pivotalSamplingMeasure_le
        (by omega : 1 ≤ 2) hπ0 hπ1 hsum_π (fun _ ↦ rfl) (fun j : ι₁ ↦ v j.1)
      rw [ProbabilityTheory.integral_pivotalSamplingMeasure] at hv_le
      simp only [smul_eq_mul] at hv_le
      refine hv_le.trans ?_
      have h1 := sum_weighted_norm_sq_le_one Finset.univ (fun j _ ↦ hμ0 j) hμ1
        (fun j _ ↦ hv j.1)
      nlinarith
    have hB_sub : ∀ S : {S : Finset ι₁ // S.card = 2},
        Bpt S - y = (2 / 3 : ℝ) • (ppt S - w) + (1 / 3 - lam 0) • (v 0 - w) := by
      intro S
      dsimp only [Bpt, ppt]
      have hw3 : (1 : ℝ) • w = (2 / 3 : ℝ) • w + (3 : ℝ)⁻¹ • w := by
        rw [← add_smul]
        norm_num
      simp only [← hy_split, smul_add, smul_sub, smul_smul,
        show (2 / 3 : ℝ) * (2 : ℝ)⁻¹ = (3 : ℝ)⁻¹ by norm_num, sub_smul, one_div, hw3]
      abel
    have hB_term : ∀ S : {S : Finset ι₁ // S.card = 2},
        (p_law S).toReal * ‖Bpt S - y‖ ^ 2 =
          (4 / 9 : ℝ) * ((p_law S).toReal * ‖ppt S - w‖ ^ 2) +
          (4 / 3 * (1 / 3 - lam 0)) * ⟪(p_law S).toReal • (ppt S - w), v 0 - w⟫ +
          (p_law S).toReal * ((1 / 3 - lam 0) ^ 2 * ‖v 0 - w‖ ^ 2) := by
      intro S
      rw [hB_sub S, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left]
      ring
    have hp_sum1 : ∑ S : {S : Finset ι₁ // S.card = 2}, (p_law S).toReal = 1 := by
      have h1 := ProbabilityTheory.integral_pivotalSamplingMeasure hπ0 hπ1 hsum_π
        (fun _ ↦ (1 : ℝ))
      simpa [ν, p_law] using h1.symm
    have hcross_B : ∑ S : {S : Finset ι₁ // S.card = 2},
        ⟪(p_law S).toReal • (ppt S - w), v 0 - w⟫ = 0 := by
      rw [← sum_inner]
      have hzero : ∑ S : {S : Finset ι₁ // S.card = 2}, (p_law S).toReal • (ppt S - w) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hp_mean, ← Finset.sum_smul, hp_sum1,
          one_smul, sub_self]
      rw [hzero, inner_zero_left]
    have hB_est : ∑ S : {S : Finset ι₁ // S.card = 2}, (p_law S).toReal * ‖Bpt S - y‖ ^ 2 ≤
        (2 / 9 : ℝ) * (1 - ‖w‖ ^ 2) + (1 / 3 - lam 0) ^ 2 * (1 + ‖w‖) ^ 2 := by
      simp_rw [hB_term]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcross_B, mul_zero, add_zero, ← Finset.sum_mul, hp_sum1, one_mul]
      have h3 : (1 / 3 - lam 0) ^ 2 * ‖v 0 - w‖ ^ 2 ≤ (1 / 3 - lam 0) ^ 2 * (1 + ‖w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hv0w_sq (sq_nonneg _)
      linarith
    have hB_quarter :
        (2 / 9 : ℝ) * (1 - ‖w‖ ^ 2) + (1 / 3 - lam 0) ^ 2 * (1 + ‖w‖) ^ 2 ≤ 1 / 4 := by
      by_cases h13 : lam 0 ≤ 1 / 3
      · have hdiff_sq : (1 / 3 - lam 0) ^ 2 ≤ 1 / 144 := by nlinarith
        have hmul : (1 / 3 - lam 0) ^ 2 * (1 + ‖w‖) ^ 2 ≤ (1 / 144 : ℝ) * (1 + ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
        nlinarith [norm_nonneg w, hw_norm]
      · have hgt13 : (1 : ℝ) / 3 < lam 0 := lt_of_not_ge h13
        have hpos : 0 < 2 * (1 + ‖w‖) := by positivity
        have hmul : ‖w‖ < (1 / 2 - lam 0) * (2 * (1 + ‖w‖)) :=
          (div_lt_iff₀ hpos).mp hgt_edge
        have hgam : (lam 0 - 1 / 3) * (1 + ‖w‖) < (1 - 2 * ‖w‖) / 6 := by linarith
        have hgam_pos : 0 < (lam 0 - 1 / 3) * (1 + ‖w‖) :=
          mul_pos (by linarith) (by positivity)
        have hgam_sq : (1 / 3 - lam 0) ^ 2 * (1 + ‖w‖) ^ 2 ≤ (1 - 2 * ‖w‖) ^ 2 / 36 := by
          nlinarith
        nlinarith [norm_nonneg w]
    obtain ⟨S, _, hS_le⟩ := exists_mem_of_weighted_sum_le
      (fun S _ ↦ ENNReal.toReal_nonneg) hp_sum1 (hB_est.trans hB_quarter)
    have hnorm_le : ‖Bpt S - y‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (Bpt S - y)]
    let R : Finset (Fin (d + 1)) := insert 0 (S.1.map (Function.Embedding.subtype _))
    have h0_notMem : (0 : Fin (d + 1)) ∉ S.1.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      intro j _
      exact j.2
    have hR_card : R.card = 3 := by
      rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_map, S.2]
    refine ⟨R, by omega, by omega, ?_⟩
    have hR_sum : ∑ i ∈ R, v i = v 0 + ∑ j ∈ S.1, v j.1 := by
      rw [Finset.sum_insert h0_notMem, Finset.sum_map]
      rfl
    rw [hR_card, hR_sum]
    simpa [Bpt] using hnorm_le

/-- Subcase 3b of Proposition 3 ($1 / 4 < \lambda_0 < 1 / 2$, ordered $\lambda$, and
$\mu_1 > 1 / 2$): $y$ lies within distance $1 / 2$ of $(v_0 + v_1) / 2$ or $(v_0 + v_1 + v_i) / 3$
(using subsets of cardinality $2$ or $3$). -/
private theorem exists_barycenter_card_le_three_case3b {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (v : Fin (d + 1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (d + 1) → ℝ} (hanti : Antitone lam) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam1 : ∑ i, lam i = 1) (hgt : (1 : ℝ) / 4 < lam 0) (hlt : lam 0 < 1 / 2)
    {y : E} (hy : ∑ i, lam i • v i = y)
    (hnot : ¬ ∀ j : {i : Fin (d + 1) // i ≠ 0}, lam j.1 / (1 - lam 0) ≤ 1 / 2) :
    ∃ R : Finset (Fin (d + 1)), 1 ≤ R.card ∧ R.card ≤ 3 ∧
      ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - y‖ ≤ 1 / 2 := by
  push Not at hnot
  obtain ⟨j_big, hj_big⟩ := hnot
  have hd1 : 1 ≤ d := by
    have hj_ne : j_big.1.1 ≠ 0 := Fin.val_ne_of_ne j_big.2
    have hj_lt := j_big.1.isLt
    omega
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (d + 1)) ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₁] at this
  have hi₁_le_j : i₁ ≤ j_big.1 := by
    rw [Fin.le_def]
    have hj_ne : j_big.1.1 ≠ 0 := Fin.val_ne_of_ne j_big.2
    simp only [i₁]
    omega
  have hden_pos : 0 < 1 - lam 0 := by linarith
  have hlam1_le0 : lam i₁ ≤ lam 0 := hanti (Fin.zero_le i₁)
  have hlam1_gt : (1 - lam 0) / 2 < lam i₁ := by
    have h1 : (1 - lam 0) / 2 < lam j_big.1 := by
      have := (lt_div_iff₀ hden_pos).mp hj_big
      linarith
    exact h1.trans_le (hanti hi₁_le_j)
  let S₂ : Finset (Fin (d + 1)) := (Finset.univ.erase 0).erase i₁
  let ν : ℝ := 1 - lam 0 - lam i₁
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith
  have hsum_S₂ : ∑ i ∈ S₂, lam i = ν := by
    have hsplit : ∑ i : Fin (d + 1), lam i = lam 0 + lam i₁ + ∑ i ∈ S₂, lam i := by
      rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ 0),
        ← Finset.add_sum_erase (Finset.univ.erase 0) lam
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩), add_assoc]
    linarith [hlam1, hsplit]
  let η : Fin (d + 1) → ℝ := fun i ↦ lam i / ν
  have hη0 : ∀ i ∈ S₂, 0 ≤ η i := fun i _ ↦ div_nonneg (hlam0 i) hν_pos.le
  have hη1 : ∑ i ∈ S₂, η i = 1 := by
    dsimp only [η]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_S₂]
    exact mul_inv_cancel₀ hν_pos.ne'
  let z : E := ∑ i ∈ S₂, η i • v i
  have hz_norm : ‖z‖ ≤ 1 := norm_finset_comb_le_one S₂ hη0 hη1 fun i _ ↦ hv i
  have hy_eq : lam 0 • v 0 + lam i₁ • v i₁ + ν • z = y := by
    have hνz : ν • z = ∑ i ∈ S₂, lam i • v i := by
      dsimp only [z, η]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hν_pos.ne']
    rw [hνz, add_assoc, Finset.add_sum_erase (Finset.univ.erase 0) (fun i ↦ lam i • v i)
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
      Finset.add_sum_erase Finset.univ (fun i ↦ lam i • v i) (Finset.mem_univ 0), hy]
  by_cases hν_le : ν ≤ 1 / 4
  · let E01 : E := (2 : ℝ)⁻¹ • (v 0 + v i₁)
    have hdiff : E01 - y =
        (1 / 2 - lam 0) • v 0 + (1 / 2 - lam i₁) • v i₁ - ν • z := by
      dsimp only [E01]
      rw [← hy_eq]
      dsimp only [ν]
      rw [smul_add, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, sub_smul, sub_smul, sub_smul, sub_smul,
        one_smul]
      abel_nf
    have hnorm : ‖E01 - y‖ ≤ 1 / 2 := by
      calc
        ‖E01 - y‖ ≤ ‖(1 / 2 - lam 0) • v 0 + (1 / 2 - lam i₁) • v i₁‖ + ‖ν • z‖ := by
          rw [hdiff]
          exact norm_sub_le _ _
        _ ≤ ‖(1 / 2 - lam 0) • v 0‖ + ‖(1 / 2 - lam i₁) • v i₁‖ + ‖ν • z‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ = (1 / 2 - lam 0) * ‖v 0‖ + (1 / 2 - lam i₁) * ‖v i₁‖ + ν * ‖z‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (by linarith),
            abs_of_pos hν_pos]
        _ ≤ (1 / 2 - lam 0) * 1 + (1 / 2 - lam i₁) * 1 + ν * 1 := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hv 0) (by linarith)
          · exact mul_le_mul_of_nonneg_left (hv i₁) (by linarith)
          · exact mul_le_mul_of_nonneg_left hz_norm hν_pos.le
        _ = 2 * ν := by dsimp only [ν]; ring
        _ ≤ 1 / 2 := by linarith
    refine ⟨{0, i₁}, ?_, ?_, ?_⟩
    · rw [Finset.card_pair h01]
      omega
    · rw [Finset.card_pair h01]
      omega
    · rw [Finset.card_pair h01, Finset.sum_pair h01]
      simpa [E01] using hnorm
  · have hν_gt : (1 : ℝ) / 4 < ν := lt_of_not_ge hν_le
    have hlam1_quarter : (1 : ℝ) / 4 < lam i₁ := by linarith
    have hν_half : ν < 1 / 2 := by dsimp only [ν]; linarith
    let Bi : Fin (d + 1) → E := fun i ↦ (3 : ℝ)⁻¹ • (v 0 + v i₁ + v i)
    let b : E := (3 : ℝ)⁻¹ • (v 0 + v i₁ + z)
    have hB_mean : ∑ i ∈ S₂, η i • Bi i = b := by
      dsimp only [Bi, b]
      simp_rw [smul_comm _ (3 : ℝ)⁻¹]
      rw [← Finset.smul_sum]
      congr 1
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hη1, one_smul]
      rfl
    have hBi_sub_b : ∀ i : Fin (d + 1), Bi i - b = (3 : ℝ)⁻¹ • (v i - z) := by
      intro i
      dsimp only [Bi, b]
      rw [← smul_sub]
      congr 1
      abel
    have hvar_B : ∑ i ∈ S₂, η i * ‖Bi i - b‖ ^ 2 ≤ 1 / 9 := by
      have hterm : ∀ i ∈ S₂, η i * ‖Bi i - b‖ ^ 2 = (1 / 9 : ℝ) * (η i * ‖v i - z‖ ^ 2) := by
        intro i _
        rw [hBi_sub_b i, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hd := finset_variance_decomp S₂ hη1 v z 0 rfl
      have h1 := sum_weighted_norm_sq_le_one S₂ hη0 hη1 fun i _ ↦ hv i
      simp only [sub_zero] at hd
      nlinarith [sq_nonneg ‖z‖]
    have hl1_bound : |lam 0 - 1 / 3| + |lam i₁ - 1 / 3| + |ν - 1 / 3| ≤ 1 / 3 := by
      have hsum3 : (lam 0 - 1 / 3) + (lam i₁ - 1 / 3) + (ν - 1 / 3) = 0 := by
        dsimp only [ν]; ring
      rcases abs_cases (lam 0 - 1 / 3) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (lam i₁ - 1 / 3) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (ν - 1 / 3) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hby_norm : ‖b - y‖ ≤ 1 / 3 := by
      have hsub : y - b =
          (lam 0 - 1 / 3) • v 0 + (lam i₁ - 1 / 3) • v i₁ + (ν - 1 / 3) • z := by
        rw [← hy_eq]
        dsimp only [b, ν]
        simp only [smul_add, sub_smul, one_smul, one_div]
        abel
      rw [norm_sub_rev, hsub]
      calc
        ‖(lam 0 - 1 / 3) • v 0 + (lam i₁ - 1 / 3) • v i₁ + (ν - 1 / 3) • z‖
          ≤ ‖(lam 0 - 1 / 3) • v 0‖ + ‖(lam i₁ - 1 / 3) • v i₁‖ + ‖(ν - 1 / 3) • z‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = |lam 0 - 1 / 3| * ‖v 0‖ + |lam i₁ - 1 / 3| * ‖v i₁‖ + |ν - 1 / 3| * ‖z‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |lam 0 - 1 / 3| * 1 + |lam i₁ - 1 / 3| * 1 + |ν - 1 / 3| * 1 := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left (hv 0) (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left (hv i₁) (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left hz_norm (abs_nonneg _)
        _ ≤ 1 / 3 := by linarith
    have hsum_B : ∑ i ∈ S₂, η i * ‖Bi i - y‖ ^ 2 ≤ 1 / 4 := by
      have hd := finset_variance_decomp S₂ hη1 Bi b y hB_mean
      nlinarith [hd, hvar_B, hby_norm, norm_nonneg (b - y)]
    obtain ⟨i, hiS₂, hi_le⟩ := exists_mem_of_weighted_sum_le hη0 hη1 hsum_B
    have hnorm_le : ‖Bi i - y‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (Bi i - y)]
    have hi1_ne : i ≠ i₁ := (Finset.mem_erase.mp hiS₂).1
    have hi0_ne : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hiS₂).2).1
    let R : Finset (Fin (d + 1)) := insert 0 (insert i₁ {i})
    have h0_not : (0 : Fin (d + 1)) ∉ insert i₁ ({i} : Finset (Fin (d + 1))) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨h01, Ne.symm hi0_ne⟩
    have hi₁_not : i₁ ∉ ({i} : Finset (Fin (d + 1))) := by
      rw [Finset.mem_singleton]
      exact Ne.symm hi1_ne
    have hR_card : R.card = 3 := by
      dsimp only [R]
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem hi₁_not,
        Finset.card_singleton]
    have hR_sum : ∑ j ∈ R, v j = v 0 + v i₁ + v i := by
      dsimp only [R]
      rw [Finset.sum_insert h0_not, Finset.sum_insert hi₁_not, Finset.sum_singleton, add_assoc]
    refine ⟨R, by omega, by omega, ?_⟩
    rw [hR_card, hR_sum]
    simpa [Bi] using hnorm_le

/-- Combined Case 3 ($1 / 4 < \lambda_0 < 1 / 2$, ordered $\lambda$) in any real inner product
space $E$: passes through $\mathrm{span}_{\mathbb{R}}(\mathrm{range}\,v)$ so completeness holds
automatically, yielding a subset of cardinality at most $3$. -/
private theorem exists_barycenter_card_le_three_case3 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (v : Fin (d + 1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (d + 1) → ℝ} (hanti : Antitone lam) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam1 : ∑ i, lam i = 1) (hgt : (1 : ℝ) / 4 < lam 0) (hlt : lam 0 < 1 / 2)
    {y : E} (hy : ∑ i, lam i • v i = y) :
    ∃ R : Finset (Fin (d + 1)), 1 ≤ R.card ∧ R.card ≤ 3 ∧
      ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - y‖ ≤ 1 / 2 := by
  by_cases hμ : ∀ j : {i : Fin (d + 1) // i ≠ 0}, lam j.1 / (1 - lam 0) ≤ 1 / 2
  · let V : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    let vV : Fin (d + 1) → V := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
    let yV : V := ∑ i, lam i • vV i
    have hvV : ∀ i, ‖vV i‖ ≤ 1 := fun i ↦ by simpa [vV] using hv i
    obtain ⟨R, hR1, hR3, hRnorm⟩ :=
      exists_barycenter_card_le_three_case3a vV hvV hlam0 hlam1 hgt hlt rfl hμ
    refine ⟨R, hR1, hR3, ?_⟩
    have hcoe : (((R.card : ℝ)⁻¹ • (∑ i ∈ R, vV i) - yV : V) : E) =
        (R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - y := by
      simp [vV, yV, hy]
    rwa [← hcoe, Submodule.norm_coe]
  · exact exists_barycenter_card_le_three_case3b v hv hanti hlam0 hlam1 hgt hlt hy hμ

/-- **Proposition 3 (`prop:steiner_covering_barycentric`, four-vertex strengthened form)**: in any
real inner product space $E$, for any vertices $v : \mathrm{Fin}(d + 1) \to E$ in the closed unit
ball ($\lVert v_i \rVert \le 1$) and any $y \in \mathrm{conv}(\mathrm{range}\,v)$, there exists a
subset $R \subseteq \mathrm{Fin}(d + 1)$ of cardinality $1 \le |R| \le 4$ whose equal-weight
barycenter satisfies $\lVert \frac{1}{|R|}\sum_{i \in R} v_i - y \rVert \le 1 / 2$. -/
theorem exists_barycenter_card_le_four_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (v : Fin (d + 1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ R : Finset (Fin (d + 1)), 1 ≤ R.card ∧ R.card ≤ 4 ∧
      ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - y‖ ≤ 1 / 2 := by
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff.mp hy
  let σ : Equiv.Perm (Fin (d + 1)) := Tuple.sort (fun i ↦ OrderDual.toDual (lam i))
  let lam' : Fin (d + 1) → ℝ := fun i ↦ lam (σ i)
  let v' : Fin (d + 1) → E := fun i ↦ v (σ i)
  have hanti : Antitone lam' := by
    intro i j hij
    exact Tuple.monotone_sort (fun k ↦ OrderDual.toDual (lam k)) hij
  have hlam'0 : ∀ i, 0 ≤ lam' i := fun i ↦ hlam0 (σ i)
  have hlam'1 : ∑ i, lam' i = 1 := by
    dsimp only [lam']
    rw [Equiv.sum_comp σ lam, hlam1]
  have hv' : ∀ i, ‖v' i‖ ≤ 1 := fun i ↦ hv (σ i)
  have hcomb' : ∑ i, lam' i • v' i = y := by
    dsimp only [lam', v']
    rw [Equiv.sum_comp σ (fun i ↦ lam i • v i), hcomb]
  suffices hsorted : ∃ R' : Finset (Fin (d + 1)), 1 ≤ R'.card ∧ R'.card ≤ 4 ∧
      ‖(R'.card : ℝ)⁻¹ • (∑ i ∈ R', v' i) - y‖ ≤ 1 / 2 by
    obtain ⟨R', h1, h4, hdist⟩ := hsorted
    refine ⟨R'.map σ.toEmbedding, by simpa using h1, by simpa using h4, ?_⟩
    rw [Finset.card_map, Finset.sum_map]
    exact hdist
  by_cases hhalf : (1 : ℝ) / 2 ≤ lam' 0
  · obtain ⟨R', h1, h2, hdist⟩ :=
      exists_barycenter_card_le_two_of_half_le v' hv' hlam'0 hlam'1 hhalf hcomb'
    exact ⟨R', h1, by omega, hdist⟩
  · by_cases hquarter : lam' 0 ≤ 1 / 4
    · have hle4 : ∀ i : Fin (d + 1), lam' i ≤ ((4 : ℕ) : ℝ)⁻¹ := fun i ↦ by
        have hi : lam' i ≤ lam' 0 := hanti (Fin.zero_le i)
        norm_num
        linarith
      obtain ⟨R', hcard, hsq⟩ :=
        exists_finset_barycenter_norm_sub_sq_le (by omega : 1 ≤ 4) v' hv' lam' hlam'0 hlam'1
          hle4 hcomb'
      refine ⟨R', by omega, by omega, ?_⟩
      rw [hcard]
      have hsq_quarter : ‖((4 : ℕ) : ℝ)⁻¹ • (∑ i ∈ R', v' i) - y‖ ^ 2 ≤ 1 / 4 := by
        nlinarith [hsq, sq_nonneg ‖y‖]
      nlinarith [norm_nonneg (((4 : ℕ) : ℝ)⁻¹ • (∑ i ∈ R', v' i) - y)]
    · obtain ⟨R', h1, h3, hdist⟩ := exists_barycenter_card_le_three_case3 v' hv' hanti
        hlam'0 hlam'1 (lt_of_not_ge hquarter) (lt_of_not_ge hhalf) hcomb'
      exact ⟨R', h1, by omega, hdist⟩

/-- Euclidean specialization of `exists_barycenter_card_le_four_norm_sub_le` on `EucSpace d`. -/
theorem exists_barycenter_card_le_four_norm_sub_le_euclidean {d : ℕ}
    (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ R : Finset (Fin (d + 1)), 1 ≤ R.card ∧ R.card ≤ 4 ∧
      ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - y‖ ≤ 1 / 2 :=
  exists_barycenter_card_le_four_norm_sub_le v hv hy

/-- Unit-ball Euclidean covering bound $1 / 2$ for barycentric refinement in any complete real
inner product space $E$: every $y \in \mathrm{conv}(\mathrm{range}\,v)$ lies within distance $1 / 2$
of `Set.range v ∪ euclideanSteinerPoints .barycentric v`. -/
theorem steiner_covering_barycentric_unitBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints .barycentric v, ‖x - y‖ ≤ 1 / 2 := by
  obtain ⟨R, h1, _, hdist⟩ := exists_barycenter_card_le_four_norm_sub_le v hv hy
  refine ⟨(R.card : ℝ)⁻¹ • ∑ i ∈ R, v i, ?_, hdist⟩
  by_cases hcard1 : R.card = 1
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    left
    simp
  · right
    rw [euclideanSteinerPoints_barycentric]
    exact ⟨R, by omega, rfl⟩

/-- Scaled-ball Euclidean covering bound $(1 / 2)\,\delta$ ($\delta \ge 0$) for barycentric
refinement in any complete real inner product space $E$. -/
theorem steiner_covering_barycentric_steinerPoints_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (v : Fin (d + 1) → E)
    (c₀ : E) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i, ‖v i - c₀‖ ≤ δ)
    {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints .barycentric v,
      ‖x - y‖ ≤ coveringAlpha .barycentric d * δ := by
  rw [coveringAlpha_barycentric]
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff.mp hy
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hv_eq : ∀ i, v i = c₀ := fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hv i))
    have hy_eq : y = c₀ := by
      rw [← hcomb]
      simp only [hv_eq, ← Finset.sum_smul, hlam1, one_smul]
    refine ⟨v 0, Or.inl (Set.mem_range_self 0), ?_⟩
    rw [hv_eq 0, hy_eq, sub_self, norm_zero, mul_zero]
  · let v' : Fin (d + 1) → E := fun i ↦ δ⁻¹ • (v i - c₀)
    let y' : E := δ⁻¹ • (y - c₀)
    have hv' : ∀ i, ‖v' i‖ ≤ 1 := fun i ↦ by
      dsimp only [v']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
      exact (inv_mul_le_iff₀ hδ_pos).mpr (by simpa using hv i)
    have hy' : y' ∈ convexHull ℝ (Set.range v') := by
      rw [mem_convexHull_range_iff]
      refine ⟨lam, hlam0, hlam1, ?_⟩
      dsimp only [v', y']
      simp_rw [smul_comm _ δ⁻¹]
      rw [← Finset.smul_sum]
      congr 1
      simp only [smul_sub, Finset.sum_sub_distrib, hcomb, ← Finset.sum_smul, hlam1, one_smul]
    obtain ⟨R, h1, _, hdist⟩ := exists_barycenter_card_le_four_norm_sub_le v' hv' hy'
    let x : E := (R.card : ℝ)⁻¹ • ∑ i ∈ R, v i
    have hx_mem : x ∈ Set.range v ∪ euclideanSteinerPoints .barycentric v := by
      by_cases hcard1 : R.card = 1
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard1
        left
        simp [x]
      · right
        rw [euclideanSteinerPoints_barycentric]
        exact ⟨R, by omega, rfl⟩
    have hx_scale : x - y = δ • ((R.card : ℝ)⁻¹ • (∑ i ∈ R, v' i) - y') := by
      have hR_pos : (0 : ℝ) < R.card := by exact_mod_cast h1
      have hsum_v' : ∑ i ∈ R, v' i = δ⁻¹ • ((∑ i ∈ R, v i) - (R.card : ℝ) • c₀) := by
        dsimp only [v']
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ]
      have hbary_v' : (R.card : ℝ)⁻¹ • ∑ i ∈ R, v' i = δ⁻¹ • (x - c₀) := by
        rw [hsum_v', smul_comm ((R.card : ℝ)⁻¹) δ⁻¹, smul_sub, smul_smul,
          inv_mul_cancel₀ hR_pos.ne', one_smul]
      rw [hbary_v']
      dsimp only [y']
      rw [← smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, sub_sub_sub_cancel_right]
    refine ⟨x, hx_mem, ?_⟩
    rw [hx_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hdist hδ_pos.le

/-- Scaled-ball Euclidean covering bound $(1 / 2)\,\delta$ ($\delta \ge 0$) for barycentric
refinement in $\mathbb{R}^d$ (`EucSpace d`). -/
theorem steiner_covering_barycentric_ball {d : ℕ} (v : Fin (d + 1) → EucSpace d)
    (c₀ : EucSpace d) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i, ‖v i - c₀‖ ≤ δ)
    {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints .barycentric v, ‖x - y‖ ≤ (1 / 2 : ℝ) * δ := by
  simpa only [coveringAlpha_barycentric] using
    steiner_covering_barycentric_steinerPoints_ball v c₀ hδ hv hy

/-- Unit-ball Euclidean covering bound (`coveringAlpha .barycentric d = 1 / 2`) for barycentric
refinement in $\mathbb{R}^d$ (`EucSpace d`). -/
theorem steiner_covering_barycentric {d : ℕ} (v : Fin (d + 1) → EucSpace d)
    (hv : ∀ i, ‖v i‖ ≤ 1) {y : EucSpace d} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ x ∈ Set.range v ∪ euclideanSteinerPoints .barycentric v,
      ‖x - y‖ ≤ coveringAlpha .barycentric d := by
  rw [coveringAlpha_barycentric]
  exact steiner_covering_barycentric_unitBall v hv hy

/-! ### Section 3.4: Regular-Simplex Covering Radii for Restricted Barycenters (Remark 5) -/

/-- Equal-weight face barycenters $Y_{\le k}$ of nonempty subsets of cardinality at most $k$ of a
vertex tuple $v : \mathrm{Fin}(d + 1) \to E$. -/
noncomputable def boundedCardBarycenters {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (k : ℕ) (v : Fin (d + 1) → E) : Set E :=
  {x : E | ∃ R : Finset (Fin (d + 1)), R.Nonempty ∧ R.card ≤ k ∧
    x = (R.card : ℝ)⁻¹ • ∑ i ∈ R, v i}

theorem boundedCardBarycenters_def {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (k : ℕ) (v : Fin (d + 1) → E) :
    boundedCardBarycenters k v =
      {x : E | ∃ R : Finset (Fin (d + 1)), R.Nonempty ∧ R.card ≤ k ∧
        x = (R.card : ℝ)⁻¹ • ∑ i ∈ R, v i} := by
  rfl

@[simp]
theorem mem_boundedCardBarycenters_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {d k : ℕ}
    {v : Fin (d + 1) → E} {x : E} :
    x ∈ boundedCardBarycenters k v ↔
      ∃ R : Finset (Fin (d + 1)), R.Nonempty ∧ R.card ≤ k ∧
        x = (R.card : ℝ)⁻¹ • ∑ i ∈ R, v i := by
  rfl

/-- Exact Gram norm-squared formula for linear combinations of a regular spherical simplex:
$\lVert \sum_i c_i v_i \rVert^2 = \frac{d + 1}{d}\sum_i c_i^2 - \frac{1}{d}(\sum_i c_i)^2$. -/
private theorem regularSimplex_norm_sum_smul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → E}
    (hunit : ∀ i, ‖v i‖ = 1) (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ))
    (c : Fin (d + 1) → ℝ) :
    ‖∑ i, c i • v i‖ ^ 2 =
      (((d : ℝ) + 1) / (d : ℝ)) * (∑ i, c i ^ 2) - (1 / (d : ℝ)) * (∑ i, c i) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right, Finset.mul_sum]
  have hpair : ∀ i j : Fin (d + 1),
      c i * (c j * ⟪v i, v j⟫) =
        (if i = j then (((d : ℝ) + 1) / (d : ℝ)) * c i ^ 2 else 0) -
          (1 / (d : ℝ)) * (c i * c j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hii : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
      simp only [↓reduceIte, hii]; field_simp; ring
    · simp only [hij, ↓reduceIte, zero_sub, hinner i j hij]; ring
  simp_rw [hpair, Finset.sum_sub_distrib]
  have hdiag : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      if i = j then (((d : ℝ) + 1) / (d : ℝ)) * c i ^ 2 else 0) =
      (((d : ℝ) + 1) / (d : ℝ)) * ∑ i, c i ^ 2 := by
    have hinner_sum : ∀ i : Fin (d + 1),
        (∑ j : Fin (d + 1), if i = j then (((d : ℝ) + 1) / (d : ℝ)) * c i ^ 2 else 0) =
          (((d : ℝ) + 1) / (d : ℝ)) * c i ^ 2 := fun i ↦ by simp
    simp_rw [hinner_sum, ← Finset.mul_sum]
  have hoff : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 / (d : ℝ)) * (c i * c j)) =
      (1 / (d : ℝ)) * (∑ i, c i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [← Finset.mul_sum, hdiag, hoff]

private theorem regularSimplex_sum_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → E}
    (hunit : ∀ i, ‖v i‖ = 1) (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    ∑ i, v i = 0 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsq : ‖∑ i : Fin (d + 1), (1 : ℝ) • v i‖ ^ 2 = 0 := by
    rw [regularSimplex_norm_sum_smul_sq hd hunit hinner]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast; field_simp; ring
  simpa only [one_smul] using norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For any regular simplex $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ ($d \ge 1$) on $S^{d-1}$ and
every vertex $v_i$, both $0$ and $(1 / 2)\,v_i$ belong to $\mathrm{conv}(\mathrm{range}\,v)$. -/
theorem regularSimplex_half_vertex_mem_convexHull {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) (i : Fin (d + 1)) :
    (0 : EucSpace d) ∈ convexHull ℝ (Set.range v) ∧
      (1 / 2 : ℝ) • v i ∈ convexHull ℝ (Set.range v) := by
  have hsum0 := regularSimplex_sum_eq_zero hd hunit hinner
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  constructor
  · rw [mem_convexHull_range_iff]
    refine ⟨fun _ ↦ ((d : ℝ) + 1)⁻¹, fun _ ↦ by positivity, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; exact mul_inv_cancel₀ hd1_pos.ne'
    · rw [← Finset.smul_sum, hsum0, smul_zero]
  · rw [mem_convexHull_range_iff]
    let w : Fin (d + 1) → ℝ := fun j ↦
      if j = i then ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) else 1 / (2 * ((d : ℝ) + 1))
    have hw_split : ∀ j, w j = (1 / 2 : ℝ) * (if j = i then 1 else 0) +
        1 / (2 * ((d : ℝ) + 1)) := fun j ↦ by dsimp only [w]; split_ifs <;> (field_simp; ring)
    refine ⟨w, fun j ↦ by dsimp only [w]; split_ifs <;> positivity, ?_, ?_⟩
    · simp_rw [hw_split]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp; ring
    · simp_rw [hw_split, add_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hsum0, smul_zero, add_zero]
      simp [ite_smul]

/-- **Remark 5 (`rem:extremal_configuration_barycenter`, exact half-vertex distance formula)**: for
any regular simplex $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ ($d \ge 1$) on $S^{d-1}$, vertex
index $i$, and nonempty subset $R \subseteq \mathrm{Fin}(d + 1)$,
$\lVert \frac{1}{2} v_i - \frac{1}{|R|}\sum_{j \in R} v_j \rVert^2$ equals $1 / 4$ if $i \in R$ and
$\frac{1}{4} + \frac{d + 1}{|R| d}$ if $i \notin R$. -/
theorem regularSimplex_norm_half_vertex_sub_barycenter_sq {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ))
    (i : Fin (d + 1)) {R : Finset (Fin (d + 1))} (hR : R.Nonempty) :
    ‖(1 / 2 : ℝ) • v i - (R.card : ℝ)⁻¹ • ∑ j ∈ R, v j‖ ^ 2 =
      if i ∈ R then 1 / 4 else 1 / 4 + ((d : ℝ) + 1) / ((R.card : ℝ) * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hR_pos : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  let c : Fin (d + 1) → ℝ :=
    fun j ↦ (if j = i then (1 / 2 : ℝ) else 0) - if j ∈ R then (R.card : ℝ)⁻¹ else 0
  have hc_vec : (1 / 2 : ℝ) • v i - (R.card : ℝ)⁻¹ • ∑ j ∈ R, v j = ∑ j, c j • v j := by
    simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.smul_sum]
  have hc_sum : ∑ j, c j = -(1 / 2 : ℝ) := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hR_pos.ne']
    ring
  rw [hc_vec, regularSimplex_norm_sum_smul_sq hd hunit hinner c, hc_sum]
  by_cases hiR : i ∈ R
  · have hc_sq : ∑ j, c j ^ 2 = 1 / 4 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j ^ 2) (Finset.mem_univ i)]
      have her : ∑ j ∈ Finset.univ.erase i, c j ^ 2 =
          ∑ _j ∈ R.erase i, ((R.card : ℝ)⁻¹) ^ 2 := by
        have hsub : R.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (subset_univ R)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hji, hjR⟩ := Finset.mem_erase.mp hj
          simp only [c, hji, hjR, ↓reduceIte, zero_sub, neg_sq]
        · intro j hj hnot
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjR : j ∉ R := fun h ↦ hnot (Finset.mem_erase.mpr ⟨hji, h⟩)
          simp [c, hji, hjR]
      have hcard_er : ((R.erase i).card : ℝ) = (R.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hiR, Nat.cast_sub hR.card_pos, Nat.cast_one]
      rw [her, Finset.sum_const, nsmul_eq_mul, hcard_er]
      simp only [c, ↓reduceIte, hiR]; field_simp; ring
    simp only [hiR, ↓reduceIte, hc_sq]; field_simp; ring
  · have hc_sq : ∑ j, c j ^ 2 = 1 / 4 + (R.card : ℝ)⁻¹ := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j ^ 2) (Finset.mem_univ i)]
      have hsub : R ⊆ Finset.univ.erase i := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun hji ↦ hiR (hji ▸ hj), Finset.mem_univ j⟩
      have her : ∑ j ∈ Finset.univ.erase i, c j ^ 2 = ∑ _j ∈ R, ((R.card : ℝ)⁻¹) ^ 2 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := fun h ↦ hiR (h ▸ hj)
          simp only [c, hji, hj, ↓reduceIte, zero_sub, neg_sq]
        · intro j hj hjR
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [c, hji, hjR]
      rw [her, Finset.sum_const, nsmul_eq_mul]
      simp only [c, ↓reduceIte, hiR, sub_zero]; field_simp; ring
    simp only [hiR, ↓reduceIte, hc_sq]; field_simp; ring

private theorem card_filter_val_lt {n K : ℕ} (hK : K ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < K).card = K := by
  let emb : Fin K ↪ Fin n := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦
    Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : (Finset.univ.filter fun j : Fin n ↦ j.1 < K) = Finset.univ.map emb := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Top-$K$ coordinate approximation on a regular simplex when $\lambda_0 \le 1 / K$: taking the
first $K$ indices ($1 \le K \le d + 1$) of an antitone weight vector $\lambda$ gives squared
distance at most $\frac{d + 1 - K}{K d}$. -/
private theorem regularSimplex_topK_norm_sub_sq_le {d K : ℕ} (hd : 1 ≤ d) (hK1 : 1 ≤ K)
    (hKd : K ≤ d + 1) {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ))
    {lam : Fin (d + 1) → ℝ} (hanti : Antitone lam) (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam1 : ∑ i, lam i = 1) (hlam_top : lam 0 ≤ (K : ℝ)⁻¹) :
    ∃ R : Finset (Fin (d + 1)), R.card = K ∧
      ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - ∑ i, lam i • v i‖ ^ 2 ≤
        ((d + 1 - K : ℕ) : ℝ) / ((K : ℝ) * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let R : Finset (Fin (d + 1)) := Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < K
  have hR_card : R.card = K := card_filter_val_lt hKd
  let idxLast : Fin (d + 1) := ⟨K - 1, by omega⟩
  let c₀ : ℝ := lam idxLast
  have hc₀_le : ∀ j ∈ R, c₀ ≤ lam j := fun j hj ↦ by
    have hj_lt : j.1 < K := (Finset.mem_filter.mp hj).2
    exact hanti (Fin.le_def.mpr (by dsimp [idxLast]; omega))
  have hle_c₀ : ∀ j ∈ Rᶜ, lam j ≤ c₀ := fun j hj ↦ by
    have hj_ge : K ≤ j.1 := not_lt.mp (by simpa [R] using hj)
    exact hanti (Fin.le_def.mpr (by dsimp [idxLast]; omega))
  have hsum_sq_le : ∑ j : Fin (d + 1), lam j ^ 2 ≤ (K : ℝ)⁻¹ * ∑ j ∈ R, lam j := by
    have hsplit_sq : ∑ j : Fin (d + 1), lam j ^ 2 =
        (∑ j ∈ R, lam j ^ 2) + ∑ j ∈ Rᶜ, lam j ^ 2 :=
      (Finset.sum_add_sum_compl R (fun j ↦ lam j ^ 2)).symm
    have hsplit_lin : (∑ j ∈ R, lam j) + ∑ j ∈ Rᶜ, lam j = 1 := by
      rw [Finset.sum_add_sum_compl R lam, hlam1]
    have hR_sq : ∑ j ∈ R, lam j ^ 2 ≤
        ∑ j ∈ R, ((c₀ + (K : ℝ)⁻¹) * lam j - c₀ * (K : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have h1 : c₀ ≤ lam j := hc₀_le j hj
      have h2 : lam j ≤ (K : ℝ)⁻¹ := (hanti (Fin.zero_le j)).trans hlam_top
      nlinarith
    have hRc_sq : ∑ j ∈ Rᶜ, lam j ^ 2 ≤ ∑ j ∈ Rᶜ, c₀ * lam j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have h1 : 0 ≤ lam j := hlam0 j
      have h2 : lam j ≤ c₀ := hle_c₀ j hj
      nlinarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hR_card, nsmul_eq_mul] at hR_sq
    rw [← Finset.mul_sum] at hRc_sq
    have hcancel : (K : ℝ) * (c₀ * (K : ℝ)⁻¹) = c₀ := by field_simp
    rw [hcancel] at hR_sq
    have htot : (c₀ + (K : ℝ)⁻¹) * (∑ j ∈ R, lam j) - c₀ + c₀ * (∑ j ∈ Rᶜ, lam j) =
        (K : ℝ)⁻¹ * ∑ j ∈ R, lam j := by
      calc
        (c₀ + (K : ℝ)⁻¹) * (∑ j ∈ R, lam j) - c₀ + c₀ * (∑ j ∈ Rᶜ, lam j)
          = c₀ * ((∑ j ∈ R, lam j) + ∑ j ∈ Rᶜ, lam j) - c₀ + (K : ℝ)⁻¹ * ∑ j ∈ R, lam j := by ring
        _ = (K : ℝ)⁻¹ * ∑ j ∈ R, lam j := by rw [hsplit_lin]; ring
    linarith
  have hsum_R_ge : (K : ℝ) / ((d : ℝ) + 1) ≤ ∑ j ∈ R, lam j := by
    have hR_ge : (K : ℝ) * c₀ ≤ ∑ j ∈ R, lam j := by
      calc
        (K : ℝ) * c₀ = ∑ _j ∈ R, c₀ := by rw [Finset.sum_const, hR_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ R, lam j := Finset.sum_le_sum hc₀_le
    have hRc_le : ∑ j ∈ Rᶜ, lam j ≤ ((d + 1 - K : ℕ) : ℝ) * c₀ := by
      have hRc_card : Rᶜ.card = d + 1 - K := by
        rw [Finset.card_compl, Fintype.card_fin, hR_card]
      calc
        ∑ j ∈ Rᶜ, lam j ≤ ∑ _j ∈ Rᶜ, c₀ := Finset.sum_le_sum hle_c₀
        _ = ((d + 1 - K : ℕ) : ℝ) * c₀ := by rw [Finset.sum_const, hRc_card, nsmul_eq_mul]
    have hsplit_lin : (∑ j ∈ R, lam j) + ∑ j ∈ Rᶜ, lam j = 1 := by
      rw [Finset.sum_add_sum_compl R lam, hlam1]
    have hcast_sub : ((d + 1 - K : ℕ) : ℝ) = (d : ℝ) + 1 - (K : ℝ) := by
      rw [Nat.cast_sub hKd]; push_cast; rfl
    rw [hcast_sub] at hRc_le
    rw [div_le_iff₀ hd1_pos]
    nlinarith
  let diff : Fin (d + 1) → ℝ := fun j ↦ (if j ∈ R then (K : ℝ)⁻¹ else 0) - lam j
  have hvec : (R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - ∑ i, lam i • v i = ∑ j, diff j • v j := by
    rw [hR_card]
    simp only [diff, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.smul_sum]
  have hdiff_sum : ∑ j, diff j = 0 := by
    simp only [diff, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, hR_card, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne',
      hlam1, sub_self]
  have hdiff_sq : ∑ j, diff j ^ 2 =
      (∑ j, lam j ^ 2) - 2 * (K : ℝ)⁻¹ * (∑ j ∈ R, lam j) + (K : ℝ)⁻¹ := by
    have hterm : ∀ j : Fin (d + 1), diff j ^ 2 =
        lam j ^ 2 - (if j ∈ R then 2 * (K : ℝ)⁻¹ * lam j else 0) +
          if j ∈ R then ((K : ℝ)⁻¹) ^ 2 else 0 := by
      intro j; dsimp only [diff]
      by_cases hj : j ∈ R
      · simp [hj]; ring
      · simp [hj]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, Finset.sum_const, hR_card,
      nsmul_eq_mul]
    congr 1; field_simp
  refine ⟨R, hR_card, ?_⟩
  rw [hvec, regularSimplex_norm_sum_smul_sq hd hunit hinner diff, hdiff_sum, zero_pow two_ne_zero,
    mul_zero, sub_zero, hdiff_sq]
  have hcast_sub : ((d + 1 - K : ℕ) : ℝ) = (d : ℝ) + 1 - (K : ℝ) := by
    rw [Nat.cast_sub hKd]; push_cast; rfl
  have hquad_le : (∑ j, lam j ^ 2) - 2 * (K : ℝ)⁻¹ * (∑ j ∈ R, lam j) + (K : ℝ)⁻¹ ≤
      ((d + 1 - K : ℕ) : ℝ) / ((K : ℝ) * ((d : ℝ) + 1)) := by
    have h1 : (∑ j, lam j ^ 2) - 2 * (K : ℝ)⁻¹ * (∑ j ∈ R, lam j) + (K : ℝ)⁻¹ ≤
        (K : ℝ)⁻¹ * (1 - ∑ j ∈ R, lam j) := by linarith [hsum_sq_le]
    have h2 : (K : ℝ)⁻¹ * (1 - ∑ j ∈ R, lam j) ≤
        (K : ℝ)⁻¹ * (1 - (K : ℝ) / ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [hsum_R_ge]) (inv_nonneg.mpr hK_pos.le)
    have h3 : (K : ℝ)⁻¹ * (1 - (K : ℝ) / ((d : ℝ) + 1)) =
        ((d + 1 - K : ℕ) : ℝ) / ((K : ℝ) * ((d : ℝ) + 1)) := by rw [hcast_sub]; field_simp
    linarith
  calc
    (((d : ℝ) + 1) / (d : ℝ)) *
        ((∑ j, lam j ^ 2) - 2 * (K : ℝ)⁻¹ * (∑ j ∈ R, lam j) + (K : ℝ)⁻¹)
      ≤ (((d : ℝ) + 1) / (d : ℝ)) * (((d + 1 - K : ℕ) : ℝ) / ((K : ℝ) * ((d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hquad_le (by positivity)
    _ = ((d + 1 - K : ℕ) : ℝ) / ((K : ℝ) * (d : ℝ)) := by field_simp

/-- **Remark 5 (`rem:extremal_configuration_barycenter`, exact covering radius of $Y_{\le k}$ on
the regular simplex)**: for any regular simplex $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$
($d \ge 1$) on $S^{d-1}$ and any $k \ge 1$, setting $K = \min\{k, d + 1\}$ and
$r_{d, k} = \sqrt{\max\{1 / 4, (d + 1 - K) / (K d)\}}$:
1. every $y \in \mathrm{conv}(\mathrm{range}\,v)$ lies within distance $r_{d, k}$ of some
   $x \in Y_{\le k}$,
2. there exists $y_0 \in \{0, (1 / 2)\,v_0\} \subseteq \mathrm{conv}(\mathrm{range}\,v)$ whose
   distance to every $x \in Y_{\le k}$ is at least $r_{d, k}$ (attained at a face of cardinality
   $1$ or $K$), and
3. the covering radius $\sup_{y \in \mathrm{conv}(v)} \inf_{x \in Y_{\le k}} \lVert x - y \rVert$
   equals $r_{d, k}$ exactly. -/
theorem regularSimplex_covering_boundedCardBarycenters {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    let K : ℕ := min k (d + 1)
    let rad : ℝ := Real.sqrt (max (1 / 4) (((d + 1 - K : ℕ) : ℝ) / ((K : ℝ) * (d : ℝ))))
    (∀ y ∈ convexHull ℝ (Set.range v), ∃ x ∈ boundedCardBarycenters k v, ‖x - y‖ ≤ rad) ∧
    (∃ y₀ ∈ convexHull ℝ (Set.range v),
      (∃ x₀ ∈ boundedCardBarycenters k v, ‖x₀ - y₀‖ = rad) ∧
      ∀ x ∈ boundedCardBarycenters k v, rad ≤ ‖x - y₀‖) ∧
    sSup ((fun y ↦ sInf ((fun x ↦ ‖x - y‖) '' boundedCardBarycenters k v)) ''
      convexHull ℝ (Set.range v)) = rad := by
  let K : ℕ := min k (d + 1)
  have hK1 : 1 ≤ K := Nat.le_min.mpr ⟨hk, by omega⟩
  have hKk : K ≤ k := Nat.min_le_left k (d + 1)
  have hKd : K ≤ d + 1 := Nat.min_le_right k (d + 1)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  let termK : ℝ := ((d + 1 - K : ℕ) : ℝ) / ((K : ℝ) * (d : ℝ))
  let rad : ℝ := Real.sqrt (max (1 / 4) termK)
  have hrad_sq_ge_quarter : (1 / 2 : ℝ) ≤ rad := by
    have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [h12]; exact Real.sqrt_le_sqrt (le_max_left _ _)
  have hv_le : ∀ i, ‖v i‖ ≤ 1 := fun i ↦ (hunit i).le
  -- Part 1: Upper bound for all y ∈ conv(range v)
  have hupper : ∀ y ∈ convexHull ℝ (Set.range v),
      ∃ x ∈ boundedCardBarycenters k v, ‖x - y‖ ≤ rad := by
    intro y hy
    by_cases hK4 : 4 ≤ K
    · obtain ⟨R, h1, h4, hdist⟩ := exists_barycenter_card_le_four_norm_sub_le v hv_le hy
      refine ⟨(R.card : ℝ)⁻¹ • ∑ i ∈ R, v i,
        ⟨R, Finset.card_pos.mp (by omega), by omega, rfl⟩, hdist.trans hrad_sq_ge_quarter⟩
    · obtain ⟨lam, hlam0, hlam1, hcomb⟩ := mem_convexHull_range_iff.mp hy
      let σ : Equiv.Perm (Fin (d + 1)) := Tuple.sort (fun i ↦ OrderDual.toDual (lam i))
      let lam' : Fin (d + 1) → ℝ := fun i ↦ lam (σ i)
      let v' : Fin (d + 1) → EucSpace d := fun i ↦ v (σ i)
      have hanti : Antitone lam' := fun i j hij ↦
        Tuple.monotone_sort (fun m ↦ OrderDual.toDual (lam m)) hij
      have hlam'0 : ∀ i, 0 ≤ lam' i := fun i ↦ hlam0 (σ i)
      have hlam'1 : ∑ i, lam' i = 1 := by dsimp [lam']; rw [Equiv.sum_comp σ lam, hlam1]
      have hv'_unit : ∀ i, ‖v' i‖ = 1 := fun i ↦ hunit (σ i)
      have hv'_le : ∀ i, ‖v' i‖ ≤ 1 := fun i ↦ (hv'_unit i).le
      have hv'_inner : ∀ i j, i ≠ j → ⟪v' i, v' j⟫ = -(1 : ℝ) / (d : ℝ) :=
        fun i j hij ↦ hinner (σ i) (σ j) (σ.injective.ne hij)
      have hcomb' : ∑ i, lam' i • v' i = y := by
        dsimp [lam', v']; rw [Equiv.sum_comp σ (fun i ↦ lam i • v i), hcomb]
      suffices hsorted : ∃ R' : Finset (Fin (d + 1)), 1 ≤ R'.card ∧ R'.card ≤ K ∧
          ‖(R'.card : ℝ)⁻¹ • (∑ i ∈ R', v' i) - y‖ ≤ rad by
        obtain ⟨R', h1, hRK, hdist⟩ := hsorted
        refine ⟨(R'.card : ℝ)⁻¹ • ∑ i ∈ R', v' i,
          ⟨R'.map σ.toEmbedding, Finset.card_pos.mp (by simpa using h1),
            by simpa using hRK.trans hKk, ?_⟩, hdist⟩
        rw [Finset.card_map, Finset.sum_map]; rfl
      by_cases htop : lam' 0 ≤ (K : ℝ)⁻¹
      · obtain ⟨R', hcard, hsq⟩ :=
          regularSimplex_topK_norm_sub_sq_le hd hK1 hKd hv'_unit hv'_inner hanti hlam'0 hlam'1 htop
        rw [hcomb'] at hsq
        refine ⟨R', by omega, by omega, ?_⟩
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (hsq.trans (le_max_right _ _))
      · have hgt_top : (K : ℝ)⁻¹ < lam' 0 := lt_of_not_ge htop
        have hK_cases : K = 2 ∨ K = 3 := by
          by_cases hK_eq1 : K = 1
          · exfalso
            rw [hK_eq1] at hgt_top
            have hle1 : lam' 0 ≤ 1 := by
              rw [← hlam'1]
              exact Finset.single_le_sum (fun j _ ↦ hlam'0 j) (Finset.mem_univ 0)
            norm_num at hgt_top; linarith
          · omega
        rcases hK_cases with hK2 | hK3
        · have hhalf : (1 : ℝ) / 2 ≤ lam' 0 := by rw [hK2] at hgt_top; norm_num at hgt_top; linarith
          obtain ⟨R', h1, h2, hdist⟩ :=
            exists_barycenter_card_le_two_of_half_le v' hv'_le hlam'0 hlam'1 hhalf hcomb'
          exact ⟨R', h1, by omega, hdist.trans hrad_sq_ge_quarter⟩
        · by_cases hhalf : (1 : ℝ) / 2 ≤ lam' 0
          · obtain ⟨R', h1, h2, hdist⟩ :=
              exists_barycenter_card_le_two_of_half_le v' hv'_le hlam'0 hlam'1 hhalf hcomb'
            exact ⟨R', h1, by omega, hdist.trans hrad_sq_ge_quarter⟩
          · have hgt_quarter : (1 : ℝ) / 4 < lam' 0 := by
              rw [hK3] at hgt_top; norm_num at hgt_top; linarith
            obtain ⟨R', h1, h3, hdist⟩ := exists_barycenter_card_le_three_case3 v' hv'_le hanti
              hlam'0 hlam'1 hgt_quarter (lt_of_not_ge hhalf) hcomb'
            exact ⟨R', h1, by omega, hdist.trans hrad_sq_ge_quarter⟩
  -- Part 2: Matching lower bound witnessed at (1/2) v 0 or 0
  obtain ⟨h0_mem, hhalf_mem⟩ := regularSimplex_half_vertex_mem_convexHull hd hunit hinner 0
  have hnorm_zero_bary : ∀ {R : Finset (Fin (d + 1))}, R.Nonempty →
      ‖(R.card : ℝ)⁻¹ • ∑ i ∈ R, v i‖ ^ 2 =
        ((d + 1 - R.card : ℕ) : ℝ) / ((R.card : ℝ) * (d : ℝ)) := by
    intro R hR
    have hR_pos : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
    have hR_le : R.card ≤ d + 1 := (Finset.card_le_univ R).trans_eq (Fintype.card_fin _)
    let c : Fin (d + 1) → ℝ := fun j ↦ if j ∈ R then (R.card : ℝ)⁻¹ else 0
    have hc_vec : (R.card : ℝ)⁻¹ • ∑ i ∈ R, v i = ∑ j, c j • v j := by
      simp only [c, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ← Finset.smul_sum]
    have hc_sum : ∑ j, c j = 1 := by simp [c, mul_inv_cancel₀ hR_pos.ne']
    have hc_sq : ∑ j, c j ^ 2 = (R.card : ℝ)⁻¹ := by
      have hterm : ∀ j, c j ^ 2 = if j ∈ R then ((R.card : ℝ)⁻¹) ^ 2 else 0 := fun j ↦ by
        by_cases hj : j ∈ R <;> simp [c, hj]
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]; field_simp
    rw [hc_vec, regularSimplex_norm_sum_smul_sq hd hunit hinner c, hc_sum, hc_sq,
      Nat.cast_sub hR_le]
    push_cast; field_simp
  have hlower : ∃ y₀ ∈ convexHull ℝ (Set.range v),
      (∃ x₀ ∈ boundedCardBarycenters k v, ‖x₀ - y₀‖ = rad) ∧
      ∀ x ∈ boundedCardBarycenters k v, rad ≤ ‖x - y₀‖ := by
    by_cases hmax : termK ≤ 1 / 4
    · have hrad_eq : rad = 1 / 2 := by
        dsimp only [rad]
        rw [max_eq_left hmax, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      refine ⟨(1 / 2 : ℝ) • v 0, hhalf_mem, ?_, ?_⟩
      · refine ⟨v 0, ⟨{0}, Finset.singleton_nonempty 0, hk, by simp⟩, ?_⟩
        have hsq := regularSimplex_norm_half_vertex_sub_barycenter_sq hd hunit hinner 0
          (Finset.singleton_nonempty 0)
        simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one, inv_one,
          Finset.sum_singleton, one_smul] at hsq
        rw [norm_sub_rev] at hsq
        rw [hrad_eq, ← Real.sqrt_sq (norm_nonneg _), hsq,
          ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      · rintro x ⟨R, hRne, _, rfl⟩
        have hsq := regularSimplex_norm_half_vertex_sub_barycenter_sq hd hunit hinner 0 hRne
        rw [norm_sub_rev] at hsq
        have hge : (1 / 4 : ℝ) ≤ ‖(R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - (1 / 2 : ℝ) • v 0‖ ^ 2 := by
          rw [hsq]
          split_ifs
          · exact le_rfl
          · have hR_pos : (0 : ℝ) < R.card := by exact_mod_cast hRne.card_pos
            have hextra : 0 ≤ ((d : ℝ) + 1) / ((R.card : ℝ) * (d : ℝ)) := by positivity
            linarith
        rw [hrad_eq]
        nlinarith [norm_nonneg ((R.card : ℝ)⁻¹ • (∑ i ∈ R, v i) - (1 / 2 : ℝ) • v 0)]
    · have hmax' : 1 / 4 ≤ termK := le_of_not_ge hmax
      have hrad_eq : rad = Real.sqrt termK := by dsimp only [rad]; rw [max_eq_right hmax']
      let RK : Finset (Fin (d + 1)) := Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 < K
      have hRK_card : RK.card = K := card_filter_val_lt hKd
      have hRK_ne : RK.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨0, h0_mem, ?_, ?_⟩
      · refine ⟨(RK.card : ℝ)⁻¹ • ∑ i ∈ RK, v i, ⟨RK, hRK_ne, by omega, rfl⟩, ?_⟩
        rw [sub_zero, hrad_eq, ← Real.sqrt_sq (norm_nonneg _), hnorm_zero_bary hRK_ne, hRK_card]
      · rintro x ⟨R, hRne, hRk, rfl⟩
        have hR_le_d1 : R.card ≤ d + 1 := (Finset.card_le_univ R).trans_eq (Fintype.card_fin _)
        have hR_le_K : R.card ≤ K := Nat.le_min.mpr ⟨hRk, hR_le_d1⟩
        have hR_pos : (0 : ℝ) < R.card := by exact_mod_cast hRne.card_pos
        rw [sub_zero, hrad_eq, ← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [hnorm_zero_bary hRne]
        dsimp only [termK]
        rw [Nat.cast_sub hKd, Nat.cast_sub hR_le_d1]
        push_cast
        rw [div_le_div_iff₀ (mul_pos hK_pos hd_pos) (mul_pos hR_pos hd_pos)]
        have hRK_cast : (R.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hR_le_K
        have hdiff_nn : 0 ≤ (((d : ℝ) + 1) * (d : ℝ)) * ((K : ℝ) - (R.card : ℝ)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hRK_cast)
        linarith
  -- Part 3: Exact sSup-sInf equality
  refine ⟨hupper, hlower, ?_⟩
  let f : EucSpace d → ℝ := fun y ↦ sInf ((fun x ↦ ‖x - y‖) '' boundedCardBarycenters k v)
  have hf_bdd : ∀ y, BddBelow ((fun x ↦ ‖x - y‖) '' boundedCardBarycenters k v) :=
    fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  have hf_le : ∀ y ∈ convexHull ℝ (Set.range v), f y ≤ rad := fun y hy ↦ by
    obtain ⟨x, hx, hdist⟩ := hupper y hy
    exact (csInf_le (hf_bdd y) ⟨x, hx, rfl⟩).trans hdist
  obtain ⟨y₀, hy₀, ⟨x₀, hx₀, hx₀_eq⟩, hall_ge⟩ := hlower
  have hfy₀ : f y₀ = rad := le_antisymm
    ((csInf_le (hf_bdd y₀) ⟨x₀, hx₀, rfl⟩).trans_eq hx₀_eq)
    (le_csInf ⟨‖x₀ - y₀‖, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hall_ge x hx))
  have hbdd_sup : BddAbove (f '' convexHull ℝ (Set.range v)) :=
    ⟨rad, by rintro _ ⟨y, hy, rfl⟩; exact hf_le y hy⟩
  refine le_antisymm (csSup_le ⟨f y₀, y₀, hy₀, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hf_le y hy)) ?_
  change rad ≤ _
  rw [← hfy₀]
  exact le_csSup hbdd_sup ⟨y₀, hy₀, rfl⟩

/-- Explicit non-vacuity witness for Remark 5: for every $d \ge 1$, there exists a regular simplex
$v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ inscribed in $S^{d-1}$ satisfying $\lVert v_i \rVert = 1$
and $\langle v_i, v_j \rangle = -1 / d$ for all $i \ne j$. -/
theorem exists_regularSimplex {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : Fin (d + 1) → EucSpace d,
      (∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let e : Fin (d + 1) → EucSpace (d + 1) := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
  let ones : EucSpace (d + 1) := ∑ j : Fin (d + 1), e j
  have he_inner : ∀ i j : Fin (d + 1), ⟪e i, e j⟫ = if i = j then 1 else 0 := by
    intro i j
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [e]
      · simp [e, hij]
    · intro m _ hmi; simp [e, Pi.single_apply, hmi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have he_ones : ∀ i : Fin (d + 1), ⟪e i, ones⟫ = 1 := fun i ↦ by
    rw [inner_sum]; simp [he_inner i]
  have hones_ones : ⟪ones, ones⟫ = (d : ℝ) + 1 := by
    nth_rw 1 [show ones = ∑ j, e j from rfl]
    rw [sum_inner]
    simp only [he_ones, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast; rfl
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have h1 : ⟪e 0, ones⟫ = 1 := he_ones 0
    rw [h0, inner_zero_right] at h1; norm_num at h1
  let H : Submodule ℝ (EucSpace (d + 1)) := (ℝ ∙ ones)ᗮ
  have hfin_H : Module.finrank ℝ H = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hones_ne] at hsum
    dsimp only [H]; omega
  let b := stdOrthonormalBasis ℝ H
  let eqIdx : Fin d ≃ Fin (Module.finrank ℝ H) := finCongr hfin_H.symm
  let proj : H → EucSpace d := fun x ↦ WithLp.toLp 2 (fun m : Fin d ↦ b.repr x (eqIdx m))
  have hproj_inner : ∀ x y : H,
      ⟪proj x, proj y⟫ = ⟪(x : EucSpace (d + 1)), (y : EucSpace (d + 1))⟫ := by
    intro x y
    rw [PiLp.inner_apply]; dsimp only [proj]
    have hsum_eq : (∑ m : Fin d, b.repr x (eqIdx m) * b.repr y (eqIdx m)) =
        ∑ r : Fin (Module.finrank ℝ H), b.repr x r * b.repr y r :=
      Equiv.sum_comp eqIdx fun r ↦ b.repr x r * b.repr y r
    have hrepr : ⟪b.repr x, b.repr y⟫ = ⟪x, y⟫ := b.repr.inner_map_map x y
    rw [PiLp.inner_apply] at hrepr
    simp only [RCLike.inner_apply, conj_trivial] at hrepr ⊢
    have hmul : (∑ m : Fin d, b.repr y (eqIdx m) * b.repr x (eqIdx m)) =
        ∑ m : Fin d, b.repr x (eqIdx m) * b.repr y (eqIdx m) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hmul2 : (∑ r : Fin (Module.finrank ℝ H), b.repr y r * b.repr x r) =
        ∑ r : Fin (Module.finrank ℝ H), b.repr x r * b.repr y r :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hmul, hsum_eq, ← hmul2, hrepr, Submodule.coe_inner]
  let sc : ℝ := Real.sqrt (((d : ℝ) + 1) / (d : ℝ))
  have hsc_sq : sc ^ 2 = ((d : ℝ) + 1) / (d : ℝ) := Real.sq_sqrt (by positivity)
  let u : Fin (d + 1) → H := fun i ↦
    ⟨sc • (e i - ((d : ℝ) + 1)⁻¹ • ones), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left,
        inner_sub_left, real_inner_smul_left, he_ones i, hones_ones,
        inv_mul_cancel₀ hd1_pos.ne', sub_self, mul_zero]⟩
  let v : Fin (d + 1) → EucSpace d := fun i ↦ proj (u i)
  have hv_gram : ∀ i j : Fin (d + 1),
      ⟪v i, v j⟫ = if i = j then 1 else -(1 : ℝ) / (d : ℝ) := by
    intro i j
    rw [hproj_inner (u i) (u j)]; dsimp only [u]
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, he_ones i, real_inner_comm (e j) ones, he_ones j,
      hones_ones, he_inner i j]
    trans sc ^ 2 * ((if i = j then (1 : ℝ) else 0) - ((d : ℝ) + 1)⁻¹)
    · rw [inv_mul_cancel₀ hd1_pos.ne']; ring
    · rw [hsc_sq]; split_ifs <;> (field_simp; ring)
  refine ⟨v, fun i ↦ ?_, fun i j hij ↦ by simpa [hij] using hv_gram i j⟩
  have hsq : ‖v i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hv_gram i i]; simp
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact h1
  · linarith [norm_nonneg (v i)]

end Papers.arxiv_2606_25854
