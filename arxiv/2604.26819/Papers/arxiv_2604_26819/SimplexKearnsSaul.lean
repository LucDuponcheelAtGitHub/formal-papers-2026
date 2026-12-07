module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2604_26819.ConvexSubgaussian
public import Papers.arxiv_2604_26819.GaussianIsoperimetric

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Regular Simplex Tight Frames, Spherical Exponential Maxima, and Kearns–Saul Sub-Gaussianity

This module formalizes the geometric, extremal, and moment-generating-function ingredients for the
high-dimensional regular-simplex sub-Gaussian construction in Appendix B of Yihan Zhang, *Sharp
One-Dimensional Sub-Gaussian Comparison in Convex Order* (`arXiv:2604.26819v2`):

1. **Regular simplex frames (`IsRegularSimplexFrame`)**: characterization of $(d + 1)$-tuples
   $u_1, \dots, u_{d + 1} \in \mathbb{R}^d$ with $\|u_i\|^2 = d$ and $\langle u_i, u_j \rangle = -1$
   ($i \ne j$) via centered tight-frame identities $\sum_i u_i = 0$ and
   $\frac{1}{d + 1} \sum_i u_i u_i^\top = I_d$, canonical recursive existence `regularSimplexFrame`
   for all $d \in \mathbb{N}$, and orthogonal equivalence `exists_linearIsometryEquiv_eq`.
2. **Spherical zero-sum exponential maximization (`sphereZeroSumSet`)**: for $n \ge 2$ and
   $s \ge 0$, exact evaluation of $\max_{y \in K} \frac{1}{n} \sum_{i = 1}^n e^{s y_i}$ over
   $K = \{y \in \mathbb{R}^n : \langle y, \mathbf{1}_n \rangle = 0,\; \|y\|^2 = n\}$ as
   $\frac{1}{n} e^{s \sqrt{n - 1}} + (1 - \frac{1}{n}) e^{-s / \sqrt{n - 1}}$, plus the $|s|$ bound.
3. **Kearns–Saul inequality and scaled regular-simplex sub-Gaussianity**: proof of the centered
   Bernoulli MGF bound $p e^{t(1 - p)} + (1 - p) e^{-t p} \le \exp(t^2 / (4 K(p)))$ on $(0, 1)$,
   definition of $\sigma_d = \sqrt{(d^2 - 1) / (2 d \log d)}$ (`simplexSigma`) and
   $\frac{1}{d + 1} \sum_{i = 1}^{d + 1} \delta_{u_i / \sigma_d}$ (`simplexUniformLaw`), and proof
   that `simplexUniformLaw u` is $1$-sub-Gaussian in $\mathbb{R}^d$ for $d \ge 2$.

## Main declarations

- `Papers.arxiv_2604_26819.IsRegularSimplexFrame`,
  `Papers.arxiv_2604_26819.isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec`,
  `Papers.arxiv_2604_26819.isRegularSimplexFrame_iff_sum_eq_zero_and_parseval`,
  `Papers.arxiv_2604_26819.IsRegularSimplexFrame.sum_inner_sq`,
  `Papers.arxiv_2604_26819.regularSimplexFrame`,
  `Papers.arxiv_2604_26819.isRegularSimplexFrame_regularSimplexFrame`,
  `Papers.arxiv_2604_26819.IsRegularSimplexFrame.exists_linearIsometryEquiv_eq`.
- `Papers.arxiv_2604_26819.sphereZeroSumSet`,
  `Papers.arxiv_2604_26819.isGreatest_exp_mean_sphereZeroSumSet`,
  `Papers.arxiv_2604_26819.sSup_exp_mean_sphereZeroSumSet`,
  `Papers.arxiv_2604_26819.exp_mean_le_of_mem_sphereZeroSumSet`,
  `Papers.arxiv_2604_26819.exp_mean_le_abs_of_mem_sphereZeroSumSet`.
- `Papers.arxiv_2604_26819.bernoulli_centered_mgf_le_exp_div_kearnsSaulRatio`,
  `Papers.arxiv_2604_26819.bernoulli_centered_mgf_le_exp_mul_log_div`,
  `Papers.arxiv_2604_26819.simplexSigma`, `Papers.arxiv_2604_26819.simplexUniformLaw`,
  `Papers.arxiv_2604_26819.isSubgaussianVec_one_simplexUniformLaw`,
  `Papers.arxiv_2604_26819.isSubgaussianVec_one_of_hasLaw_simplexUniformLaw`.

## Source correspondence

- `cx_mgf.tex` (`arXiv:2604.26819v2`):
  - `\label{eqn:sigmad}` (line 179): `Papers.arxiv_2604_26819.simplexSigma`,
    `Papers.arxiv_2604_26819.simplexSigma_pos`, `Papers.arxiv_2604_26819.simplexSigma_sq`,
    `Papers.arxiv_2604_26819.simplexSigma_two`.
  - `\label{eqn:frame1}`, `\label{eqn:frame2}` (lines 1276–1293):
    `Papers.arxiv_2604_26819.IsRegularSimplexFrame`,
    `Papers.arxiv_2604_26819.IsRegularSimplexFrame.inner_apply`,
    `Papers.arxiv_2604_26819.isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec`,
    `Papers.arxiv_2604_26819.isRegularSimplexFrame_iff_sum_eq_zero_and_parseval`,
    `Papers.arxiv_2604_26819.IsRegularSimplexFrame.sum_inner_sq`,
    `Papers.arxiv_2604_26819.regularSimplexFrame`,
    `Papers.arxiv_2604_26819.isRegularSimplexFrame_regularSimplexFrame`,
    `Papers.arxiv_2604_26819.IsRegularSimplexFrame.exists_linearIsometryEquiv_eq`.
  - `\label{eqn:Xd}` (lines 1294–1298): `Papers.arxiv_2604_26819.simplexUniformLaw`,
    `Papers.arxiv_2604_26819.isProbabilityMeasure_simplexUniformLaw`,
    `Papers.arxiv_2604_26819.integrable_simplexUniformLaw`,
    `Papers.arxiv_2604_26819.integral_simplexUniformLaw`,
    `Papers.arxiv_2604_26819.simplexUniformLaw_map_linearIsometryEquiv`.
  - `\label{lem:K}`, `\label{eqn:K}`, `\label{eqn:Kineq}` (lines 1301–1381):
    `Papers.arxiv_2604_26819.sphereZeroSumSet`,
    `Papers.arxiv_2604_26819.mem_sphereZeroSumSet_iff_inner_ones`,
    `Papers.arxiv_2604_26819.isCompact_sphereZeroSumSet`,
    `Papers.arxiv_2604_26819.sphereZeroSumSet_nonempty`,
    `Papers.arxiv_2604_26819.isGreatest_exp_mean_sphereZeroSumSet`,
    `Papers.arxiv_2604_26819.sSup_exp_mean_sphereZeroSumSet`,
    `Papers.arxiv_2604_26819.exp_mean_le_of_mem_sphereZeroSumSet`.
  - `\label{eqn:MGF}`, `\label{eqn:KS}`, and the unlabelled simplex sub-Gaussianity lemma
    (lines 1385–1441): `Papers.arxiv_2604_26819.exp_mean_le_abs_of_mem_sphereZeroSumSet`,
    `Papers.arxiv_2604_26819.bernoulli_centered_mgf_le_exp_div_kearnsSaulRatio`,
    `Papers.arxiv_2604_26819.bernoulli_centered_mgf_le_exp_mul_log_div`,
    `Papers.arxiv_2604_26819.simplexTwoPoint_mgf_abs_le_exp`,
    `Papers.arxiv_2604_26819.isSubgaussianVec_one_simplexUniformLaw`,
    `Papers.arxiv_2604_26819.isSubgaussianVec_one_of_hasLaw_simplexUniformLaw`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_26819

/-! ### 1. Regular simplex frames and centered tight-frame equivalences -/

section RegularSimplexFrame

/-- A family `u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` is a **regular simplex frame** if every
vertex satisfies `‖u i‖ ^ 2 = d` and distinct vertices satisfy `inner ℝ (u i) (u j) = -1`. -/
def IsRegularSimplexFrame {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖u i‖ ^ 2 = (d : ℝ)) ∧ ∀ ⦃i j⦄, i ≠ j → inner ℝ (u i) (u j) = -1

theorem isRegularSimplexFrame_def {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsRegularSimplexFrame u =
      ((∀ i, ‖u i‖ ^ 2 = (d : ℝ)) ∧ ∀ ⦃i j⦄, i ≠ j → inner ℝ (u i) (u j) = -1) := by rfl

@[simp, grind =]
theorem isRegularSimplexFrame_iff {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    IsRegularSimplexFrame u ↔
      (∀ i, ‖u i‖ ^ 2 = (d : ℝ)) ∧ ∀ ⦃i j⦄, i ≠ j → inner ℝ (u i) (u j) = -1 := by rfl

/-- Squared norm of any vertex of a regular simplex frame in `EuclideanSpace ℝ (Fin d)`. -/
theorem IsRegularSimplexFrame.norm_sq {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) (i : Fin (d + 1)) : ‖u i‖ ^ 2 = (d : ℝ) := hu.1 i

/-- Pairwise inner product of distinct vertices of a regular simplex frame. -/
theorem IsRegularSimplexFrame.inner_of_ne {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) {i j : Fin (d + 1)} (hij : i ≠ j) :
    inner ℝ (u i) (u j) = -1 := hu.2 hij

/-- Unified Gram-matrix formula `inner ℝ (u i) (u j) = if i = j then d else -1` for a regular
simplex frame. -/
theorem IsRegularSimplexFrame.inner_apply {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) (i j : Fin (d + 1)) :
    inner ℝ (u i) (u j) = if i = j then (d : ℝ) else -1 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hu.norm_sq]
  · rw [ite_eq_right hij, hu.inner_of_ne hij]

private noncomputable def simplexLiftMatrix {d : ℕ}
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.lastCases (fun _ ↦ 1 / √((d : ℝ) + 1))
    (fun k i ↦ (1 / √((d : ℝ) + 1)) * u i k))

private lemma real_inner_euclidean_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ k : Fin n, x k * y k := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma transpose_mul_simplexLiftMatrix_eq_one_iff {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    (simplexLiftMatrix u).transpose * simplexLiftMatrix u = 1 ↔ IsRegularSimplexFrame u := by
  have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have hsq : (1 / √((d : ℝ) + 1)) ^ 2 = 1 / ((d : ℝ) + 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt hd1.le]
  have hentry : ∀ i j : Fin (d + 1), ((simplexLiftMatrix u).transpose * simplexLiftMatrix u) i j =
      (inner ℝ (u i) (u j) + 1) / ((d : ℝ) + 1) := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [simplexLiftMatrix, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, real_inner_euclidean_eq_sum]
    calc
      (∑ k : Fin d, 1 / √((d : ℝ) + 1) * u i k * (1 / √((d : ℝ) + 1) * u j k)) +
          1 / √((d : ℝ) + 1) * (1 / √((d : ℝ) + 1))
        = (1 / √((d : ℝ) + 1)) ^ 2 * (∑ k : Fin d, u i k * u j k) +
            (1 / √((d : ℝ) + 1)) ^ 2 := by
          rw [Finset.mul_sum]; congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by ring
          · ring
      _ = (∑ k : Fin d, u i k * u j k + 1) / ((d : ℝ) + 1) := by rw [hsq]; ring
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun hu ↦ ?_⟩
  · have hii := congr_fun (congr_fun h i) i
    rw [hentry, Matrix.one_apply_eq, div_eq_one_iff_eq hd1.ne', real_inner_self_eq_norm_sq] at hii
    linarith
  · have hij' := congr_fun (congr_fun h i) j
    rw [hentry, Matrix.one_apply_ne hij, div_eq_zero_iff] at hij'
    linarith [hij'.resolve_right hd1.ne']
  · ext i j; rw [hentry, hu.inner_apply, Matrix.one_apply]
    split_ifs
    · field_simp [hd1.ne']
    · ring

private lemma simplexLiftMatrix_mul_transpose_eq_one_iff {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    simplexLiftMatrix u * (simplexLiftMatrix u).transpose = 1 ↔ (∑ i, u i = 0) ∧
      (1 / ((d : ℝ) + 1)) • ∑ i : Fin (d + 1), Matrix.vecMulVec (fun k ↦ u i k) (fun k ↦ u i k) =
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have hsq : (1 / √((d : ℝ) + 1)) ^ 2 = 1 / ((d : ℝ) + 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt hd1.le]
  have hsum_coord : ∀ k : Fin d, (∑ i : Fin (d + 1), u i) k = ∑ i : Fin (d + 1), u i k :=
    fun k ↦ by simp
  have hcc : ∀ k l : Fin d,
      (simplexLiftMatrix u * (simplexLiftMatrix u).transpose) k.castSucc l.castSucc =
        ((1 / ((d : ℝ) + 1)) • ∑ i : Fin (d + 1),
          Matrix.vecMulVec (fun m ↦ u i m) (fun m ↦ u i m)) k l := fun k l ↦ by
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply]
    simp only [simplexLiftMatrix, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [← hsq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcl : ∀ k : Fin d,
      (simplexLiftMatrix u * (simplexLiftMatrix u).transpose) k.castSucc (Fin.last d) =
        (1 / ((d : ℝ) + 1)) * (∑ i : Fin (d + 1), u i) k := fun k ↦ by
    rw [Matrix.mul_apply, hsum_coord k, ← hsq, Finset.mul_sum]
    simp only [simplexLiftMatrix, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlc : ∀ l : Fin d,
      (simplexLiftMatrix u * (simplexLiftMatrix u).transpose) (Fin.last d) l.castSucc =
        (1 / ((d : ℝ) + 1)) * (∑ i : Fin (d + 1), u i) l := fun l ↦ by
    rw [Matrix.mul_apply, hsum_coord l, ← hsq, Finset.mul_sum]
    simp only [simplexLiftMatrix, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hll :
      (simplexLiftMatrix u * (simplexLiftMatrix u).transpose) (Fin.last d) (Fin.last d) = 1 := by
    rw [Matrix.mul_apply]
    simp only [simplexLiftMatrix, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_last]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sq, hsq]
    push_cast; field_simp [hd1.ne']
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · ext k; have hk := congr_fun (congr_fun h k.castSucc) (Fin.last d)
    rw [hcl, Matrix.one_apply_ne (Fin.castSucc_ne_last k), mul_eq_zero] at hk
    exact hk.resolve_left (one_div_pos.mpr hd1).ne'
  · ext k l; have hkl := congr_fun (congr_fun h k.castSucc) l.castSucc
    rw [hcc, Matrix.one_apply] at hkl; simp only [Fin.castSucc_inj] at hkl
    rw [hkl, Matrix.one_apply]
  · rintro ⟨hsum, hmat⟩; ext r s
    refine Fin.lastCases (Fin.lastCases ?_ (fun l ↦ ?_) s)
      (fun k ↦ Fin.lastCases ?_ (fun l ↦ ?_) s) r
    · rw [hll, Matrix.one_apply_eq]
    · rw [hlc, hsum, PiLp.zero_apply, mul_zero, Matrix.one_apply_ne (Fin.castSucc_ne_last l).symm]
    · rw [hcl, hsum, PiLp.zero_apply, mul_zero, Matrix.one_apply_ne (Fin.castSucc_ne_last k)]
    · rw [hcc, hmat, Matrix.one_apply, Matrix.one_apply]; simp [Fin.castSucc_inj]

/-- Matrix outer-product characterization of regular simplex frames: `IsRegularSimplexFrame u` holds
if and only if `∑ i, u i = 0` and `(1 / (d + 1)) • ∑ i, u_i u_iᵀ = 1`. -/
theorem isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    IsRegularSimplexFrame u ↔ (∑ i, u i = 0) ∧
      (1 / ((d : ℝ) + 1)) • ∑ i : Fin (d + 1), Matrix.vecMulVec (fun k ↦ u i k) (fun k ↦ u i k) =
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [← transpose_mul_simplexLiftMatrix_eq_one_iff, mul_eq_one_comm,
    simplexLiftMatrix_mul_transpose_eq_one_iff]

/-- Inner-product Parseval tight-frame characterization of regular simplex frames:
`IsRegularSimplexFrame u` holds if and only if `∑ i, u i = 0` and
`(1 / (d + 1)) * ∑ i, ⟪x, u i⟫ * ⟪u i, y⟫ = ⟪x, y⟫` for all `x, y`. -/
theorem isRegularSimplexFrame_iff_sum_eq_zero_and_parseval {d : ℕ}
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    IsRegularSimplexFrame u ↔ (∑ i, u i = 0) ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / ((d : ℝ) + 1)) * ∑ i, inner ℝ x (u i) * inner ℝ (u i) y = inner ℝ x y := by
  rw [isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec]
  refine and_congr_right fun _ ↦ ⟨fun hmat x y ↦ ?_, fun hpar ↦ ?_⟩
  · have hentry : ∀ k l : Fin d,
        (1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), u i k * u i l = if k = l then 1 else 0 :=
      fun k l ↦ by
        simpa [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
          smul_eq_mul] using congr_fun (congr_fun hmat k) l
    simp only [real_inner_euclidean_eq_sum]
    calc
      (1 / ((d : ℝ) + 1)) *
          ∑ i : Fin (d + 1), (∑ k : Fin d, x k * u i k) * (∑ l : Fin d, u i l * y l)
        = ∑ k : Fin d, ∑ l : Fin d,
            x k * y l * ((1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), u i k * u i l) := by
          rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ k : Fin d, ∑ l : Fin d, x k * y l * (if k = l then 1 else 0) := by simp_rw [hentry]
      _ = ∑ k : Fin d, x k * y k := by simp
  · ext k l
    have hkl := hpar (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, one_mul, conj_trivial] at hkl
    simpa [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
      smul_eq_mul, eq_comm] using hkl

/-- The vertices of a regular simplex frame sum to zero. -/
theorem IsRegularSimplexFrame.sum_eq_zero {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) : ∑ i, u i = 0 :=
  (isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec.mp hu).1

/-- Matrix outer-product resolution of the identity for a regular simplex frame. -/
theorem IsRegularSimplexFrame.vecMulVec_sum {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) :
    (1 / ((d : ℝ) + 1)) • ∑ i : Fin (d + 1), Matrix.vecMulVec (fun k ↦ u i k) (fun k ↦ u i k) =
      (1 : Matrix (Fin d) (Fin d) ℝ) :=
  (isRegularSimplexFrame_iff_sum_eq_zero_and_vecMulVec.mp hu).2

/-- Bilinear Parseval identity for a regular simplex frame. -/
theorem IsRegularSimplexFrame.parseval {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) (x y : EuclideanSpace ℝ (Fin d)) :
    (1 / ((d : ℝ) + 1)) * ∑ i, inner ℝ x (u i) * inner ℝ (u i) y = inner ℝ x y :=
  (isRegularSimplexFrame_iff_sum_eq_zero_and_parseval.mp hu).2 x y

/-- Vector tight-frame reconstruction `(1 / (d + 1)) • ∑ i, ⟪u i, x⟫ • u i = x` for a regular
simplex frame. -/
theorem IsRegularSimplexFrame.sum_inner_smul {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / ((d : ℝ) + 1)) • ∑ i, inner ℝ (u i) x • u i = x := by
  apply ext_inner_right ℝ; intro y; rw [real_inner_smul_left, sum_inner]
  simpa [real_inner_smul_left, real_inner_comm x] using hu.parseval x y

/-- Norm Parseval identity `∑ i, ⟪u i, v⟫ ^ 2 = (d + 1) * ‖v‖ ^ 2` for a regular simplex frame. -/
theorem IsRegularSimplexFrame.sum_inner_sq {d : ℕ} {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i, inner ℝ (u i) v ^ 2 = ((d : ℝ) + 1) * ‖v‖ ^ 2 := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hpar := hu.parseval v v; rw [real_inner_self_eq_norm_sq] at hpar
  have hsq : ∑ i, inner ℝ v (u i) * inner ℝ (u i) v = ∑ i, inner ℝ (u i) v ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u i) v, sq]
  rw [hsq] at hpar
  calc
    ∑ i, inner ℝ (u i) v ^ 2
      = ((d : ℝ) + 1) * ((1 / ((d : ℝ) + 1)) * ∑ i, inner ℝ (u i) v ^ 2) := by field_simp [hd1]
    _ = ((d : ℝ) + 1) * ‖v‖ ^ 2 := by rw [hpar]

/-- Canonical recursive regular simplex frame in `EuclideanSpace ℝ (Fin d)` for every `d : ℕ`. -/
noncomputable def regularSimplexFrame : (d : ℕ) → Fin (d + 1) → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | d + 1 => Fin.lastCases
      (WithLp.toLp 2 (Fin.lastCases √((d : ℝ) + 1) (fun _ : Fin d ↦ (0 : ℝ))))
      (fun i : Fin (d + 1) ↦ WithLp.toLp 2
        (Fin.lastCases (-1 / √((d : ℝ) + 1))
          (fun k : Fin d ↦ √(((d : ℝ) + 2) / ((d : ℝ) + 1)) * regularSimplexFrame d i k)))

theorem regularSimplexFrame_zero : regularSimplexFrame 0 = 0 := by rfl

theorem regularSimplexFrame_succ (d : ℕ) :
    regularSimplexFrame (d + 1) = Fin.lastCases
      (WithLp.toLp 2 (Fin.lastCases √((d : ℝ) + 1) (fun _ : Fin d ↦ (0 : ℝ))))
      (fun i : Fin (d + 1) ↦ WithLp.toLp 2
        (Fin.lastCases (-1 / √((d : ℝ) + 1))
          (fun k : Fin d ↦ √(((d : ℝ) + 2) / ((d : ℝ) + 1)) * regularSimplexFrame d i k))) := by rfl

/-- For every dimension `d : ℕ`, `regularSimplexFrame d` is a regular simplex frame. -/
theorem isRegularSimplexFrame_regularSimplexFrame (d : ℕ) :
    IsRegularSimplexFrame (regularSimplexFrame d) := by
  induction d with
  | zero =>
    exact ⟨fun _ ↦ by simp [regularSimplexFrame_zero],
      fun i j hij ↦ False.elim (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))⟩
  | succ d ih =>
    have hd1 : 0 < (d : ℝ) + 1 := by positivity
    have hd2 : 0 ≤ ((d : ℝ) + 2) / ((d : ℝ) + 1) := by positivity
    have hsqrt1 : √((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
    have hsq2 : √(((d : ℝ) + 2) / ((d : ℝ) + 1)) * √(((d : ℝ) + 2) / ((d : ℝ) + 1)) =
        ((d : ℝ) + 2) / ((d : ℝ) + 1) := Real.mul_self_sqrt hd2
    have hinner : ∀ i j : Fin (d + 2),
        inner ℝ (regularSimplexFrame (d + 1) i) (regularSimplexFrame (d + 1) j) =
          if i = j then ((d + 1 : ℕ) : ℝ) else -1 := fun i j ↦ by
      rw [regularSimplexFrame_succ, real_inner_euclidean_eq_sum, Fin.sum_univ_castSucc]
      refine Fin.lastCases (Fin.lastCases ?_ (fun j' ↦ ?_) j)
        (fun i' ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j) i
      · simp [Fin.lastCases_last, Fin.lastCases_castSucc, Real.mul_self_sqrt hd1.le]
      · rw [ite_eq_right (Fin.castSucc_ne_last j').symm]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero,
          zero_add]
        field_simp [hsqrt1]
      · rw [ite_eq_right (Fin.castSucc_ne_last i')]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, Finset.sum_const_zero,
          zero_add]
        field_simp [hsqrt1]
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.castSucc_inj]
        have hsum : (∑ k : Fin d, √(((d : ℝ) + 2) / ((d : ℝ) + 1)) * regularSimplexFrame d i' k *
              (√(((d : ℝ) + 2) / ((d : ℝ) + 1)) * regularSimplexFrame d j' k)) =
            (((d : ℝ) + 2) / ((d : ℝ) + 1)) *
              inner ℝ (regularSimplexFrame d i') (regularSimplexFrame d j') := by
          rw [real_inner_euclidean_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc
            √(((d : ℝ) + 2) / ((d : ℝ) + 1)) * regularSimplexFrame d i' k *
                (√(((d : ℝ) + 2) / ((d : ℝ) + 1)) * regularSimplexFrame d j' k)
              = (√(((d : ℝ) + 2) / ((d : ℝ) + 1)) * √(((d : ℝ) + 2) / ((d : ℝ) + 1))) *
                  (regularSimplexFrame d i' k * regularSimplexFrame d j' k) := by ring
            _ = ((d : ℝ) + 2) / ((d : ℝ) + 1) *
                  (regularSimplexFrame d i' k * regularSimplexFrame d j' k) := by rw [hsq2]
        have htail : -1 / √((d : ℝ) + 1) * (-1 / √((d : ℝ) + 1)) = 1 / ((d : ℝ) + 1) := by
          field_simp [hsqrt1]; rw [sq, Real.mul_self_sqrt hd1.le]
        rw [hsum, ih.inner_apply, htail]
        split_ifs <;> [push_cast; skip] <;> field_simp [hd1.ne'] <;> ring
    exact ⟨fun i ↦ by rw [← real_inner_self_eq_norm_sq, hinner, ite_eq_left rfl],
      fun i j hij ↦ by rw [hinner, ite_eq_right hij]⟩

private noncomputable def frameTransMap {d : ℕ}
    (u v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := (1 / ((d : ℝ) + 1)) • ∑ i, inner ℝ (u i) x • v i
  map_add' x y := by simp [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [real_inner_smul_right, RingHom.id_apply, mul_smul, ← Finset.smul_sum]; rw [smul_comm]

private lemma frameTransMap_vertex {d : ℕ} {u v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) (hv : IsRegularSimplexFrame v) (j : Fin (d + 1)) :
    frameTransMap u v (u j) = v j := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hterm : ∀ i : Fin (d + 1),
      inner ℝ (u i) (u j) • v i = (if i = j then ((d : ℝ) + 1) • v j else 0) - v i := fun i ↦ by
    rw [hu.inner_apply]; split_ifs with hij
    · subst hij; rw [add_smul, one_smul, add_sub_cancel_right]
    · rw [neg_one_smul, zero_sub]
  dsimp [frameTransMap]; simp_rw [hterm]
  rw [Finset.sum_sub_distrib, hv.sum_eq_zero, sub_zero, Finset.sum_ite_eq' Finset.univ j]
  simp [smul_smul, hd1]

private lemma inner_self_frameTransMap {d : ℕ}
    (u w : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (frameTransMap u w x) (frameTransMap u w x) = (1 / ((d : ℝ) + 1)) ^ 2 *
      ∑ i, ∑ j, inner ℝ (u i) x * inner ℝ (u j) x * inner ℝ (w i) (w j) := by
  dsimp [frameTransMap]; rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp only [sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Any two regular simplex frames in `EuclideanSpace ℝ (Fin d)` are related by a linear isometric
equivalence. -/
theorem IsRegularSimplexFrame.exists_linearIsometryEquiv_eq {d : ℕ}
    {u v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu : IsRegularSimplexFrame u) (hv : IsRegularSimplexFrame v) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), ∀ i, U (u i) = v i := by
  have hML : ∀ x, frameTransMap v u (frameTransMap u v x) = x := fun x ↦ by
    conv_lhs => rw [← hu.sum_inner_smul x]
    rw [map_smul, map_smul, map_sum, map_sum]
    simp_rw [map_smul, frameTransMap_vertex hu hv, frameTransMap_vertex hv hu]
    exact hu.sum_inner_smul x
  have hLM : ∀ y, frameTransMap u v (frameTransMap v u y) = y := fun y ↦ by
    conv_lhs => rw [← hv.sum_inner_smul y]
    rw [map_smul, map_smul, map_sum, map_sum]
    simp_rw [map_smul, frameTransMap_vertex hv hu, frameTransMap_vertex hu hv]
    exact hv.sum_inner_smul y
  have hnorm : ∀ x, ‖frameTransMap u v x‖ = ‖x‖ := fun x ↦ by
    have hinner_eq : inner ℝ (frameTransMap u v x) (frameTransMap u v x) = inner ℝ x x := by
      have h2 : inner ℝ x x = (1 / ((d : ℝ) + 1)) ^ 2 *
          ∑ i, ∑ j, inner ℝ (u i) x * inner ℝ (u j) x * inner ℝ (u i) (u j) := by
        conv_lhs => rw [show x = frameTransMap u u x from (hu.sum_inner_smul x).symm]
        exact inner_self_frameTransMap u u x
      rw [inner_self_frameTransMap u v x, h2]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hv.inner_apply, hu.inner_apply]
    have hsq : ‖frameTransMap u v x‖ ^ 2 = ‖x‖ ^ 2 := by
      rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner_eq
    nlinarith [norm_nonneg (frameTransMap u v x), norm_nonneg x]
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap (frameTransMap u v) (frameTransMap v u)
             (LinearMap.ext hLM) (LinearMap.ext hML)
           norm_map' := hnorm }, frameTransMap_vertex hu hv⟩

end RegularSimplexFrame

/-! ### 2. Exponential mean maximization on zero-sum Euclidean spheres -/

section SphereZeroSumMax

/-- Zero-sum sphere `{y ∈ ℝ^n : ∑ i, y i = 0 ∧ ‖y‖ ^ 2 = n}` of radius `√n` in
`EuclideanSpace ℝ (Fin n)`. -/
def sphereZeroSumSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (∑ i, y i = 0) ∧ ‖y‖ ^ 2 = (n : ℝ)}

theorem sphereZeroSumSet_def (n : ℕ) :
    sphereZeroSumSet n = {y | (∑ i, y i = 0) ∧ ‖y‖ ^ 2 = (n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_sphereZeroSumSet_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ sphereZeroSumSet n ↔ (∑ i, y i = 0) ∧ ‖y‖ ^ 2 = (n : ℝ) := by rfl

/-- Characterization of `sphereZeroSumSet n` via orthogonality to the all-ones vector
`1_n = WithLp.toLp 2 (fun _ ↦ 1)`. -/
theorem mem_sphereZeroSumSet_iff_inner_ones {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ sphereZeroSumSet n ↔
      inner ℝ y (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) = 0 ∧ ‖y‖ ^ 2 = (n : ℝ) := by
  rw [mem_sphereZeroSumSet_iff, real_inner_euclidean_eq_sum]; simp

/-- Negation symmetry `-y ∈ sphereZeroSumSet n ↔ y ∈ sphereZeroSumSet n`. -/
@[grind =]
theorem neg_mem_sphereZeroSumSet_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    -y ∈ sphereZeroSumSet n ↔ y ∈ sphereZeroSumSet n := by simp [Finset.sum_neg_distrib]

/-- For every `n : ℕ`, `sphereZeroSumSet n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_sphereZeroSumSet (n : ℕ) : IsCompact (sphereZeroSumSet n) := by
  have heq : sphereZeroSumSet n = {y | ∑ i, y i = 0} ∩ Metric.sphere 0 √(n : ℝ) := by
    ext y; rw [mem_sphereZeroSumSet_iff, mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_sphere,
      dist_zero_right]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by rw [← h, Real.sqrt_sq (norm_nonneg y)],
      fun h ↦ by rw [h, Real.sq_sqrt (Nat.cast_nonneg n)]⟩
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i, y i) := by fun_prop
  rw [heq]; exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) √(n : ℝ)).inter_left
    (isClosed_eq hcont continuous_const)

private noncomputable def canonicalSphereZeroSumVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) = 0 then √((n : ℝ) - 1) else -1 / √((n : ℝ) - 1)

private lemma sum_canonicalSphereZeroSumVec_comp {n : ℕ} (hn : 2 ≤ n) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (canonicalSphereZeroSumVec n i) =
      g √((n : ℝ) - 1) + ((n : ℝ) - 1) * g (-1 / √((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Fin.sum_univ_succ]
  simp only [canonicalSphereZeroSumVec, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 2; push_cast; ring

private lemma canonicalSphereZeroSumVec_mem {n : ℕ} (hn : 2 ≤ n) :
    canonicalSphereZeroSumVec n ∈ sphereZeroSumSet n := by
  have hn1 : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hsq : √((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  rw [mem_sphereZeroSumSet_iff, ← real_inner_self_eq_norm_sq, real_inner_euclidean_eq_sum]
  refine ⟨?_, ?_⟩
  · change ∑ i, id (canonicalSphereZeroSumVec n i) = 0
    rw [sum_canonicalSphereZeroSumVec_comp hn id]; dsimp only [id_eq]
    field_simp [hsq]; rw [sq, Real.mul_self_sqrt hn1.le]; ring
  · change ∑ i, (fun x ↦ x * x) (canonicalSphereZeroSumVec n i) = n
    rw [sum_canonicalSphereZeroSumVec_comp hn (fun x ↦ x * x), Real.mul_self_sqrt hn1.le]
    field_simp [hsq]; rw [sq, Real.mul_self_sqrt hn1.le]; ring

private lemma exp_mean_canonicalSphereZeroSumVec {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    (1 / (n : ℝ)) * ∑ i, Real.exp (s * canonicalSphereZeroSumVec n i) =
      (1 / (n : ℝ)) * Real.exp (s * √((n : ℝ) - 1)) +
        (1 - 1 / (n : ℝ)) * Real.exp (-s / √((n : ℝ) - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sum_canonicalSphereZeroSumVec_comp hn (fun x ↦ Real.exp (s * x)),
    show s * (-1 / √((n : ℝ) - 1)) = -s / √((n : ℝ) - 1) by ring]
  field_simp [hn0]

/-- For `n ≥ 2`, `sphereZeroSumSet n` is nonempty. -/
theorem sphereZeroSumSet_nonempty {n : ℕ} (hn : 2 ≤ n) : (sphereZeroSumSet n).Nonempty :=
  ⟨canonicalSphereZeroSumVec n, canonicalSphereZeroSumVec_mem hn⟩

private lemma hasDerivAt_rotCoord (m u v : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ m + Real.cos θ * u + Real.sin θ / √3 * v) (v / √3) 0 :=
  ((((Real.hasDerivAt_cos 0).mul_const u).const_add m).fun_add
    (((Real.hasDerivAt_sin 0).div_const √3).mul_const v)).congr_deriv (by simp; ring)

private lemma rotCoord_sq (m u v θ : ℝ) :
    (m + Real.cos θ * u + Real.sin θ / √3 * v) ^ 2 = (m + Real.cos θ * u) ^ 2 +
      2 * (m + Real.cos θ * u) * (Real.sin θ / √3 * v) + Real.sin θ ^ 2 * v ^ 2 / 3 := by
  have hsin : (Real.sin θ / √3 * v) ^ 2 = Real.sin θ ^ 2 * v ^ 2 / 3 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), mul_div_right_comm]
  linear_combination hsin

private lemma not_three_strict_values_of_isMaxOn_exp {n : ℕ} {s : ℝ} (hs : 0 < s)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ sphereZeroSumSet n)
    (hmax : IsMaxOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ r, Real.exp (s * z r))
      (sphereZeroSumSet n) y)
    {i j k : Fin n} (hij : y i < y j) (hjk : y j < y k) : False := by
  have hik : y i < y k := hij.trans hjk
  have hij_ne : i ≠ j := fun h ↦ hij.ne (congrArg y h)
  have hjk_ne : j ≠ k := fun h ↦ hjk.ne (congrArg y h)
  have hik_ne : i ≠ k := fun h ↦ hik.ne (congrArg y h)
  let a := y i; let b := y j; let c := y k; let m : ℝ := (a + b + c) / 3
  let x₁ : ℝ → ℝ := fun θ ↦ m + Real.cos θ * (a - m) + (Real.sin θ / √3) * (b - c)
  let x₂ : ℝ → ℝ := fun θ ↦ m + Real.cos θ * (b - m) + (Real.sin θ / √3) * (c - a)
  let x₃ : ℝ → ℝ := fun θ ↦ m + Real.cos θ * (c - m) + (Real.sin θ / √3) * (a - b)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ WithLp.toLp 2 fun r ↦
    if r = i then x₁ θ else if r = j then x₂ θ else if r = k then x₃ θ else y r
  let T : Finset (Fin n) := {i, j, k}
  have hcard_ij : j ∉ ({k} : Finset (Fin n)) := by simp [hjk_ne]
  have hcard_i : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij_ne, hik_ne]
  have hsum_T : ∀ f : Fin n → ℝ, ∑ r ∈ T, f r = f i + f j + f k := fun f ↦ by
    dsimp [T]; rw [Finset.sum_insert hcard_i, Finset.sum_insert hcard_ij, Finset.sum_singleton,
      add_assoc]
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ sphereZeroSumSet n := fun θ ↦ by
    have hrest : ∀ r ∉ T, γ θ r = y r := fun r hr ↦ by
      have hri : r ≠ i := fun h ↦ hr (by simp [T, h])
      have hrj : r ≠ j := fun h ↦ hr (by simp [T, h])
      have hrk : r ≠ k := fun h ↦ hr (by simp [T, h])
      simp [γ, hri, hrj, hrk]
    have hγi : γ θ i = x₁ θ := by simp [γ]
    have hγj : γ θ j = x₂ θ := by simp [γ, hij_ne.symm]
    have hγk : γ θ k = x₃ θ := by simp [γ, hik_ne.symm, hjk_ne.symm]
    rw [mem_sphereZeroSumSet_iff]; refine ⟨?_, ?_⟩
    · rw [← Finset.sum_sdiff (Finset.subset_univ T), hsum_T, hγi, hγj, hγk]
      have hsdiff : ∑ r ∈ Finset.univ \ T, γ θ r = ∑ r ∈ Finset.univ \ T, y r :=
        Finset.sum_congr rfl fun r hr ↦ hrest r (Finset.mem_sdiff.mp hr).2
      have hxyz : x₁ θ + x₂ θ + x₃ θ = y i + y j + y k := by dsimp [x₁, x₂, x₃, m, a, b, c]; ring
      rw [hsdiff, hxyz, ← hsum_T y, Finset.sum_sdiff (Finset.subset_univ T), hy.1]
    · have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2 = ∑ r : Fin n, z r ^ 2 := fun z ↦ by
        rw [← real_inner_self_eq_norm_sq, real_inner_euclidean_eq_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (sq (z r)).symm
      rw [hnorm_eq, ← Finset.sum_sdiff (Finset.subset_univ T), hsum_T, hγi, hγj, hγk]
      have hsdiff : ∑ r ∈ Finset.univ \ T, (γ θ r) ^ 2 = ∑ r ∈ Finset.univ \ T, (y r) ^ 2 :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hrest r (Finset.mem_sdiff.mp hr).2]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hxyz2 : x₁ θ ^ 2 + x₂ θ ^ 2 + x₃ θ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
        dsimp only [x₁, x₂, x₃]; rw [rotCoord_sq, rotCoord_sq, rotCoord_sq]; dsimp only [m]
        linear_combination ((b - c) ^ 2 + (c - a) ^ 2 + (a - b) ^ 2) / 3 * hcs
      rw [hsdiff, hxyz2, ← hsum_T (fun r ↦ y r ^ 2), Finset.sum_sdiff (Finset.subset_univ T),
        ← hnorm_eq y, hy.2]
  have hγ0 : γ 0 = y := by
    ext r; dsimp [γ, x₁, x₂, x₃, m, a, b, c]
    split_ifs with hri hrj hrk
    · subst hri; simp only [Real.cos_zero, Real.sin_zero]; ring
    · subst hrj; simp only [Real.cos_zero, Real.sin_zero]; ring
    · subst hrk; simp only [Real.cos_zero, Real.sin_zero]; ring
    · rfl
  let φ : ℝ → ℝ := fun θ ↦ ∑ r : Fin n, Real.exp (s * γ θ r)
  have hloc : IsLocalMax φ 0 := Filter.Eventually.of_forall fun θ ↦ by
    dsimp [φ]; rw [hγ0]; exact hmax (hγ_mem θ)
  have hd_coord : ∀ r : Fin n, HasDerivAt (fun θ ↦ γ θ r)
      (if r = i then (b - c) / √3 else if r = j then (c - a) / √3
        else if r = k then (a - b) / √3 else 0) 0 := fun r ↦ by
    dsimp [γ]; split_ifs
    · exact hasDerivAt_rotCoord m (a - m) (b - c)
    · exact hasDerivAt_rotCoord m (b - m) (c - a)
    · exact hasDerivAt_rotCoord m (c - m) (a - b)
    · exact hasDerivAt_const 0 (y r)
  have hd_φ : HasDerivAt φ (∑ r : Fin n, Real.exp (s * γ 0 r) *
      (s * if r = i then (b - c) / √3 else if r = j then (c - a) / √3
        else if r = k then (a - b) / √3 else 0)) 0 :=
    HasDerivAt.fun_sum fun r _ ↦ ((hd_coord r).const_mul s).exp
  have hderiv0 := hloc.hasDerivAt_eq_zero hd_φ
  rw [hγ0, ← Finset.sum_sdiff (Finset.subset_univ T)] at hderiv0
  have hsdiff0 : (∑ r ∈ Finset.univ \ T, Real.exp (s * y r) *
      (s * if r = i then (b - c) / √3 else if r = j then (c - a) / √3
        else if r = k then (a - b) / √3 else 0)) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hrT := (Finset.mem_sdiff.mp hr).2
      have hri : r ≠ i := fun h ↦ hrT (by simp [T, h])
      have hrj : r ≠ j := fun h ↦ hrT (by simp [T, h])
      have hrk : r ≠ k := fun h ↦ hrT (by simp [T, h])
      simp [hri, hrj, hrk]
  rw [hsdiff0, zero_add, hsum_T] at hderiv0
  simp only [↓reduceIte, hij_ne.symm, hik_ne.symm, hjk_ne.symm] at hderiv0
  have hs3 : s / √3 ≠ 0 := div_ne_zero hs.ne' (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlin : Real.exp (s * a) * (b - c) + Real.exp (s * b) * (c - a) +
      Real.exp (s * c) * (a - b) = 0 := by
    have hfac : Real.exp (s * a) * (s * ((b - c) / √3)) + Real.exp (s * b) * (s * ((c - a) / √3)) +
        Real.exp (s * c) * (s * ((a - b) / √3)) = (s / √3) *
        (Real.exp (s * a) * (b - c) + Real.exp (s * b) * (c - a) +
          Real.exp (s * c) * (a - b)) := by ring
    exact (mul_eq_zero.mp (hfac ▸ hderiv0)).resolve_left hs3
  have hca : 0 < c - a := sub_pos.mpr hik
  let w₁ : ℝ := (c - b) / (c - a); let w₂ : ℝ := (b - a) / (c - a)
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hca.ne']; ring
  have hw_pt : w₁ • (s * a) + w₂ • (s * c) = s * b := by
    simp only [smul_eq_mul, w₁, w₂]; field_simp [hca.ne']; ring
  have hstrict := strictConvexOn_exp.2 (mem_univ (s * a)) (mem_univ (s * c))
    ((mul_lt_mul_of_pos_left hik hs).ne) (div_pos (sub_pos.mpr hjk) hca)
    (div_pos (sub_pos.mpr hij) hca) hw_sum
  rw [hw_pt] at hstrict; simp only [smul_eq_mul] at hstrict
  have hmul := mul_lt_mul_of_pos_left hstrict hca
  have hrhs_mul : (c - a) * ((c - b) / (c - a) * Real.exp (s * a) +
      (b - a) / (c - a) * Real.exp (s * c)) =
      (c - b) * Real.exp (s * a) + (b - a) * Real.exp (s * c) := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hca.ne', ← mul_assoc, mul_div_cancel₀ _ hca.ne']
  rw [hrhs_mul] at hmul; linarith [hlin, hmul]

private lemma nonneg_of_zero_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x > 0, 0 ≤ f' x) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ f r := by
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x).deriv]; exact hnn x hx
  simpa [hf0] using hmono (Set.mem_Ici.mpr le_rfl) hr hr

private lemma exp_aux_g_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Real.exp r * (r - 2) + r + 2 := by
  let g1 : ℝ → ℝ := fun x ↦ Real.exp x * (x - 1) + 1
  have hg1 : ∀ x > 0, 0 ≤ g1 x := fun x hx ↦
    nonneg_of_zero_of_hasDerivAt_nonneg g1 (fun y ↦ y * Real.exp y) (by simp [g1])
      (fun y ↦ (((Real.hasDerivAt_exp y).fun_mul
        ((hasDerivAt_id' y).sub_const 1)).add_const 1).congr_deriv (by ring))
      (fun y hy ↦ mul_nonneg hy.le (Real.exp_pos y).le) hx.le
  exact nonneg_of_zero_of_hasDerivAt_nonneg (fun x ↦ Real.exp x * (x - 2) + x + 2) g1 (by simp)
    (fun y ↦ ((((Real.hasDerivAt_exp y).fun_mul ((hasDerivAt_id' y).sub_const 2)).fun_add
      (hasDerivAt_id' y)).add_const 2).congr_deriv (by dsimp [g1]; ring)) hg1 hr

private lemma monotoneOn_twoValueExpObj {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (fun a : ℝ ↦ (Real.exp (s * a) + a ^ 2 * Real.exp (-s / a)) / (1 + a ^ 2))
      (Set.Ioi 0) := by
  let F : ℝ → ℝ := fun a ↦ (Real.exp (s * a) + a ^ 2 * Real.exp (-s / a)) / (1 + a ^ 2)
  have hd : ∀ a : ℝ, 0 < a → HasDerivAt F
      (a * Real.exp (-s / a) *
        (Real.exp (s * (1 / a + a)) * (s * (1 / a + a) - 2) + s * (1 / a + a) + 2) /
        (1 + a ^ 2) ^ 2) a := fun a ha ↦ by
    have ha0 : a ≠ 0 := ha.ne'
    have hden : 1 + a ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (s * x)) (Real.exp (s * a) * s) a :=
      ((hasDerivAt_id' a).const_mul s).exp.congr_deriv (by ring)
    have hd_div : HasDerivAt (fun x : ℝ ↦ -s / x) (s / a ^ 2) a :=
      ((hasDerivAt_const a (-s)).fun_div (hasDerivAt_id' a) ha0).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.exp (-s / x))
        (2 * a * Real.exp (-s / a) + a ^ 2 * (Real.exp (-s / a) * (s / a ^ 2))) a :=
      ((hasDerivAt_pow 2 a).fun_mul hd_div.exp).congr_deriv (by ring)
    have hd_denom : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * a) a :=
      ((hasDerivAt_pow 2 a).const_add 1).congr_deriv (by ring)
    refine ((hd1.fun_add hd2).fun_div hd_denom hden).congr_deriv ?_
    have hexp : Real.exp (s * a) = Real.exp (-s / a) * Real.exp (s * (1 / a + a)) := by
      rw [← Real.exp_add]; congr 1; field_simp [ha0]; ring
    rw [hexp]; field_simp [ha0, hden]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun a ha ↦ (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha ↦ (hd a (by rwa [interior_Ioi] at ha)).differentiableAt.differentiableWithinAt)
    fun a ha ↦ ?_
  rw [interior_Ioi] at ha; have ha_pos : 0 < a := ha; rw [(hd a ha_pos).deriv]
  have hr : 0 ≤ s * (1 / a + a) := mul_nonneg hs (by positivity)
  exact div_nonneg (mul_nonneg (mul_nonneg ha_pos.le (Real.exp_pos _).le) (exp_aux_g_nonneg hr))
    (sq_nonneg _)

/-- Exact evaluation of the maximum of `(1 / n) * ∑ i, exp (s * y i)` over `sphereZeroSumSet n`
for `n ≥ 2` and `s ≥ 0`. -/
theorem isGreatest_exp_mean_sphereZeroSumSet {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    IsGreatest
      ((fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / (n : ℝ)) * ∑ i, Real.exp (s * y i)) ''
        sphereZeroSumSet n)
      ((1 / (n : ℝ)) * Real.exp (s * √((n : ℝ) - 1)) +
        (1 - 1 / (n : ℝ)) * Real.exp (-s / √((n : ℝ) - 1))) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  refine ⟨⟨canonicalSphereZeroSumVec n, canonicalSphereZeroSumVec_mem hn,
    exp_mean_canonicalSphereZeroSumVec hn s⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Finset.sum_const, nsmul_eq_mul, hn0.ne']
  · let obj : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∑ r, Real.exp (s * z r)
    have hcont : Continuous obj := by fun_prop
    obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_sphereZeroSumSet n).exists_isMaxOn
      (sphereZeroSumSet_nonempty hn) hcont.continuousOn
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let a : ℝ := Finset.univ.sup' hne (fun r ↦ y₀ r)
    let b : ℝ := Finset.univ.inf' hne (fun r ↦ y₀ r)
    obtain ⟨k_max, -, hk_max⟩ := Finset.exists_mem_eq_sup' hne (fun r ↦ y₀ r)
    obtain ⟨i_min, -, hi_min⟩ := Finset.exists_mem_eq_inf' hne (fun r ↦ y₀ r)
    have ha_eq : y₀ k_max = a := hk_max.symm
    have hb_eq : y₀ i_min = b := hi_min.symm
    have hba_le : b ≤ a := hb_eq ▸ Finset.le_sup' (fun r ↦ y₀ r) (Finset.mem_univ i_min)
    have hba : b < a := by
      rcases eq_or_lt_of_le hba_le with h_eq | h_lt
      · exfalso
        have hconst : ∀ r : Fin n, y₀ r = a := fun r ↦
          le_antisymm (Finset.le_sup' (fun m ↦ y₀ m) (Finset.mem_univ r))
            (h_eq ▸ Finset.inf'_le (fun m ↦ y₀ m) (Finset.mem_univ r))
        have hsum0 := hy₀.1
        simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum0
        have ha0 : a = 0 := (mul_eq_zero.mp hsum0).resolve_left hn0.ne'
        have hy0_zero : y₀ = 0 := by ext r; simp [hconst r, ha0]
        have hnorm := hy₀.2; rw [hy0_zero, norm_zero, sq, mul_zero] at hnorm; linarith
      · exact h_lt
    have htwo : ∀ r : Fin n, y₀ r = a ∨ y₀ r = b := fun r ↦ by
      rcases eq_or_lt_of_le (Finset.le_sup' (fun m ↦ y₀ m) (Finset.mem_univ r)) with hra | hra
      · exact Or.inl hra
      · rcases eq_or_lt_of_le (Finset.inf'_le (fun m ↦ y₀ m) (Finset.mem_univ r)) with hrb | hrb
        · exact Or.inr hrb.symm
        · exact False.elim (not_three_strict_values_of_isMaxOn_exp hs_pos hy₀ hmax
            (hi_min ▸ hrb) (hk_max ▸ hra))
    let S : Finset (Fin n) := Finset.univ.filter fun r ↦ y₀ r = a
    let k : ℕ := S.card
    have hk_pos : 1 ≤ k :=
      Finset.card_pos.mpr ⟨k_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq⟩⟩
    have hk_lt : k < n := by
      have hi_not : i_min ∉ S := by simp [S, hb_eq, hba.ne]
      have hss : S ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun hS ↦ hi_not (hS ▸ Finset.mem_univ _)
      simpa using Finset.card_lt_card hss
    have hk_real_pos : (0 : ℝ) < k := by positivity
    have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk_lt
      linarith
    have hsum_comp : ∀ g : ℝ → ℝ,
        ∑ r : Fin n, g (y₀ r) = (k : ℝ) * g a + ((n : ℝ) - (k : ℝ)) * g b := fun g ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS_sum : ∑ r ∈ S, g (y₀ r) = (k : ℝ) * g a := by
        rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2], Finset.sum_const,
          nsmul_eq_mul]
      have hSc_sum : ∑ r ∈ Finset.univ \ S, g (y₀ r) = ((n : ℝ) - (k : ℝ)) * g b := by
        have hy₀_Sc : ∀ r ∈ Finset.univ \ S, y₀ r = b := fun r hr ↦ (htwo r).resolve_left fun h ↦
          (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finset.sum_congr rfl fun r hr ↦ by rw [hy₀_Sc r hr], Finset.sum_const, nsmul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hk_lt.le]
      linarith
    have hsum_ab : (k : ℝ) * a + ((n : ℝ) - (k : ℝ)) * b = 0 := by
      simpa using (hsum_comp id).symm.trans hy₀.1
    have hsq_ab : (k : ℝ) * a ^ 2 + ((n : ℝ) - (k : ℝ)) * b ^ 2 = (n : ℝ) := by
      have h1 := hy₀.2; rw [← real_inner_self_eq_norm_sq, real_inner_euclidean_eq_sum] at h1
      simpa [sq] using (hsum_comp (fun x ↦ x * x)).symm.trans h1
    have hb_val : b = -((k : ℝ) / ((n : ℝ) - (k : ℝ))) * a := by field_simp [hnk_pos.ne']; linarith
    have ha_pos : 0 < a := by
      by_contra ha_le; push Not at ha_le
      have hb_nn : 0 ≤ b := hb_val ▸ mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (div_pos hk_real_pos hnk_pos).le) ha_le
      linarith
    have ha_sq : a ^ 2 = ((n : ℝ) - (k : ℝ)) / (k : ℝ) := by
      rw [hb_val] at hsq_ab
      have hclear : (k : ℝ) * a ^ 2 * (n : ℝ) = (n : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        field_simp [hnk_pos.ne'] at hsq_ab; nlinarith
      rw [eq_div_iff hk_real_pos.ne']; nlinarith [hn0]
    have hb_inv : b = -1 / a := by
      rw [hb_val]; field_simp [hnk_pos.ne', ha_pos.ne']
      nlinarith [mul_div_cancel₀ ((n : ℝ) - (k : ℝ)) hk_real_pos.ne', ha_sq]
    have ha_le : a ≤ √((n : ℝ) - 1) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      rw [← Real.sqrt_sq ha_pos.le, ha_sq]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hk_real_pos).mpr (by nlinarith))
    have hobj_y₀ :
        (1 / (n : ℝ)) * obj y₀ = (Real.exp (s * a) + a ^ 2 * Real.exp (-s / a)) / (1 + a ^ 2) := by
      dsimp [obj]
      rw [hsum_comp (fun x ↦ Real.exp (s * x)), show s * b = -s / a by rw [hb_inv]; ring, ha_sq]
      field_simp [hn0.ne', hk_real_pos.ne']; ring
    have hF_le := monotoneOn_twoValueExpObj hs ha_pos (Real.sqrt_pos.mpr hn1) ha_le
    have hF_top :
        (Real.exp (s * √((n : ℝ) - 1)) + √((n : ℝ) - 1) ^ 2 * Real.exp (-s / √((n : ℝ) - 1))) /
          (1 + √((n : ℝ) - 1) ^ 2) = (1 / (n : ℝ)) * Real.exp (s * √((n : ℝ) - 1)) +
            (1 - 1 / (n : ℝ)) * Real.exp (-s / √((n : ℝ) - 1)) := by
      rw [Real.sq_sqrt hn1.le]; field_simp [hn0.ne']; ring
    calc
      (1 / (n : ℝ)) * ∑ i, Real.exp (s * y i)
        ≤ (1 / (n : ℝ)) * obj y₀ := mul_le_mul_of_nonneg_left (hmax hy) (by positivity)
      _ = (Real.exp (s * a) + a ^ 2 * Real.exp (-s / a)) / (1 + a ^ 2) := hobj_y₀
      _ ≤ (1 / (n : ℝ)) * Real.exp (s * √((n : ℝ) - 1)) +
            (1 - 1 / (n : ℝ)) * Real.exp (-s / √((n : ℝ) - 1)) := by
          simpa only [hF_top] using hF_le

/-- Supremum formula `sSup ((fun y ↦ (1 / n) * ∑ i, exp (s * y i)) '' sphereZeroSumSet n)` for
`n ≥ 2` and `s ≥ 0`. -/
theorem sSup_exp_mean_sphereZeroSumSet {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / (n : ℝ)) * ∑ i, Real.exp (s * y i)) ''
      sphereZeroSumSet n) = (1 / (n : ℝ)) * Real.exp (s * √((n : ℝ) - 1)) +
        (1 - 1 / (n : ℝ)) * Real.exp (-s / √((n : ℝ) - 1)) :=
  (isGreatest_exp_mean_sphereZeroSumSet hn hs).csSup_eq

/-- Pointwise upper bound on `(1 / n) * ∑ i, exp (s * y i)` for `y ∈ sphereZeroSumSet n`,
`n ≥ 2`, and `s ≥ 0`. -/
theorem exp_mean_le_of_mem_sphereZeroSumSet {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ sphereZeroSumSet n) :
    (1 / (n : ℝ)) * ∑ i, Real.exp (s * y i) ≤ (1 / (n : ℝ)) * Real.exp (s * √((n : ℝ) - 1)) +
      (1 - 1 / (n : ℝ)) * Real.exp (-s / √((n : ℝ) - 1)) :=
  (isGreatest_exp_mean_sphereZeroSumSet hn hs).2 ⟨y, hy, rfl⟩

/-- Two-sided pointwise upper bound on `(1 / n) * ∑ i, exp (s * y i)` in terms of `|s|` for all
`s : ℝ`, `n ≥ 2`, and `y ∈ sphereZeroSumSet n`. -/
theorem exp_mean_le_abs_of_mem_sphereZeroSumSet {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ sphereZeroSumSet n) :
    (1 / (n : ℝ)) * ∑ i, Real.exp (s * y i) ≤ (1 / (n : ℝ)) * Real.exp (|s| * √((n : ℝ) - 1)) +
      (1 - 1 / (n : ℝ)) * Real.exp (-|s| / √((n : ℝ) - 1)) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact exp_mean_le_of_mem_sphereZeroSumSet hn hs hy
  · rw [abs_of_neg hs]
    simpa [PiLp.neg_apply] using exp_mean_le_of_mem_sphereZeroSumSet hn (neg_pos.mpr hs).le
      (neg_mem_sphereZeroSumSet_iff.mpr hy)

end SphereZeroSumMax

/-! ### 3. Kearns–Saul inequality and scaled regular-simplex sub-Gaussianity -/

section KearnsSaulAndSimplexLaw

private lemma strictAntiOn_tanh_div_self :
    StrictAntiOn (fun s : ℝ ↦ Real.tanh s / s) (Set.Ioi 0) := by
  have hd_tanh : ∀ x : ℝ, HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := fun x ↦ by
    rw [Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh x
  let k : ℝ → ℝ := fun x ↦ x * (1 - Real.tanh x ^ 2) - Real.tanh x
  have hd_k : ∀ x : ℝ, HasDerivAt k (-2 * x * Real.tanh x * (1 - Real.tanh x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - Real.tanh y ^ 2)
        (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x :=
      (((hd_tanh x).fun_pow 2).const_sub 1).congr_deriv (by ring)
    exact (((hasDerivAt_id' x).fun_mul h1).fun_sub (hd_tanh x)).congr_deriv (by ring)
  have hk_neg : ∀ x > 0, k x < 0 := fun x hx ↦ by
    have hanti : StrictAntiOn k (Set.Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun y _ ↦ (hd_k y).continuousAt.continuousWithinAt) fun y hy ↦ by
        rw [interior_Ici] at hy; rw [(hd_k y).deriv]
        have htanh : 0 < Real.tanh y := by simpa using Real.tanh_strictMono hy
        have hsec : 0 < 1 - Real.tanh y ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
        have hprod : 0 < y * Real.tanh y * (1 - Real.tanh y ^ 2) := mul_pos (mul_pos hy htanh) hsec
        linarith
    simpa [k] using hanti (Set.mem_Ici.mpr le_rfl) hx.le hx
  have hd_q : ∀ x : ℝ, 0 < x → HasDerivAt (fun s : ℝ ↦ Real.tanh s / s) (k x / x ^ 2) x :=
    fun x hx ↦ ((hd_tanh x).fun_div (hasDerivAt_id' x) hx.ne').congr_deriv (by dsimp [k]; ring)
  exact strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hd_q x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Ioi] at hx; rw [(hd_q x hx).deriv]
      exact div_neg_of_neg_of_pos (hk_neg x hx) (sq_pos_of_pos hx)

private lemma log_cosh_sub_le_tanh_div_mul_sq_sub {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Real.log (Real.cosh x) - Real.log (Real.cosh r) ≤
      (Real.tanh r / (2 * r)) * (x ^ 2 - r ^ 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ (Real.tanh r / (2 * r)) * (y ^ 2 - r ^ 2) -
      (Real.log (Real.cosh y) - Real.log (Real.cosh r)) by
    have h := hnonneg |x| (abs_nonneg x); rw [sq_abs, Real.cosh_abs] at h; linarith
  intro y hy
  let ψ : ℝ → ℝ := fun z ↦ (Real.tanh r / (2 * r)) * (z ^ 2 - r ^ 2) -
    (Real.log (Real.cosh z) - Real.log (Real.cosh r))
  have hd_ψ : ∀ z : ℝ, HasDerivAt ψ ((Real.tanh r / r) * z - Real.tanh z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ (Real.tanh r / (2 * r)) * (w ^ 2 - r ^ 2))
        ((Real.tanh r / r) * z) z :=
      (((hasDerivAt_pow 2 z).sub_const (r ^ 2)).const_mul (Real.tanh r / (2 * r))).congr_deriv
        (by field_simp [hr.ne']; ring)
    exact h1.fun_sub ((Real.hasDerivAt_log_cosh z).sub_const (Real.log (Real.cosh r)))
  rcases le_or_gt y r with hyr | hyr
  · have hanti : AntitoneOn ψ (Set.Icc 0 r) := antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun z _ ↦ (hd_ψ z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd_ψ z).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [interior_Icc] at hz; rw [(hd_ψ z).deriv]
        have hmul := mul_lt_mul_of_pos_right (strictAntiOn_tanh_div_self hz.1 hr hz.2) hz.1
        rw [div_mul_cancel₀ _ hz.1.ne'] at hmul; linarith
    simpa [ψ] using hanti ⟨hy, hyr⟩ ⟨hr.le, le_rfl⟩ hyr
  · have hmono : MonotoneOn ψ (Set.Ici r) := monotoneOn_of_deriv_nonneg (convex_Ici r)
      (fun z _ ↦ (hd_ψ z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd_ψ z).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [interior_Ici] at hz; rw [(hd_ψ z).deriv]
        have hz_pos : 0 < z := hr.trans hz
        have hmul := mul_lt_mul_of_pos_right (strictAntiOn_tanh_div_self hr hz_pos hz) hz_pos
        rw [div_mul_cancel₀ _ hz_pos.ne'] at hmul; linarith
    simpa [ψ] using hmono (Set.mem_Ici.mpr le_rfl) hyr.le hyr.le

private lemma bernoulli_centered_mgf_le_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤
      Real.exp (t ^ 2 / (4 * kearnsSaulRatio p)) := by
  have hp1 : 0 < 1 - p := by linarith
  let r : ℝ := Real.log ((1 - p) / p) / 2
  have hr : 0 < r := div_pos (Real.log_pos ((one_lt_div hp0).mpr (by linarith))) two_pos
  have hexp2r : Real.exp (2 * r) = (1 - p) / p := by
    dsimp [r]; rw [show 2 * (Real.log ((1 - p) / p) / 2) = Real.log ((1 - p) / p) by ring,
      Real.exp_log (div_pos hp1 hp0)]
  have hcosh_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hp_eq : p = Real.exp (-r) / (2 * Real.cosh r) := by
    rw [Real.cosh_eq]; have h2 : Real.exp r + Real.exp (-r) ≠ 0 := by positivity
    have hsum : Real.exp (-r) * (Real.exp (2 * r) + 1) = Real.exp r + Real.exp (-r) := by
      rw [mul_add, ← Real.exp_add, mul_one]; congr 2; ring
    field_simp [h2]; rw [← hsum, hexp2r]; field_simp [hp0.ne']; ring
  have h1p_eq : 1 - p = Real.exp r / (2 * Real.cosh r) := by
    have h : p * Real.exp (2 * r) = 1 - p := by rw [hexp2r, mul_div_cancel₀ _ hp0.ne']
    rw [← h, hp_eq, div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  have htanh_eq : Real.tanh r = 1 - 2 * p := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, hp_eq, Real.cosh_eq]
    have h2 : Real.exp r + Real.exp (-r) ≠ 0 := by positivity
    field_simp [h2]; ring
  have hks_eq : kearnsSaulRatio p = 2 * r / Real.tanh r := by
    rw [kearnsSaulRatio_of_ne_one_half hp_half.ne, ← htanh_eq]; dsimp [r]; ring
  let x : ℝ := t / 2 - r
  have ht_eq : t = 2 * (r + x) := by dsimp [x]; ring
  have hlhs_eq : p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) =
      Real.exp ((r + x) * Real.tanh r) * (Real.cosh x / Real.cosh r) := by
    have hfac : p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) =
        Real.exp (-t * p) * ((1 - p) + p * Real.exp t) := by
      rw [mul_add, mul_comm (Real.exp (-t * p)) (1 - p), ← mul_assoc,
        mul_comm (Real.exp (-t * p)) p, mul_assoc, ← Real.exp_add,
        show -t * p + t = t * (1 - p) by ring, add_comm]
    have hinner : (1 - p) + p * Real.exp t = Real.exp (r + x) * (Real.cosh x / Real.cosh r) := by
      rw [h1p_eq, hp_eq, ht_eq, Real.cosh_eq x]
      have hexp1 : Real.exp (-r) * Real.exp (2 * (r + x)) = Real.exp (r + 2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp r + Real.exp (r + 2 * x) =
          Real.exp (r + x) * (Real.exp (-x) + Real.exp x) := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
      field_simp [hcosh_pos.ne']; linarith
    have htp : -t * p = -(r + x) + (r + x) * Real.tanh r := by rw [ht_eq, htanh_eq]; ring
    rw [hfac, hinner, htp, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrhs_eq : t ^ 2 / (4 * kearnsSaulRatio p) =
      (r + x) * Real.tanh r + (Real.tanh r / (2 * r)) * (x ^ 2 - r ^ 2) := by
    have htanh_ne : Real.tanh r ≠ 0 := by rw [htanh_eq]; linarith
    rw [ht_eq, hks_eq]; field_simp [hr.ne', htanh_ne]; ring
  have hbound := log_cosh_sub_le_tanh_div_mul_sq_sub hr x
  rw [← Real.log_div (Real.cosh_pos x).ne' hcosh_pos.ne'] at hbound
  have hexp_bound :
      Real.cosh x / Real.cosh r ≤ Real.exp ((Real.tanh r / (2 * r)) * (x ^ 2 - r ^ 2)) := by
    rw [← Real.exp_log (div_pos (Real.cosh_pos x) hcosh_pos)]; exact Real.exp_le_exp.mpr hbound
  rw [hlhs_eq, hrhs_eq, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le

/-- **Kearns–Saul inequality**: for every `p ∈ (0, 1)` and `t : ℝ`, the centered Bernoulli
moment-generating function satisfies
`p * exp (t * (1 - p)) + (1 - p) * exp (-t * p) ≤ exp (t ^ 2 / (4 * kearnsSaulRatio p))`. -/
theorem bernoulli_centered_mgf_le_exp_div_kearnsSaulRatio {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤
      Real.exp (t ^ 2 / (4 * kearnsSaulRatio p)) := by
  rcases lt_trichotomy p (1 / 2) with hlt | rfl | hgt
  · exact bernoulli_centered_mgf_le_of_lt_half hp.1 hlt t
  · rw [kearnsSaulRatio_one_half]
    have hlhs : (1 / 2 : ℝ) * Real.exp (t * (1 - 1 / 2)) + (1 - 1 / 2) * Real.exp (-t * (1 / 2)) =
        Real.cosh (t / 2) := by rw [Real.cosh_eq]; norm_num [div_eq_mul_inv]; ring_nf
    rw [hlhs, show t ^ 2 / (4 * (2 : ℝ)) = (t / 2) ^ 2 / 2 by ring]
    exact Real.cosh_le_exp_half_sq (t / 2)
  · have hsym := bernoulli_centered_mgf_le_of_lt_half (p := 1 - p)
      (sub_pos.mpr hp.2) (by linarith) (-t)
    rw [kearnsSaulRatio_one_sub] at hsym
    convert hsym using 1
    · rw [sub_sub_cancel, neg_mul, neg_neg]; ring
    · congr 1; ring

/-- Asymmetric log-odds form of the Kearns–Saul inequality for `p ∈ (0, 1)` with `p ≠ 1 / 2` and
`t : ℝ`. -/
theorem bernoulli_centered_mgf_le_exp_mul_log_div {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hp_ne : p ≠ 1 / 2) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤
      Real.exp ((1 - 2 * p) / (4 * Real.log ((1 - p) / p)) * t ^ 2) := by
  have h := bernoulli_centered_mgf_le_exp_div_kearnsSaulRatio hp t
  rw [kearnsSaulRatio_of_ne_one_half hp_ne] at h
  refine h.trans_eq ?_; congr 1; rw [mul_div_assoc', div_div_eq_mul_div]; ring

/-- Simplex sub-Gaussian scaling constant
`simplexSigma d = √((d ^ 2 - 1) / (2 * d * log d))` for dimension `d`. -/
noncomputable def simplexSigma (d : ℕ) : ℝ :=
  √(((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) * Real.log (d : ℝ)))

theorem simplexSigma_def (d : ℕ) :
    simplexSigma d = √(((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) * Real.log (d : ℝ))) := by rfl

/-- For `d ≥ 2`, `simplexSigma d` is strictly positive. -/
theorem simplexSigma_pos {d : ℕ} (hd : 2 ≤ d) : 0 < simplexSigma d := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnum : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  rw [simplexSigma_def]; exact Real.sqrt_pos.mpr (div_pos hnum (by positivity))

/-- For `d ≥ 2`, `simplexSigma d ^ 2 = (d ^ 2 - 1) / (2 * d * log d)`. -/
theorem simplexSigma_sq {d : ℕ} (hd : 2 ≤ d) :
    simplexSigma d ^ 2 = ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) * Real.log (d : ℝ)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnum : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  rw [simplexSigma_def]; exact Real.sq_sqrt (div_pos hnum (by positivity)).le

/-- Explicit closed form `simplexSigma 2 = √(3 / (4 * log 2))` in dimension `2`. -/
theorem simplexSigma_two : simplexSigma 2 = √(3 / (4 * Real.log 2)) := by
  rw [simplexSigma_def]; norm_num

/-- Kearns–Saul upper bound on the extremal two-point moment-generating function for `d ≥ 2` and
`s : ℝ`. -/
theorem simplexTwoPoint_mgf_abs_le_exp {d : ℕ} (hd : 2 ≤ d) (s : ℝ) :
    (1 / ((d : ℝ) + 1)) * Real.exp (|s| * √(d : ℝ)) +
      ((d : ℝ) / ((d : ℝ) + 1)) * Real.exp (-|s| / √(d : ℝ)) ≤
      Real.exp (simplexSigma d ^ 2 * s ^ 2 / 2) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
  have hsqd_ne : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hlog_ne : Real.log (d : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  let p : ℝ := 1 / ((d : ℝ) + 1)
  have hp_mem : p ∈ Set.Ioo 0 1 := ⟨div_pos one_pos hd1_pos, (div_lt_one hd1_pos).mpr (by linarith)⟩
  have hp_ne : p ≠ 1 / 2 := by dsimp [p]; intro h; field_simp [hd1_pos.ne'] at h; linarith
  let t : ℝ := |s| * (((d : ℝ) + 1) / √(d : ℝ))
  have hks := bernoulli_centered_mgf_le_exp_mul_log_div hp_mem hp_ne t
  have h1p : 1 - p = (d : ℝ) / ((d : ℝ) + 1) := by dsimp [p]; field_simp [hd1_pos.ne']; ring
  have harg1 : t * (1 - p) = |s| * √(d : ℝ) := by
    dsimp [t]; rw [h1p]
    calc
      |s| * (((d : ℝ) + 1) / √(d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1))
        = |s| * ((d : ℝ) / √(d : ℝ)) := by field_simp [hd1_pos.ne', hsqd_ne]
      _ = |s| * √(d : ℝ) := by congr 1; rw [div_eq_iff hsqd_ne, ← sq, Real.sq_sqrt hd_pos.le]
  have harg2 : -t * p = -|s| / √(d : ℝ) := by dsimp [t, p]; field_simp [hd1_pos.ne', hsqd_ne]
  have hodds : (1 - p) / p = (d : ℝ) := by rw [h1p]; dsimp [p]; field_simp [hd1_pos.ne']
  have hexp_rhs :
      (1 - 2 * p) / (4 * Real.log ((1 - p) / p)) * t ^ 2 = simplexSigma d ^ 2 * s ^ 2 / 2 := by
    rw [hodds, simplexSigma_sq hd]; dsimp [t, p]
    rw [mul_pow, sq_abs, div_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hd1_pos.ne', hd_pos.ne', hlog_ne]; ring
  rwa [harg1, harg2, hexp_rhs, h1p] at hks

/-- Uniform probability measure
`ENNReal.ofReal ((d + 1)⁻¹) • ∑ i : Fin (d + 1), Measure.dirac ((simplexSigma d)⁻¹ • u i)`
supported on the rescaled vertices of `u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexUniformLaw {d : ℕ}
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (((d : ℝ) + 1)⁻¹) • ∑ i : Fin (d + 1), Measure.dirac ((simplexSigma d)⁻¹ • u i)

theorem simplexUniformLaw_def {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexUniformLaw u = ENNReal.ofReal (((d : ℝ) + 1)⁻¹) •
      ∑ i : Fin (d + 1), Measure.dirac ((simplexSigma d)⁻¹ • u i) := by rfl

@[simp, grind =]
theorem simplexUniformLaw_apply {d : ℕ} (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    simplexUniformLaw u s = ENNReal.ofReal (((d : ℝ) + 1)⁻¹) *
      ∑ i : Fin (d + 1), s.indicator 1 ((simplexSigma d)⁻¹ • u i) := by
  simp [simplexUniformLaw_def, Measure.dirac_apply' _ hs]

/-- For every `u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, `simplexUniformLaw u` is a probability
measure. -/
instance isProbabilityMeasure_simplexUniformLaw {d : ℕ}
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (simplexUniformLaw u) := by
  refine ⟨?_⟩; have hd1 : 0 < (d : ℝ) + 1 := by positivity
  rw [simplexUniformLaw_apply u MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hcast : ((d + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
  rw [hcast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd1.le), inv_mul_cancel₀ hd1.ne',
    ENNReal.ofReal_one]

/-- Every function into a normed additive commutative group is Bochner integrable under
`simplexUniformLaw u`. -/
theorem integrable_simplexUniformLaw {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F) :
    Integrable f (simplexUniformLaw u) := by
  rw [simplexUniformLaw_def]
  exact (integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top

/-- Explicit finite-average formula for the Bochner integral into a Banach space against
`simplexUniformLaw u`. -/
theorem integral_simplexUniformLaw {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, f x ∂simplexUniformLaw u =
      ((d : ℝ) + 1)⁻¹ • ∑ i : Fin (d + 1), f ((simplexSigma d)⁻¹ • u i) := by
  have hd1 : 0 ≤ ((d : ℝ) + 1)⁻¹ := by positivity
  rw [simplexUniformLaw_def, integral_smul_measure,
    integral_finsetSum_measure fun _ _ ↦ integrable_dirac (by simp), ENNReal.toReal_ofReal hd1]
  simp_rw [integral_dirac]

/-- Equivariance of `simplexUniformLaw` under linear isometric equivalences. -/
theorem simplexUniformLaw_map_linearIsometryEquiv {d : ℕ}
    (u : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (simplexUniformLaw u).map U = simplexUniformLaw (fun i ↦ U (u i)) := by
  have hUm : Measurable U := U.continuous.measurable
  ext s hs
  rw [Measure.map_apply hUm hs, simplexUniformLaw_apply u (hUm hs), simplexUniformLaw_apply _ hs]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : (simplexSigma d)⁻¹ • u i ∈ U ⁻¹' s ↔ (simplexSigma d)⁻¹ • U (u i) ∈ s := by simp
  by_cases hx : (simplexSigma d)⁻¹ • U (u i) ∈ s
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]; rfl
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

/-- For `d ≥ 2` and any regular simplex frame `u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, the
uniform rescaled vertex measure `simplexUniformLaw u` is `1`-sub-Gaussian in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isSubgaussianVec_one_simplexUniformLaw {d : ℕ} (hd : 2 ≤ d)
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hu : IsRegularSimplexFrame u) :
    IsSubgaussianVec id 1 (simplexUniformLaw u) := by
  rw [isSubgaussianVec_one_iff_forall_mem_sphere]; intro v hv
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hσ : 0 < simplexSigma d := simplexSigma_pos hd
  have hd1 : 0 < (d : ℝ) + 1 := by positivity
  let y : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun i ↦ inner ℝ (u i) v
  have hy_mem : y ∈ sphereZeroSumSet (d + 1) := by
    rw [mem_sphereZeroSumSet_iff]
    refine ⟨by dsimp [y]; rw [← sum_inner, hu.sum_eq_zero, inner_zero_left], ?_⟩
    rw [← real_inner_self_eq_norm_sq, real_inner_euclidean_eq_sum]
    have hsq : ∑ i : Fin (d + 1), y i * y i = ∑ i : Fin (d + 1), inner ℝ (u i) v ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (inner ℝ (u i) v)).symm
    rw [hsq, hu.sum_inner_sq v, hv_norm]; push_cast; ring
  refine ⟨fun t ↦ integrable_simplexUniformLaw u _, fun t ↦ ?_⟩
  rw [mgf, integral_simplexUniformLaw]; simp only [id_eq, smul_eq_mul, NNReal.coe_one, one_mul]
  let s : ℝ := t / simplexSigma d
  have hmean_eq :
      ((d : ℝ) + 1)⁻¹ * ∑ i : Fin (d + 1), Real.exp (t * inner ℝ v ((simplexSigma d)⁻¹ • u i)) =
        (1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), Real.exp (s * y i) := by
    rw [one_div]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [real_inner_smul_right, real_inner_comm (u i) v]; dsimp [s, y]; ring
  rw [hmean_eq]
  have hstep1 := exp_mean_le_abs_of_mem_sphereZeroSumSet (n := d + 1) (by omega) s hy_mem
  have hcast_sub : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
  have hcast_weight : 1 - 1 / ((d + 1 : ℕ) : ℝ) = (d : ℝ) / ((d : ℝ) + 1) := by
    push_cast; field_simp [hd1.ne']; ring
  have hcast_inv : 1 / ((d + 1 : ℕ) : ℝ) = 1 / ((d : ℝ) + 1) := by push_cast; rfl
  rw [hcast_sub, hcast_weight, hcast_inv] at hstep1
  have hσ_cancel : simplexSigma d ^ 2 * s ^ 2 / 2 = t ^ 2 / 2 := by dsimp [s]; field_simp [hσ.ne']
  exact (hstep1.trans (simplexTwoPoint_mgf_abs_le_exp hd s)).trans_eq (by rw [hσ_cancel])

/-- Random-variable transfer: if `X : Ω → EuclideanSpace ℝ (Fin d)` has law `simplexUniformLaw u`
under `P` for `d ≥ 2` and a regular simplex frame `u`, then `IsSubgaussianVec X 1 P`. -/
theorem isSubgaussianVec_one_of_hasLaw_simplexUniformLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 2 ≤ d)
    {u : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hu : IsRegularSimplexFrame u)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X (simplexUniformLaw u) P) :
    IsSubgaussianVec X 1 P := by
  rw [isSubgaussianVec_iff]; intro v
  have hid := (isSubgaussianVec_one_simplexUniformLaw hd hu).hasSubgaussianMGF_inner v
  rw [← hX.map_eq] at hid
  have hv_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v z) (P.map X) :=
    (continuous_const.inner continuous_id).measurable.aemeasurable
  have hmap : (P.map X).map (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v z) =
      P.map ((fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v z) ∘ X) :=
    AEMeasurable.map_map_of_aemeasurable hv_meas hX.aemeasurable
  have hcomp := (HasSubgaussianMGF.id_map_iff hv_meas).mpr hid
  rw [hmap] at hcomp
  exact (HasSubgaussianMGF.id_map_iff (hv_meas.comp_aemeasurable hX.aemeasurable)).mp hcomp

end KearnsSaulAndSimplexLaw

end Papers.arxiv_2604_26819
