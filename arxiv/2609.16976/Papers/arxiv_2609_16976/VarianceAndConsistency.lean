module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16976.FiniteSample

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.LogSobolev.Hypercontractivity
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Drift Estimator Variance Bounds, Sharp Order, and Strong Consistency

Non-asymptotic Kantorovich-type upper bounds on `Var(θ̂)`, two-sided sharp asymptotic order
`Var(θ̂) ≍ (N h)^{2 H_max - 2}`, Nelson Gaussian hypercontractivity for first-chaos and diagonal
second-chaos functionals, and almost-sure strong consistency of both `θ̂^{(N)}` and `α̂_N²`
(`arXiv:2609.16976`).

## Main declarations

* `Papers.arxiv_2609_16976.kantorovich_quadForm_pos`,
  `Papers.arxiv_2609_16976.kantorovich_sq_dotProduct_le`,
  `Papers.arxiv_2609_16976.kantorovich_inv_quadForm_le`: Kantorovich inverse quadratic form
  bound (Lemma 4.1).
* `Papers.arxiv_2609_16976.thetaVariance_le_sharp`, `Papers.arxiv_2609_16976.thetaVariance_le`,
  `Papers.arxiv_2609_16976.thetaVariance_le_obsTime`,
  `Papers.arxiv_2609_16976.thetaVariance_le_maxHurst`,
  `Papers.arxiv_2609_16976.tendsto_thetaVariance_zero`,
  `Papers.arxiv_2609_16976.tendsto_l2_thetaHat`: non-asymptotic variance bounds and `L²`
  consistency (Proposition 4.3, Remark 4.5).
* `Papers.arxiv_2609_16976.exists_lower_bound_thetaVariance`,
  `Papers.arxiv_2609_16976.exists_two_sided_order_thetaVariance`: non-asymptotic matching lower
  bound and two-sided order `(N h)^{2 H_max - 2}` for all `H_r ∈ (0, 1)` (Remark 4.4).
* `Papers.arxiv_2609_16976.hypercontractivity_gaussian_firstChaos`,
  `Papers.arxiv_2609_16976.hypercontractivity_diag_quad_stdGaussian`: Nelson hypercontractivity
  bounds for Wiener chaos of orders `1` and `2` (Eq. (4.5)).
* `Papers.arxiv_2609_16976.ae_tendsto_thetaHat`,
  `Papers.arxiv_2609_16976.ae_tendsto_alphaSqHat`: almost-sure strong consistency of `θ̂^{(N)}`
  and `α̂_N²` (Theorem 4.6, Theorem 4.7).

## Source correspondence

* Lemma 4.1 & Remark 4.2 (`manuscript.tex:807-831`):
  `kantorovich_inv_quadForm_le`.
* Proposition 4.3 & Remark 4.5 (`manuscript.tex:833-893, 923-932`):
  `thetaVariance_le_sharp`, `thetaVariance_le`, `thetaVariance_le_maxHurst`, `tendsto_l2_thetaHat`.
* Remark 4.4 (`manuscript.tex:895-921`): `exists_lower_bound_thetaVariance`,
  `exists_two_sided_order_thetaVariance`.
* Theorem 4.6 & Theorem 4.7 (`manuscript.tex:934-1009`):
  `ae_tendsto_thetaHat`, `ae_tendsto_alphaSqHat`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal FourierTransform MatrixOrder NNReal Real RealInnerProductSpace SchwartzMap
open scoped Topology

namespace Papers.arxiv_2609_16976

section KantorovichAndVarianceBounds

/-- Positivity `0 < xᵀ A x` for positive definite `A` and nonzero `x`. -/
theorem kantorovich_quadForm_pos {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.dotProduct_mulVec_pos hx

/-- Cleared-denominator Kantorovich inequality `(xᵀ x)² ≤ (xᵀ A x)(xᵀ A⁻¹ x)` for positive
definite `A` (Lemma 4.1). -/
theorem kantorovich_sq_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x : n → ℝ) :
    (x ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x)) := by
  set S : Matrix n n ℝ := CFC.sqrt A
  set Sinv : Matrix n n ℝ := (CFC.sqrt A)⁻¹
  let y₁ : EuclideanSpace ℝ n := WithLp.toLp 2 (S *ᵥ x)
  let y₂ : EuclideanSpace ℝ n := WithLp.toLp 2 (Sinv *ᵥ x)
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.posDef_cfc_sqrt.isHermitian.eq]
  have hS_mul : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSinv_symm : Sinvᵀ = Sinv := hA.inv_cfc_sqrt_transpose
  have hSinv_mul : Sinv * Sinv = A⁻¹ := by
    simpa [Sinv, hSinv_symm] using hA.inv_cfc_sqrt_mul_transpose
  have hinner : ⟪y₁, y₂⟫ = x ⬝ᵥ x := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, y₁, y₂]
    change (Sinv *ᵥ x) ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ x
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSinv_symm,
      Matrix.mulVec_mulVec, hA.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.one_mulVec, dotProduct_comm]
  have hy₁_sq : ‖y₁‖ ^ 2 = x ⬝ᵥ (A *ᵥ x) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, y₁]
    change (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (A *ᵥ x)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm,
      Matrix.mulVec_mulVec, hS_mul, dotProduct_comm]
  have hy₂_sq : ‖y₂‖ ^ 2 = x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, y₂]
    change (Sinv *ᵥ x) ⬝ᵥ (Sinv *ᵥ x) = x ⬝ᵥ (A⁻¹ *ᵥ x)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSinv_symm,
      Matrix.mulVec_mulVec, hSinv_mul, dotProduct_comm]
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hcs : x ⬝ᵥ x ≤ ‖y₁‖ * ‖y₂‖ := by rw [← hinner]; exact real_inner_le_norm y₁ y₂
  simpa [mul_pow, hy₁_sq, hy₂_sq] using pow_le_pow_left₀ hxx_nn hcs 2

/-- **Lemma 4.1 (Eq. (4.1))**: for symmetric positive definite `A` and `x ≠ 0`,
`‖x‖⁴ / (xᵀ A x) ≤ xᵀ A⁻¹ x`. -/
theorem kantorovich_inv_quadForm_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    (x ⬝ᵥ x) ^ 2 / (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) :=
  (div_le_iff₀ (kantorovich_quadForm_pos hA hx)).mpr
    ((kantorovich_sq_dotProduct_le hA x).trans_eq (mul_comm _ _))

private lemma sum_fin_nat_add_one (N : ℕ) :
    (∑ j : Fin N, ((j.1 : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private lemma sum_fin_nat_add_one_sq (N : ℕ) :
    (∑ i : Fin N, ((i.1 : ℝ) + 1) ^ 2) =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

/-- **Proposition 4.3 (Eq. (4.2))**: sharp non-asymptotic upper bound on
`Var(θ̂^{(N)})` for arbitrary `H_r ∈ (0, 1)`. -/
theorem thetaVariance_le_sharp {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    thetaVariance h H N α ≤
      (α ^ 2 / ((obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2)) *
        (∑ j : Fin N, obsTime h (j.1 + 1)) *
        (∑ r : Fin m, ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1)) := by
  have hΓ : (mmfbmCovMatrix h H N).PosDef := posDef_mmfbmCovMatrix hh hm hH N
  have hT_ne : obsTimeVec h N ≠ 0 := obsTimeVec_ne_zero hh.ne' hN
  have hTT_pos : 0 < obsTimeVec h N ⬝ᵥ obsTimeVec h N := by
    let i₀ : Fin N := ⟨0, hN⟩
    have h0 : 0 < obsTimeVec h N i₀ * obsTimeVec h N i₀ := by
      simp only [i₀, obsTimeVec_apply, Nat.cast_zero, zero_add, one_mul]; positivity
    exact h0.trans_le (Finset.single_le_sum (f := fun i : Fin N ↦
      obsTimeVec h N i * obsTimeVec h N i) (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀))
  have hden_pos : 0 < (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2 /
      (obsTimeVec h N ⬝ᵥ (mmfbmCovMatrix h H N *ᵥ obsTimeVec h N)) :=
    div_pos (sq_pos_of_pos hTT_pos) (kantorovich_quadForm_pos hΓ hT_ne)
  have hinv_le : (infoScalar h H N)⁻¹ ≤
      (obsTimeVec h N ⬝ᵥ (mmfbmCovMatrix h H N *ᵥ obsTimeVec h N)) /
        ((obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2) := by
    rw [infoScalar_def]
    simpa [one_div_div] using
      one_div_le_one_div_of_le hden_pos (kantorovich_inv_quadForm_le hΓ hT_ne)
  have hquad_le : obsTimeVec h N ⬝ᵥ (mmfbmCovMatrix h H N *ᵥ obsTimeVec h N) ≤
      (∑ j : Fin N, obsTime h (j.1 + 1)) *
        (∑ r : Fin m, ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1)) := by
    rw [mmfbmCovMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hterm_le (i j : Fin N) :
        obsTime h (i.1 + 1) * obsTime h (j.1 + 1) * singleFbmCovMatrix h (H r) N i j ≤
          (1 / 2 : ℝ) * (obsTime h (i.1 + 1) ^ (2 * H r + 1) * obsTime h (j.1 + 1) +
            obsTime h (i.1 + 1) * obsTime h (j.1 + 1) ^ (2 * H r + 1)) := by
      have hti : 0 < obsTime h (i.1 + 1) := by rw [obsTime_apply]; positivity
      have htj : 0 < obsTime h (j.1 + 1) := by rw [obsTime_apply]; positivity
      rw [singleFbmCovMatrix_apply]
      have h1 : (1 / 2 : ℝ) * (obsTime h (i.1 + 1) ^ (2 * H r) +
          obsTime h (j.1 + 1) ^ (2 * H r) -
          |obsTime h (j.1 + 1) - obsTime h (i.1 + 1)| ^ (2 * H r)) ≤
          (1 / 2 : ℝ) * (obsTime h (i.1 + 1) ^ (2 * H r) + obsTime h (j.1 + 1) ^ (2 * H r)) := by
        have hnn := Real.rpow_nonneg
          (abs_nonneg (obsTime h (j.1 + 1) - obsTime h (i.1 + 1))) (2 * H r)
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hti.le htj.le)
      have hri : obsTime h (i.1 + 1) * obsTime h (i.1 + 1) ^ (2 * H r) =
          obsTime h (i.1 + 1) ^ (2 * H r + 1) := by rw [Real.rpow_add_one hti.ne', mul_comm]
      have hrj : obsTime h (j.1 + 1) * obsTime h (j.1 + 1) ^ (2 * H r) =
          obsTime h (j.1 + 1) ^ (2 * H r + 1) := by rw [Real.rpow_add_one htj.ne', mul_comm]
      linarith [show obsTime h (i.1 + 1) * obsTime h (j.1 + 1) *
          ((1 / 2 : ℝ) * (obsTime h (i.1 + 1) ^ (2 * H r) + obsTime h (j.1 + 1) ^ (2 * H r))) =
          (1 / 2 : ℝ) * (obsTime h (i.1 + 1) ^ (2 * H r + 1) * obsTime h (j.1 + 1) +
            obsTime h (i.1 + 1) * obsTime h (j.1 + 1) ^ (2 * H r + 1)) by rw [← hri, ← hrj]; ring]
    have hdot : obsTimeVec h N ⬝ᵥ (singleFbmCovMatrix h (H r) N *ᵥ obsTimeVec h N) =
        ∑ i : Fin N, ∑ j : Fin N,
          obsTime h (i.1 + 1) * obsTime h (j.1 + 1) * singleFbmCovMatrix h (H r) N i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, obsTimeVec_apply, obsTime_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [hdot]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [thetaVariance_def, div_eq_mul_inv]
  have h1 := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg α)
  have h2 := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ α ^ 2 /
    (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2)
  linarith [show α ^ 2 * ((obsTimeVec h N ⬝ᵥ (mmfbmCovMatrix h H N *ᵥ obsTimeVec h N)) /
      (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2) =
      (α ^ 2 / (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2) *
        (obsTimeVec h N ⬝ᵥ (mmfbmCovMatrix h H N *ᵥ obsTimeVec h N)) by ring,
    show (α ^ 2 / (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2) * ((∑ j : Fin N, obsTime h (j.1 + 1)) *
      ∑ r : Fin m, ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1)) =
      α ^ 2 / (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2 * (∑ j : Fin N, obsTime h (j.1 + 1)) *
        ∑ r : Fin m, ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1) by ring]

/-- **Proposition 4.3 (Eq. (4.3))**: window-length non-asymptotic upper bound
`Var(θ̂^{(N)}) ≤ (9/2) α² ∑_r (N h)^{2 H_r - 2}` for all `H_r ∈ (0, 1)`. -/
theorem thetaVariance_le {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    thetaVariance h H N α ≤ (9 / 2 : ℝ) * α ^ 2 * ∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_t : (∑ j : Fin N, obsTime h (j.1 + 1)) = h * N * (N + 1) / 2 := by
    simp only [obsTime_apply]; push_cast; rw [← Finset.sum_mul, sum_fin_nat_add_one]; ring
  have hnorm_sq : obsTimeVec h N ⬝ᵥ obsTimeVec h N = h ^ 2 * N * (N + 1) * (2 * N + 1) / 6 := by
    have hterm (i : Fin N) : obsTimeVec h N i * obsTimeVec h N i =
        (((i.1 : ℝ) + 1) ^ 2) * h ^ 2 := by simp only [obsTimeVec_apply]; ring
    rw [dotProduct]
    simp_rw [hterm, ← Finset.sum_mul, sum_fin_nat_add_one_sq]; ring
  have hpref : (∑ j : Fin N, obsTime h (j.1 + 1)) /
      ((obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2) ≤ 9 / (2 * h ^ 3 * (N : ℝ) ^ 4) := by
    rw [hsum_t, hnorm_sq]
    have h1 : (h * N * (N + 1) / 2) / ((h ^ 2 * N * (N + 1) * (2 * N + 1) / 6) ^ 2) =
        18 / (h ^ 3 * N * (N + 1) * (2 * N + 1) ^ 2) := by
      field_simp [hh.ne', hNpos.ne', (by positivity : (N : ℝ) + 1 ≠ 0),
        (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
      ring
    have hden : 4 * h ^ 3 * (N : ℝ) ^ 4 ≤ h ^ 3 * N * (N + 1) * (2 * N + 1) ^ 2 := by
      calc 4 * h ^ 3 * (N : ℝ) ^ 4 = (h ^ 3 * N) * N * (4 * N ^ 2) := by ring
        _ ≤ (h ^ 3 * N) * (N + 1) * (2 * N + 1) ^ 2 := by
            gcongr; · linarith
            · nlinarith
    rw [h1]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans_eq (by ring)
  have hr_sum (r : Fin m) : (∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1)) ≤
      h ^ (2 * H r + 1) * (N : ℝ) ^ (2 * H r + 2) := by
    have hH0 : 0 < H r := (isValidHurstVector_iff.mp hH r).1
    have hle_i (i : Fin N) :
        obsTime h (i.1 + 1) ^ (2 * H r + 1) ≤ ((N : ℝ) * h) ^ (2 * H r + 1) := by
      rw [obsTime_apply]
      have hiN : ((i.1 + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt i.2
      exact Real.rpow_le_rpow (by positivity) hiN (by positivity)
    calc ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1)
        ≤ ∑ _i : Fin N, ((N : ℝ) * h) ^ (2 * H r + 1) := Finset.sum_le_sum fun i _ ↦ hle_i i
      _ = (N : ℝ) * ((N : ℝ) * h) ^ (2 * H r + 1) := by simp
      _ = h ^ (2 * H r + 1) * ((N : ℝ) * (N : ℝ) ^ (2 * H r + 1)) := by
          rw [Real.mul_rpow hNpos.le hh.le]; ring
      _ = h ^ (2 * H r + 1) * (N : ℝ) ^ (2 * H r + 2) := by
          have hpow : (N : ℝ) ^ (2 * H r + 2) = (N : ℝ) * (N : ℝ) ^ (2 * H r + 1) := by
            rw [show 2 * H r + 2 = (2 * H r + 1) + 1 by ring, Real.rpow_add_one hNpos.ne', mul_comm]
          rw [hpow]
  have hcombine : (9 / (2 * h ^ 3 * (N : ℝ) ^ 4)) *
      (∑ r : Fin m, h ^ (2 * H r + 1) * (N : ℝ) ^ (2 * H r + 2)) =
      (9 / 2 : ℝ) * ∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hh_eq : h ^ (2 * H r + 1) / h ^ 3 = h ^ (2 * H r - 2) := by
      rw [← Real.rpow_natCast h 3, ← Real.rpow_sub hh]; congr 1; push_cast; ring
    have hN_eq : (N : ℝ) ^ (2 * H r + 2) / (N : ℝ) ^ 4 = (N : ℝ) ^ (2 * H r - 2) := by
      rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_sub hNpos]; congr 1; push_cast; ring
    rw [Real.mul_rpow hNpos.le hh.le, ← hh_eq, ← hN_eq]; ring
  have hsum_nn : 0 ≤ ∑ r : Fin m, ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1) :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
      (by rw [obsTime_apply]; positivity) _
  have hmul := mul_le_mul hpref (Finset.sum_le_sum fun r _ ↦ hr_sum r) hsum_nn (by positivity)
  rw [hcombine] at hmul
  exact (thetaVariance_le_sharp hh hm hH hN α).trans ((by
    calc α ^ 2 / (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2 * (∑ j : Fin N, obsTime h (j.1 + 1)) *
          ∑ r : Fin m, ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1)
        = α ^ 2 * ((∑ j : Fin N, obsTime h (j.1 + 1)) / (obsTimeVec h N ⬝ᵥ obsTimeVec h N) ^ 2 *
            ∑ r : Fin m, ∑ i : Fin N, obsTime h (i.1 + 1) ^ (2 * H r + 1)) := by ring
      _ ≤ α ^ 2 * ((9 / 2 : ℝ) * ∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2)) :=
          mul_le_mul_of_nonneg_left hmul (sq_nonneg α)
      _ = (9 / 2 : ℝ) * α ^ 2 * ∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2) := by ring))

/-- **Remark 4.5**: `thetaVariance_le` written directly in terms of the observation window
length `t_N = obsTime h N = N * h`. -/
theorem thetaVariance_le_obsTime {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    thetaVariance h H N α ≤ (9 / 2 : ℝ) * α ^ 2 * ∑ r : Fin m, obsTime h N ^ (2 * H r - 2) := by
  simpa only [obsTime_apply] using thetaVariance_le hh hm hH hN α

/-- Simplified non-asymptotic variance bound when `1 ≤ N * h`:
`Var(θ̂^{(N)}) ≤ (9/2) m α² (N h)^{2 H_max - 2}` (Proposition 4.3). -/
theorem thetaVariance_le_maxHurst {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (hNh : 1 ≤ (N : ℝ) * h) (α : ℝ) :
    thetaVariance h H N α ≤
      (9 / 2 : ℝ) * m * α ^ 2 * ((N : ℝ) * h) ^ (2 * maxHurst H - 2) := by
  have hsum : (∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2)) ≤
      (m : ℝ) * ((N : ℝ) * h) ^ (2 * maxHurst H - 2) := by
    calc (∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2))
        ≤ ∑ _r : Fin m, ((N : ℝ) * h) ^ (2 * maxHurst H - 2) :=
          Finset.sum_le_sum fun r _ ↦ Real.rpow_le_rpow_of_exponent_le hNh
            (by linarith [le_maxHurst hm H r])
      _ = (m : ℝ) * ((N : ℝ) * h) ^ (2 * maxHurst H - 2) := by simp
  calc thetaVariance h H N α
      ≤ (9 / 2 : ℝ) * α ^ 2 * ∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2) :=
        thetaVariance_le hh hm hH hN α
    _ ≤ (9 / 2 : ℝ) * α ^ 2 * ((m : ℝ) * ((N : ℝ) * h) ^ (2 * maxHurst H - 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (9 / 2 : ℝ) * m * α ^ 2 * ((N : ℝ) * h) ^ (2 * maxHurst H - 2) := by ring

/-- Asymptotic variance vanishing `v_N → 0` as `N → ∞` (Proposition 4.3). -/
theorem tendsto_thetaVariance_zero {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (α : ℝ) :
    Tendsto (fun N : ℕ ↦ thetaVariance h H N α) atTop (𝓝 0) := by
  have hNh : Tendsto (fun N : ℕ ↦ (N : ℝ) * h) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hh
  have hr (r : Fin m) : Tendsto (fun N : ℕ ↦ ((N : ℝ) * h) ^ (2 * H r - 2)) atTop (𝓝 0) := by
    have hexp : 0 < -(2 * H r - 2) := by linarith [(isValidHurstVector_iff.mp hH r).2]
    simpa only [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hexp).comp hNh
  have hup : Tendsto (fun N : ℕ ↦
      (9 / 2 : ℝ) * α ^ 2 * ∑ r : Fin m, ((N : ℝ) * h) ^ (2 * H r - 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun r _ ↦ hr r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [thetaVariance_def]; exact div_nonneg (sq_nonneg α) (infoScalar_pos hh hm hH hN).le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact thetaVariance_le hh hm hH hN α

private noncomputable def canonGaussianVec {Ω : Type*} {h : ℝ} {m : ℕ}
    (H : Fin m → ℝ) (B : Fin m → ℝ≥0 → Ω → ℝ) (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin N) :=
  whitenMap h H N (gridSampleLp h N (mmfbmProcess B) ω)

private lemma hasLaw_canonGaussianVec {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    HasLaw (canonGaussianVec H B (h := h) N) (stdGaussian (EuclideanSpace ℝ (Fin N))) P := by
  have hU_raw : gridSampleLp h N (mmfbmProcess B) =
      gridSampleLp h N (driftedMmfbmProcess 0 1 B) := by
    ext ω i; simp [gridSampleLp_apply, driftedMmfbmProcess_apply]
  have hU : HasLaw (gridSampleLp h N (mmfbmProcess B)) (modelLaw h H N 0 1) P := by
    rw [hU_raw]; exact hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N 0 1
  exact (hasLaw_whitenMap_stdGaussian_of_zero hh hm hH N).comp hU

private lemma thetaHat_sub_eq_canon {Ω : Type*} {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (θ α : ℝ) (ω : Ω) :
    thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ =
      (α / Real.sqrt (infoScalar h H N)) *
        ⟪canonUnitVec h H N, canonGaussianVec H B (h := h) N ω⟫ := by
  have hzu : gridSampleLp h N (driftedMmfbmProcess θ α B) ω - θ • obsTimeLp h N =
      α • gridSampleLp h N (mmfbmProcess B) ω := by
    ext i; simp [gridSampleLp_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh.le]
  have hc := canon_thetaHat_eq hh hm hH hN hzu
  rw [gridSampleLp_def] at hc
  change thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ = _ at hc
  rw [hc, canonGaussianVec]; ring

private lemma thetaVariance_nonneg {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    0 ≤ thetaVariance h H N α := by
  rw [thetaVariance_def]; exact div_nonneg (sq_nonneg α) (infoScalar_pos hh hm hH hN).le

private lemma hasLaw_thetaHat_sub_centered {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) (θ α : ℝ) :
    HasLaw (fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ)
      (gaussianReal 0 (Real.toNNReal (thetaVariance h H N α))) P := by
  have hV := hasLaw_canonGaussianVec hm hH hB hh N
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) := innerSL ℝ (canonUnitVec h H N)
  have hL : HasLaw (fun v : EuclideanSpace ℝ (Fin N) ↦ L v) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    change (stdGaussian (EuclideanSpace ℝ (Fin N))).map L = gaussianReal 0 1
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, norm_canonUnitVec hh hm hH hN]
    norm_num
  have hmul := gaussianReal_const_mul (hL.comp hV) (α / Real.sqrt (infoScalar h H N))
  have hfun : (fun ω ↦ (α / Real.sqrt (infoScalar h H N)) *
      ((fun v ↦ L v) ∘ canonGaussianVec H B (h := h) N) ω) =
      fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ :=
    funext fun ω ↦ by dsimp [L]; exact (thetaHat_sub_eq_canon hh hm hH hN B θ α ω).symm
  rw [hfun, mul_zero] at hmul
  refine ⟨hmul.aemeasurable, ?_⟩
  rw [hmul.map_eq]; congr 1; ext
  rw [Real.coe_toNNReal _ (thetaVariance_nonneg hh hm hH hN α)]
  simp [thetaVariance_def, div_pow, Real.sq_sqrt (infoScalar_pos hh hm hH hN).le]

/-- **Proposition 4.3 (`L²` convergence)**: `θ̂^{(N)} → θ` in `L²(P)` for all
`α : ℝ` and all `H_r ∈ (0, 1)`. -/
theorem tendsto_l2_thetaHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, (thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      (∫ ω, (thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ) ^ 2 ∂P) =
        thetaVariance h H N α := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    change ∫ ω, ((fun a : ℝ ↦ a ^ 2) ∘ fun ω ↦
      thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ) ω ∂P = _
    rw [(hasLaw_thetaHat_sub_centered hm hH hB hh hN θ α).integral_comp
      (continuous_pow 2).aestronglyMeasurable, integral_sq_gaussianReal,
      Real.coe_toNNReal _ (thetaVariance_nonneg hh hm hH hN α)]
    ring
  exact (tendsto_thetaVariance_zero hh hm hH α).congr' (hev.mono fun _ h ↦ h.symm)

end KantorovichAndVarianceBounds

section SharpVarianceOrder

private noncomputable def sharpBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private noncomputable def sharpTestFun (ξ : ℝ) : ℂ := ((ξ * sharpBump ξ : ℝ) : ℂ)

private lemma contDiff_sharpTestFun : ContDiff ℝ (⊤ : ℕ∞) sharpTestFun :=
  Complex.ofRealCLM.contDiff.comp (contDiff_id.mul sharpBump.contDiff)

private lemma hasCompactSupport_sharpTestFun : HasCompactSupport sharpTestFun :=
  sharpBump.hasCompactSupport.mul_left.comp_left Complex.ofReal_zero

private noncomputable def sharpSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_sharpTestFun.toSchwartzMap contDiff_sharpTestFun

private lemma sharpTestFun_div_two_pi {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    sharpTestFun (x / (2 * Real.pi)) = ((x / (2 * Real.pi) : ℝ) : ℂ) := by
  have hnorm : x / (2 * Real.pi) ∈ Metric.closedBall (0 : ℝ) sharpBump.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hx.1 (by positivity))]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hrIn : sharpBump.rIn = 1 := rfl
    rw [div_le_iff₀ (by positivity), hrIn]
    nlinarith [hx.2, hpi]
  simp only [sharpTestFun, sharpBump.one_of_mem_closedBall hnorm, mul_one]

private noncomputable def sharpKernel (y : ℝ) : ℝ := -4 * Real.pi * ((𝓕 sharpSchwartz) y).im

private lemma continuous_sharpKernel : Continuous sharpKernel :=
  continuous_const.mul (Complex.continuous_im.comp (𝓕 sharpSchwartz).continuous)

private lemma fourier_sharpSchwartz_re (y : ℝ) : ((𝓕 sharpSchwartz) y).re = 0 := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  have hint : Integrable (fun ξ : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I) • (sharpSchwartz : ℝ → ℂ) ξ) := by
    refine sharpSchwartz.integrable.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp (by fun_prop)).smul
        sharpSchwartz.continuous).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  have hpt (ξ : ℝ) : Complex.reCLM (Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I) •
      (sharpSchwartz : ℝ → ℂ) ξ) = Real.cos (2 * Real.pi * ξ * y) * (ξ * sharpBump ξ) := by
    change (Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I) * sharpTestFun ξ).re = _
    rw [sharpTestFun, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp [mul_assoc]
  simp_rw [hpt]
  have hneg := integral_neg_eq_self (fun ξ : ℝ ↦
    Real.cos (2 * Real.pi * ξ * y) * (ξ * sharpBump ξ)) volume
  have hodd : (fun ξ : ℝ ↦ Real.cos (2 * Real.pi * (-ξ) * y) * ((-ξ) * sharpBump (-ξ))) =
      fun ξ : ℝ ↦ -(Real.cos (2 * Real.pi * ξ * y) * (ξ * sharpBump ξ)) := funext fun ξ ↦ by
    rw [sharpBump.neg, show 2 * Real.pi * (-ξ) * y = -(2 * Real.pi * ξ * y) by ring, Real.cos_neg]
    ring
  rw [hodd, integral_neg] at hneg
  linarith

private lemma fourier_sharpSchwartz_neg (y : ℝ) :
    ((𝓕 sharpSchwartz) (-y)) = -((𝓕 sharpSchwartz) y) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  have hneg := integral_neg_eq_self (fun ξ : ℝ ↦
    Complex.exp (↑(-2 * Real.pi * ξ * (-y)) * Complex.I) • (sharpSchwartz : ℝ → ℂ) ξ) volume
  have hpt : (fun ξ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (-ξ) * (-y)) * Complex.I) •
      (sharpSchwartz : ℝ → ℂ) (-ξ)) = fun ξ : ℝ ↦
      -(Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I) • (sharpSchwartz : ℝ → ℂ) ξ) :=
    funext fun ξ ↦ by
      change Complex.exp (↑(-2 * Real.pi * (-ξ) * (-y)) * Complex.I) • sharpTestFun (-ξ) =
        -(Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I) • sharpTestFun ξ)
      have harg : -2 * Real.pi * (-ξ) * (-y) = -2 * Real.pi * ξ * y := by ring
      have hst : sharpTestFun (-ξ) = -sharpTestFun ξ := by
        simp [sharpTestFun, sharpBump.neg]
      rw [harg, hst, smul_neg]
  rw [← hneg, hpt, integral_neg]

private lemma sharpKernel_decay : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, |sharpKernel y| ≤ M / (1 + y ^ 2) := by
  obtain ⟨C0, hC0, h0⟩ := (𝓕 sharpSchwartz).decay 0 0
  obtain ⟨C2, hC2, h2⟩ := (𝓕 sharpSchwartz).decay 2 0
  refine ⟨4 * Real.pi * (C0 + C2), by positivity, fun y ↦ ?_⟩
  have h0' : ‖(𝓕 sharpSchwartz) y‖ ≤ C0 := by simpa using h0 y
  have h2' : y ^ 2 * ‖(𝓕 sharpSchwartz) y‖ ≤ C2 := by
    simpa [Real.norm_eq_abs, sq_abs] using h2 y
  have him : |((𝓕 sharpSchwartz) y).im| ≤ ‖(𝓕 sharpSchwartz) y‖ := Complex.abs_im_le_norm _
  have h2im : y ^ 2 * |((𝓕 sharpSchwartz) y).im| ≤ C2 :=
    (mul_le_mul_of_nonneg_left him (sq_nonneg y)).trans h2'
  have hcomb : (1 + y ^ 2) * |sharpKernel y| ≤ 4 * Real.pi * (C0 + C2) := by
    rw [sharpKernel, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos Real.pi_pos]
    nlinarith [him, h0', h2im, Real.pi_pos]
  exact (le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)).mpr (by linarith)

private lemma integrableOn_sharpKernel_mul_sin (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ sharpKernel y * Real.sin (x * y)) (Ioi (0 : ℝ)) := by
  obtain ⟨M, hM, hdec⟩ := sharpKernel_decay
  have hdom : IntegrableOn (fun y : ℝ ↦ M / (1 + y ^ 2)) (Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · exact ((continuous_const.div (by fun_prop) fun _ ↦ by positivity).continuousOn
        |>.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul M)
        |>.mono' (continuous_const.div (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := zero_lt_one.trans hy
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hy0.le, Real.rpow_two, div_eq_mul_inv]
      gcongr; linarith
  refine hdom.mono' (continuous_sharpKernel.mul (by fun_prop)).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq
    (mul_one _)).trans (hdec y)

private lemma integral_sharpKernel_mul_sin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x = ∫ y in Ioi (0 : ℝ), sharpKernel y * Real.sin (x * y) := by
  have hinv := sharpSchwartz.continuous.fourierInv_fourier_eq sharpSchwartz.integrable
    (by simpa [SchwartzMap.fourier_coe] using (𝓕 sharpSchwartz).integrable)
  have hpt := congrFun hinv (x / (2 * Real.pi))
  change 𝓕⁻ (𝓕 (sharpSchwartz : ℝ → ℂ)) (x / (2 * Real.pi)) =
    sharpTestFun (x / (2 * Real.pi)) at hpt
  rw [Real.fourierInv_eq'] at hpt
  have hint_c : Integrable (fun y : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪y, x / (2 * Real.pi)⟫) *
      Complex.I) • 𝓕 (sharpSchwartz : ℝ → ℂ) y) := by
    have hF : Integrable (𝓕 (sharpSchwartz : ℝ → ℂ)) := by
      simpa [SchwartzMap.fourier_coe] using (𝓕 sharpSchwartz).integrable
    have hFc : Continuous (𝓕 (sharpSchwartz : ℝ → ℂ)) := by
      simpa [SchwartzMap.fourier_coe] using (𝓕 sharpSchwartz).continuous
    refine hF.norm.mono' ?_ (.of_forall fun y ↦ ?_)
    · exact ((Complex.continuous_exp.comp (by fun_prop)).smul hFc).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre := congrArg Complex.re hpt
  rw [sharpTestFun_div_two_pi hx, Complex.ofReal_re] at hre
  have hre_int : (∫ y : ℝ, Complex.exp (↑(2 * Real.pi * ⟪y, x / (2 * Real.pi)⟫) * Complex.I) •
      𝓕 (sharpSchwartz : ℝ → ℂ) y).re =
      ∫ y : ℝ, -Real.sin (x * y) * ((𝓕 sharpSchwartz) y).im := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hxy : 2 * Real.pi * ⟪y, x / (2 * Real.pi)⟫ = x * y := by
      simp only [RCLike.inner_apply, conj_trivial]; field_simp [Real.pi_ne_zero]
    dsimp only
    rw [Complex.reCLM_apply, smul_eq_mul, hxy, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, ← SchwartzMap.fourier_coe, fourier_sharpSchwartz_re y]
    simp
  rw [hre_int] at hre
  let φ : ℝ → ℝ := fun y ↦ -Real.sin (x * y) * ((𝓕 sharpSchwartz) y).im
  have hint_r : Integrable φ := by
    have hint_im : Integrable (fun y : ℝ ↦ ((𝓕 sharpSchwartz) y).im) :=
      Complex.imCLM.integrable_comp (𝓕 sharpSchwartz).integrable
    refine hint_im.norm.mono' ((continuous_neg.comp (by fun_prop)).mul
      (Complex.continuous_im.comp (𝓕 sharpSchwartz).continuous)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsplit : ∫ y : ℝ, φ y = (∫ y in Iic (0 : ℝ), φ y) + (∫ y in Ioi (0 : ℝ), φ y) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) (b := 0) le_rfl) measurableSet_Ioi
      hint_r.integrableOn hint_r.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg_iic : ∫ y in Iic (0 : ℝ), φ y = ∫ y in Ioi (0 : ℝ), φ y := by
    have heq : (∫ y in Iic (0 : ℝ), φ (-y)) = ∫ y in Iic (0 : ℝ), φ y :=
      setIntegral_congr_fun measurableSet_Iic fun y _ ↦ by
        dsimp only [φ]
        rw [mul_neg, Real.sin_neg, fourier_sharpSchwartz_neg y, Complex.neg_im]; ring
    rw [← heq, integral_comp_neg_Iic, neg_zero]
  change ∫ y : ℝ, φ y = x / (2 * Real.pi) at hre
  rw [hsplit, hneg_iic, ← two_mul] at hre
  have hmul := congrArg (fun t ↦ 2 * Real.pi * t) hre.symm
  rw [show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp [Real.pi_ne_zero]] at hmul
  calc x = 2 * Real.pi * (2 * ∫ y in Ioi (0 : ℝ), φ y) := hmul
    _ = ∫ y in Ioi (0 : ℝ), (2 * Real.pi * 2) * φ y := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
    _ = ∫ y in Ioi (0 : ℝ), sharpKernel y * Real.sin (x * y) :=
        setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [φ]; rw [sharpKernel]; ring

private lemma integrableOn_sharpKernel_sq_rpow {H₀ : ℝ} (hH0 : 0 < H₀) (hH1 : H₀ < 1) :
    IntegrableOn (fun y : ℝ ↦ sharpKernel y ^ 2 * y ^ (1 + 2 * H₀)) (Ioi (0 : ℝ)) := by
  obtain ⟨M, _, hdec⟩ := sharpKernel_decay
  have hcont : Continuous (fun y : ℝ ↦ sharpKernel y ^ 2 * y ^ (1 + 2 * H₀)) :=
    (continuous_sharpKernel.pow 2).mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · refine ((integrableOn_Ioi_rpow_of_lt (a := 2 * H₀ - 3)
        (by linarith) zero_lt_one).const_mul (M ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hy0.le _))]
    have hk_le : |sharpKernel y| ≤ M / y ^ 2 :=
      (hdec y).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hy0) (by linarith))
    have hsq_le : sharpKernel y ^ 2 ≤ (M / y ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk_le 2
    calc sharpKernel y ^ 2 * y ^ (1 + 2 * H₀)
        ≤ (M / y ^ 2) ^ 2 * y ^ (1 + 2 * H₀) := mul_le_mul_of_nonneg_right hsq_le
          (Real.rpow_nonneg hy0.le _)
      _ = M ^ 2 * (y ^ (-4 : ℝ) * y ^ (1 + 2 * H₀)) := by
          rw [div_pow, show (y ^ 2) ^ 2 = y ^ (4 : ℕ) by ring, ← Real.rpow_natCast y 4,
            div_eq_mul_inv, ← Real.rpow_neg hy0.le]; norm_num; ring
      _ = M ^ 2 * y ^ (2 * H₀ - 3) := by rw [← Real.rpow_add hy0]; congr 2; ring

private lemma sharpWeight_pos {H₀ : ℝ} (hH0 : 0 < H₀) (hH1 : H₀ < 1) :
    0 < ∫ y in Ioi (0 : ℝ), sharpKernel y ^ 2 * y ^ (1 + 2 * H₀) := by
  have hnn : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ sharpKernel y ^ 2 * y ^ (1 + 2 * H₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _)
  have hge : 0 ≤ ∫ y in Ioi (0 : ℝ), sharpKernel y ^ 2 * y ^ (1 + 2 * H₀) :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _)
  rcases hge.eq_or_lt with heq | hlt
  · exfalso
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn
      (integrableOn_sharpKernel_sq_rpow hH0 hH1)).mp heq.symm
    have hae_k : sharpKernel =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with y hy hy_pos
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_right
        (Real.rpow_pos_of_pos hy_pos _).ne')
    have h1 := integral_sharpKernel_mul_sin (x := 1) ⟨zero_le_one, le_rfl⟩
    have hzero : ∫ y in Ioi (0 : ℝ), sharpKernel y * Real.sin (1 * y) = 0 :=
      integral_eq_zero_of_ae (hae_k.mono fun y (hy : sharpKernel y = 0) ↦ by
        change sharpKernel y * Real.sin (1 * y) = 0; rw [hy, zero_mul])
    linarith
  · exact hlt

private lemma integrableOn_sq_mul_rpow {H₀ : ℝ} (hH0 : 0 < H₀) (hH1 : H₀ < 1) {g : ℝ → ℝ}
    (hg : Continuous g) {A B : ℝ} (h0 : ∀ z ∈ Ioo (0 : ℝ) 1, |g z| ≤ A * z)
    (h1 : ∀ z ∈ Ioi (1 : ℝ), |g z| ≤ B) :
    IntegrableOn (fun z : ℝ ↦ g z ^ 2 * z ^ (-(1 + 2 * H₀))) (Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ g z ^ 2 * z ^ (-(1 + 2 * H₀)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((hg.measurable.pow_const 2).mul (measurable_id.pow_const _)).aestronglyMeasurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    refine (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - 2 * H₀) (t := 1) zero_lt_one).mpr
      (by linarith)).const_mul (A ^ 2)).mono' (hmeas.mono_set Set.Ioo_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz0 : 0 < z := hz.1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hz0.le _))]
    have hsq : g z ^ 2 ≤ A ^ 2 * z ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h0 z hz) 2
    calc g z ^ 2 * z ^ (-(1 + 2 * H₀))
        ≤ (A ^ 2 * z ^ 2) * z ^ (-(1 + 2 * H₀)) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hz0.le _)
      _ = A ^ 2 * (z ^ (2 : ℝ) * z ^ (-(1 + 2 * H₀))) := by rw [Real.rpow_two]; ring
      _ = A ^ 2 * z ^ (1 - 2 * H₀) := by rw [← Real.rpow_add hz0]; congr 2; ring
  · refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * H₀))
        (by linarith) zero_lt_one).const_mul (B ^ 2)).mono'
        (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := zero_lt_one.trans hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hz0.le _))]
    have hsq : g z ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 z hz) 2
    exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hz0.le _)

/-- **Remark 4.4 (lower bound)**: for ALL `H_r ∈ (0, 1)`, ALL `h > 0`, ALL `N ≥ 1`,
and ALL `α : ℝ`, `Var(θ̂^{(N)}) ≥ c α² (N h)^{2 H_max - 2}`. -/
theorem exists_lower_bound_thetaVariance {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) :
    ∃ c : ℝ, 0 < c ∧ ∀ {h : ℝ}, 0 < h → ∀ {N : ℕ}, 1 ≤ N → ∀ (α : ℝ),
      c * α ^ 2 * ((N : ℝ) * h) ^ (2 * maxHurst H - 2) ≤ thetaVariance h H N α := by
  obtain ⟨r₀, hr₀⟩ := exists_eq_maxHurst hm H
  have hHmax_mem := maxHurst_mem_Ioo hm hH
  set Hmax := maxHurst H
  let C₀ : ℝ := ∫ y in Ioi (0 : ℝ), sharpKernel y ^ 2 * y ^ (1 + 2 * Hmax)
  have hC₀_pos : 0 < C₀ := sharpWeight_pos hHmax_mem.1 hHmax_mem.2
  have hw_pos : 0 < fbmHarmonicWeight Hmax := fbmHarmonicWeight_pos hHmax_mem.1 hHmax_mem.2
  refine ⟨(2 * fbmHarmonicWeight Hmax * C₀)⁻¹, by positivity, fun {h} hh {N} hN α ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set tN : ℝ := (N : ℝ) * h
  have htN_pos : 0 < tN := mul_pos hNpos hh
  have hd_pos : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  set u : Fin N → ℝ := (mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N
  have hrescaled (i : Fin N) : obsTime h (i.1 + 1) =
      tN ^ 2 * ∫ z in Ioi (0 : ℝ), sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z) := by
    have hxi : obsTime h (i.1 + 1) / tN ∈ Set.Icc (0 : ℝ) 1 := by
      rw [obsTime_apply]
      have hiN_nat : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.2
      have hiN : ((i.1 + 1 : ℕ) : ℝ) * h ≤ tN := by
        push_cast; exact mul_le_mul_of_nonneg_right hiN_nat hh.le
      exact ⟨by positivity, (div_le_one htN_pos).mpr hiN⟩
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ sharpKernel y * Real.sin ((obsTime h (i.1 + 1) / tN) * y)) 0 htN_pos
    rw [mul_zero, smul_eq_mul] at hchg
    have harg : (fun z : ℝ ↦ sharpKernel (tN * z) *
        Real.sin ((obsTime h (i.1 + 1) / tN) * (tN * z))) =
        fun z : ℝ ↦ sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z) := by
      ext z; congr 2; field_simp [htN_pos.ne']
    rw [harg] at hchg
    have hsin : obsTime h (i.1 + 1) / tN = tN * ∫ z in Ioi (0 : ℝ),
        sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z) := by
      rw [integral_sharpKernel_mul_sin hxi, hchg]; field_simp [htN_pos.ne']
    calc obsTime h (i.1 + 1) = tN * (obsTime h (i.1 + 1) / tN) := by field_simp [htN_pos.ne']
      _ = tN ^ 2 * ∫ z in Ioi (0 : ℝ),
            sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z) := by rw [hsin]; ring
  have hint_i (i : Fin N) : IntegrableOn (fun z : ℝ ↦
      u i * (sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z))) (Ioi (0 : ℝ)) := by
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (f := fun y : ℝ ↦
      sharpKernel y * Real.sin ((obsTime h (i.1 + 1) / tN) * y)) 0 htN_pos).mpr
      (by simpa [mul_zero] using integrableOn_sharpKernel_mul_sin (obsTime h (i.1 + 1) / tN))
    exact (hcomp.const_mul (u i)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ by
        dsimp only; congr 2; field_simp [htN_pos.ne'])
  let f : ℝ → ℝ := fun z ↦ tN ^ 2 * sharpKernel (tN * z) * z ^ ((1 + 2 * Hmax) / 2)
  let k : ℝ → ℝ := fun z ↦
    (∑ i : Fin N, u i * Real.sin (obsTime h (i.1 + 1) * z)) * z ^ (-(1 + 2 * Hmax) / 2)
  have hd_int : infoScalar h H N = ∫ z in Ioi (0 : ℝ), f z * k z := by
    rw [infoScalar_def, dotProduct]
    have hT_eq : (∑ i : Fin N, obsTimeVec h N i * u i) =
        ∑ i : Fin N, obsTime h (i.1 + 1) * u i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [obsTimeVec_apply, obsTime_apply]; push_cast; ring
    have hswap : (∑ i : Fin N, obsTime h (i.1 + 1) * u i) =
        tN ^ 2 * ∫ z in Ioi (0 : ℝ),
          ∑ i : Fin N, u i * (sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z)) := by
      have hterm_eq (i : Fin N) : obsTime h (i.1 + 1) * u i =
          tN ^ 2 * ∫ z in Ioi (0 : ℝ),
            u i * (sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z)) := by
        nth_rw 1 [hrescaled i]
        rw [integral_const_mul]; ring
      simp_rw [hterm_eq, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint_i i]
    rw [hT_eq, hswap, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz0 : 0 < z := hz
    have hrpow_id : z ^ ((1 + 2 * Hmax) / 2) * z ^ (-(1 + 2 * Hmax) / 2) = 1 := by
      rw [← Real.rpow_add hz0, show (1 + 2 * Hmax) / 2 + -(1 + 2 * Hmax) / 2 = 0 by ring,
        Real.rpow_zero]
    dsimp only [f, k]
    calc tN ^ 2 * ∑ i : Fin N, u i * (sharpKernel (tN * z) * Real.sin (obsTime h (i.1 + 1) * z))
        = (tN ^ 2 * sharpKernel (tN * z) * ∑ i : Fin N, u i * Real.sin (obsTime h (i.1 + 1) * z)) *
            (z ^ ((1 + 2 * Hmax) / 2) * z ^ (-(1 + 2 * Hmax) / 2)) := by
          rw [hrpow_id, mul_one, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by ring
  have hf_pt : EqOn (fun z : ℝ ↦ f z ^ 2)
      (fun z : ℝ ↦ tN ^ (3 - 2 * Hmax) * (sharpKernel (tN * z) ^ 2 * (tN * z) ^ (1 + 2 * Hmax)))
      (Ioi (0 : ℝ)) := fun z hz ↦ by
    have hz0 : 0 < z := hz
    dsimp only [f]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (z ^ ((1 + 2 * Hmax) / 2)) 2,
      ← Real.rpow_mul hz0.le, show (1 + 2 * Hmax) / 2 * (2 : ℕ) = 1 + 2 * Hmax by push_cast; ring,
      Real.mul_rpow htN_pos.le hz0.le]
    have hpow : tN ^ 4 = tN ^ (3 - 2 * Hmax) * tN ^ (1 + 2 * Hmax) := by
      rw [← Real.rpow_add htN_pos, ← Real.rpow_natCast tN 4]; congr 1; push_cast; ring
    rw [show (tN ^ 2) ^ 2 = tN ^ 4 by ring, hpow]; ring
  have hf_sq_eq : ∫ z in Ioi (0 : ℝ), f z ^ 2 = C₀ * tN ^ (2 - 2 * Hmax) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hf_pt, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ sharpKernel y ^ 2 * y ^ (1 + 2 * Hmax)) 0 htN_pos
    rw [mul_zero, smul_eq_mul] at hchg
    rw [hchg, show tN ^ (3 - 2 * Hmax) * (tN⁻¹ * C₀) =
        C₀ * (tN ^ (3 - 2 * Hmax) * tN ^ (-1 : ℝ)) by rw [Real.rpow_neg_one]; ring,
      ← Real.rpow_add htN_pos, show (3 - 2 * Hmax) + (-1 : ℝ) = 2 - 2 * Hmax by ring]
  have hf_memLp : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact ((continuous_const.mul (continuous_sharpKernel.comp (continuous_const.mul
        continuous_id))).measurable.mul (measurable_id.pow_const _)).aestronglyMeasurable
    · have hint_c : Integrable (fun z : ℝ ↦
          tN ^ (3 - 2 * Hmax) * (sharpKernel (tN * z) ^ 2 * (tN * z) ^ (1 + 2 * Hmax)))
          (volume.restrict (Ioi (0 : ℝ))) :=
        ((MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (f := fun y : ℝ ↦ sharpKernel y ^ 2 * y ^ (1 + 2 * Hmax)) 0 htN_pos).mpr
          (by simpa [mul_zero] using
            integrableOn_sharpKernel_sq_rpow hHmax_mem.1 hHmax_mem.2)).const_mul _
      exact hint_c.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ (hf_pt hz).symm)
  let gSin : ℝ → ℝ := fun z ↦ ∑ i : Fin N, u i * Real.sin (obsTime h (i.1 + 1) * z)
  let gCos : ℝ → ℝ := fun z ↦ ∑ i : Fin N, u i * (1 - Real.cos (obsTime h (i.1 + 1) * z))
  have hSin_int : IntegrableOn (fun z ↦ gSin z ^ 2 * z ^ (-(1 + 2 * Hmax))) (Ioi (0 : ℝ)) := by
    refine integrableOn_sq_mul_rpow hHmax_mem.1 hHmax_mem.2 (by dsimp [gSin]; fun_prop)
      (A := ∑ i : Fin N, |u i| * obsTime h (i.1 + 1)) (B := ∑ i : Fin N, |u i|) ?_ ?_
    · intro z hz
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.sum_mul ..).symm)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hti : 0 ≤ obsTime h (i.1 + 1) := by rw [obsTime_apply]; positivity
      exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg hti hz.1.le))
    · intro z _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have hCos_int : IntegrableOn (fun z ↦ gCos z ^ 2 * z ^ (-(1 + 2 * Hmax))) (Ioi (0 : ℝ)) := by
    refine integrableOn_sq_mul_rpow hHmax_mem.1 hHmax_mem.2 (by dsimp [gCos]; fun_prop)
      (A := ∑ i : Fin N, |u i| * (obsTime h (i.1 + 1) ^ 2 / 2)) (B := ∑ i : Fin N, 2 * |u i|) ?_ ?_
    · intro z hz
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.sum_mul ..).symm)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      have h1 : 1 - Real.cos (obsTime h (i.1 + 1) * z) ≤ (obsTime h (i.1 + 1) * z) ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := obsTime h (i.1 + 1) * z)]
      have hz2 : z ^ 2 ≤ z := by nlinarith [hz.1, hz.2]
      calc |u i| * (1 - Real.cos (obsTime h (i.1 + 1) * z))
          ≤ |u i| * ((obsTime h (i.1 + 1) * z) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |u i| * (obsTime h (i.1 + 1) ^ 2 / 2) * z ^ 2 := by ring
        _ ≤ |u i| * (obsTime h (i.1 + 1) ^ 2 / 2) * z :=
            mul_le_mul_of_nonneg_left hz2 (by positivity)
    · intro z _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      have hle2 : 1 - Real.cos (obsTime h (i.1 + 1) * z) ≤ 2 := by
        linarith [Real.neg_one_le_cos (obsTime h (i.1 + 1) * z)]
      linarith [mul_le_mul_of_nonneg_left hle2 (abs_nonneg (u i))]
  have hk_pt (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) :
      k z ^ 2 = gSin z ^ 2 * z ^ (-(1 + 2 * Hmax)) := by
    have hz0 : 0 < z := hz
    dsimp only [k, gSin]
    rw [mul_pow, ← Real.rpow_natCast (z ^ (-(1 + 2 * Hmax) / 2)) 2, ← Real.rpow_mul hz0.le]
    congr 2; push_cast; ring
  have hk_sq_int : IntegrableOn (fun z : ℝ ↦ k z ^ 2) (Ioi (0 : ℝ)) :=
    hSin_int.congr_fun (fun z hz ↦ (hk_pt z hz).symm) measurableSet_Ioi
  have hk_memLp : MemLp k 2 (volume.restrict (Ioi (0 : ℝ))) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr hk_sq_int
    exact ((continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop).measurable.mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  have hk_sq_le : ∫ z in Ioi (0 : ℝ), k z ^ 2 ≤ 2 * fbmHarmonicWeight Hmax * infoScalar h H N := by
    have hmono : ∫ z in Ioi (0 : ℝ), k z ^ 2 ≤
        ∫ z in Ioi (0 : ℝ), (gCos z ^ 2 + gSin z ^ 2) * z ^ (-(1 + 2 * Hmax)) := by
      have h_all : IntegrableOn (fun z ↦ (gCos z ^ 2 + gSin z ^ 2) * z ^ (-(1 + 2 * Hmax)))
          (Ioi (0 : ℝ)) :=
        (hCos_int.add hSin_int).congr_fun (fun z _ ↦ by simp [add_mul]) measurableSet_Ioi
      refine setIntegral_mono_on hk_sq_int h_all measurableSet_Ioi fun z hz ↦ ?_
      rw [hk_pt z hz]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (gCos z)])
        (Real.rpow_nonneg hz.le _)
    have hcomp_le : u ⬝ᵥ (singleFbmCovMatrix h Hmax N *ᵥ u) ≤ infoScalar h H N := by
      have hsingle_le : u ⬝ᵥ (singleFbmCovMatrix h (H r₀) N *ᵥ u) ≤
          u ⬝ᵥ (mmfbmCovMatrix h H N *ᵥ u) := by
        rw [mmfbmCovMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.single_le_sum (f := fun r ↦ u ⬝ᵥ (singleFbmCovMatrix h (H r) N *ᵥ u))
          (fun r _ ↦ ?_) (Finset.mem_univ r₀)
        have hHr := isValidHurstVector_iff.mp hH r
        exact (posDef_singleFbmCovMatrix hh hHr.1 hHr.2 N).posSemidef.dotProduct_mulVec_nonneg u
      have hu_eq : u ⬝ᵥ (mmfbmCovMatrix h H N *ᵥ u) = infoScalar h H N := by
        have hΓ := posDef_mmfbmCovMatrix hh hm hH N
        have hmul : mmfbmCovMatrix h H N *ᵥ u = obsTimeVec h N := by
          dsimp only [u]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΓ.det_pos.ne'.isUnit,
            Matrix.one_mulVec]
        rw [hmul, dotProduct_comm, infoScalar_def]
      simpa only [hr₀, hu_eq] using hsingle_le
    calc ∫ z in Ioi (0 : ℝ), k z ^ 2
        ≤ ∫ z in Ioi (0 : ℝ), (gCos z ^ 2 + gSin z ^ 2) * z ^ (-(1 + 2 * Hmax)) := hmono
      _ = 2 * fbmHarmonicWeight Hmax * (u ⬝ᵥ (singleFbmCovMatrix h Hmax N *ᵥ u)) :=
          (harmonic_singleFbmCov_quadForm hh.le hHmax_mem.1 hHmax_mem.2 N u).symm
      _ ≤ 2 * fbmHarmonicWeight Hmax * infoScalar h H N :=
          mul_le_mul_of_nonneg_left hcomp_le (by positivity)
  have hd_sq : infoScalar h H N ^ 2 ≤
      (C₀ * tN ^ (2 - 2 * Hmax)) * (2 * fbmHarmonicWeight Hmax * infoScalar h H N) := by
    calc infoScalar h H N ^ 2 = (∫ z in Ioi (0 : ℝ), f z * k z) ^ 2 := by rw [hd_int]
      _ ≤ (∫ z in Ioi (0 : ℝ), f z ^ 2) * (∫ z in Ioi (0 : ℝ), k z ^ 2) :=
          sq_integral_mul_le_integral_sq_mul_integral_sq hf_memLp hk_memLp
      _ ≤ (C₀ * tN ^ (2 - 2 * Hmax)) * (2 * fbmHarmonicWeight Hmax * infoScalar h H N) := by
          rw [hf_sq_eq]
          exact mul_le_mul_of_nonneg_left hk_sq_le
            (mul_nonneg hC₀_pos.le (Real.rpow_nonneg htN_pos.le _))
  have hd_up : infoScalar h H N ≤ (2 * fbmHarmonicWeight Hmax * C₀) * tN ^ (2 - 2 * Hmax) := by
    have hmul : infoScalar h H N * infoScalar h H N ≤
        infoScalar h H N * ((2 * fbmHarmonicWeight Hmax * C₀) * tN ^ (2 - 2 * Hmax)) := by
      linarith [show infoScalar h H N ^ 2 = infoScalar h H N * infoScalar h H N by ring,
        show (C₀ * tN ^ (2 - 2 * Hmax)) * (2 * fbmHarmonicWeight Hmax * infoScalar h H N) =
          infoScalar h H N * ((2 * fbmHarmonicWeight Hmax * C₀) * tN ^ (2 - 2 * Hmax)) by ring]
    exact le_of_mul_le_mul_left hmul hd_pos
  have hinv_ge : (2 * fbmHarmonicWeight Hmax * C₀)⁻¹ * tN ^ (2 * Hmax - 2) ≤
      (infoScalar h H N)⁻¹ := by
    have ht_inv : (tN ^ (2 - 2 * Hmax))⁻¹ = tN ^ (2 * Hmax - 2) := by
      rw [← Real.rpow_neg htN_pos.le]; congr 1; ring
    simpa [one_div, mul_inv, mul_comm, mul_assoc, ht_inv] using
      one_div_le_one_div_of_le hd_pos hd_up
  rw [thetaVariance_def, div_eq_mul_inv]
  calc (2 * fbmHarmonicWeight Hmax * C₀)⁻¹ * α ^ 2 * tN ^ (2 * Hmax - 2)
      = α ^ 2 * ((2 * fbmHarmonicWeight Hmax * C₀)⁻¹ * tN ^ (2 * Hmax - 2)) := by ring
    _ ≤ α ^ 2 * (infoScalar h H N)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge (sq_nonneg α)

/-- **Remark 4.4 (two-sided sharp order)**: for all `H_r ∈ (0, 1)`, `h > 0`, `N ≥ 1` with
`N h ≥ 1`, and `α : ℝ`, `Var(θ̂^{(N)}) ≍ α² (N h)^{2 H_max - 2}`. -/
theorem exists_two_sided_order_thetaVariance {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {h : ℝ}, 0 < h → ∀ {N : ℕ}, 1 ≤ N →
      1 ≤ (N : ℝ) * h → ∀ (α : ℝ),
        c₁ * α ^ 2 * ((N : ℝ) * h) ^ (2 * maxHurst H - 2) ≤ thetaVariance h H N α ∧
          thetaVariance h H N α ≤ c₂ * α ^ 2 * ((N : ℝ) * h) ^ (2 * maxHurst H - 2) := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_lower_bound_thetaVariance hm hH
  refine ⟨c₁, (9 / 2 : ℝ) * m, hc₁, by positivity, fun {h} hh {N} hN hNh α ↦
    ⟨hlow hh hN α, thetaVariance_le_maxHurst hh hm hH hN hNh α⟩⟩

end SharpVarianceOrder

section HypercontractivityAndStrongConsistency

private lemma integrable_abs_rpow_gaussianReal {v : ℝ≥0} {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 v) := by
  let k : ℕ := ⌈q⌉₊
  have hint : Integrable (fun x : ℝ ↦ 1 + x ^ (2 * k)) (gaussianReal 0 v) :=
    (integrable_const 1).add (TauCeti.integrable_pow_gaussianReal 0 v (2 * k))
  refine hint.mono' ((continuous_abs.rpow_const fun _ ↦ Or.inr hq).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
  rcases le_total |x| 1 with hx | hx
  · linarith [Real.rpow_le_one (abs_nonneg x) hx hq, pow_nonneg (sq_nonneg x) k,
      show x ^ (2 * k) = (x ^ 2) ^ k by ring]
  · have hq2k : q ≤ (2 * k : ℕ) := by
      have h1 : q ≤ k := Nat.le_ceil q; push_cast; linarith
    have hpow : |x| ^ ((2 * k : ℕ) : ℝ) = x ^ (2 * k) := by
      rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    linarith [Real.rpow_le_rpow_of_exponent_le hx hq2k]

/-- **First-chaos Nelson hypercontractivity (Eq. (4.5), `p = 1`)**: for `2 ≤ q` and centered
Gaussian `X ~ N(0, v)`, `E[|X|^q] ≤ (q - 1)^{q/2} (Var[X])^{q/2}`. -/
theorem hypercontractivity_gaussian_firstChaos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, |X ω| ^ q ∂P ≤ (q - 1) ^ (q / 2) * (Var[X; P]) ^ (q / 2) := by
  rw [hX.variance_eq, variance_id_gaussianReal]
  have hq0 : 0 < q := by linarith
  have hstd : ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1 ≤ (q - 1) ^ (q / 2) := by
    rcases hq.eq_or_lt with rfl | hq2
    · rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow]
      simp_rw [Real.rpow_two, sq_abs]; rw [integral_sq_gaussianReal]; norm_num
    · have hqm1_pos : 0 < q - 1 := by linarith
      let t : ℝ := (1 / 2 : ℝ) * Real.log (q - 1)
      have ht : 0 ≤ t := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      have hexp : Real.exp (-t) = Real.sqrt ((2 - 1) / (q - 1)) := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, one_div, Real.sqrt_eq_rpow,
          Real.inv_rpow hqm1_pos.le, ← Real.rpow_neg hqm1_pos.le,
          ← Real.exp_log (Real.rpow_pos_of_pos hqm1_pos _), Real.log_rpow hqm1_pos]
        congr 1; dsimp [t]; ring
      have hnelson := hypercontractivity_mehler_gaussianReal_zero_one one_lt_two hq ht hexp.le
        continuous_id (integrable_abs_rpow_gaussianReal (by norm_num))
      have hmehler_eq : (fun x : ℝ ↦ |mehler t id x| ^ q) =
          fun x : ℝ ↦ ((q - 1) ^ (-(1 / 2 : ℝ))) ^ q * |x| ^ q := funext fun x ↦ by
        rw [mehler_id, abs_mul, abs_of_pos (Real.exp_pos _),
          Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _)]
        congr 2; rw [← Real.exp_log (Real.rpow_pos_of_pos hqm1_pos _), Real.log_rpow hqm1_pos]
        congr 1; dsimp [t]; ring
      have h2_int : ∫ x : ℝ, |(id : ℝ → ℝ) x| ^ (2 : ℝ) ∂gaussianReal 0 1 = 1 := by
        simp_rw [id_eq, Real.rpow_two, sq_abs]; rw [integral_sq_gaussianReal]; norm_num
      rw [hmehler_eq, integral_const_mul, h2_int, Real.one_rpow,
        Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hqm1_pos.le _) q)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (Real.rpow_nonneg hqm1_pos.le _), mul_one_div_cancel hq0.ne',
        Real.rpow_one] at hnelson
      have hle_inv : (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) ^ (1 / q) ≤ (q - 1) ^ (1 / 2 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hnelson (Real.rpow_nonneg hqm1_pos.le (1 / 2))
        rwa [← mul_assoc, ← Real.rpow_add hqm1_pos, show (1 / 2 : ℝ) + -(1 / 2) = 0 by ring,
          Real.rpow_zero, one_mul, mul_one] at hmul
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        hle_inv hq0.le
      rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hq0.ne', Real.rpow_one, ← Real.rpow_mul hqm1_pos.le,
        one_div_mul_eq_div] at hpow
  change ∫ ω, ((fun x : ℝ ↦ |x| ^ q) ∘ X) ω ∂P ≤ _
  rw [hX.integral_comp (continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable]
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var, Real.zero_rpow hq0.ne',
      Real.zero_rpow (by positivity : q / 2 ≠ 0)]
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt v * x) := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [Real.sq_sqrt hv_pos.le]
    rw [hmap, integral_map (by fun_prop)
      (continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable]
    have hscale : (fun x : ℝ ↦ |Real.sqrt v * x| ^ q) =
        fun x : ℝ ↦ (v : ℝ) ^ (q / 2) * |x| ^ q := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le, one_div_mul_eq_div]
    rw [hscale, integral_const_mul]
    calc (v : ℝ) ^ (q / 2) * ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1
        ≤ (v : ℝ) ^ (q / 2) * (q - 1) ^ (q / 2) :=
          mul_le_mul_of_nonneg_left hstd (Real.rpow_nonneg hv_pos.le _)
      _ = _ := by ring

private noncomputable def diagQuadPoly {N : ℕ} (w : Fin N → ℝ) : MvPolynomial (Fin N) ℝ :=
  ∑ i : Fin N, MvPolynomial.C (w i) * (MvPolynomial.X i ^ 2 - 1)

private lemma eval_diagQuadPoly {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    MvPolynomial.eval x.ofLp (diagQuadPoly w) = ∑ i : Fin N, w i * (x i ^ 2 - 1) := by
  simp [diagQuadPoly, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]

private lemma stdGaussianMehler_diagQuad {N : ℕ} (w : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin N)) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ (Fin N) ↦
      MvPolynomial.eval z.ofLp (diagQuadPoly w)) x =
      Real.exp (-2 * t) * MvPolynomial.eval x.ofLp (diagQuadPoly w) := by
  simp_rw [stdGaussianMehler_def, eval_diagQuadPoly]
  let a : ℝ := Real.exp (-t)
  let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hb_sq : b ^ 2 = 1 - Real.exp (-2 * t) :=
    Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have ha_sq : a ^ 2 = Real.exp (-2 * t) := by
    dsimp [a]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hy_law (i : Fin N) :
      HasLaw (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) (gaussianReal 0 1)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
      innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    have hL : (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) = L := by
      ext y; simp [L, EuclideanSpace.inner_single_left]
    have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
      nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
    rw [hL]
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    change (stdGaussian (EuclideanSpace ℝ (Fin N))).map L = gaussianReal 0 1
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hnorm]
    norm_num
  have hy_int1 (i : Fin N) :
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) (stdGaussian _) := by
    simpa [Function.comp_def] using
      (hy_law i).integrable_comp (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1)
  have hy_int2 (i : Fin N) :
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ y i ^ 2) (stdGaussian _) :=
    (hy_law i).integrable_comp (TauCeti.integrable_pow_gaussianReal 0 1 2)
  have hy1 (i : Fin N) : ∫ y : EuclideanSpace ℝ (Fin N), y i ∂stdGaussian _ = 0 := by
    rw [(hy_law i).integral_eq, integral_id_gaussianReal]
  have hy2 (i : Fin N) : ∫ y : EuclideanSpace ℝ (Fin N), y i ^ 2 ∂stdGaussian _ = 1 := by
    change ∫ y : EuclideanSpace ℝ (Fin N), ((fun u : ℝ ↦ u ^ 2) ∘ fun y ↦ y i) y ∂stdGaussian _ = 1
    rw [(hy_law i).integral_comp (continuous_pow 2).aestronglyMeasurable, integral_sq_gaussianReal]
    norm_num
  have hint (i : Fin N) : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      w i * ((a * x i + b * y i) ^ 2 - 1)) (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    have hexp : (fun y : EuclideanSpace ℝ (Fin N) ↦ w i * ((a * x i + b * y i) ^ 2 - 1)) =
        fun y ↦ (w i * (a ^ 2 * x i ^ 2 - 1) + (2 * w i * a * b * x i) * y i) +
          (w i * b ^ 2) * y i ^ 2 := by ext y; ring
    rw [hexp]
    exact ((integrable_const _).add ((hy_int1 i).const_mul _)).add ((hy_int2 i).const_mul _)
  have hterm (i : Fin N) : ∫ y : EuclideanSpace ℝ (Fin N),
      w i * ((a * x i + b * y i) ^ 2 - 1) ∂stdGaussian _ =
      Real.exp (-2 * t) * (w i * (x i ^ 2 - 1)) := by
    have hexp : (fun y : EuclideanSpace ℝ (Fin N) ↦ w i * ((a * x i + b * y i) ^ 2 - 1)) =
        fun y ↦ (w i * (a ^ 2 * x i ^ 2 - 1) + (2 * w i * a * b * x i) * y i) +
          (w i * b ^ 2) * y i ^ 2 := by ext y; ring
    rw [hexp]
    rw [integral_add (f := fun y : EuclideanSpace ℝ (Fin N) ↦
          w i * (a ^ 2 * x i ^ 2 - 1) + (2 * w i * a * b * x i) * y i)
        (g := fun y : EuclideanSpace ℝ (Fin N) ↦ (w i * b ^ 2) * y i ^ 2)
        ((integrable_const _).add ((hy_int1 i).const_mul _)) ((hy_int2 i).const_mul _),
      integral_add (f := fun _ : EuclideanSpace ℝ (Fin N) ↦ w i * (a ^ 2 * x i ^ 2 - 1))
        (g := fun y : EuclideanSpace ℝ (Fin N) ↦ (2 * w i * a * b * x i) * y i)
        (integrable_const _) ((hy_int1 i).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hy1 i, hy2 i, ha_sq, hb_sq]
    ring
  have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, w i * ((a • x + b • y) i ^ 2 - 1)) =
      fun y ↦ ∑ i : Fin N, w i * ((a * x i + b * y i) ^ 2 - 1) := by
    ext y; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N,
        w i * ((Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) i ^ 2 - 1)) =
      fun y ↦ ∑ i : Fin N, w i * ((a • x + b • y) i ^ 2 - 1) from rfl,
    hfn, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hterm, ← Finset.mul_sum]

/-- **Second-chaos Nelson hypercontractivity (Eq. (4.5), `p = 2`)** for diagonal centered
quadratic functionals `Q(x) = ∑ i, w i (x_i² - 1)` under `stdGaussian`. -/
theorem hypercontractivity_diag_quad_stdGaussian {N : ℕ} (w : Fin N → ℝ) {q : ℝ} (hq : 2 ≤ q) :
    let Q := fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, w i * (x i ^ 2 - 1)
    ∫ x, |Q x| ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin N)) ≤
      (q - 1) ^ q * (∫ x, Q x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (q / 2) := by
  intro Q
  rcases hq.eq_or_lt with rfl | hq2
  · simp [sq_abs]; norm_num
  have hq0 : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  let t : ℝ := (1 / 2 : ℝ) * Real.log (q - 1)
  have ht : 0 ≤ t := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hexp : Real.exp (-t) = Real.sqrt ((2 - 1) / (q - 1)) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_div, Real.sqrt_eq_rpow,
      Real.inv_rpow hqm1_pos.le, ← Real.rpow_neg hqm1_pos.le,
      ← Real.exp_log (Real.rpow_pos_of_pos hqm1_pos _), Real.log_rpow hqm1_pos]
    congr 1; dsimp [t]; ring
  have hnelson := hypercontractivity_stdGaussian_mvPolynomial (σ := Fin N) (p := 2) (q := q)
    one_lt_two hq ht hexp.le (diagQuadPoly w)
  have hmehler : (fun x : EuclideanSpace ℝ (Fin N) ↦
      |stdGaussianMehler t (fun z ↦ MvPolynomial.eval z.ofLp (diagQuadPoly w)) x| ^ q) =
      fun x ↦ ((q - 1)⁻¹) ^ q * |Q x| ^ q := funext fun x ↦ by
    rw [stdGaussianMehler_diagQuad w ht x, eval_diagQuadPoly, abs_mul,
      abs_of_pos (Real.exp_pos _), Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _)]
    congr 2
    rw [show -2 * t = Real.log ((q - 1)⁻¹) by dsimp [t]; rw [Real.log_inv]; ring,
      Real.exp_log (inv_pos.mpr hqm1_pos)]
  have hrhs_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦
      |MvPolynomial.eval x.ofLp (diagQuadPoly w)| ^ (2 : ℝ)) = fun x ↦ Q x ^ 2 := funext fun x ↦ by
    rw [eval_diagQuadPoly, Real.rpow_two, sq_abs]
  rw [hmehler, hrhs_eq, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hqm1_pos.le) q)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (inv_nonneg.mpr hqm1_pos.le), mul_one_div_cancel hq0.ne',
    Real.rpow_one] at hnelson
  have hle : (∫ x, |Q x| ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (1 / q) ≤
      (q - 1) * (∫ x, Q x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (1 / (2 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hnelson hqm1_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hqm1_pos.ne', one_mul] at hmul
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hle hq0.le
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow hqm1_pos.le (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _), one_div_mul_eq_div] at hpow
  exact hpow

private lemma measurable_gridSample {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB_m : ∀ r t, Measurable (B r t))
    (h : ℝ) (N : ℕ) (θ α : ℝ) :
    Measurable fun ω ↦ gridSample h N (driftedMmfbmProcess θ α B) ω := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [gridSample_apply, driftedMmfbmProcess_apply, mmfbmProcess_apply]
  exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ hB_m r _))

/-- **Theorem 4.6**: strong consistency `θ̂^{(N)} → θ` almost surely as `N → ∞` for all
`H_r ∈ (0, 1)` and arbitrary `α : ℝ`. -/
theorem ae_tendsto_thetaHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) atTop (𝓝 θ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  by_cases hα : α = 0
  · subst hα
    refine .of_forall fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hgrid : gridSample h N (driftedMmfbmProcess θ 0 B) ω = θ • obsTimeVec h N := by
      ext i; simp [gridSample_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh.le]
    rw [hgrid, thetaHat_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← infoScalar_def,
      mul_div_cancel_right₀ _ (infoScalar_pos hh hm hH hN).ne']
  · have hHmax := maxHurst_mem_Ioo hm hH
    set Hmax := maxHurst H
    let γ : ℝ := (1 - Hmax) / 2
    have hγ : 0 < γ := by dsimp [γ]; linarith [hHmax.2]
    let q : ℝ := 2 / (1 - Hmax) + 1
    have hq2 : 2 ≤ q := by
      have hgt1 : 1 < 2 / (1 - Hmax) := by
        rw [one_lt_div (by linarith [hHmax.2])]; linarith [hHmax.1, hHmax.2]
      dsimp [q]; linarith
    have hq0 : 0 < q := by linarith
    have hq_exp : q * (γ + Hmax - 1) < -1 := by
      have hdiv : (2 / (1 - Hmax) + 1) * (-(1 - Hmax) / 2) = -1 - (1 - Hmax) / 2 := by
        field_simp [(by linarith [hHmax.2] : 1 - Hmax ≠ 0)]; ring
      rw [show γ + Hmax - 1 = -(1 - Hmax) / 2 by dsimp [γ]; ring]
      dsimp [q]; rw [hdiv]; linarith [hHmax.2]
    let E : ℕ → Set Ω := fun N ↦
      {ω | (N : ℝ) ^ (-γ) < |thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ|}
    let N₀ : ℕ := max 1 (Nat.ceil (1 / h))
    let C : ℝ := (q - 1) ^ (q / 2) * ((9 / 2 : ℝ) * m * α ^ 2 * h ^ (2 * Hmax - 2)) ^ (q / 2)
    have hprob_le : ∀ N : ℕ, N₀ ≤ N → P.real (E N) ≤ C * (N : ℝ) ^ (q * (γ + Hmax - 1)) := by
      intro N hN
      have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hNh : 1 ≤ (N : ℝ) * h := (div_le_iff₀ hh).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN))
      have hlaw := hasLaw_thetaHat_sub_centered hm hH hB hh hN1 θ α
      have hvar_eq : Var[fun ω ↦
          thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ; P] =
          thetaVariance h H N α := by
        rw [hlaw.variance_eq, variance_id_gaussianReal,
          Real.coe_toNNReal _ (thetaVariance_nonneg hh hm hH hN1 α)]
      have hvar_le : thetaVariance h H N α ≤
          (9 / 2 : ℝ) * m * α ^ 2 * h ^ (2 * Hmax - 2) * (N : ℝ) ^ (2 * Hmax - 2) := by
        calc thetaVariance h H N α
            ≤ (9 / 2 : ℝ) * m * α ^ 2 * ((N : ℝ) * h) ^ (2 * Hmax - 2) :=
              thetaVariance_le_maxHurst hh hm hH hN1 hNh α
          _ = _ := by rw [Real.mul_rpow hNpos.le hh.le]; ring
      have hpow_le := Real.rpow_le_rpow (thetaVariance_nonneg hh hm hH hN1 α) hvar_le
        (by positivity : 0 ≤ q / 2)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
        show (2 * Hmax - 2) * (q / 2) = q * (Hmax - 1) by ring] at hpow_le
      have hmom_le :
          ∫ ω, |thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ| ^ q ∂P ≤
            C * (N : ℝ) ^ (q * (Hmax - 1)) := by
        calc ∫ ω, |thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ| ^ q ∂P
            ≤ (q - 1) ^ (q / 2) * (thetaVariance h H N α) ^ (q / 2) := by
              simpa [hvar_eq] using hypercontractivity_gaussian_firstChaos hlaw hq2
          _ ≤ (q - 1) ^ (q / 2) * (((9 / 2 : ℝ) * m * α ^ 2 * h ^ (2 * Hmax - 2)) ^ (q / 2) *
                (N : ℝ) ^ (q * (Hmax - 1))) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (by linarith) _)
          _ = C * (N : ℝ) ^ (q * (Hmax - 1)) := by dsimp [C]; ring
      have hint_q : Integrable (fun ω ↦
          |thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ| ^ q) P := by
        simpa [Function.comp_def] using
          hlaw.integrable_comp (integrable_abs_rpow_gaussianReal hq0.le)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) q) hint_q ((N : ℝ) ^ (-q * γ))
      have hsub : E N ⊆ {ω | (N : ℝ) ^ (-q * γ) ≤
          |thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ| ^ q} := fun ω hω ↦ by
        have hlt := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) (le_of_lt hω) hq0.le
        rwa [← Real.rpow_mul hNpos.le, show -γ * q = -q * γ by ring] at hlt
      have hbound := (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
        (Real.rpow_nonneg hNpos.le _)).trans (hmarkov.trans hmom_le)
      have hdiv := div_le_div_of_nonneg_right hbound (Real.rpow_pos_of_pos hNpos (-q * γ)).le
      rwa [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hNpos (-q * γ)).ne', mul_div_assoc,
        ← Real.rpow_sub hNpos, show q * (Hmax - 1) - (-q * γ) = q * (γ + Hmax - 1) by ring] at hdiv
    have hsum : Summable (fun N : ℕ ↦ P.real (E N)) := by
      have hs : Summable (fun N : ℕ ↦ C * (N : ℝ) ^ (q * (γ + Hmax - 1))) :=
        (Real.summable_nat_rpow.mpr hq_exp).mul_left C
      rw [← summable_nat_add_iff N₀] at hs ⊢
      exact hs.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun k ↦ hprob_le (k + N₀) (by omega)
    have hae : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ E N := by
      rw [ae_iff]
      have hset : {ω | ¬ ∀ᶠ N in atTop, ω ∉ E N} = limsup E atTop := by
        ext ω
        simp only [Set.mem_ofPred_eq, not_eventually, not_not, Filter.frequently_atTop,
          Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
          Set.mem_iInter, Set.mem_iUnion, exists_prop, ge_iff_le]
      rw [hset]
      exact ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
    filter_upwards [hae] with ω hω
    have htend0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simpa only [Real.norm_eq_abs] using
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
        (.of_forall fun _ ↦ abs_nonneg _) (hω.mono fun N hN_not ↦ not_lt.mp hN_not)

/-- **Theorem 4.7**: strong consistency `α̂_N² → α²` almost surely as `N → ∞` for all
`H_r ∈ (0, 1)` and arbitrary `α : ℝ`. -/
theorem ae_tendsto_alphaSqHat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) (θ α : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) atTop (𝓝 (α ^ 2)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  by_cases hα : α = 0
  · subst hα
    refine .of_forall fun ω ↦ ?_
    rw [zero_pow two_ne_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hzu : gridSampleLp h N (driftedMmfbmProcess θ 0 B) ω - θ • obsTimeLp h N = (0 : ℝ) •
        gridSampleLp h N (mmfbmProcess B) ω := by
      ext i; simp [gridSampleLp_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh.le]
    have hc := (canon_alphaSqHat_eq hh hm hH hN (θ := θ) (α := (0 : ℝ)) hzu).1
    rw [gridSampleLp_def] at hc
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul :
        (N : ℝ) * alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ 0 B) ω) = 0 := by
      simpa using hc
    exact ((mul_eq_zero.mp hmul).resolve_left hN0).symm
  · let δ : ℝ := 1 / 4
    let E : ℕ → Set Ω := fun N ↦
      {ω | (N : ℝ) ^ (-δ) <
        |alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2|}
    let C : ℝ := 2 ^ 5 * α ^ 12 * (5 ^ 6 * 8 + 1)
    have hprob_le : ∀ N : ℕ, 2 ≤ N → P.real (E N) ≤ C * (N : ℝ) ^ (-3 / 2 : ℝ) := by
      intro N hN2
      have hN1 : 1 ≤ N := le_trans one_le_two hN2
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hNsub1 : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN2; linarith
      have : IsProbabilityMeasure (chiSquaredMeasure ((N : ℝ) - 1)) :=
        isProbabilityMeasure_chiSquaredMeasure hNsub1.le
      have hV := hasLaw_canonGaussianVec hm hH hB hh N
      have hP_symm : (canonProjMatrix h H N).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact canonProjMatrix_isSymm h H N
      let b := hP_symm.eigenvectorBasis
      let μ := hP_symm.eigenvalues
      let Q_std : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ∑ i : Fin N, μ i * (y i ^ 2 - 1)
      have hQ_eq (v : EuclideanSpace ℝ (Fin N)) :
          v.ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ v.ofLp) - ((N : ℝ) - 1) = Q_std (b.repr v) := by
        have hquad : v.ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ v.ofLp) =
            ∑ j : Fin N, μ j * (b.repr v j) ^ 2 := by
          have hlin : v.ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ v.ofLp) =
              ⟪v, (canonProjMatrix h H N).toEuclideanLin v⟫ := by
            rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
            change _ = ((canonProjMatrix h H N).toEuclideanLin v).ofLp ⬝ᵥ v.ofLp
            rw [dotProduct_comm]; rfl
          let c : Fin N → ℝ := fun j ↦ ⟪b j, v⟫
          have hv_sum : v = ∑ j : Fin N, c j • b j := (b.sum_repr' v).symm
          rw [hlin]
          conv_lhs => rw [hv_sum]
          simpa [c, μ, b, Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply] using
            hP_symm.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
        have htr : ∑ j : Fin N, μ j = (N : ℝ) - 1 := by
          have h1 := hP_symm.trace_pow_eq_sum_eigenvalues_pow 1
          simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at h1
          dsimp only [μ]
          rw [← h1, trace_canonProjMatrix hh hm hH hN1]
        dsimp only [Q_std]
        rw [hquad, ← htr, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hrepr_law : HasLaw (fun ω ↦ b.repr (canonGaussianVec H B (h := h) N ω))
          (stdGaussian (EuclideanSpace ℝ (Fin N))) P :=
        HasLaw.comp ⟨b.repr.continuous.measurable.aemeasurable, stdGaussian_map b.repr⟩ hV
      let Q_chi (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
        v.ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ v.ofLp)
      have hQ_chi_law : HasLaw (fun ω ↦ Q_chi (canonGaussianVec H B (h := h) N ω))
          (chiSquaredMeasure ((N : ℝ) - 1)) P := by
        have hnorm_eq : (fun ω ↦ Q_chi (canonGaussianVec H B (h := h) N ω)) =
            fun ω ↦ ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto
              (canonGaussianVec H B (h := h) N ω)‖ ^ 2 :=
          funext fun ω ↦ canonProjMatrix_quadForm_eq_norm_sq hh hm hH hN1 _
        have hdim : (Module.finrank ℝ (canonOrthSubmodule h H N) : ℝ) = (N : ℝ) - 1 := by
          rw [finrank_canonOrthSubmodule hh hm hH hN1]; exact Nat.cast_pred hN1
        rw [hnorm_eq, ← hdim]
        exact hV.norm_sq_orthogonalProjectionOnto_stdGaussian (canonOrthSubmodule h H N)
      let G_N : Ω → ℝ := fun ω ↦ Q_chi (canonGaussianVec H B (h := h) N ω) - ((N : ℝ) - 1)
      have hG_eq : G_N = fun ω ↦ Q_std (b.repr (canonGaussianVec H B (h := h) N ω)) :=
        funext fun ω ↦ hQ_eq _
      have hG_law2 : ∫ ω, G_N ω ^ 2 ∂P = 2 * ((N : ℝ) - 1) := by
        rw [show (fun ω ↦ G_N ω ^ 2) = (fun y : ℝ ↦ (y - ((N : ℝ) - 1)) ^ 2) ∘
              fun ω ↦ Q_chi (canonGaussianVec H B (h := h) N ω) from rfl,
          hQ_chi_law.integral_comp
            (by fun_prop : Continuous fun y : ℝ ↦ (y - _) ^ 2).aestronglyMeasurable]
        have hvar := variance_id_chiSquaredMeasure hNsub1.le
        rw [variance_eq_integral aemeasurable_id] at hvar
        simp only [id_eq, integral_id_chiSquaredMeasure hNsub1.le] at hvar
        exact hvar
      have hQ_std_var :
          ∫ y, Q_std y ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin N)) = 2 * ((N : ℝ) - 1) := by
        have hcomp := hrepr_law.integral_comp
          (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin N) ↦
            Q_std y ^ 2).aestronglyMeasurable
        have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ Q_std y ^ 2) ∘
            (fun ω ↦ b.repr (canonGaussianVec H B (h := h) N ω)) = fun ω ↦ G_N ω ^ 2 :=
          funext fun ω ↦ by dsimp only [Function.comp_apply]; rw [hG_eq]
        rw [← hcomp, hfun, hG_law2]
      have hG_mom : ∫ ω, |G_N ω| ^ 6 ∂P ≤ 5 ^ 6 * 8 * (N : ℝ) ^ 3 := by
        have hcont : Continuous Q_std := by dsimp [Q_std]; fun_prop
        have hrpow6 : (fun ω ↦ |G_N ω| ^ 6) =
            fun ω ↦ |Q_std (b.repr (canonGaussianVec H B (h := h) N ω))| ^ (6 : ℝ) := by
          ext ω; rw [hG_eq, ← Real.rpow_natCast]; norm_num
        change ∫ ω, |G_N ω| ^ 6 ∂P ≤ _
        rw [hrpow6]
        change ∫ ω, ((fun y : EuclideanSpace ℝ (Fin N) ↦ |Q_std y| ^ (6 : ℝ)) ∘
            fun ω ↦ b.repr (canonGaussianVec H B (h := h) N ω)) ω ∂P ≤ _
        rw [hrepr_law.integral_comp
          ((hcont.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable)]
        calc ∫ y, |Q_std y| ^ (6 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin N))
            ≤ (6 - 1 : ℝ) ^ (6 : ℝ) * (∫ y, Q_std y ^ 2 ∂stdGaussian _) ^ (6 / 2 : ℝ) :=
              hypercontractivity_diag_quad_stdGaussian μ (q := 6) (by norm_num)
          _ = 5 ^ 6 * (2 * ((N : ℝ) - 1)) ^ 3 := by
              rw [hQ_std_var, show (6 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              norm_num
          _ ≤ 5 ^ 6 * (2 * (N : ℝ)) ^ 3 := by
              have hle : 2 * ((N : ℝ) - 1) ≤ 2 * (N : ℝ) := by linarith
              gcongr
          _ = 5 ^ 6 * 8 * (N : ℝ) ^ 3 := by ring
      have hdiff_eq (ω : Ω) :
          alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2 =
            (α ^ 2 / N) * G_N ω - α ^ 2 / N := by
        have hzu : gridSampleLp h N (driftedMmfbmProcess θ α B) ω - θ • obsTimeLp h N =
            α • gridSampleLp h N (mmfbmProcess B) ω := by
          ext i; simp [gridSampleLp_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh.le]
        have hc := (canon_alphaSqHat_eq hh hm hH hN1 hzu).1
        rw [gridSampleLp_def] at hc
        change (N : ℝ) * alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) =
          α ^ 2 * Q_chi (canonGaussianVec H B (h := h) N ω) at hc
        have hdiv : alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) =
            (α ^ 2 / N) * Q_chi (canonGaussianVec H B (h := h) N ω) := by
          apply mul_left_cancel₀ hNpos.ne'
          rw [hc]; field_simp [hNpos.ne']
        dsimp only [G_N]; rw [hdiv]; field_simp [hNpos.ne']; ring
      have hpow6_ineq (a b : ℝ) : |a - b| ^ 6 ≤ 2 ^ 5 * (|a| ^ 6 + |b| ^ 6) := by
        have h1 : |a - b| ^ 6 ≤ (|a| + |b|) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub a b) 6
        have hconv := (convexOn_pow (𝕜 := ℝ) 6).2 (Set.mem_Ici.mpr (abs_nonneg a))
          (Set.mem_Ici.mpr (abs_nonneg b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        rw [show (1 / 2 * |a| + 1 / 2 * |b|) ^ 6 = (|a| + |b|) ^ 6 / 2 ^ 6 by ring] at hconv
        linarith
      have hint_G6 : Integrable (fun ω ↦ |G_N ω| ^ 6) P := by
        have hint_chi : Integrable (fun y : ℝ ↦ |y - ((N : ℝ) - 1)| ^ 6)
            (chiSquaredMeasure ((N : ℝ) - 1)) := by
          have h6 : Integrable (fun y : ℝ ↦ y ^ 6) (chiSquaredMeasure ((N : ℝ) - 1)) := by
            refine ((integrable_rpow_chiSquaredMeasure_iff hNsub1 6).mpr (by linarith)).congr ?_
            filter_upwards [ae_nonneg_chiSquaredMeasure ((N : ℝ) - 1)] with y _
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          refine ((h6.const_mul (2 ^ 5)).add
            (integrable_const (2 ^ 5 * ((N : ℝ) - 1) ^ 6))).mono' (by fun_prop) ?_
          filter_upwards [ae_nonneg_chiSquaredMeasure ((N : ℝ) - 1)] with y hy
          simp only [Pi.add_apply, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 6)]
          exact (hpow6_ineq y ((N : ℝ) - 1)).trans_eq (by
            rw [abs_of_nonneg hy, abs_of_nonneg hNsub1.le]; ring)
        simpa [G_N, Function.comp_def] using hQ_chi_law.integrable_comp hint_chi
      have hdiff_meas : Measurable (fun ω ↦
          |alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2| ^ 6) := by
        have hg := measurable_gridSample hB.measurable h N θ α
        have ha : Continuous (fun z : Fin N → ℝ ↦ alphaSqHat h H N z) := by
          simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
        exact (continuous_abs.measurable.comp
          ((ha.measurable.comp hg).sub measurable_const)).pow_const 6
      let dom : Ω → ℝ := fun ω ↦ 2 ^ 5 * ((α ^ 2 / N) ^ 6 * |G_N ω| ^ 6 + (α ^ 2 / N) ^ 6)
      have hdom_int : Integrable dom P := by
        have h0 := ((hint_G6.const_mul ((α ^ 2 / N) ^ 6)).add
          (integrable_const ((α ^ 2 / N) ^ 6))).const_mul (2 ^ 5)
        exact h0.congr (.of_forall fun ω ↦ rfl)
      have hdiff_int : Integrable (fun ω ↦
          |alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2| ^ 6) P := by
        refine hdom_int.mono' hdiff_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 6), hdiff_eq]
        dsimp only [dom]
        refine (hpow6_ineq _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg α) hNpos.le), mul_pow]
      have hmom_le :
          ∫ ω, |alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2| ^ 6 ∂P ≤
            C * (N : ℝ) ^ (-3 : ℝ) := by
        have hpt : ∀ ω,
            |alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2| ^ 6 ≤
              dom ω := fun ω ↦ by
          rw [hdiff_eq]
          dsimp only [dom]
          refine (hpow6_ineq _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg α) hNpos.le), mul_pow]
        have hi := integral_mono hdiff_int hdom_int hpt
        have hrhs_eq : ∫ ω, dom ω ∂P =
            2 ^ 5 * ((α ^ 2 / N) ^ 6 * ∫ ω, |G_N ω| ^ 6 ∂P + (α ^ 2 / N) ^ 6) := by
          dsimp only [dom]
          rw [integral_const_mul, integral_add (hint_G6.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
        have hi' := hi.trans_eq hrhs_eq
        have hN_pow : (N : ℝ) ^ (-3 : ℝ) = ((N : ℝ) ^ 3)⁻¹ := by
          rw [Real.rpow_neg hNpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hinv_le : ((N : ℝ) ^ 6)⁻¹ ≤ ((N : ℝ) ^ 3)⁻¹ := by
          have : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 :=
            pow_le_pow_right₀ (by linarith : 1 ≤ (N : ℝ)) (by norm_num)
          exact inv_anti₀ (pow_pos hNpos 3) this
        calc ∫ ω, |alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2| ^ 6 ∂P
            ≤ 2 ^ 5 * ((α ^ 2 / N) ^ 6 * ∫ ω, |G_N ω| ^ 6 ∂P + (α ^ 2 / N) ^ 6) := hi'
          _ ≤ 2 ^ 5 * ((α ^ 2 / N) ^ 6 * (5 ^ 6 * 8 * (N : ℝ) ^ 3) + (α ^ 2 / N) ^ 6) := by
              gcongr
          _ = 2 ^ 5 * α ^ 12 * (5 ^ 6 * 8 * ((N : ℝ) ^ 3)⁻¹ + ((N : ℝ) ^ 6)⁻¹) := by
              field_simp [hNpos.ne']
          _ ≤ 2 ^ 5 * α ^ 12 * (5 ^ 6 * 8 * ((N : ℝ) ^ 3)⁻¹ + ((N : ℝ) ^ 3)⁻¹) := by gcongr
          _ = C * (N : ℝ) ^ (-3 : ℝ) := by rw [hN_pow]; dsimp [C]; ring
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun ω ↦ pow_nonneg (abs_nonneg _) 6) hdiff_int ((N : ℝ) ^ (-3 / 2 : ℝ))
      have hsub : E N ⊆ {ω | (N : ℝ) ^ (-3 / 2 : ℝ) ≤
          |alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - α ^ 2| ^ 6} :=
        fun ω hω ↦ by
          have hlt := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) (le_of_lt hω)
            (by norm_num : (0 : ℝ) ≤ 6)
          rwa [← Real.rpow_mul hNpos.le, show -δ * 6 = -3 / 2 by dsimp [δ]; norm_num,
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlt
      have hbound := (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
        (Real.rpow_nonneg hNpos.le _)).trans (hmarkov.trans hmom_le)
      have hdiv := div_le_div_of_nonneg_right hbound (Real.rpow_pos_of_pos hNpos (-3 / 2 : ℝ)).le
      rwa [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hNpos (-3 / 2 : ℝ)).ne', mul_div_assoc,
        ← Real.rpow_sub hNpos, show (-3 : ℝ) - (-3 / 2) = -3 / 2 by norm_num] at hdiv
    have hsum : Summable (fun N : ℕ ↦ P.real (E N)) := by
      have hs : Summable (fun N : ℕ ↦ C * (N : ℝ) ^ (-3 / 2 : ℝ)) :=
        (Real.summable_nat_rpow.mpr (by norm_num)).mul_left C
      rw [← summable_nat_add_iff 2] at hs ⊢
      exact hs.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun k ↦ hprob_le (k + 2) (by omega)
    have hae : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ E N := by
      rw [ae_iff]
      have hset : {ω | ¬ ∀ᶠ N in atTop, ω ∉ E N} = limsup E atTop := by
        ext ω
        simp only [Set.mem_ofPred_eq, not_eventually, not_not, Filter.frequently_atTop,
          Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
          Set.mem_iInter, Set.mem_iUnion, exists_prop, ge_iff_le]
      rw [hset]
      exact ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
    filter_upwards [hae] with ω hω
    have htend0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by dsimp [δ]; norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simpa only [Real.norm_eq_abs] using
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
        (.of_forall fun _ ↦ abs_nonneg _) (hω.mono fun N hN_not ↦ not_lt.mp hN_not)

end HypercontractivityAndStrongConsistency

end Papers.arxiv_2609_16976
