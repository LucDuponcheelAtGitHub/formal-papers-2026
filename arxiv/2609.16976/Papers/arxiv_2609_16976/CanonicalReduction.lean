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

public import Papers.arxiv_2609_16976.Likelihood
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# MLE Bridge, Increment Formula, and Canonical Whitening Reduction

Bridge between the multi-mixed fBm drift/scale estimators and GLS / Gaussian profile MLE,
the `N = 1` counterexample to Theorem 3.1, the increment covariance GLS formula
(Proposition 3.3), and the `Γ_H^{-1/2}` canonical whitening reduction
(Lemma 3.4 and Remark 3.5) for `arXiv:2609.16976v1`.

## Main declarations

* `Papers.arxiv_2609_16976.quadResidual_thetaHat_fin_one`, `alphaSqHat_fin_one`,
  `tendsto_profileLogLik_fin_one`, `not_exists_maximizer_logLik_fin_one`: `N = 1`
  counterexample to Theorem 3.1.
* `Papers.arxiv_2609_16976.logLik_le_of_pos_alphaSqHat`,
  `logLik_eq_iff_of_pos_alphaSqHat`, `thetaHat_eq_glsEstimator_smul`: GLS optimality and unique
  maximization when `0 < α̂²` (Theorem 3.1, Remark 3.2).
* `Papers.arxiv_2609_16976.infoScalar_eq_incr`, `thetaHat_eq_incr`,
  `thetaHat_gridSample_eq_incr`: increment-form representations (Proposition 3.3).
* `Papers.arxiv_2609_16976.whitenMap`, `canonUnitVec`, `canonLineSubmodule`,
  `canonOrthSubmodule`, `canonProjMatrix`, `hasLaw_whitenMap_stdGaussian_modelLaw`,
  `hasLaw_whitenMap_modelLaw`, `canon_thetaHat_eq`, `canon_alphaSqHat_eq`: canonical whitening
  reduction (Lemma 3.4, Remark 3.5).

## Source correspondence

* Theorem 3.1 (`manuscript.tex:394`): counterexample at `N = 1` and pointwise
  global maximization when `0 < α̂²` (almost-sure positivity proved for `2 ≤ N` in `FiniteSample`).
* Remark 3.2 (`manuscript.tex:432`): `thetaHat_eq_glsEstimator_smul`.
* Proposition 3.3 (`manuscript.tex:449`): `infoScalar_eq_incr`, `thetaHat_eq_incr`.
* Lemma 3.4 & Remark 3.5 (`manuscript.tex:486-544`): `canon_thetaHat_eq`,
  `canon_alphaSqHat_eq`, `hasLaw_whitenMap_modelLaw`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal MatrixOrder NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section GLSAndIncrement

lemma glsGramMatrix_designMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    glsGramMatrix (mmfbmCovMatrix h H N) (designMatrix h N) =
      Matrix.of fun (_ _ : Fin 1) ↦ infoScalar h H N := by
  ext i j
  fin_cases i; fin_cases j
  rw [glsGramMatrix_def, infoScalar_def]
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    designMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma inv_of_fin_one_const {d : ℝ} (hd : d ≠ 0) :
    (Matrix.of fun (_ _ : Fin 1) ↦ d)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ d⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, hd]

theorem glsEstimator_designMatrix {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (z : Fin N → ℝ) :
    glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z 0 = thetaHat h H N z := by
  have hd : infoScalar h H N ≠ 0 := (infoScalar_pos hh hm hH hN).ne'
  rw [glsEstimator_def, glsDispersionMatrix_def, glsGramMatrix_designMatrix,
    inv_of_fin_one_const hd, thetaHat_def]
  simp [Matrix.mulVec, dotProduct, mul_comm, div_eq_mul_inv]

theorem glsResidualSq_designMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (z : Fin N → ℝ) (θ : ℝ) :
    glsResidualSq (mmfbmCovMatrix h H N) (designMatrix h N) z (fun _ ↦ θ) =
      quadResidual h H N z θ := by
  rw [glsResidualSq_def, quadResidual_def]
  have hmul : designMatrix h N *ᵥ (fun _ : Fin 1 ↦ θ) = θ • obsTimeVec h N := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul]

theorem quadResidual_thetaHat_eq_N_mul_alphaSqHat {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (z : Fin N → ℝ) :
    quadResidual h H N z (thetaHat h H N z) = (N : ℝ) * alphaSqHat h H N z := by
  have hΓ : (mmfbmCovMatrix h H N).PosDef := posDef_mmfbmCovMatrix hh hm hH N
  have hsymm : ((mmfbmCovMatrix h H N)⁻¹).IsSymm :=
    (Matrix.PosDef.inv hΓ).isHermitian.isSymm
  have hcross : z ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N) =
      obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z) := by
    conv_lhs => rw [dotProduct_comm z, ← hsymm.eq, Matrix.mulVec_transpose, ← dotProduct_mulVec]
  have hd : infoScalar h H N ≠ 0 := (infoScalar_pos hh hm hH hN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quadResidual_def, alphaSqHat_def, thetaHat_def]
  simp only [dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hcross, ← infoScalar_def]
  field_simp [hd, hN0]
  ring

theorem glsVarianceMLE_designMatrix {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (z : Fin N → ℝ) :
    glsVarianceMLE (mmfbmCovMatrix h H N) (designMatrix h N) z = alphaSqHat h H N z := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [glsVarianceMLE_def, Fintype.card_fin,
    show glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z =
      fun _ ↦ thetaHat h H N z from funext fun j ↦ by
        fin_cases j; exact glsEstimator_designMatrix hh hm hH hN z,
    glsResidualSq_designMatrix, quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z,
    ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

theorem logLik_eq_gaussianProfileLogLik (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (z : Fin N → ℝ) (θ s : ℝ) :
    logLik h H N z θ s =
      -((N : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * gaussianProfileLogLik (mmfbmCovMatrix h H N) (quadResidual h H N z θ) s := by
  rw [logLik_def, gaussianProfileLogLik_def, Fintype.card_fin]
  ring

/-- `Q(θ) = N α̂² + d_N (θ - θ̂)²` (`manuscript.tex:408-429`). -/
theorem quadResidual_eq_add_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (z : Fin N → ℝ) (θ : ℝ) :
    quadResidual h H N z θ =
      (N : ℝ) * alphaSqHat h H N z + infoScalar h H N * (θ - thetaHat h H N z) ^ 2 := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hF := injective_designMatrix_mulVec hh.ne' hN
  have hgls := glsResidualSq_eq_add_quadForm hΓ hF z (fun _ : Fin 1 ↦ θ)
  have hβhat : glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z =
      fun _ : Fin 1 ↦ thetaHat h H N z := funext fun j ↦ by
    fin_cases j; exact glsEstimator_designMatrix hh hm hH hN z
  rw [glsResidualSq_designMatrix, hβhat, glsResidualSq_designMatrix,
    quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z, glsGramMatrix_designMatrix] at hgls
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Pi.sub_apply, Matrix.of_apply] at hgls
  linarith

theorem quadResidual_thetaHat_le {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (z : Fin N → ℝ) (θ : ℝ) :
    quadResidual h H N z (thetaHat h H N z) ≤ quadResidual h H N z θ := by
  rw [quadResidual_eq_add_sq hh hm hH hN z θ,
    quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z]
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  linarith [mul_nonneg hd.le (sq_nonneg (θ - thetaHat h H N z))]

theorem quadResidual_eq_thetaHat_iff {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (z : Fin N → ℝ) (θ : ℝ) :
    quadResidual h H N z θ = quadResidual h H N z (thetaHat h H N z) ↔
      θ = thetaHat h H N z := by
  rw [quadResidual_eq_add_sq hh hm hH hN z θ,
    quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z]
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  constructor
  · intro heq
    have hmul : infoScalar h H N * (θ - thetaHat h H N z) ^ 2 = 0 := by linarith
    have hsq := (mul_eq_zero.mp hmul).resolve_left hd.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hθ; rw [hθ, sub_self]; ring

/-! ### `N = 1` counterexample and sharp `0 < α̂²` maximization (Theorem 3.1) -/

/-- **Counterexample to Theorem 3.1 at `N = 1`**: for any `z : Fin 1 → ℝ`, `z` is collinear
with `obsTimeVec h 1`, so `Q(θ̂) = 0`. -/
theorem quadResidual_thetaHat_fin_one {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (z : Fin 1 → ℝ) :
    quadResidual h H 1 z (thetaHat h H 1 z) = 0 := by
  have hz_col : z = (z 0 / h) • obsTimeVec h 1 := by
    ext i; fin_cases i
    simp [obsTimeVec_apply, hh.ne']
  have hθ : thetaHat h H 1 z = z 0 / h := by
    conv_lhs => rw [hz_col]
    rw [thetaHat_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← infoScalar_def]
    have hd : infoScalar h H 1 ≠ 0 := (infoScalar_pos hh hm hH le_rfl).ne'
    field_simp [hd]
  rw [quadResidual_def, hθ, ← hz_col, sub_self, Matrix.mulVec_zero, dotProduct_zero]

/-- At `N = 1`, `α̂² = 0 ∉ (0, ∞)` identically (`manuscript.tex:394`). -/
theorem alphaSqHat_fin_one {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (z : Fin 1 → ℝ) :
    alphaSqHat h H 1 z = 0 := by
  have hq := quadResidual_thetaHat_fin_one hh hm hH z
  rw [quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH le_rfl z] at hq
  simpa using hq

/-- At `N = 1`, the profile log-likelihood `s ↦ ℓ(θ̂, s; z)` diverges to `+∞` as `s → 0⁺`. -/
theorem tendsto_profileLogLik_fin_one {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (z : Fin 1 → ℝ) :
    Tendsto (fun s ↦ profileLogLik h H 1 z s) (𝓝[>] 0) atTop := by
  have hfn : (fun s ↦ profileLogLik h H 1 z s) = fun s ↦
      -((1 : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log (mmfbmCovMatrix h H 1).det +
        (-(1 / 2 : ℝ) * Real.log s) := by
    ext s
    rw [profileLogLik_def, logLik_def, quadResidual_thetaHat_fin_one hh hm hH z]
    push_cast
    ring
  rw [hfn]
  have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have hneg : Tendsto (fun s ↦ -(1 / 2 : ℝ) * Real.log s) (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.tendsto_atBot.mp hlog (-(2 * b))] with s hs
    linarith
  exact tendsto_const_nhds.add_atTop hneg

/-- **Sharp `N = 1` counterexample to Theorem 3.1**: for `N = 1`, the log-likelihood admits no
global maximizer on `ℝ × (0, ∞)`. -/
theorem not_exists_maximizer_logLik_fin_one {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (z : Fin 1 → ℝ) :
    ¬ ∃ (θ₀ s₀ : ℝ), 0 < s₀ ∧ ∀ θ s : ℝ, 0 < s → logLik h H 1 z θ s ≤ logLik h H 1 z θ₀ s₀ := by
  rintro ⟨θ₀, s₀, hs₀, hmax⟩
  have h1 : logLik h H 1 z (thetaHat h H 1 z) (s₀ / 2) ≤ logLik h H 1 z θ₀ s₀ :=
    hmax _ _ (half_pos hs₀)
  have hq0 : 0 ≤ quadResidual h H 1 z θ₀ := by
    rw [quadResidual_def]
    exact (posDef_mmfbmCovMatrix hh hm hH 1).inv.posSemidef.dotProduct_mulVec_nonneg _
  have hlog_lt : Real.log (s₀ / 2) < Real.log s₀ :=
    Real.log_lt_log (half_pos hs₀) (by linarith)
  rw [logLik_def, logLik_def, quadResidual_thetaHat_fin_one hh hm hH z] at h1
  have hterm : 0 ≤ (1 / (2 * s₀)) * quadResidual h H 1 z θ₀ :=
    mul_nonneg (by positivity) hq0
  linarith

/-- Global maximization of `logLik` on `ℝ × (0, ∞)` whenever `0 < α̂²(z)` (Theorem 3.1). -/
theorem logLik_le_of_pos_alphaSqHat {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {z : Fin N → ℝ} (hz : 0 < alphaSqHat h H N z) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    logLik h H N z θ s ≤ logLik h H N z (thetaHat h H N z) (alphaSqHat h H N z) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < quadResidual h H N z (thetaHat h H N z) := by
    rw [quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z]; positivity
  have hle_q := quadResidual_thetaHat_le hh hm hH hN z θ
  have h1 : logLik h H N z θ s ≤ logLik h H N z (thetaHat h H N z) s := by
    rw [logLik_def, logLik_def]
    have hmul : (1 / (2 * s)) * quadResidual h H N z (thetaHat h H N z) ≤
        (1 / (2 * s)) * quadResidual h H N z θ :=
      mul_le_mul_of_nonneg_left hle_q (by positivity)
    linarith
  have h2 : logLik h H N z (thetaHat h H N z) s ≤
      logLik h H N z (thetaHat h H N z) (alphaSqHat h H N z) := by
    rw [logLik_eq_gaussianProfileLogLik, logLik_eq_gaussianProfileLogLik]
    have hgls : 0 < glsResidualSq (mmfbmCovMatrix h H N) (designMatrix h N) z
        (glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z) := by
      have hβ : glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z =
          fun _ ↦ thetaHat h H N z := funext fun j ↦ by
        fin_cases j; exact glsEstimator_designMatrix hh hm hH hN z
      rw [hβ, glsResidualSq_designMatrix]
      exact hq_pos
    have hprof := gaussianProfileLogLik_le_glsVarianceMLE (mmfbmCovMatrix h H N)
      (designMatrix h N) z hgls hs
    have hβ : glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z =
        fun _ ↦ thetaHat h H N z := funext fun j ↦ by
      fin_cases j; exact glsEstimator_designMatrix hh hm hH hN z
    rw [hβ, glsResidualSq_designMatrix] at hprof
    rw [← glsVarianceMLE_designMatrix hh hm hH hN z]
    linarith
  exact h1.trans h2

/-- Uniqueness of the global maximizer `(θ̂, α̂²)` when `0 < α̂²(z)` (Theorem 3.1). -/
theorem logLik_eq_iff_of_pos_alphaSqHat {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {z : Fin N → ℝ} (hz : 0 < alphaSqHat h H N z) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    logLik h H N z θ s = logLik h H N z (thetaHat h H N z) (alphaSqHat h H N z) ↔
      θ = thetaHat h H N z ∧ s = alphaSqHat h H N z := by
  constructor
  · intro heq
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hq_pos : 0 < quadResidual h H N z (thetaHat h H N z) := by
      rw [quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z]; positivity
    have h1 : logLik h H N z θ s ≤ logLik h H N z (thetaHat h H N z) s := by
      rw [logLik_def, logLik_def]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (quadResidual_thetaHat_le hh hm hH hN z θ) (by positivity)) _
    have h2 : logLik h H N z (thetaHat h H N z) s ≤
        logLik h H N z (thetaHat h H N z) (alphaSqHat h H N z) :=
      logLik_le_of_pos_alphaSqHat hh hm hH hN hz (thetaHat h H N z) hs
    have heq1 : logLik h H N z θ s = logLik h H N z (thetaHat h H N z) s := by linarith
    have heq2 : logLik h H N z (thetaHat h H N z) s =
        logLik h H N z (thetaHat h H N z) (alphaSqHat h H N z) := by linarith
    have hθ : θ = thetaHat h H N z := by
      rw [logLik_def, logLik_def] at heq1
      have hmul : (1 / (2 * s)) * quadResidual h H N z θ =
          (1 / (2 * s)) * quadResidual h H N z (thetaHat h H N z) := by linarith
      have hq_eq := mul_left_cancel₀ (by positivity : (1 / (2 * s)) ≠ 0) hmul
      exact (quadResidual_eq_thetaHat_iff hh hm hH hN z θ).mp hq_eq
    have hs_eq : s = alphaSqHat h H N z := by
      have hβ : glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z =
          fun _ ↦ thetaHat h H N z := funext fun j ↦ by
        fin_cases j; exact glsEstimator_designMatrix hh hm hH hN z
      have hgls : 0 < glsResidualSq (mmfbmCovMatrix h H N) (designMatrix h N) z
          (glsEstimator (mmfbmCovMatrix h H N) (designMatrix h N) z) := by
        rw [hβ, glsResidualSq_designMatrix]; exact hq_pos
      rw [logLik_eq_gaussianProfileLogLik, logLik_eq_gaussianProfileLogLik] at heq2
      have hprof_eq : gaussianProfileLogLik (mmfbmCovMatrix h H N)
          (quadResidual h H N z (thetaHat h H N z)) s =
          gaussianProfileLogLik (mmfbmCovMatrix h H N)
            (quadResidual h H N z (thetaHat h H N z)) (alphaSqHat h H N z) := by linarith
      rw [← glsResidualSq_designMatrix, ← hβ,
        ← glsVarianceMLE_designMatrix hh hm hH hN z] at hprof_eq
      rw [← glsVarianceMLE_designMatrix hh hm hH hN z]
      exact (gaussianProfileLogLik_eq_glsVarianceMLE_iff (mmfbmCovMatrix h H N)
        (designMatrix h N) z hgls hs).mp hprof_eq
    exact ⟨hθ, hs_eq⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Remark 3.2**: `θ̂` equals the GLS estimator for any scaled covariance `α² Γ_H`,
hence does not depend on `α`. -/
theorem thetaHat_eq_glsEstimator_smul {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα : α ≠ 0) (z : Fin N → ℝ) :
    glsEstimator (α ^ 2 • mmfbmCovMatrix h H N) (designMatrix h N) z 0 = thetaHat h H N z := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hinv_smul : (α ^ 2 • mmfbmCovMatrix h H N)⁻¹ =
      (α ^ 2)⁻¹ • (mmfbmCovMatrix h H N)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα2.ne', one_smul,
      Matrix.nonsing_inv_mul _ hΓ.det_pos.ne'.isUnit]
  have hd : infoScalar h H N ≠ 0 := (infoScalar_pos hh hm hH hN).ne'
  have hgram : glsGramMatrix (α ^ 2 • mmfbmCovMatrix h H N) (designMatrix h N) =
      Matrix.of fun (_ _ : Fin 1) ↦ (α ^ 2)⁻¹ * infoScalar h H N := by
    rw [glsGramMatrix_def, hinv_smul, Matrix.mul_smul, Matrix.smul_mul, ← glsGramMatrix_def,
      glsGramMatrix_designMatrix]
    ext i j; fin_cases i; fin_cases j; simp
  rw [glsEstimator_def, glsDispersionMatrix_def, hgram,
    inv_of_fin_one_const (mul_ne_zero (inv_ne_zero hα2.ne') hd), hinv_smul, thetaHat_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.of_apply,
    Matrix.transpose_apply, designMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hpull_i (i : Fin N) :
      obsTimeVec h N i * ∑ j : Fin N, (α ^ 2)⁻¹ * (mmfbmCovMatrix h H N)⁻¹ i j * z j =
        (α ^ 2)⁻¹ * (obsTimeVec h N i * ∑ j : Fin N, (mmfbmCovMatrix h H N)⁻¹ i j * z j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpull : ∑ i : Fin N, obsTimeVec h N i * ∑ j : Fin N,
        (α ^ 2)⁻¹ * (mmfbmCovMatrix h H N)⁻¹ i j * z j =
      (α ^ 2)⁻¹ * ∑ i : Fin N, obsTimeVec h N i *
        ∑ j : Fin N, (mmfbmCovMatrix h H N)⁻¹ i j * z j := by
    simp_rw [hpull_i, ← Finset.mul_sum]
  rw [hpull]
  field_simp [hα2.ne', hd]

/-- Inverse factorization `Γ_H⁻¹ = A⁻ᵀ C_N⁻¹ A⁻¹` (`manuscript.tex:470`). -/
theorem inv_mmfbmCovMatrix_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    (mmfbmCovMatrix h H N)⁻¹ =
      (firstDiffMatrix N)ᵀ * (incrCovMatrix h H N)⁻¹ * firstDiffMatrix N := by
  have hH' : ∀ r, 0 < H r := fun r ↦ (isValidHurstVector_iff.mp hH r).1
  have hC := posDef_incrCovMatrix hh hm hH N
  refine Matrix.inv_eq_left_inv ?_
  rw [mmfbmCovMatrix_eq_cumSum_mul_incrCov hh.le hH' N]
  have hL : firstDiffMatrix N * cumSumMatrix N = 1 := firstDiffMatrix_mul_cumSumMatrix N
  have hRT : (cumSumMatrix N)ᵀ * (firstDiffMatrix N)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  calc ((firstDiffMatrix N)ᵀ * (incrCovMatrix h H N)⁻¹ * firstDiffMatrix N) *
        (cumSumMatrix N * incrCovMatrix h H N * (cumSumMatrix N)ᵀ)
      = (firstDiffMatrix N)ᵀ * ((incrCovMatrix h H N)⁻¹ * (firstDiffMatrix N * cumSumMatrix N) *
          incrCovMatrix h H N) * (cumSumMatrix N)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (firstDiffMatrix N)ᵀ * ((incrCovMatrix h H N)⁻¹ * incrCovMatrix h H N) *
          (cumSumMatrix N)ᵀ := by rw [hL, Matrix.mul_one]
    _ = (firstDiffMatrix N)ᵀ * (cumSumMatrix N)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit, Matrix.mul_one]
    _ = 1 := by rw [← Matrix.transpose_mul, cumSumMatrix_mul_firstDiffMatrix, Matrix.transpose_one]

/-- **Proposition 3.3**: `d_N = h² 1ᵀ C_N⁻¹ 1`. -/
theorem infoScalar_eq_incr {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    infoScalar h H N =
      h ^ 2 * (obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ obsUnitVec N)) := by
  rw [infoScalar_def, inv_mmfbmCovMatrix_eq hh hm hH N, ← Matrix.mulVec_mulVec,
    firstDiffMatrix_mulVec_obsTimeVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, firstDiffMatrix_mulVec_obsTimeVec,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- **Proposition 3.3**: increment formula for `θ̂`. -/
theorem thetaHat_eq_incr {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (z : Fin N → ℝ) :
    thetaHat h H N z =
      (obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ (firstDiffMatrix N *ᵥ z))) /
        (h * (obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ obsUnitVec N))) := by
  have hnum : obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z) =
      h * (obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ (firstDiffMatrix N *ᵥ z))) := by
    rw [inv_mmfbmCovMatrix_eq hh hm hH N, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      firstDiffMatrix_mulVec_obsTimeVec, smul_dotProduct, smul_eq_mul]
  rw [thetaHat_def, hnum, infoScalar_eq_incr hh hm hH N]
  have hpow : h ^ 2 = h * h := sq h
  rw [hpow, mul_assoc, mul_div_mul_left _ _ hh.ne']

/-- When `X 0 ω = 0`, `h θ̂` coincides with the GLS estimator of the common mean of increments
`gridIncr h N X ω` with covariance `C_N` (Proposition 3.3, `manuscript.tex:458-460`). -/
theorem thetaHat_gridSample_eq_incr {Ω : Type*} {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : X 0 ω = 0) :
    h * thetaHat h H N (gridSample h N X ω) =
      glsEstimator (incrCovMatrix h H N)
        (Matrix.of fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ)) (gridIncr h N X ω) 0 := by
  have hdiff : firstDiffMatrix N *ᵥ gridSample h N X ω = gridIncr h N X ω := by
    rw [← cumSumMatrix_mulVec_gridIncr h N h0, Matrix.mulVec_mulVec,
      firstDiffMatrix_mul_cumSumMatrix, Matrix.one_mulVec]
  have hC := posDef_incrCovMatrix hh hm hH N
  have h1ne : obsUnitVec N ≠ 0 := fun heq ↦ by
    have hzero := congrFun heq ⟨0, hN⟩
    simp [obsUnitVec_apply] at hzero
  have hd_incr : obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ obsUnitVec N) ≠ 0 :=
    (hC.inv.dotProduct_mulVec_pos h1ne).ne'
  have hgram : glsGramMatrix (incrCovMatrix h H N)
      (Matrix.of fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ)) =
      Matrix.of fun (_ _ : Fin 1) ↦
        obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ obsUnitVec N) := by
    ext i j; fin_cases i; fin_cases j
    rw [glsGramMatrix_def]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, obsUnitVec_apply, one_mul, mul_one]
    exact Finset.sum_comm
  rw [thetaHat_eq_incr hh hm hH N, hdiff, glsEstimator_def, glsDispersionMatrix_def, hgram,
    inv_of_fin_one_const hd_incr]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.of_apply,
    Matrix.transpose_apply, obsUnitVec_apply, one_mul]
  field_simp [hh.ne', hd_incr]

end GLSAndIncrement

/-! ### Canonical whitening reduction (Lemma 3.4, Remark 3.5) -/

section CanonicalReduction

/-- Canonical whitening linear map `z ↦ Γ_H^{-1/2} z` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def whitenMap (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt (mmfbmCovMatrix h H N))⁻¹)

lemma whitenMap_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    whitenMap h H N = Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt (mmfbmCovMatrix h H N))⁻¹) := by
  rfl

/-- Canonical unit vector `a = Γ_H^{-1/2} T / √d_N` (Lemma 3.4). -/
noncomputable def canonUnitVec (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  (Real.sqrt (infoScalar h H N))⁻¹ • whitenMap h H N (obsTimeLp h N)

lemma canonUnitVec_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    canonUnitVec h H N = (Real.sqrt (infoScalar h H N))⁻¹ • whitenMap h H N (obsTimeLp h N) := by
  rfl

/-- One-dimensional subspace `ℝ ∙ a` spanned by `canonUnitVec`. -/
noncomputable def canonLineSubmodule (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  ℝ ∙ canonUnitVec h H N

lemma canonLineSubmodule_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    canonLineSubmodule h H N = ℝ ∙ canonUnitVec h H N := by rfl

/-- Orthogonal complement `(ℝ ∙ a)ᗮ` of `canonLineSubmodule`. -/
noncomputable def canonOrthSubmodule (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (canonLineSubmodule h H N)ᗮ

lemma canonOrthSubmodule_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    canonOrthSubmodule h H N = (canonLineSubmodule h H N)ᗮ := by rfl

/-- Orthogonal projection matrix `P = I_N - a aᵀ` onto `a^⊥` (Lemma 3.4). -/
noncomputable def canonProjMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.vecMulVec (canonUnitVec h H N).ofLp (canonUnitVec h H N).ofLp

lemma canonProjMatrix_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    canonProjMatrix h H N =
      1 - Matrix.vecMulVec (canonUnitVec h H N).ofLp (canonUnitVec h H N).ofLp := by rfl

private lemma obsTimeLp_ofLp (h : ℝ) (N : ℕ) :
    (obsTimeLp h N).ofLp = obsTimeVec h N := by
  ext i; exact obsTimeLp_apply h N i

private lemma vecMulVec_mulVec {n : Type*} [Fintype n] (x y z : n → ℝ) :
    Matrix.vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem inner_whitenMap_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪whitenMap h H N x, whitenMap h H N y⟫ =
      x.ofLp ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ y.ofLp) := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  set M := (CFC.sqrt (mmfbmCovMatrix h H N))⁻¹
  have hM_symm : Mᵀ = M := hΓ.inv_cfc_sqrt_transpose
  have hM_mul : M * M = (mmfbmCovMatrix h H N)⁻¹ := by
    simpa [M, hM_symm] using hΓ.inv_cfc_sqrt_mul_transpose
  have hx : (whitenMap h H N x).ofLp = M *ᵥ x.ofLp := by
    rw [whitenMap_def, Matrix.toEuclideanCLM_apply]; rfl
  have hy : (whitenMap h H N y).ofLp = M *ᵥ y.ofLp := by
    rw [whitenMap_def, Matrix.toEuclideanCLM_apply]; rfl
  rw [PiLp.inner_apply, hx, hy]
  simp only [RCLike.inner_apply, conj_trivial]
  change (M *ᵥ y.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = x.ofLp ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ y.ofLp)
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, Matrix.mulVec_mulVec, hM_mul,
    dotProduct_comm _ x.ofLp]

/-- **Lemma 3.4**: `‖a‖ = 1` when `N ≥ 1`. -/
theorem norm_canonUnitVec {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    ‖canonUnitVec h H N‖ = 1 := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hsq : ‖canonUnitVec h H N‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, canonUnitVec_def, real_inner_smul_left,
      real_inner_smul_right, inner_whitenMap_eq hh hm hH, obsTimeLp_ofLp, ← infoScalar_def]
    have hsq_r : (Real.sqrt (infoScalar h H N))⁻¹ * (Real.sqrt (infoScalar h H N))⁻¹ =
        (infoScalar h H N)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hd.le]
    rw [← mul_assoc, hsq_r, inv_mul_cancel₀ hd.ne']
  nlinarith [norm_nonneg (canonUnitVec h H N)]

private lemma dotProduct_canonUnitVec_self {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    (canonUnitVec h H N).ofLp ⬝ᵥ (canonUnitVec h H N).ofLp = 1 := by
  have hnorm := norm_canonUnitVec hh hm hH hN
  have hsq : ‖canonUnitVec h H N‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
  simpa [dotProduct, RCLike.inner_apply, conj_trivial, sq] using hsq

theorem canonUnitVec_ne_zero {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    canonUnitVec h H N ≠ 0 := by
  intro h0
  have h1 := norm_canonUnitVec hh hm hH hN
  rw [h0, norm_zero] at h1
  norm_num at h1

theorem finrank_canonLineSubmodule {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (canonLineSubmodule h H N) = 1 := by
  rw [canonLineSubmodule_def]
  exact finrank_span_singleton (canonUnitVec_ne_zero hh hm hH hN)

theorem finrank_canonOrthSubmodule {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (canonOrthSubmodule h H N) = N - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (canonLineSubmodule h H N)
  rw [finrank_canonLineSubmodule hh hm hH hN, finrank_euclideanSpace_fin,
    ← canonOrthSubmodule_def] at hsum
  omega

theorem canonProjMatrix_isSymm (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    (canonProjMatrix h H N).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [canonProjMatrix_def, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

theorem canonProjMatrix_mul_self {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    canonProjMatrix h H N * canonProjMatrix h H N = canonProjMatrix h H N := by
  have ha1 := dotProduct_canonUnitVec_self hh hm hH hN
  have hvv : Matrix.vecMulVec (canonUnitVec h H N).ofLp (canonUnitVec h H N).ofLp *
      Matrix.vecMulVec (canonUnitVec h H N).ofLp (canonUnitVec h H N).ofLp =
      Matrix.vecMulVec (canonUnitVec h H N).ofLp (canonUnitVec h H N).ofLp := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply]
    have hf : (∑ k : Fin N, ((canonUnitVec h H N).ofLp r * (canonUnitVec h H N).ofLp k) *
        ((canonUnitVec h H N).ofLp k * (canonUnitVec h H N).ofLp c)) =
        (canonUnitVec h H N).ofLp r * (canonUnitVec h H N).ofLp c *
          ((canonUnitVec h H N).ofLp ⬝ᵥ (canonUnitVec h H N).ofLp) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hf, ha1, mul_one]
  rw [canonProjMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hvv]
  abel_nf

theorem canonProjMatrix_mulVec_canonUnitVec {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    canonProjMatrix h H N *ᵥ (canonUnitVec h H N).ofLp = 0 := by
  have ha1 := dotProduct_canonUnitVec_self hh hm hH hN
  rw [canonProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec,
    ha1, one_smul, sub_self]

theorem trace_canonProjMatrix {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    (canonProjMatrix h H N).trace = (N : ℝ) - 1 := by
  have ha1 := dotProduct_canonUnitVec_self hh hm hH hN
  rw [canonProjMatrix_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have htr : (Matrix.vecMulVec (canonUnitVec h H N).ofLp (canonUnitVec h H N).ofLp).trace = 1 := by
    simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using ha1
  rw [htr]

theorem canonOrthSubmodule_proj_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (v : EuclideanSpace ℝ (Fin N)) :
    ((canonOrthSubmodule h H N).orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin N)) =
      v - ⟪canonUnitVec h H N, v⟫ • canonUnitVec h H N := by
  have ha1 : ‖canonUnitVec h H N‖ = 1 := norm_canonUnitVec hh hm hH hN
  rw [canonOrthSubmodule_def, Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk]
  congr 1
  rw [canonLineSubmodule_def, Submodule.starProjection_unit_singleton ℝ ha1]

theorem canonProjMatrix_quadForm_eq_norm_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (v : EuclideanSpace ℝ (Fin N)) :
    v.ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ v.ofLp) =
      ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto v‖ ^ 2 := by
  have ha1 : ‖canonUnitVec h H N‖ = 1 := norm_canonUnitVec hh hm hH hN
  have hcoe : ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto v‖ ^ 2 =
      ‖v - ⟪canonUnitVec h H N, v⟫ • canonUnitVec h H N‖ ^ 2 := by
    rw [← Submodule.norm_coe, canonOrthSubmodule_proj_eq hh hm hH hN v]
  rw [hcoe, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm v (canonUnitVec h H N)]
  simp only [real_inner_self_eq_norm_sq, ha1, one_pow, mul_one]
  rw [PiLp.inner_apply, canonProjMatrix_def, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dotProduct, sq]
  have h2 : ∑ i : Fin N, ⟪v.ofLp i, (canonUnitVec h H N).ofLp i⟫ =
      (canonUnitVec h H N).ofLp ⬝ᵥ v.ofLp := by
    simp [dotProduct, RCLike.inner_apply, mul_comm]
  rw [h1, h2, dotProduct_comm v.ofLp (canonUnitVec h H N).ofLp]
  ring

/-- Canonical whitening law under `N(0, Γ_H)`: `whitenMap Z ~ stdGaussian`. -/
theorem hasLaw_whitenMap_stdGaussian_of_zero {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    HasLaw (whitenMap h H N) (stdGaussian (EuclideanSpace ℝ (Fin N))) (modelLaw h H N 0 1) := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  refine ⟨(whitenMap h H N).continuous.measurable.aemeasurable, ?_⟩
  rw [modelLaw_def, zero_smul, one_pow, one_smul]
  let L : Matrix (Fin N) (Fin N) ℝ := (CFC.sqrt (mmfbmCovMatrix h H N))⁻¹
  have hL : (whitenMap h H N : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fun x ↦ L.toEuclideanLin x + 0 := by
    ext x i
    rw [whitenMap_def, Matrix.toEuclideanCLM_apply, add_zero]
  rw [hL, TauCeti.Probability.map_affine_multivariateGaussian 0 hΓ.posSemidef L 0,
    map_zero, add_zero, hΓ.inv_cfc_sqrt_transpose, hΓ.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt,
    multivariateGaussian_zero_one]

/-- Whitening `V = α⁻¹ • whitenMap (Z - θ T)` has law `stdGaussian` under `modelLaw` (`α ≠ 0`). -/
theorem hasLaw_whitenMap_stdGaussian_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    HasLaw (fun z ↦ α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N))
      (stdGaussian (EuclideanSpace ℝ (Fin N))) (modelLaw h H N θ α) := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  let V_fun : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ α⁻¹ • whitenMap h H N (z - θ • obsTimeLp h N)
  have hV_meas : Measurable V_fun := by fun_prop
  refine ⟨hV_meas.aemeasurable, ?_⟩
  let L : Matrix (Fin N) (Fin N) ℝ := α⁻¹ • (CFC.sqrt (mmfbmCovMatrix h H N))⁻¹
  let c : EuclideanSpace ℝ (Fin N) := -(θ • L.toEuclideanLin (obsTimeLp h N))
  have hV_eq : V_fun = fun x ↦ L.toEuclideanLin x + c := by
    ext z i
    have hL_ofLp : ∀ x : EuclideanSpace ℝ (Fin N),
        (L.toEuclideanLin x).ofLp i = α⁻¹ * ((whitenMap h H N x).ofLp i) := fun x ↦ by
      change (L *ᵥ x.ofLp) i = α⁻¹ * ((whitenMap h H N x).ofLp i)
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, whitenMap_def,
        Matrix.toEuclideanCLM_apply]
      rfl
    have hsub : (whitenMap h H N (z - θ • obsTimeLp h N)).ofLp i =
        (whitenMap h H N z).ofLp i - θ * (whitenMap h H N (obsTimeLp h N)).ofLp i := by
      rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [V_fun, c, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      hL_ofLp, hsub]
    ring
  change Measure.map V_fun _ = _
  rw [modelLaw_def, hV_eq,
    TauCeti.Probability.map_affine_multivariateGaussian (θ • obsTimeLp h N)
      (hΓ.posSemidef.smul (sq_nonneg α)) L c]
  have hmean : L.toEuclideanLin (θ • obsTimeLp h N) + c = 0 := by
    rw [map_smul]; simp [c]
  have hcov : L * (α ^ 2 • mmfbmCovMatrix h H N) * Lᵀ = 1 := by
    have hT : Lᵀ = α⁻¹ • (CFC.sqrt (mmfbmCovMatrix h H N))⁻¹ := by
      simp [L, Matrix.transpose_smul, hΓ.inv_cfc_sqrt_transpose]
    rw [hT]
    simp only [L, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hΓ.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]
    have hcoeff : α⁻¹ * (α ^ 2 * α⁻¹) = 1 := by field_simp [hα]
    rw [hcoeff, one_smul]
  rw [hmean, hcov, multivariateGaussian_zero_one]

/-- **Remark 3.5**: `V_Z = Γ_H^{-1/2} Z ~ N(θ √d_N a, α² I_N)` under `modelLaw h H N θ α`. -/
theorem hasLaw_whitenMap_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ α : ℝ) :
    HasLaw (whitenMap h H N)
      (multivariateGaussian ((θ * Real.sqrt (infoScalar h H N)) • canonUnitVec h H N)
        (α ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)))
      (modelLaw h H N θ α) := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  refine ⟨(whitenMap h H N).continuous.measurable.aemeasurable, ?_⟩
  let L : Matrix (Fin N) (Fin N) ℝ := (CFC.sqrt (mmfbmCovMatrix h H N))⁻¹
  have hL : (whitenMap h H N : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fun x ↦ L.toEuclideanLin x + 0 := by
    ext x i; rw [whitenMap_def, Matrix.toEuclideanCLM_apply, add_zero]
  rw [modelLaw_def, hL,
    TauCeti.Probability.map_affine_multivariateGaussian (θ • obsTimeLp h N)
      (hΓ.posSemidef.smul (sq_nonneg α)) L 0,
    add_zero, map_smul, canonUnitVec_def, whitenMap_def, Matrix.toEuclideanCLM_apply,
    smul_smul, show θ * Real.sqrt (infoScalar h H N) * (Real.sqrt (infoScalar h H N))⁻¹ = θ by
      field_simp [(Real.sqrt_pos.mpr hd).ne']]
  simp only [L, Matrix.mul_smul, Matrix.smul_mul, hΓ.inv_cfc_sqrt_transpose,
    hΓ.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]

/-- **Lemma 3.4 (part 1)**: `θ̂ - θ = α ⟪a, V⟫ / √d_N` where
`Z - θ T = α U` and `V = Γ_H^{-1/2} U`. -/
theorem canon_thetaHat_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {z u : EuclideanSpace ℝ (Fin N)} {θ α : ℝ} (hzu : z - θ • obsTimeLp h N = α • u) :
    thetaHat h H N z.ofLp - θ =
      α * ⟪canonUnitVec h H N, whitenMap h H N u⟫ / Real.sqrt (infoScalar h H N) := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hsub : thetaHat h H N z.ofLp - θ =
      (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - θ • obsTimeVec h N))) /
        infoScalar h H N := by
    rw [thetaHat_def, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← infoScalar_def]
    field_simp [hd.ne']
  have hzu_lp : z.ofLp - θ • obsTimeVec h N = α • u.ofLp := by
    ext i; have hi := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w.ofLp i) hzu; simpa using hi
  have hinner : ⟪canonUnitVec h H N, whitenMap h H N u⟫ =
      (Real.sqrt (infoScalar h H N))⁻¹ *
        (obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ u.ofLp)) := by
    rw [canonUnitVec_def, real_inner_smul_left, inner_whitenMap_eq hh hm hH N, obsTimeLp_ofLp]
  rw [hsub, hzu_lp, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hinner]
  have hsq : Real.sqrt (infoScalar h H N) ^ 2 = infoScalar h H N := Real.sq_sqrt hd.le
  field_simp [hd.ne', (Real.sqrt_pos.mpr hd).ne']
  rw [hsq]

/-- **Lemma 3.4 (part 2)**: `N α̂² = α² (Vᵀ P V) = α² ‖proj_{a^⊥}(V)‖²`
where `Z - θ T = α U` and `V = Γ_H^{-1/2} U`. -/
theorem canon_alphaSqHat_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {z u : EuclideanSpace ℝ (Fin N)} {θ α : ℝ} (hzu : z - θ • obsTimeLp h N = α • u) :
    (N : ℝ) * alphaSqHat h H N z.ofLp =
        α ^ 2 * ((whitenMap h H N u).ofLp ⬝ᵥ
          (canonProjMatrix h H N *ᵥ (whitenMap h H N u).ofLp)) ∧
      ((whitenMap h H N u).ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ (whitenMap h H N u).ofLp)) =
        ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto (whitenMap h H N u)‖ ^ 2 := by
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN
  have hproj_norm := canonProjMatrix_quadForm_eq_norm_sq hh hm hH hN (whitenMap h H N u)
  refine ⟨?_, hproj_norm⟩
  rw [← quadResidual_thetaHat_eq_N_mul_alphaSqHat hh hm hH hN z.ofLp, quadResidual_def]
  have hdiff : z - thetaHat h H N z.ofLp • obsTimeLp h N =
      α • u - (thetaHat h H N z.ofLp - θ) • obsTimeLp h N := by
    rw [← hzu]; module
  have hw_eq : whitenMap h H N (z - thetaHat h H N z.ofLp • obsTimeLp h N) =
      α • (whitenMap h H N u - ⟪canonUnitVec h H N, whitenMap h H N u⟫ • canonUnitVec h H N) := by
    rw [hdiff, map_sub, map_smul, map_smul, canon_thetaHat_eq hh hm hH hN hzu]
    have hT : whitenMap h H N (obsTimeLp h N) =
        Real.sqrt (infoScalar h H N) • canonUnitVec h H N := by
      rw [canonUnitVec_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd).ne', one_smul]
    rw [hT, smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd).ne', mul_smul, ← smul_sub]
  have hvec : (z - thetaHat h H N z.ofLp • obsTimeLp h N).ofLp =
      z.ofLp - thetaHat h H N z.ofLp • obsTimeVec h N := by
    ext i; simp [obsTimeLp_apply]
  have hnorm_q :
      (z.ofLp - thetaHat h H N z.ofLp • obsTimeVec h N) ⬝ᵥ
          ((mmfbmCovMatrix h H N)⁻¹ *ᵥ (z.ofLp - thetaHat h H N z.ofLp • obsTimeVec h N)) =
        ‖whitenMap h H N (z - thetaHat h H N z.ofLp • obsTimeLp h N)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_whitenMap_eq hh hm hH N, hvec]
  have horth :
      ‖whitenMap h H N u - ⟪canonUnitVec h H N, whitenMap h H N u⟫ • canonUnitVec h H N‖ ^ 2 =
        ‖(canonOrthSubmodule h H N).orthogonalProjectionOnto (whitenMap h H N u)‖ ^ 2 := by
    rw [← Submodule.norm_coe, canonOrthSubmodule_proj_eq hh hm hH hN]
  rw [hnorm_q, hw_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, horth, ← hproj_norm]

end CanonicalReduction

end Papers.arxiv_2609_16976
