

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.NormSubgaussianVector.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2609_12765.Descent
public import Papers.arxiv_2609_12765.Federated
public import Papers.arxiv_2609_12765.SgdNoise

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Counterexamples for Literal Statement Discrepancies

Concrete counterexamples establishing why two printed statement discrepancies in Feng Zhu,
Robert W. Heath Jr., and Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates*
(`arXiv:2609.12765v1`, `main_v4.tex`) require the proof-aligned repairs formalized in
`SgdNoise.lean` and `BatchedSgd.lean` (for the Assumption 7 pairwise-independence counterexample,
see `Papers/arxiv_2609_12765/FederatedErrata.lean`):

1. **Theorem 2 (`main_v4.tex:552–568`)**: the printed statement writes `α ≤ 1 / (2 * L)` for
   `K = √T`, whereas line 563 of the proof selects `α = 1 / (2 * L)`. For every fixed `c : ℝ`,
   taking `d = 1`, `f x = ‖x‖ ^ 2 / 2`, `g x _ = x`, `L = σ = 1`, `T = 100`, `K = H = 10`,
   `δ = 1 / 2`, `α = 1 / 1000`, `x₀ = 10 * (|c| + 1)` on an i.i.d. Rademacher process satisfies
   all standing and local assumptions while failing the stated bound with probability `1`
   (`Optimization.not_batchedSgd_nonconvex_le_stepsize`).
2. **Lemma 2 (`main_v4.tex:352–357, 374`)**: Eq. (9) prints `∀ t ≥ 0`, whereas Eq. (2)
   (`main_v4.tex:283–285`) restricts online SGD to the finite horizon `t = 0, ..., T - 1` and line
   374 of the proof union-bounds over `T` iterations. Under an unbiased, i.i.d., unbounded
   norm-sub-Gaussian gradient oracle on `f x = ‖x‖ ^ 2 / 2`, the infinite-horizon event
   `∀ t : ℕ, ‖e_t‖ ^ 2 ≤ σ ^ 2 * log (T * exp 1 / δ)` has probability `0 < 1 - δ`
   (`Optimization.not_sgd_noise_sq_norm_forall_nat`).

## Main declarations

* **Theorem 2 small-step-size counterexample**: `Optimization.rademacherStreamMeasure`,
  `Optimization.rademacherCoord`, `Optimization.nonconvexQuadObj`, `Optimization.exactGradOracle`,
  `Optimization.smallStepsizeInit`,
  `Optimization.batchedSgd_nonconvex_small_stepsize_counterexample`,
  `Optimization.not_batchedSgd_nonconvex_le_stepsize`.
* **Lemma 2 infinite-horizon counterexample**: `Optimization.geoSignPMF`,
  `Optimization.geoSignStreamMeasure`, `Optimization.geoSignCoord`,
  `Optimization.unboundedGradOracle`, `Optimization.sgd_noise_sq_norm_forall_nat_counterexample`,
  `Optimization.not_sgd_noise_sq_norm_forall_nat`.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v1`):

* Theorem 2 / Eq. (26) / Eq. (27) (`main_v4.tex:552–568`):
  `Optimization.batchedSgd_nonconvex_small_stepsize_counterexample`,
  `Optimization.not_batchedSgd_nonconvex_le_stepsize`.
* Lemma 2 / Eq. (9) (`main_v4.tex:352–357, 374`) and Eq. (2) (`main_v4.tex:283–285`):
  `Optimization.sgd_noise_sq_norm_forall_nat_counterexample`,
  `Optimization.not_sgd_noise_sq_norm_forall_nat`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2609_12765.Optimization

/-! ### Concrete one-dimensional quadratic problem model -/

section CounterexampleModel

/-- Countable product of independent Rademacher laws on `ℕ → ℝ`. -/
@[expose] def rademacherStreamMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)

/-- Defining formula for `Optimization.rademacherStreamMeasure`. -/
theorem rademacherStreamMeasure_def :
    rademacherStreamMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) := rfl

/-- `Optimization.rademacherStreamMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRademacherStreamMeasure :
    IsProbabilityMeasure rademacherStreamMeasure := by
  rw [rademacherStreamMeasure_def]
  infer_instance

/-- Coordinate projection `ω ↦ ω t` on `ℕ → ℝ`. -/
@[expose] def rademacherCoord (t : ℕ) (ω : ℕ → ℝ) : ℝ := ω t

/-- Defining formula for `Optimization.rademacherCoord`. -/
theorem rademacherCoord_def (t : ℕ) : rademacherCoord t = fun ω ↦ ω t := rfl

/-- Evaluation of `Optimization.rademacherCoord` at `t` and `ω`. -/
@[simp, grind =]
theorem rademacherCoord_apply (t : ℕ) (ω : ℕ → ℝ) : rademacherCoord t ω = ω t := rfl

/-- Smooth quadratic objective `x ↦ ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def nonconvexQuadObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖x‖ ^ 2 / 2

/-- Defining formula for `Optimization.nonconvexQuadObj`. -/
theorem nonconvexQuadObj_def :
    nonconvexQuadObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 := rfl

/-- Evaluation of `Optimization.nonconvexQuadObj` at `x`. -/
@[simp, grind =]
theorem nonconvexQuadObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    nonconvexQuadObj x = ‖x‖ ^ 2 / 2 := rfl

/-- Exact-gradient deterministic oracle `g x _ = x` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def exactGradOracle (x : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 1) := x

/-- Defining formula for `Optimization.exactGradOracle`. -/
theorem exactGradOracle_def :
    exactGradOracle = fun (x : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ x := rfl

/-- Evaluation of `Optimization.exactGradOracle` at `(x, ξ)`. -/
@[simp, grind =]
theorem exactGradOracle_apply (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    exactGradOracle x ξ = x := rfl

/-- Initial iterate `WithLp.toLp 2 (fun _ : Fin 1 ↦ 10 * (|c| + 1))` parameterized by `c : ℝ`. -/
@[expose] def smallStepsizeInit (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ 10 * (|c| + 1))

/-- Defining formula for `Optimization.smallStepsizeInit`. -/
theorem smallStepsizeInit_def (c : ℝ) :
    smallStepsizeInit c = WithLp.toLp 2 (fun _ : Fin 1 ↦ 10 * (|c| + 1)) := rfl

/-- Coordinate evaluation of `Optimization.smallStepsizeInit`. -/
@[simp, grind =]
theorem smallStepsizeInit_apply (c : ℝ) (i : Fin 1) :
    smallStepsizeInit c i = 10 * (|c| + 1) := rfl

end CounterexampleModel

/-! ### Verification of standing assumptions and trajectory formulas -/

section Helpers

private lemma measurable_rademacherCoord (t : ℕ) : Measurable (rademacherCoord t) := by
  rw [rademacherCoord_def]
  exact measurable_pi_apply t

private lemma iIndepFun_rademacherCoord :
    iIndepFun rademacherCoord rademacherStreamMeasure := by
  rw [rademacherStreamMeasure_def]
  have hfun : rademacherCoord = fun t (ω : ℕ → ℝ) ↦ (id : ℝ → ℝ) (ω t) := by
    ext t ω
    simp
  rw [hfun]
  exact iIndepFun_infinitePi (fun _ ↦ measurable_id)

private lemma identDistrib_rademacherCoord (t : ℕ) :
    IdentDistrib (rademacherCoord t) (rademacherCoord 0)
      rademacherStreamMeasure rademacherStreamMeasure := by
  refine ⟨(measurable_rademacherCoord t).aemeasurable,
    (measurable_rademacherCoord 0).aemeasurable, ?_⟩
  rw [rademacherStreamMeasure_def, rademacherCoord_def, rademacherCoord_def,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private lemma batchedRefinedGrad_exactGradOracle (x : EuclideanSpace ℝ (Fin 1))
    (k : ℕ) (ω : ℕ → ℝ) :
    batchedRefinedGrad exactGradOracle rademacherCoord 10 x k ω = x := by
  rw [batchedRefinedGrad_def]
  simp only [exactGradOracle_apply, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ 10, smul_smul]
  norm_num

private lemma batchedSgdIter_exactGradOracle (x₀ : EuclideanSpace ℝ (Fin 1))
    (k : ℕ) (ω : ℕ → ℝ) :
    batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10 x₀ k ω =
      (999 / 1000 : ℝ) ^ k • x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [batchedSgdIter_succ, ih, batchedRefinedGrad_exactGradOracle]
    have hcoeff : ((999 / 1000 : ℝ) ^ k - (1 / 1000 : ℝ) * (999 / 1000 : ℝ) ^ k) =
        (999 / 1000 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      ring
    rw [smul_smul, ← sub_smul, hcoeff]

private lemma norm_sq_smallStepsizeInit (c : ℝ) :
    ‖smallStepsizeInit c‖ ^ 2 = 100 * (|c| + 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_one, smallStepsizeInit_apply, Real.norm_eq_abs, sq_abs]
  ring

private lemma log_four_hundred_lt_nine : Real.log 400 < 9 := by
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (400 : ℝ) < Real.exp 9 := by
    calc (400 : ℝ) < 2 ^ 9 := by norm_num
      _ ≤ (Real.exp 1) ^ 9 := by gcongr
      _ = Real.exp 9 := by
        rw [← Real.exp_nat_mul]
        norm_num
  calc Real.log 400 < Real.log (Real.exp 9) := Real.log_lt_log (by norm_num) hpow
    _ = 9 := Real.log_exp 9

private lemma avg_grad_sq_gt_rhs (c : ℝ) (ω : ℕ → ℝ) :
    8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
      8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2)) <
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 := by
  have hsqrt : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hobj0 : nonconvexQuadObj 0 = 0 := by simp
  have hobjc : nonconvexQuadObj (smallStepsizeInit c) = 50 * (|c| + 1) ^ 2 := by
    rw [nonconvexQuadObj_apply, norm_sq_smallStepsizeInit]
    ring
  have hc_le : c ^ 2 ≤ (|c| + 1) ^ 2 := by
    nlinarith [abs_nonneg c, sq_abs c]
  have hpos_m : 0 < (|c| + 1) ^ 2 := by positivity
  have hrhs :
      8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
        8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2)) ≤
        (236 / 5 : ℝ) * (|c| + 1) ^ 2 := by
    rw [hsqrt, hobj0, hobjc, show (2 * (1 : ℝ) * 100 / (1 / 2) : ℝ) = 400 by norm_num]
    have hlog := log_four_hundred_lt_nine
    have hc2_nn : 0 ≤ 8 * c ^ 2 * 1 ^ 2 / 10 := by positivity
    have hmul1 : 8 * c ^ 2 * 1 ^ 2 / 10 * Real.log 400 ≤ 8 * c ^ 2 * 1 ^ 2 / 10 * 9 :=
      mul_le_mul_of_nonneg_left hlog.le hc2_nn
    linarith
  have hterm : ∀ k : Fin 10,
      81 * (|c| + 1) ^ 2 ≤
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 := by
    intro k
    rw [id_eq, batchedSgdIter_exactGradOracle, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, norm_sq_smallStepsizeInit]
    have hk_le : (k : ℕ) ≤ 9 := Nat.le_of_lt_succ k.isLt
    have hpow_le : (999 / 1000 : ℝ) ^ 9 ≤ (999 / 1000 : ℝ) ^ (k : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
    have hpow9 : (9 / 10 : ℝ) ≤ (999 / 1000 : ℝ) ^ 9 := by norm_num
    have hsq_le : (81 / 100 : ℝ) ≤ ((999 / 1000 : ℝ) ^ (k : ℕ)) ^ 2 := by
      have h9 : (9 / 10 : ℝ) ≤ (999 / 1000 : ℝ) ^ (k : ℕ) := hpow9.trans hpow_le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq_le (by positivity : 0 ≤ 100 * (|c| + 1) ^ 2)
    linarith
  have hsum : ∑ k : Fin 10, (81 * (|c| + 1) ^ 2) ≤
      ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlhs : 81 * (|c| + 1) ^ 2 ≤
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ (10 : ℝ)⁻¹)
    linarith
  linarith

end Helpers

/-! ### Main counterexample and negation -/

section MainTheorems

/-- Concrete counterexample for every `c : ℝ`: on the 1-dimensional quadratic `f x = ‖x‖ ^ 2 / 2`
with exact gradient oracle `g x _ = x`, i.i.d. Rademacher process `rademacherCoord`, `L = σ = 1`,
`T = 100`, `K = H = 10`, `δ = 1 / 2`, `α = 1 / 1000`, and `x₀ = 10 * (|c| + 1)`, all smoothness,
minimality, i.i.d., unbiasedness, norm-sub-Gaussian, and step-size hypotheses hold, yet the
non-convex `Batched SGD` bound fails with probability `1` (the good event has probability
`0 < 1 - δ`). -/
theorem batchedSgd_nonconvex_small_stepsize_counterexample (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 nonconvexQuadObj id ∧
      IsMinOn nonconvexQuadObj Set.univ 0 ∧
      Measurable (Function.uncurry exactGradOracle) ∧
      (∀ t, Measurable (rademacherCoord t)) ∧
      iIndepFun rademacherCoord rademacherStreamMeasure ∧
      (∀ t, IdentDistrib (rademacherCoord t) (rademacherCoord 0)
        rademacherStreamMeasure rademacherStreamMeasure) ∧
      (∀ x, ∫ ω, exactGradOracle x (rademacherCoord 0 ω) ∂rademacherStreamMeasure = id x) ∧
      (∀ x, HasNormSubgaussian
        (fun ω ↦ exactGradOracle x (rademacherCoord 0 ω) - id x) 1 rademacherStreamMeasure) ∧
      ((1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 10 ∧ (1 : ℕ) ≤ 10 ∧ (100 : ℕ) = 10 * 10 ∧
        (10 : ℝ) = Real.sqrt (100 : ℕ) ∧ (0 : ℝ) < 1 ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
        (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) ≤ 1 / (2 * 1)) ∧
      rademacherStreamMeasure.real {ω |
        (10 : ℝ)⁻¹ * ∑ k : Fin 10,
          ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
            (smallStepsizeInit c) k ω)‖ ^ 2 ≤
          8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
            8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} = 0 ∧
      rademacherStreamMeasure.real {ω |
        (10 : ℝ)⁻¹ * ∑ k : Fin 10,
          ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
            (smallStepsizeInit c) k ω)‖ ^ 2 ≤
          8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
            8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} <
        1 - 1 / 2 := by
  have hsmooth : TauCeti.HasLipschitzGrad 1 nonconvexQuadObj id := by
    rw [nonconvexQuadObj_def]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hmin : IsMinOn nonconvexQuadObj Set.univ 0 := by
    intro x _
    dsimp only [mem_ofPred_eq]
    rw [nonconvexQuadObj_apply, nonconvexQuadObj_apply, norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  have hg_meas : Measurable (Function.uncurry exactGradOracle) := by
    have heq : Function.uncurry exactGradOracle =
        (Prod.fst : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1)) := by
      ext ⟨x, ξ⟩ i
      rfl
    rw [heq]
    exact measurable_fst
  have hunbiased :
      ∀ x, ∫ ω, exactGradOracle x (rademacherCoord 0 ω) ∂rademacherStreamMeasure = id x := by
    intro x
    simp
  have hnsg : ∀ x, HasNormSubgaussian
      (fun ω ↦ exactGradOracle x (rademacherCoord 0 ω) - id x) 1 rademacherStreamMeasure := by
    intro x
    have hzero : (fun ω : ℕ → ℝ ↦ exactGradOracle x (rademacherCoord 0 ω) - id x) = 0 := by
      ext ω
      simp
    rw [hzero]
    exact HasNormSubgaussian.zero one_pos
  have hempty : {ω : ℕ → ℝ |
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 ≤
        8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
          8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact avg_grad_sq_gt_rhs c ω
  have hprob : rademacherStreamMeasure.real {ω |
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 ≤
        8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
          8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} = 0 := by
    rw [hempty, measureReal_empty]
  refine ⟨hsmooth, hmin, hg_meas, measurable_rademacherCoord, iIndepFun_rademacherCoord,
    identDistrib_rademacherCoord, hunbiased, hnsg, ?_, hprob, ?_⟩
  · refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    rw [show (100 : ℕ) = 10 ^ 2 by norm_num, Nat.cast_pow, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hprob]
    norm_num

/-- Explicit refutation of the literal non-convex `Batched SGD` bound under `0 < α ≤ 1 / (2 * L)`:
there exists no universal constant `c : ℝ` for which the bound holds across all smooth objectives,
i.i.d. stochastic processes, unbiased norm-sub-Gaussian gradient oracles, and valid parameters with
`0 < α ≤ 1 / (2 * L)`. -/
theorem not_batchedSgd_nonconvex_le_stepsize :
    ¬ (∃ c : ℝ, ∀ (d T K H : ℕ) (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
      (ξ : ℕ → Ω → Ξ) (L σ δ α : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ K → 1 ≤ H → T = K * H → (K : ℝ) = Real.sqrt T → 0 < L →
      TauCeti.HasLipschitzGrad L f gradF → IsMinOn f Set.univ xStar →
      Measurable (Function.uncurry g) → (∀ t, Measurable (ξ t)) →
      iIndepFun ξ P → (∀ t, IdentDistrib (ξ t) (ξ 0) P P) →
      (∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x) →
      (∀ x, ProbabilityTheory.HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P) →
      0 < δ → δ < 1 → 0 < α → α ≤ 1 / (2 * L) →
      1 - δ ≤ P.real {ω | (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 ≤
        8 * L * (f x₀ - f xStar) / Real.sqrt T +
        8 * c ^ 2 * σ ^ 2 / Real.sqrt T * Real.log (2 * (d : ℝ) * T / δ)}) := by
  rintro ⟨c, hc⟩
  rcases batchedSgd_nonconvex_small_stepsize_counterexample c with
    ⟨hsmooth, hmin, hg_meas, hξ_meas, hξ_indep, hξ_id, hunbiased, hnsg,
      ⟨hd, hK, hH, hT, hsqrt, hL, hδ0, hδ1, hα0, hαL⟩, _, hlt⟩
  have hge := hc 1 100 10 10 (ℕ → ℝ) ℝ rademacherStreamMeasure nonconvexQuadObj id
    exactGradOracle rademacherCoord 1 1 (1 / 2) (1 / 1000) (smallStepsizeInit c) 0
    hd hK hH hT hsqrt hL hsmooth hmin hg_meas hξ_meas hξ_indep hξ_id hunbiased hnsg
    hδ0 hδ1 hα0 hαL
  simp only [Nat.cast_one, Nat.cast_ofNat] at hge
  linarith

end MainTheorems

/-! ### Finite-horizon counterexample for online SGD noise magnitude (Lemma 2) -/

section Lemma2Counterexample

open scoped ENNReal

/-- Discrete symmetric unbounded PMF on `ℕ × Bool` assigning mass `(1 / 2) ^ (n + 2)` to
`(n, b)`. -/
@[expose] def geoSignPMF : PMF (ℕ × Bool) :=
  ⟨fun p : ℕ × Bool ↦ (1 / 2 : ℝ≥0∞) ^ (p.1 + 2), by
    have hsum_nat : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) 1 := by
      have hgeom := ENNReal.tsum_geometric (1 / 2 : ℝ≥0∞)
      have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
        rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
        exact (ENNReal.add_halves 1).symm
      have hne : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
        rw [hsub, one_div, inv_inv]
      have h1 : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) = 1 := by
        simp_rw [pow_succ']
        rw [ENNReal.tsum_mul_left, hgeom, hne, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      have hs : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1))
          (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) :=
        CompleteLattice.summable.hasSum
      rwa [h1] at hs
    have hpair :
        HasSum (fun p : ℕ × Bool ↦ (1 / 2 : ℝ≥0∞) ^ (p.1 + 2))
          (∑' n : ℕ, ∑' _b : Bool, (1 / 2 : ℝ≥0∞) ^ (n + 2)) := by
      have hs : HasSum (fun p : ℕ × Bool ↦ (1 / 2 : ℝ≥0∞) ^ (p.1 + 2))
          (∑' p : ℕ × Bool, (1 / 2 : ℝ≥0∞) ^ (p.1 + 2)) :=
        CompleteLattice.summable.hasSum
      rwa [tsum_prod'] at hs
    have hinner : (fun n : ℕ ↦ ∑' _b : Bool, (1 / 2 : ℝ≥0∞) ^ (n + 2)) =
        fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      ext n
      rw [tsum_bool, ← two_mul, pow_succ' _ (n + 1), ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hinner, hsum_nat.tsum_eq] at hpair
    exact hpair⟩

/-- Defining formula for `Optimization.geoSignPMF`. -/
theorem geoSignPMF_apply (p : ℕ × Bool) :
    geoSignPMF p = (1 / 2 : ℝ≥0∞) ^ (p.1 + 2) := rfl

/-- Countable i.i.d. stream measure on `ℕ → ℕ × Bool` with marginal `geoSignPMF.toMeasure`. -/
@[expose] def geoSignStreamMeasure : Measure (ℕ → ℕ × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ geoSignPMF.toMeasure)

/-- Defining formula for `Optimization.geoSignStreamMeasure`. -/
theorem geoSignStreamMeasure_def :
    geoSignStreamMeasure = Measure.infinitePi (fun _ : ℕ ↦ geoSignPMF.toMeasure) := rfl

/-- `Optimization.geoSignStreamMeasure` is a probability measure. -/
instance instIsProbabilityMeasureGeoSignStreamMeasure :
    IsProbabilityMeasure geoSignStreamMeasure := by
  rw [geoSignStreamMeasure_def]
  infer_instance

/-- Coordinate projection `ω ↦ ω t` on `ℕ → ℕ × Bool`. -/
@[expose] def geoSignCoord (t : ℕ) (ω : ℕ → ℕ × Bool) : ℕ × Bool := ω t

/-- Defining formula for `Optimization.geoSignCoord`. -/
theorem geoSignCoord_def (t : ℕ) : geoSignCoord t = fun ω ↦ ω t := rfl

/-- Evaluation of `Optimization.geoSignCoord` at `t` and `ω`. -/
@[simp, grind =]
theorem geoSignCoord_apply (t : ℕ) (ω : ℕ → ℕ × Bool) : geoSignCoord t ω = ω t := rfl

/-- Unbiased unbounded norm-sub-Gaussian gradient oracle on `EuclideanSpace ℝ (Fin 1)`:
`g x (n, b) = x + (if b then 1 else -1) * √n`. -/
@[expose] def unboundedGradOracle (x : EuclideanSpace ℝ (Fin 1)) (p : ℕ × Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  x + WithLp.toLp 2 (fun _ : Fin 1 ↦ (if p.2 then (1 : ℝ) else -1) * Real.sqrt (p.1 : ℝ))

/-- Defining formula for `Optimization.unboundedGradOracle`. -/
theorem unboundedGradOracle_def (x : EuclideanSpace ℝ (Fin 1)) (p : ℕ × Bool) :
    unboundedGradOracle x p =
      x + WithLp.toLp 2 (fun _ : Fin 1 ↦ (if p.2 then (1 : ℝ) else -1) * Real.sqrt (p.1 : ℝ)) :=
  rfl

private lemma measurable_geoSignCoord (t : ℕ) : Measurable (geoSignCoord t) := by
  rw [geoSignCoord_def]
  exact measurable_pi_apply t

private lemma map_geoSignCoord (t : ℕ) :
    geoSignStreamMeasure.map (geoSignCoord t) = geoSignPMF.toMeasure := by
  rw [geoSignStreamMeasure_def, geoSignCoord_def, Measure.infinitePi_map_eval]

private lemma iIndepFun_geoSignCoord :
    iIndepFun geoSignCoord geoSignStreamMeasure := by
  rw [geoSignStreamMeasure_def]
  have hfun : geoSignCoord = fun t (ω : ℕ → ℕ × Bool) ↦ (id : ℕ × Bool → ℕ × Bool) (ω t) := by
    funext t ω
    rfl
  rw [hfun]
  exact iIndepFun_infinitePi (fun _ ↦ measurable_id)

private lemma identDistrib_geoSignCoord (t : ℕ) :
    IdentDistrib (geoSignCoord t) (geoSignCoord 0)
      geoSignStreamMeasure geoSignStreamMeasure :=
  ⟨(measurable_geoSignCoord t).aemeasurable, (measurable_geoSignCoord 0).aemeasurable,
    by rw [map_geoSignCoord t, map_geoSignCoord 0]⟩

private lemma norm_sq_unboundedNoiseVec (p : ℕ × Bool) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦
      (if p.2 then (1 : ℝ) else -1) * Real.sqrt (p.1 : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
      (p.1 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  have hsign : ((if p.2 then (1 : ℝ) else -1) ^ 2) = 1 := by cases p.2 <;> norm_num
  rw [hsign, one_mul, Real.sq_sqrt (Nat.cast_nonneg p.1)]

private lemma exp_one_div_sixteen_lt : Real.exp ((1 : ℝ) / 16) < 3 / 2 := by
  have hexp1 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp ((1 : ℝ) / 16)) ^ 16 < (3 / 2 : ℝ) ^ 16 := by
    rw [← Real.exp_nat_mul]
    have hmul : (16 : ℕ) * ((1 : ℝ) / 16) = 1 := by norm_num
    rw [hmul]
    exact hexp1.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 16 (by norm_num) hpow

private lemma hasNormSubgaussian_unboundedNoise :
    ∀ x : EuclideanSpace ℝ (Fin 1),
      HasNormSubgaussian
        (fun ω ↦ unboundedGradOracle x (geoSignCoord 0 ω) - id x) 4 geoSignStreamMeasure := by
  intro x
  let fExp : ℕ × Bool → ℝ := fun p ↦ Real.exp ((p.1 : ℝ) / 16)
  have hnoise_eq : ∀ ω, ‖unboundedGradOracle x (geoSignCoord 0 ω) - id x‖ ^ 2 / (4 : ℝ) ^ 2 =
      ((geoSignCoord 0 ω).1 : ℝ) / 16 := by
    intro ω
    rw [unboundedGradOracle_def, id_eq, add_sub_cancel_left, norm_sq_unboundedNoiseVec]
    norm_num
  have hmeas_c : Measurable (geoSignCoord 0) := measurable_geoSignCoord 0
  have hmap : geoSignStreamMeasure.map (geoSignCoord 0) = geoSignPMF.toMeasure :=
    map_geoSignCoord 0
  have hfExp_aesm : AEStronglyMeasurable fExp (geoSignStreamMeasure.map (geoSignCoord 0)) :=
    (Measurable.of_discrete : Measurable fExp).aestronglyMeasurable
  let r : ℝ := Real.exp ((1 : ℝ) / 16) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    linarith [exp_one_div_sixteen_lt]
  have hprod : (fun p : ℕ × Bool ↦ (geoSignPMF p).toReal * fExp p) =
      fun p : ℕ × Bool ↦ (1 / 4 : ℝ) * r ^ p.1 := by
    ext p
    have hr_eq : (1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 16) = r := by
      dsimp only [r]; ring
    rw [geoSignPMF_apply, ENNReal.toReal_pow,
      show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num]
    dsimp only [fExp]
    rw [show ((p.1 : ℝ) / 16) = (p.1 : ℕ) * ((1 : ℝ) / 16) by ring, Real.exp_nat_mul,
      pow_add, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    calc (1 / 2 : ℝ) ^ p.1 * (1 / 4 : ℝ) * Real.exp ((1 : ℝ) / 16) ^ p.1
        = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ p.1 * Real.exp ((1 : ℝ) / 16) ^ p.1) := by ring
      _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 16)) ^ p.1 := by rw [← mul_pow]
      _ = (1 / 4 : ℝ) * r ^ p.1 := by rw [hr_eq]
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (1 / 4)
  have hsum_pair : Summable (fun p : ℕ × Bool ↦ (geoSignPMF p).toReal * fExp p) := by
    rw [hprod]
    exact (summable_prod_of_nonneg (fun p ↦ by positivity)).2
      ⟨fun _ ↦ Summable.of_finite, by simpa [tsum_bool] using hsum_geom.mul_left 2⟩
  have hint_pmf : Integrable fExp geoSignPMF.toMeasure := by
    refine ⟨(Measurable.of_discrete : Measurable fExp).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_countable']
    have hterm : ∀ a : ℕ × Bool,
        ENNReal.ofReal ‖fExp a‖ * geoSignPMF.toMeasure {a} =
          ENNReal.ofReal ((geoSignPMF a).toReal * fExp a) := by
      intro a
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        PMF.toMeasure_apply_singleton geoSignPMF a (MeasurableSet.singleton a),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (geoSignPMF.apply_ne_top a), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hsum_pair]
    exact ENNReal.ofReal_lt_top
  have hcomp : (fun ω ↦ Real.exp
      (‖unboundedGradOracle x (geoSignCoord 0 ω) - id x‖ ^ 2 / 4 ^ 2)) =
      fun ω ↦ fExp (geoSignCoord 0 ω) := by
    ext ω
    dsimp only [fExp]
    rw [hnoise_eq]
  have hint_stream :
      Integrable (fun ω ↦ Real.exp (‖unboundedGradOracle x (geoSignCoord 0 ω) - id x‖ ^ 2 / 4 ^ 2))
        geoSignStreamMeasure := by
    rw [hcomp]
    exact (hmap ▸ hint_pmf).comp_measurable hmeas_c
  have hint_le :
      ∫ ω, Real.exp (‖unboundedGradOracle x (geoSignCoord 0 ω) - id x‖ ^ 2 / 4 ^ 2)
          ∂geoSignStreamMeasure ≤ Real.exp 1 := by
    rw [hcomp, ← integral_map hmeas_c.aemeasurable hfExp_aesm, hmap,
      PMF.integral_eq_tsum geoSignPMF fExp hint_pmf]
    simp_rw [smul_eq_mul, hprod]
    have htsum : ∑' p : ℕ × Bool, (1 / 4 : ℝ) * r ^ p.1 =
        (1 / 2 : ℝ) * (1 - r)⁻¹ := by
      have hsumm : Summable (fun p : ℕ × Bool ↦ (1 / 4 : ℝ) * r ^ p.1) := hprod ▸ hsum_pair
      rw [hsumm.tsum_prod]
      simp_rw [tsum_bool]
      have h2 : (fun n : ℕ ↦ (1 / 4 : ℝ) * r ^ n + (1 / 4 : ℝ) * r ^ n) =
          fun n ↦ (1 / 2 : ℝ) * r ^ n := by
        ext n; ring
      rw [h2, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    rw [htsum]
    have h1r : (1 / 4 : ℝ) < 1 - r := by
      dsimp only [r]
      linarith [exp_one_div_sixteen_lt]
    have hinv : (1 - r)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  exact ProbabilityTheory.hasNormSubgaussian_iff.mpr ⟨by norm_num, hint_stream, hint_le⟩

private lemma integral_unboundedGradOracle (x : EuclideanSpace ℝ (Fin 1)) :
    ∫ ω, unboundedGradOracle x (geoSignCoord 0 ω) ∂geoSignStreamMeasure = id x := by
  let v : ℕ × Bool → EuclideanSpace ℝ (Fin 1) := fun p ↦
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (if p.2 then (1 : ℝ) else -1) * Real.sqrt (p.1 : ℝ))
  have hnsg := hasNormSubgaussian_unboundedNoise x
  have hmeas_c : Measurable (geoSignCoord 0) := measurable_geoSignCoord 0
  have hmap : geoSignStreamMeasure.map (geoSignCoord 0) = geoSignPMF.toMeasure :=
    map_geoSignCoord 0
  have hv_meas : Measurable v := Measurable.of_discrete
  have hint_stream : Integrable (fun ω ↦ v (geoSignCoord 0 ω)) geoSignStreamMeasure := by
    have heq : (fun ω ↦ v (geoSignCoord 0 ω)) =
        fun ω ↦ unboundedGradOracle x (geoSignCoord 0 ω) - id x := by
      ext ω i
      by_cases hb : (ω 0).2 <;> simp [v, unboundedGradOracle_def, hb]
    rw [heq]
    have hm_sub : Measurable (fun ω ↦ unboundedGradOracle x (geoSignCoord 0 ω) - id x) := by
      rw [← heq]
      exact hv_meas.comp hmeas_c
    exact hnsg.integrable hm_sub.aestronglyMeasurable
  have hint_pmf : Integrable v geoSignPMF.toMeasure := by
    rw [← hmap]
    exact (integrable_map_measure hv_meas.aestronglyMeasurable hmeas_c.aemeasurable).mpr hint_stream
  have hv_zero : ∫ p, v p ∂geoSignPMF.toMeasure = 0 := by
    rw [PMF.integral_eq_tsum geoSignPMF v hint_pmf]
    have hsumm_norm : Summable (fun p : ℕ × Bool ↦ ‖(geoSignPMF p).toReal • v p‖) := by
      have heq : (fun p : ℕ × Bool ↦ ‖(geoSignPMF p).toReal • v p‖) =
          fun p ↦ (geoSignPMF p).toReal * ‖v p‖ := by
        ext p
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      rw [heq]
      have hle : ∀ p : ℕ × Bool, (geoSignPMF p).toReal * ‖v p‖ ≤
          (geoSignPMF p).toReal * (p.1 + 1 : ℝ) := by
        intro p
        gcongr
        have hsq : ‖v p‖ ^ 2 = (p.1 : ℝ) := norm_sq_unboundedNoiseVec p
        have hnn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
        nlinarith [norm_nonneg (v p), hnn]
      refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
        (fun p ↦ hle p) ?_
      have hle_exp : ∀ n : ℕ, (n + 1 : ℝ) ≤ 16 * Real.exp ((n : ℝ) / 16) := by
        intro n
        linarith [Real.add_one_le_exp ((n : ℝ) / 16)]
      have hsumm_exp : Summable (fun p : ℕ × Bool ↦
          (geoSignPMF p).toReal * (16 * Real.exp ((p.1 : ℝ) / 16))) := by
        let r : ℝ := Real.exp ((1 : ℝ) / 16) / 2
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r < 1 := by
          dsimp only [r]
          linarith [exp_one_div_sixteen_lt]
        have hprod : (fun p : ℕ × Bool ↦
            (geoSignPMF p).toReal * (16 * Real.exp ((p.1 : ℝ) / 16))) =
            fun p : ℕ × Bool ↦ (4 : ℝ) * r ^ p.1 := by
          ext p
          have hr_eq : (1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 16) = r := by
            dsimp only [r]; ring
          rw [geoSignPMF_apply, ENNReal.toReal_pow,
            show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num]
          rw [show ((p.1 : ℝ) / 16) = (p.1 : ℕ) * ((1 : ℝ) / 16) by ring, Real.exp_nat_mul,
            pow_add, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
          calc (1 / 2 : ℝ) ^ p.1 * (1 / 4 : ℝ) * (16 * Real.exp ((1 : ℝ) / 16) ^ p.1)
              = 4 * ((1 / 2 : ℝ) ^ p.1 * Real.exp ((1 : ℝ) / 16) ^ p.1) := by ring
            _ = 4 * ((1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 16)) ^ p.1 := by rw [← mul_pow]
            _ = 4 * r ^ p.1 := by rw [hr_eq]
        rw [hprod]
        exact (summable_prod_of_nonneg (fun p ↦ by positivity)).2
          ⟨fun _ ↦ Summable.of_finite, by
            simpa [tsum_bool] using ((summable_geometric_of_lt_one hr0 hr1).mul_left 4).mul_left 2⟩
      exact Summable.of_nonneg_of_le (fun p ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
        (fun p ↦ mul_le_mul_of_nonneg_left (hle_exp p.1) ENNReal.toReal_nonneg) hsumm_exp
    have hsumm : Summable (fun p : ℕ × Bool ↦ (geoSignPMF p).toReal • v p) := hsumm_norm.of_norm
    rw [hsumm.tsum_prod]
    have hpair_zero : ∀ n : ℕ,
        (∑' b : Bool, (geoSignPMF (n, b)).toReal • v (n, b)) = 0 := by
      intro n
      rw [tsum_bool]
      ext i
      simp [geoSignPMF_apply, v]
    simp_rw [hpair_zero, tsum_zero]
  have hadd : (fun ω ↦ unboundedGradOracle x (geoSignCoord 0 ω)) =
      fun ω ↦ id x + v (geoSignCoord 0 ω) := by
    ext ω i
    simp [v, unboundedGradOracle_def]
  rw [hadd, integral_add (integrable_const _) hint_stream, integral_const,
    show geoSignStreamMeasure.real Set.univ = 1 by simp [measureReal_def]]
  simp only [one_smul]
  rw [← integral_map hmeas_c.aemeasurable (hmap ▸ hv_meas.aestronglyMeasurable),
    hmap, hv_zero, add_zero]

/-- Concrete infinite-horizon counterexample for Lemma 2 (`main_v4.tex:352–357, 374`): on
`f x = ‖x‖ ^ 2 / 2` in dimension `d = 1` (which is `1`-smooth and `1`-strongly convex) with the
unbiased, i.i.d., unbounded `4`-norm-sub-Gaussian gradient oracle `unboundedGradOracle`, step-size
`α = 1 / 2`, horizon `T = 1`, `δ = 1 / 2`, and `x₀ = 0`, all standing assumptions hold yet the
infinite-horizon event `∀ t : ℕ, ‖e_t‖ ^ 2 ≤ 4 ^ 2 * log (T * exp 1 / δ)` has probability `0`. -/
theorem sgd_noise_sq_norm_forall_nat_counterexample :
    TauCeti.HasLipschitzGrad 1 nonconvexQuadObj id ∧
      StrongConvexOn Set.univ 1 nonconvexQuadObj ∧
      IsMinOn nonconvexQuadObj Set.univ 0 ∧
      Measurable (Function.uncurry unboundedGradOracle) ∧
      (∀ t, Measurable (geoSignCoord t)) ∧
      iIndepFun geoSignCoord geoSignStreamMeasure ∧
      (∀ t, IdentDistrib (geoSignCoord t) (geoSignCoord 0)
        geoSignStreamMeasure geoSignStreamMeasure) ∧
      (∀ x, ∫ ω, unboundedGradOracle x (geoSignCoord 0 ω) ∂geoSignStreamMeasure = id x) ∧
      (∀ x, HasNormSubgaussian
        (fun ω ↦ unboundedGradOracle x (geoSignCoord 0 ω) - id x) 4 geoSignStreamMeasure) ∧
      ((1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / (2 * 1)) ∧
      geoSignStreamMeasure.real {ω | ∀ t : ℕ,
        ‖sgdNoise unboundedGradOracle id geoSignCoord (1 / 2) 0 t ω‖ ^ 2 ≤
          (4 : ℝ) ^ 2 * Real.log ((1 : ℝ) * Real.exp 1 / (1 / 2))} = 0 ∧
      geoSignStreamMeasure.real {ω | ∀ t : ℕ,
        ‖sgdNoise unboundedGradOracle id geoSignCoord (1 / 2) 0 t ω‖ ^ 2 ≤
          (4 : ℝ) ^ 2 * Real.log ((1 : ℝ) * Real.exp 1 / (1 / 2))} < 1 - 1 / 2 := by
  have hsmooth : TauCeti.HasLipschitzGrad 1 nonconvexQuadObj id := by
    rw [nonconvexQuadObj_def]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hconv : StrongConvexOn Set.univ 1 nonconvexQuadObj := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [nonconvexQuadObj_apply, nonconvexQuadObj_apply, nonconvexQuadObj_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith [sq_nonneg (x 0 - y 0)]
  have hmin : IsMinOn nonconvexQuadObj Set.univ 0 := by
    intro x _
    dsimp only [mem_ofPred_eq]
    rw [nonconvexQuadObj_apply, nonconvexQuadObj_apply, norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  have hg_meas : Measurable (Function.uncurry unboundedGradOracle) := by
    have hnoise_meas : Measurable (fun p : ℕ × Bool ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦
          (if p.2 then (1 : ℝ) else -1) * Real.sqrt (p.1 : ℝ)) :
            EuclideanSpace ℝ (Fin 1))) := Measurable.of_discrete
    have heq : Function.uncurry unboundedGradOracle =
        fun q : EuclideanSpace ℝ (Fin 1) × (ℕ × Bool) ↦
          q.1 + WithLp.toLp 2 (fun _ : Fin 1 ↦
            (if q.2.2 then (1 : ℝ) else -1) * Real.sqrt (q.2.1 : ℝ)) := by
      ext ⟨x, p⟩ i; rfl
    rw [heq]
    exact measurable_fst.add (hnoise_meas.comp measurable_snd)
  let B : ℝ := (4 : ℝ) ^ 2 * Real.log ((1 : ℝ) * Real.exp 1 / (1 / 2))
  obtain ⟨N, hBN⟩ := exists_nat_gt B
  let E : Set (ℕ → ℕ × Bool) := {ω | ∀ t : ℕ,
    ‖sgdNoise unboundedGradOracle id geoSignCoord (1 / 2) 0 t ω‖ ^ 2 ≤ B}
  have hnoise_sq : ∀ t ω,
      ‖sgdNoise unboundedGradOracle id geoSignCoord (1 / 2) 0 t ω‖ ^ 2 =
        ((geoSignCoord t ω).1 : ℝ) := by
    intro t ω
    rw [sgdNoise_def, unboundedGradOracle_def, id_eq, add_sub_cancel_left]
    exact norm_sq_unboundedNoiseVec (geoSignCoord t ω)
  have hsub : ∀ k : ℕ,
      E ⊆ ⋂ t ∈ Finset.range k, {ω : ℕ → ℕ × Bool | geoSignCoord t ω ≠ (N, true)} := by
    intro k ω hω
    simp only [mem_iInter, Finset.mem_range, mem_ofPred_eq]
    intro t _ hEq
    have hle := hω t
    rw [hnoise_sq t ω, hEq] at hle
    linarith
  have hp_single : ∀ t : ℕ,
      geoSignStreamMeasure {ω | geoSignCoord t ω ≠ (N, true)} =
        1 - (1 / 2 : ℝ≥0∞) ^ (N + 2) := by
    intro t
    have hcompl : {ω : ℕ → ℕ × Bool | geoSignCoord t ω ≠ (N, true)} =
        {ω : ℕ → ℕ × Bool | geoSignCoord t ω = (N, true)}ᶜ := rfl
    have hm : MeasurableSet {ω : ℕ → ℕ × Bool | geoSignCoord t ω = (N, true)} :=
      (measurable_geoSignCoord t) (MeasurableSet.singleton (N, true))
    rw [hcompl, prob_compl_eq_one_sub hm]
    have hpre : {ω : ℕ → ℕ × Bool | geoSignCoord t ω = (N, true)} =
        geoSignCoord t ⁻¹' {(N, true)} := rfl
    rw [hpre, ← Measure.map_apply (measurable_geoSignCoord t) (MeasurableSet.singleton (N, true)),
      map_geoSignCoord t,
      PMF.toMeasure_apply_singleton geoSignPMF (N, true) (MeasurableSet.singleton (N, true)),
      geoSignPMF_apply]
  have hmeas_le : ∀ k : ℕ,
      geoSignStreamMeasure E ≤ (1 - (1 / 2 : ℝ≥0∞) ^ (N + 2)) ^ k := by
    intro k
    calc geoSignStreamMeasure E
        ≤ geoSignStreamMeasure
            (⋂ t ∈ Finset.range k, {ω : ℕ → ℕ × Bool | geoSignCoord t ω ≠ (N, true)}) :=
          measure_mono (hsub k)
      _ = ∏ t ∈ Finset.range k,
            geoSignStreamMeasure {ω : ℕ → ℕ × Bool | geoSignCoord t ω ≠ (N, true)} := by
          have hpre : ∀ t, {ω : ℕ → ℕ × Bool | geoSignCoord t ω ≠ (N, true)} =
              geoSignCoord t ⁻¹' {(N, true)}ᶜ := fun _ ↦ rfl
          simp_rw [hpre]
          exact iIndepFun_geoSignCoord.meas_biInter (S := Finset.range k)
            fun t _ ↦ ⟨{(N, true)}ᶜ, (MeasurableSet.singleton (N, true)).compl, rfl⟩
      _ = (1 - (1 / 2 : ℝ≥0∞) ^ (N + 2)) ^ k := by
          simp_rw [hp_single]
          rw [Finset.prod_const, Finset.card_range]
  have hreal_le : ∀ k : ℕ,
      geoSignStreamMeasure.real E ≤ (1 - (1 / 2 : ℝ) ^ (N + 2)) ^ k := by
    intro k
    have hle := hmeas_le k
    rw [measureReal_def]
    have hpow_ne : (1 - (1 / 2 : ℝ≥0∞) ^ (N + 2)) ^ k ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
    have htoReal := ENNReal.toReal_mono hpow_ne hle
    have hsub_tr : (1 - (1 / 2 : ℝ≥0∞) ^ (N + 2)).toReal = 1 - (1 / 2 : ℝ) ^ (N + 2) := by
      have hpow_le : (1 / 2 : ℝ≥0∞) ^ (N + 2) ≤ 1 := by
        exact pow_le_one₀ (by positivity) (by norm_num)
      rw [ENNReal.toReal_sub_of_le hpow_le ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_pow]
      norm_num
    rw [ENNReal.toReal_pow, hsub_tr] at htoReal
    exact htoReal
  have htend : Filter.Tendsto (fun k : ℕ ↦ (1 - (1 / 2 : ℝ) ^ (N + 2)) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by
      have hpow : (1 / 2 : ℝ) ^ (N + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith)
      (by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 2) := by positivity
        linarith)
  have hzero : geoSignStreamMeasure.real E = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hreal_le) measureReal_nonneg
  refine ⟨hsmooth, hconv, hmin, hg_meas, measurable_geoSignCoord, iIndepFun_geoSignCoord,
    identDistrib_geoSignCoord, integral_unboundedGradOracle, hasNormSubgaussian_unboundedNoise,
    ⟨le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩, hzero, ?_⟩
  rw [hzero]
  norm_num

/-- Explicit refutation of Lemma 2 (`main_v4.tex:352–357`) under its literal infinite quantifier
`∀ t ≥ 0` (`∀ t : ℕ`): even on a `1`-smooth, `1`-strongly convex `1`-dimensional quadratic with an
unbiased i.i.d. norm-sub-Gaussian oracle, the bound fails with probability `1`. -/
theorem not_sgd_noise_sq_norm_forall_nat :
    ¬ (∀ (d T : ℕ) (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
      (ξ : ℕ → Ω → Ξ) (L μ σ δ α : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 0 < L → 0 < μ → 0 < σ →
      TauCeti.HasLipschitzGrad L f gradF → StrongConvexOn Set.univ μ f →
      IsMinOn f Set.univ xStar →
      Measurable (Function.uncurry g) → (∀ t, Measurable (ξ t)) →
      iIndepFun ξ P → (∀ t, IdentDistrib (ξ t) (ξ 0) P P) →
      (∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x) →
      (∀ x, ProbabilityTheory.HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P) →
      0 < δ → δ < 1 → 0 < α → α ≤ 1 / (2 * L) →
      1 - δ ≤ P.real {ω | ∀ t : ℕ,
        ‖sgdNoise g gradF ξ α x₀ t ω‖ ^ 2 ≤ σ ^ 2 * Real.log ((T : ℝ) * Real.exp 1 / δ)}) := by
  intro h
  rcases sgd_noise_sq_norm_forall_nat_counterexample with
    ⟨hsmooth, hconv, hmin, hg_meas, hξ_meas, hξ_indep, hξ_id, hunbiased, hnsg,
      ⟨hd, hT, hL, hμ, hσ, hδ0, hδ1, hα0, hαL⟩, _, hlt⟩
  have hge := h 1 1 (ℕ → ℕ × Bool) (ℕ × Bool) geoSignStreamMeasure nonconvexQuadObj id
    unboundedGradOracle geoSignCoord 1 1 4 (1 / 2) (1 / 2) 0 0
    hd hT hL hμ hσ hsmooth hconv hmin hg_meas hξ_meas hξ_indep hξ_id hunbiased hnsg
    hδ0 hδ1 hα0 hαL
  simp only [Nat.cast_one] at hge
  linarith

end Lemma2Counterexample

end Papers.arxiv_2609_12765.Optimization

end

end
