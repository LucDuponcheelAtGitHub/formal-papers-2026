module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks",
   arXiv:2601.22751 (v1), https://arxiv.org/abs/2601.22751. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22751.StabilityBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# Joint $(\hat{\mu}, \hat{c})$ Local Nonlinear Stability for Müntz-Szász Networks

This module formalizes joint-$(\hat{\mu}, \hat{c})$ local nonlinear empirical-loss M-estimation
stability (`jointLocalRadius`, `jointNoiseThreshold`, `joint_nonlinear_empirical_stability_of_curv`,
`joint_stability_and_separation_of_curv`) and a concrete non-vacuity witness
(`joint_stability_nonvacuous_witness`) under a joint Gauss-Newton Gram curvature lower bound
$\kappa_J > 0$ for Gnankan Landry Regis N'guessan and Bum Jun Kim,
*Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`),
under standard Lean axioms.

## Source correspondence

* `msn_pinn_arxiv.tex`, Theorem 4.5 (lines 575–586), Remark 4.6 (lines 589–592),
  and Appendix D (lines 880–931): repaired local joint-$(\hat{\mu}, \hat{c})$
  nonlinear stability under a joint Gauss-Newton curvature lower bound.

## Formalization Notes

As proved in `StabilitySharpness.lean`, joint-$(\hat{\mu}, \hat{c})$ recovery fails on 2-node
`IsTwoIntervalWellSpread` grids even at zero noise, and even on $N \ge 4$ well-spread grids the
Schur complement $S_{\mu\mu}$ scales as $\mathcal{O}(\Delta^4)$ rather than $\Omega(\Delta^2)$
when $K^* = 2$. Under an explicit joint Gauss-Newton curvature lower bound $\kappa_J > 0$, this
module establishes local $\mathcal{O}(\sigma / (\kappa_J \sqrt{N}))$ recovery for joint
minimizers $(\hat{\mu}, \hat{c})$.
-/

public section

namespace Papers.arxiv_2601_22751

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section JointNonlinearStability

private lemma joint_eucl_norm_sq_eq_sum_sq {K : ℕ} (u : EuclideanSpace ℝ (Fin K)) :
    ‖u‖ ^ 2 = ∑ k : Fin K, u k ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma joint_abs_sum_mul_le_norm_mul_norm {K : ℕ} (u v : EuclideanSpace ℝ (Fin K)) :
    |∑ k : Fin K, u k * v k| ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, joint_eucl_norm_sq_eq_sum_sq u, joint_eucl_norm_sq_eq_sum_sq v]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ u k) (fun k ↦ v k)

private lemma joint_abs_logPowerBasisVec_le {K : ℕ} {a b xi : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (hxi : xi ∈ Set.Icc a b) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (k : Fin K) :
    |logPowerBasisVec α xi k| ≤ -Real.log a := by
  have hxi_pos : 0 < xi := lt_of_lt_of_le ha hxi.1
  have hxi_le_one : xi ≤ 1 := le_trans hxi.2 hb
  have hlog_nonpos : Real.log xi ≤ 0 := Real.log_nonpos hxi_pos.le hxi_le_one
  rw [logPowerBasisVec_apply, abs_mul, abs_of_nonneg (Real.rpow_pos_of_pos hxi_pos _).le,
    abs_of_nonpos hlog_nonpos]
  exact (mul_le_mul (Real.rpow_le_one hxi_pos.le hxi_le_one (hα k))
    (neg_le_neg (Real.log_le_log ha hxi.1)) (neg_nonneg.mpr hlog_nonpos) zero_le_one).trans_eq
    (one_mul _)

/-- Local Euclidean radius around $(\alpha, c^*)$ ensuring the joint second-order Taylor remainder
in $(\mu, c)$ is dominated by the joint Gauss-Newton Gram curvature $\kappa_J > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def jointLocalRadius {K : ℕ} (a : ℝ) (cStar : Fin K → ℝ) (κ_J : ℝ) : ℝ :=
  let cNorm := ‖WithLp.toLp 2 cStar‖
  let C_L := (-Real.log a) * cNorm + Real.sqrt (K : ℝ)
  let C_R := (Real.log a) ^ 2 * cNorm + (-Real.log a)
  min (1 / (-Real.log a)) (κ_J / (8 * C_L * C_R))

/-- Definitional expansion of `jointLocalRadius`. -/
theorem jointLocalRadius_def {K : ℕ} (a : ℝ) (cStar : Fin K → ℝ) (κ_J : ℝ) :
    jointLocalRadius a cStar κ_J =
      let cNorm := ‖WithLp.toLp 2 cStar‖
      min (1 / (-Real.log a))
        (κ_J / (8 * ((-Real.log a) * cNorm + Real.sqrt (K : ℝ)) *
          ((Real.log a) ^ 2 * cNorm + (-Real.log a)))) := by
  rfl

/-- Strict positivity of `jointLocalRadius` for `K ≥ 1`, `a ∈ (0, 1)`, and `κ_J > 0`. -/
theorem jointLocalRadius_pos {K : ℕ} [NeZero K] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (cStar : Fin K → ℝ) {κ_J : ℝ} (hκ : 0 < κ_J) :
    0 < jointLocalRadius a cStar κ_J := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hlog : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha0 ha1)
  rw [jointLocalRadius_def]
  exact lt_min (by positivity) (by positivity)

/-- Noise amplitude threshold ensuring joint-$(\mu, c)$ noise-remainder cross terms stay dominated
by $\kappa_J$. -/
@[nolint defsWithUnderscore]
noncomputable def jointNoiseThreshold {K : ℕ} (a : ℝ) (cStar : Fin K → ℝ) (κ_J : ℝ) : ℝ :=
  κ_J / (8 * ((Real.log a) ^ 2 * ‖WithLp.toLp 2 cStar‖ + (-Real.log a)))

/-- Definitional expansion of `jointNoiseThreshold`. -/
theorem jointNoiseThreshold_def {K : ℕ} (a : ℝ) (cStar : Fin K → ℝ) (κ_J : ℝ) :
    jointNoiseThreshold a cStar κ_J =
      κ_J / (8 * ((Real.log a) ^ 2 * ‖WithLp.toLp 2 cStar‖ + (-Real.log a))) := by
  rfl

/-- Strict positivity of `jointNoiseThreshold` for `a ∈ (0, 1)` and `κ_J > 0`. -/
theorem jointNoiseThreshold_pos {K : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (cStar : Fin K → ℝ) {κ_J : ℝ} (hκ : 0 < κ_J) :
    0 < jointNoiseThreshold a cStar κ_J := by
  have hlog : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha0 ha1)
  rw [jointNoiseThreshold_def]; positivity

private lemma abs_rpow_sub_rpow_le {a b xi α μ : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (hxi : xi ∈ Set.Icc a b) (hα : 0 ≤ α) (hloc : |(μ - α) * Real.log a| ≤ 1) :
    |xi ^ μ - xi ^ α| ≤ 2 * (-Real.log a) * |μ - α| := by
  have hxi_pos : 0 < xi := lt_of_lt_of_le ha hxi.1
  have hxi_le : xi ≤ 1 := le_trans hxi.2 hb
  have ha_lt_le : a ≤ 1 := le_trans hxi.1 hxi_le
  have hlog_abs : |Real.log xi| ≤ -Real.log a := by
    rw [abs_of_nonpos (Real.log_nonpos hxi_pos.le hxi_le)]
    exact neg_le_neg (Real.log_le_log ha hxi.1)
  have hlog_a : |Real.log a| = -Real.log a := abs_of_nonpos (Real.log_nonpos ha.le ha_lt_le)
  have harg : |(μ - α) * Real.log xi| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _)).trans
      (by rw [← hlog_a, ← abs_mul]; exact hloc)
  have hexp_sub : |Real.exp ((μ - α) * Real.log xi) - 1| ≤ 2 * (-Real.log a) * |μ - α| := by
    set t : ℝ := (μ - α) * Real.log xi
    have h1 := Real.abs_exp_sub_one_sub_id_le harg
    have h2 : |Real.exp t - 1| ≤ t ^ 2 + |t| := by
      calc |Real.exp t - 1| = |(Real.exp t - 1 - t) + t| := by congr 1; ring
        _ ≤ |Real.exp t - 1 - t| + |t| := abs_add_le _ _
        _ ≤ t ^ 2 + |t| := add_le_add h1 le_rfl
    have h3 : t ^ 2 + |t| ≤ 2 * |t| := by
      have hsq : t ^ 2 ≤ |t| := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      linarith
    have ht_le : |t| ≤ (-Real.log a) * |μ - α| := by
      rw [show |t| = |μ - α| * |Real.log xi| from abs_mul _ _]
      exact (mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _)).trans_eq (mul_comm _ _)
    linarith
  have hdiff : xi ^ μ - xi ^ α = xi ^ α * (Real.exp ((μ - α) * Real.log xi) - 1) := by
    rw [Real.rpow_def_of_pos hxi_pos μ, Real.rpow_def_of_pos hxi_pos α, mul_sub, mul_one,
      ← Real.exp_add]
    congr 2; ring
  rw [hdiff, abs_mul, abs_of_nonneg (Real.rpow_nonneg hxi_pos.le _)]
  exact (mul_le_mul (Real.rpow_le_one hxi_pos.le hxi_le hα) hexp_sub
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Joint-$(\hat{\mu}, \hat{c})$ local nonlinear empirical-loss stability under a joint Gauss-Newton
Gram curvature lower bound
$\frac{1}{N} \sum_{i=1}^N \bigl(\sum_k (c_k^* \phi_k(x_i) v_k + x_i^{\alpha_k} w_k)\bigr)^2 \ge
\kappa_J (\|v\|_2^2 + \|w\|_2^2)$: any joint minimizer $(\hat{\mu}, \hat{c})$ in the local
Euclidean ball `‖(μHat - α, cHat - cStar)‖_2 ≤ jointLocalRadius a₁ cStar κ_J` satisfies
`permMaxExponentError μHat α ≤ 2 * (‖cStar‖_2 * ‖g_μ‖_2 + ‖g_c‖_2) / κ_J` when
`σ ≤ jointNoiseThreshold a₁ cStar κ_J`. -/
theorem joint_nonlinear_empirical_stability_of_curv {N K : ℕ} [NeZero K] (hN : 0 < N)
    {a₁ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₂ : b₂ < 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a₁ b₂)
    {α cStar μHat cHat : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) {κ_J : ℝ} (hκ : 0 < κ_J)
    (hcurv : ∀ v w : Fin K → ℝ,
      κ_J * ((∑ k : Fin K, v k ^ 2) + ∑ k : Fin K, w k ^ 2) ≤
        (∑ i : Fin N, (∑ k : Fin K,
          (cStar k * logPowerBasisVec α (x i) k * v k + x i ^ α k * w k)) ^ 2) / (N : ℝ))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ jointNoiseThreshold a₁ cStar κ_J)
    {ε : Fin N → ℝ} (hε : ∀ i, |ε i| ≤ σ)
    (hball : Real.sqrt (‖WithLp.toLp 2 (μHat - α)‖ ^ 2 + ‖WithLp.toLp 2 (cHat - cStar)‖ ^ 2) ≤
      jointLocalRadius a₁ cStar κ_J)
    (hmin : msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μHat cHat ≤
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) α cStar) :
    permMaxExponentError μHat α ≤
        Real.sqrt (‖WithLp.toLp 2 (μHat - α)‖ ^ 2 + ‖WithLp.toLp 2 (cHat - cStar)‖ ^ 2) ∧
      Real.sqrt (‖WithLp.toLp 2 (μHat - α)‖ ^ 2 + ‖WithLp.toLp 2 (cHat - cStar)‖ ^ 2) ≤
        2 * (‖WithLp.toLp 2 cStar‖ * ‖empiricalExponentScore x ε α‖ +
          ‖empiricalCoeffScore x ε α‖) / κ_J := by
  have ha₁_lt : a₁ < 1 := lt_of_le_of_lt (le_trans (hx ⟨0, hN⟩).1 (hx ⟨0, hN⟩).2) hb₂
  have hlog : 0 < -Real.log a₁ := neg_pos.mpr (Real.log_neg ha₁ ha₁_lt)
  have hlog_ne : Real.log a₁ ≠ 0 := fun h ↦ by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  set δ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (μHat - α)
  set w : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (cHat - cStar)
  set cVec : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 cStar
  set r : ℝ := Real.sqrt (‖δ‖ ^ 2 + ‖w‖ ^ 2)
  have hr_sq : r ^ 2 = ‖δ‖ ^ 2 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hδ_le_r : ‖δ‖ ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖w‖])
  have hw_le_r : ‖w‖ ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖δ‖])
  have hcoord (k : Fin K) : |μHat k - α k| ≤ ‖δ‖ := by
    simpa [δ, Real.norm_eq_abs] using PiLp.norm_apply_le δ k
  have hloc (k : Fin K) : |(μHat k - α k) * Real.log a₁| ≤ 1 := by
    rw [abs_mul, abs_of_nonpos (Real.log_nonpos ha₁.le ha₁_lt.le)]
    have hr1 : r ≤ 1 / (-Real.log a₁) :=
      hball.trans (jointLocalRadius_def a₁ cStar κ_J ▸ min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right ((hcoord k).trans (hδ_le_r.trans hr1)) hlog.le).trans_eq
      (one_div_mul_cancel hlog.ne')
  set C_L : ℝ := (-Real.log a₁) * ‖cVec‖ + Real.sqrt (K : ℝ)
  set C_R : ℝ := (Real.log a₁) ^ 2 * ‖cVec‖ + (-Real.log a₁)
  have hCL_pos : 0 < C_L := by positivity
  have hCR_pos : 0 < C_R := by positivity
  let L : Fin N → ℝ := fun i ↦ ∑ k : Fin K,
    (cStar k * logPowerBasisVec α (x i) k * (μHat k - α k) + x i ^ α k * (cHat k - cStar k))
  let R : Fin N → ℝ := fun i ↦ (msnAnsatz μHat cHat (x i) - msnAnsatz α cStar (x i)) - L i
  have hL_le (i : Fin N) : |L i| ≤ C_L * r := by
    have hL1 : |∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μHat k - α k)| ≤
        (-Real.log a₁) * ‖cVec‖ * ‖δ‖ := by
      have hvec : ‖WithLp.toLp 2 (fun k ↦ cStar k * logPowerBasisVec α (x i) k)‖ ≤
          (-Real.log a₁) * ‖cVec‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [joint_eucl_norm_sq_eq_sum_sq, mul_pow, joint_eucl_norm_sq_eq_sum_sq cVec,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hphi : logPowerBasisVec α (x i) k ^ 2 ≤ (-Real.log a₁) ^ 2 := by
          rw [← sq_abs (logPowerBasisVec α (x i) k)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (joint_abs_logPowerBasisVec_le ha₁ hb₂.le (hx i) hα k) 2
        calc (cStar k * logPowerBasisVec α (x i) k) ^ 2
            = logPowerBasisVec α (x i) k ^ 2 * cStar k ^ 2 := by ring
          _ ≤ (-Real.log a₁) ^ 2 * cStar k ^ 2 := mul_le_mul_of_nonneg_right hphi (sq_nonneg _)
      have hcs := joint_abs_sum_mul_le_norm_mul_norm
        (WithLp.toLp 2 (fun k ↦ cStar k * logPowerBasisVec α (x i) k)) δ
      exact hcs.trans (mul_le_mul_of_nonneg_right hvec (norm_nonneg _))
    have hL2 : |∑ k : Fin K, x i ^ α k * (cHat k - cStar k)| ≤ Real.sqrt (K : ℝ) * ‖w‖ := by
      have hvec : ‖WithLp.toLp 2 (fun k ↦ x i ^ α k)‖ ≤ Real.sqrt (K : ℝ) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [joint_eucl_norm_sq_eq_sum_sq, Real.sq_sqrt (Nat.cast_nonneg K)]
        refine (Finset.sum_le_sum fun k _ ↦ show (x i ^ α k) ^ 2 ≤ 1 by
          have hxi_pos : 0 < x i := lt_of_lt_of_le ha₁ (hx i).1
          have h1 : x i ^ α k ≤ 1 := Real.rpow_le_one hxi_pos.le (le_trans (hx i).2 hb₂.le) (hα k)
          have h0 : 0 ≤ x i ^ α k := Real.rpow_nonneg hxi_pos.le _
          nlinarith).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      exact (joint_abs_sum_mul_le_norm_mul_norm (WithLp.toLp 2 (fun k ↦ x i ^ α k)) w).trans
        (mul_le_mul_of_nonneg_right hvec (norm_nonneg _))
    have hsplit : L i = (∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μHat k - α k)) +
        (∑ k : Fin K, x i ^ α k * (cHat k - cStar k)) := by
      simp only [L, Finset.sum_add_distrib]
    rw [hsplit]
    calc |∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μHat k - α k) +
          ∑ k : Fin K, x i ^ α k * (cHat k - cStar k)|
        ≤ |∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μHat k - α k)| +
          |∑ k : Fin K, x i ^ α k * (cHat k - cStar k)| := abs_add_le _ _
      _ ≤ (-Real.log a₁) * ‖cVec‖ * ‖δ‖ + Real.sqrt (K : ℝ) * ‖w‖ := add_le_add hL1 hL2
      _ ≤ (-Real.log a₁) * ‖cVec‖ * r + Real.sqrt (K : ℝ) * r := add_le_add
          (mul_le_mul_of_nonneg_left hδ_le_r (by positivity))
          (mul_le_mul_of_nonneg_left hw_le_r (by positivity))
      _ = C_L * r := by simp only [C_L]; ring
  have hR_le (i : Fin N) : |R i| ≤ C_R * r ^ 2 := by
    have hrew : R i = ((msnAnsatz μHat cStar (x i) - msnAnsatz α cStar (x i)) -
          ∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μHat k - α k)) +
        ∑ k : Fin K, (cHat k - cStar k) * (x i ^ μHat k - x i ^ α k) := by
      simp only [R, L, msnAnsatz_apply]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hR1 : |(msnAnsatz μHat cStar (x i) - msnAnsatz α cStar (x i)) -
          ∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μHat k - α k)| ≤
        (Real.log a₁) ^ 2 * ‖cVec‖ * r ^ 2 := by
      have hbase := abs_msnAnsatz_sub_linear_le (cStar := cStar) ha₁ hb₂.le (hx i) hα hloc
      have hcs : ∑ k : Fin K, |cStar k| * (μHat k - α k) ^ 2 ≤ ‖cVec‖ * r ^ 2 := by
        have hck (k : Fin K) : |cStar k| ≤ ‖cVec‖ := by
          simpa [cVec, Real.norm_eq_abs] using PiLp.norm_apply_le cVec k
        calc ∑ k : Fin K, |cStar k| * (μHat k - α k) ^ 2
            ≤ ∑ k : Fin K, ‖cVec‖ * (μHat k - α k) ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hck k) (sq_nonneg _)
          _ = ‖cVec‖ * ∑ k : Fin K, δ k ^ 2 := by rw [Finset.mul_sum]; rfl
          _ = ‖cVec‖ * ‖δ‖ ^ 2 := by rw [joint_eucl_norm_sq_eq_sum_sq]
          _ ≤ ‖cVec‖ * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
              hδ_le_r 2) (norm_nonneg _)
      exact hbase.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring))
    have hR2 : |∑ k : Fin K, (cHat k - cStar k) * (x i ^ μHat k - x i ^ α k)| ≤
        (-Real.log a₁) * r ^ 2 := by
      have hterm : ∑ k : Fin K, |(cHat k - cStar k) * (x i ^ μHat k - x i ^ α k)| ≤
          2 * (-Real.log a₁) * (‖w‖ * ‖δ‖) := by
        have hsum1 : ∑ k : Fin K, |(cHat k - cStar k) * (x i ^ μHat k - x i ^ α k)| ≤
            ∑ k : Fin K, 2 * (-Real.log a₁) * (|w k| * |δ k|) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            refine (mul_le_mul_of_nonneg_left (abs_rpow_sub_rpow_le ha₁ hb₂.le (hx i) (hα k)
              (hloc k)) (abs_nonneg _)).trans_eq ?_
            dsimp only [w, δ]; simp only [Pi.sub_apply]; ring
        have hcs : ∑ k : Fin K, |w k| * |δ k| ≤ ‖w‖ * ‖δ‖ := by
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [mul_pow, joint_eucl_norm_sq_eq_sum_sq w, joint_eucl_norm_sq_eq_sum_sq δ]
          simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (|w ·|) (|δ ·|)
        rw [← Finset.mul_sum] at hsum1
        exact hsum1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      have h2wd : 2 * (‖w‖ * ‖δ‖) ≤ r ^ 2 := by
        rw [hr_sq]; nlinarith [sq_nonneg (‖w‖ - ‖δ‖)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (hterm.trans <| by
        calc 2 * (-Real.log a₁) * (‖w‖ * ‖δ‖)
            = (-Real.log a₁) * (2 * (‖w‖ * ‖δ‖)) := by ring
          _ ≤ (-Real.log a₁) * r ^ 2 := mul_le_mul_of_nonneg_left h2wd hlog.le)
    rw [hrew]
    exact (abs_add_le _ _).trans ((add_le_add hR1 hR2).trans_eq (by simp only [C_R]; ring))
  have hpoint (i : Fin N) :
      L i ^ 2 - 2 * ε i * L i - 2 * C_L * C_R * r ^ 3 - 2 * σ * C_R * r ^ 2 ≤
        (msnAnsatz α cStar (x i) + ε i - msnAnsatz μHat cHat (x i)) ^ 2 -
          (msnAnsatz α cStar (x i) + ε i - msnAnsatz α cStar (x i)) ^ 2 := by
    rw [show msnAnsatz α cStar (x i) + ε i - msnAnsatz μHat cHat (x i) = ε i - (L i + R i) by
      simp only [R]; ring, show msnAnsatz α cStar (x i) + ε i - msnAnsatz α cStar (x i) = ε i by
      ring]
    have hLR : |2 * L i * R i| ≤ 2 * C_L * C_R * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hL_le i) zero_le_two) (hR_le i)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hεR : |2 * ε i * R i| ≤ 2 * σ * C_R * r ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hε i) zero_le_two) (hR_le i)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    nlinarith [sq_nonneg (R i), (abs_le.mp hLR).1, (abs_le.mp hεR).2]
  have hsum_le := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpoint i) hNpos.le
  have hscore_eq : (∑ i : Fin N, 2 * ε i * L i) / (N : ℝ) =
      -(∑ k : Fin K, δ k * (cStar k * empiricalExponentScore x ε α k) +
        ∑ k : Fin K, w k * empiricalCoeffScore x ε α k) := by
    have h1 : (∑ i : Fin N, 2 * ε i *
          (∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μHat k - α k))) / (N : ℝ) =
        -(∑ k : Fin K, δ k * (cStar k * empiricalExponentScore x ε α k)) := by
      simp only [Finset.mul_sum, Finset.sum_div, empiricalExponentScore_apply]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [δ]; simp only [Pi.sub_apply]; ring
    have h2 : (∑ i : Fin N, 2 * ε i * (∑ k : Fin K, x i ^ α k * (cHat k - cStar k))) / (N : ℝ) =
        -(∑ k : Fin K, w k * empiricalCoeffScore x ε α k) := by
      simp only [Finset.mul_sum, Finset.sum_div, empiricalCoeffScore_apply]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]; simp only [Pi.sub_apply]; ring
    simp only [L, Finset.sum_add_distrib, mul_add, add_div]
    rw [h1, h2]; ring
  have havg (C : ℝ) : (∑ _i : Fin N, C) / (N : ℝ) = C := by
    simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
  simp only [Finset.sum_sub_distrib, sub_div] at hsum_le
  rw [hscore_eq, sub_neg_eq_add, havg, havg] at hsum_le
  have hgram : κ_J * r ^ 2 ≤ (∑ i : Fin N, L i ^ 2) / (N : ℝ) := by
    rw [hr_sq, joint_eucl_norm_sq_eq_sum_sq δ, joint_eucl_norm_sq_eq_sum_sq w]
    exact hcurv δ w
  have hscore_bd : -(r * (‖cVec‖ * ‖empiricalExponentScore x ε α‖ +
        ‖empiricalCoeffScore x ε α‖)) ≤
      (∑ k : Fin K, δ k * (cStar k * empiricalExponentScore x ε α k) +
        ∑ k : Fin K, w k * empiricalCoeffScore x ε α k) := by
    have h1 : |∑ k : Fin K, δ k * (cStar k * empiricalExponentScore x ε α k)| ≤
        r * (‖cVec‖ * ‖empiricalExponentScore x ε α‖) := by
      have hcg : ‖WithLp.toLp 2 (fun k ↦ cStar k * empiricalExponentScore x ε α k)‖ ≤
          ‖cVec‖ * ‖empiricalExponentScore x ε α‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, joint_eucl_norm_sq_eq_sum_sq, joint_eucl_norm_sq_eq_sum_sq cVec,
          joint_eucl_norm_sq_eq_sum_sq (empiricalExponentScore x ε α), Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hck : cStar k ^ 2 ≤ ∑ j : Fin K, cStar j ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (cStar j)) (Finset.mem_univ k)
        calc (cStar k * empiricalExponentScore x ε α k) ^ 2
            = cStar k ^ 2 * empiricalExponentScore x ε α k ^ 2 := by ring
          _ ≤ (∑ j : Fin K, cStar j ^ 2) * empiricalExponentScore x ε α k ^ 2 :=
              mul_le_mul_of_nonneg_right hck (sq_nonneg _)
      exact (joint_abs_sum_mul_le_norm_mul_norm δ _).trans
        (mul_le_mul hδ_le_r hcg (norm_nonneg _) (Real.sqrt_nonneg _))
    have h2 : |∑ k : Fin K, w k * empiricalCoeffScore x ε α k| ≤
        r * ‖empiricalCoeffScore x ε α‖ :=
      (joint_abs_sum_mul_le_norm_mul_norm w _).trans
        (mul_le_mul_of_nonneg_right hw_le_r (norm_nonneg _))
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  have hr2 : r ≤ κ_J / (8 * C_L * C_R) :=
    hball.trans (jointLocalRadius_def a₁ cStar κ_J ▸ min_le_right _ _)
  have hcubic : 2 * C_L * C_R * r ^ 3 ≤ (κ_J / 4) * r ^ 2 := by
    calc 2 * C_L * C_R * r ^ 3 = (2 * C_L * C_R * r) * r ^ 2 := by ring
      _ ≤ (2 * C_L * C_R * (κ_J / (8 * C_L * C_R))) * r ^ 2 := by gcongr
      _ = (κ_J / 4) * r ^ 2 := by field_simp [hCL_pos.ne', hCR_pos.ne']; ring
  have hnoise : 2 * σ * C_R * r ^ 2 ≤ (κ_J / 4) * r ^ 2 := by
    have hσ_le : σ ≤ κ_J / (8 * C_R) := by simpa [jointNoiseThreshold_def] using hσ
    calc 2 * σ * C_R * r ^ 2 ≤ 2 * (κ_J / (8 * C_R)) * C_R * r ^ 2 := by gcongr
      _ = (κ_J / 4) * r ^ 2 := by field_simp [hCR_pos.ne']; ring
  have hloss_eq :
      (∑ i : Fin N, (msnAnsatz α cStar (x i) + ε i - msnAnsatz μHat cHat (x i)) ^ 2) / (N : ℝ) -
        (∑ i : Fin N, (msnAnsatz α cStar (x i) + ε i - msnAnsatz α cStar (x i)) ^ 2) / (N : ℝ) =
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μHat cHat -
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) α cStar := by
    simp only [msnEmpiricalLoss_eq_sum, Fintype.card_fin]
  have hquad_r : (κ_J / 2) * r ^ 2 ≤
      r * (‖cVec‖ * ‖empiricalExponentScore x ε α‖ + ‖empiricalCoeffScore x ε α‖) := by
    have h_diff : (κ_J / 2) * r ^ 2 = κ_J * r ^ 2 - (κ_J / 4) * r ^ 2 - (κ_J / 4) * r ^ 2 := by
      ring
    linarith [hsum_le, hloss_eq, sub_nonpos.mpr hmin, hgram, hscore_bd, hcubic, hnoise, h_diff]
  have hr_bound : r ≤
      2 * (‖cVec‖ * ‖empiricalExponentScore x ε α‖ + ‖empiricalCoeffScore x ε α‖) / κ_J := by
    by_cases hr0 : r = 0
    · rw [hr0]; positivity
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      rw [le_div_iff₀ hκ]; nlinarith
  exact ⟨(permMaxExponentError_le_of_forall hcoord).trans hδ_le_r, hr_bound⟩

private lemma nullMeasurableSet_exponentScore_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) {ε : Fin N → Ω → ℝ}
    (hMeas : ∀ i, AEMeasurable (ε i) P) (B : ℝ) :
    NullMeasurableSet {ω | ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤ B} P := by
  let εmk : Fin N → Ω → ℝ := fun i ↦ (hMeas i).mk (ε i)
  have hnorm : Measurable fun ω ↦ ‖empiricalExponentScore x (fun i ↦ εmk i ω) α‖ := by
    rw [show (fun ω ↦ ‖empiricalExponentScore x (fun i ↦ εmk i ω) α‖) =
        fun ω ↦ Real.sqrt (∑ k : Fin K, empiricalExponentScore x (fun i ↦ εmk i ω) α k ^ 2) by
      ext ω; rw [← joint_eucl_norm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg _)]]
    refine Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ Measurable.pow_const ?_ 2)
    rw [show (fun ω ↦ empiricalExponentScore x (fun i ↦ εmk i ω) α k) =
        fun ω ↦ ∑ i : Fin N, (-(2 / (N : ℝ)) * logPowerBasisVec α (x i) k) * εmk i ω by
      ext ω; simp only [empiricalExponentScore_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hMeas i).measurable_mk
  refine (hnorm (measurableSet_Iic (a := B))).nullMeasurableSet.congr ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ (hMeas i).ae_eq_mk] with ω hω
  have heq : empiricalExponentScore x (fun i ↦ εmk i ω) α =
      empiricalExponentScore x (fun i ↦ ε i ω) α := by
    ext k; simp [empiricalExponentScore_apply, hω, εmk]
  change ‖empiricalExponentScore x (fun i ↦ εmk i ω) α‖ ≤ B ↔
    ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤ B
  rw [heq]

private lemma nullMeasurableSet_coeffScore_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} (x : Fin N → ℝ) (α : Fin K → ℝ) {ε : Fin N → Ω → ℝ}
    (hMeas : ∀ i, AEMeasurable (ε i) P) (B : ℝ) :
    NullMeasurableSet {ω | ‖empiricalCoeffScore x (fun i ↦ ε i ω) α‖ ≤ B} P := by
  let εmk : Fin N → Ω → ℝ := fun i ↦ (hMeas i).mk (ε i)
  have hnorm : Measurable fun ω ↦ ‖empiricalCoeffScore x (fun i ↦ εmk i ω) α‖ := by
    rw [show (fun ω ↦ ‖empiricalCoeffScore x (fun i ↦ εmk i ω) α‖) =
        fun ω ↦ Real.sqrt (∑ k : Fin K, empiricalCoeffScore x (fun i ↦ εmk i ω) α k ^ 2) by
      ext ω; rw [← joint_eucl_norm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg _)]]
    refine Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ Measurable.pow_const ?_ 2)
    rw [show (fun ω ↦ empiricalCoeffScore x (fun i ↦ εmk i ω) α k) =
        fun ω ↦ ∑ i : Fin N, (-(2 / (N : ℝ)) * x i ^ α k) * εmk i ω by
      ext ω; simp only [empiricalCoeffScore_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hMeas i).measurable_mk
  refine (hnorm (measurableSet_Iic (a := B))).nullMeasurableSet.congr ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ (hMeas i).ae_eq_mk] with ω hω
  have heq : empiricalCoeffScore x (fun i ↦ εmk i ω) α =
      empiricalCoeffScore x (fun i ↦ ε i ω) α := by
    ext k; simp [empiricalCoeffScore_apply, hω, εmk]
  change ‖empiricalCoeffScore x (fun i ↦ εmk i ω) α‖ ≤ B ↔
    ‖empiricalCoeffScore x (fun i ↦ ε i ω) α‖ ≤ B
  rw [heq]

/-- High-probability joint-$(\hat{\mu}, \hat{c})$ local nonlinear empirical-loss stability theorem
under a joint Gauss-Newton Gram curvature lower bound $\kappa_J > 0$: with probability at least
$1 - \delta$, every local joint minimizer $(\hat{\mu}, \hat{c})$ in `jointLocalRadius a₁ cStar κ_J`
achieves $\mathcal{O}(\sigma / (\kappa_J \sqrt{N}))$ exponent recovery error. -/
theorem joint_stability_and_separation_of_curv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} [NeZero K] (hN : 0 < N)
    {a₁ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₂ : b₂ < 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a₁ b₂)
    {α cStar : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) {κ_J : ℝ} (hκ : 0 < κ_J)
    (hcurv : ∀ v w : Fin K → ℝ,
      κ_J * ((∑ k : Fin K, v k ^ 2) + ∑ k : Fin K, w k ^ 2) ≤
        (∑ i : Fin N, (∑ k : Fin K,
          (cStar k * logPowerBasisVec α (x i) k * v k + x i ^ α k * w k)) ^ 2) / (N : ℝ))
    {σ δ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ jointNoiseThreshold a₁ cStar κ_J)
    (hδ : δ ∈ Set.Ioo 0 1) {ε : Fin N → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun ε P) (hMeas : ∀ i, AEMeasurable (ε i) P)
    (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) (hBound : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) :
    1 - δ ≤ P.real {ω | ∀ μHat cHat : Fin K → ℝ,
      Real.sqrt (‖WithLp.toLp 2 (μHat - α)‖ ^ 2 + ‖WithLp.toLp 2 (cHat - cStar)‖ ^ 2) ≤
        jointLocalRadius a₁ cStar κ_J →
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cHat ≤
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
      permMaxExponentError μHat α ≤
        2 * (‖WithLp.toLp 2 cStar‖ * hoeffdingScoreConst K a₁ (δ / 2) +
          hoeffdingCoeffScoreConst K (δ / 2)) * σ / (κ_J * Real.sqrt (N : ℝ))} := by
  have hδ2 : δ / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
  set B₁ : ℝ := hoeffdingScoreConst K a₁ (δ / 2) * σ / Real.sqrt (N : ℝ)
  set B₂ : ℝ := hoeffdingCoeffScoreConst K (δ / 2) * σ / Real.sqrt (N : ℝ)
  set E₁ : Set Ω := {ω | ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤ B₁}
  set E₂ : Set Ω := {ω | ‖empiricalCoeffScore x (fun i ↦ ε i ω) α‖ ≤ B₂}
  set E_noise : Set Ω := {ω | ∀ i : Fin N, |ε i ω| ≤ σ}
  have hE₁_prob : 1 - δ / 2 ≤ P.real E₁ := empiricalExponentScore_hoeffding_bound hN ha₁ hb₂.le hx
    hα hσ0 hδ2 hIndep hMeas hMean hBound
  have hE₂_prob : 1 - δ / 2 ≤ P.real E₂ := empiricalCoeffScore_hoeffding_bound hN ha₁ hb₂.le hx hα
    hσ0 hδ2 hIndep hMeas hMean hBound
  have hE₁_null : NullMeasurableSet E₁ P := nullMeasurableSet_exponentScore_ball x α hMeas B₁
  have hE₂_null : NullMeasurableSet E₂ P := nullMeasurableSet_coeffScore_ball x α hMeas B₂
  have hE_inter_prob : 1 - δ ≤ P.real (E₁ ∩ E₂) := by
    have h1 : P.real E₁ᶜ ≤ δ / 2 := by
      have hc : P.real E₁ᶜ = 1 - P.real E₁ := by
        rw [measureReal_compl₀ hE₁_null]; simp [Measure.real]
      linarith
    have h2 : P.real E₂ᶜ ≤ δ / 2 := by
      have hc : P.real E₂ᶜ = 1 - P.real E₂ := by
        rw [measureReal_compl₀ hE₂_null]; simp [Measure.real]
      linarith
    have hc_le : P.real (E₁ ∩ E₂)ᶜ ≤ δ := by
      rw [Set.compl_inter]
      exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
    have hcomp : P.real (E₁ ∩ E₂)ᶜ = 1 - P.real (E₁ ∩ E₂) := by
      rw [measureReal_compl₀ (hE₁_null.inter hE₂_null)]; simp [Measure.real]
    linarith
  have hE_eq : (E₁ ∩ E₂ ∩ E_noise) =ᵐ[P] (E₁ ∩ E₂) := by
    filter_upwards [ae_all_iff.mpr hBound] with ω hω; simp [E_noise, hω]
  have hE_sub : E₁ ∩ E₂ ∩ E_noise ⊆ {ω | ∀ μHat cHat : Fin K → ℝ,
      Real.sqrt (‖WithLp.toLp 2 (μHat - α)‖ ^ 2 + ‖WithLp.toLp 2 (cHat - cStar)‖ ^ 2) ≤
        jointLocalRadius a₁ cStar κ_J →
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cHat ≤
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
      permMaxExponentError μHat α ≤
        2 * (‖WithLp.toLp 2 cStar‖ * hoeffdingScoreConst K a₁ (δ / 2) +
          hoeffdingCoeffScoreConst K (δ / 2)) * σ / (κ_J * Real.sqrt (N : ℝ))} := by
    rintro ω ⟨⟨hω₁, hω₂⟩, hω_noise⟩ μHat cHat hball hmin
    have hstab := joint_nonlinear_empirical_stability_of_curv hN ha₁ hb₂ hx hα hκ hcurv hσ0 hσ
      hω_noise hball hmin
    have hscore : ‖WithLp.toLp 2 cStar‖ * ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ +
        ‖empiricalCoeffScore x (fun i ↦ ε i ω) α‖ ≤
        (‖WithLp.toLp 2 cStar‖ * hoeffdingScoreConst K a₁ (δ / 2) +
          hoeffdingCoeffScoreConst K (δ / 2)) * σ / Real.sqrt (N : ℝ) := by
      have h1 : ‖WithLp.toLp 2 cStar‖ * ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤
          ‖WithLp.toLp 2 cStar‖ * B₁ :=
        mul_le_mul_of_nonneg_left hω₁ (norm_nonneg _)
      exact (add_le_add h1 hω₂).trans_eq (by simp only [B₁, B₂]; ring)
    exact ((hstab.1.trans hstab.2).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      hscore zero_le_two) hκ.le)).trans_eq (by ring)
  exact (hE_inter_prob.trans_eq (measureReal_congr hE_eq).symm).trans (measureReal_mono hE_sub)

end JointNonlinearStability

/-! ### 2. Non-Vacuity Witness for Joint Stability -/

section JointNonVacuity

private lemma det_sq_mul_sum_sq_le (p q r s v₀ w₀ : ℝ) :
    (p * s - q * r) ^ 2 * (v₀ ^ 2 + w₀ ^ 2) ≤
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) *
        ((p * v₀ + q * w₀) ^ 2 + (r * v₀ + s * w₀) ^ 2) := by
  have h1 : (p * s - q * r) * v₀ = s * (p * v₀ + q * w₀) - q * (r * v₀ + s * w₀) := by ring
  have h2 : (p * s - q * r) * w₀ = (-r) * (p * v₀ + q * w₀) + p * (r * v₀ + s * w₀) := by ring
  have hcs1 : ((p * s - q * r) * v₀) ^ 2 ≤
      (s ^ 2 + q ^ 2) * ((p * v₀ + q * w₀) ^ 2 + (r * v₀ + s * w₀) ^ 2) := by
    rw [h1]
    nlinarith [sq_nonneg (s * (r * v₀ + s * w₀) + q * (p * v₀ + q * w₀))]
  have hcs2 : ((p * s - q * r) * w₀) ^ 2 ≤
      (r ^ 2 + p ^ 2) * ((p * v₀ + q * w₀) ^ 2 + (r * v₀ + s * w₀) ^ 2) := by
    rw [h2]
    nlinarith [sq_nonneg ((-r) * (r * v₀ + s * w₀) - p * (p * v₀ + q * w₀))]
  nlinarith

/-- Concrete non-degenerate instantiation of `joint_stability_and_separation_of_curv` on
`K = 1`, `N = 2`, `x = ![1/4, 3/4]`, `α = ![1]`, `cStar = ![1]`, an explicit positive joint
Gauss-Newton curvature constant `κ_J > 0`, and symmetric Rademacher noise
$|\epsilon_i(\omega)| = \sigma_0 > 0$ on $\Omega = \mathrm{Fin}\, 2 \to \mathrm{Bool}$. -/
theorem joint_stability_nonvacuous_witness :
    let x : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let α : Fin 1 → ℝ := ![1]
    let cStar : Fin 1 → ℝ := ![1]
    ∃ κ_J > 0,
      (∀ v w : Fin 1 → ℝ,
        κ_J * ((∑ k : Fin 1, v k ^ 2) + ∑ k : Fin 1, w k ^ 2) ≤
          (∑ i : Fin 2, (∑ k : Fin 1,
            (cStar k * logPowerBasisVec α (x i) k * v k + x i ^ α k * w k)) ^ 2) / (2 : ℝ)) ∧
      ∃ r₀ > 0, ∃ σ₀ > 0,
        ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
          (ε : Fin 2 → (Fin 2 → Bool) → ℝ),
          ProbabilityTheory.iIndepFun ε P ∧ (∀ i, AEMeasurable (ε i) P) ∧
            (∀ i, ∫ ω, ε i ω ∂P = 0) ∧ (∀ i ω, |ε i ω| = σ₀) ∧
            1 - (1 / 2 : ℝ) ≤ P.real {ω | ∀ μHat cHat : Fin 1 → ℝ,
              Real.sqrt (‖WithLp.toLp 2 (μHat - α)‖ ^ 2 + ‖WithLp.toLp 2 (cHat - cStar)‖ ^ 2) ≤
                r₀ →
              msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cHat ≤
                msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
              permMaxExponentError μHat α ≤
                2 * (‖WithLp.toLp 2 cStar‖ * hoeffdingScoreConst 1 (1 / 4) (1 / 2 / 2) +
                  hoeffdingCoeffScoreConst 1 (1 / 2 / 2)) * σ₀ / (κ_J * Real.sqrt (2 : ℝ))} := by
  intro x α cStar
  set p : ℝ := (1 / 4 : ℝ) * Real.log (1 / 4)
  set q : ℝ := 1 / 4
  set r : ℝ := (3 / 4 : ℝ) * Real.log (3 / 4)
  set s : ℝ := 3 / 4
  have hdet_ne : p * s - q * r ≠ 0 := by
    have hlog_lt : Real.log (1 / 4 : ℝ) < Real.log (3 / 4 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hEq : p * s - q * r = (3 / 16 : ℝ) * (Real.log (1 / 4) - Real.log (3 / 4)) := by
      simp only [p, q, r, s]; ring
    rw [hEq]; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hlog_lt.ne)
  have hdet_sq_pos : 0 < (p * s - q * r) ^ 2 := sq_pos_of_ne_zero hdet_ne
  have hfrob_pos : 0 < p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by positivity
  set κ_J : ℝ := (p * s - q * r) ^ 2 / (2 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2))
  have hκ : 0 < κ_J := by positivity
  have hcurv : ∀ v w : Fin 1 → ℝ,
      κ_J * ((∑ k : Fin 1, v k ^ 2) + ∑ k : Fin 1, w k ^ 2) ≤
        (∑ i : Fin 2, (∑ k : Fin 1,
          (cStar k * logPowerBasisVec α (x i) k * v k + x i ^ α k * w k)) ^ 2) / (2 : ℝ) := by
    intro v w
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      logPowerBasisVec_apply, Real.rpow_one, x, α, cStar, one_mul]
    have hle := det_sq_mul_sum_sq_le p q r s (v 0) (w 0)
    change κ_J * (v 0 ^ 2 + w 0 ^ 2) ≤ ((p * v 0 + q * w 0) ^ 2 + (r * v 0 + s * w 0) ^ 2) / 2
    rw [show κ_J * (v 0 ^ 2 + w 0 ^ 2) =
        ((p * s - q * r) ^ 2 * (v 0 ^ 2 + w 0 ^ 2)) /
          (2 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) by simp only [κ_J]; ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hx : ∀ i : Fin 2, x i ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun i ↦ by
    fin_cases i <;> simp [x] <;> norm_num
  have hα : ∀ k : Fin 1, 0 ≤ α k := fun k ↦ by fin_cases k; simp [α]
  set r₀ : ℝ := jointLocalRadius (1 / 4) cStar κ_J
  set σ₀ : ℝ := jointNoiseThreshold (1 / 4) cStar κ_J
  have hr₀ : 0 < r₀ := jointLocalRadius_pos (by norm_num) (by norm_num) cStar hκ
  have hσ₀ : 0 < σ₀ := jointNoiseThreshold_pos (by norm_num) (by norm_num) cStar hκ
  let μ₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
  let f₀ : Bool → ℝ := fun b ↦ if b then σ₀ else -σ₀
  let ε : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ f₀ (ω i)
  have hf₀ : Measurable f₀ := Measurable.of_discrete
  have hIndep : ProbabilityTheory.iIndepFun ε P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ hf₀.aemeasurable
  have hMeas : ∀ i : Fin 2, AEMeasurable (ε i) P := fun i ↦
    (hf₀.comp (measurable_pi_apply i)).aemeasurable
  have hMean : ∀ i : Fin 2, ∫ ω, ε i ω ∂P = 0 := fun i ↦ by
    rw [show ∫ ω, f₀ (ω i) ∂P = ∫ b, f₀ b ∂μ₀ by
      rw [← (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).map_eq,
        MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
          hf₀.aestronglyMeasurable]]
    simp only [μ₀, integral_smul_measure]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp [f₀]
  have hAbsEq : ∀ i : Fin 2, ∀ ω : Fin 2 → Bool, |ε i ω| = σ₀ := fun i ω ↦ by
    by_cases h : ω i = true <;> simp [ε, f₀, h, abs_of_pos hσ₀]
  have hBound : ∀ i : Fin 2, ∀ᵐ ω ∂P, |ε i ω| ≤ σ₀ := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ (hAbsEq i ω).le
  have hprob := joint_stability_and_separation_of_curv (P := P) (N := 2) (K := 1) (by norm_num)
    (a₁ := 1 / 4) (b₂ := 3 / 4) (by norm_num) (by norm_num) hx hα hκ hcurv hσ₀.le le_rfl
    (δ := 1 / 2) ⟨by norm_num, by norm_num⟩ hIndep hMeas hMean hBound
  exact ⟨κ_J, hκ, hcurv, r₀, hr₀, σ₀, hσ₀, P, inferInstance, ε, hIndep, hMeas, hMean, hAbsEq,
    hprob⟩

end JointNonVacuity

end Papers.arxiv_2601_22751
