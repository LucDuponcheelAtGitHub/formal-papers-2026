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

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2601_22751.Stability
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Stochastic Score Concentration and Nonlinear Stability Bounds for Müntz-Szász Networks

This module formalizes stochastic score concentration (`hoeffdingScoreConst`,
`empiricalExponentScore_second_moment_le`, `empiricalExponentScore_hoeffding_bound`,
`hoeffdingCoeffScoreConst`, `empiricalCoeffScore`, `empiricalCoeffScore_hoeffding_bound`),
Gauss-Newton linearized M-estimation conditioning and step bounds
(`posDef_gaussNewtonExponentHessian_of_curv`, `gaussNewton_linearized_step_norm_le`,
`gaussNewton_linearized_step_two_exponent`), fixed-$c^*$ local nonlinear empirical-loss stability
(`abs_msnAnsatz_sub_linear_le`, `msnEmpiricalLoss_sub_ge_weighted`,
`nonlinear_empirical_stability_of_curv`, `stability_and_separation_of_curv`,
`stability_and_separation_two_exponent`), and a non-vacuity witness
(`stability_two_exponent_nonvacuous_witness`) for Gnankan Landry Regis N'guessan and Bum Jun Kim,
*Discovering Scaling Exponents with Physics-Informed Müntz-Szász Networks* (`arXiv:2601.22751v1`),
under standard Lean axioms. Joint-$(\hat{\mu}, \hat{c})$ local nonlinear stability is formalized in
`StabilityJoint.lean`.

## Source correspondence

* `msn_pinn_arxiv.tex`, Theorem 4.5 (lines 575–586), Remark 4.6 (lines 589–592),
  and Appendix D (lines 880–931): score concentration, Gauss-Newton conditioning,
  repaired fixed-$c^*$ local nonlinear basin stability, and $\Delta^{-2}$ two-exponent error bound.

## Formalization Notes

The paper's Theorem 4.5 states an unconditional global bound on `permMaxExponentError`
under bounded noise $|\epsilon_i| \le \sigma$ without recording the zero-mean independence
condition for $N^{-1/2}$ scaling, the local basin around $(\alpha, c^*)$, or the $K = 2$
well-spread sampling condition; additionally, Appendix D drops $H_{\mu c}$ when inverting
$H_{\mu\mu}$ at fixed true coefficients $c^*$. Here those hypotheses are made explicit for
fixed-$c^*$ recovery (`stability_and_separation_of_curv`, `stability_and_separation_two_exponent`),
while `StabilityJoint.lean` proves joint-$(\hat{\mu}, \hat{c})$ local recovery under a joint
Gauss-Newton curvature lower bound, and `StabilitySharpness.lean` and
`README.md#formalization-notes` exhibit the deterministic worst-case counterexample, $K^* = 3$
$\mathcal{O}(\Delta^4)$ curvature scaling, underdetermined 2-node joint-$(\mu, c)$ degeneracy, and
$K^* = 2$ $\mathcal{O}(\Delta^4)$ Schur-complement scaling.
-/

public section

namespace Papers.arxiv_2601_22751

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal

/-! ### Shared Euclidean Norm and Cauchy-Schwarz Helpers -/

private lemma eucl_norm_sq_eq_sum_sq {K : ℕ} (u : EuclideanSpace ℝ (Fin K)) :
    ‖u‖ ^ 2 = ∑ k : Fin K, u k ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma abs_sum_mul_le_norm_mul_norm {K : ℕ} (u v : EuclideanSpace ℝ (Fin K)) :
    |∑ k : Fin K, u k * v k| ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, eucl_norm_sq_eq_sum_sq u, eucl_norm_sq_eq_sum_sq v]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ u k) (fun k ↦ v k)

private lemma minAbsCoeff_mul_norm_le {K : ℕ} [NeZero K] (c v : Fin K → ℝ) :
    minAbsCoeff c * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 fun k ↦ c k * v k‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, eucl_norm_sq_eq_sum_sq, eucl_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : minAbsCoeff c ^ 2 ≤ c k ^ 2 := by
    have := minAbsCoeff_le c k; have := minAbsCoeff_nonneg c; nlinarith [sq_abs (c k)]
  change minAbsCoeff c ^ 2 * v k ^ 2 ≤ (c k * v k) ^ 2
  nlinarith [sq_nonneg (v k), show (c k * v k) ^ 2 = c k ^ 2 * v k ^ 2 by ring]

/-! ### 1. Sub-Gaussian Concentration and Second-Moment Bound for the Empirical Score -/

section ScoreConcentration

/-- Explicit Hoeffding concentration factor
$2 \sqrt{2 K} (-\log a) \sqrt{\log(2 K / \delta)}$ for the empirical exponent score norm on
$[a, b] \subseteq (0, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def hoeffdingScoreConst (K : ℕ) (a δ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * (K : ℝ)) * (-Real.log a) * Real.sqrt (Real.log (2 * (K : ℝ) / δ))

/-- Definitional expansion of `hoeffdingScoreConst`. -/
theorem hoeffdingScoreConst_def (K : ℕ) (a δ : ℝ) :
    hoeffdingScoreConst K a δ =
      2 * Real.sqrt (2 * (K : ℝ)) * (-Real.log a) *
        Real.sqrt (Real.log (2 * (K : ℝ) / δ)) := by rfl

/-- Nonnegativity of `hoeffdingScoreConst` for `a ∈ (0, 1]`, `δ ∈ (0, 1]`, and `K ≥ 1`. -/
theorem hoeffdingScoreConst_nonneg {K : ℕ} [NeZero K] {a δ : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ hoeffdingScoreConst K a δ := by
  have hK : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hlog_a : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.le ha1)
  have hlog_δ : 0 ≤ Real.log (2 * (K : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  rw [hoeffdingScoreConst_def]; positivity

/-- Strict positivity of `hoeffdingScoreConst` for `a ∈ (0, 1)`, `δ ∈ (0, 1]`, and `K ≥ 1`. -/
theorem hoeffdingScoreConst_pos {K : ℕ} [NeZero K] {a δ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < hoeffdingScoreConst K a δ := by
  have hK : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hlog_a : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha ha1)
  have hlog_δ : 0 < Real.log (2 * (K : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  rw [hoeffdingScoreConst_def]; positivity

private lemma abs_logPowerBasisVec_le {K : ℕ} {a b xi : ℝ} (ha : 0 < a) (hb : b ≤ 1)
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

private lemma scoreCoord_eq_sum {N K : ℕ} (x : Fin N → ℝ) (ε : Fin N → ℝ) (α : Fin K → ℝ)
    (k : Fin K) :
    empiricalExponentScore x ε α k =
      ∑ i : Fin N, (-(2 / (N : ℝ)) * logPowerBasisVec α (x i) k) * ε i := by
  rw [empiricalExponentScore_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sq_scoreWeight_sum_le {N K : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (k : Fin K) :
    ∑ i : Fin N, (-(2 / (N : ℝ)) * logPowerBasisVec α (x i) k) ^ 2 ≤
      4 * (Real.log a) ^ 2 / (N : ℝ) := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm (i : Fin N) : (-(2 / (N : ℝ)) * logPowerBasisVec α (x i) k) ^ 2 ≤
      ((2 / (N : ℝ)) * (-Real.log a)) ^ 2 := by
    have habs : |-(2 / (N : ℝ)) * logPowerBasisVec α (x i) k| ≤
        (2 / (N : ℝ)) * (-Real.log a) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_logPowerBasisVec_le ha hb (hx i) hα k) (by positivity)
    rw [← sq_abs (-(2 / (N : ℝ)) * logPowerBasisVec α (x i) k)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']; ring

/-- Expected squared Euclidean norm of `empiricalExponentScore` under independent zero-mean
bounded noise satisfies $\mathbb{E}[\|g\|_2^2] \le 4 K (\log a)^2 \sigma^2 / N$. -/
theorem empiricalExponentScore_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N K : ℕ} (hN : 0 < N) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) {σ : ℝ} (hσ : 0 ≤ σ)
    {ε : Fin N → Ω → ℝ} (hIndep : ProbabilityTheory.iIndepFun ε P)
    (hMeas : ∀ i, AEMeasurable (ε i) P) (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) :
    ∫ ω, ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ^ 2 ∂P ≤
      4 * (K : ℝ) * (Real.log a) ^ 2 * σ ^ 2 / (N : ℝ) := by
  have hε_int (i j : Fin N) : Integrable (fun ω ↦ ε i ω * ε j ω) P :=
    Integrable.of_mem_Icc (-(σ ^ 2)) (σ ^ 2) ((hMeas i).mul (hMeas j)) <| by
      filter_upwards [hBound i, hBound j] with ω hi hj
      exact abs_le.mp (by rw [abs_mul, sq]; exact mul_le_mul hi hj (abs_nonneg _) hσ)
  let w : Fin K → Fin N → ℝ := fun k i ↦ -(2 / (N : ℝ)) * logPowerBasisVec α (x i) k
  have hrew (k : Fin K) : (fun ω ↦ (empiricalExponentScore x (fun i ↦ ε i ω) α k) ^ 2) =
      fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (w k i * w k j) * (ε i ω * ε j ω) := by
    ext ω; rw [scoreCoord_eq_sum, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
  have hcoord_le (k : Fin K) : ∫ ω, (empiricalExponentScore x (fun i ↦ ε i ω) α k) ^ 2 ∂P ≤
      4 * (Real.log a) ^ 2 * σ ^ 2 / (N : ℝ) := by
    rw [hrew k, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hε_int i j).const_mul _]
    have hinner (i : Fin N) :
        ∫ ω, ∑ j : Fin N, (w k i * w k j) * (ε i ω * ε j ω) ∂P ≤ w k i ^ 2 * σ ^ 2 := by
      rw [integral_finsetSum _ fun j _ ↦ (hε_int i j).const_mul _]
      have hterm (j : Fin N) : ∫ ω, (w k i * w k j) * (ε i ω * ε j ω) ∂P =
          if j = i then w k i ^ 2 * ∫ ω, ε i ω * ε i ω ∂P else 0 := by
        rw [integral_const_mul]; split_ifs with hji
        · subst hji; simp [sq]
        · rw [(hIndep.indepFun (Ne.symm hji)).integral_fun_mul_eq_mul_integral
            (hMeas i).aestronglyMeasurable (hMeas j).aestronglyMeasurable,
            hMean i, hMean j, mul_zero, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_left ((integral_mono_ae (hε_int i i) (integrable_const _) <| by
        filter_upwards [hBound i] with ω hω
        rw [← sq, ← sq_abs (ε i ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2).trans_eq
        (by simp)) (sq_nonneg _)
    exact ((Finset.sum_le_sum fun i _ ↦ hinner i).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (sq_scoreWeight_sum_le hN ha hb hx hα k)
        (sq_nonneg _)).trans_eq (by ring))
  rw [show (fun ω ↦ ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ^ 2) = fun ω ↦ ∑ k : Fin K,
      (empiricalExponentScore x (fun i ↦ ε i ω) α k) ^ 2 from funext fun ω ↦
        eucl_norm_sq_eq_sum_sq _, integral_finsetSum _ fun k _ ↦ by
    rw [hrew k]; exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hε_int i j).const_mul _]
  exact (Finset.sum_le_sum fun k _ ↦ hcoord_le k).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]; ring)

private lemma hasSubgaussianMGF_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF X c₁ P) (hc : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ P where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr
    (by have : (c₁ : ℝ) ≤ c₂ := hc; nlinarith [sq_nonneg t]))

private lemma hasSubgaussianMGF_scoreCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {σ : ℝ} (hσ : 0 ≤ σ) {ε : Fin N → Ω → ℝ} (hIndep : ProbabilityTheory.iIndepFun ε P)
    (hMeas : ∀ i, AEMeasurable (ε i) P) (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) (k : Fin K) :
    HasSubgaussianMGF (fun ω ↦ empiricalExponentScore x (fun i ↦ ε i ω) α k)
      ⟨4 * (Real.log a) ^ 2 * σ ^ 2 / (N : ℝ), by positivity⟩ P := by
  set w : Fin N → ℝ := fun i ↦ -(2 / (N : ℝ)) * logPowerBasisVec α (x i) k
  set cε : ℝ≥0 := (‖σ - (-σ)‖₊ / 2) ^ 2
  have hcε_val : (cε : ℝ) = σ ^ 2 := by
    have hnorm : (‖σ - (-σ)‖₊ : ℝ) = 2 * σ := by
      simp [Real.nnNorm_of_nonneg, show σ - (-σ) = 2 * σ by ring, two_mul, hσ]
    change ((‖σ - (-σ)‖₊ : ℝ) / 2) ^ 2 = σ ^ 2; rw [hnorm]; ring
  have hsub_ε : ∀ i : Fin N, HasSubgaussianMGF (ε i) cε P := fun i ↦
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hMeas i)
      (by filter_upwards [hBound i] with ω hω; exact abs_le.mp hω) (hMean i)
  have hIndep_w : ProbabilityTheory.iIndepFun (fun i ω ↦ w i * ε i ω) P :=
    hIndep.comp (fun i r ↦ w i * r) fun i ↦ measurable_const.mul measurable_id
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hIndep_w
    (s := Finset.univ) fun i _ ↦ (hsub_ε i).const_mul (w i)
  rw [show (fun ω ↦ ∑ i : Fin N, w i * ε i ω) =
      fun ω ↦ empiricalExponentScore x (fun i ↦ ε i ω) α k from
      funext fun ω ↦ (scoreCoord_eq_sum x (fun i ↦ ε i ω) α k).symm] at hsum
  refine hasSubgaussianMGF_of_le hsum (NNReal.coe_le_coe.mp ?_)
  have hterm : ∀ i : Fin N, ((⟨w i ^ 2, sq_nonneg (w i)⟩ * cε : ℝ≥0) : ℝ) = w i ^ 2 * σ ^ 2 :=
    fun i ↦ by rw [← hcε_val]; rfl
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (sq_scoreWeight_sum_le hN ha hb hx hα k)
    (sq_nonneg _)).trans_eq ?_
  change _ = 4 * (Real.log a) ^ 2 * σ ^ 2 / (N : ℝ); ring

/-- High-probability Hoeffding tail bound for `empiricalExponentScore` under independent zero-mean
bounded noise: for any `δ ∈ (0, 1)`, with probability at least `1 - δ`,
$\|g\|_2 \le C_{\mathrm{score}} \sigma / \sqrt{N}$ where `C_score = hoeffdingScoreConst K a δ`. -/
theorem empiricalExponentScore_hoeffding_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N K : ℕ} [NeZero K] (hN : 0 < N)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) {σ δ : ℝ} (hσ : 0 ≤ σ)
    (hδ : δ ∈ Set.Ioo 0 1) {ε : Fin N → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun ε P) (hMeas : ∀ i, AEMeasurable (ε i) P)
    (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) (hBound : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) :
    1 - δ ≤ P.real {ω | ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤
      hoeffdingScoreConst K a δ * σ / Real.sqrt (N : ℝ)} := by
  have ha1 : a ≤ 1 := le_trans (hx ⟨0, hN⟩).1 (le_trans (hx ⟨0, hN⟩).2 hb)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ0 : 0 < δ := hδ.1
  have hCnonneg : 0 ≤ hoeffdingScoreConst K a δ := hoeffdingScoreConst_nonneg ha ha1 hδ0 hδ.2.le
  set E : Set Ω := {ω | ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤
    hoeffdingScoreConst K a δ * σ / Real.sqrt (N : ℝ)}
  by_cases ha_eq : a = 1
  · have hx1 (i : Fin N) : x i = 1 := by linarith [(hx i).1, (hx i).2, ha_eq, hb]
    have hEu : E = Set.univ := Set.eq_univ_iff_forall.mpr fun ω ↦ by
      have hg : empiricalExponentScore x (fun i ↦ ε i ω) α = 0 := by
        ext k; simp [empiricalExponentScore_apply, logPowerBasisVec_apply, hx1]
      simp only [E, Set.mem_ofPred_eq, hg, norm_zero]; positivity
    rw [hEu]; simp [Measure.real]; linarith [hδ0]
  by_cases hσ_eq : σ = 0
  · have hE_ae : E =ᵐ[P] Set.univ := by
      filter_upwards [ae_all_iff.mpr hBound] with ω hω
      have hg : empiricalExponentScore x (fun i ↦ ε i ω) α = 0 := by
        ext k; simp [empiricalExponentScore_apply, abs_nonpos_iff.mp (hσ_eq ▸ hω _)]
      simp [E, hg, hσ_eq]
    rw [measureReal_congr hE_ae]; simp [Measure.real]; linarith [hδ0]
  have ha_lt : a < 1 := lt_of_le_of_ne ha1 ha_eq
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ_eq)
  have hlog_a : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha ha_lt)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hlog_δ : 0 < Real.log (2 * (K : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith [hδ.2]))
  set cMax : ℝ≥0 := ⟨4 * (Real.log a) ^ 2 * σ ^ 2 / (N : ℝ), by positivity⟩
  have hcMax_pos : 0 < (cMax : ℝ) := by
    have : 0 < (Real.log a) ^ 2 := by rw [← neg_sq (Real.log a)]; exact sq_pos_of_pos hlog_a
    exact div_pos (by positivity) hNpos
  set tCoord : ℝ := 2 * Real.sqrt 2 * (-Real.log a) *
    Real.sqrt (Real.log (2 * (K : ℝ) / δ)) * σ / Real.sqrt (N : ℝ)
  have hsqrt_2K : Real.sqrt (2 * (K : ℝ)) = Real.sqrt (K : ℝ) * Real.sqrt 2 := by
    rw [mul_comm 2, Real.sqrt_mul hKpos.le]
  have hsqrt_t :
      Real.sqrt (K : ℝ) * tCoord = hoeffdingScoreConst K a δ * σ / Real.sqrt (N : ℝ) := by
    simp only [tCoord, hoeffdingScoreConst_def, hsqrt_2K]; ring
  have hsub := fun k ↦ hasSubgaussianMGF_scoreCoord hN ha hb hx hα hσ hIndep hMeas hMean hBound k
  have hexp_eq : Real.exp (-tCoord ^ 2 / (2 * (cMax : ℝ))) = δ / (2 * (K : ℝ)) := by
    have ht_sq : tCoord ^ 2 =
        8 * (Real.log a) ^ 2 * Real.log (2 * (K : ℝ) / δ) * σ ^ 2 / (N : ℝ) := by
      simp only [tCoord]; rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hlog_δ.le, Real.sq_sqrt hNpos.le, neg_sq]; ring
    have hlog_ne : Real.log a ≠ 0 := fun h ↦ by linarith
    rw [show -tCoord ^ 2 / (2 * (cMax : ℝ)) = Real.log (δ / (2 * (K : ℝ))) by
      rw [ht_sq, show (cMax : ℝ) = 4 * (Real.log a) ^ 2 * σ ^ 2 / (N : ℝ) from rfl,
        ← inv_div (2 * (K : ℝ)) δ, Real.log_inv]
      field_simp [hNpos.ne', hcMax_pos.ne', hlog_ne]; ring, Real.exp_log (by positivity)]
  have htail (k : Fin K) :
      P.real {ω | tCoord ≤ empiricalExponentScore x (fun i ↦ ε i ω) α k} +
        P.real {ω | tCoord ≤ -empiricalExponentScore x (fun i ↦ ε i ω) α k} ≤ δ / (K : ℝ) :=
    (add_le_add (((hsub k).measure_ge_le (by positivity : 0 ≤ tCoord)).trans_eq hexp_eq)
      (((hsub k).neg.measure_ge_le (by positivity : 0 ≤ tCoord)).trans_eq hexp_eq)).trans_eq
      (by field_simp [hKpos.ne']; ring)
  have hcompl_sub : Eᶜ ⊆ ⋃ k : Fin K,
      ({ω | tCoord ≤ empiricalExponentScore x (fun i ↦ ε i ω) α k} ∪
        {ω | tCoord ≤ -empiricalExponentScore x (fun i ↦ ε i ω) α k}) := by
    intro ω hω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hsqrt_t] at hω
    have hsq_lt : (K : ℝ) * tCoord ^ 2 < ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ^ 2 := by
      rw [← Real.sq_sqrt hKpos.le, ← mul_pow]
      exact pow_lt_pow_left₀ hω (by positivity) (by norm_num)
    rw [eucl_norm_sq_eq_sum_sq] at hsq_lt; by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
      not_le] at hnone
    have hsum_le : ∑ k : Fin K, (empiricalExponentScore x (fun i ↦ ε i ω) α k) ^ 2 ≤
        (K : ℝ) * tCoord ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ show
          (empiricalExponentScore x (fun i ↦ ε i ω) α k) ^ 2 ≤ tCoord ^ 2 by
        rw [← sq_abs (empiricalExponentScore x (fun i ↦ ε i ω) α k)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [(hnone k).2], by linarith [(hnone k).1]⟩) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    linarith
  have hcompl_le : P.real Eᶜ ≤ δ :=
    (measureReal_mono hcompl_sub).trans <| (measureReal_iUnion_fintype_le _).trans <|
      (Finset.sum_le_sum fun k _ ↦ (measureReal_union_le _ _).trans (htail k)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hKpos.ne'])
  have hE_null : NullMeasurableSet E P := by
    let εmk : Fin N → Ω → ℝ := fun i ↦ (hMeas i).mk (ε i)
    have hvec : Measurable fun ω ↦ empiricalExponentScore x (fun i ↦ εmk i ω) α := by
      rw [show (fun ω ↦ empiricalExponentScore x (fun i ↦ εmk i ω) α) = (WithLp.toLp 2) ∘
          fun ω k ↦ ∑ i : Fin N, (-(2 / (N : ℝ)) * logPowerBasisVec α (x i) k) * εmk i ω from
        funext fun ω ↦ by ext k; exact scoreCoord_eq_sum x (fun i ↦ εmk i ω) α k]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp <| measurable_pi_iff.mpr
        fun k ↦ Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hMeas i).measurable_mk
    have hEmk : MeasurableSet {ω | ‖empiricalExponentScore x (fun i ↦ εmk i ω) α‖ ≤
        hoeffdingScoreConst K a δ * σ / Real.sqrt (N : ℝ)} :=
      (continuous_norm.measurable.comp hvec) measurableSet_Iic
    refine hEmk.nullMeasurableSet.congr ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ (hMeas i).ae_eq_mk] with ω hω
    simp only [E, Set.mem_ofPred_eq, show empiricalExponentScore x (fun i ↦ εmk i ω) α =
      empiricalExponentScore x (fun i ↦ ε i ω) α by
        ext k; simp [empiricalExponentScore_apply, hω, εmk]]
  have hcompl_eq : P.real Eᶜ = 1 - P.real E := by
    rw [measureReal_compl₀ hE_null]; simp [Measure.real]
  linarith

/-- Explicit Hoeffding concentration factor
$2 \sqrt{2 K} \sqrt{\log(2 K / \delta)}$ for the empirical coefficient score norm on
$(0, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def hoeffdingCoeffScoreConst (K : ℕ) (δ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt (Real.log (2 * (K : ℝ) / δ))

/-- Definitional expansion of `hoeffdingCoeffScoreConst`. -/
theorem hoeffdingCoeffScoreConst_def (K : ℕ) (δ : ℝ) :
    hoeffdingCoeffScoreConst K δ =
      2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt (Real.log (2 * (K : ℝ) / δ)) := by rfl

/-- Strict positivity of `hoeffdingCoeffScoreConst` for `K ≥ 1` and `δ ∈ (0, 1]`. -/
theorem hoeffdingCoeffScoreConst_pos {K : ℕ} [NeZero K] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 < hoeffdingCoeffScoreConst K δ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hlog : 0 < Real.log (2 * (K : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  rw [hoeffdingCoeffScoreConst_def]; positivity

/-- Empirical coefficient score vector $g_c \in \mathbb{R}^K$ with coordinates
$(g_c)_k = -\frac{2}{N} \sum_{i=1}^N \epsilon_i x_i^{\alpha_k}$. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalCoeffScore {N K : ℕ} (x ε : Fin N → ℝ) (α : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ -(2 / (N : ℝ)) * ∑ i : Fin N, ε i * x i ^ α k

/-- Definitional expansion of `empiricalCoeffScore`. -/
theorem empiricalCoeffScore_def {N K : ℕ} (x ε : Fin N → ℝ) (α : Fin K → ℝ) :
    empiricalCoeffScore x ε α =
      WithLp.toLp 2 fun k ↦ -(2 / (N : ℝ)) * ∑ i : Fin N, ε i * x i ^ α k := by rfl

@[simp]
theorem empiricalCoeffScore_apply {N K : ℕ} (x ε : Fin N → ℝ) (α : Fin K → ℝ) (k : Fin K) :
    empiricalCoeffScore x ε α k = -(2 / (N : ℝ)) * ∑ i : Fin N, ε i * x i ^ α k := by rfl

private lemma coeffScoreCoord_eq_sum {N K : ℕ} (x ε : Fin N → ℝ) (α : Fin K → ℝ) (k : Fin K) :
    empiricalCoeffScore x ε α k = ∑ i : Fin N, (-(2 / (N : ℝ)) * x i ^ α k) * ε i := by
  rw [empiricalCoeffScore_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sq_coeffScoreWeight_sum_le {N K : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 < a)
    (hb : b ≤ 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) {α : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) (k : Fin K) :
    ∑ i : Fin N, (-(2 / (N : ℝ)) * x i ^ α k) ^ 2 ≤ 4 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (Finset.sum_le_sum fun i _ ↦ show (-(2 / (N : ℝ)) * x i ^ α k) ^ 2 ≤
      (2 / (N : ℝ)) ^ 2 by
    have hxi_pos : 0 < x i := lt_of_lt_of_le ha (hx i).1
    have hxi_le : x i ≤ 1 := le_trans (hx i).2 hb
    have hxpow : (x i ^ α k) ^ 2 ≤ 1 := by
      have h1 : x i ^ α k ≤ 1 := Real.rpow_le_one hxi_pos.le hxi_le (hα k)
      have h0 : 0 ≤ x i ^ α k := Real.rpow_nonneg hxi_pos.le _
      nlinarith
    calc (-(2 / (N : ℝ)) * x i ^ α k) ^ 2 = (2 / (N : ℝ)) ^ 2 * (x i ^ α k) ^ 2 := by ring
      _ ≤ (2 / (N : ℝ)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hxpow (sq_nonneg _)
      _ = (2 / (N : ℝ)) ^ 2 := mul_one _).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']; ring

private lemma hasSubgaussianMGF_coeffScoreCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {σ : ℝ} (hσ : 0 ≤ σ) {ε : Fin N → Ω → ℝ} (hIndep : ProbabilityTheory.iIndepFun ε P)
    (hMeas : ∀ i, AEMeasurable (ε i) P) (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) (k : Fin K) :
    HasSubgaussianMGF (fun ω ↦ empiricalCoeffScore x (fun i ↦ ε i ω) α k)
      ⟨4 * σ ^ 2 / (N : ℝ), by positivity⟩ P := by
  set w : Fin N → ℝ := fun i ↦ -(2 / (N : ℝ)) * x i ^ α k
  set cε : ℝ≥0 := (‖σ - (-σ)‖₊ / 2) ^ 2
  have hcε_val : (cε : ℝ) = σ ^ 2 := by
    have hnorm : (‖σ - (-σ)‖₊ : ℝ) = 2 * σ := by
      simp [Real.nnNorm_of_nonneg, show σ - (-σ) = 2 * σ by ring, two_mul, hσ]
    change ((‖σ - (-σ)‖₊ : ℝ) / 2) ^ 2 = σ ^ 2; rw [hnorm]; ring
  have hsub_ε : ∀ i : Fin N, HasSubgaussianMGF (ε i) cε P := fun i ↦
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hMeas i)
      (by filter_upwards [hBound i] with ω hω; exact abs_le.mp hω) (hMean i)
  have hIndep_w : ProbabilityTheory.iIndepFun (fun i ω ↦ w i * ε i ω) P :=
    hIndep.comp (fun i r ↦ w i * r) fun i ↦ measurable_const.mul measurable_id
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hIndep_w
    (s := Finset.univ) fun i _ ↦ (hsub_ε i).const_mul (w i)
  rw [show (fun ω ↦ ∑ i : Fin N, w i * ε i ω) =
      fun ω ↦ empiricalCoeffScore x (fun i ↦ ε i ω) α k from
      funext fun ω ↦ (coeffScoreCoord_eq_sum x (fun i ↦ ε i ω) α k).symm] at hsum
  refine hasSubgaussianMGF_of_le hsum (NNReal.coe_le_coe.mp ?_)
  have hterm : ∀ i : Fin N, ((⟨w i ^ 2, sq_nonneg (w i)⟩ * cε : ℝ≥0) : ℝ) = w i ^ 2 * σ ^ 2 :=
    fun i ↦ by rw [← hcε_val]; rfl
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (sq_coeffScoreWeight_sum_le hN ha hb hx hα k)
    (sq_nonneg _)).trans_eq (by change _ = 4 * σ ^ 2 / (N : ℝ); ring)

/-- High-probability Hoeffding tail bound for `empiricalCoeffScore` under independent zero-mean
bounded noise: for any `δ ∈ (0, 1)`, with probability at least `1 - δ`,
$\|g_c\|_2 \le C_{\mathrm{coeff}} \sigma / \sqrt{N}$ where
`C_coeff = hoeffdingCoeffScoreConst K δ`. -/
theorem empiricalCoeffScore_hoeffding_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N K : ℕ} [NeZero K] (hN : 0 < N)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) {σ δ : ℝ} (hσ : 0 ≤ σ)
    (hδ : δ ∈ Set.Ioo 0 1) {ε : Fin N → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun ε P) (hMeas : ∀ i, AEMeasurable (ε i) P)
    (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) (hBound : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) :
    1 - δ ≤ P.real {ω | ‖empiricalCoeffScore x (fun i ↦ ε i ω) α‖ ≤
      hoeffdingCoeffScoreConst K δ * σ / Real.sqrt (N : ℝ)} := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ0 : 0 < δ := hδ.1
  have hCpos : 0 < hoeffdingCoeffScoreConst K δ := hoeffdingCoeffScoreConst_pos hδ0 hδ.2.le
  set E : Set Ω := {ω | ‖empiricalCoeffScore x (fun i ↦ ε i ω) α‖ ≤
    hoeffdingCoeffScoreConst K δ * σ / Real.sqrt (N : ℝ)}
  by_cases hσ_eq : σ = 0
  · have hE_ae : E =ᵐ[P] Set.univ := by
      filter_upwards [ae_all_iff.mpr hBound] with ω hω
      have hg : empiricalCoeffScore x (fun i ↦ ε i ω) α = 0 := by
        ext k; simp [empiricalCoeffScore_apply, abs_nonpos_iff.mp (hσ_eq ▸ hω _)]
      simp [E, hg, hσ_eq]
    rw [measureReal_congr hE_ae]; simp [Measure.real]; linarith [hδ0]
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ_eq)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hlog_δ : 0 < Real.log (2 * (K : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith [hδ.2]))
  set cMax : ℝ≥0 := ⟨4 * σ ^ 2 / (N : ℝ), by positivity⟩
  have hcMax_pos : 0 < (cMax : ℝ) := div_pos (by positivity) hNpos
  set tCoord : ℝ := 2 * Real.sqrt 2 * Real.sqrt (Real.log (2 * (K : ℝ) / δ)) * σ / Real.sqrt (N : ℝ)
  have hsqrt_2K : Real.sqrt (2 * (K : ℝ)) = Real.sqrt (K : ℝ) * Real.sqrt 2 := by
    rw [mul_comm 2, Real.sqrt_mul hKpos.le]
  have hsqrt_t :
      Real.sqrt (K : ℝ) * tCoord = hoeffdingCoeffScoreConst K δ * σ / Real.sqrt (N : ℝ) := by
    simp only [tCoord, hoeffdingCoeffScoreConst_def, hsqrt_2K]; ring
  have hsub := fun k ↦
    hasSubgaussianMGF_coeffScoreCoord hN ha hb hx hα hσ hIndep hMeas hMean hBound k
  have hexp_eq : Real.exp (-tCoord ^ 2 / (2 * (cMax : ℝ))) = δ / (2 * (K : ℝ)) := by
    have ht_sq : tCoord ^ 2 = 8 * Real.log (2 * (K : ℝ) / δ) * σ ^ 2 / (N : ℝ) := by
      simp only [tCoord]; rw [div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hlog_δ.le, Real.sq_sqrt hNpos.le]; ring
    rw [show -tCoord ^ 2 / (2 * (cMax : ℝ)) = Real.log (δ / (2 * (K : ℝ))) by
      rw [ht_sq, show (cMax : ℝ) = 4 * σ ^ 2 / (N : ℝ) from rfl,
        ← inv_div (2 * (K : ℝ)) δ, Real.log_inv]
      field_simp [hNpos.ne', hcMax_pos.ne']; ring, Real.exp_log (by positivity)]
  have htail (k : Fin K) :
      P.real {ω | tCoord ≤ empiricalCoeffScore x (fun i ↦ ε i ω) α k} +
        P.real {ω | tCoord ≤ -empiricalCoeffScore x (fun i ↦ ε i ω) α k} ≤ δ / (K : ℝ) :=
    (add_le_add (((hsub k).measure_ge_le (by positivity : 0 ≤ tCoord)).trans_eq hexp_eq)
      (((hsub k).neg.measure_ge_le (by positivity : 0 ≤ tCoord)).trans_eq hexp_eq)).trans_eq
      (by field_simp [hKpos.ne']; ring)
  have hcompl_sub : Eᶜ ⊆ ⋃ k : Fin K,
      ({ω | tCoord ≤ empiricalCoeffScore x (fun i ↦ ε i ω) α k} ∪
        {ω | tCoord ≤ -empiricalCoeffScore x (fun i ↦ ε i ω) α k}) := by
    intro ω hω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hsqrt_t] at hω
    have hsq_lt : (K : ℝ) * tCoord ^ 2 < ‖empiricalCoeffScore x (fun i ↦ ε i ω) α‖ ^ 2 := by
      rw [← Real.sq_sqrt hKpos.le, ← mul_pow]
      exact pow_lt_pow_left₀ hω (by positivity) (by norm_num)
    rw [eucl_norm_sq_eq_sum_sq] at hsq_lt; by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
      not_le] at hnone
    have hsum_le : ∑ k : Fin K, (empiricalCoeffScore x (fun i ↦ ε i ω) α k) ^ 2 ≤
        (K : ℝ) * tCoord ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ show
          (empiricalCoeffScore x (fun i ↦ ε i ω) α k) ^ 2 ≤ tCoord ^ 2 by
        rw [← sq_abs (empiricalCoeffScore x (fun i ↦ ε i ω) α k)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [(hnone k).2], by linarith [(hnone k).1]⟩) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    linarith
  have hcompl_le : P.real Eᶜ ≤ δ :=
    (measureReal_mono hcompl_sub).trans <| (measureReal_iUnion_fintype_le _).trans <|
      (Finset.sum_le_sum fun k _ ↦ (measureReal_union_le _ _).trans (htail k)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hKpos.ne'])
  have hE_null : NullMeasurableSet E P := by
    let εmk : Fin N → Ω → ℝ := fun i ↦ (hMeas i).mk (ε i)
    have hvec : Measurable fun ω ↦ empiricalCoeffScore x (fun i ↦ εmk i ω) α := by
      rw [show (fun ω ↦ empiricalCoeffScore x (fun i ↦ εmk i ω) α) = (WithLp.toLp 2) ∘
          fun ω k ↦ ∑ i : Fin N, (-(2 / (N : ℝ)) * x i ^ α k) * εmk i ω from
        funext fun ω ↦ by ext k; exact coeffScoreCoord_eq_sum x (fun i ↦ εmk i ω) α k]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp <| measurable_pi_iff.mpr
        fun k ↦ Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hMeas i).measurable_mk
    have hEmk : MeasurableSet {ω | ‖empiricalCoeffScore x (fun i ↦ εmk i ω) α‖ ≤
        hoeffdingCoeffScoreConst K δ * σ / Real.sqrt (N : ℝ)} :=
      (continuous_norm.measurable.comp hvec) measurableSet_Iic
    refine hEmk.nullMeasurableSet.congr ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ (hMeas i).ae_eq_mk] with ω hω
    simp only [E, Set.mem_ofPred_eq, show empiricalCoeffScore x (fun i ↦ εmk i ω) α =
      empiricalCoeffScore x (fun i ↦ ε i ω) α by
        ext k; simp [empiricalCoeffScore_apply, hω, εmk]]
  have hcompl_eq : P.real Eᶜ = 1 - P.real E := by
    rw [measureReal_compl₀ hE_null]; simp [Measure.real]
  linarith

end ScoreConcentration

/-! ### 2. Gauss-Newton Exponent Hessian Invertibility and Linearized Step Bound -/

section LinearizedGaussNewton

/-- Under any uniform quadratic lower bound $v^\top \widetilde{G} v \ge \kappa_G \|v\|_2^2$ with
$\kappa_G > 0$ and nonzero coefficients $c_k^* \ne 0$, the Gauss-Newton exponent Hessian
$H_{\mu\mu} = 2 D \widetilde{G} D$ is strictly positive definite. -/
theorem posDef_gaussNewtonExponentHessian_of_curv {N K : ℕ} {x : Fin N → ℝ}
    {α cStar : Fin K → ℝ} {κ_G : ℝ} (hκ : 0 < κ_G)
    (hcurv : ∀ v : Fin K → ℝ,
      κ_G * (∑ k : Fin K, v k ^ 2) ≤
        ∑ j : Fin K, ∑ k : Fin K, v j * logPowerGramMatrix x α j k * v k)
    (hc : ∀ k, cStar k ≠ 0) :
    (gaussNewtonExponentHessian x α cStar).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext j k; simp only [Matrix.conjTranspose_apply, star_trivial,
      gaussNewtonExponentHessian_apply, logPowerGramMatrix_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (logPowerBasisVec α (x i) k) _]; ring
  · have hquad : star v ⬝ᵥ (gaussNewtonExponentHessian x α cStar *ᵥ v) = 2 * ∑ j : Fin K,
        ∑ k : Fin K, (cStar j * v j) * logPowerGramMatrix x α j k * (cStar k * v k) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, gaussNewtonExponentHessian_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hcv : 0 < ∑ k : Fin K, (cStar k * v k) ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hv ?_
      ext k; exact (mul_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ sq_nonneg _).mp h0.symm k (Finset.mem_univ k)))).resolve_left (hc k)
    rw [hquad]; exact (mul_pos zero_lt_two (mul_pos hκ hcv)).trans_le
      (mul_le_mul_of_nonneg_left (hcurv (fun k ↦ cStar k * v k)) zero_le_two)

/-- Under a positive quadratic curvature lower bound on $\widetilde{G}$ and $c_k^* \ne 0$,
`mulVec` for `gaussNewtonExponentHessian x α cStar` is injective (invertible). -/
theorem injective_mulVec_gaussNewtonExponentHessian_of_curv {N K : ℕ} {x : Fin N → ℝ}
    {α cStar : Fin K → ℝ} {κ_G : ℝ} (hκ : 0 < κ_G)
    (hcurv : ∀ v : Fin K → ℝ,
      κ_G * (∑ k : Fin K, v k ^ 2) ≤
        ∑ j : Fin K, ∑ k : Fin K, v j * logPowerGramMatrix x α j k * v k)
    (hc : ∀ k, cStar k ≠ 0) :
    Function.Injective (gaussNewtonExponentHessian x α cStar).mulVec := by
  have hpd := posDef_gaussNewtonExponentHessian_of_curv hκ hcurv hc
  intro u v huv; by_contra hne
  have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- Euclidean error bound for any solution $\delta\mu$ to the linearized Gauss-Newton normal
equation $H_{\mu\mu} \delta\mu = - D g$:
$\|\delta\mu\|_2 \le \|g\|_2 / (2 c_{\min} \kappa_G)$. -/
theorem gaussNewton_linearized_step_norm_le {N K : ℕ} [NeZero K] {x ε : Fin N → ℝ}
    {α cStar δμ : Fin K → ℝ} {κ_G : ℝ} (hκ : 0 < κ_G)
    (hcurv : ∀ v : Fin K → ℝ,
      κ_G * (∑ k : Fin K, v k ^ 2) ≤
        ∑ j : Fin K, ∑ k : Fin K, v j * logPowerGramMatrix x α j k * v k)
    (hc : ∀ k, cStar k ≠ 0)
    (hEq : gaussNewtonExponentHessian x α cStar *ᵥ δμ =
      -(fun k ↦ cStar k * empiricalExponentScore x ε α k)) :
    ‖WithLp.toLp 2 δμ‖ ≤ ‖empiricalExponentScore x ε α‖ / (2 * minAbsCoeff cStar * κ_G) := by
  set w : Fin K → ℝ := fun k ↦ 2 * cStar k * δμ k
  have hcMin_pos : 0 < minAbsCoeff cStar := (minAbsCoeff_pos_iff cStar).mpr hc
  have hw_eq : logPowerGramMatrix x α *ᵥ w = -(fun k ↦ empiricalExponentScore x ε α k) := by
    ext j; have hj := congrFun hEq j
    simp only [Matrix.mulVec, dotProduct, gaussNewtonExponentHessian_apply, Pi.neg_apply] at hj ⊢
    rw [show ∑ k : Fin K, 2 * cStar j * logPowerGramMatrix x α j k * cStar k * δμ k =
        cStar j * ∑ k : Fin K, logPowerGramMatrix x α j k * w k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [w]; ring] at hj
    exact mul_left_cancel₀ (hc j) (by linarith)
  have hquad_dot : ∑ j : Fin K, ∑ k : Fin K, w j * logPowerGramMatrix x α j k * w k =
      -∑ j : Fin K, w j * empiricalExponentScore x ε α j := by
    rw [show ∑ j : Fin K, ∑ k : Fin K, w j * logPowerGramMatrix x α j k * w k = ∑ j : Fin K,
        w j * (logPowerGramMatrix x α *ᵥ w) j from Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring, hw_eq]
    simp [mul_neg, Finset.sum_neg_distrib]
  have hw_bound : ‖WithLp.toLp 2 w‖ ≤ ‖empiricalExponentScore x ε α‖ / κ_G := by
    by_cases hw0 : ‖WithLp.toLp 2 w‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖WithLp.toLp 2 w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have h1 : κ_G * ‖WithLp.toLp 2 w‖ ^ 2 ≤
          ‖WithLp.toLp 2 w‖ * ‖empiricalExponentScore x ε α‖ := by
        rw [eucl_norm_sq_eq_sum_sq]; refine (hcurv w).trans (hquad_dot ▸ ?_)
        linarith [(abs_le.mp (abs_sum_mul_le_norm_mul_norm (WithLp.toLp 2 w)
          (empiricalExponentScore x ε α))).1]
      rw [le_div_iff₀ hκ]; nlinarith
  have hcomp : (2 * minAbsCoeff cStar) * ‖WithLp.toLp 2 δμ‖ ≤ ‖WithLp.toLp 2 w‖ := by
    rw [show ‖WithLp.toLp 2 w‖ = 2 * ‖WithLp.toLp 2 fun k ↦ cStar k * δμ k‖ by
      rw [show WithLp.toLp 2 w = (2 : ℝ) • WithLp.toLp 2 fun k ↦ cStar k * δμ k by
        ext k; simp [w, mul_assoc], norm_smul, Real.norm_of_nonneg zero_le_two]]
    linarith [minAbsCoeff_mul_norm_le cStar δμ]
  have h2c : 0 < 2 * minAbsCoeff cStar := by positivity
  exact (((le_div_iff₀ h2c).mpr (by linarith)).trans
    (div_le_div_of_nonneg_right hw_bound h2c.le)).trans_eq (by ring)

/-- Coordinatewise error bound for any solution $\delta\mu$ to the linearized Gauss-Newton normal
equation $H_{\mu\mu} \delta\mu = -D g$. -/
theorem gaussNewton_linearized_step_coord_le {N K : ℕ} [NeZero K] {x ε : Fin N → ℝ}
    {α cStar δμ : Fin K → ℝ} {κ_G : ℝ} (hκ : 0 < κ_G)
    (hcurv : ∀ v : Fin K → ℝ,
      κ_G * (∑ k : Fin K, v k ^ 2) ≤
        ∑ j : Fin K, ∑ k : Fin K, v j * logPowerGramMatrix x α j k * v k)
    (hc : ∀ k, cStar k ≠ 0)
    (hEq : gaussNewtonExponentHessian x α cStar *ᵥ δμ =
      -(fun k ↦ cStar k * empiricalExponentScore x ε α k)) (k : Fin K) :
    |δμ k| ≤ ‖empiricalExponentScore x ε α‖ / (2 * minAbsCoeff cStar * κ_G) :=
  le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 δμ) k)
    (gaussNewton_linearized_step_norm_le hκ hcurv hc hEq)

/-- Two-exponent linearized Gauss-Newton bound under `IsTwoIntervalWellSpread`: there exists
$C_{\mathrm{curv}} > 0$ depending only on the box and sampling geometry such that every solution
to $H_{\mu\mu} \delta\mu = -D g$ satisfies $\|\delta\mu\|_2 \le \|g\|_2 / (2 C_{\mathrm{curv}}
c_{\min} \Delta^2)$. -/
theorem gaussNewton_linearized_step_two_exponent {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ}
    (hμMin : 0 < μMin) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hb₁a₂ : b₁ < a₂)
    (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1) (hρ : 0 < ρ) :
    ∃ C_curv > 0, ∀ {N : ℕ}, 0 < N → ∀ {x : Fin N → ℝ},
      IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x →
      ∀ {α cStar : Fin 2 → ℝ}, ExponentsInBox μMin μMax α → α 0 ≠ α 1 →
      (∀ k, cStar k ≠ 0) → ∀ (ε : Fin N → ℝ) (δμ : Fin 2 → ℝ),
        gaussNewtonExponentHessian x α cStar *ᵥ δμ =
          -(fun k ↦ cStar k * empiricalExponentScore x ε α k) →
        ‖WithLp.toLp 2 δμ‖ ≤
          ‖empiricalExponentScore x ε α‖ /
            (2 * C_curv * minAbsCoeff cStar * minExponentSeparation (le_refl 2) α ^ 2) := by
  obtain ⟨C_curv, hC_pos, hcurv⟩ :=
    two_exponent_logPowerGram_lower_bound (μMax := μMax) hμMin ha₁ hab₁ hb₁a₂ hab₂ hb₂ hρ
  refine ⟨C_curv, hC_pos, fun hN x hx α cStar hαBox hαNe hc ε δμ hEq ↦ ?_⟩
  have hΔ_pos : 0 < minExponentSeparation (le_refl 2) α := by
    rw [minExponentSeparation_fin_two]; exact abs_pos.mpr (sub_ne_zero.mpr hαNe)
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    gaussNewton_linearized_step_norm_le (by positivity) (hcurv hN hx hαBox) hc hEq

end LinearizedGaussNewton

/-! ### 3. Nonlinear Empirical-Loss Local Stability and Two-Exponent Recovery -/

section NonlinearStability

/-- Explicit second-order Taylor remainder bound for `msnAnsatz`: for $x_i \in [a_1, b_2]
\subseteq (0, 1]$, nonnegative $\alpha$, and $|(\mu_k - \alpha_k) \log a_1| \le 1$, first-order
linearization error is bounded by $(\log a_1)^2 \sum_k |c_k^*| (\mu_k - \alpha_k)^2$. -/
theorem abs_msnAnsatz_sub_linear_le {K : ℕ} {a₁ b₂ xi : ℝ} (ha₁ : 0 < a₁) (hb₂ : b₂ ≤ 1)
    (hxi : xi ∈ Set.Icc a₁ b₂) {α cStar μ : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hloc : ∀ k, |(μ k - α k) * Real.log a₁| ≤ 1) :
    |(msnAnsatz μ cStar xi - msnAnsatz α cStar xi) -
        ∑ k : Fin K, cStar k * logPowerBasisVec α xi k * (μ k - α k)| ≤
      (Real.log a₁) ^ 2 * ∑ k : Fin K, |cStar k| * (μ k - α k) ^ 2 := by
  have hxi_pos : 0 < xi := lt_of_lt_of_le ha₁ hxi.1
  have hxi_le_one : xi ≤ 1 := le_trans hxi.2 hb₂
  have hlog_abs : |Real.log xi| ≤ -Real.log a₁ := by
    rw [abs_of_nonpos (Real.log_nonpos hxi_pos.le hxi_le_one)]
    exact neg_le_neg (Real.log_le_log ha₁ hxi.1)
  have hlog_a₁ : |Real.log a₁| = -Real.log a₁ :=
    abs_of_nonpos (Real.log_nonpos ha₁.le (le_trans hxi.1 hxi_le_one))
  have hterm (k : Fin K) :
      |cStar k * (xi ^ μ k - xi ^ α k - logPowerBasisVec α xi k * (μ k - α k))| ≤
        (Real.log a₁) ^ 2 * (|cStar k| * (μ k - α k) ^ 2) := by
    have hdiff : xi ^ μ k - xi ^ α k - logPowerBasisVec α xi k * (μ k - α k) =
        xi ^ α k * (Real.exp ((μ k - α k) * Real.log xi) - 1 - (μ k - α k) * Real.log xi) := by
      rw [show xi ^ μ k = xi ^ α k * Real.exp ((μ k - α k) * Real.log xi) by
        rw [mul_comm (μ k - α k), ← Real.rpow_def_of_pos hxi_pos, ← Real.rpow_add hxi_pos,
          add_sub_cancel], logPowerBasisVec_apply]; ring
    have harg : |(μ k - α k) * Real.log xi| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _)).trans
        (by rw [← hlog_a₁, ← abs_mul]; exact hloc k)
    have hsq : (Real.log xi) ^ 2 ≤ (Real.log a₁) ^ 2 := by
      rw [← sq_abs (Real.log xi), ← sq_abs (Real.log a₁), hlog_a₁]
      exact pow_le_pow_left₀ (abs_nonneg _) hlog_abs 2
    have hexp : |Real.exp ((μ k - α k) * Real.log xi) - 1 - (μ k - α k) * Real.log xi| ≤
        (Real.log a₁) ^ 2 * (μ k - α k) ^ 2 := (Real.abs_exp_sub_one_sub_id_le harg).trans <| by
      rw [mul_pow, mul_comm ((μ k - α k) ^ 2)]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_pos_of_pos hxi_pos _).le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_one hxi_pos.le hxi_le_one (hα k))
      hexp (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans_eq (by ring)
  rw [show (msnAnsatz μ cStar xi - msnAnsatz α cStar xi) -
      ∑ k : Fin K, cStar k * logPowerBasisVec α xi k * (μ k - α k) =
      ∑ k : Fin K, cStar k * (xi ^ μ k - xi ^ α k - logPowerBasisVec α xi k * (μ k - α k)) by
    simp only [msnAnsatz_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)

/-- Weighted empirical-loss lower bound in terms of $u_k = c_k^* (\mu_k - \alpha_k)$ and
$\delta = \mu - \alpha$, avoiding any $c_{\max} / c_{\min}$ condition-number loss. -/
theorem msnEmpiricalLoss_sub_ge_weighted {N K : ℕ} (hN : 0 < N) {a₁ b₂ : ℝ} (ha₁ : 0 < a₁)
    (hb₂ : b₂ ≤ 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a₁ b₂) {α cStar μ : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) {σ : ℝ} {ε : Fin N → ℝ} (hε : ∀ i, |ε i| ≤ σ)
    (hloc : ∀ k, |(μ k - α k) * Real.log a₁| ≤ 1) :
    let u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun k ↦ cStar k * (μ k - α k)
    let δ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (μ - α)
    (∑ j : Fin K, ∑ k : Fin K, u j * logPowerGramMatrix x α j k * u k) +
        (∑ k : Fin K, u k * empiricalExponentScore x ε α k) -
        2 * (-Real.log a₁) ^ 3 * Real.sqrt (K : ℝ) * ‖u‖ ^ 2 * ‖δ‖ -
        2 * σ * (Real.log a₁) ^ 2 * ‖u‖ * ‖δ‖ ≤
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μ cStar -
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) α cStar := by
  intro u δ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog_nonneg : 0 ≤ -Real.log a₁ := neg_nonneg.mpr
    (Real.log_nonpos ha₁.le (le_trans (hx ⟨0, hN⟩).1 (le_trans (hx ⟨0, hN⟩).2 hb₂)))
  let L : Fin N → ℝ := fun i ↦ ∑ k : Fin K, u k * logPowerBasisVec α (x i) k
  let R : Fin N → ℝ := fun i ↦ (msnAnsatz μ cStar (x i) - msnAnsatz α cStar (x i)) - L i
  have hR_le (i : Fin N) : |R i| ≤ (Real.log a₁) ^ 2 * ‖u‖ * ‖δ‖ := by
    have hcs : ∑ k : Fin K, |cStar k| * (μ k - α k) ^ 2 ≤ ‖u‖ * ‖δ‖ := by
      rw [Finset.sum_congr rfl fun k _ ↦ show |cStar k| * (μ k - α k) ^ 2 = |u k| * |δ k| by
        change |cStar k| * (μ k - α k) ^ 2 = |cStar k * (μ k - α k)| * |μ k - α k|
        rw [abs_mul, ← sq_abs (μ k - α k), sq]; ring]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, eucl_norm_sq_eq_sum_sq u, eucl_norm_sq_eq_sum_sq δ]
      simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (|u ·|) (|δ ·|)
    rw [show R i = (msnAnsatz μ cStar (x i) - msnAnsatz α cStar (x i)) -
        ∑ k : Fin K, cStar k * logPowerBasisVec α (x i) k * (μ k - α k) by
      simp only [R, L]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        change (cStar k * (μ k - α k)) * logPowerBasisVec α (x i) k = _; ring]
    exact ((abs_msnAnsatz_sub_linear_le (cStar := cStar) ha₁ hb₂ (hx i) hα hloc).trans
      (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))).trans_eq (by ring)
  have hL_le (i : Fin N) : |L i| ≤ (-Real.log a₁) * Real.sqrt (K : ℝ) * ‖u‖ := by
    have hphi : ‖WithLp.toLp 2 (fun k ↦ logPowerBasisVec α (x i) k)‖ ≤
        Real.sqrt (K : ℝ) * (-Real.log a₁) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [eucl_norm_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      refine (Finset.sum_le_sum fun k _ ↦ show logPowerBasisVec α (x i) k ^ 2 ≤
          (-Real.log a₁) ^ 2 by
        rw [← sq_abs (logPowerBasisVec α (x i) k)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_logPowerBasisVec_le ha₁ hb₂ (hx i) hα k) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    exact ((abs_sum_mul_le_norm_mul_norm u _).trans
      (mul_le_mul_of_nonneg_left hphi (norm_nonneg _))).trans_eq (by ring)
  have hpoint (i : Fin N) :
      L i ^ 2 - 2 * ε i * L i - 2 * (-Real.log a₁) ^ 3 * Real.sqrt (K : ℝ) * ‖u‖ ^ 2 * ‖δ‖ -
          2 * σ * (Real.log a₁) ^ 2 * ‖u‖ * ‖δ‖ ≤
        (msnAnsatz α cStar (x i) + ε i - msnAnsatz μ cStar (x i)) ^ 2 -
          (msnAnsatz α cStar (x i) + ε i - msnAnsatz α cStar (x i)) ^ 2 := by
    rw [show msnAnsatz α cStar (x i) + ε i - msnAnsatz μ cStar (x i) = ε i - (L i + R i) by
      simp only [R]; ring, show msnAnsatz α cStar (x i) + ε i - msnAnsatz α cStar (x i) = ε i by
      ring]
    have hσ_nonneg : 0 ≤ σ := le_trans (abs_nonneg _) (hε i)
    have hLR : |2 * L i * R i| ≤ 2 * (-Real.log a₁) ^ 3 * Real.sqrt (K : ℝ) * ‖u‖ ^ 2 * ‖δ‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hL_le i) zero_le_two) (hR_le i)
        (abs_nonneg _) (by positivity)).trans_eq (by rw [← neg_sq (Real.log a₁)]; ring)
    have hεR : |2 * ε i * R i| ≤ 2 * σ * (Real.log a₁) ^ 2 * ‖u‖ * ‖δ‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hε i) zero_le_two) (hR_le i)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    nlinarith [sq_nonneg (R i), (abs_le.mp hLR).1, (abs_le.mp hεR).2]
  have hsum_le := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpoint i) hNpos.le
  have hscore_eq : (∑ i : Fin N, 2 * ε i * L i) / (N : ℝ) =
      -∑ k : Fin K, u k * empiricalExponentScore x ε α k := by
    simp only [L, Finset.mul_sum, empiricalExponentScore_apply, Finset.sum_div]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have havg (C : ℝ) : (∑ _i : Fin N, C) / (N : ℝ) = C := by
    simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
  simp only [Finset.sum_sub_distrib, sub_div] at hsum_le
  rw [hscore_eq, havg, havg] at hsum_le; dsimp only [L] at hsum_le
  rw [← logPowerGramMatrix_quadForm] at hsum_le
  simp only [msnEmpiricalLoss_eq_sum, Fintype.card_fin]; linarith

/-- Norm-form nonlinear empirical-loss expansion in terms of $\|\mu - \alpha\|_2^3$ and
$\sigma \|\mu - \alpha\|_2^2$. -/
theorem msnEmpiricalLoss_sub_ge_norm {N K : ℕ} (hN : 0 < N) {a₁ b₂ : ℝ} (ha₁ : 0 < a₁)
    (hb₂ : b₂ ≤ 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a₁ b₂) {α cStar μ : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ α k) {σ : ℝ} {ε : Fin N → ℝ} (hε : ∀ i, |ε i| ≤ σ)
    (hloc : ∀ k, |(μ k - α k) * Real.log a₁| ≤ 1) :
    let δ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (μ - α)
    let C_cubic : ℝ := 2 * (-Real.log a₁) ^ 3 * Real.sqrt (K : ℝ) * ‖WithLp.toLp 2 cStar‖ ^ 2
    let C_noise : ℝ := 2 * (Real.log a₁) ^ 2 * ‖WithLp.toLp 2 cStar‖
    (∑ j : Fin K, ∑ k : Fin K,
        (μ j - α j) * logPowerGramMatrix x α j k * (cStar j * cStar k * (μ k - α k))) +
        (∑ k : Fin K, cStar k * empiricalExponentScore x ε α k * (μ k - α k)) -
        C_cubic * ‖δ‖ ^ 3 - C_noise * σ * ‖δ‖ ^ 2 ≤
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μ cStar -
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) α cStar := by
  intro δ C_cubic C_noise
  set u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun k ↦ cStar k * (μ k - α k)
  have hlog_nonneg : 0 ≤ -Real.log a₁ := neg_nonneg.mpr
    (Real.log_nonpos ha₁.le (le_trans (hx ⟨0, hN⟩).1 (le_trans (hx ⟨0, hN⟩).2 hb₂)))
  have hu_le : ‖u‖ ≤ ‖WithLp.toLp 2 cStar‖ * ‖δ‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, eucl_norm_sq_eq_sum_sq u, eucl_norm_sq_eq_sum_sq,
      eucl_norm_sq_eq_sum_sq δ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc (cStar k * (μ k - α k)) ^ 2 = cStar k ^ 2 * (μ k - α k) ^ 2 := by ring
      _ ≤ (∑ j : Fin K, cStar j ^ 2) * (μ k - α k) ^ 2 := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (cStar j)) (Finset.mem_univ k)) (sq_nonneg _)
  have hbase := msnEmpiricalLoss_sub_ge_weighted (cStar := cStar) hN ha₁ hb₂ hx hα hε hloc
  dsimp only at hbase
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ show
        u j * logPowerGramMatrix x α j k * u k =
          (μ j - α j) * logPowerGramMatrix x α j k * (cStar j * cStar k * (μ k - α k)) by
        change (cStar j * (μ j - α j)) * logPowerGramMatrix x α j k *
          (cStar k * (μ k - α k)) = _; ring,
      Finset.sum_congr rfl fun k _ ↦ show u k * empiricalExponentScore x ε α k =
          cStar k * empiricalExponentScore x ε α k * (μ k - α k) by
        change (cStar k * (μ k - α k)) * empiricalExponentScore x ε α k = _; ring] at hbase
  have hσ_nonneg : 0 ≤ σ := le_trans (abs_nonneg _) (hε ⟨0, hN⟩)
  have hu_sq : ‖u‖ ^ 2 ≤ (‖WithLp.toLp 2 cStar‖ * ‖δ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu_le 2
  have hcubic :
      2 * (-Real.log a₁) ^ 3 * Real.sqrt (K : ℝ) * ‖u‖ ^ 2 * ‖δ‖ ≤ C_cubic * ‖δ‖ ^ 3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_sq (by positivity))
      (norm_nonneg _)).trans_eq (by simp only [C_cubic]; ring)
  have hnoise : 2 * σ * (Real.log a₁) ^ 2 * ‖u‖ * ‖δ‖ ≤ C_noise * σ * ‖δ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le (by positivity))
      (norm_nonneg _)).trans_eq (by simp only [C_noise]; ring)
  linarith

/-- Local Euclidean radius around $\alpha$ ensuring the second-order Taylor remainder is dominated
by the quadratic Gram curvature $\kappa_G$. -/
@[nolint defsWithUnderscore]
noncomputable def localExponentRadius (K : ℕ) (a κ_G : ℝ) : ℝ :=
  min (1 / (-Real.log a)) (κ_G / (8 * (-Real.log a) ^ 3 * Real.sqrt (K : ℝ)))

/-- Definitional expansion of `localExponentRadius`. -/
theorem localExponentRadius_def (K : ℕ) (a κ_G : ℝ) :
    localExponentRadius K a κ_G =
      min (1 / (-Real.log a)) (κ_G / (8 * (-Real.log a) ^ 3 * Real.sqrt (K : ℝ))) := by rfl

/-- Strict positivity of `localExponentRadius` for `K ≥ 1`, `a ∈ (0, 1)`, and `κ_G > 0`. -/
theorem localExponentRadius_pos {K : ℕ} [NeZero K] {a κ_G : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hκ : 0 < κ_G) : 0 < localExponentRadius K a κ_G := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hlog : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha0 ha1)
  rw [localExponentRadius_def]; exact lt_min (by positivity) (by positivity)

/-- Noise amplitude threshold ensuring noise-remainder cross terms stay dominated by
$\kappa_G$. -/
@[nolint defsWithUnderscore]
noncomputable def localNoiseThreshold (a κ_G cMin : ℝ) : ℝ :=
  κ_G * cMin / (8 * (Real.log a) ^ 2)

/-- Definitional expansion of `localNoiseThreshold`. -/
theorem localNoiseThreshold_def (a κ_G cMin : ℝ) :
    localNoiseThreshold a κ_G cMin = κ_G * cMin / (8 * (Real.log a) ^ 2) := by rfl

/-- Strict positivity of `localNoiseThreshold` for `a ∈ (0, 1)`, `κ_G > 0`, and `cMin > 0`. -/
theorem localNoiseThreshold_pos {a κ_G cMin : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ_G) (hcMin : 0 < cMin) : 0 < localNoiseThreshold a κ_G cMin := by
  have hlog : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha0 ha1)
  have : 0 < (Real.log a) ^ 2 := by rw [← neg_sq (Real.log a)]; exact sq_pos_of_pos hlog
  rw [localNoiseThreshold_def]; positivity

/-- Local nonlinear empirical-loss stability under a quadratic Gram curvature lower bound
$v^\top \widetilde{G} v \ge \kappa_G \|v\|_2^2$: any $\hat{\mu}$ in the basin
$\|\hat{\mu} - \alpha\|_2 \le r_0$ achieving empirical loss at most that of $\alpha$ at fixed true
coefficients $c^*$ satisfies
$\|\hat{\mu} - \alpha\|_2 \le 2 \|g\|_2 / (c_{\min} \kappa_G)$ when $\sigma \le \sigma_0$. -/
theorem nonlinear_empirical_stability_of_curv {N K : ℕ} [NeZero K] (hN : 0 < N)
    {a₁ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₂ : b₂ < 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a₁ b₂)
    {α cStar μHat : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hc : ∀ k, cStar k ≠ 0)
    {κ_G : ℝ} (hκ : 0 < κ_G)
    (hcurv : ∀ v : Fin K → ℝ,
      κ_G * (∑ k : Fin K, v k ^ 2) ≤
        ∑ j : Fin K, ∑ k : Fin K, v j * logPowerGramMatrix x α j k * v k)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ localNoiseThreshold a₁ κ_G (minAbsCoeff cStar))
    {ε : Fin N → ℝ} (hε : ∀ i, |ε i| ≤ σ)
    (hball : ‖WithLp.toLp 2 (μHat - α)‖ ≤ localExponentRadius K a₁ κ_G)
    (hmin : msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) μHat cStar ≤
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i) α cStar) :
    permMaxExponentError μHat α ≤ ‖WithLp.toLp 2 (μHat - α)‖ ∧
      ‖WithLp.toLp 2 (μHat - α)‖ ≤
        2 * ‖empiricalExponentScore x ε α‖ / (minAbsCoeff cStar * κ_G) := by
  have ha₁_lt : a₁ < 1 := lt_of_le_of_lt (le_trans (hx ⟨0, hN⟩).1 (hx ⟨0, hN⟩).2) hb₂
  have hlog : 0 < -Real.log a₁ := neg_pos.mpr (Real.log_neg ha₁ ha₁_lt)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hcMin_pos : 0 < minAbsCoeff cStar := (minAbsCoeff_pos_iff cStar).mpr hc
  set δ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (μHat - α)
  set u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun k ↦ cStar k * (μHat k - α k)
  have hcoord (k : Fin K) : |μHat k - α k| ≤ ‖δ‖ := by
    simpa [δ, Real.norm_eq_abs] using PiLp.norm_apply_le δ k
  have hloc (k : Fin K) : |(μHat k - α k) * Real.log a₁| ≤ 1 := by
    rw [abs_mul, abs_of_nonpos (Real.log_nonpos ha₁.le ha₁_lt.le)]
    have hr1 : ‖δ‖ ≤ 1 / (-Real.log a₁) :=
      hball.trans (localExponentRadius_def K a₁ κ_G ▸ min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right ((hcoord k).trans hr1) hlog.le).trans_eq
      (one_div_mul_cancel hlog.ne')
  have hloss := msnEmpiricalLoss_sub_ge_weighted (cStar := cStar) hN ha₁ hb₂.le hx hα hε hloc
  have hgram : κ_G * ‖u‖ ^ 2 ≤
      ∑ j : Fin K, ∑ k : Fin K, u j * logPowerGramMatrix x α j k * u k := by
    rw [eucl_norm_sq_eq_sum_sq u]; exact hcurv u
  have hscore : -(‖u‖ * ‖empiricalExponentScore x ε α‖) ≤
      ∑ k : Fin K, u k * empiricalExponentScore x ε α k :=
    (abs_le.mp (abs_sum_mul_le_norm_mul_norm u (empiricalExponentScore x ε α))).1
  have hlog_ne : Real.log a₁ ≠ 0 := fun h ↦ by linarith
  have hr2 : ‖δ‖ ≤ κ_G / (8 * (-Real.log a₁) ^ 3 * Real.sqrt (K : ℝ)) :=
    hball.trans (localExponentRadius_def K a₁ κ_G ▸ min_le_right _ _)
  have hcubic :
      2 * (-Real.log a₁) ^ 3 * Real.sqrt (K : ℝ) * ‖u‖ ^ 2 * ‖δ‖ ≤ (κ_G / 4) * ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hr2 (by positivity)).trans_eq
      (by field_simp [hlog_ne, hKpos.ne']; ring)
  have hδ_le : ‖δ‖ ≤ ‖u‖ / minAbsCoeff cStar := (le_div_iff₀ hcMin_pos).mpr
    ((mul_comm ‖δ‖ _).trans_le (minAbsCoeff_mul_norm_le cStar (μHat - α)))
  have hnoise : 2 * σ * (Real.log a₁) ^ 2 * ‖u‖ * ‖δ‖ ≤ (κ_G / 4) * ‖u‖ ^ 2 := by
    have hσ_le : σ ≤ κ_G * minAbsCoeff cStar / (8 * (Real.log a₁) ^ 2) := by
      simpa [localNoiseThreshold_def] using hσ
    calc 2 * σ * (Real.log a₁) ^ 2 * ‖u‖ * ‖δ‖
        ≤ 2 * σ * (Real.log a₁) ^ 2 * ‖u‖ * (‖u‖ / minAbsCoeff cStar) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ ≤ 2 * (κ_G * minAbsCoeff cStar / (8 * (Real.log a₁) ^ 2)) *
            (Real.log a₁) ^ 2 * ‖u‖ * (‖u‖ / minAbsCoeff cStar) := by gcongr
      _ = (κ_G / 4) * ‖u‖ ^ 2 := by field_simp [hcMin_pos.ne', hlog_ne]; ring
  have hquad_u : (κ_G / 2) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖empiricalExponentScore x ε α‖ := by
    linarith [hloss, sub_nonpos.mpr hmin, hgram, hscore, hcubic, hnoise]
  have hu_bound : ‖u‖ ≤ 2 * ‖empiricalExponentScore x ε α‖ / κ_G := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; positivity
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      rw [le_div_iff₀ hκ]; nlinarith
  exact ⟨permMaxExponentError_le_of_forall hcoord,
    (hδ_le.trans (div_le_div_of_nonneg_right hu_bound hcMin_pos.le)).trans_eq (by ring)⟩

/-- End-to-end high-probability nonlinear M-estimation stability theorem for $K = 2$ exponents on
two-interval well-spread sampling grids with independent zero-mean bounded noise and fixed true
coefficients $c^*$: there exists a uniform constant $C > 0$ depending only on the box, sampling
geometry, and confidence level $\delta$ such that for all admissible $(\alpha, c^*)$, inside an
$(\alpha, c^*)$-local basin $r_0 > 0$ and low-noise threshold $\sigma_0 > 0$, with probability at
least $1 - \delta$ every local empirical-loss minimizer $\hat{\mu}$ in the basin satisfies
$\min_{\pi} \max_k |\hat{\mu}_k - \alpha_{\pi(k)}| \le C \sigma / (c_{\min} \Delta^2
\sqrt{N})$. -/
theorem stability_and_separation_two_exponent
    {μMin μMax a₁ b₁ a₂ b₂ ρ : ℝ}
    (hμMin : 0 < μMin) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (hb₁a₂ : b₁ < a₂)
    (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1) (hρ : 0 < ρ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ {α cStar : Fin 2 → ℝ}, ExponentsInBox μMin μMax α →
      α 0 ≠ α 1 → (∀ k, cStar k ≠ 0) →
      ∃ r₀ > 0, ∃ σ₀ > 0,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {N : ℕ}, 0 < N → ∀ {x : Fin N → ℝ},
          IsTwoIntervalWellSpread a₁ b₁ a₂ b₂ ρ x →
          ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ σ₀ →
          ∀ {ε : Fin N → Ω → ℝ},
          ProbabilityTheory.iIndepFun ε P →
          (∀ i, AEMeasurable (ε i) P) →
          (∀ i, ∫ ω, ε i ω ∂P = 0) →
          (∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) →
          1 - δ ≤ P.real {ω | ∀ μHat : Fin 2 → ℝ,
            ‖WithLp.toLp 2 (μHat - α)‖ ≤ r₀ →
            msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cStar ≤
              msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
            permMaxExponentError μHat α ≤
              C * σ / (minAbsCoeff cStar * minExponentSeparation (le_refl 2) α ^ 2 *
                Real.sqrt (N : ℝ))} := by
  obtain ⟨C_curv, hC_pos, hcurv⟩ :=
    two_exponent_logPowerGram_lower_bound (μMax := μMax) hμMin ha₁ hab₁ hb₁a₂ hab₂ hb₂ hρ
  have ha₁_lt : a₁ < 1 := lt_of_le_of_lt (le_trans hab₁ (le_trans hb₁a₂.le hab₂)) hb₂
  have hC_score_pos : 0 < hoeffdingScoreConst 2 a₁ δ :=
    hoeffdingScoreConst_pos ha₁ ha₁_lt hδ.1 hδ.2.le
  set C : ℝ := 2 * hoeffdingScoreConst 2 a₁ δ / C_curv
  refine ⟨C, by positivity, ?_⟩
  intro α cStar hαBox hαNe hc
  have hΔ_pos : 0 < minExponentSeparation (le_refl 2) α := by
    rw [minExponentSeparation_fin_two]; exact abs_pos.mpr (sub_ne_zero.mpr hαNe)
  have hκ_pos : 0 < C_curv * minExponentSeparation (le_refl 2) α ^ 2 := by positivity
  have hcMin_pos : 0 < minAbsCoeff cStar := (minAbsCoeff_pos_iff cStar).mpr hc
  have hα_nonneg : ∀ k : Fin 2, 0 ≤ α k := fun k ↦
    le_trans hμMin.le (exponentsInBox_iff.mp hαBox k).1
  set κ_G : ℝ := C_curv * minExponentSeparation (le_refl 2) α ^ 2
  set r₀ : ℝ := localExponentRadius 2 a₁ κ_G
  set σ₀ : ℝ := localNoiseThreshold a₁ κ_G (minAbsCoeff cStar)
  refine ⟨r₀, localExponentRadius_pos ha₁ ha₁_lt hκ_pos,
    σ₀, localNoiseThreshold_pos ha₁ ha₁_lt hκ_pos hcMin_pos, ?_⟩
  intro Ω _ P _ N hN x hx σ hσ0 hσ ε hIndep hMeas hMean hBound
  have hxBox : ∀ i : Fin N, x i ∈ Set.Icc a₁ b₂ := by
    rw [isTwoIntervalWellSpread_def] at hx; exact hx.2.2.2.2.2.2.1
  set E_conc : Set Ω := {ω | ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤
    hoeffdingScoreConst 2 a₁ δ * σ / Real.sqrt (N : ℝ)}
  set E_noise : Set Ω := {ω | ∀ i : Fin N, |ε i ω| ≤ σ}
  have hE_eq : (E_conc ∩ E_noise) =ᵐ[P] E_conc := by
    filter_upwards [ae_all_iff.mpr hBound] with ω hω; simp [E_noise, hω]
  have hE_sub : E_conc ∩ E_noise ⊆ {ω | ∀ μHat : Fin 2 → ℝ,
      ‖WithLp.toLp 2 (μHat - α)‖ ≤ r₀ →
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cStar ≤
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
      permMaxExponentError μHat α ≤
        C * σ / (minAbsCoeff cStar * minExponentSeparation (le_refl 2) α ^ 2 *
          Real.sqrt (N : ℝ))} := by
    rintro ω ⟨hω_conc, hω_noise⟩ μHat hball hmin
    have hstab := nonlinear_empirical_stability_of_curv hN ha₁ hb₂ hxBox hα_nonneg hc hκ_pos
      (hcurv hN hx hαBox) hσ0 hσ hω_noise hball hmin
    exact ((hstab.1.trans hstab.2).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      hω_conc zero_le_two) (mul_nonneg hcMin_pos.le hκ_pos.le))).trans_eq
      (by simp only [C, κ_G]; field_simp [hC_pos.ne'])
  exact ((empiricalExponentScore_hoeffding_bound hN ha₁ hb₂.le hxBox hα_nonneg hσ0 hδ hIndep
    hMeas hMean hBound).trans_eq (measureReal_congr hE_eq).symm).trans (measureReal_mono hE_sub)

/-- General-$K$ high-probability nonlinear M-estimation stability theorem at fixed true
coefficients $c^*$ under any uniform log-power Gram curvature lower bound $\kappa_G > 0$: with
probability at least $1 - \delta$, every local empirical-loss minimizer $\hat{\mu}$ in the
local basin `localExponentRadius K a₁ κ_G` satisfies
$\min_{\pi} \max_k |\hat{\mu}_k - \alpha_{\pi(k)}| \le \|\hat{\mu} - \alpha\|_2 \le
2 C_{\mathrm{score}} \sigma / (c_{\min} \kappa_G \sqrt{N})$. -/
theorem stability_and_separation_of_curv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N K : ℕ} [NeZero K] (hN : 0 < N)
    {a₁ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₂ : b₂ < 1) {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Set.Icc a₁ b₂)
    {α cStar : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (hc : ∀ k, cStar k ≠ 0)
    {κ_G : ℝ} (hκ : 0 < κ_G)
    (hcurv : ∀ v : Fin K → ℝ,
      κ_G * (∑ k : Fin K, v k ^ 2) ≤
        ∑ j : Fin K, ∑ k : Fin K, v j * logPowerGramMatrix x α j k * v k)
    {σ δ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ localNoiseThreshold a₁ κ_G (minAbsCoeff cStar))
    (hδ : δ ∈ Set.Ioo 0 1) {ε : Fin N → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun ε P) (hMeas : ∀ i, AEMeasurable (ε i) P)
    (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) (hBound : ∀ i, ∀ᵐ ω ∂P, |ε i ω| ≤ σ) :
    1 - δ ≤ P.real {ω | ∀ μHat : Fin K → ℝ,
      ‖WithLp.toLp 2 (μHat - α)‖ ≤ localExponentRadius K a₁ κ_G →
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cStar ≤
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
      permMaxExponentError μHat α ≤
        2 * hoeffdingScoreConst K a₁ δ * σ /
          (minAbsCoeff cStar * κ_G * Real.sqrt (N : ℝ))} := by
  have hcMin_pos : 0 < minAbsCoeff cStar := (minAbsCoeff_pos_iff cStar).mpr hc
  set E_conc : Set Ω := {ω | ‖empiricalExponentScore x (fun i ↦ ε i ω) α‖ ≤
    hoeffdingScoreConst K a₁ δ * σ / Real.sqrt (N : ℝ)}
  set E_noise : Set Ω := {ω | ∀ i : Fin N, |ε i ω| ≤ σ}
  have hE_eq : (E_conc ∩ E_noise) =ᵐ[P] E_conc := by
    filter_upwards [ae_all_iff.mpr hBound] with ω hω; simp [E_noise, hω]
  have hE_sub : E_conc ∩ E_noise ⊆ {ω | ∀ μHat : Fin K → ℝ,
      ‖WithLp.toLp 2 (μHat - α)‖ ≤ localExponentRadius K a₁ κ_G →
      msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cStar ≤
        msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
      permMaxExponentError μHat α ≤
        2 * hoeffdingScoreConst K a₁ δ * σ /
          (minAbsCoeff cStar * κ_G * Real.sqrt (N : ℝ))} := by
    rintro ω ⟨hω_conc, hω_noise⟩ μHat hball hmin
    have hstab := nonlinear_empirical_stability_of_curv hN ha₁ hb₂ hx hα hc hκ hcurv hσ0 hσ
      hω_noise hball hmin
    exact ((hstab.1.trans hstab.2).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      hω_conc zero_le_two) (mul_nonneg hcMin_pos.le hκ.le))).trans_eq (by ring)
  exact ((empiricalExponentScore_hoeffding_bound hN ha₁ hb₂.le hx hα hσ0 hδ hIndep hMeas hMean
    hBound).trans_eq (measureReal_congr hE_eq).symm).trans (measureReal_mono hE_sub)

end NonlinearStability

/-! ### 4. Non-Vacuity Witness for Two-Exponent Stability -/

section NonVacuity

/-- Concrete non-degenerate instantiation of `IsTwoIntervalWellSpread` and the uniform-$C$ theorem
`stability_and_separation_two_exponent` on `x = ![1/4, 3/4]`, `α = ![1/2, 3/2]`, `cStar = ![1, 1]`,
and strictly non-degenerate symmetric Rademacher noise $|\epsilon_i(\omega)| = \sigma_0 > 0$ on
$\Omega = \mathrm{Fin}\, 2 \to \mathrm{Bool}$. -/
theorem stability_two_exponent_nonvacuous_witness :
    let x : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let α : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    let cStar : Fin 2 → ℝ := ![1, 1]
    IsTwoIntervalWellSpread (1 / 4) (1 / 4) (3 / 4) (3 / 4) (1 / 2) x ∧
      ExponentsInBox (1 / 4) 2 α ∧ α 0 ≠ α 1 ∧ (∀ k, cStar k ≠ 0) ∧
      ∃ C > 0, ∃ r₀ > 0, ∃ σ₀ > 0,
        ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
          (ε : Fin 2 → (Fin 2 → Bool) → ℝ),
          ProbabilityTheory.iIndepFun ε P ∧ (∀ i, AEMeasurable (ε i) P) ∧
            (∀ i, ∫ ω, ε i ω ∂P = 0) ∧ (∀ i ω, |ε i ω| = σ₀) ∧
            1 - (1 / 2 : ℝ) ≤ P.real {ω | ∀ μHat : Fin 2 → ℝ,
              ‖WithLp.toLp 2 (μHat - α)‖ ≤ r₀ →
              msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) μHat cStar ≤
                msnEmpiricalLoss x (fun i ↦ msnAnsatz α cStar (x i) + ε i ω) α cStar →
              permMaxExponentError μHat α ≤
                C * σ₀ / (minAbsCoeff cStar * minExponentSeparation (le_refl 2) α ^ 2 *
                  Real.sqrt (2 : ℝ))} := by
  intro x α cStar
  have hx : IsTwoIntervalWellSpread (1 / 4) (1 / 4) (3 / 4) (3 / 4) (1 / 2) x := by
    rw [isTwoIntervalWellSpread_def]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, fun i ↦ by fin_cases i <;> simp [x] <;> norm_num,
      ⟨{0}, fun i hi ↦ by fin_cases i <;> simp_all [x], by norm_num⟩,
      ⟨{1}, fun i hi ↦ by fin_cases i <;> simp_all [x], by norm_num⟩⟩
  have hαBox : ExponentsInBox (1 / 4) 2 α := by
    rw [exponentsInBox_iff]; intro k; fin_cases k <;> simp [α] <;> norm_num
  have hαNe : α 0 ≠ α 1 := by simp [α]; norm_num
  have hc : ∀ k : Fin 2, cStar k ≠ 0 := fun k ↦ by fin_cases k <;> simp [cStar]
  obtain ⟨C, hC, hfor⟩ :=
    stability_and_separation_two_exponent (μMin := 1 / 4) (μMax := 2) (a₁ := 1 / 4)
      (b₁ := 1 / 4) (a₂ := 3 / 4) (b₂ := 3 / 4) (ρ := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨r₀, hr₀, σ₀, hσ₀, hmain⟩ := hfor hαBox hαNe hc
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
    simp only [μ₀, integral_smul_measure]; rw [integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]; simp [f₀]
  have hAbsEq : ∀ i : Fin 2, ∀ ω : Fin 2 → Bool, |ε i ω| = σ₀ := fun i ω ↦ by
    by_cases h : ω i = true <;> simp [ε, f₀, h, abs_of_pos hσ₀]
  have hBound : ∀ i : Fin 2, ∀ᵐ ω ∂P, |ε i ω| ≤ σ₀ := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ (hAbsEq i ω).le
  exact ⟨hx, hαBox, hαNe, hc, C, hC, r₀, hr₀, σ₀, hσ₀, P, inferInstance, ε, hIndep, hMeas,
    hMean, hAbsEq, by simpa using hmain (by norm_num) hx hσ₀.le le_rfl hIndep hMeas hMean hBound⟩

end NonVacuity

end Papers.arxiv_2601_22751
