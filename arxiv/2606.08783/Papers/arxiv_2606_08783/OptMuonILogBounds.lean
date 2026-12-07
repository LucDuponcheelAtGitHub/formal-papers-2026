module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.OptMuonIConstants

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2606_08783.ScalarBounds
import Papers.arxiv_2606_08783.SelfNormalizedNoise

/-!
# Self-Normalized Noise and Logarithmic Sum Bounds for OptMuon-I

Self-normalized cumulative noise process `optMuonIY` ($Y_t$), scalar logarithmic estimates, and
pathwise weighted momentum sum bounds $\sum \gamma_t^2 \|M_t\|_F^2 / \sqrt{\alpha_t}$ for
OptMuon-I (`q = 2 / 3`) from Appendix D.5–D.6 of Ganzhao Yuan, *OptMuon: Closed-Loop
Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality*
(`arXiv:2606.08783`, v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonIYTerm`, `Papers.arxiv_2606_08783.optMuonIY`:
  self-normalized gradient-noise terms and partial sums.
* `Papers.arxiv_2606_08783.optMuonI_log_exp_add_succ_le`,
  `Papers.arxiv_2606_08783.optMuonI_log_exp_add_succ_sq_le`,
  `Papers.arxiv_2606_08783.optMuonI_sq_integral_le_integral_sq`,
  `Papers.arxiv_2606_08783.optMuonI_integral_abs_le_sqrt_integral_sq`: logarithmic shift and
  Cauchy–Schwarz / Jensen expectation inequalities.
* `Papers.arxiv_2606_08783.optMuonI_ae_forall_Icc_norm_G`: almost-sure uniform Frobenius norm
  bound on stochastic gradients `G_i` and `G'_i`.
* `Papers.arxiv_2606_08783.optMuonI_sum_gamma_sq_M_sq_div_sqrt_alpha_le_pathwise`,
  `Papers.arxiv_2606_08783.optMuonI_sum_gamma_prev_sq_M_prev_sq_div_sqrt_alpha_le_pathwise`,
  `Papers.arxiv_2606_08783.optMuonI_sum_R_le_pathwise`: pathwise logarithmic bounds on weighted
  momentum norms.
* `Papers.arxiv_2606_08783.optMuonI_Y_props`, `Papers.arxiv_2606_08783.optMuonI_Y_expect_le`,
  `Papers.arxiv_2606_08783.optMuonI_Y_sq_expect_le`: boundedness, integrability, and first-
  and second-moment bounds for `optMuonIY`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-- Self-normalized noise summand $\|\varepsilon_t\|_F^2 / (1 + \sum_{i=1}^t \|G_i\|_F^2)$ for
OptMuon-I. -/
noncomputable def optMuonIYTerm {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
    (1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2)

/-- Unapplied unfolding equation for `optMuonIYTerm`. -/
theorem optMuonIYTerm_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIYTerm gradf sgrad orth θ X₁ ξ = fun t ω ↦
      ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        (1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2) := by rfl

/-- Evaluation of `optMuonIYTerm`. -/
@[simp, grind =] theorem optMuonIYTerm_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω =
      ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        (1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2) := by rfl

/-- Cumulative self-normalized gradient noise sum $Y_t := \sum_{i=1}^t y_i$ for OptMuon-I. -/
noncomputable def optMuonIY {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Icc 1 t, optMuonIYTerm gradf sgrad orth θ X₁ ξ i ω

/-- Unapplied unfolding equation for `optMuonIY`. -/
theorem optMuonIY_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIY gradf sgrad orth θ X₁ ξ = fun t ω ↦
      ∑ i ∈ Icc 1 t, optMuonIYTerm gradf sgrad orth θ X₁ ξ i ω := by rfl

/-- Evaluation of `optMuonIY`. -/
@[simp, grind =] theorem optMuonIY_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIY gradf sgrad orth θ X₁ ξ t ω =
      ∑ i ∈ Icc 1 t, optMuonIYTerm gradf sgrad orth θ X₁ ξ i ω := by rfl

/-- Shift bound $\ln(e + T + 1) \le 2 \ln(e + T)$ for all $T \in \mathbb{N}$. -/
theorem optMuonI_log_exp_add_succ_le (T : ℕ) :
    Real.log (Real.exp 1 + ((T + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (Real.exp 1 + (T : ℝ)) := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hineq : Real.exp 1 + ((T + 1 : ℕ) : ℝ) ≤ (Real.exp 1 + (T : ℝ)) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) T]
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hineq

/-- Squared shift bound $\ln^2(e + T + 1) \le 2 \ln^2(e + T)$ for all $T \in \mathbb{N}$. -/
theorem optMuonI_log_exp_add_succ_sq_le (T : ℕ) :
    Real.log (Real.exp 1 + ((T + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
  set u : ℝ := Real.exp 1 + (T : ℝ)
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hu : (2718 / 1000 : ℝ) ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have h5 : (u + 1) ^ 5 ≤ u ^ 7 := by
    calc (u + 1) ^ 5 ≤ ((1 + 1000 / 2718 : ℝ) * u) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = (1 + 1000 / 2718 : ℝ) ^ 5 * u ^ 5 := by ring
      _ ≤ (2718 / 1000 : ℝ) ^ 2 * u ^ 5 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ u ^ 2 * u ^ 5 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hu 2) (by positivity)
      _ = u ^ 7 := by ring
  have hlog := Real.log_le_log (by positivity) h5; rw [Real.log_pow, Real.log_pow] at hlog
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlu1 : 0 ≤ Real.log (u + 1) := Real.log_nonneg (by linarith)
  have hsq : 25 * Real.log (u + 1) ^ 2 ≤ 49 * Real.log u ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity)
      (by push_cast at hlog; exact hlog : 5 * Real.log (u + 1) ≤ 7 * Real.log u) 2]
  rw [show Real.exp 1 + ((T + 1 : ℕ) : ℝ) = u + 1 by push_cast; ring]
  nlinarith [sq_nonneg (Real.log u)]

/-- Jensen inequality $(\int g \, d\mu)^2 \le \int g^2 \, d\mu$ on a probability space. -/
theorem optMuonI_sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, g ω ∂μ
  have h0 : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hdiff_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * c * g ω) μ := hg2.sub (hg.const_mul (2 * c))
  rw [show (fun ω ↦ (g ω - c) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * c * g ω) + c ^ 2 by ext ω; ring,
    integral_add hdiff_int (integrable_const (c ^ 2)), integral_sub hg2 (hg.const_mul (2 * c)),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at h0
  change 0 ≤ ∫ ω, g ω ^ 2 ∂μ - 2 * c * c + c ^ 2 at h0; linarith

/-- $L^1$–$L^2$ Cauchy–Schwarz bound $\int |g| \, d\mu \le \sqrt{\int g^2 \, d\mu}$ on a
probability space. -/
theorem optMuonI_integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    ∫ ω, |g ω| ∂μ ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂μ) :=
  Real.le_sqrt_of_sq_le <| by
    simpa only [sq_abs] using
      optMuonI_sq_integral_le_integral_sq hg.abs (by simpa only [sq_abs] using hg2)

/-- Almost-sure uniform Frobenius norm bound on `G_i` and `G'_i` over `1 ≤ i ≤ T`. -/
theorem optMuonI_ae_forall_Icc_norm_G {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {m n : ℕ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i ∈ Icc 1 T,
      ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG ∧ ‖optMuonIGPrev sgrad orth θ X₁ ξ i ω‖ ≤ hG := by
  filter_upwards [(Icc 1 T).eventually_all.mpr fun i hi ↦
    hIID.ae_forall_norm_sgrad_le hBG (Finset.mem_Icc.mp hi).1] with ω hω i hi
  have hi1 := (Finset.mem_Icc.mp hi).1
  rw [optMuonIG_eq sgrad orth θ X₁ ξ hi1 ω, optMuonIGPrev_eq sgrad orth θ X₁ ξ hi1 ω]
  exact ⟨hω i hi _, hω i hi _⟩

private lemma sum_Icc_shift_sub_one {f : ℕ → ℝ} (hf0 : f 0 = 0) (T : ℕ) :
    ∑ t ∈ Icc 1 T, f (t - 1) = ∑ j ∈ Icc 1 (T - 1), f j := by
  cases T with
  | zero => simp
  | succ k =>
    have h1 : Icc 1 (k + 1) = insert 1 (Icc 2 (k + 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.sub_self, hf0, zero_add, Nat.add_sub_cancel]
    refine Finset.sum_nbij' (fun t ↦ t - 1) (fun j ↦ j + 1)
      (fun t ht ↦ by simp only [mem_Icc] at ht ⊢; omega)
      (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
      (fun t ht ↦ by simp only [mem_Icc] at ht; omega) (fun j _ ↦ by omega) (fun _ _ ↦ rfl)

private lemma optMuonIGamma_sq_le_inv_cum {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 ≤
      (1 + ∑ i ∈ Icc 1 j, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ i ω))⁻¹ *
        ‖optMuonIM sgrad orth θ X₁ ξ i ω‖ ^ 2)⁻¹ := by
  have hden : 0 ≤ ∑ i ∈ Icc 1 j, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ i ω))⁻¹ *
      ‖optMuonIM sgrad orth θ X₁ ξ i ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hγ_le := optMuonIGamma_eq sgrad orth θ X₁ ξ hj ω ▸ min_le_right
    (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))
    ((1 + ∑ i ∈ Icc 1 j, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ i ω))⁻¹ *
      ‖optMuonIM sgrad orth θ X₁ ξ i ω‖ ^ 2) ^ (-(1 / 2 : ℝ)))
  have hsq := pow_le_pow_left₀ (optMuonIGamma_nonneg sgrad orth θ X₁ ξ j ω) hγ_le 2
  have hr : ((1 + ∑ i ∈ Icc 1 j, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ i ω))⁻¹ *
      ‖optMuonIM sgrad orth θ X₁ ξ i ω‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 =
      (1 + ∑ i ∈ Icc 1 j, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ i ω))⁻¹ *
        ‖optMuonIM sgrad orth θ X₁ ξ i ω‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num; rw [Real.rpow_neg_one]
  rwa [hr] at hsq

private lemma log_one_add_kappa_mul_le (n k : ℕ) (L θ hG : ℝ) :
    Real.log (1 + optMuonIKappa n L θ hG * (1 + hG ^ 2) *
        (Real.log (Real.exp 1 + (k : ℝ)) * (k : ℝ))) ≤
      2 * Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) *
        Real.log (Real.exp 1 + (k : ℝ)) := by
  have hκ := optMuonIKappa_ge_24 n L θ hG
  have hlogκ : 0 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) :=
    (optMuonI_log_exp_add_kappa_ge_one n L θ hG).trans' zero_le_one
  have hlogk : 0 ≤ Real.log (Real.exp 1 + (k : ℝ)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg k)).trans' zero_le_one
  have h3 := log_one_add_mul_le_log_mul_log (show 0 ≤ optMuonIKappa n L θ hG * (1 + hG ^ 2) by
    positivity) (mul_nonneg hlogk (Nat.cast_nonneg k))
  have h4 := mul_le_mul_of_nonneg_left (log_exp_add_log_mul_le (Nat.cast_nonneg k)) hlogκ
  linarith

/-- Pathwise bound $\sum_{j=1}^k \gamma_j^2 \|M_j\|_F^2 / \sqrt{\alpha_j} \le
(8/3) \ln(e + \kappa(1 + \hat{G}^2)) \ln(e + k)$. -/
theorem optMuonI_sum_gamma_sq_M_sq_div_sqrt_alpha_le_pathwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {k : ℕ} {ω : Ω}
    (hsmooth : IsIndividualSmooth L f gradf sgrad) (horth : IsPolarOrth orth)
    (hG_bdd : ∀ i ∈ Icc 1 k, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ j ∈ Icc 1 k, optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) ≤
      (8 / 3 : ℝ) * Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) *
        Real.log (Real.exp 1 + (k : ℝ)) := by
  have hκ := optMuonIKappa_ge_24 n L θ hG
  have hlogκ := optMuonI_log_exp_add_kappa_ge_one n L θ hG
  by_cases hk0 : k = 0
  · subst hk0; simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, Nat.cast_zero, add_zero,
      Real.log_exp, mul_one]; positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  let α : ℕ → ℝ := fun j ↦ optMuonIAlpha sgrad orth θ X₁ ξ j ω
  let M : ℕ → Matrix (Fin m) (Fin n) ℝ := fun j ↦ optMuonIM sgrad orth θ X₁ ξ j ω
  let gNorm : ℕ → ℝ := fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖
  let b : ℕ → ℝ := fun j ↦ (Real.sqrt (α j))⁻¹ * ‖M j‖ ^ 2
  have hb0 : ∀ j, 0 ≤ b j := fun _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hstep1 : ∑ j ∈ Icc 1 k, optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 * ‖M j‖ ^ 2 /
      Real.sqrt (α j) ≤ ∑ j ∈ Icc 1 k, b j / (1 + ∑ i ∈ Icc 1 j, b i) := by
    refine Finset.sum_le_sum fun j hj ↦ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (optMuonIGamma_sq_le_inv_cum sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hj).1 ω) (sq_nonneg _))
      (Real.sqrt_nonneg _)).trans_eq (by dsimp only [b]; ring)
  let GPlus : ℝ := 1 + ∑ i ∈ Icc 1 k, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2
  have hGSum_eq : ∑ i ∈ Icc 1 k, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2 = runningSumSq gNorm k :=
    (runningSumSq_def gNorm k).symm
  have hGPlus_ge1 : 1 ≤ GPlus := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hinv_α : ∀ j ∈ Icc 1 k, (Real.sqrt (α j))⁻¹ ≤ GPlus ^ (1 / 3 : ℝ) := fun j hj ↦ by
    have hsum_le : 1 + runningSumSq gNorm (j - 1) ≤ GPlus := by
      dsimp only [GPlus]; rw [hGSum_eq]
      linarith [runningSumSq_mono gNorm (by have := (Finset.mem_Icc.mp hj).2; omega : j - 1 ≤ k)]
    have h1 := (inv_rho_le_rpow_one_add_runningSumSq gNorm (q := 2 / 3) (by norm_num) (j - 1)).trans
      (Real.rpow_le_rpow (by linarith [runningSumSq_nonneg gNorm (j - 1)]) hsum_le (by norm_num))
    rw [← optMuonIAlpha_eq_rho sgrad orth θ X₁ ξ j ω] at h1
    have h3 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_inv] at h3
    rwa [show Real.sqrt (GPlus ^ (2 / 3 : ℝ)) = GPlus ^ (1 / 3 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num] at h3
  have hsum_b : ∑ j ∈ Icc 1 k, b j ≤
      optMuonIKappa n L θ hG * Real.log (Real.exp 1 + (k : ℝ)) * GPlus ^ (4 / 3 : ℝ) := by
    have h1 : ∑ j ∈ Icc 1 k, b j ≤ GPlus ^ (1 / 3 : ℝ) * ∑ j ∈ Icc 1 k, ‖M j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hinv_α j hj) (sq_nonneg _)
    have hM := optMuonI_sum_norm_M_sq_le_pathwise hk1 hsmooth horth hG_bdd
    have hG43 : GPlus ^ (1 / 3 : ℝ) * GPlus = GPlus ^ (4 / 3 : ℝ) := by
      nth_rw 2 [← Real.rpow_one GPlus]; rw [← Real.rpow_add (by linarith)]; norm_num
    calc ∑ j ∈ Icc 1 k, b j ≤ GPlus ^ (1 / 3 : ℝ) *
          (optMuonIKappa n L θ hG * Real.log (Real.exp 1 + (k : ℝ)) * GPlus) :=
          h1.trans (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg (by linarith) _))
      _ = _ := by rw [← hG43]; ring
  have hGPlus_le : GPlus ≤ (1 + hG ^ 2) * (k : ℝ) := by
    have hGs : ∑ i ∈ Icc 1 k, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2 ≤ (k : ℝ) * hG ^ 2 :=
      hGSum_eq ▸ runningSumSq_le_mul fun i hi1 hik ↦
        pow_le_pow_left₀ (norm_nonneg _) (hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)) 2
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp only [GPlus]; nlinarith
  let c : ℝ := optMuonIKappa n L θ hG * Real.log (Real.exp 1 + (k : ℝ))
  have hc1 : 1 ≤ c := by
    have := optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg k); nlinarith
  have harg : 1 + ∑ j ∈ Icc 1 k, b j ≤ 1 + (c * ((1 + hG ^ 2) * (k : ℝ))) ^ (4 / 3 : ℝ) := by
    have hc_rpow : c ≤ c ^ (4 / 3 : ℝ) :=
      (Real.rpow_one c).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num))
    have hprod := mul_le_mul hc_rpow
      (Real.rpow_le_rpow (by linarith) hGPlus_le (by norm_num : (0 : ℝ) ≤ 4 / 3))
      (by positivity) (by positivity)
    rw [← Real.mul_rpow (by linarith) (by positivity)] at hprod; linarith
  have hb_sum0 : 0 ≤ ∑ j ∈ Icc 1 k, b j := Finset.sum_nonneg fun j _ ↦ hb0 j
  have hlog2 := (Real.log_le_log (by linarith) harg).trans
    (log_add_rpow_four_thirds_le (a := 1) (b := c * ((1 + hG ^ 2) * (k : ℝ))) le_rfl
      (by positivity))
  rw [show c * ((1 + hG ^ 2) * (k : ℝ)) = optMuonIKappa n L θ hG * (1 + hG ^ 2) *
      (Real.log (Real.exp 1 + (k : ℝ)) * (k : ℝ)) by dsimp only [c]; ring] at hlog2
  have h5 := hlog2.trans (mul_le_mul_of_nonneg_left (log_one_add_kappa_mul_le n k L θ hG)
    (by norm_num))
  linarith [hstep1, sum_Icc_div_one_add_le_log hb0 k]

/-- Pathwise bound $\sum_{t=1}^T \gamma_{t-1}^2 \|M_{t-1}\|_F^2 / \sqrt{\alpha_t} \le
4 \ln(e + \kappa(1 + \hat{G}^2)) \ln(e + T)$. -/
theorem optMuonI_sum_gamma_prev_sq_M_prev_sq_div_sqrt_alpha_le_pathwise {m n : ℕ}
    {Ξ Ω : Type*} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {T : ℕ} {ω : Ω}
    (hsmooth : IsIndividualSmooth L f gradf sgrad) (horth : IsPolarOrth orth)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) ≤
      4 * Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) *
        Real.log (Real.exp 1 + (T : ℝ)) := by
  have hlogκ : 0 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) :=
    (optMuonI_log_exp_add_kappa_ge_one n L θ hG).trans' zero_le_one
  have hlogT : 0 ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)).trans' zero_le_one
  by_cases hT1 : T ≤ 1
  · rw [Finset.sum_eq_zero fun t ht ↦ by
      have : t = 1 := by have := Finset.mem_Icc.mp ht; omega
      simp [this]]; positivity
  push Not at hT1
  have hIcc : Icc 1 T = insert 1 (Icc 2 T) := by ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp : (1 : ℕ) ∉ Icc 2 T),
    show optMuonIGamma sgrad orth θ X₁ ξ (1 - 1) ω ^ 2 *
      ‖optMuonIM sgrad orth θ X₁ ξ (1 - 1) ω‖ ^ 2 /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ 1 ω) = 0 by simp, zero_add]
  have hshift : ∑ t ∈ Icc 2 T, optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
      ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) =
      ∑ j ∈ Icc 1 (T - 1), optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (j + 1) ω) :=
    Finset.sum_nbij' (fun t ↦ t - 1) (fun j ↦ j + 1)
      (fun t ht ↦ by simp only [mem_Icc] at ht ⊢; omega)
      (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
      (fun t ht ↦ by simp only [mem_Icc] at ht; omega) (fun j _ ↦ by omega)
      fun t ht ↦ by rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp ht).1; omega)]
  have hle_sum : ∑ j ∈ Icc 1 (T - 1), optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 *
      ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (j + 1) ω) ≤
      Real.sqrt 2 * ∑ j ∈ Icc 1 (T - 1), optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hs0 := Real.sqrt_pos.mpr (optMuonIAlpha_pos sgrad orth θ X₁ ξ j ω)
    have hs1 := Real.sqrt_pos.mpr (optMuonIAlpha_pos sgrad orth θ X₁ ξ (j + 1) ω)
    have hrat : Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (j + 1) ω) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_div (optMuonIAlpha_pos sgrad orth θ X₁ ξ j ω).le]
      exact Real.sqrt_le_sqrt <| by simpa only [Nat.add_sub_cancel] using
        optMuonIAlpha_prev_div_le_two sgrad orth θ X₁ ξ (by omega : 1 ≤ j + 1) ω
    have hinv : (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (j + 1) ω))⁻¹ ≤
        Real.sqrt 2 * (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hs1 hs0, one_mul]
      exact (div_le_iff₀ hs1).mp hrat
    calc _ = (optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 * ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2) *
          (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (j + 1) ω))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 * ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2) *
          (Real.sqrt 2 * (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hsub := optMuonI_sum_gamma_sq_M_sq_div_sqrt_alpha_le_pathwise hsmooth horth (k := T - 1)
    fun i hi ↦ hG_bdd i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le T 1)⟩)
  have hlog_sub : Real.log (Real.exp 1 + ((T - 1 : ℕ) : ℝ)) ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    Real.log_le_log (by positivity) (by
      have : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      linarith)
  have hsqrt2 : Real.sqrt 2 * (8 / 3 : ℝ) ≤ 4 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h1 := (hshift ▸ hle_sum).trans (mul_le_mul_of_nonneg_left (hsub.trans
    (mul_le_mul_of_nonneg_left hlog_sub (by positivity))) (Real.sqrt_nonneg 2))
  exact h1.trans (by nlinarith [mul_nonneg hlogκ hlogT])

/-- Pathwise bound $\sum_{t=1}^T \gamma_{t-1}^2 \|M_{t-1}\|_F^2 / \sqrt{\alpha_{t-1}} \le
C_R \ln(e + T)$. -/
theorem optMuonI_sum_R_le_pathwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {T : ℕ} {ω : Ω}
    (hsmooth : IsIndividualSmooth L f gradf sgrad) (horth : IsPolarOrth orth)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω) ≤
      optMuonICR n L θ hG * Real.log (Real.exp 1 + (T : ℝ)) := by
  rw [sum_Icc_shift_sub_one (f := fun j ↦ optMuonIGamma sgrad orth θ X₁ ξ j ω ^ 2 *
    ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 /
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω)) (by simp)]
  have hsub := optMuonI_sum_gamma_sq_M_sq_div_sqrt_alpha_le_pathwise hsmooth horth (k := T - 1)
    fun i hi ↦ hG_bdd i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le T 1)⟩)
  have hlogκ := optMuonI_log_exp_add_kappa_ge_one n L θ hG
  have hlogT : 0 ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)).trans' zero_le_one
  have hlog_sub : Real.log (Real.exp 1 + ((T - 1 : ℕ) : ℝ)) ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    Real.log_le_log (by positivity) (by
      have : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      linarith)
  have hϖ_ge1 : 1 ≤ Real.sqrt ((1 + hG ^ 2) ^ (2 / 3 : ℝ)) :=
    Real.one_le_sqrt.mpr (Real.one_le_rpow (by nlinarith [sq_nonneg hG]) (by norm_num))
  have h1 := hsub.trans (mul_le_mul_of_nonneg_left hlog_sub (by positivity))
  rw [optMuonICR_apply]; nlinarith [mul_nonneg (zero_le_one.trans hlogκ) hlogT]

private lemma optMuonIY_sq_eq {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω) :
    optMuonIY gradf sgrad orth θ X₁ ξ T ω ^ 2 =
      ∑ t ∈ Icc 1 T, optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω ^ 2 +
        2 * ∑ t ∈ Icc 1 T, optMuonIY gradf sgrad orth θ X₁ ξ (t - 1) ω *
          optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω := by
  induction T with
  | zero => simp [optMuonIY_apply]
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hk : k + 1 ∉ Icc 1 k := by simp
    have hY : optMuonIY gradf sgrad orth θ X₁ ξ (k + 1) ω =
        optMuonIY gradf sgrad orth θ X₁ ξ k ω +
          optMuonIYTerm gradf sgrad orth θ X₁ ξ (k + 1) ω := by
      rw [optMuonIY_apply, hIcc, Finset.sum_insert hk, optMuonIY_apply]; ring
    rw [hY, add_sq', ih, hIcc, Finset.sum_insert hk, Finset.sum_insert hk, Nat.add_sub_cancel]
    ring

private lemma stronglyMeasurable_optMuonIYTerm {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIYTerm gradf sgrad orth θ X₁ ξ t) := by
  rw [optMuonIYTerm_def]
  have hε := stronglyMeasurable_optMuonIEps hgrad_meas hsgrad_meas horth_meas θ X₁ hξ t
  have hden : StronglyMeasurable[sampleFiltration ξ hξ t]
      (fun ω ↦ 1 + ∑ j ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ j ω‖ ^ 2) :=
    stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum (Icc 1 t) fun j hj ↦
      (continuous_norm.comp_stronglyMeasurable
        ((stronglyMeasurable_optMuonIG hsgrad_meas horth_meas θ X₁ hξ j).mono
          ((sampleFiltration ξ hξ).mono (Finset.mem_Icc.mp hj).2))).pow 2)
  exact ((continuous_norm.comp_stronglyMeasurable hε).pow 2).div hden

private lemma stronglyMeasurable_optMuonIY {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIY gradf sgrad orth θ X₁ ξ t) := by
  rw [optMuonIY_def]
  exact Finset.stronglyMeasurable_fun_sum (Icc 1 t) fun i hi ↦
    (stronglyMeasurable_optMuonIYTerm hgrad_meas hsgrad_meas horth_meas θ X₁ hξ i).mono
      ((sampleFiltration ξ hξ).mono (Finset.mem_Icc.mp hi).2)

/-- Almost-sure bounds and $L^1$/$L^2$ integrability for `optMuonIYTerm` and `optMuonIY`. -/
theorem optMuonI_Y_props {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    (∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 N, optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω ≤ 4 * hG ^ 2) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ N, optMuonIY gradf sgrad orth θ X₁ ξ t ω ≤ (N : ℝ) * (4 * hG ^ 2)) ∧
      Integrable (optMuonIY gradf sgrad orth θ X₁ ξ N) μ ∧
      Integrable (fun ω ↦ optMuonIY gradf sgrad orth θ X₁ ξ N ω ^ 2) μ := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hy_bdd : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 N,
      optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω ≤ 4 * hG ^ 2 := by
    filter_upwards [optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID N] with ω hG_all t ht
    have hε : ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG := by
      rw [optMuonIEps_apply]
      exact (norm_sub_le _ _).trans <| by
        linarith [(hG_all t ht).1, hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ t ω)]
    have hden : 1 ≤ 1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [optMuonIYTerm_apply]
    exact (div_le_self (sq_nonneg _) hden).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hε 2).trans_eq (by ring))
  have hY_bdd : ∀ᵐ ω ∂μ, ∀ t ≤ N,
      optMuonIY gradf sgrad orth θ X₁ ξ t ω ≤ (N : ℝ) * (4 * hG ^ 2) := by
    filter_upwards [hy_bdd] with ω hy t htN
    have hsum : optMuonIY gradf sgrad orth θ X₁ ξ t ω ≤ ∑ _ ∈ Icc 1 t, 4 * hG ^ 2 := by
      rw [optMuonIY_apply]
      exact Finset.sum_le_sum fun i hi ↦ hy i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans htN⟩)
    have hcard : (Icc 1 t).card = t := by simp [Nat.card_Icc]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
    exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast htN) (by positivity))
  have hY_nn : ∀ ω, 0 ≤ optMuonIY gradf sgrad orth θ X₁ ξ N ω := fun ω ↦ by
    rw [optMuonIY_apply]
    exact Finset.sum_nonneg fun t _ ↦ by
      rw [optMuonIYTerm_apply]
      exact div_nonneg (sq_nonneg _) (by
        have : 0 ≤ ∑ j ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ j ω‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith)
  have hY_sm : StronglyMeasurable (optMuonIY gradf sgrad orth θ X₁ ξ N) :=
    (stronglyMeasurable_optMuonIY hgrad_meas hsgrad_meas horth_meas θ X₁
      hIID.measurable N).mono (ℱ.le N)
  refine ⟨hy_bdd, hY_bdd,
    optMuonI_integrable_of_sm_ae_bound hY_sm (by
      filter_upwards [hY_bdd] with ω hω; rw [abs_of_nonneg (hY_nn ω)]; exact hω N le_rfl),
    optMuonI_integrable_of_sm_ae_bound (hY_sm.pow 2) (by
      filter_upwards [hY_bdd] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hY_nn ω) (hω N le_rfl) 2)⟩

private lemma optMuonIY_weighted_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    (T : ℕ) (W : ℕ → Ω → ℝ)
    (hW_nonneg : ∀ t, t ≤ T → ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hW_meas : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)]
      (W (t - 1)))
    (hW_le : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, W (t - 1) ω ≤ W T ω)
    (hWT_int : Integrable (W T) μ) :
    ∫ ω, ∑ t ∈ Icc 1 T, W (t - 1) ω * optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω ∂μ ≤
      8 * (1 + hG ^ 2) * Real.log (Real.exp 1 + hG ^ 2) *
        Real.log (Real.exp 1 + (T : ℝ)) * ∫ ω, W T ω ∂μ := by
  have hhG := (isBoundedStochGrad_iff.mp hBG).1
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad
    (hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG)
  have heq : (fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω * optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω) =
      fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω *
        (‖optMuonIG sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ t ω)‖ ^ 2 /
          (1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2)) := by
    ext ω; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [optMuonIYTerm_apply, optMuonIEps_apply]
  rw [heq]
  exact weighted_self_normalized_noise_bound hhG
    (fun t _ _ ↦ stronglyMeasurable_optMuonIX hsgrad_meas horth.measurable θ X₁ hIID.measurable t)
    (fun t _ _ ↦ stronglyMeasurable_optMuonIG hsgrad_meas horth.measurable θ X₁ hIID.measurable t)
    hgrad_meas
    (fun t ht1 _ ↦ by
      have hg : optMuonIG sgrad orth θ X₁ ξ t =
          fun ω ↦ sgrad (optMuonIX sgrad orth θ X₁ ξ t ω) (ξ t ω) := by
        funext ω; exact optMuonIG_eq sgrad orth θ X₁ ξ ht1 ω
      rw [hg]
      exact condExp_sgrad_ae_eq hsgrad_meas hVar hBG hIID ht1
        (stronglyMeasurable_optMuonIX hsgrad_meas horth.measurable θ X₁ hIID.measurable t))
    (fun t ht1 _ ↦ by
      filter_upwards [hIID.ae_forall_norm_sgrad_le hBG ht1] with ω hω
      rw [optMuonIG_eq sgrad orth θ X₁ ξ ht1 ω]; exact hω _)
    hW_nonneg hW_meas hW_le hWT_int

/-- First-moment bound $\mathbb{E}[Y_T] \le 8 (1 + \hat{G}^2) \ln(e + \hat{G}^2) \ln(e + T)$
for OptMuon-I. -/
theorem optMuonI_Y_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    (T : ℕ) :
    ∫ ω, optMuonIY gradf sgrad orth θ X₁ ξ T ω ∂μ ≤
      8 * (1 + hG ^ 2) * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) := by
  have h := optMuonIY_weighted_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth hsgrad_meas
    hIID T (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl) (integrable_const 1)
  simp only [one_mul, integral_const, smul_eq_mul, probReal_univ, mul_one,
    ← optMuonIY_apply] at h
  exact h

/-- Second-moment bound $\mathbb{E}[Y_T^2] \le 225 (1 + \hat{G}^2)^2 \ln^2(e + \hat{G}^2)
\ln^2(e + T)$ for OptMuon-I. -/
theorem optMuonI_Y_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    (T : ℕ) :
    ∫ ω, optMuonIY gradf sgrad orth θ X₁ ξ T ω ^ 2 ∂μ ≤
      225 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad
    (hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG)
  rcases optMuonI_Y_props X₁ hgrad_meas hsgrad_meas horth.measurable hVar hBG hIID T with
    ⟨hy_bdd, hY_bdd, hY_int, _⟩
  let Y := optMuonIY gradf sgrad orth θ X₁ ξ
  let y := optMuonIYTerm gradf sgrad orth θ X₁ ξ
  have hy_nn : ∀ t ω, 0 ≤ y t ω := fun t ω ↦ by
    rw [show y t ω = optMuonIYTerm gradf sgrad orth θ X₁ ξ t ω from rfl, optMuonIYTerm_apply]
    exact div_nonneg (sq_nonneg _) (by
      have : 0 ≤ ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith)
  have hY_nn : ∀ t ω, 0 ≤ Y t ω := fun t ω ↦ by
    rw [show Y t ω = optMuonIY gradf sgrad orth θ X₁ ξ t ω from rfl, optMuonIY_apply]
    exact Finset.sum_nonneg fun i _ ↦ hy_nn i ω
  have hy_sm : ∀ t, StronglyMeasurable (y t) := fun t ↦
    (stronglyMeasurable_optMuonIYTerm hgrad_meas hsgrad_meas horth.measurable θ X₁
      hIID.measurable t).mono (ℱ.le t)
  have hY_sm : ∀ t, StronglyMeasurable (Y t) := fun t ↦
    (stronglyMeasurable_optMuonIY hgrad_meas hsgrad_meas horth.measurable θ X₁
      hIID.measurable t).mono (ℱ.le t)
  have hsum_y_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, y t ω ^ 2) μ :=
    integrable_finsetSum (Icc 1 T) fun t ht ↦
      optMuonI_integrable_of_sm_ae_bound ((hy_sm t).pow 2) (by
        filter_upwards [hy_bdd] with ω hω
        rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hy_nn t ω) (hω t ht) 2)
  have hsum_Yy_int' : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, Y (t - 1) ω * y t ω) μ := by
    refine integrable_finsetSum (Icc 1 T) fun t ht ↦ ?_
    exact optMuonI_integrable_of_sm_ae_bound ((hY_sm (t - 1)).mul (hy_sm t)) (by
      filter_upwards [hY_bdd, hy_bdd] with ω hYω hyω
      rw [abs_of_nonneg (mul_nonneg (hY_nn (t - 1) ω) (hy_nn t ω))]
      exact mul_le_mul (hYω (t - 1) (Nat.sub_le t 1 |>.trans (Finset.mem_Icc.mp ht).2))
        (hyω t ht) (hy_nn t ω) (by positivity))
  have hY_exp := optMuonI_Y_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth hsgrad_meas
    hIID T
  have hlog1 : 1 ≤ Real.log (Real.exp 1 + hG ^ 2) :=
    optMuonI_one_le_log_exp_add_of_nonneg (sq_nonneg hG)
  have hlog2 : 1 ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)
  have h1 : ∫ ω, ∑ t ∈ Icc 1 T, y t ω ^ 2 ∂μ ≤
      32 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) *
        Real.log (Real.exp 1 + (T : ℝ)) := by
    have hle : (fun ω ↦ ∑ t ∈ Icc 1 T, y t ω ^ 2) ≤ᵐ[μ] fun ω ↦ (4 * hG ^ 2) * Y T ω := by
      filter_upwards [hy_bdd] with ω hω
      change ∑ t ∈ Icc 1 T, y t ω ^ 2 ≤ (4 * hG ^ 2) * optMuonIY gradf sgrad orth θ X₁ ξ T ω
      rw [optMuonIY_apply, Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hω t ht) (hy_nn t ω)
    have hm := (integral_mono_ae hsum_y_int (hY_int.const_mul (4 * hG ^ 2)) hle).trans_eq
      (integral_const_mul _ _)
    have hmul := mul_le_mul_of_nonneg_left hY_exp (show 0 ≤ 4 * hG ^ 2 by positivity)
    have hL0 : 0 ≤ Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) :=
      mul_nonneg (hlog1.trans' zero_le_one) (hlog2.trans' zero_le_one)
    have hG2 : 32 * hG ^ 2 * (1 + hG ^ 2) ≤ 32 * (1 + hG ^ 2) ^ 2 := by nlinarith [sq_nonneg hG]
    exact hm.trans (hmul.trans (by
      calc 4 * hG ^ 2 * (8 * (1 + hG ^ 2) * Real.log (Real.exp 1 + hG ^ 2) *
            Real.log (Real.exp 1 + (T : ℝ)))
          = 32 * hG ^ 2 * (1 + hG ^ 2) * (Real.log (Real.exp 1 + hG ^ 2) *
              Real.log (Real.exp 1 + (T : ℝ))) := by ring
        _ ≤ 32 * (1 + hG ^ 2) ^ 2 * (Real.log (Real.exp 1 + hG ^ 2) *
              Real.log (Real.exp 1 + (T : ℝ))) := mul_le_mul_of_nonneg_right hG2 hL0
        _ = _ := by ring))
  have h2 := optMuonIY_weighted_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth hsgrad_meas
    hIID T Y
    (fun t _ ↦ Filter.Eventually.of_forall fun ω ↦ hY_nn t ω)
    (fun t _ _ ↦ stronglyMeasurable_optMuonIY hgrad_meas hsgrad_meas horth.measurable θ X₁
      hIID.measurable (t - 1))
    (fun t _ htT ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [Y, optMuonIY_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (by omega)) fun i _ _ ↦ hy_nn i ω)
    hY_int
  have heq : (fun ω ↦ Y T ω ^ 2) =
      fun ω ↦ (∑ t ∈ Icc 1 T, y t ω ^ 2) + 2 * ∑ t ∈ Icc 1 T, Y (t - 1) ω * y t ω := by
    ext ω; exact optMuonIY_sq_eq gradf sgrad orth θ X₁ ξ T ω
  rw [heq, integral_add hsum_y_int (hsum_Yy_int'.const_mul 2), integral_const_mul]
  have h2' : ∫ ω, ∑ t ∈ Icc 1 T, Y (t - 1) ω * y t ω ∂μ ≤
      64 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    have hmul := h2.trans (mul_le_mul_of_nonneg_left hY_exp (by positivity))
    exact hmul.trans_eq (by ring)
  have h1' :
      32 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) ≤
      32 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
    have ha : (0 : ℝ) ≤ 32 * (1 + hG ^ 2) ^ 2 := by positivity
    have h12 : 1 ≤ Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) := by
      nlinarith
    have hL : Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) ≤
        Real.log (Real.exp 1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h12) (by positivity :
        0 ≤ Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)))]
    exact (mul_le_mul_of_nonneg_left hL ha).trans_eq (by ring) |>.trans_eq' (by ring)
  have hrem : 0 ≤ 65 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
      Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by positivity
  have heq_rhs : 32 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2 +
      2 * (64 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2) +
      65 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2 =
      225 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ^ 2 *
        Real.log (Real.exp 1 + (T : ℝ)) ^ 2 := by ring
  linarith

end Papers.arxiv_2606_08783
