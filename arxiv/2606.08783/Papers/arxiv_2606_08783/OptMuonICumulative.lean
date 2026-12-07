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

public import Papers.arxiv_2606_08783.OptMuonINoiseBounds

import Papers.arxiv_2606_08783.ScalarBounds

/-!
# Cumulative Tracking-Error and Residual Bounds (`lemma:bcd:MuonI`) for OptMuon-I

Formalization of Lemma 5.14 (`lemma:bcd:MuonI`, Appendix D.5) for OptMuon-I (`q = 2 / 3`) from
Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with
Zero-Noise Optimality* (`arXiv:2606.08783`, v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonI_sum_B_div_sqrt_alpha_int`,
  `Papers.arxiv_2606_08783.optMuonI_sum_B_div_sqrt_alpha_expect_le`: expected weighted residual
  bound $\mathbb{E}[\sum_{t=1}^T B_t / \sqrt{\alpha_t}] \le C_b \ln(e + T)$.
* `Papers.arxiv_2606_08783.optMuonIP_step_le`,
  `Papers.arxiv_2606_08783.optMuonI_sqrt_alpha_S_sq_le_pathwise`,
  `Papers.arxiv_2606_08783.optMuonI_sum_weight_S_sq_int`: one-step potential contraction and
  pathwise / integrability helpers for weighted tracking errors.
* `Papers.arxiv_2606_08783.optMuonI_sum_gamma_S_sq_expect_le`: expected weighted tracking-error
  bound $\mathbb{E}[\sum_{t=1}^T \gamma_t \|S_t\|_F^2] \le
  \mathbb{E}[\sum_{t=1}^T \sqrt{\alpha_t} \|S_t\|_F^2] \le C_c \ln(e + T)$.
* `Papers.arxiv_2606_08783.optMuonI_sum_gamma_sq_M_sq_le_pathwise`,
  `Papers.arxiv_2606_08783.optMuonI_sum_gamma_sq_M_sq_le`: pathwise and almost-sure logarithmic
  bound $\sum_{t=1}^T \gamma_t^2 \|M_t\|_F^2 \le C_d \ln(e + T)$.

## Source correspondence

* `lemma:bcd:MuonI` (`main.tex:752-766`, proof `1859-1944`):
  `optMuonI_sum_B_div_sqrt_alpha_expect_le`, `optMuonI_sum_gamma_S_sq_expect_le`,
  `optMuonI_sum_gamma_sq_M_sq_le_pathwise`, `optMuonI_sum_gamma_sq_M_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-- Identity expressing $\sum_{t=1}^N B_t / \sqrt{\alpha_t}$ as `I + J + K`. -/
theorem optMuonI_sum_B_div_sqrt_alpha_int {m n : ℕ} {Ξ Ω : Type*}
    (gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (N : ℕ) :
    (fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) =
      fun ω ↦ optMuonII gradf sgrad orth θ X₁ ξ N ω + optMuonIJ sgrad orth L θ X₁ ξ N ω +
        optMuonIK gradf sgrad orth θ X₁ ξ N ω := by
  ext ω; simp only [optMuonII_apply, optMuonIJ_apply, optMuonIK_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ optMuonI_B_div_sqrt_alpha_eq _ _ _ _ _ _ _ t ω

/-- Part (a) of `lemma:bcd:MuonI`:
$\mathbb{E}\bigl[\sum_{t=1}^T \frac{B_t}{\sqrt{\alpha_t}}\bigr] \le C_b \ln(e + T)$ for all
$T \in \mathbb{N}$. -/
theorem optMuonI_sum_B_div_sqrt_alpha_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    [IsProbabilityMeasure 𝒟] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    (T : ℕ) :
    ∫ ω, ∑ t ∈ Icc 1 T, optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) ∂μ ≤
      optMuonICb n L θ hG * Real.log (Real.exp 1 + T) := by
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad
    (hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG)
  rcases optMuonI_II_expect_props X₁ (θ := θ) hsmooth hVar hBG horth hsgrad_meas hIID T with
    ⟨hII_int, -, hII_exp, -⟩
  rcases optMuonI_IJ_expect_props X₁ (θ := θ) hsmooth hBG horth hsgrad_meas hIID T with
    ⟨-, hJJ_int, -, hJJ_exp, -⟩
  rcases optMuonIK_expect_zero X₁ (θ := θ) hgrad_meas hsgrad_meas horth.measurable hVar hBG hIID T
    with ⟨hKK_int, hKK_zero⟩
  have hIJ_int : Integrable (fun ω ↦ optMuonII gradf sgrad orth θ X₁ ξ T ω +
      optMuonIJ sgrad orth L θ X₁ ξ T ω) μ := hII_int.add hJJ_int
  rw [optMuonI_sum_B_div_sqrt_alpha_int gradf orth sgrad L θ X₁ ξ T,
    integral_add hIJ_int hKK_int, integral_add hII_int hJJ_int, hKK_zero, add_zero]
  have hκ := optMuonIKappa_ge_24 n L θ hG
  have hκ0 : 0 ≤ optMuonIKappa n L θ hG := by linarith
  have hlog_cmp : Real.log (Real.exp 1 + hG ^ 2) ≤
      Real.log (Real.exp 1 + optMuonIKappa n L θ hG + optMuonIKappa n L θ hG * hG ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg hG])
  have hlogκ : 0 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG +
      optMuonIKappa n L θ hG * hG ^ 2) := by
    rw [add_assoc]
    exact (optMuonI_one_le_log_exp_add_of_nonneg
      (add_nonneg hκ0 (mul_nonneg hκ0 (sq_nonneg hG)))).trans' zero_le_one
  have hlogT : 0 ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)).trans' zero_le_one
  have hδ : 0 ≤ (n : ℝ) * L ^ 2 * θ ^ 2 := by positivity
  have harg : Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2) =
      Real.exp 1 + optMuonIKappa n L θ hG + optMuonIKappa n L θ hG * hG ^ 2 := by ring
  rw [harg] at hJJ_exp; rw [optMuonICb_apply]
  have h1 : 48 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) ≤
      48 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + optMuonIKappa n L θ hG +
        optMuonIKappa n L θ hG * hG ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
  have hII_le : ∫ ω, optMuonII gradf sgrad orth θ X₁ ξ T ω ∂μ ≤
      48 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + optMuonIKappa n L θ hG +
        optMuonIKappa n L θ hG * hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) :=
    hII_exp.trans (mul_le_mul_of_nonneg_right h1 hlogT)
  have hprod : 0 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG +
      optMuonIKappa n L θ hG * hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ)) :=
    mul_nonneg hlogκ hlogT
  have h16 : 0 ≤ 16 * (1 + hG ^ 2) ^ 2 * (Real.log (Real.exp 1 + optMuonIKappa n L θ hG +
      optMuonIKappa n L θ hG * hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ))) :=
    mul_nonneg (by positivity) hprod
  have h32 : 0 ≤ 32 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (Real.log (Real.exp 1 + optMuonIKappa n L θ hG +
      optMuonIKappa n L θ hG * hG ^ 2) * Real.log (Real.exp 1 + (T : ℝ))) :=
    mul_nonneg (by positivity) hprod
  linarith

/-- One-step contraction inequality for the scaled tracking potential $P_t$. -/
theorem optMuonIP_step_le {m n : ℕ} {Ξ Ω : Type*} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hlip : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth) (ω : Ω)
    {t : ℕ} (ht : 1 ≤ t) :
    (1 / 3 : ℝ) * optMuonIAlpha sgrad orth θ X₁ ξ t ω *
        optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω ≤
      optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω -
        optMuonIP gradf sgrad orth θ X₁ ξ t ω +
        optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by
  have hαt := optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω
  have hαp := optMuonIAlpha_pos sgrad orth θ X₁ ξ (t - 1) ω
  have hst := Real.sqrt_pos.mpr hαt; have hsp := Real.sqrt_pos.mpr hαp
  have hrec := div_le_div_of_nonneg_right
    (optMuonI_tracking_recursion_pointwise (θ := θ) (X₁ := X₁) (ξ := ξ) ht hsmooth hlip horth ω)
    hst.le
  rw [add_div] at hrec
  have hfac : (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
      ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) =
      ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω /
          optMuonIAlpha sgrad orth θ X₁ ξ t ω)) * optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω := by
    rw [Real.sqrt_div hαp.le, optMuonIP_apply]; field_simp [hst.ne', hsp.ne']
  have hcontr := mul_le_mul_of_nonneg_right
    (optMuonIAlpha_one_sub_mul_sqrt_ratio_le sgrad orth θ X₁ ξ ht ω)
    (div_nonneg (sq_nonneg ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖) hsp.le)
  have hcontr' : (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω /
        optMuonIAlpha sgrad orth θ X₁ ξ t ω) * optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω ≤
      optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω -
        (1 / 3 : ℝ) * optMuonIAlpha sgrad orth θ X₁ ξ t ω *
          optMuonIP gradf sgrad orth θ X₁ ξ (t - 1) ω := by
    simp only [optMuonIP_apply] at hcontr ⊢; exact hcontr.trans_eq (by ring)
  simp only [optMuonIP_apply] at hfac hcontr' ⊢; linarith

/-- Pathwise bound on $\sum_{t=1}^T \sqrt{\alpha_t} \|S_t\|_F^2$ in terms of $P_0$ and
$\sum_{t=1}^{T+1} B_t / \sqrt{\alpha_t}$. -/
theorem optMuonI_sqrt_alpha_S_sq_le_pathwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ)
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hlip : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      6 * optMuonIP gradf sgrad orth θ X₁ ξ 0 ω +
        6 * ∑ t ∈ Icc 1 (T + 1), optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by
  let α : ℕ → ℝ := fun t ↦ optMuonIAlpha sgrad orth θ X₁ ξ t ω
  let P : ℕ → ℝ := fun t ↦ optMuonIP gradf sgrad orth θ X₁ ξ t ω
  have hP_nn : ∀ t, 0 ≤ P t := fun t ↦ by
    dsimp only [P]; rw [optMuonIP_apply]; exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hsum_P : (1 / 3 : ℝ) * ∑ t ∈ Icc 1 (T + 1), α t * P (t - 1) ≤ P 0 +
      ∑ t ∈ Icc 1 (T + 1), optMuonIB gradf sgrad orth L θ X₁ ξ t ω / Real.sqrt (α t) := by
    have h1 := Finset.sum_le_sum (s := Icc 1 (T + 1)) fun t ht ↦
      optMuonIP_step_le (θ := θ) (X₁ := X₁) (ξ := ξ) hsmooth hlip horth ω
        (Finset.mem_Icc.mp ht).1
    have htel : ∑ t ∈ Icc 1 (T + 1), (P (t - 1) - P t) = P 0 - P (T + 1) := by
      clear h1; induction (T + 1) with
      | zero => simp
      | succ k ih =>
        have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), ih, Nat.add_sub_cancel]; ring
    simp only [mul_assoc] at h1
    rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum] at h1
    linarith [hP_nn (T + 1)]
  have hshift : ∑ t ∈ Icc 1 T, Real.sqrt (α t) * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 =
      ∑ t ∈ Icc 2 (T + 1), α (t - 1) * P (t - 1) := by
    refine Finset.sum_nbij' (fun t ↦ t + 1) (fun t ↦ t - 1)
      (fun t ht ↦ by simp only [mem_Icc] at ht ⊢; omega)
      (fun t ht ↦ by simp only [mem_Icc] at ht ⊢; omega)
      (fun t _ ↦ by omega) (fun t ht ↦ by simp only [mem_Icc] at ht; omega) fun t _ ↦ ?_
    rw [Nat.add_sub_cancel]; dsimp only [P]; rw [optMuonIP_apply]
    have hαt := optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω
    have heq : α t / Real.sqrt (α t) = Real.sqrt (α t) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hαt).ne', Real.mul_self_sqrt hαt.le]
    calc Real.sqrt (α t) * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2
        = (α t / Real.sqrt (α t)) * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 := by rw [heq]
      _ = α t * (‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 / Real.sqrt (α t)) := by ring
  have h2 : ∑ t ∈ Icc 2 (T + 1), α (t - 1) * P (t - 1) ≤
      2 * ∑ t ∈ Icc 1 (T + 1), α t * P (t - 1) := by
    have hle1 : ∑ t ∈ Icc 2 (T + 1), α (t - 1) * P (t - 1) ≤
        2 * ∑ t ∈ Icc 2 (T + 1), α t * P (t - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht1 : 1 ≤ t := by have := Finset.mem_Icc.mp ht; omega
      have hαt := optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω
      have hmul : α (t - 1) ≤ 2 * α t :=
        (div_le_iff₀ hαt).mp (optMuonIAlpha_prev_div_le_two sgrad orth θ X₁ ξ ht1 ω)
      exact (mul_le_mul_of_nonneg_right hmul (hP_nn (t - 1))).trans_eq (by ring)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (by omega) le_rfl : Icc 2 (T + 1) ⊆ Icc 1 (T + 1))
      fun t _ _ ↦ mul_nonneg (optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω).le (hP_nn (t - 1))
    linarith
  rw [hshift]; linarith

/-- Integrability of $\sum_{t=1}^T w_t \|S_t\|_F^2$ for any $[0, 1]$-valued adapted weight
sequence `w`. -/
theorem optMuonI_sum_weight_S_sq_int {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ)
    {w : ℕ → Ω → ℝ} (hw_sm : ∀ t, StronglyMeasurable[sampleFiltration ξ hIID.measurable t] (w t))
    (hw01 : ∀ t ω, 0 ≤ w t ω ∧ w t ω ≤ 1) :
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, w t ω * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2) μ := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
  refine optMuonI_integrable_of_sm_ae_bound
    (Finset.stronglyMeasurable_fun_sum (Icc 1 T) fun t _ ↦
      ((hw_sm t).mono (ℱ.le t)).mul ((continuous_norm.comp_stronglyMeasurable
        ((stronglyMeasurable_optMuonIS hgrad_meas hsgrad_meas horth_meas θ X₁
          hIID.measurable t).mono (ℱ.le t))).pow 2))
    (C := (T : ℝ) * ((2 * (T : ℝ) + 1) * hG) ^ 2) ?_
  filter_upwards [optMuonI_ae_norm_M_le (T := T) hBG hIID] with ω hM
  have hnn : 0 ≤ ∑ t ∈ Icc 1 T, w t ω * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw01 t ω).1 (sq_nonneg _)
  rw [abs_of_nonneg hnn]
  have hsum : ∑ t ∈ Icc 1 T, w t ω * ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      ∑ _ ∈ Icc 1 T, ((2 * (T : ℝ) + 1) * hG) ^ 2 := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT := (Finset.mem_Icc.mp ht).2
    have hS : ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ≤ (2 * (T : ℝ) + 1) * hG := by
      rw [optMuonIS_apply]
      have h1 := (hM t htT).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast htT : (t : ℝ) ≤ T) zero_le_two) hhG)
      exact ((norm_sub_le _ _).trans (add_le_add h1 (hgrad_bdd _))).trans_eq (by ring)
    exact (mul_le_mul (hw01 t ω).2 (pow_le_pow_left₀ (norm_nonneg _) hS 2) (sq_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hcard : (Icc 1 T).card = T := by simp [Nat.card_Icc]
  simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using hsum

/-- Part (b) of `lemma:bcd:MuonI`:
$\mathbb{E}[\sum_{t=1}^T \gamma_t \|S_t\|_F^2] \le
\mathbb{E}[\sum_{t=1}^T \sqrt{\alpha_t} \|S_t\|_F^2] \le C_c \ln(e + T)$
for all $T \in \mathbb{N}$. -/
theorem optMuonI_sum_gamma_S_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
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
    (∫ ω, ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ t ω *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      ∫ ω, ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ) ∧
    (∫ ω, ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      optMuonICc n L θ hG * Real.log (Real.exp 1 + T)) := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hlip := hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad hlip
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hγ_int := optMuonI_sum_weight_S_sq_int X₁ (θ := θ) hgrad_meas hsgrad_meas horth.measurable
    hVar hBG hIID T (fun t ↦ stronglyMeasurable_optMuonIGamma hsgrad_meas horth.measurable θ X₁
      hIID.measurable t)
    (fun t ω ↦ ⟨optMuonIGamma_nonneg sgrad orth θ X₁ ξ t ω,
      optMuonIGamma_le_one sgrad orth θ X₁ ξ t ω⟩)
  have hα_int := optMuonI_sum_weight_S_sq_int X₁ (θ := θ) hgrad_meas hsgrad_meas horth.measurable
    hVar hBG hIID T (fun t ↦ (Real.continuous_sqrt.comp_stronglyMeasurable
      (stronglyMeasurable_optMuonIAlpha hsgrad_meas horth.measurable θ X₁ hIID.measurable
        t)).mono (ℱ.mono (Nat.sub_le t 1)))
    (fun t ω ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
      (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω)⟩)
  have hfirst : ∫ ω, ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ t ω *
      ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      ∫ ω, ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ :=
    integral_mono hγ_int hα_int fun ω ↦ Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_right (optMuonIGamma_le_sqrt_alpha sgrad orth θ X₁ ξ t ω) (sq_nonneg _)
  rcases optMuonI_II_expect_props X₁ (θ := θ) hsmooth hVar hBG horth hsgrad_meas hIID (T + 1) with
    ⟨hI, -, -, -⟩
  rcases optMuonI_IJ_expect_props X₁ (θ := θ) hsmooth hBG horth hsgrad_meas hIID (T + 1) with
    ⟨-, hJ, -, -⟩
  rcases optMuonIK_expect_zero X₁ (θ := θ) hgrad_meas hsgrad_meas horth.measurable hVar hBG hIID
    (T + 1) with ⟨hK, -⟩
  have hB_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 (T + 1),
      optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) μ := by
    rw [optMuonI_sum_B_div_sqrt_alpha_int gradf orth sgrad L θ X₁ ξ (T + 1)]
    exact (hI.add hJ).add hK
  have hpw_le : ∀ ω, ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
      ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤ 6 * hG ^ 2 +
        6 * ∑ t ∈ Icc 1 (T + 1), optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := fun ω ↦ by
    have hP0 : optMuonIP gradf sgrad orth θ X₁ ξ 0 ω ≤ hG ^ 2 := by
      have hS0 : ‖optMuonIS gradf sgrad orth θ X₁ ξ 0 ω‖ ≤ hG := by
        simpa only [optMuonIS_apply, optMuonIM_zero, optMuonIX_zero, zero_sub, norm_neg] using
          hgrad_bdd X₁
      have heq : optMuonIP gradf sgrad orth θ X₁ ξ 0 ω =
          ‖optMuonIS gradf sgrad orth θ X₁ ξ 0 ω‖ ^ 2 := by simp [optMuonIP_apply]
      rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) hS0 2
    linarith [optMuonI_sqrt_alpha_S_sq_le_pathwise L θ X₁ ξ hsmooth hlip horth T ω]
  have hR_int : Integrable (fun ω ↦ 6 * hG ^ 2 + 6 * ∑ t ∈ Icc 1 (T + 1),
      optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) μ :=
    (integrable_const (6 * hG ^ 2)).add (hB_int.const_mul 6)
  have hint : ∫ ω, ∑ t ∈ Icc 1 T, Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      6 * hG ^ 2 + 6 * ∫ ω, ∑ t ∈ Icc 1 (T + 1), optMuonIB gradf sgrad orth L θ X₁ ξ t ω /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) ∂μ := by
    have hm := integral_mono hα_int hR_int hpw_le
    rwa [integral_add (integrable_const (6 * hG ^ 2)) (hB_int.const_mul 6), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul] at hm
  have hB_exp := optMuonI_sum_B_div_sqrt_alpha_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth
    hsgrad_meas hIID (T + 1)
  have hlogT : 1 ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)
  have hCb0 : 0 ≤ optMuonICb n L θ hG :=
    (by norm_num : (0 : ℝ) ≤ 64).trans (optMuonICb_ge_64 n L θ hG)
  have h6b := mul_le_mul_of_nonneg_left (optMuonI_log_exp_add_succ_le T)
    (show 0 ≤ 6 * optMuonICb n L θ hG by positivity)
  have h6g : 6 * hG ^ 2 ≤ 12 * hG ^ 2 * Real.log (Real.exp 1 + (T : ℝ)) := by
    nlinarith [sq_nonneg hG]
  rw [optMuonICc_apply]; exact ⟨hfirst, by linarith⟩

/-- Pathwise part (c) of `lemma:bcd:MuonI`:
$\sum_{t=1}^T \gamma_t^2 \|M_t\|_F^2 \le C_d \ln(e + T)$. -/
theorem optMuonI_sum_gamma_sq_M_sq_le_pathwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {T : ℕ} {ω : Ω}
    (hsmooth : IsIndividualSmooth L f gradf sgrad) (horth : IsPolarOrth orth)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      optMuonICd n L θ hG * Real.log (Real.exp 1 + T) := by
  have hd0 := optMuonICd_nonneg n L θ hG
  have hlogT : 0 ≤ Real.log (Real.exp 1 + (T : ℝ)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg T)).trans' zero_le_one
  by_cases hT0 : T = 0
  · subst hT0
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Nat.cast_zero,
      add_zero, Real.log_exp, mul_one]
    exact hd0
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
  let M : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ optMuonIM sgrad orth θ X₁ ξ t ω
  let G : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ optMuonIG sgrad orth θ X₁ ξ t ω
  have hstep1 : ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 * ‖M t‖ ^ 2 ≤
      ∑ t ∈ Icc 1 T, ‖M t‖ ^ 2 / (1 + ∑ j ∈ Icc 1 t, ‖M j‖ ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hγ := optMuonIGamma_eq sgrad orth θ X₁ ξ ht1 ω
    have hγ_nn := optMuonIGamma_nonneg sgrad orth θ X₁ ξ t ω
    have hcum_le : 1 + ∑ j ∈ Icc 1 t, ‖M j‖ ^ 2 ≤
        1 + ∑ j ∈ Icc 1 t, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ * ‖M j‖ ^ 2 := by
      refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 1
      have hα0 := optMuonIAlpha_pos sgrad orth θ X₁ ξ j ω
      have hsq1 : Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω) ≤ 1 :=
        Real.sqrt_le_one.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ j ω)
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ (Real.sqrt_pos.mpr hα0)).mpr hsq1)
    have hden1 : 1 ≤ 1 + ∑ j ∈ Icc 1 t, ‖M j‖ ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hγ_le : optMuonIGamma sgrad orth θ X₁ ξ t ω ≤
        (1 + ∑ j ∈ Icc 1 t, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
          ‖M j‖ ^ 2) ^ (-(1 / 2 : ℝ)) := hγ ▸ min_le_right _ _
    have hγ_sq : optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 ≤ (1 + ∑ j ∈ Icc 1 t, ‖M j‖ ^ 2)⁻¹ := by
      have hsq := pow_le_pow_left₀ hγ_nn hγ_le 2
      have hr : ((1 + ∑ j ∈ Icc 1 t, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
          ‖M j‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (1 + ∑ j ∈ Icc 1 t, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
            ‖M j‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num; rw [Real.rpow_neg_one]
      rw [hr] at hsq
      exact hsq.trans (inv_anti₀ (by linarith) hcum_le)
    exact (mul_le_mul_of_nonneg_right hγ_sq (sq_nonneg _)).trans_eq (by ring)
  have hlog1 := sum_Icc_div_one_add_le_log (fun t ↦ sq_nonneg ‖M t‖) T
  have hM_le := optMuonI_sum_norm_M_sq_le_pathwise hT1 hsmooth horth hG_bdd
  have hG_sum : ∑ t ∈ Icc 1 T, ‖G t‖ ^ 2 ≤ (T : ℝ) * hG ^ 2 := by
    have h := Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hG_bdd t ht) 2
    have hcard : (Icc 1 T).card = T := by simp [Nat.card_Icc]
    simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using h
  have hM_nn : 0 ≤ ∑ t ∈ Icc 1 T, ‖M t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hκ := optMuonIKappa_ge_24 n L θ hG
  have hM_ub : ∑ t ∈ Icc 1 T, ‖M t‖ ^ 2 ≤
      (optMuonIKappa n L θ hG * (1 + hG ^ 2)) * (Real.log (Real.exp 1 + (T : ℝ)) * (T : ℝ)) := by
    have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    have h1 : 1 + ∑ t ∈ Icc 1 T, ‖G t‖ ^ 2 ≤ (1 + hG ^ 2) * (T : ℝ) := by nlinarith
    exact hM_le.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
  have h1_sum : 1 + ∑ t ∈ Icc 1 T, ‖M t‖ ^ 2 ≤
      1 + (optMuonIKappa n L θ hG * (1 + hG ^ 2)) * (Real.log (Real.exp 1 + (T : ℝ)) * (T : ℝ)) :=
    by linarith
  have hlog2 := Real.log_le_log (by linarith) h1_sum
  have hlog3 := log_one_add_mul_le_log_mul_log (show 0 ≤ optMuonIKappa n L θ hG * (1 + hG ^ 2) by
    positivity) (mul_nonneg hlogT (Nat.cast_nonneg T))
  have hlog4 := log_exp_add_log_mul_le (Nat.cast_nonneg T)
  have hlogκ : 0 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (by positivity)).trans' zero_le_one
  rw [optMuonICd_apply]
  linarith [hstep1, hlog1, hlog2, hlog3, mul_le_mul_of_nonneg_left hlog4 hlogκ]

/-- Almost-sure part (c) of `lemma:bcd:MuonI`:
$\sum_{t=1}^T \gamma_t^2 \|M_t\|_F^2 \le C_d \ln(e + T)$ almost surely. -/
theorem optMuonI_sum_gamma_sq_M_sq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (horth : IsPolarOrth orth) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Icc 1 T, optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      optMuonICd n L θ hG * Real.log (Real.exp 1 + T) := by
  filter_upwards [optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID T] with ω hG_all
  exact optMuonI_sum_gamma_sq_M_sq_le_pathwise hsmooth horth fun i hi ↦ (hG_all i hi).1

end Papers.arxiv_2606_08783
