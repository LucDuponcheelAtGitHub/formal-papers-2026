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

public import Papers.arxiv_2606_08783.OptMuonALogBounds

import Papers.arxiv_2606_08783.SelfNormalizedNoise

/-!
# Cumulative Tracking-Error Bounds (`lemma:bcd:MuonA`) for OptMuon-A

Formalization of `lemma:bcd:MuonA` (parts (a)–(c)) and the weighted tracking-residual expectation
bound for OptMuon-A (`q = 1 / 2`) from Section 5.1 and Appendix C of Ganzhao Yuan, *OptMuon:
Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality*
(`arXiv:2606.08783`, v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonA_weighted_sum_B_expect_le`: weighted expected residual
  bound for $\sum_{t=1}^T W_{t-1} B_t$.
* `Papers.arxiv_2606_08783.optMuonA_sum_B_expect_le`: part (a) of `lemma:bcd:MuonA`,
  $\mathbb{E}[\sum_{t=1}^T B_t] \le C_b \ln(e + T)$.
* `Papers.arxiv_2606_08783.optMuonA_sum_gammaBar_S_sq_expect_le`: part (b) of `lemma:bcd:MuonA`,
  $\mathbb{E}[\sum_{t=1}^T \bar{\gamma}_t \|S_t\|_F^2] \le
  \mathbb{E}[\sum_{t=1}^T \alpha_t \|S_t\|_F^2] \le C_c \ln(e + T)$.
* `Papers.arxiv_2606_08783.optMuonA_sum_gammaBar_sq_V_sq_le_pathwise`,
  `Papers.arxiv_2606_08783.optMuonA_sum_gammaBar_sq_V_sq_le`: pathwise and almost-sure part (c)
  of `lemma:bcd:MuonA`, $\sum_{t=1}^T \bar{\gamma}_t^2 \|V_t\|_F^2 \le C_d \ln(e + T)$.

## Source correspondence

* `lemma:bcd:MuonA` (`main.tex:657-670`, proof at `main.tex:1352-1425`):
  `optMuonA_sum_B_expect_le`, `optMuonA_sum_gammaBar_S_sq_expect_le`,
  `optMuonA_sum_gammaBar_sq_V_sq_le_pathwise`, `optMuonA_sum_gammaBar_sq_V_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-- Pathwise inverse-cumulative bound on $\alpha_t^2$ in OptMuon-A. -/
theorem optMuonA_alpha_sq_le_div {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t T : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 2 ≤
      2 * (1 + hG ^ 2) / (1 + ∑ i ∈ Icc 1 t, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ^ 2) := by
  have hrat : optMuonAAlpha sgrad orth θ X₁ ξ t ω / optMuonAAlpha sgrad orth θ X₁ ξ (t + 1) ω ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [optMuonAAlpha_eq_rho, optMuonAAlpha_eq_rho, Nat.add_sub_cancel]
    exact rho_prev_div_rho_le _ (by norm_num) ht1
  have hpos := optMuonAAlpha_pos sgrad orth θ X₁ ξ (t + 1) ω
  have hα_sq : optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 2 ≤
      2 * optMuonAAlpha sgrad orth θ X₁ ξ (t + 1) ω ^ 2 := by
    have hsq := pow_le_pow_left₀
      (div_nonneg (optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω).le hpos.le) hrat 2
    have hr2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    rwa [div_pow, hr2, div_le_iff₀ (sq_pos_of_pos hpos)] at hsq
  have hden : 0 < 1 + ∑ i ∈ Icc 1 t, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ^ 2 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Icc 1 t) ↦
      sq_nonneg ‖optMuonAG sgrad orth θ X₁ ξ i ω‖]
  have hαnext_sq : optMuonAAlpha sgrad orth θ X₁ ξ (t + 1) ω ^ 2 =
      (1 + runningMaxSq (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) t) /
        (1 + ∑ i ∈ Icc 1 t, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ^ 2) := by
    rw [optMuonAAlpha_eq_rho, Nat.add_sub_cancel, rho_def, runningSumSq_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg (by
        linarith [runningMaxSq_nonneg (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) t]) hden.le)]
    norm_num
  have hmax := runningMaxSq_le (sq_nonneg hG) fun i hi1 hit ↦
    pow_le_pow_left₀ (norm_nonneg _) (hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, hit.trans htT⟩)) 2
  have h1 : optMuonAAlpha sgrad orth θ X₁ ξ (t + 1) ω ^ 2 ≤
      (1 + hG ^ 2) / (1 + ∑ i ∈ Icc 1 t, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ^ 2) := by
    rw [hαnext_sq]; exact div_le_div_of_nonneg_right (by linarith) hden.le
  exact hα_sq.trans ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (by ring))

/-- Pathwise bound on cumulative positive increments `∑ max 0 (α_t - α_{t+1})` in OptMuon-A. -/
theorem optMuonA_sum_posPart_alpha_sub_le {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ t ∈ Icc 1 T, max 0 (optMuonAAlpha sgrad orth θ X₁ ξ t ω -
        optMuonAAlpha sgrad orth θ X₁ ξ (t + 1) ω) ≤ 2 * Real.log (Real.exp 1 + hG ^ 2) := by
  have hshift : ∑ t ∈ Icc 1 T, max 0 (optMuonAAlpha sgrad orth θ X₁ ξ t ω -
      optMuonAAlpha sgrad orth θ X₁ ξ (t + 1) ω) =
      ∑ j ∈ range T, max 0 (rho (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) (1 / 2) j -
        rho (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) (1 / 2) (j + 1)) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [optMuonAAlpha_eq_rho, optMuonAAlpha_eq_rho, add_comm 1 j, Nat.add_sub_cancel,
      show j + 1 + 1 - 1 = j + 1 by omega]
  have hp := sum_posPart_rho_sub_le (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) (q := 1 / 2)
    (by norm_num) (by norm_num) T
  have hmax := runningMaxSq_le (sq_nonneg hG) fun i hi1 hit ↦
    pow_le_pow_left₀ (norm_nonneg _) (hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, hit⟩)) 2
  have hrnn := runningMaxSq_nonneg (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) T
  have hlog := Real.log_le_log (by linarith [Real.exp_pos 1, hrnn])
    (show Real.exp 1 + runningMaxSq (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) T ≤
      Real.exp 1 + hG ^ 2 by linarith)
  rw [hshift]; linarith

private lemma optMuonA_gamma_sq_M_sq_div_alpha_le {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) {B : ℝ}
    (hV_le : ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ B) :
    optMuonAGamma sgrad orth θ X₁ ξ t ω ^ 2 * ‖optMuonAM sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        optMuonAAlpha sgrad orth θ X₁ ξ t ω ≤ B ^ 2 := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le t) with rfl | hpos
  · simp [sq_nonneg B]
  have hα_pos := optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω
  have hγ_le : optMuonAGamma sgrad orth θ X₁ ξ t ω ≤ optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 2 :=
    (optMuonAGamma_eq sgrad orth θ X₁ ξ hpos ω).symm ▸ min_le_left _ _
  have hγ_nn : 0 ≤ optMuonAGamma sgrad orth θ X₁ ξ t ω := by
    have hgb := optMuonAGammaBar_pos sgrad orth θ X₁ ξ hpos ω
    rw [optMuonAGammaBar_apply] at hgb
    exact (div_pos_iff.mp hgb).elim (fun ⟨h1, _⟩ ↦ h1.le) (fun ⟨_, h2⟩ ↦ absurd h2 hα_pos.not_gt)
  have hγ_sq :
      optMuonAGamma sgrad orth θ X₁ ξ t ω ^ 2 ≤ optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hγ_nn hγ_le 2
  have hV_norm : ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ =
      optMuonAAlpha sgrad orth θ X₁ ξ t ω * ‖optMuonAM sgrad orth θ X₁ ξ t ω‖ := by
    rw [optMuonAV_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
  have h1 : optMuonAGamma sgrad orth θ X₁ ξ t ω ^ 2 * ‖optMuonAM sgrad orth θ X₁ ξ t ω‖ ^ 2 /
      optMuonAAlpha sgrad orth θ X₁ ξ t ω ≤
      optMuonAAlpha sgrad orth θ X₁ ξ t ω * ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hγ_sq (sq_nonneg _)) hα_pos.le).trans_eq ?_
    rw [hV_norm, mul_pow]; field_simp [hα_pos.ne']
  exact h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV_le 2)
    hα_pos.le).trans (mul_le_of_le_one_left (sq_nonneg B) (optMuonAAlpha_le_one _ _ _ _ _ t ω)))

private lemma optMuonA_sum_gamma_sq_M_sq_div_alpha_le {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (hhG : 0 < hG) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ)
    (ω : Ω) (hG_bdd : ∀ i ∈ Icc 1 k, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ j ∈ Icc 1 k, optMuonAGamma sgrad orth θ X₁ ξ j ω ^ 2 *
        ‖optMuonAM sgrad orth θ X₁ ξ j ω‖ ^ 2 / optMuonAAlpha sgrad orth θ X₁ ξ j ω ≤
      2 * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (k + 1 : ℕ)) := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, zero_add, Nat.cast_one]
    have h1 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one
    have h2 := (optMuonA_one_le_log_exp_add zero_le_one).trans' zero_le_one; positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  set α := fun j ↦ optMuonAAlpha sgrad orth θ X₁ ξ j ω
  set M := fun j ↦ optMuonAM sgrad orth θ X₁ ξ j ω
  set V := fun j ↦ optMuonAV sgrad orth θ X₁ ξ j ω
  set G := fun j ↦ optMuonAG sgrad orth θ X₁ ξ j ω
  have hα_pos : ∀ j, 0 < α j := fun j ↦ optMuonAAlpha_pos sgrad orth θ X₁ ξ j ω
  have hstep1 : ∑ j ∈ Icc 1 k, optMuonAGamma sgrad orth θ X₁ ξ j ω ^ 2 * ‖M j‖ ^ 2 / α j ≤
      ∑ j ∈ Icc 1 k, (α j * ‖M j‖ ^ 2) / (1 + ∑ i ∈ Icc 1 j, α i * ‖M i‖ ^ 2) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hγ := optMuonAGamma_eq sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hj).1 ω
    have hden : 0 < 1 + ∑ i ∈ Icc 1 j, α i * ‖M i‖ ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Icc 1 j) ↦
        mul_nonneg (hα_pos i).le (sq_nonneg ‖M i‖)]
    have hγ_le : optMuonAGamma sgrad orth θ X₁ ξ j ω ≤
        α j * (1 + ∑ i ∈ Icc 1 j, α i * ‖M i‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
      hγ.symm ▸ min_le_right _ _
    have hγ_nn : 0 ≤ optMuonAGamma sgrad orth θ X₁ ξ j ω := by
      rw [hγ]; exact le_min (sq_nonneg _) (mul_nonneg (hα_pos j).le (Real.rpow_nonneg hden.le _))
    have hγ_sq : optMuonAGamma sgrad orth θ X₁ ξ j ω ^ 2 ≤
        α j ^ 2 * (1 + ∑ i ∈ Icc 1 j, α i * ‖M i‖ ^ 2)⁻¹ := by
      have hr : ((1 + ∑ i ∈ Icc 1 j, α i * ‖M i‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (1 + ∑ i ∈ Icc 1 j, α i * ‖M i‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hden.le,
          show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      simpa only [mul_pow, hr] using pow_le_pow_left₀ hγ_nn hγ_le 2
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_sq (sq_nonneg _))
      (hα_pos j).le).trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]; field_simp [(hα_pos j).ne']
  have hlog1 := sum_Icc_div_one_add_le_log (fun j ↦ mul_nonneg (hα_pos j).le (sq_nonneg ‖M j‖)) k
  have hpre := optMuonA_prelim_bounds_pathwise (gradf := fun _ ↦ 0) sgrad orth θ hhG X₁ ξ k ω
    hG_bdd fun _ ↦ by simpa using hhG.le
  have hsum_V : ∑ j ∈ Icc 1 k, α j * ‖M j‖ ^ 2 ≤
      Real.sqrt (1 + hG ^ 2) / α k * ∑ j ∈ Icc 1 k, ‖V j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hV_norm : ‖V j‖ = α j * ‖M j‖ := by
      dsimp only [V]; rw [optMuonAV_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos j)]
    have hα_div : (α j)⁻¹ ≤ Real.sqrt (1 + hG ^ 2) / α k := by
      rw [le_div_iff₀ (hα_pos k), inv_mul_le_iff₀ (hα_pos j)]
      exact ((div_le_iff₀ (hα_pos j)).mp (hpre.2.1 j hj)).trans_eq (mul_comm _ _)
    rw [show α j * ‖M j‖ ^ 2 = (α j)⁻¹ * ‖V j‖ ^ 2 by
      rw [hV_norm, mul_pow]; field_simp [(hα_pos j).ne']]
    exact mul_le_mul_of_nonneg_right hα_div (sq_nonneg _)
  have hG_sum : ∑ j ∈ Icc 1 k, ‖G j‖ ^ 2 ≤ (k : ℝ) * hG ^ 2 := by
    have h := Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hG_bdd j hj) 2
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using h
  have hαk_inv : (α k)⁻¹ ≤ Real.sqrt (1 + (k : ℝ) * hG ^ 2) := by
    dsimp only [α]; rw [optMuonAAlpha_eq_rho, Real.sqrt_eq_rpow]
    have h1 := inv_rho_le_rpow_one_add_runningSumSq (fun i ↦ ‖G i‖) (q := 1 / 2)
      (by norm_num) (k - 1)
    have hrhs : runningSumSq (fun i ↦ ‖G i‖) (k - 1) ≤ (k : ℝ) * hG ^ 2 :=
      (runningSumSq_mono (fun i ↦ ‖G i‖) (Nat.sub_le k 1)).trans (runningSumSq_def .. ▸ hG_sum)
    exact h1.trans (Real.rpow_le_rpow (by linarith [runningSumSq_nonneg (fun i ↦ ‖G i‖) (k - 1)])
      (by linarith) (by norm_num))
  have hsum_ub : ∑ j ∈ Icc 1 k, α j * ‖M j‖ ^ 2 ≤
      2 * (1 + hG) * Real.sqrt (1 + hG ^ 2) * ((k : ℝ) * hG ^ 2) *
        Real.sqrt (1 + (k : ℝ) * hG ^ 2) := by
    have hV' := (optMuonA_sum_norm_V_sq_le_pathwise sgrad orth θ hhG X₁ ξ k ω hG_bdd).trans
      (mul_le_mul_of_nonneg_left hG_sum (by positivity))
    have hdiv : Real.sqrt (1 + hG ^ 2) / α k ≤
        Real.sqrt (1 + hG ^ 2) * Real.sqrt (1 + (k : ℝ) * hG ^ 2) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hαk_inv (Real.sqrt_nonneg _)
    exact (hsum_V.trans (mul_le_mul hdiv hV' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity))).trans_eq (by ring)
  have hsum_nn : 0 ≤ ∑ j ∈ Icc 1 k, α j * ‖M j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα_pos j).le (sq_nonneg _)
  have hlog2 := Real.log_le_log (by linarith : 0 < 1 + ∑ j ∈ Icc 1 k, α j * ‖M j‖ ^ 2)
    (by linarith [hsum_ub] : 1 + ∑ j ∈ Icc 1 k, α j * ‖M j‖ ^ 2 ≤
      1 + 2 * (1 + hG) * Real.sqrt (1 + hG ^ 2) * ((k : ℝ) * hG ^ 2) *
        Real.sqrt (1 + (k : ℝ) * hG ^ 2))
  exact hstep1.trans (hlog1.trans (hlog2.trans (optMuonA_log_one_add_sharp_aux hk1 hhG.le)))

/-- Integrability and expectation upper bound on the weighted cumulative tracking residual
$\sum_{t=1}^T W_{t-1} B_t$ for any nondecreasing adapted bounded weight sequence $W_t$. -/
theorem optMuonA_weighted_sum_B_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    [IsProbabilityMeasure 𝒟] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) {σ hG : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) (W : ℕ → Ω → ℝ)
    (hW_nonneg : ∀ t, t ≤ T → ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hW_meas : ∀ t, t ≤ T → StronglyMeasurable[sampleFiltration ξ hIID.measurable t] (W t))
    (hW_le : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, W (t - 1) ω ≤ W T ω)
    (hWT_bdd : ∃ CW, 0 ≤ CW ∧ ∀ᵐ ω ∂μ, W T ω ≤ CW) :
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω * optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω)
      μ ∧
    ∫ ω, ∑ t ∈ Icc 1 T, W (t - 1) ω * optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω ∂μ ≤
      (32 * (1 + hG ^ 2) ^ 2 + 16 * Real.sqrt (1 + hG ^ 2) ^ 5 +
        6 * ((n : ℝ) * L ^ 2 * θ ^ 2)) * Real.log (Real.exp 1 + hG ^ 2) *
        Real.log (Real.exp 1 + T) * ∫ ω, W T ω ∂μ := by
  set ℱ := sampleFiltration ξ hIID.measurable; set ϖ := Real.sqrt (1 + hG ^ 2)
  set δ := (n : ℝ) * L ^ 2 * θ ^ 2; have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hgrad_meas := measurable_of_continuous_frob_matrix hsmooth.continuous_grad
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  rcases hWT_bdd with ⟨CW, hCW_nn, hWT_le_CW⟩
  have hWT_int := optMuonA_integrable_of_sm_nonneg_bdd ((hW_meas T le_rfl).mono (ℱ.le T)) CW
    ((hW_nonneg T le_rfl).and hWT_le_CW)
  have hWT_int_nn : 0 ≤ ∫ ω, W T ω ∂μ := integral_nonneg_of_ae (hW_nonneg T le_rfl)
  by_cases hT0 : T = 0
  · subst hT0; simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, integral_zero,
      Nat.cast_zero, add_zero]
    have hlog1 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one
    have hlog2 : 0 ≤ Real.log (Real.exp 1) := by rw [Real.log_exp]; norm_num
    exact ⟨integrable_zero _ _ _, mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlog1) hlog2)
      hWT_int_nn⟩
  have hW_meas_prev : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[ℱ (t - 1)] (W (t - 1)) :=
    fun t _ htT ↦ hW_meas (t - 1) ((Nat.sub_le t 1).trans htT)
  have hW_bdd_prev : ∀ t, t ≤ T → ∀ᵐ ω ∂μ, 0 ≤ W t ω ∧ W t ω ≤ CW := fun t htT ↦ by
    rcases eq_or_lt_of_le htT with heq | hlt
    · rw [heq]; exact (hW_nonneg T le_rfl).and hWT_le_CW
    · filter_upwards [hW_nonneg t htT, hW_le (t + 1) (by omega) hlt, hWT_le_CW] with ω h0 hle hc
      exact ⟨h0, hle.trans hc⟩
  let α := optMuonAAlpha sgrad orth θ X₁ ξ; let γ := optMuonAGamma sgrad orth θ X₁ ξ
  let M := optMuonAM sgrad orth θ X₁ ξ; let G := optMuonAG sgrad orth θ X₁ ξ
  let X := optMuonAX sgrad orth θ X₁ ξ; let S := optMuonAS gradf sgrad orth θ X₁ ξ
  let ε := optMuonAEps gradf sgrad orth θ X₁ ξ
  have hX_m : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[ℱ (t - 1)] (X t) := fun t _ _ ↦
    stronglyMeasurable_optMuonAX hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hG_m : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[ℱ t] (G t) := fun t _ _ ↦
    stronglyMeasurable_optMuonAG hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hUnbiased : ∀ t, 1 ≤ t → t ≤ T → μ[G t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦ gradf (X t ω) :=
    fun t ht1 htT ↦ by
      have heq : G t = fun ω ↦ sgrad (X t ω) (ξ t ω) := funext fun ω ↦
        optMuonAG_eq _ _ _ _ _ ht1 ω
      rw [heq]; exact condExp_sgrad_ae_eq hsgrad_meas hVar hBG hIID ht1 (hX_m t ht1 htT)
  have hG_ae : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, ‖G t ω‖ ≤ hG := fun t ht1 _ ↦ by
    filter_upwards [hIID.ae_forall_norm_sgrad_le hBG ht1] with ω hω
    dsimp only [G]; rw [optMuonAG_eq sgrad orth θ X₁ ξ ht1 ω]; exact hω _
  have hS_m t :=
    stronglyMeasurable_optMuonAS hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hα_m t :=
    stronglyMeasurable_optMuonAAlpha hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hγ_m t :=
    stronglyMeasurable_optMuonAGamma hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hM_m t :=
    stronglyMeasurable_optMuonAM hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hε_m t :=
    stronglyMeasurable_optMuonAEps hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hW_m' : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable (W (t - 1)) := fun t ht1 htT ↦
    (hW_meas_prev t ht1 htT).mono (ℱ.le (t - 1))
  have hα_m' t : StronglyMeasurable (α t) := (hα_m t).mono (ℱ.le (t - 1))
  have hγ_m' t : StronglyMeasurable (γ t) := (hγ_m t).mono (ℱ.le t)
  have hM_m' t : StronglyMeasurable (M t) := (hM_m t).mono (ℱ.le t)
  have hS_m' t : StronglyMeasurable (S t) := (hS_m t).mono (ℱ.le t)
  have hε_m' t : StronglyMeasurable (ε t) := (hε_m t).mono (ℱ.le t)
  have hc4_le : ∀ t ω, 0 ≤ 2 * α t ω * (1 - α t ω) * (1 + α t ω) ∧
      |2 * α t ω * (1 - α t ω) * (1 + α t ω)| ≤ 4 := fun t ω ↦ by
    have h0 := (optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω).le
    have h1 := optMuonAAlpha_le_one sgrad orth θ X₁ ξ t ω
    have h1_nn : 0 ≤ 1 - α t ω := sub_nonneg.mpr h1
    have hp : 0 ≤ 2 * α t ω * (1 - α t ω) * (1 + α t ω) := by positivity
    have hle : 2 * α t ω * (1 - α t ω) * (1 + α t ω) ≤ 4 := by
      nlinarith [mul_nonneg h1_nn (show 0 ≤ 1 - α t ω ^ 2 by nlinarith)]
    exact ⟨hp, (abs_of_nonneg hp).symm ▸ hle⟩
  have hae_G := ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T
  have hT1_int : ∀ t ∈ Icc 1 T, Integrable
      (fun ω ↦ W (t - 1) ω * (2 * α t ω ^ 2 * ‖ε t ω‖ ^ 2)) μ := fun t ht ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    refine optMuonA_integrable_of_sm_nonneg_bdd ((hW_m' t ht1 htT).mul
      ((stronglyMeasurable_const.mul ((hα_m' t).pow 2)).mul
        ((continuous_norm.comp_stronglyMeasurable (hε_m' t)).pow 2)))
      (CW * (2 * (2 * hG) ^ 2)) ?_
    filter_upwards [hW_bdd_prev (t - 1) (by omega), hG_ae t ht1 htT] with ω ⟨hW0, hW⟩ _
    have hε1 : ‖ε t ω‖ ≤ 2 * hG := by
      dsimp only [ε]; rw [optMuonAEps_apply]
      exact (norm_sub_le _ _).trans (by linarith [hgrad_bdd (X t ω)])
    have hα_sq : α t ω ^ 2 ≤ 1 := by
      have h0 := (optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω).le
      have h1 := optMuonAAlpha_le_one sgrad orth θ X₁ ξ t ω; nlinarith
    exact ⟨mul_nonneg hW0 (by positivity), mul_le_mul hW (mul_le_mul (by linarith)
      (pow_le_pow_left₀ (norm_nonneg _) hε1 2) (sq_nonneg _) zero_le_two) (by positivity) hCW_nn⟩
  have hT2_int : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ W (t - 1) ω * (2 * α t ω * (1 - α t ω) *
      (1 + α t ω) * ⟪S (t - 1) ω, ε t ω⟫_ℝ)) μ := fun t ht ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    refine Integrable.of_bound ((hW_m' t ht1 htT).mul
      ((((stronglyMeasurable_const.mul (hα_m' t)).mul (stronglyMeasurable_const.sub (hα_m' t))).mul
        (stronglyMeasurable_const.add (hα_m' t))).mul
        (optMuonA_stronglyMeasurable_frob_inner (hS_m' (t - 1)) (hε_m' t)))).aestronglyMeasurable
      (CW * (4 * (2 * ϖ ^ 2 * (2 * hG)))) ?_
    filter_upwards [hW_bdd_prev (t - 1) (by omega), hae_G] with ω ⟨hW0, hW⟩ hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    have hin : |⟪S (t - 1) ω, ε t ω⟫_ℝ| ≤ 2 * ϖ ^ 2 * (2 * hG) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hpre.2.2.2.2.1 (t - 1) (by omega))
        (hpre.2.2.2.2.2 t ht) (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hW0]
    exact mul_le_mul hW (mul_le_mul (hc4_le t ω).2 hin (abs_nonneg _) (by norm_num))
      (by positivity) hCW_nn
  have hT3_int : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ W (t - 1) ω * (4 * ϖ ^ 5 *
      |α (t - 1) ω / α t ω - 1|)) μ := fun t ht ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    refine optMuonA_integrable_of_sm_nonneg_bdd ((hW_m' t ht1 htT).mul (stronglyMeasurable_const.mul
      (continuous_abs.comp_stronglyMeasurable
        (((hα_m' (t - 1)).div (hα_m' t)).sub stronglyMeasurable_const)))) (CW * (4 * ϖ ^ 5)) ?_
    filter_upwards [hW_bdd_prev (t - 1) (by omega)] with ω ⟨hW0, hW⟩
    have hr := div_pos (optMuonAAlpha_pos sgrad orth θ X₁ ξ (t - 1) ω)
      (optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω)
    have habs : |α (t - 1) ω / α t ω - 1| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [optMuonAAlpha_prev_div_le sgrad orth θ X₁ ξ ht1 ω], by linarith⟩
    exact ⟨mul_nonneg hW0 (by positivity), mul_le_mul hW
      ((mul_le_mul_of_nonneg_left habs (show 0 ≤ 4 * ϖ ^ 5 by positivity)).trans_eq (mul_one _))
      (by positivity) hCW_nn⟩
  have hT4_int : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ W (t - 1) ω * (3 * δ *
      (γ (t - 1) ω ^ 2 * ‖M (t - 1) ω‖ ^ 2 / α (t - 1) ω))) μ := fun t ht ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    refine optMuonA_integrable_of_sm_nonneg_bdd ((hW_m' t ht1 htT).mul (stronglyMeasurable_const.mul
      ((((hγ_m' (t - 1)).pow 2).mul ((continuous_norm.comp_stronglyMeasurable
        (hM_m' (t - 1))).pow 2)).div (hα_m' (t - 1))))) (CW * (3 * δ * ϖ ^ 4)) ?_
    filter_upwards [hW_bdd_prev (t - 1) (by omega), hae_G] with ω ⟨hW0, hW⟩ hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    have hterm_le := (optMuonA_gamma_sq_M_sq_div_alpha_le sgrad orth θ X₁ ξ (t - 1) ω
      (hpre.2.2.2.1 (t - 1) (by omega)).2).trans_eq (by rw [← pow_mul])
    have hα0 := (optMuonAAlpha_pos sgrad orth θ X₁ ξ (t - 1) ω).le
    exact ⟨mul_nonneg hW0 (mul_nonneg (by positivity) (div_nonneg (by positivity) hα0)),
      mul_le_mul hW (mul_le_mul_of_nonneg_left hterm_le (by positivity)) (by positivity) hCW_nn⟩
  let T1 : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω * (2 * α t ω ^ 2 * ‖ε t ω‖ ^ 2)
  let T2 : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω *
    (2 * α t ω * (1 - α t ω) * (1 + α t ω) * ⟪S (t - 1) ω, ε t ω⟫_ℝ)
  let T3 : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω * (4 * ϖ ^ 5 * |α (t - 1) ω / α t ω - 1|)
  let T4 : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω *
    (3 * δ * (γ (t - 1) ω ^ 2 * ‖M (t - 1) ω‖ ^ 2 / α (t - 1) ω))
  have hS1 : Integrable T1 μ := integrable_finsetSum (Icc 1 T) hT1_int
  have hS2 : Integrable T2 μ := integrable_finsetSum (Icc 1 T) hT2_int
  have hS3 : Integrable T3 μ := integrable_finsetSum (Icc 1 T) hT3_int
  have hS4 : Integrable T4 μ := integrable_finsetSum (Icc 1 T) hT4_int
  have h12_int : Integrable (fun ω ↦ T1 ω + T2 ω) μ := hS1.add hS2
  have h123_int : Integrable (fun ω ↦ T1 ω + T2 ω + T3 ω) μ := h12_int.add hS3
  have hsplit : (fun ω ↦ ∑ t ∈ Icc 1 T, W (t - 1) ω *
      optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω) = fun ω ↦ T1 ω + T2 ω + T3 ω + T4 ω := by
    ext ω; dsimp only [T1, T2, T3, T4]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [optMuonAB_apply]; ring
  refine ⟨hsplit ▸ h123_int.add hS4, ?_⟩
  rw [hsplit, integral_add h123_int hS4, integral_add h12_int hS3, integral_add hS1 hS2]
  have hae_Wle : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T, W (t - 1) ω ≤ W T ω :=
    optMuonA_ae_ball_finset (Icc 1 T) fun t ht ↦
      hW_le t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
  have hbound1 : ∫ ω, T1 ω ∂μ ≤ 32 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) *
      Real.log (Real.exp 1 + T) * ∫ ω, W T ω ∂μ := by
    have hae_W := optMuonA_ae_ball_finset (Icc 1 T) fun t ht ↦
      hW_nonneg (t - 1) (by have := (Finset.mem_Icc.mp ht).2; omega)
    have hae_le : T1 ≤ᵐ[μ] fun ω ↦ 4 * (1 + hG ^ 2) * ∑ t ∈ Icc 1 T, W (t - 1) ω *
        (‖G t ω - gradf (X t ω)‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2)) := by
      filter_upwards [hae_W, hae_G] with ω hW0 hG_all
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
      have h2α : 2 * α t ω ^ 2 ≤ 4 * (1 + hG ^ 2) / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left
          (optMuonA_alpha_sq_le_div sgrad orth θ X₁ ξ ht1 htT ω hG_all) zero_le_two).trans_eq
          (by ring)
      have heps : ε t ω = G t ω - gradf (X t ω) := optMuonAEps_apply gradf sgrad orth θ X₁ ξ t ω
      calc W (t - 1) ω * (2 * α t ω ^ 2 * ‖ε t ω‖ ^ 2)
          = W (t - 1) ω * ((2 * α t ω ^ 2) * ‖G t ω - gradf (X t ω)‖ ^ 2) := by rw [heps]
        _ ≤ W (t - 1) ω * ((4 * (1 + hG ^ 2) / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2)) *
              ‖G t ω - gradf (X t ω)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2α (sq_nonneg _)) (hW0 t ht)
        _ = _ := by ring
    have hsn := weighted_self_normalized_noise_bound (ℱ := ℱ) (T := T) hhG hX_m hG_m hgrad_meas
      hUnbiased hG_ae hW_nonneg hW_meas_prev hW_le hWT_int
    have hsn_int : Integrable (fun ω ↦ 4 * (1 + hG ^ 2) * ∑ t ∈ Icc 1 T, W (t - 1) ω *
        (‖G t ω - gradf (X t ω)‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2))) μ := by
      refine Integrable.const_mul (integrable_finsetSum _ fun t ht ↦ ?_) _
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
      have hdiff_sm : StronglyMeasurable (fun ω ↦ G t ω - gradf (X t ω)) :=
        ((hG_m t ht1 htT).mono (ℱ.le t)).sub (stronglyMeasurable_of_measurable_matrix
          (hgrad_meas.comp ((hX_m t ht1 htT).mono (ℱ.le (t - 1))).measurable))
      refine optMuonA_integrable_of_sm_nonneg_bdd ((hW_m' t ht1 htT).mul
        (((continuous_norm.comp_stronglyMeasurable hdiff_sm).pow 2).div
          (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
            (continuous_norm.comp_stronglyMeasurable ((hG_m i (Finset.mem_Icc.mp hi).1
              ((Finset.mem_Icc.mp hi).2.trans htT)).mono (ℱ.le i))).pow 2))))
        (CW * (2 * hG) ^ 2) ?_
      filter_upwards [hW_bdd_prev (t - 1) (by omega), hG_ae t ht1 htT] with ω ⟨hW0, hW⟩ _
      have hden : 1 ≤ 1 + ∑ i ∈ Icc 1 t, ‖G i ω‖ ^ 2 := by
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Icc 1 t) ↦ sq_nonneg ‖G i ω‖]
      have hε1 : ‖G t ω - gradf (X t ω)‖ ≤ 2 * hG :=
        (norm_sub_le _ _).trans (by linarith [hgrad_bdd (X t ω)])
      exact ⟨mul_nonneg hW0 (div_nonneg (sq_nonneg _) (by linarith)), mul_le_mul hW
        ((div_le_self (sq_nonneg _) hden).trans (pow_le_pow_left₀ (norm_nonneg _) hε1 2))
        (by positivity) hCW_nn⟩
    exact ((integral_mono_ae hS1 hsn_int hae_le).trans_eq (integral_const_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left hsn (by positivity)).trans_eq (by ring))
  have hbound2 : ∫ ω, T2 ω ∂μ = 0 := by
    dsimp only [T2]; rw [integral_finsetSum _ hT2_int]; refine Finset.sum_eq_zero fun t ht ↦ ?_
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    have hε_eq : (fun ω ↦ W (t - 1) ω * (2 * α t ω * (1 - α t ω) * (1 + α t ω) *
        ⟪S (t - 1) ω, ε t ω⟫_ℝ)) = fun ω ↦ (W (t - 1) ω * (2 * α t ω * (1 - α t ω) *
          (1 + α t ω))) * ⟪S (t - 1) ω, sgrad (X t ω) (ξ t ω) - gradf (X t ω)⟫_ℝ := by
      ext ω; dsimp only [ε, G, X]
      rw [optMuonAEps_apply, optMuonAG_eq sgrad orth θ X₁ ξ ht1 ω]; ring
    rw [hε_eq]
    have hc_m : StronglyMeasurable[ℱ (t - 1)]
        (fun ω ↦ W (t - 1) ω * (2 * α t ω * (1 - α t ω) * (1 + α t ω))) :=
      (hW_meas_prev t ht1 htT).mul (((stronglyMeasurable_const.mul (hα_m t)).mul
        (stronglyMeasurable_const.sub (hα_m t))).mul (stronglyMeasurable_const.add (hα_m t)))
    have hc_bdd : ∀ᵐ ω ∂μ, |W (t - 1) ω * (2 * α t ω * (1 - α t ω) * (1 + α t ω))| ≤ CW * 4 := by
      filter_upwards [hW_bdd_prev (t - 1) (by omega)] with ω ⟨hW0, hW⟩
      rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_mul hW (hc4_le t ω).2 (abs_nonneg _) hCW_nn
    have hS_bdd : ∀ᵐ ω ∂μ, ‖S (t - 1) ω‖ ≤ 2 * ϖ ^ 2 := by
      filter_upwards [hae_G] with ω hG_all
      exact (optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd).2.2.2.2.1
        (t - 1) (by omega)
    exact integral_mul_inner_sgrad_sub_gradf_eq_zero hgrad_meas hsgrad_meas hVar hBG hIID ht1
      hc_m (hS_m (t - 1)) (hX_m t ht1 htT) hc_bdd hS_bdd
  have hbound3 : ∫ ω, T3 ω ∂μ ≤ 16 * ϖ ^ 5 * Real.log (Real.exp 1 + hG ^ 2) *
      Real.log (Real.exp 1 + T) * ∫ ω, W T ω ∂μ := by
    have hae_le : T3 ≤ᵐ[μ] fun ω ↦
        (16 * ϖ ^ 5 * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + T)) * W T ω := by
      filter_upwards [hae_Wle, hW_nonneg T le_rfl, hae_G] with ω hW_all hWT0 hG_all
      have h1 : T3 ω ≤ W T ω * (4 * ϖ ^ 5) * ∑ t ∈ Icc 1 T, |α (t - 1) ω / α t ω - 1| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
        have := mul_le_mul_of_nonneg_right (hW_all t ht)
          (by positivity : 0 ≤ 4 * ϖ ^ 5 * |α (t - 1) ω / α t ω - 1|); linarith
      have hsum_abs : ∑ t ∈ Icc 1 T, |α (t - 1) ω / α t ω - 1| ≤
          4 * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + T) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hT0)
        have hIcc1 : Icc 1 (k + 1) = insert 1 (Icc 2 (k + 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hsub : ∑ t ∈ Icc 1 (k + 1), |α (t - 1) ω / α t ω - 1| ≤
            ∑ j ∈ Icc 0 (k + 1), |rho (fun i ↦ ‖G i ω‖) (1 / 2) (j - 1) /
              rho (fun i ↦ ‖G i ω‖) (1 / 2) j - 1| := by
          rw [hIcc1, Finset.sum_insert (by simp : (1 : ℕ) ∉ Icc 2 (k + 1))]
          have h0 : |α (1 - 1) ω / α 1 ω - 1| = 0 := by simp [α]
          rw [h0, zero_add]
          have hsh : ∑ t ∈ Icc 2 (k + 1), |α (t - 1) ω / α t ω - 1| =
              ∑ j ∈ Icc 1 k, |rho (fun i ↦ ‖G i ω‖) (1 / 2) (j - 1) /
                rho (fun i ↦ ‖G i ω‖) (1 / 2) j - 1| := by
            have heq := optMuonA_sum_Icc_shift_succ (fun j ↦ |α j ω / α (j + 1) ω - 1|) k
            refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans (heq.trans
              (Finset.sum_congr rfl fun j _ ↦ ?_))
            · rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp ht).1; omega)]
            · dsimp only [α, G]; rw [optMuonAAlpha_eq_rho, optMuonAAlpha_eq_rho, Nat.add_sub_cancel]
          rw [hsh]; exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
            ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩)
            (fun _ _ _ ↦ abs_nonneg _)
        have hparam := sum_abs_rho_ratio_sub_one_le (fun i ↦ ‖G i ω‖) (q := 1 / 2)
          (by norm_num) (by norm_num) (k + 1)
        have hG_sum := runningSumSq_le_mul (g := fun i ↦ ‖G i ω‖) (B := hG ^ 2) (t := k + 1)
          fun i hi1 hit ↦ pow_le_pow_left₀ (norm_nonneg _)
            (hG_all i (Finset.mem_Icc.mpr ⟨hi1, hit⟩)) 2
        have hlog_le := Real.log_le_log
          (by linarith [runningSumSq_nonneg (fun i ↦ ‖G i ω‖) (k + 1)])
          (by linarith :
            1 + runningSumSq (fun i ↦ ‖G i ω‖) (k + 1) ≤ 1 + ((k + 1 : ℕ) : ℝ) * hG ^ 2)
        have hlog_prod := log_one_add_mul_le_log_mul_log (Nat.cast_nonneg (k + 1)) (sq_nonneg hG)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hsum_abs (by positivity : 0 ≤ W T ω * (4 * ϖ ^ 5))
      linarith
    exact (integral_mono_ae hS3 (hWT_int.const_mul _) hae_le).trans_eq (integral_const_mul _ _)
  have hbound4 : ∫ ω, T4 ω ∂μ ≤ 6 * δ * Real.log (Real.exp 1 + hG ^ 2) *
      Real.log (Real.exp 1 + T) * ∫ ω, W T ω ∂μ := by
    have hae_le : T4 ≤ᵐ[μ] fun ω ↦
        (6 * δ * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + T)) * W T ω := by
      filter_upwards [hae_Wle, hW_nonneg T le_rfl, hae_G] with ω hW_all hWT0 hG_all
      by_cases hT1_eq : T ≤ 1
      · obtain rfl : T = 1 := by omega
        dsimp only [T4, M]; simp only [Icc_self, sum_singleton, Nat.sub_self, optMuonAM_zero,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
        have h1 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one
        have h2 := (optMuonA_one_le_log_exp_add zero_le_one).trans' zero_le_one
        simp only [Nat.cast_one]; exact mul_nonneg (by dsimp only [δ]; positivity) hWT0
      · push Not at hT1_eq
        have hk : (T - 1) + 1 = T := by omega
        have hsum_shift : T4 ω ≤ W T ω * (3 * δ) *
            ∑ j ∈ Icc 1 (T - 1), γ j ω ^ 2 * ‖M j ω‖ ^ 2 / α j ω := by
          have hIcc1 : Icc 1 T = insert 1 (Icc 2 ((T - 1) + 1)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          dsimp only [T4]; rw [hIcc1, Finset.sum_insert (by simp : (1 : ℕ) ∉ Icc 2 ((T - 1) + 1))]
          have h0 : W 0 ω * (3 * δ * (γ 0 ω ^ 2 * ‖M 0 ω‖ ^ 2 / α 0 ω)) = 0 := by
            dsimp only [M]; simp
          rw [Nat.sub_self, h0, zero_add, Finset.mul_sum]
          have hle_each : ∑ t ∈ Icc 2 ((T - 1) + 1), W (t - 1) ω *
                (3 * δ * (γ (t - 1) ω ^ 2 * ‖M (t - 1) ω‖ ^ 2 / α (t - 1) ω)) ≤
              ∑ t ∈ Icc 2 ((T - 1) + 1), W T ω * (3 * δ) *
                (γ (t - 1) ω ^ 2 * ‖M (t - 1) ω‖ ^ 2 / α (t - 1) ω) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have := Finset.mem_Icc.mp ht
            have hWj := hW_all t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have hnn : 0 ≤ 3 * δ * (γ (t - 1) ω ^ 2 * ‖M (t - 1) ω‖ ^ 2 / α (t - 1) ω) :=
              mul_nonneg (by positivity) (div_nonneg (by positivity)
                (optMuonAAlpha_pos sgrad orth θ X₁ ξ (t - 1) ω).le)
            linarith [mul_le_mul_of_nonneg_right hWj hnn]
          exact hle_each.trans_eq (optMuonA_sum_Icc_shift_succ
            (fun j ↦ W T ω * (3 * δ) * (γ j ω ^ 2 * ‖M j ω‖ ^ 2 / α j ω)) (T - 1))
        have hsharp := optMuonA_sum_gamma_sq_M_sq_div_alpha_le sgrad orth θ hhG X₁ ξ (T - 1) ω
          fun i hi ↦ hG_all i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
            (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le T 1)⟩)
        rw [hk] at hsharp
        linarith [mul_le_mul_of_nonneg_left hsharp (by positivity : 0 ≤ W T ω * (3 * δ))]
    exact (integral_mono_ae hS4 (hWT_int.const_mul _) hae_le).trans_eq (integral_const_mul _ _)
  linarith

/-- Part (a) of `lemma:bcd:MuonA`:
$\mathbb{E}[\sum_{t=1}^T B_t] \le C_b \ln(e + T)$ for all $T \in \mathbb{N}$. -/
theorem optMuonA_sum_B_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) {σ hG : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∫ ω, ∑ t ∈ Icc 1 T, optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω ∂μ ≤
      optMuonACb n L θ hG * Real.log (Real.exp 1 + T) := by
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hw := (optMuonA_weighted_sum_B_expect_le θ hsmooth horth X₁ hsgrad_meas hVar hBG hIID T
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl)
    ⟨1, zero_le_one, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩).2
  simp only [one_mul, integral_const, smul_eq_mul, mul_one, MeasureTheory.probReal_univ] at hw
  have hϖ_ge1 : 1 ≤ Real.sqrt (1 + hG ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg hG])
  have hϖ4 : (1 + hG ^ 2) ^ 2 ≤ Real.sqrt (1 + hG ^ 2) ^ 5 := by
    rw [show (1 + hG ^ 2) ^ 2 = Real.sqrt (1 + hG ^ 2) ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
    exact pow_le_pow_right₀ hϖ_ge1 (by omega)
  have hlog1 := optMuonA_one_le_log_exp_add
    (by positivity : 0 ≤ Real.sqrt (1 + hG ^ 2) * (2 * (1 + hG)))
  have hlog2 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one
  have hlogT := (optMuonA_one_le_log_exp_add (Nat.cast_nonneg T)).trans' zero_le_one
  have hδ : 0 ≤ (n : ℝ) * L ^ 2 * θ ^ 2 := by positivity
  have hcoef : (32 * (1 + hG ^ 2) ^ 2 + 16 * Real.sqrt (1 + hG ^ 2) ^ 5 +
      6 * ((n : ℝ) * L ^ 2 * θ ^ 2)) * Real.log (Real.exp 1 + hG ^ 2) ≤
      optMuonACb n L θ hG := by
    rw [optMuonACb_apply]; refine mul_le_mul_of_nonneg_right ?_ hlog2
    have h6 : 6 * ((n : ℝ) * L ^ 2 * θ ^ 2) ≤ 9 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
        Real.log (Real.exp 1 + Real.sqrt (1 + hG ^ 2) * (2 * (1 + hG))) := by nlinarith
    nlinarith
  exact hw.trans (mul_le_mul_of_nonneg_right hcoef hlogT)

private lemma integrable_sum_mul_S_sq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (θ : ℝ) {σ hG : ℝ} (hgrad_meas : Measurable gradf) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) {c : ℕ → Ω → ℝ}
    (hc_sm : ∀ t ∈ Icc 1 T, StronglyMeasurable[sampleFiltration ξ hIID.measurable t] (c t))
    (hc_bdd : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T, 0 ≤ c t ω ∧ c t ω ≤ 1) :
    Integrable
      (fun ω ↦ ∑ t ∈ Icc 1 T, c t ω * ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2) μ := by
  set ℱ := sampleFiltration ξ hIID.measurable; set ϖ := Real.sqrt (1 + hG ^ 2)
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  have hS_m t :=
    stronglyMeasurable_optMuonAS hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  refine optMuonA_integrable_of_sm_nonneg_bdd (Finset.stronglyMeasurable_fun_sum (Icc 1 T)
    fun t ht ↦ ((hc_sm t ht).mono (ℱ.le t)).mul ((continuous_norm.comp_stronglyMeasurable
      ((hS_m t).mono (ℱ.le t))).pow 2)) ((T : ℝ) * (4 * ϖ ^ 4)) ?_
  filter_upwards [hc_bdd, ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T] with ω hcω hG_all
  have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
  refine ⟨Finset.sum_nonneg fun t ht ↦ mul_nonneg (hcω t ht).1 (sq_nonneg _), ?_⟩
  have hsum : ∑ t ∈ Icc 1 T, c t ω * ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      ∑ _ ∈ Icc 1 T, 4 * ϖ ^ 4 := Finset.sum_le_sum fun t ht ↦
    (mul_le_mul (hcω t ht).2 ((pow_le_pow_left₀ (norm_nonneg _)
      (hpre.2.2.2.2.1 t (Finset.mem_Icc.mp ht).2) 2).trans_eq (by ring))
      (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using hsum

/-- Integrability of the cumulative tracking energy `optMuonAU gradf sgrad orth θ X₁ ξ T`. -/
theorem integrable_optMuonAU {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (θ : ℝ) {σ hG : ℝ} (hgrad_meas : Measurable gradf) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    Integrable (optMuonAU gradf sgrad orth θ X₁ ξ T) μ := by
  rw [optMuonAU_def]
  exact integrable_sum_mul_S_sq θ hgrad_meas horth X₁ hsgrad_meas hVar hBG hIID T
    (fun t _ ↦ stronglyMeasurable_optMuonAGammaBar hsgrad_meas horth.measurable θ X₁
      hIID.measurable t) (Filter.Eventually.of_forall fun ω t ht ↦
      ⟨(optMuonAGammaBar_pos sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω).le,
        (optMuonAGammaBar_le_alpha sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω).trans
          (optMuonAAlpha_le_one _ _ _ _ _ t ω)⟩)

/-- Part (b) of `lemma:bcd:MuonA`:
$\mathbb{E}[\sum_{t=1}^T \bar{\gamma}_t \|S_t\|_F^2] \le
\mathbb{E}[\sum_{t=1}^T \alpha_t \|S_t\|_F^2] \le C_c \ln(e + T)$. -/
theorem optMuonA_sum_gammaBar_S_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) {σ hG : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    (∫ ω, ∑ t ∈ Icc 1 T, optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
        ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      ∫ ω, ∑ t ∈ Icc 1 T, optMuonAAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ) ∧
    (∫ ω, ∑ t ∈ Icc 1 T, optMuonAAlpha sgrad orth θ X₁ ξ t ω *
        ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ∂μ ≤
      optMuonACc n L θ hG * Real.log (Real.exp 1 + T)) := by
  set ℱ := sampleFiltration ξ hIID.measurable; set ϖ := Real.sqrt (1 + hG ^ 2)
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hgrad_meas : Measurable gradf :=
    measurable_of_continuous_frob_matrix hsmooth.continuous_grad
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  let α := optMuonAAlpha sgrad orth θ X₁ ξ; let S := optMuonAS gradf sgrad orth θ X₁ ξ
  let γbar := optMuonAGammaBar sgrad orth θ X₁ ξ
  have hU_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, γbar t ω * ‖S t ω‖ ^ 2) μ := by
    have h := integrable_optMuonAU θ hgrad_meas horth X₁ hsgrad_meas hVar hBG hIID T
    rw [optMuonAU_def] at h; exact h
  have hA_int := integrable_sum_mul_S_sq (c := α) θ hgrad_meas horth X₁ hsgrad_meas hVar hBG
    hIID T (fun t _ ↦ (stronglyMeasurable_optMuonAAlpha hsgrad_meas horth.measurable θ X₁
      hIID.measurable t).mono (ℱ.mono (Nat.sub_le t 1))) (Filter.Eventually.of_forall fun ω t _ ↦
      ⟨(optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω).le, optMuonAAlpha_le_one _ _ _ _ _ t ω⟩)
  have hfirst := integral_mono hU_int hA_int fun ω ↦ Finset.sum_le_sum fun t ht ↦
    mul_le_mul_of_nonneg_right
      (optMuonAGammaBar_le_alpha sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω) (sq_nonneg _)
  have hae_B_le : (fun ω ↦ ∑ t ∈ Icc 1 T, α t ω * ‖S t ω‖ ^ 2) ≤ᵐ[μ] fun ω ↦
      ∑ t ∈ Icc 1 T, optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω +
        8 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) := by
    filter_upwards [ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T] with ω hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    have hsum_rec : ∑ t ∈ Icc 1 T, α t ω * ‖S t ω‖ ^ 2 ≤
        ∑ t ∈ Icc 1 T, (1 - α t ω) * (‖S (t - 1) ω‖ ^ 2 - ‖S t ω‖ ^ 2) +
          ∑ t ∈ Icc 1 T, optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have hr := optMuonA_tracking_recursion_pathwise sgrad orth θ (Finset.mem_Icc.mp ht).1 hhG
        hsmooth horth X₁ ξ ω (fun i hi ↦ hG_all i (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Finset.mem_Icc.mp ht).2⟩))
        hgrad_bdd
      linarith
    have hparts := sum_Icc_mul_sub_sq_eq (fun t ↦ 1 - α t ω) (fun t ↦ ‖S t ω‖) T
    have hα1 : 1 - α 1 ω = 0 := by simp [α]
    have hlast_nn : 0 ≤ (1 - α (T + 1) ω) * ‖S T ω‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (optMuonAAlpha_le_one _ _ _ _ _ (T + 1) ω)) (sq_nonneg _)
    have hdiff_sum : ∑ t ∈ Icc 1 T, ((1 - α (t + 1) ω) - (1 - α t ω)) * ‖S t ω‖ ^ 2 ≤
        8 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) := by
      have hterm := Finset.sum_le_sum (s := Icc 1 T) fun t ht ↦ by
        have hS : ‖S t ω‖ ^ 2 ≤ 4 * ϖ ^ 4 :=
          (pow_le_pow_left₀ (norm_nonneg _)
            (hpre.2.2.2.2.1 t (Finset.mem_Icc.mp ht).2) 2).trans_eq (by ring)
        have hm1 : (1 - α (t + 1) ω) - (1 - α t ω) ≤ max 0 (α t ω - α (t + 1) ω) :=
          (le_max_right _ _).trans_eq' (by ring)
        exact (mul_le_mul hm1 hS (sq_nonneg _) (le_max_left _ _)).trans_eq (mul_comm _ _)
      rw [← Finset.mul_sum] at hterm
      exact hterm.trans ((mul_le_mul_of_nonneg_left
        (optMuonA_sum_posPart_alpha_sub_le sgrad orth θ X₁ ξ T ω hG_all)
        (by positivity)).trans_eq (by ring))
    rw [hα1, zero_mul] at hparts; linarith
  have hB_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T,
      optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω) μ := by
    simpa only [one_mul] using (optMuonA_weighted_sum_B_expect_le θ hsmooth horth X₁ hsgrad_meas
      hVar hBG hIID T (fun _ _ ↦ (1 : ℝ))
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl)
      ⟨1, zero_le_one, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩).1
  have hint_exp := (integral_mono_ae hA_int (hB_int.add (integrable_const _)) hae_B_le).trans_eq
    (by
      change ∫ ω, ((fun ω' ↦ ∑ t ∈ Icc 1 T, optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω') ω +
        (fun _ ↦ 8 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2)) ω) ∂μ = _
      rw [integral_add hB_int (integrable_const _), integral_const, smul_eq_mul,
        MeasureTheory.probReal_univ, one_mul])
  have hB_exp := optMuonA_sum_B_expect_le θ hsmooth horth X₁ hsgrad_meas hVar hBG hIID T
  have hlogT := optMuonA_one_le_log_exp_add (Nat.cast_nonneg T)
  have hϖ_ge1 : 1 ≤ ϖ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg hG])
  have h2 := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one
  have h1 := optMuonA_one_le_log_exp_add (by positivity : 0 ≤ ϖ * (2 * (1 + hG)))
  have h8_le : 8 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) ≤ optMuonACb n L θ hG := by
    rw [optMuonACb_apply]; refine mul_le_mul_of_nonneg_right ?_ h2
    have hϖ5 : 8 * ϖ ^ 4 ≤ 52 * ϖ ^ 5 := by nlinarith [pow_nonneg (by linarith : 0 ≤ ϖ) 4]
    have hδ : 0 ≤ 9 * ((n : ℝ) * L ^ 2 * θ ^ 2) * Real.log (Real.exp 1 + ϖ * (2 * (1 + hG))) :=
      by positivity
    dsimp only [ϖ] at hϖ5 hδ ⊢; linarith
  have h8_pos : 0 ≤ 8 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) := by positivity
  exact ⟨hfirst, by rw [optMuonACc_apply]; nlinarith⟩

/-- Pathwise part (c) of `lemma:bcd:MuonA`:
$\sum_{t=1}^T \bar{\gamma}_t^2 \|V_t\|_F^2 \le C_d \ln(e + T)$. -/
theorem optMuonA_sum_gammaBar_sq_V_sq_le_pathwise {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (hhG : 0 < hG) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ t ∈ Icc 1 T, optMuonAGammaBar sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      optMuonACd hG * Real.log (Real.exp 1 + T) := by
  set α := fun t ↦ optMuonAAlpha sgrad orth θ X₁ ξ t ω
  set G := fun t ↦ optMuonAG sgrad orth θ X₁ ξ t ω
  set V := fun t ↦ optMuonAV sgrad orth θ X₁ ξ t ω; set κ := 2 * (1 + hG)
  have h1 : ∑ t ∈ Icc 1 T, optMuonAGammaBar sgrad orth θ X₁ ξ t ω ^ 2 * ‖V t‖ ^ 2 ≤
      ∑ t ∈ Icc 1 T, α t ^ 2 * ‖V t‖ ^ 2 :=
    Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (optMuonAGammaBar_pos sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω).le
      (optMuonAGammaBar_le_alpha sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω) 2) (sq_nonneg _)
  have h2 : ∑ t ∈ Icc 1 T, α t ^ 2 * ‖V t‖ ^ 2 ≤
      2 * (1 + hG ^ 2) * ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i‖ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    exact (mul_le_mul_of_nonneg_right (optMuonA_alpha_sq_le_div sgrad orth θ X₁ ξ ht1 htT ω
      hG_bdd) (sq_nonneg _)).trans_eq (by ring)
  have hV_le_G := fun t (ht : t ≤ T) ↦ optMuonA_sum_norm_V_sq_le_pathwise sgrad orth θ hhG X₁ ξ
    t ω fun i hi ↦ hG_bdd i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans ht⟩)
  have h3 : ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i‖ ^ 2) ≤
      κ * ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖V i‖ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have hdenV : 0 < 1 + ∑ i ∈ Icc 1 t, ‖V i‖ ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Icc 1 t) ↦ sq_nonneg ‖V i‖]
    have hcmp : 1 + ∑ i ∈ Icc 1 t, ‖V i‖ ^ 2 ≤ κ * (1 + ∑ i ∈ Icc 1 t, ‖G i‖ ^ 2) := by
      have hV := hV_le_G t (Finset.mem_Icc.mp ht).2; nlinarith
    calc ‖V t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖G i‖ ^ 2)
        = κ * ‖V t‖ ^ 2 / (κ * (1 + ∑ i ∈ Icc 1 t, ‖G i‖ ^ 2)) := by
            field_simp [show κ ≠ 0 by linarith]
      _ ≤ κ * ‖V t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖V i‖ ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hdenV hcmp
      _ = κ * (‖V t‖ ^ 2 / (1 + ∑ i ∈ Icc 1 t, ‖V i‖ ^ 2)) := by ring
  have h4 := sum_Icc_div_one_add_le_log (fun t ↦ sq_nonneg ‖V t‖) T
  have hG_sum : ∑ t ∈ Icc 1 T, ‖G t‖ ^ 2 ≤ (T : ℝ) * hG ^ 2 := by
    have h := Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hG_bdd t ht) 2
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using h
  have hV_sum_nn : 0 ≤ ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : Real.log (1 + ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2) ≤
      Real.log (Real.exp 1 + κ) * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + T) := by
    have hV_ub := (hV_le_G T le_rfl).trans (mul_le_mul_of_nonneg_left hG_sum (by linarith))
    have hl1 := Real.log_le_log (by linarith) (by linarith :
      1 + ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2 ≤ 1 + κ * ((T : ℝ) * hG ^ 2))
    have hl2 := log_one_add_mul_le_log_mul_log (by linarith : 0 ≤ κ)
      (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg hG))
    have hl3 := log_exp_add_mul_le_log_mul_log (Nat.cast_nonneg T) (sq_nonneg hG)
    have hlogκ := (optMuonA_one_le_log_exp_add (by linarith : 0 ≤ κ)).trans' zero_le_one
    linarith [mul_le_mul_of_nonneg_left hl3 hlogκ]
  have hκ_cub : 2 * (1 + hG ^ 2) * κ ≤ 3 * κ ^ 3 := by
    have h1' : 1 + hG ^ 2 ≤ (1 + hG) ^ 2 := by nlinarith
    have h2' : (1 + hG) ^ 2 = κ ^ 2 / 4 := by simp only [κ]; ring
    nlinarith [pow_nonneg (show 0 ≤ κ by linarith) 3]
  have hcomb : 2 * (1 + hG ^ 2) * (κ * Real.log (1 + ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2)) ≤
      optMuonACd hG * Real.log (Real.exp 1 + T) := by
    rw [optMuonACd_apply]
    have hlog_nn := Real.log_nonneg (by linarith : 1 ≤ 1 + ∑ t ∈ Icc 1 T, ‖V t‖ ^ 2)
    have ha := (optMuonA_one_le_log_exp_add (by linarith : 0 ≤ κ)).trans' zero_le_one
    have hb := (optMuonA_one_le_log_exp_add (sq_nonneg hG)).trans' zero_le_one
    have hc := (optMuonA_one_le_log_exp_add (Nat.cast_nonneg T)).trans' zero_le_one
    exact ((mul_le_mul hκ_cub h5 hlog_nn (by positivity)).trans_eq' (by ring)).trans_eq
      (by simp only [κ]; ring)
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4
    (by linarith))) (by positivity)).trans hcomb))

/-- Almost-sure part (c) of `lemma:bcd:MuonA`:
$\sum_{t=1}^T \bar{\gamma}_t^2 \|V_t\|_F^2 \le C_d \ln(e + T)$ almost surely. -/
theorem optMuonA_sum_gammaBar_sq_V_sq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {m n : ℕ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Icc 1 T, optMuonAGammaBar sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      optMuonACd hG * Real.log (Real.exp 1 + T) := by
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  filter_upwards [ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T] with ω hG_bdd
  exact optMuonA_sum_gammaBar_sq_V_sq_le_pathwise sgrad orth θ hhG X₁ ξ T ω hG_bdd

end Papers.arxiv_2606_08783
