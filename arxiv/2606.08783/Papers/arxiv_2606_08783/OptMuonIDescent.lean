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

public import Papers.arxiv_2606_08783.Trajectories

import Papers.arxiv_2606_08783.ScalarBounds

/-!
# Descent, Momentum-Energy, and Tracking-Error Bounds for OptMuon-I

Formalization of Section 5.2 (Lemmas 5.10–5.13, Appendix D.1–D.4) of Ganzhao Yuan, *OptMuon:
Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality*
(`arXiv:2606.08783`, v1) for OptMuon-I (`q = 2 / 3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonIKappa`, `Papers.arxiv_2606_08783.optMuonIKappa_eq`,
  `Papers.arxiv_2606_08783.optMuonIB`: constant $\kappa$ and tracking-error residual $B_t$.
* `Papers.arxiv_2606_08783.optMuonI_prelim_bounds_pathwise`,
  `Papers.arxiv_2606_08783.optMuonI_prelim_bounds`,
  `Papers.arxiv_2606_08783.optMuonIAlpha_prev_div_le_five_thirds`,
  `Papers.arxiv_2606_08783.optMuonIAlpha_prev_div_le_two`,
  `Papers.arxiv_2606_08783.optMuonIAlpha_one_sub_mul_sqrt_ratio_le`: preliminary bounds.
* `Papers.arxiv_2606_08783.optMuonI_sum_norm_M_sq_le_pathwise`,
  `Papers.arxiv_2606_08783.optMuonI_sum_norm_M_sq_le`: logarithmic momentum-energy bound.
* `Papers.arxiv_2606_08783.optMuonI_tracking_recursion_pointwise`,
  `Papers.arxiv_2606_08783.optMuonI_tracking_recursion`: STORM tracking-error recursion.
* `Papers.arxiv_2606_08783.optMuonI_one_step_descent_pointwise`,
  `Papers.arxiv_2606_08783.optMuonI_one_step_descent`: one-step orthogonalized descent inequality.

## Source correspondence

* `lemma:prop:s:2` (`main.tex:722-725`, `1658-1712`): `optMuonI_prelim_bounds_pathwise`,
  `optMuonI_prelim_bounds`, `optMuonIAlpha_prev_div_le_five_thirds`,
  `optMuonIAlpha_prev_div_le_two`, `optMuonIAlpha_one_sub_mul_sqrt_ratio_le`.
* `lemma:OptMuonI:sumV:byG` (`main.tex:727-728`, `1715-1781`): `optMuonIKappa`, `optMuonIKappa_eq`,
  `optMuonI_sum_norm_M_sq_le_pathwise`, `optMuonI_sum_norm_M_sq_le`.
* `lemma:VR:bound:I` (`main.tex:732-739`, `1785-1829`): `optMuonIB`,
  `optMuonI_tracking_recursion_pointwise`, `optMuonI_tracking_recursion`.
* `lemma:suff:descent:I` (`main.tex:742-748`, `1832-1857`): `optMuonI_one_step_descent_pointwise`,
  `optMuonI_one_step_descent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Constants and Auxiliary Trajectory Residual for OptMuon-I -/

/-- Logarithmic momentum-energy constant
$\kappa := 2 \max\bigl(12,\; 96 \delta \varpi^{3/2} \ln(e + 36 \delta \varpi^{3/2} \lambda)\bigr)$
for OptMuon-I, where $\delta = n L^2 \theta^2$, $\lambda = 1 + \hat{G}^2$, and
$\varpi = (1 + \hat{G}^2)^{2/3}$. -/
noncomputable def optMuonIKappa (n : ℕ) (L θ hG : ℝ) : ℝ :=
  2 * max 12 (96 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) *
    Real.log (Real.exp 1 + 36 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
      (((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) * (1 + hG ^ 2)))

/-- Unapplied unfolding equation for `optMuonIKappa`. -/
theorem optMuonIKappa_def :
    optMuonIKappa = fun (n : ℕ) (L θ hG : ℝ) ↦
      2 * max 12 (96 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) *
        Real.log (Real.exp 1 + 36 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
          (((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) * (1 + hG ^ 2))) := by rfl

/-- Evaluation of `optMuonIKappa`. -/
@[simp, grind =]
theorem optMuonIKappa_apply (n : ℕ) (L θ hG : ℝ) :
    optMuonIKappa n L θ hG =
      2 * max 12 (96 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) *
        Real.log (Real.exp 1 + 36 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
          (((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) * (1 + hG ^ 2))) := by rfl

/-- Simplified representation of `optMuonIKappa` using
$((1 + \hat{G}^2)^{2/3})^{3/2} = 1 + \hat{G}^2$. -/
theorem optMuonIKappa_eq (n : ℕ) (L θ hG : ℝ) :
    optMuonIKappa n L θ hG =
      2 * max 12 (96 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (1 + hG ^ 2) *
        Real.log (Real.exp 1 + 36 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (1 + hG ^ 2) * (1 + hG ^ 2))) := by
  have h : (((1 + hG ^ 2) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) = 1 + hG ^ 2 := by
    rw [← Real.rpow_mul (by positivity)]; norm_num
  rw [optMuonIKappa_apply, h]

/-- Tracking-error recursion residual
$B_t := 2 \alpha_t^2 \|\varepsilon_t\|_F^2 + 8 (n L^2 \theta^2) \gamma_{t-1}^2 \|M_{t-1}\|_F^2 +
2 (1 - \alpha_t) \langle S_{t-1}, \varepsilon_t - (1 - \alpha_t) \varepsilon'_t \rangle_F$
for OptMuon-I. -/
noncomputable def optMuonIB {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 * ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
    8 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
      ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
    2 * (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
      ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
        optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
          (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
            optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ

/-- Unapplied unfolding equation for `optMuonIB`. -/
theorem optMuonIB_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIB gradf sgrad orth L θ X₁ ξ = fun t ω ↦
      2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 * ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
        8 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
        2 * (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
          ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
            optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
              (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
                optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ := by rfl

/-- Evaluation of `optMuonIB`. -/
@[simp, grind =]
theorem optMuonIB_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIB gradf sgrad orth L θ X₁ ξ t ω =
      2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 * ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
        8 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
        2 * (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
          ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
            optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
              (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
                optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ := by rfl

/-! ### 2. Internal Trajectory and Norm Helpers -/

private lemma optMuonIAlpha_pos {m n : ℕ} {Ξ Ω : Type*}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} (t : ℕ) (ω : Ω) :
    0 < optMuonIAlpha sgrad orth θ X₁ ξ t ω := by
  rw [optMuonIAlpha_eq_rho]; exact rho_pos _ (2 / 3) (t - 1)

private lemma optMuonIAlpha_le_one {m n : ℕ} {Ξ Ω : Type*}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} (t : ℕ) (ω : Ω) :
    optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤ 1 := by
  rw [optMuonIAlpha_eq_rho]; exact rho_le_one _ (by norm_num) (t - 1)

private lemma optMuonICumDenom_ge_one {m n : ℕ} {Ξ Ω : Type*}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} (t : ℕ) (ω : Ω) :
    1 ≤ 1 + ∑ j ∈ Icc 1 t, (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
      ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _))

private lemma optMuonIAlpha_div_le_varpi {m n T : ℕ} {Ξ Ω : Type*}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG)
    {k t : ℕ} (hkt : k ≤ t) (htT : t ≤ T) :
    optMuonIAlpha sgrad orth θ X₁ ξ t ω / optMuonIAlpha sgrad orth θ X₁ ξ k ω ≤
      (1 + hG ^ 2) ^ (2 / 3 : ℝ) := by
  rw [optMuonIAlpha_eq_rho, optMuonIAlpha_eq_rho]
  set g : ℕ → ℝ := fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖
  have hmax : runningMaxSq g (t - 1) ≤ hG ^ 2 := runningMaxSq_le (sq_nonneg hG) fun i hi1 hit ↦
    pow_le_pow_left₀ (norm_nonneg _) (hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)) 2
  exact (rho_div_rho_le g (q := 2 / 3) (by norm_num) (by omega : k - 1 ≤ t - 1)).trans
    (Real.rpow_le_rpow (by linarith [runningMaxSq_nonneg g (t - 1)]) (by linarith) (by norm_num))

private lemma optMuonIX_succ_sub_norm_sq {m n : ℕ} {Ξ Ω : Type*}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (horth : IsPolarOrth orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    ‖optMuonIX sgrad orth θ X₁ ξ (t + 1) ω - optMuonIX sgrad orth θ X₁ ξ t ω‖ ^ 2 =
      (n : ℝ) * θ ^ 2 * optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 := by
  have hsub : optMuonIX sgrad orth θ X₁ ξ (t + 1) ω - optMuonIX sgrad orth θ X₁ ξ t ω =
      -((θ * optMuonIGamma sgrad orth θ X₁ ξ t ω * ‖optMuonIM sgrad orth θ X₁ ξ t ω‖) •
        orth (optMuonIM sgrad orth θ X₁ ξ t ω)) := by rw [optMuonIX_succ]; abel
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, horth.frobenius_norm_sq_eq]
  ring

private lemma norm_add_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E] (A B : E) :
    ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2, sq_nonneg (‖A‖ - ‖B‖)]

private lemma norm_convex_comb_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A B : E) :
    ‖(1 - α) • A + α • B‖ ^ 2 ≤ (1 - α) * ‖A‖ ^ 2 + α * ‖B‖ ^ 2 := by
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have htri : ‖(1 - α) • A + α • B‖ ≤ (1 - α) * ‖A‖ + α * ‖B‖ := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h1, abs_of_nonneg hα0])
  have hid : ((1 - α) * ‖A‖ + α * ‖B‖) ^ 2 =
      (1 - α) * ‖A‖ ^ 2 + α * ‖B‖ ^ 2 - α * (1 - α) * (‖A‖ - ‖B‖) ^ 2 := by ring
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
    mul_nonneg (mul_nonneg hα0 h1) (sq_nonneg (‖A‖ - ‖B‖))]

/-! ### 3. Preliminary Bounds on Noise and Adaptive Schedule -/

/-- Consecutive ratio bound $\alpha_{t-1} / \alpha_t \le 5 / 3$ for all $t \ge 1$ in OptMuon-I. -/
theorem optMuonIAlpha_prev_div_le_five_thirds {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω / optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤ 5 / 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  cases k with
  | zero => simp; norm_num
  | succ j =>
    simp only [Nat.add_sub_cancel, optMuonIAlpha_eq_rho]
    set g : ℕ → ℝ := fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖
    have hr0 := rho_pos g (2 / 3) j; have hr1 := rho_pos g (2 / 3) (j + 1)
    have hr_le1 := rho_le_one g (q := 2 / 3) (by norm_num) j
    have hinv := inv_rho_sub_inv_rho_le g (q := 2 / 3) (t := j + 1)
      (by norm_num) (by norm_num) (by omega)
    simp only [Nat.add_sub_cancel] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hr0.le
    have heq : rho g (2 / 3) j * ((rho g (2 / 3) (j + 1))⁻¹ - (rho g (2 / 3) j)⁻¹) =
        rho g (2 / 3) j / rho g (2 / 3) (j + 1) - 1 := by field_simp [hr0.ne', hr1.ne']
    linarith

/-- Consecutive ratio bound $\alpha_{t-1} / \alpha_t \le 2$ for all $t \ge 1$ in OptMuon-I. -/
theorem optMuonIAlpha_prev_div_le_two {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω / optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤ 2 :=
  (optMuonIAlpha_prev_div_le_five_thirds sgrad orth θ X₁ ξ ht ω).trans (by norm_num)

/-- Contraction factor bound $(1 - \alpha_t) \sqrt{\alpha_{t-1} / \alpha_t} \le 1 - \alpha_t / 3$
for all $t \ge 1$ in OptMuon-I. -/
theorem optMuonIAlpha_one_sub_mul_sqrt_ratio_le {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω /
          optMuonIAlpha sgrad orth θ X₁ ξ t ω) ≤
      1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω / 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  cases k with
  | zero => norm_num [optMuonIAlpha_one]
  | succ j =>
    simp only [Nat.add_sub_cancel, optMuonIAlpha_eq_rho]
    have h := one_sub_rho_mul_sqrt_ratio_le (fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖)
      (q := 2 / 3) (t := j + 1) (by norm_num) (by norm_num) (by omega)
    simp only [Nat.add_sub_cancel] at h; linarith

/-- Deterministic pathwise preliminary bounds on $\varepsilon_t, \varepsilon'_t$ and adaptive ratios
$\alpha_t / \alpha_k \le \varpi$, $\gamma_t / \gamma_k \le \sqrt{\varpi}$ for OptMuon-I, where
$\varpi = (1 + \hat{G}^2)^{2/3}$. -/
theorem optMuonI_prelim_bounds_pathwise {m n T : ℕ} {Ξ Ω : Type*}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG)
    (hGPrev_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIGPrev sgrad orth θ X₁ ξ i ω‖ ≤ hG)
    (hgrad_bdd : ∀ X, ‖gradf X‖ ≤ hG) :
    (∀ t ∈ Icc 1 T, ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG ∧
      ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG) ∧
    (∀ k t, 1 ≤ k → k ≤ t → t ≤ T →
      optMuonIAlpha sgrad orth θ X₁ ξ t ω / optMuonIAlpha sgrad orth θ X₁ ξ k ω ≤
        (1 + hG ^ 2) ^ (2 / 3 : ℝ) ∧
      optMuonIGamma sgrad orth θ X₁ ξ t ω / optMuonIGamma sgrad orth θ X₁ ξ k ω ≤
        Real.sqrt ((1 + hG ^ 2) ^ (2 / 3 : ℝ))) := by
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun k t hk1 hkt htT ↦ ?_⟩
  · rw [optMuonIEps_apply]
    have h1 := hG_bdd t ht; have h2 := hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ t ω)
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [optMuonIEpsPrev_apply]
    have h1 := hGPrev_bdd t ht; have h2 := hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)
    exact (norm_sub_le _ _).trans (by linarith)
  · set varpi : ℝ := (1 + hG ^ 2) ^ (2 / 3 : ℝ)
    have hα_ratio := optMuonIAlpha_div_le_varpi hG_bdd hkt htT
    refine ⟨hα_ratio, ?_⟩
    rw [optMuonIGamma_eq sgrad orth θ X₁ ξ (hk1.trans hkt) ω,
      optMuonIGamma_eq sgrad orth θ X₁ ξ hk1 ω]
    set a_t := Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)
    set a_k := Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ k ω)
    set D : ℕ → ℝ := fun s ↦ 1 + ∑ j ∈ Icc 1 s,
      (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ * ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2
    set b_t := (D t) ^ (-(1 / 2 : ℝ)); set b_k := (D k) ^ (-(1 / 2 : ℝ))
    have ha_k_pos : 0 < a_k := Real.sqrt_pos.mpr (optMuonIAlpha_pos k ω)
    have hDk_ge1 : 1 ≤ D k := optMuonICumDenom_ge_one k ω
    have hb_k_pos : 0 < b_k := Real.rpow_pos_of_pos (by linarith) _
    have hD_mono : D k ≤ D t := add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right hkt) fun _ _ _ ↦ mul_nonneg
        (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)) 1
    have hb_anti : b_t ≤ b_k := Real.rpow_le_rpow_of_nonpos (by linarith) hD_mono (by norm_num)
    have hsqrt_varpi_ge1 : 1 ≤ Real.sqrt varpi :=
      Real.one_le_sqrt.mpr (Real.one_le_rpow (by nlinarith [sq_nonneg hG]) (by norm_num))
    by_cases hcmp : a_k ≤ b_k
    · rw [min_eq_left hcmp]
      calc min a_t b_t / a_k ≤ a_t / a_k := div_le_div_of_nonneg_right (min_le_left _ _) ha_k_pos.le
        _ = Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω / optMuonIAlpha sgrad orth θ X₁ ξ k ω) :=
            (Real.sqrt_div (optMuonIAlpha_pos t ω).le _).symm
        _ ≤ Real.sqrt varpi := Real.sqrt_le_sqrt hα_ratio
    · push Not at hcmp; rw [min_eq_right hcmp.le]
      exact (div_le_div_of_nonneg_right (min_le_right _ _) hb_k_pos.le).trans
        (((div_le_one hb_k_pos).mpr hb_anti).trans hsqrt_varpi_ge1)

/-- Almost-sure preliminary bounds on gradient noises $\varepsilon_t, \varepsilon'_t$ and adaptive
ratios $\alpha_t / \alpha_k, \gamma_t / \gamma_k$ for OptMuon-I over $1 \le k \le t \le T$. -/
theorem optMuonI_prelim_bounds {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n T : ℕ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) :
    ∀ᵐ ω ∂μ,
      (∀ t ∈ Icc 1 T, ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG ∧
        ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG) ∧
      (∀ k t, 1 ≤ k → k ≤ t → t ≤ T →
        optMuonIAlpha sgrad orth θ X₁ ξ t ω / optMuonIAlpha sgrad orth θ X₁ ξ k ω ≤
          (1 + hG ^ 2) ^ (2 / 3 : ℝ) ∧
        optMuonIGamma sgrad orth θ X₁ ξ t ω / optMuonIGamma sgrad orth θ X₁ ξ k ω ≤
          Real.sqrt ((1 + hG ^ 2) ^ (2 / 3 : ℝ))) := by
  filter_upwards [(Icc 1 T).eventually_all.mpr fun i hi ↦
    hIID.ae_forall_norm_sgrad_le hBG (Finset.mem_Icc.mp hi).1] with ω hω
  refine optMuonI_prelim_bounds_pathwise (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    (norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG)
  · rw [optMuonIG_eq sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hi).1 ω]; exact hω i hi _
  · rw [optMuonIGPrev_eq sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hi).1 ω]; exact hω i hi _

/-! ### 4. Logarithmic Momentum-Energy Control by Stochastic Gradient Energy -/

private lemma sum_Icc_div_alpha_sq_sub_X_sq_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    ∀ k : ℕ, ∑ t ∈ Icc 1 (k + 1), (optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2)⁻¹ *
        ‖optMuonIX sgrad orth θ X₁ ξ t ω - optMuonIX sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 =
      ∑ s ∈ Icc 1 k, (optMuonIAlpha sgrad orth θ X₁ ξ (s + 1) ω ^ 2)⁻¹ *
        ‖optMuonIX sgrad orth θ X₁ ξ (s + 1) ω - optMuonIX sgrad orth θ X₁ ξ s ω‖ ^ 2
  | 0 => by simp
  | j + 1 => by
    have h1 : Icc 1 (j + 2) = insert (j + 2) (Icc 1 (j + 1)) := by ext; simp; omega
    have h2 : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by ext; simp; omega
    rw [h1, Finset.sum_insert (by simp : j + 2 ∉ Icc 1 (j + 1)),
      sum_Icc_div_alpha_sq_sub_X_sq_eq sgrad orth θ X₁ ξ ω j, h2,
      Finset.sum_insert (by simp : j + 1 ∉ Icc 1 j)]; rfl

/-- Deterministic pathwise logarithmic momentum-energy bound for OptMuon-I: for $T \ge 1$,
$$\sum_{t=1}^T \|M_t\|_F^2 \le \kappa \ln(e + T) \left(1 + \sum_{t=1}^T \|G_t\|_F^2\right).$$ -/
theorem optMuonI_sum_norm_M_sq_le_pathwise {m n T : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {ω : Ω}
    (hT : 1 ≤ T) (hsmooth : IsIndividualSmooth L f gradf sgrad) (horth : IsPolarOrth orth)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      optMuonIKappa n L θ hG * Real.log (Real.exp 1 + (T : ℝ)) *
        (1 + ∑ t ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ t ω‖ ^ 2) := by
  rcases isIndividualSmooth_iff.mp hsmooth with ⟨-, -, hsgrad_lip⟩
  let α := fun t ↦ optMuonIAlpha sgrad orth θ X₁ ξ t ω
  let M := fun t ↦ optMuonIM sgrad orth θ X₁ ξ t ω; let G := fun t ↦ optMuonIG sgrad orth θ X₁ ξ t ω
  let G' := fun t ↦ optMuonIGPrev sgrad orth θ X₁ ξ t ω
  let γ := fun t ↦ optMuonIGamma sgrad orth θ X₁ ξ t ω
  let X := fun t ↦ optMuonIX sgrad orth θ X₁ ξ t ω
  let Z := fun t ↦ ((1 - α t) / α t) • (G t - G' t) + G t
  let gNorm := fun t ↦ ‖G t‖; let mNorm := fun t ↦ ‖M t‖; let zNorm := fun t ↦ ‖Z t‖
  have hα_pos : ∀ t, 0 < α t := fun t ↦ optMuonIAlpha_pos t ω
  have hα_le1 : ∀ t, α t ≤ 1 := fun t ↦ optMuonIAlpha_le_one t ω
  have hm_step : ∀ t ∈ Icc 1 T,
      mNorm t ^ 2 ≤ ((α t)⁻¹ - 1) * (mNorm (t - 1) ^ 2 - mNorm t ^ 2) + zNorm t ^ 2 := by
    intro t ht; have hαt : 0 < α t := hα_pos t
    have hM_decomp : M t = (1 - α t) • M (t - 1) + α t • Z t := by
      change optMuonIM sgrad orth θ X₁ ξ t ω =
        (1 - α t) • M (t - 1) + α t • (((1 - α t) / α t) • (G t - G' t) + G t)
      rw [optMuonIM_eq sgrad orth θ X₁ ξ (Finset.mem_Icc.mp ht).1 ω, smul_add, smul_smul,
        mul_div_cancel₀ _ hαt.ne']; simp only [α, M, G, G', smul_sub, sub_smul, one_smul]; abel
    have hconv : mNorm t ^ 2 ≤ (1 - α t) * mNorm (t - 1) ^ 2 + α t * zNorm t ^ 2 := by
      dsimp only [mNorm, zNorm]; rw [hM_decomp]; exact norm_convex_comb_sq_le hαt.le (hα_le1 t) _ _
    have hmul : α t * (((α t)⁻¹ - 1) * (mNorm (t - 1) ^ 2 - mNorm t ^ 2) + zNorm t ^ 2 -
        mNorm t ^ 2) = (1 - α t) * mNorm (t - 1) ^ 2 + α t * zNorm t ^ 2 - mNorm t ^ 2 := by
      field_simp [hαt.ne']; ring
    linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ α t * (((α t)⁻¹ - 1) *
      (mNorm (t - 1) ^ 2 - mNorm t ^ 2) + zNorm t ^ 2 - mNorm t ^ 2)) hαt]
  have hsum_m_le_z : ∑ t ∈ Icc 1 T, mNorm t ^ 2 ≤ 3 * ∑ t ∈ Icc 1 T, zNorm t ^ 2 := by
    let β := fun t ↦ (α t)⁻¹ - 1
    have h1 : ∑ t ∈ Icc 1 T, mNorm t ^ 2 ≤
        ∑ t ∈ Icc 1 T, β t * (mNorm (t - 1) ^ 2 - mNorm t ^ 2) + ∑ t ∈ Icc 1 T, zNorm t ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hm_step
    have hsbp := sum_Icc_mul_sub_sq_eq β mNorm T; have hm0 : mNorm 0 = 0 := by simp [mNorm, M]
    have hβT1 : 0 ≤ β (T + 1) := by
      dsimp only [β]; linarith [(one_le_inv₀ (hα_pos (T + 1))).mpr (hα_le1 (T + 1))]
    have hsum_diff : ∑ t ∈ Icc 1 T, (β (t + 1) - β t) * mNorm t ^ 2 ≤
        (2 / 3 : ℝ) * ∑ t ∈ Icc 1 T, mNorm t ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp ht).1
      have hβ_diff : β (j + 1 + 1) - β (j + 1) =
          (rho gNorm (2 / 3) (j + 1))⁻¹ - (rho gNorm (2 / 3) j)⁻¹ := by
        dsimp only [β, α]; rw [optMuonIAlpha_eq_rho, optMuonIAlpha_eq_rho]
        simp only [Nat.add_sub_cancel]; ring
      exact mul_le_mul_of_nonneg_right (hβ_diff ▸ inv_rho_sub_inv_rho_le gNorm (q := 2 / 3)
        (t := j + 1) (by norm_num) (by norm_num) (by omega)) (sq_nonneg _)
    rw [hm0] at hsbp; linarith [mul_nonneg hβT1 (sq_nonneg (mNorm T))]
  let δ : ℝ := (n : ℝ) * L ^ 2 * θ ^ 2; have hδ0 : 0 ≤ δ := by positivity
  have hsum_z_le : ∑ t ∈ Icc 1 T, zNorm t ^ 2 ≤
      2 * ∑ t ∈ Icc 1 T, gNorm t ^ 2 + 6 * δ * ∑ t ∈ Icc 1 T, γ t ^ 2 * mNorm t ^ 2 / α t ^ 2 := by
    have hz_term : ∀ t ∈ Icc 1 T,
        zNorm t ^ 2 ≤ 2 * gNorm t ^ 2 + 2 * L ^ 2 * ((α t ^ 2)⁻¹ * ‖X t - X (t - 1)‖ ^ 2) := by
      intro t ht; have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1; have hαt : 0 < α t := hα_pos t
      have hq_le : (1 - α t) / α t ≤ (α t)⁻¹ := by
        rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hαt.le
      have hlip_G : ‖G t - G' t‖ ≤ L * ‖X t - X (t - 1)‖ := by
        dsimp only [G, G', X]; rw [optMuonIG_eq sgrad orth θ X₁ ξ ht1 ω,
          optMuonIGPrev_eq sgrad orth θ X₁ ξ ht1 ω]; exact hsgrad_lip (ξ t ω) _ _
      have hsmul_le : ‖((1 - α t) / α t) • (G t - G' t)‖ ≤ (α t)⁻¹ * (L * ‖X t - X (t - 1)‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hα_le1 t))
          hαt.le)]; exact mul_le_mul hq_le hlip_G (norm_nonneg _) (inv_nonneg.mpr hαt.le)
      have hsmul_sq := (pow_le_pow_left₀ (norm_nonneg _) hsmul_le 2).trans_eq
        (show ((α t)⁻¹ * (L * ‖X t - X (t - 1)‖)) ^ 2 =
          L ^ 2 * ((α t ^ 2)⁻¹ * ‖X t - X (t - 1)‖ ^ 2) by rw [mul_pow, mul_pow, inv_pow]; ring)
      have hadd := norm_add_sq_le_two_mul_add (((1 - α t) / α t) • (G t - G' t)) (G t)
      dsimp only [zNorm, Z, gNorm]; linarith
    have hsum1 : ∑ t ∈ Icc 1 T, zNorm t ^ 2 ≤ 2 * ∑ t ∈ Icc 1 T, gNorm t ^ 2 +
        2 * L ^ 2 * ∑ t ∈ Icc 1 T, (α t ^ 2)⁻¹ * ‖X t - X (t - 1)‖ ^ 2 := by
      simpa only [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum hz_term
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hT
    have hshift : ∑ t ∈ Icc 1 T, (α t ^ 2)⁻¹ * ‖X t - X (t - 1)‖ ^ 2 =
        ∑ s ∈ Icc 1 k, (α (s + 1) ^ 2)⁻¹ * ‖X (s + 1) - X s‖ ^ 2 :=
      hk ▸ sum_Icc_div_alpha_sq_sub_X_sq_eq sgrad orth θ X₁ ξ ω k
    have hsub_sum : ∑ s ∈ Icc 1 k, (α (s + 1) ^ 2)⁻¹ * ‖X (s + 1) - X s‖ ^ 2 ≤
        3 * (n : ℝ) * θ ^ 2 * ∑ t ∈ Icc 1 T, γ t ^ 2 * mNorm t ^ 2 / α t ^ 2 := by
      have hstep_s : ∀ s ∈ Icc 1 k, (α (s + 1) ^ 2)⁻¹ * ‖X (s + 1) - X s‖ ^ 2 ≤
          3 * (n : ℝ) * θ ^ 2 * (γ s ^ 2 * mNorm s ^ 2 / α s ^ 2) := by
        intro s _
        have hratio : α s / α (s + 1) ≤ 5 / 3 := by
          simpa only [Nat.add_sub_cancel] using
            optMuonIAlpha_prev_div_le_five_thirds sgrad orth θ X₁ ξ (by omega : 1 ≤ s + 1) ω
        have hratio_sq := (pow_le_pow_left₀ (div_nonneg (hα_pos s).le (hα_pos (s + 1)).le)
          hratio 2).trans (by norm_num : (5 / 3 : ℝ) ^ 2 ≤ 3)
        have hinv_sq : (α (s + 1) ^ 2)⁻¹ ≤ 3 * (α s ^ 2)⁻¹ := by
          have heq : (α (s + 1) ^ 2)⁻¹ = (α s / α (s + 1)) ^ 2 * (α s ^ 2)⁻¹ := by
            field_simp [(hα_pos s).ne', (hα_pos (s + 1)).ne']
          exact heq ▸ mul_le_mul_of_nonneg_right hratio_sq (by positivity)
        rw [optMuonIX_succ_sub_norm_sq horth θ X₁ ξ s ω]
        exact (mul_le_mul_of_nonneg_right hinv_sq (by positivity)).trans_eq (by ring)
      exact (by rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep_s : _ ≤
          3 * (n : ℝ) * θ ^ 2 * ∑ s ∈ Icc 1 k, γ s ^ 2 * mNorm s ^ 2 / α s ^ 2).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right (by omega : k ≤ T)) fun _ _ _ ↦ by positivity) (by positivity))
    rw [hshift] at hsum1
    have hmul_L := mul_le_mul_of_nonneg_left hsub_sum (show 0 ≤ 2 * L ^ 2 by positivity)
    dsimp only [δ]; linarith
  let GSum : ℝ := ∑ t ∈ Icc 1 T, gNorm t ^ 2; let GPlus : ℝ := 1 + GSum
  let MSum : ℝ := ∑ t ∈ Icc 1 T, mNorm t ^ 2; let varpi : ℝ := (1 + hG ^ 2) ^ (2 / 3 : ℝ)
  have hGSum_eq : GSum = runningSumSq gNorm T := (runningSumSq_def gNorm T).symm
  have hGSum0 : 0 ≤ GSum := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hGPlus_pos : 0 < GPlus := by linarith
  have hMSum0 : 0 ≤ MSum := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_gamma_le : ∑ t ∈ Icc 1 T, γ t ^ 2 * mNorm t ^ 2 / α t ^ 2 ≤
      varpi ^ (3 / 2 : ℝ) * GPlus * Real.log (1 + MSum * GPlus ^ (1 / 3 : ℝ)) := by
    let b : ℕ → ℝ := fun i ↦ (Real.sqrt (α i))⁻¹ * mNorm i ^ 2
    have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by dsimp only [b]; positivity
    have hterm_le : ∀ t ∈ Icc 1 T, γ t ^ 2 * mNorm t ^ 2 / α t ^ 2 ≤
        varpi ^ (3 / 2 : ℝ) / α T ^ (3 / 2 : ℝ) * (b t / (1 + ∑ i ∈ Icc 1 t, b i)) := by
      intro t ht; rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
      have hγ_eq := optMuonIGamma_eq sgrad orth θ X₁ ξ ht1 ω
      set D_t := 1 + ∑ j ∈ Icc 1 t, b j; have hDt_ge1 : 1 ≤ D_t := optMuonICumDenom_ge_one t ω
      have hγ_sq : γ t ^ 2 ≤ D_t⁻¹ := by
        have hnn : 0 ≤ γ t := by
          dsimp only [γ]; rw [hγ_eq]; exact le_min (Real.sqrt_nonneg _)
            (Real.rpow_nonneg (by linarith) _)
        have hub : γ t ≤ D_t ^ (-(1 / 2 : ℝ)) := by
          dsimp only [γ]; rw [hγ_eq]; exact min_le_right _ _
        have hrpow : (D_t ^ (-(1 / 2 : ℝ))) ^ 2 = D_t⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          exact Real.rpow_neg_one D_t
        exact hrpow ▸ pow_le_pow_left₀ hnn hub 2
      have hα_split : α t ^ 2 = α t ^ (3 / 2 : ℝ) * Real.sqrt (α t) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hα_pos t)]; norm_num
      have hα_pow_le : (α t ^ (3 / 2 : ℝ))⁻¹ ≤ varpi ^ (3 / 2 : ℝ) / α T ^ (3 / 2 : ℝ) := by
        have hr := Real.rpow_le_rpow (div_nonneg (hα_pos T).le (hα_pos t).le)
          (optMuonIAlpha_div_le_varpi hG_bdd htT le_rfl) (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [Real.div_rpow (hα_pos T).le (hα_pos t).le] at hr
        have hαT_pos := Real.rpow_pos_of_pos (hα_pos T) (3 / 2 : ℝ)
        have hαt_pos := Real.rpow_pos_of_pos (hα_pos t) (3 / 2 : ℝ)
        rw [inv_eq_one_div, div_le_div_iff₀ hαt_pos hαT_pos, one_mul]
        exact (div_le_iff₀ hαt_pos).mp hr
      calc γ t ^ 2 * mNorm t ^ 2 / α t ^ 2
          ≤ D_t⁻¹ * mNorm t ^ 2 / α t ^ 2 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hγ_sq (sq_nonneg _)) (sq_nonneg _)
        _ = (α t ^ (3 / 2 : ℝ))⁻¹ * (b t / D_t) := by
            rw [hα_split]; dsimp only [b]; field_simp [(Real.sqrt_pos.mpr (hα_pos t)).ne',
              (Real.rpow_pos_of_pos (hα_pos t) _).ne', (by linarith : D_t ≠ 0)]
        _ ≤ varpi ^ (3 / 2 : ℝ) / α T ^ (3 / 2 : ℝ) * (b t / D_t) :=
            mul_le_mul_of_nonneg_right hα_pow_le (div_nonneg (hb0 t) (by linarith))
    have hlog_step : ∑ t ∈ Icc 1 T, γ t ^ 2 * mNorm t ^ 2 / α t ^ 2 ≤
        varpi ^ (3 / 2 : ℝ) / α T ^ (3 / 2 : ℝ) * Real.log (1 + ∑ t ∈ Icc 1 T, b t) := by
      calc ∑ t ∈ Icc 1 T, γ t ^ 2 * mNorm t ^ 2 / α t ^ 2
          ≤ varpi ^ (3 / 2 : ℝ) / α T ^ (3 / 2 : ℝ) *
              ∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Icc_div_one_add_le_log hb0 T)
            (div_nonneg (by positivity) (Real.rpow_pos_of_pos (hα_pos T) _).le)
    have hinv_α_rpow : ∀ t, t ≤ T → (α t)⁻¹ ≤ GPlus ^ (2 / 3 : ℝ) := fun t htT ↦ by
      dsimp only [α]; rw [optMuonIAlpha_eq_rho]
      exact (inv_rho_le_rpow_one_add_runningSumSq gNorm (q := 2 / 3) (by norm_num) (t - 1)).trans
        (Real.rpow_le_rpow (by linarith [runningSumSq_nonneg gNorm (t - 1)])
          (by dsimp only [GPlus]; rw [hGSum_eq]
              linarith [runningSumSq_mono gNorm (by omega : t - 1 ≤ T)]) (by norm_num))
    have hinv_αT_32 : (α T ^ (3 / 2 : ℝ))⁻¹ ≤ GPlus := by
      have h1 := Real.rpow_le_rpow (inv_nonneg.mpr (hα_pos T).le) (hinv_α_rpow T le_rfl)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.inv_rpow (hα_pos T).le, ← Real.rpow_mul hGPlus_pos.le] at h1
      norm_num at h1; exact h1
    have hb_sum_le : ∑ t ∈ Icc 1 T, b t ≤ MSum * GPlus ^ (1 / 3 : ℝ) := by
      rw [show MSum * GPlus ^ (1 / 3 : ℝ) = ∑ t ∈ Icc 1 T, mNorm t ^ 2 * GPlus ^ (1 / 3 : ℝ) from
        Finset.sum_mul _ _ _]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have h1 := Real.rpow_le_rpow (inv_nonneg.mpr (hα_pos t).le)
        (hinv_α_rpow t (Finset.mem_Icc.mp ht).2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.inv_rpow (hα_pos t).le, ← Real.sqrt_eq_rpow, ← Real.rpow_mul hGPlus_pos.le] at h1
      norm_num at h1; exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hsum_b_nn : 0 ≤ ∑ t ∈ Icc 1 T, b t := Finset.sum_nonneg fun t _ ↦ hb0 t
    exact hlog_step.trans (mul_le_mul
      (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_αT_32 (by positivity))
      (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) (by positivity))
  have hMSum_rec : MSum ≤ 6 * GSum +
      18 * δ * varpi ^ (3 / 2 : ℝ) * GPlus * Real.log (1 + MSum * GPlus ^ (1 / 3 : ℝ)) := by
    have hcomb := hsum_z_le.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hsum_gamma_le (show 0 ≤ 6 * δ by positivity)))
    dsimp only [MSum] at hsum_m_le_z ⊢; linarith
  by_cases hbranch :
      18 * δ * varpi ^ (3 / 2 : ℝ) * GPlus * Real.log (1 + MSum * GPlus ^ (1 / 3 : ℝ)) ≤ 6 * GSum
  · have hlogT_ge1 : 1 ≤ Real.log (Real.exp 1 + (T : ℝ)) := by
      have h1 := Real.log_le_log (Real.exp_pos 1)
        (show Real.exp 1 ≤ Real.exp 1 + (T : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) T])
      rwa [Real.log_exp] at h1
    have hκ_ge24 : 24 ≤ optMuonIKappa n L θ hG := by
      rw [optMuonIKappa_apply]; exact (by norm_num : (24 : ℝ) ≤ 2 * 12).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
    exact (show MSum ≤ 12 * GPlus by dsimp only [GPlus]; linarith).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hGPlus_pos.le)
  · push Not at hbranch
    by_cases hδ_zero : δ = 0
    · simp only [hδ_zero, mul_zero, zero_mul] at hbranch; linarith
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
    set c : ℝ := 36 * δ * varpi ^ (3 / 2 : ℝ) * GPlus; have hc_pos : 0 < c := by positivity
    set a : ℝ := c * GPlus ^ (1 / 3 : ℝ)
    have hy_ub := le_two_mul_log_exp_add_of_le_log (a := a) (y := MSum / c)
      (by positivity) (div_nonneg hMSum0 hc_pos.le)
      (by rw [show a * (MSum / c) = MSum * GPlus ^ (1 / 3 : ℝ) by
            dsimp only [a]; field_simp [hc_pos.ne'], div_le_iff₀ hc_pos]; linarith)
    have ha_eq : a = 36 * (δ * varpi ^ (3 / 2 : ℝ)) * GPlus ^ (4 / 3 : ℝ) := by
      have hp : GPlus * GPlus ^ (1 / 3 : ℝ) = GPlus ^ (4 / 3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one GPlus]; rw [← Real.rpow_add hGPlus_pos]; norm_num
      exact (show a = 36 * (δ * varpi ^ (3 / 2 : ℝ)) * (GPlus * GPlus ^ (1 / 3 : ℝ)) by
        dsimp only [a, c]; ring).trans (by rw [hp])
    have hM72 : MSum ≤ 72 * (δ * varpi ^ (3 / 2 : ℝ)) *
        Real.log (Real.exp 1 + 36 * (δ * varpi ^ (3 / 2 : ℝ)) * GPlus ^ (4 / 3 : ℝ)) * GPlus := by
      have hm := mul_le_mul_of_nonneg_left hy_ub hc_pos.le
      rw [mul_div_cancel₀ MSum hc_pos.ne', ha_eq] at hm; exact hm.trans_eq (by dsimp only [c]; ring)
    set lam : ℝ := 1 + hG ^ 2
    have hGPlus_le : GPlus ≤ lam * (T : ℝ) := by
      have hGSum_le : GSum ≤ (T : ℝ) * hG ^ 2 := hGSum_eq ▸ runningSumSq_le_mul fun i hi1 hiT ↦
        pow_le_pow_left₀ (norm_nonneg _) (hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, hiT⟩)) 2
      have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      dsimp only [GPlus, lam]; nlinarith
    have hlog_GPlus := Real.log_le_log (by positivity) (add_le_add (le_refl (Real.exp 1))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hGPlus_pos.le hGPlus_le (by norm_num :
        (0 : ℝ) ≤ 4 / 3)) (show 0 ≤ 36 * (δ * varpi ^ (3 / 2 : ℝ)) by positivity)))
    have hscalar := mul_log_exp_add_rpow_four_thirds_le
      (d := δ * varpi ^ (3 / 2 : ℝ)) (lam := lam) (T := T)
      (by positivity) (by dsimp only [lam]; nlinarith [sq_nonneg hG]) hT
    have hκ_match : 2 * max 12 (96 * (δ * varpi ^ (3 / 2 : ℝ)) *
        Real.log (Real.exp 1 + 36 * (δ * varpi ^ (3 / 2 : ℝ)) * lam)) = optMuonIKappa n L θ hG := by
      rw [optMuonIKappa_apply]; dsimp only [δ, varpi, lam]; ring_nf
    rw [hκ_match] at hscalar
    exact hM72.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hlog_GPlus
      (show 0 ≤ 72 * (δ * varpi ^ (3 / 2 : ℝ)) by positivity)).trans hscalar) hGPlus_pos.le)

/-- Almost-sure logarithmic momentum-energy bound for OptMuon-I: for $T \ge 1$,
$\sum_{t=1}^T \|M_t\|_F^2 \le \kappa \ln(e + T) (1 + \sum_{t=1}^T \|G_t\|_F^2)$ a.s. -/
theorem optMuonI_sum_norm_M_sq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {m n T : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ}
    (hT : 1 ≤ T) (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ)
    (horth : IsPolarOrth orth) :
    ∀ᵐ ω ∂μ, ∑ t ∈ Icc 1 T, ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      optMuonIKappa n L θ hG * Real.log (Real.exp 1 + (T : ℝ)) *
        (1 + ∑ t ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ t ω‖ ^ 2) := by
  filter_upwards [(Icc 1 T).eventually_all.mpr fun i hi ↦
    hIID.ae_forall_norm_sgrad_le hBG (Finset.mem_Icc.mp hi).1] with ω hω
  refine optMuonI_sum_norm_M_sq_le_pathwise hT hsmooth horth fun i hi ↦ ?_
  rw [optMuonIG_eq sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hi).1 ω]; exact hω i hi _

/-! ### 5. STORM Tracking-Error Recursion -/

/-- Pointwise STORM tracking-error recursion $\|S_t\|_F^2 \le (1 - \alpha_t) \|S_{t-1}\|_F^2 + B_t$
for OptMuon-I ($t \ge 1$). -/
theorem optMuonI_tracking_recursion_pointwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {t : ℕ} (ht : 1 ≤ t)
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hlip : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth) (ω : Ω) :
    ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
        optMuonIB gradf sgrad orth L θ X₁ ξ t ω := by
  rcases isIndividualSmooth_iff.mp hsmooth with ⟨-, -, hsgrad_lip⟩
  set α_t := optMuonIAlpha sgrad orth θ X₁ ξ t ω
  set S_prev := optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω
  set ε_t := optMuonIEps gradf sgrad orth θ X₁ ξ t ω
  set ε'_t := optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω
  set G_t := optMuonIG sgrad orth θ X₁ ξ t ω; set G'_t := optMuonIGPrev sgrad orth θ X₁ ξ t ω
  set X_t := optMuonIX sgrad orth θ X₁ ξ t ω; set X_prev := optMuonIX sgrad orth θ X₁ ξ (t - 1) ω
  set A_t := (1 - α_t) • S_prev; set R_t := ε_t - (1 - α_t) • ε'_t
  have hα0 : 0 < α_t := optMuonIAlpha_pos t ω; have hα1 : α_t ≤ 1 := optMuonIAlpha_le_one t ω
  have hS_decomp : optMuonIS gradf sgrad orth θ X₁ ξ t ω = A_t + R_t := by
    rw [optMuonIS_apply, optMuonIM_eq sgrad orth θ X₁ ξ ht ω]
    dsimp only [A_t, R_t, S_prev, ε_t, ε'_t, G_t, G'_t, X_t, X_prev]
    rw [optMuonIS_apply, optMuonIEps_apply, optMuonIEpsPrev_apply]; simp only [smul_sub]; abel
  have hR_split : R_t = α_t • ε_t + (1 - α_t) • ((G_t - G'_t) - (gradf X_t - gradf X_prev)) := by
    dsimp only [R_t, ε_t, ε'_t, G_t, G'_t, X_t, X_prev]
    rw [optMuonIEps_apply, optMuonIEpsPrev_apply]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hR_sq : ‖R_t‖ ^ 2 ≤ 2 * α_t ^ 2 * ‖ε_t‖ ^ 2 +
      8 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 := by
    let Δ := (G_t - G'_t) - (gradf X_t - gradf X_prev)
    have h1 : ‖R_t‖ ^ 2 ≤ 2 * ‖α_t • ε_t‖ ^ 2 + 2 * ‖(1 - α_t) • Δ‖ ^ 2 :=
      hR_split ▸ norm_add_sq_le_two_mul_add _ _
    have hterm1 : ‖α_t • ε_t‖ ^ 2 = α_t ^ 2 * ‖ε_t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hdiff_sq : ‖Δ‖ ^ 2 ≤ 2 * ‖G_t - G'_t‖ ^ 2 + 2 * ‖gradf X_t - gradf X_prev‖ ^ 2 := by
      simpa only [Δ, sub_eq_add_neg, norm_neg] using
        norm_add_sq_le_two_mul_add (G_t - G'_t) (-(gradf X_t - gradf X_prev))
    have hterm2 : 2 * ‖(1 - α_t) • Δ‖ ^ 2 ≤
        4 * ‖G_t - G'_t‖ ^ 2 + 4 * ‖gradf X_t - gradf X_prev‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith [mul_le_of_le_one_left (sq_nonneg ‖Δ‖) (by nlinarith : (1 - α_t) ^ 2 ≤ 1)]
    have hG_lip_sq : ‖G_t - G'_t‖ ^ 2 ≤ L ^ 2 * ‖X_t - X_prev‖ ^ 2 := by
      have hlipG : ‖G_t - G'_t‖ ≤ L * ‖X_t - X_prev‖ := by
        dsimp only [G_t, G'_t, X_t, X_prev]; rw [optMuonIG_eq sgrad orth θ X₁ ξ ht ω,
          optMuonIGPrev_eq sgrad orth θ X₁ ξ ht ω]; exact hsgrad_lip (ξ t ω) _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) hlipG 2).trans_eq (mul_pow _ _ 2)
    have hgrad_lip_sq : ‖gradf X_t - gradf X_prev‖ ^ 2 ≤ L ^ 2 * ‖X_t - X_prev‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hlip.lipschitz X_t X_prev) 2).trans_eq (mul_pow _ _ 2)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hX_diff_sq : ‖X_t - X_prev‖ ^ 2 = (n : ℝ) * θ ^ 2 *
        optMuonIGamma sgrad orth θ X₁ ξ k ω ^ 2 * ‖optMuonIM sgrad orth θ X₁ ξ k ω‖ ^ 2 := by
      dsimp only [X_t, X_prev]; simp only [Nat.add_sub_cancel]
      exact optMuonIX_succ_sub_norm_sq horth θ X₁ ξ k ω
    simp only [Nat.add_sub_cancel]
    rw [hterm1] at h1; rw [hX_diff_sq] at hG_lip_sq hgrad_lip_sq; linarith
  have hA_sq : ‖A_t‖ ^ 2 ≤ (1 - α_t) * ‖S_prev‖ ^ 2 := by
    dsimp only [A_t]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith : (1 - α_t) ^ 2 ≤ 1 - α_t) (sq_nonneg _)
  have hinner : 2 * ⟪A_t, R_t⟫_ℝ = 2 * (1 - α_t) * ⟪S_prev, R_t⟫_ℝ := by
    simp only [A_t, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS_decomp, norm_add_sq_real, optMuonIB_apply]
  dsimp only [α_t, S_prev, ε_t, ε'_t, R_t] at hA_sq hR_sq hinner ⊢; linarith

/-- Almost-sure STORM tracking-error recursion
$\|S_t\|_F^2 \le (1 - \alpha_t) \|S_{t-1}\|_F^2 + B_t$ for OptMuon-I ($t \ge 1$). -/
theorem optMuonI_tracking_recursion {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {t : ℕ} (ht : 1 ≤ t)
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hlip : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth) :
    ∀ᵐ ω ∂μ, ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
        optMuonIB gradf sgrad orth L θ X₁ ξ t ω :=
  Filter.Eventually.of_forall (optMuonI_tracking_recursion_pointwise ht hsmooth hlip horth)

/-! ### 6. One-Step Orthogonalized Descent Inequality -/

/-- Pointwise one-step descent inequality for OptMuon-I ($t \ge 1$, $\theta \ge 0$). -/
theorem optMuonI_one_step_descent_pointwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {t : ℕ} (ht : 1 ≤ t)
    (hθ : 0 ≤ θ) (hlip : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth) (ω : Ω) :
    f (optMuonIX sgrad orth θ X₁ ξ (t + 1) ω) - f (optMuonIX sgrad orth θ X₁ ξ t ω) +
        (θ / 2) * optMuonIGamma sgrad orth θ X₁ ξ t ω * ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      ((n : ℝ) * θ / 2) * optMuonIGamma sgrad orth θ X₁ ξ t ω *
          ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
        (L * (n : ℝ) * θ ^ 2 / 2) * optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 := by
  set X_t := optMuonIX sgrad orth θ X₁ ξ t ω; set X_next := optMuonIX sgrad orth θ X₁ ξ (t + 1) ω
  set M_t := optMuonIM sgrad orth θ X₁ ξ t ω; set γ_t := optMuonIGamma sgrad orth θ X₁ ξ t ω
  set S_t := optMuonIS gradf sgrad orth θ X₁ ξ t ω; set γ_tilde := θ * γ_t * ‖M_t‖
  have hγ_nn : 0 ≤ γ_t := by
    dsimp only [γ_t]; rw [optMuonIGamma_eq sgrad orth θ X₁ ξ ht ω]
    have hD := optMuonICumDenom_ge_one (sgrad := sgrad) (orth := orth) (θ := θ) (X₁ := X₁)
      (ξ := ξ) t ω
    exact le_min (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hθγ_nn : 0 ≤ θ * γ_t := mul_nonneg hθ hγ_nn
  have hγt_nn : 0 ≤ γ_tilde := mul_nonneg hθγ_nn (norm_nonneg _)
  have hdesc := hlip.apply_le_add_inner_add_div_norm_sq X_t X_next
  have hstep_sub : X_next - X_t = -(γ_tilde • orth M_t) := by
    dsimp only [X_next, X_t, γ_tilde, γ_t, M_t]; rw [optMuonIX_succ]; abel
  have hnorm_sq : ‖X_next - X_t‖ ^ 2 = (n : ℝ) * θ ^ 2 * γ_t ^ 2 * ‖M_t‖ ^ 2 :=
    optMuonIX_succ_sub_norm_sq horth θ X₁ ξ t ω
  have hgrad_decomp : gradf X_t = M_t - S_t := by
    dsimp only [S_t, M_t, X_t]; rw [optMuonIS_apply]; abel
  have hinner_split : ⟪gradf X_t, X_next - X_t⟫_ℝ =
      -γ_tilde * ⟪orth M_t, M_t⟫_ℝ + γ_tilde * ⟪orth M_t, S_t⟫_ℝ := by
    rw [hstep_sub, hgrad_decomp]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have halign : -γ_tilde * ⟪orth M_t, M_t⟫_ℝ ≤ -θ * γ_t * ‖M_t‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (horth.frobenius_le_real_inner M_t) hγt_nn
    dsimp only [γ_tilde] at h1 ⊢; nlinarith
  have hdual : γ_tilde * ⟪orth M_t, S_t⟫_ℝ ≤ θ * γ_t * (‖M_t‖ * Matrix.nuclearNorm S_t) := by
    have h2 := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (horth.abs_real_inner_le_nuclearNorm M_t S_t)) hγt_nn
    dsimp only [γ_tilde] at h2; linarith
  have hnuc_sq := nuclearNorm_sq_le_mul_frobenius_sq S_t
  have hlin_comb : -θ * γ_t * ‖M_t‖ ^ 2 + θ * γ_t * (‖M_t‖ * Matrix.nuclearNorm S_t) ≤
      -(θ / 2) * γ_t * ‖M_t‖ ^ 2 + ((n : ℝ) * θ / 2) * γ_t * ‖S_t‖ ^ 2 := by
    have hcomb : -‖M_t‖ ^ 2 + ‖M_t‖ * Matrix.nuclearNorm S_t ≤
        -(1 / 2 : ℝ) * ‖M_t‖ ^ 2 + (1 / 2 : ℝ) * ((n : ℝ) * ‖S_t‖ ^ 2) := by
      nlinarith [sq_nonneg (‖M_t‖ - Matrix.nuclearNorm S_t)]
    linarith [mul_le_mul_of_nonneg_left hcomb hθγ_nn]
  rw [hinner_split, hnorm_sq] at hdesc; linarith

/-- Almost-sure one-step descent inequality for OptMuon-I ($t \ge 1$, $\theta \ge 0$). -/
theorem optMuonI_one_step_descent {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ : ℝ} {X₁ : Matrix (Fin m) (Fin n) ℝ} {ξ : ℕ → Ω → Ξ} {t : ℕ} (ht : 1 ≤ t)
    (hθ : 0 ≤ θ) (hlip : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth) :
    ∀ᵐ ω ∂μ,
      f (optMuonIX sgrad orth θ X₁ ξ (t + 1) ω) - f (optMuonIX sgrad orth θ X₁ ξ t ω) +
          (θ / 2) * optMuonIGamma sgrad orth θ X₁ ξ t ω * ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
        ((n : ℝ) * θ / 2) * optMuonIGamma sgrad orth θ X₁ ξ t ω *
            ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
          (L * (n : ℝ) * θ ^ 2 / 2) * optMuonIGamma sgrad orth θ X₁ ξ t ω ^ 2 *
            ‖optMuonIM sgrad orth θ X₁ ξ t ω‖ ^ 2 :=
  Filter.Eventually.of_forall (optMuonI_one_step_descent_pointwise ht hθ hlip horth)

end Papers.arxiv_2606_08783
