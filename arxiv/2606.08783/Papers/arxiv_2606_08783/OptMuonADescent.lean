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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2606_08783.Defs
public import Papers.arxiv_2606_08783.PolarOrth
public import Papers.arxiv_2606_08783.Trajectories

/-!
# Descent and Momentum-Tracking Lemmas for OptMuon-A

Formalization of the preliminary trajectory bounds, cumulative scaled-momentum energy comparison,
recursive tracking-error bound, and one-step descent inequality for OptMuon-A (`q = 1 / 2`) under
average $L$-smoothness from Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for
Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1).

## Main declarations

* `Papers.arxiv_2606_08783.optMuonAB`: residual term $B_t$ in the OptMuon-A tracking-error
  recursion, together with `optMuonAB_def` and `optMuonAB_apply`.
* `Papers.arxiv_2606_08783.optMuonAAlpha_pos`, `Papers.arxiv_2606_08783.optMuonAAlpha_le_one`,
  `Papers.arxiv_2606_08783.optMuonAAlpha_prev_div_le`,
  `Papers.arxiv_2606_08783.optMuonAGammaBar_pos`,
  `Papers.arxiv_2606_08783.optMuonAGammaBar_le_alpha`: step-size schedule and consecutive ratio
  bounds for OptMuon-A.
* `Papers.arxiv_2606_08783.optMuonA_prelim_bounds_pathwise`,
  `Papers.arxiv_2606_08783.optMuonA_prelim_bounds`: deterministic pathwise and almost-sure
  trajectory bounds on $\alpha_T / \alpha_t$, $\bar{\gamma}_T / \bar{\gamma}_t$, $\|V_t\|_F$,
  $\|S_t\|_F$, and $\|\varepsilon_t\|_F$.
* `Papers.arxiv_2606_08783.optMuonA_sum_norm_V_sq_le_pathwise`,
  `Papers.arxiv_2606_08783.optMuonA_sum_norm_V_sq_le`: pathwise and almost-sure comparison
  $\sum_{t=1}^T \|V_t\|_F^2 \le 2(1 + \hat{G}) \sum_{t=1}^T \|G_t\|_F^2$.
* `Papers.arxiv_2606_08783.optMuonA_tracking_recursion_pathwise`,
  `Papers.arxiv_2606_08783.optMuonA_tracking_recursion`: pathwise and almost-sure tracking-error
  recursion $\|S_t\|_F^2 \le (1 - \alpha_t) \|S_{t-1}\|_F^2 + B_t$.
* `Papers.arxiv_2606_08783.optMuonA_one_step_descent_pointwise`,
  `Papers.arxiv_2606_08783.optMuonA_one_step_descent`: deterministic and almost-sure one-step
  descent inequality for OptMuon-A.

## Source correspondence

* `lemma:OptMuonA:Prel:Bound` (`main.tex:621-623`, proof at `main.tex:1175-1217`):
  `optMuonA_prelim_bounds_pathwise`, `optMuonA_prelim_bounds`, `optMuonAAlpha_prev_div_le`.
* `lemma:OptMuonA:sumV:byG` (`main.tex:626-628`, proof at `main.tex:1221-1273`):
  `optMuonA_sum_norm_V_sq_le_pathwise`, `optMuonA_sum_norm_V_sq_le`.
* `lemma:VR:bound:A` (`main.tex:631-641`, proof at `main.tex:1278-1330`):
  `optMuonAB`, `optMuonA_tracking_recursion_pathwise`, `optMuonA_tracking_recursion`.
* `lemma:suff:descent:A` (`main.tex:644-652`, proof at `main.tex:1332-1348`):
  `optMuonA_one_step_descent_pointwise`, `optMuonA_one_step_descent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Tracking-Recursion Residual Term and Basic Schedule Properties -/

/-- Residual term
$B_t := 2 \alpha_t^2 \|\varepsilon_t\|_F^2 +
  2 \alpha_t (1 - \alpha_t)(1 + \alpha_t) \langle S_{t-1}, \varepsilon_t \rangle_F +
  4 \varpi^5 |\alpha_{t-1} / \alpha_t - 1| +
  3 (n L^2 \theta^2) \gamma_{t-1}^2 \|M_{t-1}\|_F^2 / \alpha_{t-1}$
with $\varpi = \sqrt{1 + \hat{G}^2}$ in the OptMuon-A tracking-error recursion. -/
noncomputable def optMuonAB {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ hG : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  2 * optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 2 * ‖optMuonAEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
    2 * optMuonAAlpha sgrad orth θ X₁ ξ t ω * (1 - optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
      (1 + optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
      ⟪optMuonAS gradf sgrad orth θ X₁ ξ (t - 1) ω, optMuonAEps gradf sgrad orth θ X₁ ξ t ω⟫_ℝ +
    4 * Real.sqrt (1 + hG ^ 2) ^ 5 *
      |optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω - 1| +
    3 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
      (optMuonAGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonAM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 / optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω)

/-- Unapplied unfolding equation for `optMuonAB`. -/
theorem optMuonAB_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ hG : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonAB gradf sgrad orth L θ hG X₁ ξ = fun t ω ↦
      2 * optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 2 *
          ‖optMuonAEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
        2 * optMuonAAlpha sgrad orth θ X₁ ξ t ω * (1 - optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
          (1 + optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
          ⟪optMuonAS gradf sgrad orth θ X₁ ξ (t - 1) ω,
            optMuonAEps gradf sgrad orth θ X₁ ξ t ω⟫_ℝ +
        4 * Real.sqrt (1 + hG ^ 2) ^ 5 *
          |optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω - 1| +
        3 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
          (optMuonAGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
            ‖optMuonAM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
            optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω) := by rfl

/-- Evaluation of `optMuonAB` at step `t` and sample point `ω`. -/
@[simp, grind =]
theorem optMuonAB_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ hG : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω =
      2 * optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 2 *
          ‖optMuonAEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
        2 * optMuonAAlpha sgrad orth θ X₁ ξ t ω * (1 - optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
          (1 + optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
          ⟪optMuonAS gradf sgrad orth θ X₁ ξ (t - 1) ω,
            optMuonAEps gradf sgrad orth θ X₁ ξ t ω⟫_ℝ +
        4 * Real.sqrt (1 + hG ^ 2) ^ 5 *
          |optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω - 1| +
        3 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
          (optMuonAGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
            ‖optMuonAM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
            optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω) := by rfl

/-- Positivity of the OptMuon-A momentum coefficient $\alpha_t > 0$. -/
theorem optMuonAAlpha_pos {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    0 < optMuonAAlpha sgrad orth θ X₁ ξ t ω := by
  rw [optMuonAAlpha_eq_rho]; exact rho_pos _ _ _

/-- Upper bound $\alpha_t \le 1$ for the OptMuon-A momentum coefficient. -/
theorem optMuonAAlpha_le_one {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAAlpha sgrad orth θ X₁ ξ t ω ≤ 1 := by
  rw [optMuonAAlpha_eq_rho]; exact rho_le_one _ (by norm_num) _

private lemma matrix_inner_smul_left {m n : ℕ} (r : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private lemma matrix_inner_smul_right {m n : ℕ} (r : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, matrix_inner_smul_left, real_inner_comm]

/-- Consecutive ratio bound $\alpha_{t-1} / \alpha_t \le 3 / 2$ for all $t \ge 1$ in OptMuon-A. -/
theorem optMuonAAlpha_prev_div_le {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω ≤ 3 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  cases k with
  | zero => simp [optMuonAAlpha_zero, optMuonAAlpha_one]; norm_num
  | succ j =>
    rw [optMuonAAlpha_eq_rho, optMuonAAlpha_eq_rho]
    change rho _ (1 / 2) j / rho _ (1 / 2) (j + 1) ≤ 3 / 2
    set g : ℕ → ℝ := fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖
    have hinv : (rho g (1 / 2) (j + 1))⁻¹ - (rho g (1 / 2) j)⁻¹ ≤ 1 / 2 :=
      inv_rho_sub_inv_rho_le g (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
    have hr_pos := rho_pos g (1 / 2) j
    have hr_le : rho g (1 / 2) j ≤ 1 := rho_le_one g (by norm_num) j
    have hmul := mul_le_mul_of_nonneg_left hinv hr_pos.le
    have hsub : rho g (1 / 2) j * ((rho g (1 / 2) (j + 1))⁻¹ - (rho g (1 / 2) j)⁻¹) =
        rho g (1 / 2) j / rho g (1 / 2) (j + 1) - 1 := by
      rw [mul_sub, mul_inv_cancel₀ hr_pos.ne']; ring
    linarith

private lemma optMuonAGammaBar_eq_min {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonAGammaBar sgrad orth θ X₁ ξ t ω =
      min (optMuonAAlpha sgrad orth θ X₁ ξ t ω)
        ((1 + ∑ j ∈ Icc 1 t,
          optMuonAAlpha sgrad orth θ X₁ ξ j ω * ‖optMuonAM sgrad orth θ X₁ ξ j ω‖ ^ 2) ^
            (-(1 / 2 : ℝ))) := by
  rw [optMuonAGammaBar_apply, optMuonAGamma_eq sgrad orth θ X₁ ξ ht ω]
  have hα := optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω
  rw [sq, ← mul_min_of_nonneg _ _ hα.le, mul_div_cancel_left₀ _ hα.ne']

/-- Positivity of the scaled step-size factor $\bar{\gamma}_t > 0$ for $t \ge 1$ in OptMuon-A. -/
theorem optMuonAGammaBar_pos {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    0 < optMuonAGammaBar sgrad orth θ X₁ ξ t ω := by
  rw [optMuonAGammaBar_eq_min sgrad orth θ X₁ ξ ht ω]
  refine lt_min (optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω) (Real.rpow_pos_of_pos ?_ _)
  have hsum : 0 ≤ ∑ j ∈ Icc 1 t,
      optMuonAAlpha sgrad orth θ X₁ ξ j ω * ‖optMuonAM sgrad orth θ X₁ ξ j ω‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (optMuonAAlpha_pos _ _ _ _ _ j ω).le (sq_nonneg _)
  linarith

/-- Upper bound $\bar{\gamma}_t \le \alpha_t$ for $t \ge 1$ in OptMuon-A. -/
theorem optMuonAGammaBar_le_alpha {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonAGammaBar sgrad orth θ X₁ ξ t ω ≤ optMuonAAlpha sgrad orth θ X₁ ξ t ω := by
  rw [optMuonAGammaBar_eq_min sgrad orth θ X₁ ξ ht ω]; exact min_le_left _ _

/-! ### 2. Preliminary Trajectory Bounds -/

private lemma optMuonAAlpha_div_le_of_bdd {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ hG : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {k t T : ℕ}
    (hkt : k ≤ t) (htT : t ≤ T) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    optMuonAAlpha sgrad orth θ X₁ ξ t ω / optMuonAAlpha sgrad orth θ X₁ ξ k ω ≤
      Real.sqrt (1 + hG ^ 2) := by
  rw [optMuonAAlpha_eq_rho, optMuonAAlpha_eq_rho, Real.sqrt_eq_rpow]
  set g : ℕ → ℝ := fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖
  have h1 := rho_div_rho_le g (q := 1 / 2) (by norm_num) (Nat.sub_le_sub_right hkt 1)
  have hmax : runningMaxSq g (t - 1) ≤ hG ^ 2 :=
    runningMaxSq_le (sq_nonneg hG) fun i hi1 hit ↦
      pow_le_pow_left₀ (norm_nonneg _) (hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)) 2
  exact h1.trans (Real.rpow_le_rpow (by linarith [runningMaxSq_nonneg g (t - 1)])
    (by linarith) (by norm_num))

private lemma norm_optMuonAM_le_of_div_le {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) {B : ℝ} (hB : 0 ≤ B) :
    ∀ k : ℕ, (∀ i ∈ Icc 1 k,
        ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ / optMuonAAlpha sgrad orth θ X₁ ξ i ω ≤ B) →
      ‖optMuonAM sgrad orth θ X₁ ξ k ω‖ ≤ B
  | 0, _ => by simp [hB]
  | k + 1, hk => by
    have ih := norm_optMuonAM_le_of_div_le sgrad orth θ X₁ ξ ω hB k fun i hi ↦
      hk i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans k.le_succ⟩)
    have hα_pos := optMuonAAlpha_pos sgrad orth θ X₁ ξ (k + 1) ω
    have h1_nn : 0 ≤ 1 - optMuonAAlpha sgrad orth θ X₁ ξ (k + 1) ω :=
      sub_nonneg.mpr (optMuonAAlpha_le_one sgrad orth θ X₁ ξ (k + 1) ω)
    have hG_le : ‖optMuonAG sgrad orth θ X₁ ξ (k + 1) ω‖ ≤
        optMuonAAlpha sgrad orth θ X₁ ξ (k + 1) ω * B := by
      have hdiv := hk (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rwa [div_le_iff₀ hα_pos, mul_comm] at hdiv
    rw [optMuonAM_eq sgrad orth θ X₁ ξ (Nat.succ_le_succ (Nat.zero_le k)) ω]
    change ‖optMuonAG sgrad orth θ X₁ ξ (k + 1) ω +
      (1 - optMuonAAlpha sgrad orth θ X₁ ξ (k + 1) ω) • optMuonAM sgrad orth θ X₁ ξ k ω‖ ≤ B
    have hnorm := (norm_add_le (optMuonAG sgrad orth θ X₁ ξ (k + 1) ω)
      ((1 - optMuonAAlpha sgrad orth θ X₁ ξ (k + 1) ω) •
        optMuonAM sgrad orth θ X₁ ξ k ω)).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_nn])
    nlinarith [hnorm, hG_le, mul_le_mul_of_nonneg_left ih h1_nn]

private lemma ae_forall_Icc_norm_optMuonAG_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} {𝒟 : Measure Ξ} {m n : ℕ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (θ : ℝ) {hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) :
    ∀ T : ℕ, ∀ᵐ ω ∂μ, ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG
  | 0 => Filter.Eventually.of_forall (by simp)
  | k + 1 => by
    filter_upwards [ae_forall_Icc_norm_optMuonAG_le θ X₁ hBG hIID k,
      hIID.ae_forall_norm_sgrad_le hBG (Nat.succ_le_succ (Nat.zero_le k))] with ω hk hlast i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik1⟩
    rcases Nat.eq_or_lt_of_le hik1 with rfl | hlt
    · rw [optMuonAG_eq sgrad orth θ X₁ ξ hi1 ω]; exact hlast _
    · exact hk i (Finset.mem_Icc.mpr ⟨hi1, Nat.lt_succ_iff.mp hlt⟩)

/-- Deterministic pathwise trajectory bounds for OptMuon-A on `1..T` under pointwise gradient
bound `hG > 0`, controlling $\alpha_t / \alpha_k$, $\bar{\gamma}_T / \bar{\gamma}_t$, $\|V_t\|_F$,
$\|S_t\|_F$, and $\|\varepsilon_t\|_F$. -/
theorem optMuonA_prelim_bounds_pathwise {m n : ℕ} {Ξ Ω : Type*}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (hhG : 0 < hG)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG)
    (hgrad_bdd : ∀ X, ‖gradf X‖ ≤ hG) :
    (∀ k t, 1 ≤ k → k ≤ t → t ≤ T →
      optMuonAAlpha sgrad orth θ X₁ ξ t ω / optMuonAAlpha sgrad orth θ X₁ ξ k ω ≤
        Real.sqrt (1 + hG ^ 2)) ∧
    (∀ t ∈ Icc 1 T,
      optMuonAAlpha sgrad orth θ X₁ ξ T ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω ≤
        Real.sqrt (1 + hG ^ 2)) ∧
    (∀ t ∈ Icc 1 T,
      0 < optMuonAGammaBar sgrad orth θ X₁ ξ t ω ∧
      optMuonAGammaBar sgrad orth θ X₁ ξ t ω ≤ optMuonAAlpha sgrad orth θ X₁ ξ t ω ∧
      optMuonAGammaBar sgrad orth θ X₁ ξ T ω / optMuonAGammaBar sgrad orth θ X₁ ξ t ω ≤
        Real.sqrt (1 + hG ^ 2)) ∧
    (∀ t ≤ T,
      ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ Real.sqrt (1 + hG ^ 2) * hG ∧
      ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ Real.sqrt (1 + hG ^ 2) ^ 2) ∧
    (∀ t ≤ T, ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * Real.sqrt (1 + hG ^ 2) ^ 2) ∧
    (∀ t ∈ Icc 1 T, ‖optMuonAEps gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG) := by
  set ϖ := Real.sqrt (1 + hG ^ 2)
  have hϖ_ge_one : 1 ≤ ϖ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg hG])
  have hϖ_pos : 0 < ϖ := lt_of_lt_of_le zero_lt_one hϖ_ge_one
  have hhG_le_ϖ : hG ≤ ϖ := by rw [← Real.sqrt_sq hhG.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hV_bdd : ∀ t ≤ T,
      ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ ϖ * hG ∧
      ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ ϖ ^ 2 := fun t htT ↦ by
    set α_t := optMuonAAlpha sgrad orth θ X₁ ξ t ω
    have hα_pos : 0 < α_t := optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω
    have hM : ‖optMuonAM sgrad orth θ X₁ ξ t ω‖ ≤ ϖ * hG / α_t := by
      refine norm_optMuonAM_le_of_div_le sgrad orth θ X₁ ξ ω (by positivity) t fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
      have hGi := hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, hit.trans htT⟩)
      have hαi_pos := optMuonAAlpha_pos sgrad orth θ X₁ ξ i ω
      have hrat := (div_le_iff₀ hαi_pos).mp
        (optMuonAAlpha_div_le_of_bdd sgrad orth θ hG X₁ ξ hit htT ω hG_bdd)
      rw [div_le_div_iff₀ hαi_pos hα_pos]
      nlinarith [hGi, hrat, hα_pos.le, hhG.le]
    have hV1 : ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ ϖ * hG := by
      rw [optMuonAV_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      exact (mul_le_mul_of_nonneg_left hM hα_pos.le).trans_eq (mul_div_cancel₀ _ hα_pos.ne')
    exact ⟨hV1, hV1.trans ((mul_le_mul_of_nonneg_left hhG_le_ϖ hϖ_pos.le).trans_eq (sq ϖ).symm)⟩
  refine ⟨fun _ _ _ hkt htT ↦ optMuonAAlpha_div_le_of_bdd sgrad orth θ hG X₁ ξ hkt htT ω hG_bdd,
    fun t ht ↦ optMuonAAlpha_div_le_of_bdd sgrad orth θ hG X₁ ξ (Finset.mem_Icc.mp ht).2 le_rfl ω
      hG_bdd, fun t ht ↦ ?_, hV_bdd, fun t htT ↦ ?_, fun t ht ↦ ?_⟩
  · rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    have hγ_pos := optMuonAGammaBar_pos sgrad orth θ X₁ ξ ht1 ω
    refine ⟨hγ_pos, optMuonAGammaBar_le_alpha sgrad orth θ X₁ ξ ht1 ω, ?_⟩
    rw [div_le_iff₀ hγ_pos, optMuonAGammaBar_eq_min sgrad orth θ X₁ ξ (ht1.trans htT) ω,
      optMuonAGammaBar_eq_min sgrad orth θ X₁ ξ ht1 ω]
    let fsum : ℕ → ℝ := fun j ↦
      optMuonAAlpha sgrad orth θ X₁ ξ j ω * ‖optMuonAM sgrad orth θ X₁ ξ j ω‖ ^ 2
    change min _ ((1 + ∑ j ∈ Icc 1 T, fsum j) ^ (-(1 / 2 : ℝ))) ≤
      ϖ * min _ ((1 + ∑ j ∈ Icc 1 t, fsum j) ^ (-(1 / 2 : ℝ)))
    set C_t := 1 + ∑ j ∈ Icc 1 t, fsum j; set C_T := 1 + ∑ j ∈ Icc 1 T, fsum j
    have hf_nn : ∀ j, 0 ≤ fsum j := fun j ↦
      mul_nonneg (optMuonAAlpha_pos _ _ _ _ _ j ω).le (sq_nonneg _)
    have hCt_pos : 0 < C_t := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Icc 1 t) ↦ hf_nn j]
    have hCt_le_CT : C_t ≤ C_T := by
      have : ∑ j ∈ Icc 1 t, fsum j ≤ ∑ j ∈ Icc 1 T, fsum j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right htT) fun j _ _ ↦ hf_nn j
      linarith
    have hβ_anti : C_T ^ (-(1 / 2 : ℝ)) ≤ C_t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hCt_pos hCt_le_CT (by norm_num)
    have hα_rat := (div_le_iff₀ (optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω)).mp
      (optMuonAAlpha_div_le_of_bdd sgrad orth θ hG X₁ ξ htT le_rfl ω hG_bdd)
    rcases le_total (optMuonAAlpha sgrad orth θ X₁ ξ t ω) (C_t ^ (-(1 / 2 : ℝ))) with hmin | hmin
    · rw [min_eq_left hmin]; exact (min_le_left _ _).trans hα_rat
    · rw [min_eq_right hmin]
      exact ((min_le_right _ _).trans hβ_anti).trans
        (le_mul_of_one_le_left (Real.rpow_pos_of_pos hCt_pos _).le hϖ_ge_one)
  · rw [optMuonAS_apply]
    have hV2 := (hV_bdd t htT).2; have hgr := hgrad_bdd (optMuonAX sgrad orth θ X₁ ξ t ω)
    have hsq : ϖ ^ 2 = 1 + hG ^ 2 := Real.sq_sqrt (by positivity)
    exact (norm_sub_le _ _).trans (by nlinarith [sq_nonneg (hG - 1 / 2)])
  · rw [optMuonAEps_apply]
    exact (norm_sub_le _ _).trans
      (by linarith [hG_bdd t ht, hgrad_bdd (optMuonAX sgrad orth θ X₁ ξ t ω)])

/-- Almost-sure preliminary bounds for OptMuon-A on `1..T` under unbiased bounded-variance and
almost-surely bounded i.i.d. stochastic gradients. -/
theorem optMuonA_prelim_bounds {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 1 T,
      optMuonAAlpha sgrad orth θ X₁ ξ T ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω ≤
        Real.sqrt (1 + hG ^ 2) ∧
      optMuonAGammaBar sgrad orth θ X₁ ξ T ω / optMuonAGammaBar sgrad orth θ X₁ ξ t ω ≤
        Real.sqrt (1 + hG ^ 2) ∧
      ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ Real.sqrt (1 + hG ^ 2) ^ 2 ∧
      ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * Real.sqrt (1 + hG ^ 2) ^ 2 ∧
      ‖optMuonAEps gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG := by
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  filter_upwards [ae_forall_Icc_norm_optMuonAG_le θ X₁ hBG hIID T] with ω hG_bdd t ht
  have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_bdd hgrad_bdd
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  exact ⟨hpre.2.1 t ht, (hpre.2.2.1 t ht).2.2, (hpre.2.2.2.1 t htT).2,
    hpre.2.2.2.2.1 t htT, hpre.2.2.2.2.2 t ht⟩

/-! ### 3. Cumulative Scaled-Momentum Energy Bound -/

private lemma Icc_one_succ (k : ℕ) : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
  ext x; simp only [mem_Icc, mem_insert]; omega

private lemma optMuonAM_weighted_sum_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAM sgrad orth θ X₁ ξ t ω =
      ∑ i ∈ Icc 1 t,
        (∏ j ∈ Icc (i + 1) t, (1 - optMuonAAlpha sgrad orth θ X₁ ξ j ω)) •
          optMuonAG sgrad orth θ X₁ ξ i ω := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [optMuonAM_eq sgrad orth θ X₁ ξ (by omega : 1 ≤ k + 1) ω, Nat.add_sub_cancel,
      Icc_one_succ, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k),
      Finset.Icc_eq_empty (by omega : ¬ k + 1 + 1 ≤ k + 1), Finset.prod_empty, one_smul, ih,
      Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hprod : Icc (i + 1) (k + 1) = insert (k + 1) (Icc (i + 1) k) := by
      have := (Finset.mem_Icc.mp hi).2; ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hprod, Finset.prod_insert (by simp : k + 1 ∉ Icc (i + 1) k), smul_smul]

private lemma sum_Icc_mul_prod_one_sub_eq (α : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ Icc 1 t, α i * (∏ j ∈ Icc (i + 1) t, (1 - α j)) = 1 - ∏ j ∈ Icc 1 t, (1 - α j) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k),
      Finset.prod_insert (by simp : k + 1 ∉ Icc 1 k),
      Finset.Icc_eq_empty (by omega : ¬ k + 1 + 1 ≤ k + 1), Finset.prod_empty, mul_one]
    have htail : ∑ x ∈ Icc 1 k, α x * ∏ j ∈ Icc (x + 1) (k + 1), (1 - α j) =
        (1 - α (k + 1)) * ∑ x ∈ Icc 1 k, α x * ∏ j ∈ Icc (x + 1) k, (1 - α j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxk : Icc (x + 1) (k + 1) = insert (k + 1) (Icc (x + 1) k) := by
        have := (Finset.mem_Icc.mp hx).2; ext y; simp only [mem_Icc, mem_insert]; omega
      rw [hxk, Finset.prod_insert (by simp : k + 1 ∉ Icc (x + 1) k)]; ring
    rw [htail, ih]; ring

private lemma sum_Icc_succ_mul_prod_one_sub_eq (α : ℕ → ℝ) (i T : ℕ) :
    ∑ t ∈ Icc (i + 1) T, α t * (∏ j ∈ Icc (i + 1) (t - 1), (1 - α j)) =
      1 - ∏ j ∈ Icc (i + 1) T, (1 - α j) := by
  induction T with
  | zero => simp
  | succ k ih =>
    by_cases hik : i ≤ k
    · have hIcc : Icc (i + 1) (k + 1) = insert (k + 1) (Icc (i + 1) k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc (i + 1) k),
        Finset.prod_insert (by simp : k + 1 ∉ Icc (i + 1) k), Nat.add_sub_cancel, ih]; ring
    · rw [Finset.Icc_eq_empty (by omega : ¬ i + 1 ≤ k + 1), Finset.sum_empty, Finset.prod_empty,
        sub_self]

private lemma weighted_sum_sq_le {ι : Type*} (s : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i ^ 2) := by
  have hrew : ∑ i ∈ s, w i * x i = ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * x i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  rw [hrew]; refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans_eq ?_
  congr 1 <;> exact Finset.sum_congr rfl fun i hi ↦ by
    first | exact Real.sq_sqrt (hw i hi) | rw [mul_pow, Real.sq_sqrt (hw i hi)]

private lemma sum_Icc_triangular_swap (f : ℕ → ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, ∑ i ∈ Icc 1 t, f t i = ∑ i ∈ Icc 1 T, ∑ t ∈ Icc i T, f t i := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hlhs : ∑ t ∈ Icc 1 (k + 1), ∑ i ∈ Icc 1 t, f t i =
        f (k + 1) (k + 1) + (∑ i ∈ Icc 1 k, f (k + 1) i) + ∑ i ∈ Icc 1 k, ∑ t ∈ Icc i k, f t i := by
      conv_lhs => rw [Icc_one_succ]
      rw [Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), ih, Icc_one_succ,
        Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), add_assoc]
    have hrhs : ∑ i ∈ Icc 1 (k + 1), ∑ t ∈ Icc i (k + 1), f t i = f (k + 1) (k + 1) +
        ((∑ i ∈ Icc 1 k, f (k + 1) i) + ∑ i ∈ Icc 1 k, ∑ t ∈ Icc i k, f t i) := by
      conv_lhs => rw [Icc_one_succ]
      rw [Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), Finset.Icc_self, Finset.sum_singleton,
        ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hik : Icc i (k + 1) = insert (k + 1) (Icc i k) := by
        have := (Finset.mem_Icc.mp hi).2; ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hik, Finset.sum_insert (by simp : k + 1 ∉ Icc i k)]
    rw [hlhs, hrhs, add_assoc]

/-- Pathwise cumulative scaled-momentum energy bound
$\sum_{t=1}^T \|V_t\|_F^2 \le 2 (1 + \hat{G}) \sum_{t=1}^T \|G_t\|_F^2$ for OptMuon-A. -/
theorem optMuonA_sum_norm_V_sq_le_pathwise {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (hhG : 0 < hG)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    ∑ t ∈ Icc 1 T, ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      2 * (1 + hG) * ∑ t ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ t ω‖ ^ 2 := by
  set α : ℕ → ℝ := fun t ↦ optMuonAAlpha sgrad orth θ X₁ ξ t ω
  set G : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ optMuonAG sgrad orth θ X₁ ξ t ω
  let a : ℕ → ℕ → ℝ := fun t i ↦ α t * ∏ j ∈ Icc (i + 1) t, (1 - α j)
  have hα_pos : ∀ t, 0 < α t := fun t ↦ optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω
  have hα_le : ∀ t, α t ≤ 1 := fun t ↦ optMuonAAlpha_le_one sgrad orth θ X₁ ξ t ω
  have h1_sub_nn : ∀ j, 0 ≤ 1 - α j := fun j ↦ sub_nonneg.mpr (hα_le j)
  have ha_nn : ∀ t i, 0 ≤ a t i := fun t i ↦
    mul_nonneg (hα_pos t).le (Finset.prod_nonneg fun j _ ↦ h1_sub_nn j)
  have hsqrt_le : Real.sqrt (1 + hG ^ 2) ≤ 1 + hG := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + hG)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hrow : ∀ t ∈ Icc 1 T, ∑ i ∈ Icc 1 t, a t i ≤ 1 + hG := fun t ht ↦ by
    have hle_each : ∀ i ∈ Icc 1 t,
        a t i ≤ (1 + hG) * (α i * ∏ j ∈ Icc (i + 1) t, (1 - α j)) := fun i hi ↦ by
      have hrat := (optMuonAAlpha_div_le_of_bdd sgrad orth θ hG X₁ ξ (Finset.mem_Icc.mp hi).2
        (Finset.mem_Icc.mp ht).2 ω hG_bdd).trans hsqrt_le
      simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (hα_pos i)).mp hrat) (Finset.prod_nonneg fun j _ ↦ h1_sub_nn j)
    have hsum_le := (Finset.sum_le_sum hle_each).trans_eq
      (by rw [← Finset.mul_sum, sum_Icc_mul_prod_one_sub_eq])
    nlinarith [Finset.prod_nonneg fun j (_ : j ∈ Icc 1 t) ↦ h1_sub_nn j]
  have hcol : ∀ i ∈ Icc 1 T, ∑ t ∈ Icc i T, a t i ≤ 2 := fun i hi ↦ by
    have hiT : i ≤ T := (Finset.mem_Icc.mp hi).2
    have hIcc : Icc i T = insert i (Icc (i + 1) T) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : i ∉ Icc (i + 1) T)]
    have haii : a i i ≤ 1 := by
      dsimp only [a]; rw [Finset.Icc_eq_empty (by omega : ¬ i + 1 ≤ i), Finset.prod_empty, mul_one]
      exact hα_le i
    have htail_le : ∑ t ∈ Icc (i + 1) T, a t i ≤
        ∑ t ∈ Icc (i + 1) T, α t * ∏ j ∈ Icc (i + 1) (t - 1), (1 - α j) :=
      Finset.sum_le_sum fun t ht ↦ by
        have hit : i + 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hsplit : Icc (i + 1) t = insert t (Icc (i + 1) (t - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        dsimp only [a]; rw [hsplit, Finset.prod_insert (by simp; omega : t ∉ Icc (i + 1) (t - 1))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (Finset.prod_nonneg fun j _ ↦ h1_sub_nn j) (by linarith [hα_pos t])) (hα_pos t).le
    have htel := sum_Icc_succ_mul_prod_one_sub_eq α i T
    linarith [Finset.prod_nonneg fun j (_ : j ∈ Icc (i + 1) T) ↦ h1_sub_nn j]
  have hVt_sq : ∀ t ∈ Icc 1 T, ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      (1 + hG) * ∑ i ∈ Icc 1 t, a t i * ‖G i‖ ^ 2 := fun t ht ↦ by
    have hV_eq : optMuonAV sgrad orth θ X₁ ξ t ω = ∑ i ∈ Icc 1 t, a t i • G i := by
      rw [optMuonAV_apply, optMuonAM_weighted_sum_eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    have hnorm_le : ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ≤ ∑ i ∈ Icc 1 t, a t i * ‖G i‖ := by
      rw [hV_eq]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha_nn t i)]
    exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (weighted_sum_sq_le (Icc 1 t) fun i _ ↦ ha_nn t i)).trans (mul_le_mul_of_nonneg_right
        (hrow t ht) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn t i) (sq_nonneg _)))
  calc ∑ t ∈ Icc 1 T, ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2
      ≤ (1 + hG) * ∑ t ∈ Icc 1 T, ∑ i ∈ Icc 1 t, a t i * ‖G i‖ ^ 2 :=
        (Finset.sum_le_sum hVt_sq).trans_eq (Finset.mul_sum _ _ _).symm
    _ = (1 + hG) * ∑ i ∈ Icc 1 T, (∑ t ∈ Icc i T, a t i) * ‖G i‖ ^ 2 := by
        rw [sum_Icc_triangular_swap (fun t i ↦ a t i * ‖G i‖ ^ 2) T]
        exact congrArg ((1 + hG) * ·) (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm)
    _ ≤ (1 + hG) * ∑ i ∈ Icc 1 T, 2 * ‖G i‖ ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hcol i hi) (sq_nonneg _))
        (by linarith)
    _ = 2 * (1 + hG) * ∑ t ∈ Icc 1 T, ‖G t‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Almost-sure cumulative scaled-momentum energy bound
$\sum_{t=1}^T \|V_t\|_F^2 \le 2 (1 + \hat{G}) \sum_{t=1}^T \|G_t\|_F^2$ for OptMuon-A under
almost-surely bounded i.i.d. stochastic gradients. -/
theorem optMuonA_sum_norm_V_sq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {m n : ℕ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) {hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∀ᵐ ω ∂μ,
      ∑ t ∈ Icc 1 T, ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
        2 * (1 + hG) * ∑ t ∈ Icc 1 T, ‖optMuonAG sgrad orth θ X₁ ξ t ω‖ ^ 2 := by
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  filter_upwards [ae_forall_Icc_norm_optMuonAG_le θ X₁ hBG hIID T] with ω hG_bdd
  exact optMuonA_sum_norm_V_sq_le_pathwise sgrad orth θ hhG X₁ ξ T ω hG_bdd

/-! ### 4. Momentum Tracking-Error Recursion -/

/-- Pathwise tracking-error recursion $\|S_t\|_F^2 \le (1 - \alpha_t) \|S_{t-1}\|_F^2 + B_t$
for OptMuon-A under average $L$-smoothness, polar-factor orthogonalization, and bounded gradients
up to step $t \ge 1$. -/
theorem optMuonA_tracking_recursion_pathwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {L : ℝ} (θ : ℝ) {hG : ℝ} {t : ℕ} (ht : 1 ≤ t) (hhG : 0 < hG)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 t, ‖optMuonAG sgrad orth θ X₁ ξ i ω‖ ≤ hG)
    (hgrad_bdd : ∀ X, ‖gradf X‖ ≤ hG) :
    ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      (1 - optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
          ‖optMuonAS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
        optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω := by
  set α_t := optMuonAAlpha sgrad orth θ X₁ ξ t ω
  set α_prev := optMuonAAlpha sgrad orth θ X₁ ξ (t - 1) ω
  set γ_prev := optMuonAGamma sgrad orth θ X₁ ξ (t - 1) ω
  set M_prev := optMuonAM sgrad orth θ X₁ ξ (t - 1) ω
  set V_prev := optMuonAV sgrad orth θ X₁ ξ (t - 1) ω
  set X_t := optMuonAX sgrad orth θ X₁ ξ t ω; set X_prev := optMuonAX sgrad orth θ X₁ ξ (t - 1) ω
  set S_t := optMuonAS gradf sgrad orth θ X₁ ξ t ω
  set S_prev := optMuonAS gradf sgrad orth θ X₁ ξ (t - 1) ω
  set ε_t := optMuonAEps gradf sgrad orth θ X₁ ξ t ω; set ϖ := Real.sqrt (1 + hG ^ 2)
  set A_t := (1 - α_t) • S_prev + α_t • ε_t
  set J_t := ((1 - α_t) * (α_t - α_prev)) • M_prev
  set D_t := (1 - α_t) • (gradf X_prev - gradf X_t)
  have hα_pos : 0 < α_t := optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω
  have hα_le : α_t ≤ 1 := optMuonAAlpha_le_one sgrad orth θ X₁ ξ t ω
  have hαp_pos : 0 < α_prev := optMuonAAlpha_pos sgrad orth θ X₁ ξ (t - 1) ω
  have h1_sub_nn : 0 ≤ 1 - α_t := sub_nonneg.mpr hα_le
  have h1_sub_le : 1 - α_t ≤ 1 := by linarith
  have hdecomp : S_t = (A_t + D_t) + J_t := by
    ext i j; dsimp only [S_t, A_t, D_t, J_t, S_prev, ε_t, X_t, X_prev, α_t, α_prev, M_prev]
    rw [optMuonAS_apply, optMuonAS_apply, optMuonAV_apply, optMuonAV_apply, optMuonAEps_apply,
      optMuonAM_eq sgrad orth θ X₁ ξ ht ω]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hD_sq : ‖D_t‖ ^ 2 ≤ ((n : ℝ) * L ^ 2 * θ ^ 2) * (γ_prev ^ 2 * ‖M_prev‖ ^ 2) := by
    have h1 : ‖D_t‖ ≤ ‖gradf X_prev - gradf X_t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_sub_nn]
      exact mul_le_of_le_one_left (norm_nonneg _) h1_sub_le
    have hX_step : X_prev - X_t = (θ * γ_prev * ‖M_prev‖) • orth M_prev := by
      have hsucc := optMuonAX_succ sgrad orth θ X₁ ξ (t - 1) ω
      rw [Nat.sub_add_cancel ht] at hsucc; dsimp only [X_prev, X_t, γ_prev, M_prev]
      rw [hsucc, sub_sub_cancel]
    calc ‖D_t‖ ^ 2 ≤ (L * ‖X_prev - X_t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hsmooth.lipschitz X_prev X_t)) 2
      _ = ((n : ℝ) * L ^ 2 * θ ^ 2) * (γ_prev ^ 2 * ‖M_prev‖ ^ 2) := by
          rw [hX_step, mul_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            horth.frobenius_norm_sq_eq M_prev]; ring
  have hyoung : ‖A_t + D_t‖ ^ 2 ≤ (1 + α_t) * ‖A_t‖ ^ 2 + (2 / α_t) * ‖D_t‖ ^ 2 := by
    rw [norm_add_sq_real]
    have hcs := real_inner_le_norm A_t D_t
    have hcross : 2 * (‖A_t‖ * ‖D_t‖) ≤ α_t * ‖A_t‖ ^ 2 + α_t⁻¹ * ‖D_t‖ ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right
        (show 2 * α_t * (‖A_t‖ * ‖D_t‖) ≤ α_t ^ 2 * ‖A_t‖ ^ 2 + ‖D_t‖ ^ 2 by
          linarith [sq_nonneg (α_t * ‖A_t‖ - ‖D_t‖)]) hα_pos.le
      have heq : (2 * α_t * (‖A_t‖ * ‖D_t‖)) / α_t = 2 * (‖A_t‖ * ‖D_t‖) ∧
          (α_t ^ 2 * ‖A_t‖ ^ 2 + ‖D_t‖ ^ 2) / α_t = α_t * ‖A_t‖ ^ 2 + α_t⁻¹ * ‖D_t‖ ^ 2 := by
        constructor <;> field_simp [hα_pos.ne']
      linarith
    have hinv_le : 1 + α_t⁻¹ ≤ 2 / α_t := by
      rw [div_eq_mul_inv]; linarith [(one_le_inv₀ hα_pos).mpr hα_le]
    nlinarith [sq_nonneg ‖D_t‖]
  have hAt_expand : (1 + α_t) * ‖A_t‖ ^ 2 ≤
      (1 - α_t) * ‖S_prev‖ ^ 2 + 2 * α_t ^ 2 * ‖ε_t‖ ^ 2 +
        2 * α_t * (1 - α_t) * (1 + α_t) * ⟪S_prev, ε_t⟫_ℝ := by
    have hAt_sq : ‖A_t‖ ^ 2 = (1 - α_t) ^ 2 * ‖S_prev‖ ^ 2 +
        2 * ((1 - α_t) * α_t * ⟪S_prev, ε_t⟫_ℝ) + α_t ^ 2 * ‖ε_t‖ ^ 2 := by
      dsimp only [A_t]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        matrix_inner_smul_left, matrix_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    rw [hAt_sq]
    have hcoef1 : (1 + α_t) * (1 - α_t) ^ 2 ≤ 1 - α_t := by
      nlinarith [show (1 + α_t) * (1 - α_t) ≤ 1 by nlinarith]
    nlinarith [sq_nonneg ‖S_prev‖, sq_nonneg ‖ε_t‖, sq_nonneg α_t]
  have hDt_term : (2 / α_t) * ‖D_t‖ ^ 2 ≤
      3 * ((n : ℝ) * L ^ 2 * θ ^ 2) * (γ_prev ^ 2 * ‖M_prev‖ ^ 2 / α_prev) := by
    have h2_div : 2 / α_t ≤ 3 / α_prev := by
      rw [div_le_div_iff₀ hα_pos hαp_pos]
      linarith [(div_le_iff₀ hα_pos).mp (optMuonAAlpha_prev_div_le sgrad orth θ X₁ ξ ht ω)]
    exact (mul_le_mul h2_div hD_sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ t ω hG_bdd hgrad_bdd
  have hSt_le : ‖S_t‖ ≤ 2 * ϖ ^ 2 := hpre.2.2.2.2.1 t le_rfl
  have hVprev_le : ‖V_prev‖ ≤ ϖ ^ 2 := (hpre.2.2.2.1 (t - 1) (Nat.sub_le t 1)).2
  have hJt_term : 2 * ‖S_t‖ * ‖J_t‖ ≤ 4 * ϖ ^ 5 * |α_prev / α_t - 1| := by
    have hVprev_norm : ‖V_prev‖ = α_prev * ‖M_prev‖ := by
      dsimp only [V_prev]; rw [optMuonAV_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hαp_pos]
    have hJt_le : ‖J_t‖ ≤ |α_t - α_prev| / α_prev * ‖V_prev‖ := by
      dsimp only [J_t]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1_sub_nn, hVprev_norm,
        ← mul_assoc, div_mul_cancel₀ _ hαp_pos.ne']
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) h1_sub_le) (norm_nonneg _)
    have hrat_prev : α_t ≤ ϖ * α_prev := (div_le_iff₀ hαp_pos).mp
      (optMuonAAlpha_div_le_of_bdd sgrad orth θ hG X₁ ξ (Nat.sub_le t 1) le_rfl ω hG_bdd)
    have habs_ratio : |α_t - α_prev| / α_prev ≤ ϖ * |α_prev / α_t - 1| := by
      rw [show |α_prev / α_t - 1| = |α_t - α_prev| / α_t by
        rw [div_sub_one hα_pos.ne', abs_div, abs_sub_comm, abs_of_pos hα_pos], div_le_iff₀ hαp_pos]
      exact (mul_le_mul_of_nonneg_left hrat_prev (div_nonneg (abs_nonneg _) hα_pos.le)).trans'
        (div_mul_cancel₀ _ hα_pos.ne').ge |>.trans_eq (by ring)
    calc 2 * ‖S_t‖ * ‖J_t‖ ≤ 4 * ϖ ^ 2 * (|α_t - α_prev| / α_prev * ‖V_prev‖) := by
          have := mul_le_mul hSt_le hJt_le (norm_nonneg _) (by positivity)
          linarith
      _ ≤ 4 * ϖ ^ 2 * (|α_t - α_prev| / α_prev * ϖ ^ 2) := by gcongr
      _ ≤ 4 * ϖ ^ 4 * (ϖ * |α_prev / α_t - 1|) :=
          (mul_le_mul_of_nonneg_left habs_ratio (by positivity)).trans_eq' (by ring)
      _ = 4 * ϖ ^ 5 * |α_prev / α_t - 1| := by ring
  have hSt_sq_le : ‖S_t‖ ^ 2 ≤ ‖A_t + D_t‖ ^ 2 + 2 * ‖S_t‖ * ‖J_t‖ := by
    have hinner : ‖S_t‖ ^ 2 = ⟪S_t, A_t + D_t⟫_ℝ + ⟪S_t, J_t⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← hdecomp]
    nlinarith [real_inner_le_norm S_t (A_t + D_t), real_inner_le_norm S_t J_t,
      sq_nonneg (‖S_t‖ - ‖A_t + D_t‖)]
  rw [optMuonAB_apply]; linarith

/-- Almost-sure tracking-error recursion $\|S_t\|_F^2 \le (1 - \alpha_t) \|S_{t-1}\|_F^2 + B_t$
for OptMuon-A at step $t \ge 1$. -/
theorem optMuonA_tracking_recursion {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) {σ hG : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) :
    ∀ᵐ ω ∂μ,
      ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
        (1 - optMuonAAlpha sgrad orth θ X₁ ξ t ω) *
            ‖optMuonAS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 +
          optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω := by
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  filter_upwards [ae_forall_Icc_norm_optMuonAG_le θ X₁ hBG hIID t] with ω hG_bdd
  exact optMuonA_tracking_recursion_pathwise sgrad orth θ ht hhG hsmooth horth X₁ ξ ω
    hG_bdd hgrad_bdd

/-! ### 5. One-Step Descent Inequality -/

/-- Deterministic pointwise one-step descent inequality
$f(X_{t+1}) - f(X_t) + \frac{\theta}{2} \bar{\gamma}_t \|V_t\|_F^2 \le
  \frac{\theta n}{2} \bar{\gamma}_t \|S_t\|_F^2 +
  \frac{L n \theta^2}{2} \bar{\gamma}_t^2 \|V_t\|_F^2$
for OptMuon-A at step $t \ge 1$. -/
theorem optMuonA_one_step_descent_pointwise {m n : ℕ} {Ξ Ω : Type*}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {L θ : ℝ} {t : ℕ} (ht : 1 ≤ t) (hθ : 0 ≤ θ)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    f (optMuonAX sgrad orth θ X₁ ξ (t + 1) ω) - f (optMuonAX sgrad orth θ X₁ ξ t ω) +
        θ / 2 * optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
          ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
      θ * (n : ℝ) / 2 * optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
          ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
        L * (n : ℝ) * θ ^ 2 / 2 * optMuonAGammaBar sgrad orth θ X₁ ξ t ω ^ 2 *
          ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 := by
  set X_t := optMuonAX sgrad orth θ X₁ ξ t ω; set X_next := optMuonAX sgrad orth θ X₁ ξ (t + 1) ω
  set α_t := optMuonAAlpha sgrad orth θ X₁ ξ t ω; set γ_t := optMuonAGamma sgrad orth θ X₁ ξ t ω
  set γbar_t := optMuonAGammaBar sgrad orth θ X₁ ξ t ω; set M_t := optMuonAM sgrad orth θ X₁ ξ t ω
  set V_t := optMuonAV sgrad orth θ X₁ ξ t ω; set S_t := optMuonAS gradf sgrad orth θ X₁ ξ t ω
  have hα_pos : 0 < α_t := optMuonAAlpha_pos sgrad orth θ X₁ ξ t ω
  have hγbar_pos : 0 < γbar_t := optMuonAGammaBar_pos sgrad orth θ X₁ ξ ht ω
  have hVt_norm : ‖V_t‖ = α_t * ‖M_t‖ := by
    dsimp only [V_t]; rw [optMuonAV_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
  have hscale_eq : γ_t * ‖M_t‖ = γbar_t * ‖V_t‖ := by
    have hgb : γbar_t = γ_t / α_t := optMuonAGammaBar_apply sgrad orth θ X₁ ξ t ω
    rw [hgb, hVt_norm]; field_simp [hα_pos.ne']
  have hstep : X_next - X_t = -((θ * γbar_t * ‖V_t‖) • orth M_t) := by
    dsimp only [X_next, X_t]
    rw [optMuonAX_succ, sub_sub_cancel_left, mul_assoc, hscale_eq, ← mul_assoc]
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq X_t X_next
  have hnorm_step_sq : L / 2 * ‖X_next - X_t‖ ^ 2 =
      L * (n : ℝ) * θ ^ 2 / 2 * γbar_t ^ 2 * ‖V_t‖ ^ 2 := by
    rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      horth.frobenius_norm_sq_eq M_t]; ring
  have hgrad_decomp : gradf X_t = α_t • M_t - S_t := by
    dsimp only [S_t]; rw [optMuonAS_apply, optMuonAV_apply, sub_sub_cancel]
  have hinner_bound : ⟪gradf X_t, X_next - X_t⟫_ℝ ≤
      -(θ / 2 * γbar_t * ‖V_t‖ ^ 2) + θ * (n : ℝ) / 2 * γbar_t * ‖S_t‖ ^ 2 := by
    rw [hstep, hgrad_decomp, inner_neg_right, matrix_inner_smul_right, real_inner_comm (orth M_t),
      inner_sub_right, matrix_inner_smul_right]
    have halign : ‖V_t‖ ≤ α_t * ⟪orth M_t, M_t⟫_ℝ :=
      hVt_norm.symm ▸ mul_le_mul_of_nonneg_left (horth.frobenius_le_real_inner M_t) hα_pos.le
    have hdual : ⟪orth M_t, S_t⟫_ℝ ≤ Matrix.nuclearNorm S_t :=
      (le_abs_self _).trans (horth.abs_real_inner_le_nuclearNorm M_t S_t)
    have h1 : -((θ * γbar_t * ‖V_t‖) * (α_t * ⟪orth M_t, M_t⟫_ℝ - ⟪orth M_t, S_t⟫_ℝ)) ≤
        (θ * γbar_t * ‖V_t‖) * (-‖V_t‖ + Matrix.nuclearNorm S_t) :=
      (mul_le_mul_of_nonneg_left (by linarith : -(α_t * ⟪orth M_t, M_t⟫_ℝ - ⟪orth M_t, S_t⟫_ℝ) ≤
        -‖V_t‖ + Matrix.nuclearNorm S_t) (by positivity)).trans_eq' (by ring)
    have hyoung : ‖V_t‖ * Matrix.nuclearNorm S_t ≤
        (‖V_t‖ ^ 2 + Matrix.nuclearNorm S_t ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖V_t‖ - Matrix.nuclearNorm S_t)]
    have hnuc := nuclearNorm_sq_le_mul_frobenius_sq S_t
    have hθγ_nn : 0 ≤ θ * γbar_t := mul_nonneg hθ hγbar_pos.le
    nlinarith
  linarith

/-- Almost-sure one-step descent inequality for OptMuon-A at step $t \ge 1$. -/
theorem optMuonA_one_step_descent {Ω Ξ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {L θ : ℝ} {t : ℕ} (ht : 1 ≤ t) (hθ : 0 ≤ θ)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    ∀ᵐ ω ∂μ,
      f (optMuonAX sgrad orth θ X₁ ξ (t + 1) ω) - f (optMuonAX sgrad orth θ X₁ ξ t ω) +
          θ / 2 * optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
            ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 ≤
        θ * (n : ℝ) / 2 * optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
            ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 +
          L * (n : ℝ) * θ ^ 2 / 2 * optMuonAGammaBar sgrad orth θ X₁ ξ t ω ^ 2 *
            ‖optMuonAV sgrad orth θ X₁ ξ t ω‖ ^ 2 :=
  Filter.Eventually.of_forall fun ω ↦
    optMuonA_one_step_descent_pointwise sgrad orth ht hθ hsmooth horth X₁ ξ ω

end Papers.arxiv_2606_08783
