module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sacchit Kale, Piyushi Manupriya, Pierre
   Marion, Francis Bach, Anant Raj, "Exponential Convergence of (Stochastic) Gradient Descent
   for Separable Logistic Regression", arXiv:2602.18946 (v2), https://arxiv.org/abs/2602.18946v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18946.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Gradient Descent with Deterministic Increasing Step-Sizes

Formalization of Section 3.2, Appendix A.1, and Appendix B of `arXiv:2602.18946v2`: step-size
schedule `gdEta`, sum `gdSum`, monotone descent, adapted stable-phase
bound (`wuStablePhase`), recurrence bounds,
hitting times (`gdTau1`, `gdTau2`), and `gd_exponential_convergence`.

## Main declarations

* `gdEta`, `gdSum`, `gdIterate`: step-size schedule, sum `S_t`, and GD iterates.
* `log_gdStep_div_le`, `logisticLoss_gdStep_le`, `gd_antitoneOn_of_loss_le`, `wuStablePhase`:
  monotone descent and adapted stable-phase bound.
* `expGrowth_log_cube_ge`, `expGrowth_ge`, `expGrowth_log_cube_le`, `expGrowth_le`: growth bounds.
* `gdTau1`, `gdTau2`, `gdTau1_bounds`, `log_gdSum_zero_le_sqrt_expLoss`, `gdTau2_bounds`:
  hitting times, initial-regime guarantee, and brackets.
* `gd_loss_le_inv_eta`, `gd_loss_antitone`, `gd_exponential_convergence`: Theorem 3.3.

## Source correspondence (`main.tex`, `arXiv:2602.18946v2`)

* Eq. (6) (`main.tex:346-350`), Eq. (18) (`main.tex:863-869`): `gdIterate`, `gdEta`, `gdSum`.
* Eq. (9) (`main.tex:365-367`), Lemma 3.2 (`main.tex:372-377`), Lemma A.1 (`main.tex:877-896`),
  Lemma A.2 (`main.tex:960-976`):
  `log_gdStep_div_le`, `logisticLoss_gdStep_le`, `gd_antitoneOn_of_loss_le`, `wuStablePhase`,
  `expGrowth_log_cube_ge`, `expGrowth_ge`, `expGrowth_log_cube_le`, `expGrowth_le` (`C_3(s)` in
  Eq. (30) at `main.tex:973` is a typo for `C_2(s)`).
* Lemma A.3 (`main.tex:1041-1089`), Lemma A.4 (`main.tex:1139-1158`),
  Theorem 3.3 (`main.tex:381-397`): `gdSum_pre_tau1_rec`, `gdSum_pre_tau1_step`,
  `gdSum_pre_tau1_sandwich`, `gdTau1_bounds`, `gdSum_between_tau1_tau2`,
  `log_gdSum_zero_le_sqrt_expLoss`, `gdTau2_bounds`, `gd_loss_le_inv_eta`, `gd_loss_antitone`,
  `gd_exponential_convergence`.

## Formalization Notes

* Explicit domain guard `0 < n` makes explicit the paper's implicit `n \ge 1` dataset convention.
* Lemma A.3 (`main.tex:1041-1089`) omits `\ln(S_0) \le -\sqrt{2 F(w_0)}` (`\tau_1 \ge 1`): at
  `w_0 = 0`, `\gamma = 1`, `S_0 = (\ln 2)^{-1} > 1`, so `\tau_1 = 0` and the upper bounds fail; we
  assume `Real.log (gdSum x y w₀ γ 0) \le -Real.sqrt (2 * expLoss x y w₀)`.
* Lemma A.4 (`main.tex:1139-1158`) misstates `S_t = S_0 b^t` (`0 \le 1 \le \tau_2`) instead of
  `S_t = S_{\tau_1} b^{t - \tau_1}` (`\tau_1 \le t \le \tau_2`), and writes strict `<` instead of
  `\le` in the `\tau_2` upper bound (equality holds if `\ln(S_{\tau_2 - 1}) = \sqrt{2 F(w_0)}`),
  while under `IsSeparableMargin` the regime condition `\ln(S_0) \le \sqrt{2 F(w_0)}`
  (`\tau_2 \ge 1`) always holds (`log_gdSum_zero_le_sqrt_expLoss`).
* Appendix A.1 falsely asserts `\ln(S_0) < 0` at `w_0 = 0` (failing for `\gamma \ge \sqrt{\ln 2}`)
  and states Eq. (59) (`main.tex:1309-1310`) (both sides fail at `\gamma = 1`, `\tau_2 = 5`,
  LHS `> 5.19`, RHS `< 3.33`); `gd_exponential_convergence` avoids it and holds for all
  `\gamma \in (0, 1]`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_18946

/-! ### Step-Size Schedule, Cumulative Sum, and GD Iterate -/

/-- Scaled cumulative step-size `S_t = \gamma^2 \sum_{k=0}^t \eta_k` for deterministic GD. -/
@[nolint defsWithUnderscore]
def gdSum {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : ℕ → ℝ
  | 0 => γ ^ 2 * (Real.log 2 + ‖w₀‖)⁻¹
  | t + 1 => let s := gdSum x y w₀ γ t
      s + γ ^ 2 * (s / (2 * max (2 * expLoss x y w₀) (Real.log s ^ 2)))

/-- Deterministic increasing step-size schedule `\eta_t`. -/
@[nolint defsWithUnderscore]
def gdEta {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : ℕ → ℝ
  | 0 => (Real.log 2 + ‖w₀‖)⁻¹
  | t + 1 => gdSum x y w₀ γ t / (2 * max (2 * expLoss x y w₀) (Real.log (gdSum x y w₀ γ t) ^ 2))

/-- Gradient descent iterate sequence `w_{t+1} = w_t - \eta_t \nabla \mathcal{L}(w_t)`. -/
@[nolint defsWithUnderscore]
def gdIterate {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => let wt := gdIterate x y w₀ γ t; wt - gdEta x y w₀ γ t • lossGrad x y wt

/-- Initial GD step-size `\eta_0 = (\ln 2 + \|w_0\|)^{-1}`. -/
@[simp] theorem gdEta_zero {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    gdEta x y w₀ γ 0 = (Real.log 2 + ‖w₀‖)⁻¹ := by unfold gdEta; rfl

/-- Recursive formula for the GD step-size `\eta_{t+1}` in terms of `S_t`. -/
theorem gdEta_succ {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (t : ℕ) : gdEta x y w₀ γ (t + 1) =
    gdSum x y w₀ γ t / (2 * max (2 * expLoss x y w₀) (Real.log (gdSum x y w₀ γ t) ^ 2)) := by
  unfold gdEta; rfl

/-- Initial value `S_0 = \gamma^2 \eta_0` of the scaled cumulative step-size sum. -/
theorem gdSum_zero {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    gdSum x y w₀ γ 0 = γ ^ 2 * gdEta x y w₀ γ 0 := by unfold gdSum gdEta; rfl

/-- Additive recurrence `S_{t+1} = S_t + \gamma^2 \eta_{t+1}` for the cumulative sum. -/
theorem gdSum_succ {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (t : ℕ) :
    gdSum x y w₀ γ (t + 1) = gdSum x y w₀ γ t + γ ^ 2 * gdEta x y w₀ γ (t + 1) := by
  conv_lhs => unfold gdSum
  rw [gdEta_succ]

/-- Explicit summation identity `S_t = \gamma^2 \sum_{k=0}^t \eta_k`. -/
theorem gdSum_eq_sum {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (t : ℕ) :
    gdSum x y w₀ γ t = γ ^ 2 * ∑ k ∈ Finset.range (t + 1), gdEta x y w₀ γ k := by
  induction t with
  | zero => simp [gdSum_zero]
  | succ t ih =>
      rw [gdSum_succ, ih, Finset.sum_range_succ (fun k ↦ gdEta x y w₀ γ k) (t + 1)]; ring

/-- Multiplicative recurrence for `S_{t+1}` in terms of `S_t`. -/
theorem gdSum_succ_eq_mul {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (t : ℕ) :
    gdSum x y w₀ γ (t + 1) = gdSum x y w₀ γ t *
      (1 + γ ^ 2 / (2 * max (2 * expLoss x y w₀) (Real.log (gdSum x y w₀ γ t) ^ 2))) := by
  rw [gdSum_succ, gdEta_succ]; ring

/-- Initial GD iterate `w_0`. -/
@[simp] theorem gdIterate_zero {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    gdIterate x y w₀ γ 0 = w₀ := by unfold gdIterate; rfl

/-- One-step GD update `w_{t+1} = w_t - \eta_t \nabla \mathcal{L}(w_t)`. -/
theorem gdIterate_succ {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (t : ℕ) : gdIterate x y w₀ γ (t + 1) =
    gdIterate x y w₀ γ t - gdEta x y w₀ γ t • lossGrad x y (gdIterate x y w₀ γ t) := by
  conv_lhs => unfold gdIterate

private lemma gdSum_gdEta_pos {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    0 < gdSum x y w₀ γ t ∧ 0 < gdEta x y w₀ γ t := by
  have hF := expLoss_pos hn x y w₀
  induction t with
  | zero =>
      have he0 : 0 < gdEta x y w₀ γ 0 := by
        rw [gdEta_zero, inv_pos]
        exact add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) (norm_nonneg w₀)
      exact ⟨by rw [gdSum_zero]; positivity, he0⟩
  | succ t ih =>
      have hmax : 0 < max (2 * expLoss x y w₀) (Real.log (gdSum x y w₀ γ t) ^ 2) :=
        lt_max_of_lt_left (by positivity)
      have he : 0 < gdEta x y w₀ γ (t + 1) := by
        rw [gdEta_succ]; exact div_pos ih.1 (mul_pos zero_lt_two hmax)
      exact ⟨by rw [gdSum_succ]; exact add_pos ih.1 (mul_pos (sq_pos_of_pos hγ) he), he⟩

/-- Strict positivity of every GD step-size `\eta_t` for `\gamma > 0`. -/
theorem gdEta_pos {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (t : ℕ) : 0 < gdEta x y w₀ γ t :=
  (gdSum_gdEta_pos hn x y w₀ hγ t).2

/-- Strict positivity of every scaled cumulative step-size sum `S_t` for `\gamma > 0`. -/
theorem gdSum_pos {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (t : ℕ) : 0 < gdSum x y w₀ γ t :=
  (gdSum_gdEta_pos hn x y w₀ hγ t).1

/-- Strict monotonicity of the scaled cumulative step-size sequence `t \mapsto S_t`. -/
theorem gdSum_strictMono {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    StrictMono (gdSum x y w₀ γ) := strictMono_nat_of_lt_succ fun t ↦ by
  rw [gdSum_succ]; linarith [mul_pos (sq_pos_of_pos hγ) (gdEta_pos hn x y w₀ hγ (t + 1))]

/-- Closed-form cumulative sum `S_t` at `w_0 = 0`, depending only on `γ, t`. -/
@[nolint defsWithUnderscore]
def gdZeroSum (γ : ℝ) : ℕ → ℝ
  | 0 => γ ^ 2 * (Real.log 2)⁻¹
  | t + 1 => let s := gdZeroSum γ t; s + γ ^ 2 * (s / (2 * max 2 (Real.log s ^ 2)))

/-- Closed-form step-size `\eta_t` at `w_0 = 0`, depending only on `γ, t`. -/
@[nolint defsWithUnderscore]
def gdZeroEta (γ : ℝ) : ℕ → ℝ
  | 0 => (Real.log 2)⁻¹
  | t + 1 => gdZeroSum γ t / (2 * max 2 (Real.log (gdZeroSum γ t) ^ 2))

/-- Initial value of the zero-initialization step-size schedule `gdZeroEta`. -/
theorem gdZeroEta_zero (γ : ℝ) : gdZeroEta γ 0 = (Real.log 2)⁻¹ := by unfold gdZeroEta; rfl

/-- Recursive step of the zero-initialization step-size schedule `gdZeroEta`. -/
theorem gdZeroEta_succ (γ : ℝ) (t : ℕ) : gdZeroEta γ (t + 1) =
    gdZeroSum γ t / (2 * max 2 (Real.log (gdZeroSum γ t) ^ 2)) := by unfold gdZeroEta; rfl

/-- Initial value of the zero-initialization cumulative sum `gdZeroSum`. -/
theorem gdZeroSum_zero (γ : ℝ) :
    gdZeroSum γ 0 = γ ^ 2 * gdZeroEta γ 0 := by unfold gdZeroSum gdZeroEta; rfl

/-- Additive recurrence for the zero-initialization cumulative sum `gdZeroSum`. -/
theorem gdZeroSum_succ (γ : ℝ) (t : ℕ) :
    gdZeroSum γ (t + 1) = gdZeroSum γ t + γ ^ 2 * gdZeroEta γ (t + 1) := by
  conv_lhs => unfold gdZeroSum
  rw [gdZeroEta_succ]

/-- At `w_0 = 0`, `gdSum x y 0 γ t` coincides with the dataset-independent `gdZeroSum γ t`. -/
theorem gdSum_zero_init_eq {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ : ℝ) (t : ℕ) : gdSum x y 0 γ t = gdZeroSum γ t := by
  induction t with
  | zero => rw [gdSum_zero, gdEta_zero, gdZeroSum_zero, gdZeroEta_zero, norm_zero, add_zero]
  | succ t ih =>
      rw [gdSum_succ, gdEta_succ, gdZeroSum_succ, gdZeroEta_succ, ih, expLoss_zero hn]; norm_num

/-- At `w_0 = 0`, `gdEta x y 0 γ t` coincides with the dataset-independent `gdZeroEta γ t`. -/
theorem gdEta_zero_init_eq {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ : ℝ) (t : ℕ) : gdEta x y 0 γ t = gdZeroEta γ t := by
  cases t with
  | zero => rw [gdEta_zero, gdZeroEta_zero, norm_zero, add_zero]
  | succ t => rw [gdEta_succ, gdZeroEta_succ, gdSum_zero_init_eq hn, expLoss_zero hn]; norm_num

/-- At `w_0 = 0`, the cumulative sum `gdSum` is independent of the dataset `(x, y)`. -/
theorem gdSum_indep_of_zero {n₁ d₁ n₂ d₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (x₁ : Fin n₁ → EuclideanSpace ℝ (Fin d₁)) (y₁ : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → EuclideanSpace ℝ (Fin d₂)) (y₂ : Fin n₂ → ℝ) (γ : ℝ) (t : ℕ) :
    gdSum x₁ y₁ 0 γ t = gdSum x₂ y₂ 0 γ t := by
  rw [gdSum_zero_init_eq hn₁, gdSum_zero_init_eq hn₂]

/-- At `w_0 = 0`, the step-size schedule `gdEta` is independent of the dataset `(x, y)`. -/
theorem gdEta_indep_of_zero {n₁ d₁ n₂ d₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (x₁ : Fin n₁ → EuclideanSpace ℝ (Fin d₁)) (y₁ : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → EuclideanSpace ℝ (Fin d₂)) (y₂ : Fin n₂ → ℝ) (γ : ℝ) (t : ℕ) :
    gdEta x₁ y₁ 0 γ t = gdEta x₂ y₂ 0 γ t := by
  rw [gdEta_zero_init_eq hn₁, gdEta_zero_init_eq hn₂]

/-! ### Monotone Descent and Wu Stable-Phase Lemma -/

private lemma pos_of_pos_le_inv {a η : ℝ} (ha : 0 < a) (hle : a ≤ η⁻¹) : 0 < η := by
  by_contra h; rcases eq_or_lt_of_le (not_lt.1 h) with rfl | hn <;>
    [simp at hle; have := inv_lt_zero.2 hn] <;> linarith

/-- One-step logarithmic descent bound for GD from `1`-smoothness of `\ln \mathcal{L}`. -/
theorem log_gdStep_div_le {n d : ℕ} (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    Real.log (logisticLoss x y (w - η • lossGrad x y w) / logisticLoss x y w) ≤
      -η * ‖lossGrad x y w‖ ^ 2 * ((logisticLoss x y w)⁻¹ - η / 2) := by
  have hLw := logisticLoss_pos hn x y w
  have hLnext := logisticLoss_pos hn x y (w - η • lossGrad x y w)
  have hs := log_logisticLoss_smooth_descent hn hy hx w ((-η) • lossGrad x y w)
  rw [show w + (-η) • lossGrad x y w = w - η • lossGrad x y w by rw [neg_smul, sub_eq_add_neg],
    show ⟪lossGrad x y w, (-η) • lossGrad x y w⟫ = -η * ‖lossGrad x y w‖ ^ 2 by
      rw [inner_smul_right, real_inner_self_eq_norm_sq],
    show ‖(-η) • lossGrad x y w‖ ^ 2 = η ^ 2 * ‖lossGrad x y w‖ ^ 2 by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]] at hs
  rw [Real.log_div hLnext.ne' hLw.ne']
  linarith [show (-η * ‖lossGrad x y w‖ ^ 2) / logisticLoss x y w +
    η ^ 2 * ‖lossGrad x y w‖ ^ 2 / 2 =
    -η * ‖lossGrad x y w‖ ^ 2 * ((logisticLoss x y w)⁻¹ - η / 2) by ring]

/-- Single-step monotonicity of empirical logistic loss whenever `\mathcal{L}(w) \le \eta^{-1}`. -/
theorem logisticLoss_gdStep_le {n d : ℕ} (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {w : EuclideanSpace ℝ (Fin d)} {η : ℝ} (hle : logisticLoss x y w ≤ η⁻¹) :
    logisticLoss x y (w - η • lossGrad x y w) ≤ logisticLoss x y w := by
  have hLw := logisticLoss_pos hn x y w
  have hLnext := logisticLoss_pos hn x y (w - η • lossGrad x y w)
  have hη := pos_of_pos_le_inv hLw hle; have hinv := (le_inv_comm₀ hLw hη).1 hle
  have hnn : 0 ≤ η * ‖lossGrad x y w‖ ^ 2 * ((logisticLoss x y w)⁻¹ - η / 2) :=
    mul_nonneg (mul_nonneg hη.le (sq_nonneg _)) (by linarith)
  exact (div_le_one hLw).1 ((Real.log_nonpos_iff (div_pos hLnext hLw).le).1
    (by linarith [log_gdStep_div_le hn hy hx w η]))

/-- Multi-step monotonicity of empirical logistic loss along GD iterates satisfying
`\mathcal{L}(w_k) \le \eta_k^{-1}` on `[s, t)`. -/
theorem gd_antitoneOn_of_loss_le {n d s t : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hx : ∀ i, ‖x i‖ ≤ 1) {w : ℕ → EuclideanSpace ℝ (Fin d)} {η : ℕ → ℝ}
    (hstep : ∀ k ∈ Finset.Ico s t, w (k + 1) = w k - η k • lossGrad x y (w k))
    (hle : ∀ k ∈ Finset.Ico s t, logisticLoss x y (w k) ≤ (η k)⁻¹) :
    AntitoneOn (fun k ↦ logisticLoss x y (w k)) (Icc s t) := fun a ha b hb hab ↦ by
  suffices ∀ m, a ≤ m → m ≤ t → logisticLoss x y (w m) ≤ logisticLoss x y (w a) from
    this b hab hb.2
  intro m ham hmt; induction m, ham using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
      have hk : k ∈ Finset.Ico s t := Finset.mem_Ico.2 ⟨ha.1.trans hak, hmt⟩
      have hs := logisticLoss_gdStep_le hn hy hx (hle k hk)
      rw [← hstep k hk] at hs; exact hs.trans (ih (Nat.le_of_succ_le hmt))

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) :
    ∑ k ∈ Finset.Ico s t, (f k - f (k + 1)) = f s - f t := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ k hsk ih => rw [Finset.sum_Ico_succ_top hsk, ih]; ring

/-- Adapted stable-phase loss upper bound for GD with varying step-sizes satisfying
`\mathcal{L}(w_k) \le \eta_k^{-1}` on `[s, t)`. -/
theorem wuStablePhase {n d s t : ℕ} (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {γ : ℝ} (hsep : IsSeparableMargin x y γ) (hst : s < t)
    {w : ℕ → EuclideanSpace ℝ (Fin d)} {η : ℕ → ℝ}
    (hstep : ∀ k ∈ Finset.Ico s t, w (k + 1) = w k - η k • lossGrad x y (w k))
    (hle : ∀ k ∈ Finset.Ico s t, logisticLoss x y (w k) ≤ (η k)⁻¹) : logisticLoss x y (w t) ≤
      (2 * expLoss x y (w s) + Real.log (γ ^ 2 * ∑ k ∈ Finset.Ico s t, η k) ^ 2) /
        (γ ^ 2 * ∑ k ∈ Finset.Ico s t, η k) := by
  have hγ := hsep.gamma_pos; have hy := hsep.label_pm_one; have hx := hsep.norm_x_le
  have hη_pos : ∀ k ∈ Finset.Ico s t, 0 < η k :=
    fun k hk ↦ pos_of_pos_le_inv (logisticLoss_pos hn x y (w k)) (hle k hk)
  have hsum_pos : 0 < ∑ k ∈ Finset.Ico s t, η k :=
    Finset.sum_pos hη_pos ⟨s, Finset.mem_Ico.2 ⟨le_rfl, hst⟩⟩
  set σ : ℝ := γ ^ 2 * ∑ k ∈ Finset.Ico s t, η k
  have hσ_pos : 0 < σ := mul_pos (sq_pos_of_pos hγ) hsum_pos
  have hanti := gd_antitoneOn_of_loss_le hn hy hx hstep hle
  have hwt_ws := hanti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  rcases lt_or_ge σ 1 with hσ_lt | hσ_ge
  · exact (hwt_ws.trans (logisticLoss_le_expLoss x y (w s))).trans
      ((le_div_self (expLoss_nonneg x y (w s)) hσ_pos hσ_lt.le).trans
        (div_le_div_of_nonneg_right
          (by linarith [sq_nonneg (Real.log σ), expLoss_nonneg x y (w s)]) hσ_pos.le))
  · obtain ⟨wStar, hsep_w⟩ := (isSeparableMargin_iff x y γ).1 hsep
    have hwStar := ((isLinearlySeparableWith_iff x y wStar γ).1 hsep_w).2.1
    set β : ℝ := Real.log σ / γ; set u : EuclideanSpace ℝ (Fin d) := w s + β • wStar
    have hLu : logisticLoss x y u ≤ expLoss x y (w s) * σ⁻¹ := by
      have hc := logisticLoss_add_smul_wStar_le hsep_w (w s)
        (div_nonneg (Real.log_nonneg hσ_ge) hγ.le)
      rwa [show -β * γ = -Real.log σ by simp only [β]; field_simp [hγ.ne'],
        Real.exp_neg, Real.exp_log hσ_pos] at hc
    have hstep_sq : ∀ k ∈ Finset.Ico s t, η k * logisticLoss x y (w k) ≤
        ‖w k - u‖ ^ 2 - ‖w (k + 1) - u‖ ^ 2 + 2 * η k * logisticLoss x y u := fun k hk ↦ by
      have hηk := hη_pos k hk
      have hsq : ‖w (k + 1) - u‖ ^ 2 = ‖w k - u‖ ^ 2 -
          2 * η k * ⟪w k - u, lossGrad x y (w k)⟫ + η k ^ 2 * ‖lossGrad x y (w k)‖ ^ 2 := by
        rw [show w (k + 1) - u = (w k - u) - η k • lossGrad x y (w k) by rw [hstep k hk]; abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hinner : -⟪w k - u, lossGrad x y (w k)⟫ ≤
          logisticLoss x y u - logisticLoss x y (w k) := by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
        linarith [logisticLoss_add_inner_le x y (w k) u]
      have hg_sq : η k ^ 2 * ‖lossGrad x y (w k)‖ ^ 2 ≤ η k * logisticLoss x y (w k) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_lossGrad_le_logisticLoss hy hx (w k)) 2
        have h2 : logisticLoss x y (w k) ^ 2 ≤ (η k)⁻¹ * logisticLoss x y (w k) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hle k hk) (logisticLoss_pos hn x y _).le
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)).trans_eq
          (by field_simp [hηk.ne'])
      linarith [mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * η k)]
    have hlhs : logisticLoss x y (w t) * ∑ k ∈ Finset.Ico s t, η k ≤
        ∑ k ∈ Finset.Ico s t, η k * logisticLoss x y (w k) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hm := Finset.mem_Ico.1 hk; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hanti ⟨hm.1, hm.2.le⟩ ⟨hst.le, le_rfl⟩ hm.2.le)
        (hη_pos k hk).le
    have hrhs := Finset.sum_le_sum hstep_sq
    rw [Finset.sum_add_distrib, sum_Ico_sub_succ (fun k ↦ ‖w k - u‖ ^ 2) hst.le, show
      ∑ k ∈ Finset.Ico s t, 2 * η k * logisticLoss x y u =
        2 * logisticLoss x y u * ∑ k ∈ Finset.Ico s t, η k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hrhs
    have hdiff_u : ‖w s - u‖ ^ 2 = Real.log σ ^ 2 / γ ^ 2 := by
      rw [show w s - u = -(β • wStar) by simp [u], norm_neg, norm_smul, Real.norm_eq_abs,
        hwStar, mul_one, sq_abs]; simp only [β, div_pow]
    have hprod_u : 2 * logisticLoss x y u * ∑ k ∈ Finset.Ico s t, η k ≤
        2 * expLoss x y (w s) / γ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu zero_le_two)
        hsum_pos.le).trans_eq (by simp only [σ]; field_simp [hγ.ne', hsum_pos.ne'])
    refine (le_div_iff₀ hσ_pos).2 ?_
    calc logisticLoss x y (w t) * σ =
          γ ^ 2 * (logisticLoss x y (w t) * ∑ k ∈ Finset.Ico s t, η k) := by simp only [σ]; ring
      _ ≤ γ ^ 2 * (Real.log σ ^ 2 / γ ^ 2 + 2 * expLoss x y (w s) / γ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖w t - u‖]) (sq_nonneg γ)
      _ = 2 * expLoss x y (w s) + Real.log σ ^ 2 := by field_simp [hγ.ne']; ring

/-! ### Nonlinear Recurrence Growth Bounds -/

private lemma expGrowth_seq_mono {S : ℕ → ℝ} {γ : ℝ} {s : ℕ} (hs : 1 < S s)
    (hrec : ∀ k, s ≤ k → S (k + 1) = S k * (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2))) :
    ∀ k, s ≤ k → S s ≤ S k ∧ 1 < S k := fun k hk ↦ by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨le_rfl, hs⟩
  | succ k hsk ih =>
      have hstep : S k ≤ S (k + 1) := (le_mul_of_one_le_right (by linarith [ih.2])
        (le_add_of_nonneg_right (by positivity))).trans_eq (hrec k hsk).symm
      exact ⟨ih.1.trans hstep, ih.2.trans_le hstep⟩

private lemma expGrowth_log_diff {S : ℕ → ℝ} {γ : ℝ} {s k : ℕ} (hs : 1 < S s) (hsk : s ≤ k)
    (hrec : ∀ k, s ≤ k → S (k + 1) = S k * (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2))) :
    Real.log (S (k + 1)) - Real.log (S k) = Real.log (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2)) := by
  have hSk := (expGrowth_seq_mono hs hrec k hsk).2
  rw [hrec k hsk, Real.log_mul (by linarith) (by positivity)]; ring

private lemma log_cube_rpow_third {a : ℝ} (ha : 0 ≤ a) : (a ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

private lemma log_one_add_ge_div {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + x)
  rwa [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp [(by linarith : 1 + x ≠ 0)]; ring] at h1

private lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

/-- Cubic-log lower bound for a sequence obeying the nonlinear recurrence
`S_{k+1} = S_k (1 + \gamma^2 / (2 \ln^2 S_k))` with `S_s > 1`. -/
theorem expGrowth_log_cube_ge {S : ℕ → ℝ} {γ : ℝ} {s : ℕ} (hs : 1 < S s)
    (hrec : ∀ k, s ≤ k → S (k + 1) = S k * (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2)))
    (t : ℕ) (ht : s ≤ t) : Real.log (S s) ^ 3 +
      (3 * γ ^ 2 / (2 * (1 + γ ^ 2 / (2 * Real.log (S s) ^ 2)))) * ((t : ℝ) - s) ≤
      Real.log (S t) ^ 3 := by
  set C₁ : ℝ := 1 + γ ^ 2 / (2 * Real.log (S s) ^ 2)
  have hlog_s := Real.log_pos hs; have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_ge : 1 ≤ C₁ := le_add_of_nonneg_right (by positivity)
  have hstep_cube : ∀ k, s ≤ k →
      3 * γ ^ 2 / (2 * C₁) ≤ Real.log (S (k + 1)) ^ 3 - Real.log (S k) ^ 3 := fun k hsk ↦ by
    have hSk := expGrowth_seq_mono hs hrec k hsk
    have hlog_k := Real.log_pos hSk.2; have hlog_le := Real.log_le_log (by linarith) hSk.1
    have hdiff := expGrowth_log_diff hs hsk hrec
    have hnn : 0 ≤ Real.log (S (k + 1)) - Real.log (S k) := by
      rw [hdiff]; exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hlb : γ ^ 2 / (2 * Real.log (S k) ^ 2 + γ ^ 2) ≤
        Real.log (S (k + 1)) - Real.log (S k) := by
      rw [hdiff]
      have h1 := log_one_add_ge_div (by positivity : 0 ≤ γ ^ 2 / (2 * Real.log (S k) ^ 2))
      rwa [show (γ ^ 2 / (2 * Real.log (S k) ^ 2)) / (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2)) =
        γ ^ 2 / (2 * Real.log (S k) ^ 2 + γ ^ 2) by field_simp [hlog_k.ne']] at h1
    have hden : 2 * Real.log (S k) ^ 2 + γ ^ 2 ≤ 2 * C₁ * Real.log (S k) ^ 2 := by
      have hγ_eq : γ ^ 2 = 2 * (C₁ - 1) * Real.log (S s) ^ 2 := by
        simp only [C₁]; field_simp [hlog_s.ne']; ring
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_s.le hlog_le 2)
        (by linarith : 0 ≤ 2 * (C₁ - 1))]
    have hmul := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity) hden).trans hlb)
      (by positivity : 0 ≤ 3 * Real.log (S k) ^ 2)
    rw [show 3 * Real.log (S k) ^ 2 * (γ ^ 2 / (2 * C₁ * Real.log (S k) ^ 2)) =
      3 * γ ^ 2 / (2 * C₁) by field_simp [hlog_k.ne', hC₁_pos.ne']] at hmul
    linarith [mul_nonneg (sq_nonneg (Real.log (S (k + 1)) - Real.log (S k)))
      (by linarith : 0 ≤ Real.log (S (k + 1)) + 2 * Real.log (S k))]
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ k hsk ih => have hk := hstep_cube k hsk; push_cast; linarith

/-- Stretched-exponential lower bound on `S_t` for the nonlinear recurrence
`S_{k+1} = S_k (1 + \gamma^2 / (2 \ln^2 S_k))` with `S_s > 1`. -/
theorem expGrowth_ge {S : ℕ → ℝ} {γ : ℝ} {s : ℕ} (hs : 1 < S s)
    (hrec : ∀ k, s ≤ k → S (k + 1) = S k * (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2)))
    (t : ℕ) (ht : s ≤ t) : Real.exp ((Real.log (S s) ^ 3 +
      (3 * γ ^ 2 / (2 * (1 + γ ^ 2 / (2 * Real.log (S s) ^ 2)))) * ((t : ℝ) - s)) ^
      ((1 : ℝ) / 3)) ≤ S t := by
  have hSt := (expGrowth_seq_mono hs hrec t ht).2
  have hls := pow_nonneg (Real.log_pos hs).le 3; have hts : 0 ≤ (t : ℝ) - s := by simp [ht]
  have hr := Real.rpow_le_rpow (by positivity) (expGrowth_log_cube_ge hs hrec t ht)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [log_cube_rpow_third (Real.log_pos hSt).le] at hr
  exact (Real.exp_le_exp.2 hr).trans_eq (Real.exp_log (by linarith))

/-- Cubic-log upper bound for a sequence obeying the nonlinear recurrence
`S_{k+1} = S_k (1 + \gamma^2 / (2 \ln^2 S_k))` with `S_s > 1`. -/
theorem expGrowth_log_cube_le {S : ℕ → ℝ} {γ : ℝ} {s : ℕ} (hs : 1 < S s)
    (hrec : ∀ k, s ≤ k → S (k + 1) = S k * (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2)))
    (t : ℕ) (ht : s ≤ t) : Real.log (S t) ^ 3 ≤ Real.log (S s) ^ 3 +
      (3 * γ ^ 2 / 2 + 3 * γ ^ 4 / (4 * Real.log (S s) ^ 3) +
        γ ^ 6 / (8 * Real.log (S s) ^ 6)) * ((t : ℝ) - s) := by
  set C₂ : ℝ :=
    3 * γ ^ 2 / 2 + 3 * γ ^ 4 / (4 * Real.log (S s) ^ 3) + γ ^ 6 / (8 * Real.log (S s) ^ 6)
  have hlog_s := Real.log_pos hs
  have hstep_cube : ∀ k, s ≤ k →
      Real.log (S (k + 1)) ^ 3 - Real.log (S k) ^ 3 ≤ C₂ := fun k hsk ↦ by
    have hSk := expGrowth_seq_mono hs hrec k hsk
    have hlog_k := Real.log_pos hSk.2; have hlog_le := Real.log_le_log (by linarith) hSk.1
    set Δ : ℝ := Real.log (S (k + 1)) - Real.log (S k)
    have hΔ_nn : 0 ≤ Δ := by
      rw [show Δ = _ from expGrowth_log_diff hs hsk hrec]
      exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hΔ_le : Δ ≤ γ ^ 2 / (2 * Real.log (S k) ^ 2) := by
      rw [show Δ = _ from expGrowth_log_diff hs hsk hrec]; exact log_one_add_le (by positivity)
    have hcube : Real.log (S (k + 1)) ^ 3 - Real.log (S k) ^ 3 =
        3 * Real.log (S k) ^ 2 * Δ + 3 * Real.log (S k) * Δ ^ 2 + Δ ^ 3 := by
      rw [show Real.log (S (k + 1)) = Real.log (S k) + Δ by simp [Δ]]; ring
    have ht1 : 3 * Real.log (S k) ^ 2 * Δ ≤ 3 * γ ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_left hΔ_le (by positivity)).trans_eq (by field_simp [hlog_k.ne'])
    have ht2 : 3 * Real.log (S k) * Δ ^ 2 ≤ 3 * γ ^ 4 / (4 * Real.log (S s) ^ 3) :=
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ_nn hΔ_le 2) (by positivity)).trans_eq
        (by field_simp [hlog_k.ne']; ring)).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_s.le hlog_le 3)
        (by norm_num)))
    have ht3 : Δ ^ 3 ≤ γ ^ 6 / (8 * Real.log (S s) ^ 6) :=
      ((pow_le_pow_left₀ hΔ_nn hΔ_le 3).trans_eq (by ring :
        (γ ^ 2 / (2 * Real.log (S k) ^ 2)) ^ 3 = γ ^ 6 / (8 * Real.log (S k) ^ 6))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_s.le hlog_le 6) (by norm_num)))
    rw [hcube]; simp only [C₂]; linarith
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ k hsk ih => have hk := hstep_cube k hsk; push_cast; linarith

/-- Stretched-exponential upper bound on `S_t` for the nonlinear recurrence
`S_{k+1} = S_k (1 + \gamma^2 / (2 \ln^2 S_k))` with `S_s > 1`. -/
theorem expGrowth_le {S : ℕ → ℝ} {γ : ℝ} {s : ℕ} (hs : 1 < S s)
    (hrec : ∀ k, s ≤ k → S (k + 1) = S k * (1 + γ ^ 2 / (2 * Real.log (S k) ^ 2)))
    (t : ℕ) (ht : s ≤ t) : S t ≤ Real.exp ((Real.log (S s) ^ 3 +
      (3 * γ ^ 2 / 2 + 3 * γ ^ 4 / (4 * Real.log (S s) ^ 3) +
        γ ^ 6 / (8 * Real.log (S s) ^ 6)) * ((t : ℝ) - s)) ^ ((1 : ℝ) / 3)) := by
  have hSt := (expGrowth_seq_mono hs hrec t ht).2; have hlog_t := Real.log_pos hSt
  have hr := Real.rpow_le_rpow (pow_nonneg hlog_t.le 3) (expGrowth_log_cube_le hs hrec t ht)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [log_cube_rpow_third hlog_t.le] at hr
  exact (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.2 hr)

/-! ### Phase-Transition Hitting Times and Phase Analysis -/

/-- Unboundedness of the scaled cumulative step-size sequence `t \mapsto S_t`. -/
theorem exists_gdSum_gt {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (M : ℝ) :
    ∃ t : ℕ, M < gdSum x y w₀ γ t := by
  set M₁ : ℝ := max M 1
  set D : ℝ := max (2 * expLoss x y w₀) (max (Real.log (gdSum x y w₀ γ 0) ^ 2) (Real.log M₁ ^ 2))
  have hF := expLoss_pos hn x y w₀; have hD : 0 < D := lt_max_of_lt_left (by positivity)
  set r : ℝ := 1 + γ ^ 2 / (2 * D)
  have hS0 := gdSum_pos hn x y w₀ hγ 0; by_contra hno; rw [not_exists] at hno
  have hle_M₁ : ∀ t, gdSum x y w₀ γ t ≤ M₁ := fun t ↦ (not_lt.1 (hno t)).trans (le_max_left M 1)
  have hgeom : ∀ t, gdSum x y w₀ γ 0 * r ^ t ≤ gdSum x y w₀ γ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
        have hSt := gdSum_pos hn x y w₀ hγ t
        have h1 := Real.log_le_log hS0
          ((gdSum_strictMono hn x y w₀ hγ).monotone (Nat.zero_le t))
        have h2 := Real.log_le_log hSt (hle_M₁ t)
        have hlog_sq : Real.log (gdSum x y w₀ γ t) ^ 2 ≤
            max (Real.log (gdSum x y w₀ γ 0) ^ 2) (Real.log M₁ ^ 2) := by
          rcases le_total (Real.log (gdSum x y w₀ γ t)) 0 with _ | _ <;>
            nlinarith [le_max_left (Real.log (gdSum x y w₀ γ 0) ^ 2) (Real.log M₁ ^ 2),
              le_max_right (Real.log (gdSum x y w₀ γ 0) ^ 2) (Real.log M₁ ^ 2)]
        have hmax_pos : 0 < max (2 * expLoss x y w₀) (Real.log (gdSum x y w₀ γ t) ^ 2) :=
          lt_max_of_lt_left (by positivity)
        have hfac : r ≤ 1 + γ ^ 2 /
            (2 * max (2 * expLoss x y w₀) (Real.log (gdSum x y w₀ γ t) ^ 2)) :=
          add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity)
            (mul_le_mul_of_nonneg_left (max_le (le_max_left _ _)
              (hlog_sq.trans (le_max_right _ _))) zero_le_two))
        rw [pow_succ, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans
          ((mul_le_mul_of_nonneg_left hfac hSt.le).trans_eq (gdSum_succ_eq_mul x y w₀ γ t).symm)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (M₁ / gdSum x y w₀ γ 0)
    (lt_add_of_pos_right 1 (by positivity) : 1 < r)
  linarith [hgeom t, hle_M₁ t, ((div_lt_iff₀ hS0).1 ht).trans_eq (mul_comm _ _)]

/-- Unboundedness of the logarithm `t \mapsto \ln(S_t)`. -/
theorem exists_log_gdSum_gt {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) (M : ℝ) :
    ∃ t : ℕ, M < Real.log (gdSum x y w₀ γ t) :=
  let ⟨t, ht⟩ := exists_gdSum_gt hn x y w₀ hγ (Real.exp M)
  ⟨t, (Real.lt_log_iff_exp_lt (gdSum_pos hn x y w₀ hγ t)).2 ht⟩

/-- First hitting time `\tau_1 = \inf \{t \ge 0 : \ln(S_t) > -\sqrt{2 F(w_0)}\}`. -/
@[nolint defsWithUnderscore]
def gdTau1 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, -Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ t) then
    Nat.find h else 0

/-- Second hitting time `\tau_2 = \inf \{t \ge 0 : \ln(S_t) > \sqrt{2 F(w_0)}\}`. -/
@[nolint defsWithUnderscore]
def gdTau2 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ t) then
    Nat.find h else 0

/-- Closed-form second hitting time `\tau_2` at `w_0 = 0`, depending only on `γ`. -/
@[nolint defsWithUnderscore]
def gdTau2Zero (γ : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, Real.sqrt 2 < Real.log (gdZeroSum γ t) then Nat.find h else 0

/-- Threshold crossing property `-\sqrt{2 F(w_0)} < \ln(S_{\tau_1})`. -/
theorem gdTau1_spec {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    -Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ (gdTau1 x y w₀ γ)) := by
  classical
  unfold gdTau1; split_ifs with h <;>
    [exact Nat.find_spec h; exact absurd (exists_log_gdSum_gt hn x y w₀ hγ _) h]

/-- Minimality of `\tau_1`: for `t < \tau_1`, `\ln(S_t) \le -\sqrt{2 F(w_0)}`. -/
theorem le_of_lt_gdTau1 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) {t : ℕ} (ht : t < gdTau1 x y w₀ γ) :
    Real.log (gdSum x y w₀ γ t) ≤ -Real.sqrt (2 * expLoss x y w₀) := by
  classical
  unfold gdTau1 at ht; split_ifs at ht with hex <;>
    [exact not_lt.1 (Nat.find_min hex ht); exact absurd ht (Nat.not_lt_zero t)]

/-- Threshold crossing property `\sqrt{2 F(w_0)} < \ln(S_{\tau_2})`. -/
theorem gdTau2_spec {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ (gdTau2 x y w₀ γ)) := by
  classical
  unfold gdTau2; split_ifs with h <;>
    [exact Nat.find_spec h; exact absurd (exists_log_gdSum_gt hn x y w₀ hγ _) h]

/-- Minimality of `\tau_2`: for `t < \tau_2`, `\ln(S_t) \le \sqrt{2 F(w_0)}`. -/
theorem le_of_lt_gdTau2 {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) {t : ℕ} (ht : t < gdTau2 x y w₀ γ) :
    Real.log (gdSum x y w₀ γ t) ≤ Real.sqrt (2 * expLoss x y w₀) := by
  classical
  unfold gdTau2 at ht; split_ifs at ht with hex <;>
    [exact not_lt.1 (Nat.find_min hex ht); exact absurd ht (Nat.not_lt_zero t)]

/-- At `w_0 = 0`, `gdTau2 x y 0 γ` coincides with the dataset-independent `gdTau2Zero γ`. -/
theorem gdTau2_zero_init_eq {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ : ℝ) : gdTau2 x y 0 γ = gdTau2Zero γ := by
  classical
  unfold gdTau2 gdTau2Zero; simp only [expLoss_zero hn, mul_one, gdSum_zero_init_eq hn]

/-- Ordering `\tau_1 \le \tau_2` of the two phase-transition hitting times. -/
theorem gdTau1_le_gdTau2 {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    gdTau1 x y w₀ γ ≤ gdTau2 x y w₀ γ := by
  classical
  have h2 : -Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ (gdTau2 x y w₀ γ)) := by
    linarith [gdTau2_spec hn x y w₀ hγ, Real.sqrt_nonneg (2 * expLoss x y w₀)]
  unfold gdTau1; split_ifs with h <;>
    [exact Nat.find_min' h h2; exact absurd (exists_log_gdSum_gt hn x y w₀ hγ _) h]

/-- Positivity `1 \le \tau_1` whenever `\ln(S_0) \le -\sqrt{2 F(w_0)}`. -/
theorem gdTau1_pos {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (h0 : Real.log (gdSum x y w₀ γ 0) ≤ -Real.sqrt (2 * expLoss x y w₀)) :
    1 ≤ gdTau1 x y w₀ γ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz ↦ by
  have hs := gdTau1_spec hn x y w₀ hγ; rw [hz] at hs; linarith)

/-- Positivity `1 \le \tau_2` whenever `\ln(S_0) \le \sqrt{2 F(w_0)}`. -/
theorem gdTau2_pos {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (h0 : Real.log (gdSum x y w₀ γ 0) ≤ Real.sqrt (2 * expLoss x y w₀)) :
    1 ≤ gdTau2 x y w₀ γ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz ↦ by
  have hs := gdTau2_spec hn x y w₀ hγ; rw [hz] at hs; linarith)

/-- Exact recurrence for `S_t` during the initial phase `1 \le t \le \tau_1`. -/
theorem gdSum_pre_tau1_rec {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ gdTau1 x y w₀ γ) :
    2 * expLoss x y w₀ ≤ Real.log (gdSum x y w₀ γ (t - 1)) ^ 2 ∧ gdSum x y w₀ γ t =
      gdSum x y w₀ γ (t - 1) * (1 + γ ^ 2 / (2 * Real.log (gdSum x y w₀ γ (t - 1)) ^ 2)) := by
  have hle := le_of_lt_gdTau1 x y w₀ γ ((Nat.sub_lt_of_pos_le Nat.one_pos ht1).trans_le ht2)
  have hsq : 2 * expLoss x y w₀ ≤ Real.log (gdSum x y w₀ γ (t - 1)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith : Real.sqrt (2 * expLoss x y w₀) ≤ -Real.log (gdSum x y w₀ γ (t - 1))) 2
    rwa [Real.sq_sqrt (mul_nonneg zero_le_two (expLoss_nonneg x y w₀)), neg_sq] at h1
  have hsucc := gdSum_succ_eq_mul x y w₀ γ (t - 1)
  rw [Nat.sub_add_cancel ht1, max_eq_right hsq] at hsucc; exact ⟨hsq, hsucc⟩

/-- One-step multiplicative bracket on `S_t / S_{t-1}` for `1 \le t \le \tau_1`. -/
theorem gdSum_pre_tau1_step {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ gdTau1 x y w₀ γ) :
    gdSum x y w₀ γ (t - 1) * (1 + γ ^ 2 / (2 * Real.log (gdSum x y w₀ γ 0) ^ 2)) ≤
        gdSum x y w₀ γ t ∧
      gdSum x y w₀ γ t ≤ gdSum x y w₀ γ (t - 1) * (1 + γ ^ 2 / (4 * expLoss x y w₀)) := by
  obtain ⟨h2F, hrec⟩ := gdSum_pre_tau1_rec x y w₀ γ ht1 ht2
  have hF := expLoss_pos hn x y w₀; have hS0 := gdSum_pos hn x y w₀ hγ 0
  have hSt1 := gdSum_pos hn x y w₀ hγ (t - 1)
  have hle := le_of_lt_gdTau1 x y w₀ γ ((Nat.sub_lt_of_pos_le Nat.one_pos ht1).trans_le ht2)
  have hlog_m := Real.log_le_log hS0
    ((gdSum_strictMono hn x y w₀ hγ).monotone (Nat.zero_le (t - 1)))
  have hsqrt_pos : 0 < Real.sqrt (2 * expLoss x y w₀) := Real.sqrt_pos.2 (by positivity)
  have hsq_le : Real.log (gdSum x y w₀ γ (t - 1)) ^ 2 ≤ Real.log (gdSum x y w₀ γ 0) ^ 2 := by
    nlinarith
  have hlog_pos2 : 0 < Real.log (gdSum x y w₀ γ (t - 1)) ^ 2 := sq_pos_of_neg (by linarith)
  rw [hrec]
  exact ⟨mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg γ)
      (by positivity) (by linarith))) hSt1.le,
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg γ)
      (by positivity) (by linarith))) hSt1.le⟩

/-- Geometric sandwich `S_0 a^t \le S_t \le S_0 b^t` for all `t \le \tau_1`. -/
theorem gdSum_pre_tau1_sandwich {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) {t : ℕ}
    (ht : t ≤ gdTau1 x y w₀ γ) :
    gdSum x y w₀ γ 0 * (1 + γ ^ 2 / (2 * Real.log (gdSum x y w₀ γ 0) ^ 2)) ^ t ≤
        gdSum x y w₀ γ t ∧
      gdSum x y w₀ γ t ≤ gdSum x y w₀ γ 0 * (1 + γ ^ 2 / (4 * expLoss x y w₀)) ^ t := by
  set a : ℝ := 1 + γ ^ 2 / (2 * Real.log (gdSum x y w₀ γ 0) ^ 2)
  set b : ℝ := 1 + γ ^ 2 / (4 * expLoss x y w₀); have hF := expLoss_pos hn x y w₀
  induction t with
  | zero => simp
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨hs1, hs2⟩ := gdSum_pre_tau1_step hn x y w₀ hγ (Nat.succ_pos k) ht
      have hsub : k + 1 - 1 = k := rfl; rw [hsub] at hs1 hs2
      exact ⟨(by rw [pow_succ, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right ih1
          (by positivity)).trans hs1),
        (hs2.trans (mul_le_mul_of_nonneg_right ih2 (by positivity))).trans_eq (by ring)⟩

/-- Two-sided brackets on the first hitting time `\tau_1` and its threshold value
`\ln(S_{\tau_1})` whenever `\ln(S_0) \le -\sqrt{2 F(w_0)}`. -/
theorem gdTau1_bounds {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (h0 : Real.log (gdSum x y w₀ γ 0) ≤ -Real.sqrt (2 * expLoss x y w₀)) :
    let a : ℝ := 1 + γ ^ 2 / (2 * Real.log (gdSum x y w₀ γ 0) ^ 2)
    let b : ℝ := 1 + γ ^ 2 / (4 * expLoss x y w₀)
    (-Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ 0)) / Real.log b <
        (gdTau1 x y w₀ γ : ℝ) ∧ (gdTau1 x y w₀ γ : ℝ) ≤
        1 + (-Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ 0)) / Real.log a ∧
      -Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ (gdTau1 x y w₀ γ)) ∧
      Real.log (gdSum x y w₀ γ (gdTau1 x y w₀ γ)) ≤
        -Real.sqrt (2 * expLoss x y w₀) + Real.log b := by
  intro a b; have hF := expLoss_pos hn x y w₀; have hS0 := gdSum_pos hn x y w₀ hγ 0
  have hsqrt_pos : 0 < Real.sqrt (2 * expLoss x y w₀) := Real.sqrt_pos.2 (by positivity)
  have hlog0_sq : 0 < Real.log (gdSum x y w₀ γ 0) ^ 2 := sq_pos_of_neg (by linarith)
  have ha_log := Real.log_pos (lt_add_of_pos_right 1 (by positivity) : 1 < a)
  have hb_log := Real.log_pos (lt_add_of_pos_right 1 (by positivity) : 1 < b)
  have htau1_pos := gdTau1_pos hn x y w₀ hγ h0; have hm_lt := Nat.sub_lt htau1_pos Nat.one_pos
  refine ⟨?_, ?_, gdTau1_spec hn x y w₀ hγ, ?_⟩
  · have hlog := Real.log_le_log (gdSum_pos hn x y w₀ hγ _)
      (gdSum_pre_tau1_sandwich hn x y w₀ hγ le_rfl).2
    rw [Real.log_mul hS0.ne' (pow_pos (by positivity) _).ne', Real.log_pow] at hlog
    exact (div_lt_iff₀ hb_log).2 (by linarith [gdTau1_spec hn x y w₀ hγ])
  · have hlog := Real.log_le_log (mul_pos hS0 (pow_pos (by positivity) _))
      (gdSum_pre_tau1_sandwich hn x y w₀ hγ hm_lt.le).1
    rw [Real.log_mul hS0.ne' (pow_pos (by positivity) _).ne', Real.log_pow,
      Nat.cast_sub htau1_pos, Nat.cast_one] at hlog
    linarith [(le_div_iff₀ ha_log).2 (by linarith [le_of_lt_gdTau1 x y w₀ γ hm_lt] :
      ((gdTau1 x y w₀ γ : ℝ) - 1) * Real.log a ≤
        -Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ 0))]
  · have hlog := Real.log_le_log (gdSum_pos hn x y w₀ hγ _)
      (gdSum_pre_tau1_step hn x y w₀ hγ htau1_pos le_rfl).2
    rw [Real.log_mul (gdSum_pos hn x y w₀ hγ _).ne' (by positivity)] at hlog
    linarith [le_of_lt_gdTau1 x y w₀ γ hm_lt]

/-- Exact geometric evolution `S_t = S_{\tau_1} b^{t - \tau_1}` during the middle phase
`\tau_1 \le t \le \tau_2`. -/
theorem gdSum_between_tau1_tau2 {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) {t : ℕ}
    (ht1 : gdTau1 x y w₀ γ ≤ t) (ht2 : t ≤ gdTau2 x y w₀ γ) :
    gdSum x y w₀ γ t = gdSum x y w₀ γ (gdTau1 x y w₀ γ) *
      (1 + γ ^ 2 / (4 * expLoss x y w₀)) ^ (t - gdTau1 x y w₀ γ) := by
  induction t, ht1 using Nat.le_induction with
  | base => simp
  | succ k hk1 ih =>
      have hSk_ub := le_of_lt_gdTau2 x y w₀ γ ht2
      have hSk_lb : -Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ k) := by
        linarith [gdTau1_spec hn x y w₀ hγ, Real.log_le_log (gdSum_pos hn x y w₀ hγ _)
          ((gdSum_strictMono hn x y w₀ hγ).monotone hk1)]
      have hsq_le : Real.log (gdSum x y w₀ γ k) ^ 2 ≤ 2 * expLoss x y w₀ := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, hSk_ub⟩) 2
        rwa [sq_abs, Real.sq_sqrt (mul_nonneg zero_le_two (expLoss_nonneg x y w₀))] at h1
      have hrec := gdSum_succ_eq_mul x y w₀ γ k; rw [max_eq_left hsq_le] at hrec
      rw [hrec, ih (Nat.le_of_succ_le ht2), Nat.sub_add_comm hk1]; ring

/-- Under `IsSeparableMargin`, the initial cumulative step-size always satisfies
`\ln(S_0) \le \sqrt{2 F(w_0)}` for every initialization `w_0` (hence `\tau_2 \ge 1`). -/
theorem log_gdSum_zero_le_sqrt_expLoss {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    Real.log (gdSum x y w₀ γ 0) ≤ Real.sqrt (2 * expLoss x y w₀) := by
  have hγ : 0 < γ := hsep.gamma_pos
  have hγ1 : γ ≤ 1 := hsep.gamma_le_one hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.log 2 + ‖w₀‖ := add_pos_of_pos_of_nonneg hlog2_pos (norm_nonneg w₀)
  have hS0_pos : 0 < gdSum x y w₀ γ 0 := gdSum_pos hn x y w₀ hγ 0
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith
  rcases le_or_gt 1 (Real.log 2 + ‖w₀‖) with hge | hlt
  · have hS0_le : gdSum x y w₀ γ 0 ≤ 1 := by
      rw [gdSum_zero, gdEta_zero]
      have hinv : (Real.log 2 + ‖w₀‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      nlinarith [inv_pos.2 hden_pos]
    exact (Real.log_nonpos hS0_pos.le hS0_le).trans (Real.sqrt_nonneg _)
  · have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hw0_lt : ‖w₀‖ < 1 / 2 := by linarith
    have hexp_ge : (1 : ℝ) / 2 ≤ expLoss x y w₀ := by
      rw [expLoss_def]
      have hterm : ∀ i : Fin n, (1 : ℝ) / 2 ≤ Real.exp (-y i * ⟪x i, w₀⟫) := fun i ↦ by
        have habs_y : |y i| = 1 := by rcases hsep.label_pm_one i with h | h <;> simp [h]
        have hinner : y i * ⟪x i, w₀⟫ ≤ ‖w₀‖ := calc
          y i * ⟪x i, w₀⟫ ≤ |y i * ⟪x i, w₀⟫| := le_abs_self _
          _ = |y i| * |⟪x i, w₀⟫| := abs_mul _ _
          _ = |⟪x i, w₀⟫| := by rw [habs_y, one_mul]
          _ ≤ ‖x i‖ * ‖w₀‖ := abs_real_inner_le_norm (x i) w₀
          _ ≤ 1 * ‖w₀‖ := mul_le_mul_of_nonneg_right (hsep.norm_x_le i) (norm_nonneg w₀)
          _ = ‖w₀‖ := one_mul _
        have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        exact h1.trans (Real.exp_le_exp.2 (by linarith))
      have hsum : (n : ℝ) * (1 / 2) ≤ ∑ i : Fin n, Real.exp (-y i * ⟪x i, w₀⟫) := by
        simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      exact (by field_simp [hn_pos.ne'] : (1 : ℝ) / 2 = (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2))).trans_le
        (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le))
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (2 * expLoss x y w₀) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hS0_le2 : gdSum x y w₀ γ 0 ≤ 2 := by
      rw [gdSum_zero, gdEta_zero]
      have hinv : (Real.log 2 + ‖w₀‖)⁻¹ ≤ 2 :=
        (inv_le_comm₀ hden_pos (by norm_num)).2 (by linarith [norm_nonneg w₀])
      nlinarith [inv_pos.2 hden_pos]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (Real.log_le_log hS0_pos hS0_le2).trans (hlog2_le1.trans hsqrt_ge)

/-- Two-sided brackets on the second hitting time `\tau_2` and its threshold value
`\ln(S_{\tau_2})` whenever `\ln(S_0) \le \sqrt{2 F(w_0)}`. -/
theorem gdTau2_bounds {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (h0 : Real.log (gdSum x y w₀ γ 0) ≤ Real.sqrt (2 * expLoss x y w₀)) :
    let b : ℝ := 1 + γ ^ 2 / (4 * expLoss x y w₀)
    gdTau1 x y w₀ γ ≤ gdTau2 x y w₀ γ ∧ (gdTau1 x y w₀ γ : ℝ) +
        (Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ (gdTau1 x y w₀ γ))) /
          Real.log b < (gdTau2 x y w₀ γ : ℝ) ∧
      (gdTau2 x y w₀ γ : ℝ) ≤ 1 + (gdTau1 x y w₀ γ : ℝ) +
        (Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ (gdTau1 x y w₀ γ))) /
          Real.log b ∧
      Real.sqrt (2 * expLoss x y w₀) < Real.log (gdSum x y w₀ γ (gdTau2 x y w₀ γ)) ∧
      Real.log (gdSum x y w₀ γ (gdTau2 x y w₀ γ)) ≤
        Real.sqrt (2 * expLoss x y w₀) + Real.log b := by
  intro b; have hF := expLoss_pos hn x y w₀
  have hb_log := Real.log_pos (lt_add_of_pos_right 1 (by positivity) : 1 < b)
  have hle_tau := gdTau1_le_gdTau2 hn x y w₀ hγ; have htau2_pos := gdTau2_pos hn x y w₀ hγ h0
  have hm_lt := Nat.sub_lt htau2_pos Nat.one_pos
  have hovershoot : Real.log (gdSum x y w₀ γ (gdTau2 x y w₀ γ)) ≤
      Real.sqrt (2 * expLoss x y w₀) + Real.log b := by
    have hrec := gdSum_succ_eq_mul x y w₀ γ (gdTau2 x y w₀ γ - 1)
    rw [Nat.sub_add_cancel htau2_pos] at hrec
    have hfac : 1 + γ ^ 2 / (2 * max (2 * expLoss x y w₀)
        (Real.log (gdSum x y w₀ γ (gdTau2 x y w₀ γ - 1)) ^ 2)) ≤ b :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity)
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two).trans_eq' (by ring)))
    have hlog := Real.log_le_log (gdSum_pos hn x y w₀ hγ _)
      (hrec.le.trans (mul_le_mul_of_nonneg_left hfac (gdSum_pos hn x y w₀ hγ _).le))
    rw [Real.log_mul (gdSum_pos hn x y w₀ hγ (gdTau2 x y w₀ γ - 1)).ne' (by positivity)] at hlog
    linarith [le_of_lt_gdTau2 x y w₀ γ hm_lt]
  refine ⟨hle_tau, ?_, ?_, gdTau2_spec hn x y w₀ hγ, hovershoot⟩
  · have hlog := congrArg Real.log (gdSum_between_tau1_tau2 hn x y w₀ hγ hle_tau le_rfl)
    rw [Real.log_mul (gdSum_pos hn x y w₀ hγ _).ne' (pow_pos (by positivity) _).ne',
      Real.log_pow, Nat.cast_sub hle_tau] at hlog
    linarith [(div_lt_iff₀ hb_log).2 (by linarith [gdTau2_spec hn x y w₀ hγ] :
      Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ (gdTau1 x y w₀ γ)) <
        ((gdTau2 x y w₀ γ : ℝ) - (gdTau1 x y w₀ γ : ℝ)) * Real.log b)]
  · rcases lt_or_eq_of_le hle_tau with hlt | heq
    · have hm_ge := Nat.le_sub_one_of_lt hlt
      have hlog := congrArg Real.log (gdSum_between_tau1_tau2 hn x y w₀ hγ hm_ge hm_lt.le)
      rw [Real.log_mul (gdSum_pos hn x y w₀ hγ _).ne' (pow_pos (by positivity) _).ne',
        Real.log_pow, Nat.cast_sub hm_ge, Nat.cast_sub htau2_pos, Nat.cast_one] at hlog
      linarith [(le_div_iff₀ hb_log).2 (by linarith [le_of_lt_gdTau2 x y w₀ γ hm_lt] :
        ((gdTau2 x y w₀ γ : ℝ) - 1 - (gdTau1 x y w₀ γ : ℝ)) * Real.log b ≤
          Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ (gdTau1 x y w₀ γ)))]
    · rw [heq]
      linarith [(le_div_iff₀ hb_log).2 (by linarith [hovershoot] :
        (-1 : ℝ) * Real.log b ≤
          Real.sqrt (2 * expLoss x y w₀) - Real.log (gdSum x y w₀ γ (gdTau2 x y w₀ γ)))]

/-- Strict separation `\tau_1 < \tau_2` whenever `\ln(S_0) \le \sqrt{2 F(w_0)}` and the single-step
middle-phase log increment satisfies `\ln b \le 2 \sqrt{2 F(w_0)}`. -/
theorem gdTau1_lt_gdTau2_of_log_b_le {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {γ : ℝ} (hγ : 0 < γ) (h0 : Real.log (gdSum x y w₀ γ 0) ≤ Real.sqrt (2 * expLoss x y w₀))
    (hb : Real.log (1 + γ ^ 2 / (4 * expLoss x y w₀)) ≤ 2 * Real.sqrt (2 * expLoss x y w₀)) :
    gdTau1 x y w₀ γ < gdTau2 x y w₀ γ := by
  by_cases h1 : gdTau1 x y w₀ γ = 0
  · rw [h1]; exact gdTau2_pos hn x y w₀ hγ h0
  · have hup := (gdTau1_bounds hn x y w₀ hγ
      (le_of_lt_gdTau1 x y w₀ γ (Nat.one_le_iff_ne_zero.2 h1))).2.2.2
    exact lt_of_le_of_ne (gdTau1_le_gdTau2 hn x y w₀ hγ) fun heq ↦ by
      have hspec2 := gdTau2_spec hn x y w₀ hγ; rw [← heq] at hspec2; linarith

/-! ### Main Theorem -/

/-- Stability invariant `\mathcal{L}(w_t) \le \eta_t^{-1}` for all GD iterates `t \ge 0`. -/
theorem gd_loss_le_inv_eta {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) {γ : ℝ} (hsep : IsSeparableMargin x y γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    logisticLoss x y (gdIterate x y w₀ γ t) ≤ (gdEta x y w₀ γ t)⁻¹ := by
  have hγ := hsep.gamma_pos
  induction t using Nat.strong_induction_on with
  | _ t ih => cases t with
    | zero =>
        rw [gdIterate_zero, gdEta_zero, inv_inv]
        exact logisticLoss_le_log_two_add_norm hn hsep.label_pm_one hsep.norm_x_le w₀
    | succ k =>
        have hwu := wuStablePhase hn hsep (Nat.succ_pos k)
          (fun j _ ↦ gdIterate_succ x y w₀ γ j) (fun j hj ↦ ih j (Finset.mem_Ico.1 hj).2)
        rw [Nat.Ico_zero_eq_range, ← gdSum_eq_sum] at hwu
        have hnum : 2 * expLoss x y w₀ + Real.log (gdSum x y w₀ γ k) ^ 2 ≤
            2 * max (2 * expLoss x y w₀) (Real.log (gdSum x y w₀ γ k) ^ 2) :=
          (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring)
        rw [gdEta_succ, inv_div]
        exact hwu.trans (div_le_div_of_nonneg_right hnum (gdSum_pos hn x y w₀ hγ k).le)

/-- Global monotonicity of the empirical logistic loss along the GD trajectory. -/
theorem gd_loss_antitone {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) {γ : ℝ} (hsep : IsSeparableMargin x y γ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    Antitone (fun t ↦ logisticLoss x y (gdIterate x y w₀ γ t)) := fun _ b hab ↦
  gd_antitoneOn_of_loss_le hn hsep.label_pm_one hsep.norm_x_le
    (fun k _ ↦ gdIterate_succ x y w₀ γ k) (fun k _ ↦ gd_loss_le_inv_eta hn x y hsep w₀ k)
    (s := 0) (t := b) ⟨Nat.zero_le _, hab⟩ ⟨Nat.zero_le b, le_rfl⟩ hab

/-- Stretched-exponential convergence `\mathcal{L}(w_t) \le C t^{2/3} \exp(-c t^{1/3})` of
deterministic GD with increasing step-sizes initialized at `w_0 = 0` on linearly separable
datasets with margin `γ`. -/
theorem gd_exponential_convergence {γ : ℝ} (hγ : 0 < γ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {n d : ℕ}, 0 < n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ),
        IsSeparableMargin x y γ → ∀ t : ℕ, 1 ≤ t → logisticLoss x y (gdIterate x y 0 γ t) ≤
          C * (t : ℝ) ^ ((2 : ℝ) / 3) / Real.exp (c * (t : ℝ) ^ ((1 : ℝ) / 3)) := by
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · set τ₂ : ℕ := gdTau2Zero γ; set c : ℝ := (3 * γ ^ 2 / 8) ^ ((1 : ℝ) / 3)
    set C : ℝ := max (Real.exp (c * (2 * ((τ₂ : ℝ) + 1)) ^ ((1 : ℝ) / 3)))
      (2 * (11 : ℝ) ^ ((2 : ℝ) / 3))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hC_pos : 0 < C := lt_max_of_lt_left (Real.exp_pos _)
    refine ⟨c, C, hc_pos, hC_pos, fun {n d} hn x y hsep t ht1 ↦ ?_⟩
    by_cases ht_small : t < 2 * (τ₂ + 1)
    · have hL_le : logisticLoss x y (gdIterate x y 0 γ t) ≤ 1 := by
        have h1 := gd_loss_antitone hn x y hsep 0 (Nat.zero_le t)
        dsimp only at h1; rw [gdIterate_zero, logisticLoss_zero hn] at h1
        exact h1.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      have ht23 : 1 ≤ (t : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast ht1) (by norm_num)
      have hexp_le : Real.exp (c * (t : ℝ) ^ ((1 : ℝ) / 3)) ≤ C :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg t)
          (by exact_mod_cast ht_small.le) (by norm_num)) hc_pos.le)).trans (le_max_left _ _)
      exact hL_le.trans ((one_le_div (Real.exp_pos _)).2
        (hexp_le.trans (by nlinarith [mul_le_mul_of_nonneg_left ht23 hC_pos.le])))
    · rw [not_lt] at ht_small; set m : ℕ := t - 1
      have htm : t = m + 1 := (Nat.sub_add_cancel ht1).symm; have hm_ge : τ₂ ≤ m := by omega
      have hm_sub : (t : ℝ) / 2 ≤ (m : ℝ) - τ₂ := by
        rw [Nat.cast_sub ht1, Nat.cast_one]
        linarith [show (2 : ℝ) * ((τ₂ : ℝ) + 1) ≤ (t : ℝ) by exact_mod_cast ht_small]
      have hF0 : expLoss x y (0 : EuclideanSpace ℝ (Fin d)) = 1 := expLoss_zero hn x y
      have hτ₂_bds := gdTau2_bounds hn x y 0 hγ (log_gdSum_zero_le_sqrt_expLoss hn hsep 0)
      rw [gdTau2_zero_init_eq hn x y γ, hF0] at hτ₂_bds; simp only [mul_one] at hτ₂_bds
      have hlog_τ₂_lb : Real.sqrt 2 < Real.log (gdSum x y 0 γ τ₂) := hτ₂_bds.2.2.2.1
      have hlog_τ₂_ub : Real.log (gdSum x y 0 γ τ₂) < 2 := by
        have := log_one_add_le (by positivity : 0 ≤ γ ^ 2 / 4)
        have := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
        nlinarith [hτ₂_bds.2.2.2.2]
      have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hSτ₂_gt1 : 1 < gdSum x y 0 γ τ₂ :=
        (Real.log_pos_iff (gdSum_pos hn x y 0 hγ τ₂).le).1 (by linarith)
      have hrec : ∀ k, τ₂ ≤ k → gdSum x y 0 γ (k + 1) =
          gdSum x y 0 γ k * (1 + γ ^ 2 / (2 * Real.log (gdSum x y 0 γ k) ^ 2)) := fun k hk ↦ by
        have hk_log : Real.sqrt 2 < Real.log (gdSum x y 0 γ k) := hlog_τ₂_lb.trans_le
          (Real.log_le_log (gdSum_pos hn x y 0 hγ _)
            ((gdSum_strictMono hn x y 0 hγ).monotone hk))
        have hsq2 : 2 * expLoss x y 0 ≤ Real.log (gdSum x y 0 γ k) ^ 2 := by
          rw [hF0, mul_one]; simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
            pow_le_pow_left₀ (Real.sqrt_nonneg 2) hk_log.le 2
        have hsucc := gdSum_succ_eq_mul x y 0 γ k; rwa [max_eq_right hsq2] at hsucc
      have hSm_log_gt : Real.sqrt 2 < Real.log (gdSum x y 0 γ m) := hlog_τ₂_lb.trans_le
        (Real.log_le_log (gdSum_pos hn x y 0 hγ _)
          ((gdSum_strictMono hn x y 0 hγ).monotone hm_ge))
      have hSm_lb : Real.exp (c * (t : ℝ) ^ ((1 : ℝ) / 3)) ≤ gdSum x y 0 γ m := by
        have hcube_ge := expGrowth_log_cube_ge hSτ₂_gt1 hrec m hm_ge
        have hsq2 : 2 < Real.log (gdSum x y 0 γ τ₂) ^ 2 := by
          simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
            pow_lt_pow_left₀ hlog_τ₂_lb (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
        have hC₁_lt2 : 1 + γ ^ 2 / (2 * Real.log (gdSum x y 0 γ τ₂) ^ 2) < 2 := by
          have : γ ^ 2 / (2 * Real.log (gdSum x y 0 γ τ₂) ^ 2) < 1 :=
            (div_lt_one (by positivity)).2 (by nlinarith)
          linarith
        have hcoeff : 3 * γ ^ 2 / 4 ≤
            3 * γ ^ 2 / (2 * (1 + γ ^ 2 / (2 * Real.log (gdSum x y 0 γ τ₂) ^ 2))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have hc3 : (c * (t : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (3 * γ ^ 2 / 8) * (t : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity :
            0 ≤ 3 * γ ^ 2 / 8), ← Real.rpow_mul (Nat.cast_nonneg t)]; norm_num
        have hcube_ct : (c * (t : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ Real.log (gdSum x y 0 γ m) ^ 3 := by
          nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (gdSum x y 0 γ τ₂)) 3,
            mul_le_mul_of_nonneg_left hm_sub (by positivity : 0 ≤ 3 * γ ^ 2 / 4),
            mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.2 (Nat.cast_le.2 hm_ge))]
        exact (Real.exp_le_exp.2 (le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
          (by linarith) hcube_ct)).trans_eq (Real.exp_log (gdSum_pos hn x y 0 hγ m))
      have hSm_ub : Real.log (gdSum x y 0 γ m) ^ 2 ≤
          (11 : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ) ^ ((2 : ℝ) / 3) := by
        have hcube_le := expGrowth_log_cube_le hSτ₂_gt1 hrec m hm_ge
        have hlog1 : (1 : ℝ) ≤ Real.log (gdSum x y 0 γ τ₂) := by linarith
        have h2 : 3 * γ ^ 4 / (4 * Real.log (gdSum x y 0 γ τ₂) ^ 3) ≤ 3 / 4 := div_le_div₀
          (by positivity) (by nlinarith [pow_le_one₀ hγ.le hγ1 (n := 4)]) (by norm_num)
          (by nlinarith [one_le_pow₀ hlog1 (n := 3)])
        have h3 : γ ^ 6 / (8 * Real.log (gdSum x y 0 γ τ₂) ^ 6) ≤ 1 / 8 := div_le_div₀
          (by positivity) (pow_le_one₀ hγ.le hγ1 (n := 6)) (by norm_num)
          (by nlinarith [one_le_pow₀ hlog1 (n := 6)])
        have hC₂_le : 3 * γ ^ 2 / 2 + 3 * γ ^ 4 / (4 * Real.log (gdSum x y 0 γ τ₂) ^ 3) +
            γ ^ 6 / (8 * Real.log (gdSum x y 0 γ τ₂) ^ 6) ≤ 3 := by
          nlinarith [pow_le_one₀ hγ.le hγ1 (n := 2)]
        have hcube_11t : Real.log (gdSum x y 0 γ m) ^ 3 ≤ 11 * (t : ℝ) := by
          have : Real.log (gdSum x y 0 γ τ₂) ^ 3 ≤ 8 := by
            nlinarith [pow_le_pow_left₀ (by linarith) hlog_τ₂_ub.le 3]
          have : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          linarith [mul_le_mul_of_nonneg_right hC₂_le (sub_nonneg.2 (Nat.cast_le.2 hm_ge))]
        have hrpow := Real.rpow_le_rpow
          (pow_nonneg (by linarith : 0 ≤ Real.log (gdSum x y 0 γ m)) 3)
          hcube_11t (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rwa [show (Real.log (gdSum x y 0 γ m) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) =
            Real.log (gdSum x y 0 γ m) ^ 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num [Real.rpow_two],
          Real.mul_rpow (by norm_num) (by linarith)] at hrpow
      have hloss := gd_loss_le_inv_eta hn x y hsep 0 t
      rw [htm, gdEta_succ, inv_div] at hloss
      have hm_log2 : 2 * expLoss x y 0 ≤ Real.log (gdSum x y 0 γ m) ^ 2 := by
        rw [hF0, mul_one]; simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg 2) hSm_log_gt.le 2
      rw [max_eq_right hm_log2, ← htm] at hloss
      refine (hloss.trans (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hSm_ub zero_le_two) (Real.exp_pos _) hSm_lb)).trans ?_
      rw [← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (Real.exp_pos _).le
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun hn _ _ hsep _ _ ↦
      absurd (hsep.gamma_le_one hn) (not_le.2 hγ1)⟩

end Papers.arxiv_2602_18946

end
end
