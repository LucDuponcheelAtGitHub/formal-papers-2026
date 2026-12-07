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
public import Papers.arxiv_2602_18946.StochasticSetup
public import Mathlib.Probability.Process.HittingTime

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Adaptive Stochastic Gradient Descent for Separable Logistic Regression

Formalization of Section 3.3 and Appendix A.2 of `arXiv:2602.18946v2`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): the Adaptive SGD
iteration, local curvature-adaptive step-size,
hitting time `\tau`, one-step and stopped-process drift bounds, and expected and
high-probability stopping-time bounds.

## Main declarations

* `Papers.arxiv_2602_18946.sgdEta`, `Papers.arxiv_2602_18946.sgdIterate`,
  `Papers.arxiv_2602_18946.sgdTau`: Adaptive SGD step-size, iterates, and hitting time
  with measurability, adaptedness, uniform norm growth, and stopping-time properties.
* `Papers.arxiv_2602_18946.sgd_onestep_sq_dist_le`,
  `Papers.arxiv_2602_18946.sgd_onestep_condExp_le`,
  `Papers.arxiv_2602_18946.sgd_drift_on_pre_stop`,
  `Papers.arxiv_2602_18946.sgd_stopped_drift_le`: pathwise, conditional, pre-stopping, and
  stopped-process drift inequalities.
* `Papers.arxiv_2602_18946.sgd_stoppingTime_ae_lt_top`,
  `Papers.arxiv_2602_18946.sgd_stoppingTime_integrable`,
  `Papers.arxiv_2602_18946.sgd_stoppingTime_expectation_le`,
  `Papers.arxiv_2602_18946.sgd_stoppingTime_tail_prob`,
  `Papers.arxiv_2602_18946.sgd_stoppingTime_tail_prob_le`: convergence bounds.

## Source correspondence

From `main.tex` (`arXiv:2602.18946v2`):
* Eq. (11) (`main.tex:449-453`), Eq. (69) (`main.tex:1402-1406`): `sgdIterate`.
* Eq. (12) (`main.tex:460-463`): `sgdEta`.
* Eq. (13) (`main.tex:470-472`): `sgdTau`, `isStoppingTime_sgdTau`.
* Lemma A.8 (`main.tex:1510-1526`), Eq. (72) (`main.tex:1521-1525`):
  `sgd_onestep_sq_dist_le`, `sgd_onestep_condExp_le`, `sgd_drift_on_pre_stop`,
  `sgd_stopped_drift_le`.
* Theorem 3.4 (`main.tex:491-506`): `sgd_stoppingTime_ae_lt_top`, `sgd_stoppingTime_expectation_le`,
  `sgd_stoppingTime_tail_prob`, `sgd_stoppingTime_tail_prob_le`.

## Formalization Notes

* Explicit domain guard `0 < n` makes explicit the paper's implicit `n \ge 1` dataset convention.
* In Theorem 3.4 (`main.tex:491-506`), the strict tail inequality
  `\mathbb{P}(\tau < \dots) \ge 1 - \delta` fails when `\varepsilon = 4n` (since
  `\ln(4n/\varepsilon) = 0` makes the RHS equal to `0`, whereas `\tau = 0` cannot be strictly
  negative). `sgd_stoppingTime_tail_prob` assumes `\varepsilon \ne 4n` (covering the main
  tolerance regime `0 < \varepsilon < 4n`), while `sgd_stoppingTime_tail_prob_le` proves the
  non-strict `\le` tail bound for all `\varepsilon > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2602_18946

/-! ### Adaptive SGD Definitions, Bounds, Measurability, and Stopping Time -/

/-- Adaptive step-size `\eta_t = \min(\varepsilon^{-1}, \mathcal{L}_{i_t}(w_t)^{-1})`. -/
@[nolint defsWithUnderscore]
def sgdEta {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ε : ℝ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min ε⁻¹ (sampleLoss (x i) (y i) w)⁻¹

/-- Unfolding equation for the adaptive SGD step-size `sgdEta`. -/
theorem sgdEta_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ε : ℝ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    sgdEta x y ε i w = min ε⁻¹ (sampleLoss (x i) (y i) w)⁻¹ := by unfold sgdEta; rfl

/-- The adaptive SGD step-size `sgdEta` is nonnegative whenever `0 ≤ ε`. -/
theorem sgdEta_nonneg {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sgdEta x y ε i w := by
  rw [sgdEta_def]; exact le_min (inv_nonneg.2 hε) (inv_nonneg.2 (sampleLoss_nonneg (x i) (y i) w))

/-- The adaptive SGD step-size `sgdEta` is strictly positive whenever `0 < ε`. -/
theorem sgdEta_pos {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    0 < sgdEta x y ε i w := by
  rw [sgdEta_def]; exact lt_min (inv_pos.2 hε) (inv_pos.2 (sampleLoss_pos (x i) (y i) w))

/-- Upper bound `sgdEta x y ε i w ≤ ε⁻¹`. -/
theorem sgdEta_le_inv_eps {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ε : ℝ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    sgdEta x y ε i w ≤ ε⁻¹ := by rw [sgdEta_def]; exact min_le_left _ _

/-- Upper bound `sgdEta x y ε i w ≤ (sampleLoss (x i) (y i) w)⁻¹`. -/
theorem sgdEta_le_inv_loss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ε : ℝ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    sgdEta x y ε i w ≤ (sampleLoss (x i) (y i) w)⁻¹ := by rw [sgdEta_def]; exact min_le_right _ _

/-- Adaptive SGD iterate sequence `\w_{t+1} = \w_t - \eta_t \nabla \mathcal{L}_{i_t}(\w_t)`. -/
@[nolint defsWithUnderscore]
def sgdIterate {Ω : Type*} {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ε : ℝ) (idx : ℕ → Ω → Fin n) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => w₀
  | t + 1, ω =>
      let w := sgdIterate x y ε idx w₀ t ω
      w - sgdEta x y ε (idx t ω) w • sampleLossGrad (x (idx t ω)) (y (idx t ω)) w

/-- Base case of `sgdIterate`: the time-`0` iterate equals `w₀`. -/
@[simp]
theorem sgdIterate_zero {Ω : Type*} {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) (idx : ℕ → Ω → Fin n) (w₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sgdIterate x y ε idx w₀ 0 ω = w₀ := by unfold sgdIterate; rfl

/-- Recursion equation for `sgdIterate` at step `t + 1`. -/
theorem sgdIterate_succ {Ω : Type*} {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) (idx : ℕ → Ω → Fin n) (w₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    sgdIterate x y ε idx w₀ (t + 1) ω =
      sgdIterate x y ε idx w₀ t ω -
        sgdEta x y ε (idx t ω) (sgdIterate x y ε idx w₀ t ω) •
          sampleLossGrad (x (idx t ω)) (y (idx t ω)) (sgdIterate x y ε idx w₀ t ω) := by
  conv_lhs => unfold sgdIterate

/-- Each single-sample adaptive SGD update step has Euclidean norm at most `1`. -/
theorem norm_sgdStep_le_one {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    ‖sgdEta x y ε i w • sampleLossGrad (x i) (y i) w‖ ≤ 1 := by
  have hη0 := sgdEta_nonneg x y hε i w
  have hη_le := sgdEta_le_inv_loss x y ε i w
  have hgrad := norm_sampleLossGrad_le_sampleLoss (hy i) (hx i) w
  have hloss := sampleLoss_pos (x i) (y i) w
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0]
  calc
    sgdEta x y ε i w * ‖sampleLossGrad (x i) (y i) w‖
      ≤ (sampleLoss (x i) (y i) w)⁻¹ * sampleLoss (x i) (y i) w :=
        mul_le_mul hη_le hgrad (norm_nonneg _) (inv_nonneg.2 hloss.le)
    _ = 1 := inv_mul_cancel₀ hloss.ne'

/-- Linear-in-time uniform norm bound `‖sgdIterate x y ε idx w₀ t ω‖ ≤ ‖w₀‖ + t`. -/
theorem norm_sgdIterate_le {Ω : Type*} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (idx : ℕ → Ω → Fin n) (w₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    ‖sgdIterate x y ε idx w₀ t ω‖ ≤ ‖w₀‖ + t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [sgdIterate_succ, Nat.cast_succ]
      calc
        ‖sgdIterate x y ε idx w₀ t ω -
            sgdEta x y ε (idx t ω) (sgdIterate x y ε idx w₀ t ω) •
              sampleLossGrad (x (idx t ω)) (y (idx t ω)) (sgdIterate x y ε idx w₀ t ω)‖
          ≤ ‖sgdIterate x y ε idx w₀ t ω‖ +
              ‖sgdEta x y ε (idx t ω) (sgdIterate x y ε idx w₀ t ω) •
                sampleLossGrad (x (idx t ω)) (y (idx t ω)) (sgdIterate x y ε idx w₀ t ω)‖ :=
            norm_sub_le _ _
        _ ≤ (‖w₀‖ + t) + 1 :=
            add_le_add ih (norm_sgdStep_le_one hy hx hε (idx t ω) (sgdIterate x y ε idx w₀ t ω))
        _ = ‖w₀‖ + ((t : ℝ) + 1) := by ring

private lemma measurable_eval_idx_with {Ω β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace β] {n : ℕ} {idx : Ω → Fin n} (hidx : Measurable[m] idx)
    {F : Ω → Fin n → β} (hF : ∀ j, Measurable[m] (fun ω ↦ F ω j)) :
    Measurable[m] (fun ω ↦ F ω (idx ω)) := by
  intro s hs
  have heq : (fun ω ↦ F ω (idx ω)) ⁻¹' s =
      ⋃ j : Fin n, ({ω | idx ω = j} ∩ (fun ω ↦ F ω j) ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion (m := m) fun j ↦
    (hidx (measurableSet_singleton j)).inter (hF j hs)

private lemma continuous_sgdStep {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ε : ℝ) (j : Fin n) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      w - sgdEta x y ε j w • sampleLossGrad (x j) (y j) w) := by
  have heta : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ sgdEta x y ε j w) := by
    have heq : (fun w ↦ sgdEta x y ε j w) =
        fun w ↦ min ε⁻¹ (sampleLoss (x j) (y j) w)⁻¹ :=
      funext fun w ↦ sgdEta_def x y ε j w
    rw [heq]
    exact continuous_const.min
      ((continuous_sampleLoss (x j) (y j)).inv₀ fun w ↦ (sampleLoss_pos (x j) (y j) w).ne')
  exact continuous_id.sub (heta.smul (continuous_sampleLossGrad (x j) (y j)))

/-- The adaptive SGD iterate process is adapted to the shifted canonical filtration
`shiftedFiltration idx hidx`. -/
theorem adapted_sgdIterate {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    Adapted (shiftedFiltration idx hidx) (sgdIterate x y ε idx w₀) := by
  intro t
  induction t with
  | zero =>
      have h0 : sgdIterate x y ε idx w₀ 0 = fun _ ↦ w₀ := funext (sgdIterate_zero x y ε idx w₀)
      rw [h0]
      exact measurable_const
  | succ t ih =>
      have hsucc : sgdIterate x y ε idx w₀ (t + 1) =
          fun ω ↦ (fun j v ↦ v - sgdEta x y ε j v • sampleLossGrad (x j) (y j) v)
            (idx t ω) (sgdIterate x y ε idx w₀ t ω) :=
        funext (sgdIterate_succ x y ε idx w₀ t)
      rw [hsucc]
      refine measurable_eval_idx_with (m := shiftedFiltration idx hidx (t + 1))
        (β := EuclideanSpace ℝ (Fin d))
        (F := fun ω j ↦ sgdIterate x y ε idx w₀ t ω -
          sgdEta x y ε j (sgdIterate x y ε idx w₀ t ω) •
            sampleLossGrad (x j) (y j) (sgdIterate x y ε idx w₀ t ω))
        (shiftedFiltration_apply_le idx hidx (Nat.lt_succ_self t)) fun j ↦ ?_
      exact (continuous_sgdStep x y ε j).measurable.comp
        (ih.mono ((shiftedFiltration idx hidx).mono (Nat.le_succ t)) le_rfl)

/-- Every adaptive SGD iterate `sgdIterate x y ε idx w₀ t` is ambient-measurable. -/
theorem measurable_sgdIterate {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (sgdIterate x y ε idx w₀ t) :=
  (adapted_sgdIterate x y ε hidx w₀ t).mono ((shiftedFiltration idx hidx).le t) le_rfl

/-- Hitting time `\tau = \inf \{t \ge 0 : \mathcal{L}(w_t) \le \varepsilon\}`. -/
@[nolint defsWithUnderscore]
def sgdTau {Ω : Type*} {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ε : ℝ) (idx : ℕ → Ω → Fin n) (w₀ : EuclideanSpace ℝ (Fin d)) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter (sgdIterate x y ε idx w₀) {v | logisticLoss x y v ≤ ε} 0

/-- Unfolding equation for the hitting time `sgdTau`. -/
theorem sgdTau_def {Ω : Type*} {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ε : ℝ) (idx : ℕ → Ω → Fin n) (w₀ : EuclideanSpace ℝ (Fin d)) :
    sgdTau x y ε idx w₀ =
      MeasureTheory.hittingAfter (sgdIterate x y ε idx w₀) {v | logisticLoss x y v ≤ ε} 0 := by
  unfold sgdTau
  rfl

/-- The hitting time `sgdTau` is a stopping time with respect to `shiftedFiltration idx hidx`. -/
theorem isStoppingTime_sgdTau {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    IsStoppingTime (shiftedFiltration idx hidx) (sgdTau x y ε idx w₀) := by
  have hs : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | logisticLoss x y v ≤ ε} :=
    (isClosed_le (continuous_logisticLoss x y) continuous_const).measurableSet
  intro t
  have heq : {ω | sgdTau x y ε idx w₀ ω ≤ t} =
      ⋃ j ∈ Set.Icc 0 t, (sgdIterate x y ε idx w₀ j) ⁻¹' {v | logisticLoss x y v ≤ ε} := by
    ext ω
    simp only [sgdTau_def, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_Icc,
      exists_prop]
    exact MeasureTheory.hittingAfter_le_iff
  exact heq ▸ MeasurableSet.iUnion (m := shiftedFiltration idx hidx t) fun j ↦
    MeasurableSet.iUnion (m := shiftedFiltration idx hidx t) fun hj ↦
      (shiftedFiltration idx hidx).mono hj.2 _ (adapted_sgdIterate x y ε hidx w₀ j hs)

/-- Strictly before the hitting time `sgdTau`, the empirical logistic loss strictly exceeds `ε`. -/
theorem lt_sgdTau_imp_eps_lt_logisticLoss {Ω : Type*} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {ε : ℝ}
    {idx : ℕ → Ω → Fin n} {w₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ} {ω : Ω}
    (hlt : (t : WithTop ℕ) < sgdTau x y ε idx w₀ ω) :
    ε < logisticLoss x y (sgdIterate x y ε idx w₀ t ω) := by
  rw [sgdTau_def] at hlt
  have hnot := MeasureTheory.notMem_of_lt_hittingAfter hlt (Nat.zero_le t)
  simpa using hnot

/-- If the initial iterate `w₀` already satisfies `logisticLoss x y w₀ ≤ ε`, then `sgdTau`
equals `0` everywhere. -/
theorem sgdTau_eq_zero_of_logisticLoss_le {Ω : Type*} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {ε : ℝ}
    (idx : ℕ → Ω → Fin n) {w₀ : EuclideanSpace ℝ (Fin d)}
    (h0 : logisticLoss x y w₀ ≤ ε) (ω : Ω) :
    sgdTau x y ε idx w₀ ω = 0 := by
  rw [sgdTau_def]
  have hmem : sgdIterate x y ε idx w₀ 0 ω ∈ {v | logisticLoss x y v ≤ ε} := by
    simpa [sgdIterate_zero] using h0
  have hle : MeasureTheory.hittingAfter (sgdIterate x y ε idx w₀)
      {v | logisticLoss x y v ≤ ε} 0 ω ≤ (0 : ℕ) :=
    MeasureTheory.hittingAfter_le_of_mem le_rfl hmem
  exact le_antisymm hle (MeasureTheory.le_hittingAfter ω)

private lemma norm_stoppedProcess_sgdIterate_le {Ω : Type*} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (idx : ℕ → Ω → Fin n) (w₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    ‖stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) t ω‖ ≤ ‖w₀‖ + t := by
  have hk_le : (min (t : WithTop ℕ) (sgdTau x y ε idx w₀ ω)).untopA ≤ t :=
    WithTop.untopA_le (by rw [Nat.cast_withTop t]; exact min_le_left _ _)
  have hle := norm_sgdIterate_le hy hx hε idx w₀
    ((min (t : WithTop ℕ) (sgdTau x y ε idx w₀ ω)).untopA) ω
  exact hle.trans (add_le_add le_rfl (Nat.cast_le.2 hk_le))

private lemma stronglyMeasurable_stopped_sgdIterate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ε : ℝ)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    StronglyMeasurable[shiftedFiltration idx hidx t]
      (stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) t) :=
  ((adapted_sgdIterate x y ε hidx w₀).stronglyAdapted.stoppedProcess_of_discrete
    (isStoppingTime_sgdTau x y ε hidx w₀) t)

private lemma stronglyMeasurable_sq_dist_of_measurable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable[m] v)
    (u : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable[m] (fun ω ↦ ‖v ω - u‖ ^ 2) :=
  (((continuous_id.sub continuous_const).norm.pow 2).measurable.comp hv).stronglyMeasurable

private lemma integrable_sq_dist_sgdIterate {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsFiniteMeasure P]
    (w₀ u : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ ‖sgdIterate x y ε idx w₀ t ω - u‖ ^ 2) P := by
  have hsm := (stronglyMeasurable_sq_dist_of_measurable
    (adapted_sgdIterate x y ε hidx w₀ t) u).mono ((shiftedFiltration idx hidx).le t)
  refine Integrable.of_bound hsm.aestronglyMeasurable ((‖w₀‖ + t + ‖u‖) ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  have hnorm : ‖sgdIterate x y ε idx w₀ t ω - u‖ ≤ ‖w₀‖ + t + ‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sgdIterate_le hy hx hε idx w₀ t ω) le_rfl)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma integrable_sq_dist_stopped_sgdIterate {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsFiniteMeasure P]
    (w₀ u : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable
      (fun ω ↦ ‖stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) t ω - u‖ ^ 2)
      P := by
  have hmeas : Measurable (stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) t) :=
    (stronglyMeasurable_stopped_sgdIterate x y ε hidx w₀ t).measurable.mono
      ((shiftedFiltration idx hidx).le t) le_rfl
  have hsm := stronglyMeasurable_sq_dist_of_measurable hmeas u
  refine Integrable.of_bound hsm.aestronglyMeasurable ((‖w₀‖ + t + ‖u‖) ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  have hnorm :
      ‖stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) t ω - u‖ ≤
        ‖w₀‖ + t + ‖u‖ :=
    (norm_sub_le _ _).trans
      (add_le_add (norm_stoppedProcess_sgdIterate_le hy hx hε idx w₀ t ω) le_rfl)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-! ### One-Step, Pre-Stopping, and Stopped-Process Drift Bounds -/

private lemma sgdStep_sq_dist_le {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (i : Fin n) (v u : EuclideanSpace ℝ (Fin d)) :
    ‖(v - sgdEta x y ε i v • sampleLossGrad (x i) (y i) v) - u‖ ^ 2 ≤
      ‖v - u‖ ^ 2 - min (sampleLoss (x i) (y i) v / ε) 1 +
        (2 / ε) * sampleLoss (x i) (y i) u := by
  let η := sgdEta x y ε i v
  let g := sampleLossGrad (x i) (y i) v
  have hη0 : 0 ≤ η := sgdEta_nonneg x y hε.le i v
  have hloss_pos : 0 < sampleLoss (x i) (y i) v := sampleLoss_pos (x i) (y i) v
  have hexpand : ‖(v - η • g) - u‖ ^ 2 =
      ‖v - u‖ ^ 2 - 2 * η * ⟪g, v - u⟫ + η ^ 2 * ‖g‖ ^ 2 := by
    have hsub : (v - η • g) - u = (v - u) - η • g := by abel
    rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (v - u) g, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hη0, mul_pow]
    ring
  have hconv : sampleLoss (x i) (y i) v - sampleLoss (x i) (y i) u ≤ ⟪g, v - u⟫ := by
    have hc := sampleLoss_add_inner_le (x i) (y i) v u
    rw [show u - v = -(v - u) by abel, inner_neg_right] at hc
    linarith
  have hηL_le : η * sampleLoss (x i) (y i) v ≤ 1 := by
    calc
      η * sampleLoss (x i) (y i) v ≤ (sampleLoss (x i) (y i) v)⁻¹ * sampleLoss (x i) (y i) v :=
        mul_le_mul_of_nonneg_right (sgdEta_le_inv_loss x y ε i v) hloss_pos.le
      _ = 1 := inv_mul_cancel₀ hloss_pos.ne'
  have hηL_sq : η ^ 2 * ‖g‖ ^ 2 ≤ η * sampleLoss (x i) (y i) v := by
    have hgrad_sq : ‖g‖ ^ 2 ≤ sampleLoss (x i) (y i) v ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg g) (norm_sampleLossGrad_le_sampleLoss (hy i) (hx i) v) 2
    have h1 : η ^ 2 * ‖g‖ ^ 2 ≤ (η * sampleLoss (x i) (y i) v) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg η)
    have h0 : 0 ≤ η * sampleLoss (x i) (y i) v := mul_nonneg hη0 hloss_pos.le
    exact h1.trans (by nlinarith)
  have hηL_eq : η * sampleLoss (x i) (y i) v = min (sampleLoss (x i) (y i) v / ε) 1 := by
    dsimp only [η]
    rw [sgdEta_def, min_mul_of_nonneg _ _ hloss_pos.le, inv_mul_cancel₀ hloss_pos.ne',
      inv_mul_eq_div]
  have hcomp : 2 * η * sampleLoss (x i) (y i) u ≤ (2 / ε) * sampleLoss (x i) (y i) u := by
    have h1 : 2 * η ≤ 2 / ε :=
      (mul_le_mul_of_nonneg_left (sgdEta_le_inv_eps x y ε i v) zero_le_two).trans_eq
        (div_eq_mul_inv 2 ε).symm
    exact mul_le_mul_of_nonneg_right h1 (sampleLoss_nonneg (x i) (y i) u)
  have hinner_term : -2 * η * ⟪g, v - u⟫ ≤
      -2 * η * (sampleLoss (x i) (y i) v - sampleLoss (x i) (y i) u) := by
    have h := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 2 * η)
    linarith
  calc
    ‖(v - η • g) - u‖ ^ 2
      = ‖v - u‖ ^ 2 - 2 * η * ⟪g, v - u⟫ + η ^ 2 * ‖g‖ ^ 2 := hexpand
    _ ≤ ‖v - u‖ ^ 2 - 2 * η * (sampleLoss (x i) (y i) v - sampleLoss (x i) (y i) u) +
          η * sampleLoss (x i) (y i) v := by linarith
    _ = ‖v - u‖ ^ 2 - min (sampleLoss (x i) (y i) v / ε) 1 +
          2 * η * sampleLoss (x i) (y i) u := by rw [← hηL_eq]; ring
    _ ≤ ‖v - u‖ ^ 2 - min (sampleLoss (x i) (y i) v / ε) 1 +
          (2 / ε) * sampleLoss (x i) (y i) u := by linarith

/-- Pathwise one-step squared-distance descent inequality for adaptive SGD relative to an
arbitrary comparator `u`. -/
theorem sgd_onestep_sq_dist_le {Ω : Type*} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (idx : ℕ → Ω → Fin n) (w₀ u : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    ‖sgdIterate x y ε idx w₀ (t + 1) ω - u‖ ^ 2 ≤
      ‖sgdIterate x y ε idx w₀ t ω - u‖ ^ 2 -
        min (sampleLoss (x (idx t ω)) (y (idx t ω)) (sgdIterate x y ε idx w₀ t ω) / ε) 1 +
        (2 / ε) * sampleLoss (x (idx t ω)) (y (idx t ω)) u := by
  rw [sgdIterate_succ]
  exact sgdStep_sq_dist_le hy hx hε (idx t ω) (sgdIterate x y ε idx w₀ t ω) u

/-- One-step conditional expectation inequality for the squared distance `‖w_{t+1} - u‖²` given
the shifted canonical σ-algebra `\mathcal{F}_t`. -/
theorem sgd_onestep_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {ε : ℝ} (hε : 0 < ε) (w₀ u : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    P[fun ω ↦ ‖sgdIterate x y ε idx w₀ (t + 1) ω - u‖ ^ 2 | shiftedFiltration idx hidx t] ≤ᵐ[P]
      fun ω ↦ ‖sgdIterate x y ε idx w₀ t ω - u‖ ^ 2 -
        P[fun ω' ↦ min (sampleLoss (x (idx t ω')) (y (idx t ω'))
            (sgdIterate x y ε idx w₀ t ω') / ε) 1 | shiftedFiltration idx hidx t] ω +
        (2 / ε) * logisticLoss x y u := by
  let ℱ := shiftedFiltration idx hidx
  let w := sgdIterate x y ε idx w₀
  let A : Ω → ℝ := fun ω ↦ ‖w (t + 1) ω - u‖ ^ 2
  let B : Ω → ℝ := fun ω ↦ ‖w t ω - u‖ ^ 2
  let C : Ω → ℝ := fun ω ↦ min (sampleLoss (x (idx t ω)) (y (idx t ω)) (w t ω) / ε) 1
  let D : Ω → ℝ := fun ω ↦ (2 / ε) * sampleLoss (x (idx t ω)) (y (idx t ω)) u
  have hA_int : Integrable A P := integrable_sq_dist_sgdIterate hy hx hε.le hidx w₀ u (t + 1)
  have hB_int : Integrable B P := integrable_sq_dist_sgdIterate hy hx hε.le hidx w₀ u t
  have hB_sm : StronglyMeasurable[ℱ t] B :=
    stronglyMeasurable_sq_dist_of_measurable (adapted_sgdIterate x y ε hidx w₀ t) u
  have hC_meas : Measurable C := by
    have hloss : Measurable (fun ω ↦ sampleLoss (x (idx t ω)) (y (idx t ω)) (w t ω)) :=
      measurable_eval_idx_with (hidx t) fun j ↦
        (measurable_sampleLoss (x j) (y j)).comp (measurable_sgdIterate x y ε hidx w₀ t)
    exact (hloss.div_const ε).min measurable_const
  have hC_int : Integrable C P :=
    Integrable.of_bound hC_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      have h0 : 0 ≤ C ω := le_min (div_nonneg (sampleLoss_nonneg _ _ _) hε.le) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact min_le_right _ _)
  have hD_meas : Measurable D :=
    (measurable_of_finite (fun j : Fin n ↦ (2 / ε) * sampleLoss (x j) (y j) u)).comp (hidx t)
  have hD_int : Integrable D P :=
    Integrable.of_bound hD_meas.aestronglyMeasurable ((2 / ε) * (Real.log 2 + ‖u‖))
      (Eventually.of_forall fun ω ↦ by
        have h0 : 0 ≤ D ω := mul_nonneg (div_nonneg zero_le_two hε.le) (sampleLoss_nonneg _ _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left
          (sampleLoss_le_log_two_add_norm (hy (idx t ω)) (hx (idx t ω)) u)
          (div_nonneg zero_le_two hε.le))
  have hmono : P[A | ℱ t] ≤ᵐ[P] P[fun ω ↦ B ω - C ω + D ω | ℱ t] :=
    condExp_mono hA_int ((hB_int.sub hC_int).add hD_int)
      (Eventually.of_forall (sgd_onestep_sq_dist_le hy hx hε idx w₀ u t))
  have hlin : P[fun ω ↦ B ω - C ω + D ω | ℱ t] =ᵐ[P] (P[B | ℱ t] - P[C | ℱ t]) + P[D | ℱ t] :=
    (condExp_add (hB_int.sub hC_int) hD_int (ℱ t)).trans
      (EventuallyEq.add (condExp_sub hB_int hC_int (ℱ t)) EventuallyEq.rfl)
  have hB_eq : P[B | ℱ t] = B := condExp_of_stronglyMeasurable (ℱ.le t) hB_sm hB_int
  have hD_eq : P[D | ℱ t] =ᵐ[P] fun _ ↦ (2 / ε) * logisticLoss x y u := by
    have hcond := condExp_eval_idx_eq_avg hidx hindep hunif t
      (g := fun _ j ↦ (2 / ε) * sampleLoss (x j) (y j) u)
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ integrable_const _)
    filter_upwards [hcond] with ω hω
    change P[fun ω' ↦ (2 / ε) * sampleLoss (x (idx t ω')) (y (idx t ω')) u | ℱ t] ω = _
    rw [hω, logisticLoss_def, ← Finset.mul_sum]; ring
  filter_upwards [hmono, hlin, hD_eq] with ω h1 h2 h3
  have hrhs : P[fun ω' ↦ B ω' - C ω' + D ω' | ℱ t] ω = B ω - P[C | ℱ t] ω + P[D | ℱ t] ω := by
    simpa [hB_eq, Pi.add_apply, Pi.sub_apply] using h2
  linarith

/-- On the pre-stopping event `{t < τ}`, any comparator `u` with `logisticLoss x y u ≤ ε / (4n)`
induces conditional drift at least `(2n)⁻¹` per step. -/
theorem sgd_drift_on_pre_stop {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {ε : ℝ} (hε : 0 < ε) (w₀ : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : logisticLoss x y u ≤ ε / (4 * n)) (t : ℕ) :
    ∀ᵐ ω ∂P, (t : WithTop ℕ) < sgdTau x y ε idx w₀ ω →
      P[fun ω' ↦ ‖sgdIterate x y ε idx w₀ (t + 1) ω' - u‖ ^ 2 | shiftedFiltration idx hidx t] ω ≤
        ‖sgdIterate x y ε idx w₀ t ω - u‖ ^ 2 - (2 * (n : ℝ))⁻¹ := by
  have hone := sgd_onestep_condExp_le hy hx hidx hindep hunif hε w₀ u t
  have hmin := condExp_min_sampleLoss_div_ge hn hidx hindep hunif
    (isStoppingTime_sgdTau x y ε hidx w₀) x y hε t (sgdIterate x y ε idx w₀)
    (adapted_sgdIterate x y ε hidx w₀ t) fun _ hlt ↦ lt_sgdTau_imp_eps_lt_logisticLoss hlt
  have hcomp : (2 / ε) * logisticLoss x y u ≤ (2 * (n : ℝ))⁻¹ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc
      (2 / ε) * logisticLoss x y u ≤ (2 / ε) * (ε / (4 * n)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (2 * (n : ℝ))⁻¹ := by field_simp [hε.ne', hn_pos.ne']; norm_num
  filter_upwards [hone, hmin] with ω hω1 hω2 hlt
  simp only [hlt, ↓reduceIte] at hω2
  have hn_eq : (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ - (2 * (n : ℝ))⁻¹ := by rw [mul_inv]; ring
  linarith

/-- Stopped-process conditional drift inequality for the squared distance `‖w_{t ∧ τ} - u‖²`
with per-step decrease `(2n)⁻¹` on `{t < τ}`. -/
theorem sgd_stopped_drift_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {ε : ℝ} (hε : 0 < ε) (w₀ : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : logisticLoss x y u ≤ ε / (4 * n)) (t : ℕ) :
    ∀ᵐ ω ∂P,
      P[fun ω' ↦
          ‖stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) (t + 1) ω' - u‖ ^ 2 |
          shiftedFiltration idx hidx t] ω ≤
        ‖stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) t ω - u‖ ^ 2 -
          (if (t : WithTop ℕ) < sgdTau x y ε idx w₀ ω then (2 * (n : ℝ))⁻¹ else 0) := by
  let ℱ := shiftedFiltration idx hidx
  let w := sgdIterate x y ε idx w₀
  let τ := sgdTau x y ε idx w₀
  let wBar := stoppedProcess w τ
  let S : Set Ω := {ω | (t : WithTop ℕ) < τ ω}
  let indS : Ω → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  let indSc : Ω → ℝ := Sᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hS_meas : MeasurableSet[ℱ t] S := (isStoppingTime_sgdTau x y ε hidx w₀).measurableSet_gt t
  let F1 : Ω → ℝ := fun ω ↦ ‖w (t + 1) ω - u‖ ^ 2
  let F0 : Ω → ℝ := fun ω ↦ ‖wBar t ω - u‖ ^ 2
  have hF1_int : Integrable F1 P := integrable_sq_dist_sgdIterate hy hx hε.le hidx w₀ u (t + 1)
  have hF0_int : Integrable F0 P := integrable_sq_dist_stopped_sgdIterate hy hx hε.le hidx w₀ u t
  have hF0_sm : StronglyMeasurable[ℱ t] F0 :=
    stronglyMeasurable_sq_dist_of_measurable
      (stronglyMeasurable_stopped_sgdIterate x y ε hidx w₀ t).measurable u
  have hsplit : (fun ω ↦ ‖wBar (t + 1) ω - u‖ ^ 2) = indS * F1 + indSc * F0 := by
    ext ω
    simp only [Pi.add_apply, Pi.mul_apply, F1, F0]
    by_cases hω : (t : WithTop ℕ) < τ ω
    · have hsucc_le : ((t + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
        cases hτw : τ ω with
        | top => simp
        | coe k => rw [hτw] at hω; exact WithTop.coe_le_coe.2 (WithTop.coe_lt_coe.1 hω)
      have hwBar_succ : wBar (t + 1) ω = w (t + 1) ω := stoppedProcess_eq_of_le hsucc_le
      have hmem : ω ∈ S := hω
      dsimp only [indS, indSc]
      rw [hwBar_succ, Set.indicator_of_mem hmem, Set.indicator_of_notMem (not_not.2 hmem),
        one_mul, zero_mul, add_zero]
    · have hle_t : τ ω ≤ (t : WithTop ℕ) := not_lt.1 hω
      have hle_succ : τ ω ≤ ((t + 1 : ℕ) : WithTop ℕ) :=
        hle_t.trans (WithTop.coe_le_coe.2 (Nat.le_succ t))
      have hwBar_t : wBar t ω = w (τ ω).untopA ω := stoppedProcess_eq_of_ge hle_t
      have hwBar_succ : wBar (t + 1) ω = w (τ ω).untopA ω := stoppedProcess_eq_of_ge hle_succ
      have hnot : ω ∉ S := hω
      dsimp only [indS, indSc]
      rw [hwBar_t, hwBar_succ, Set.indicator_of_notMem hnot, Set.indicator_of_mem hnot,
        zero_mul, one_mul, zero_add]
  have hindS_F1_int : Integrable (indS * F1) P := by
    rw [show indS * F1 = S.indicator F1 by ext ω; by_cases hω : ω ∈ S <;> simp [indS, hω]]
    exact hF1_int.indicator (ℱ.le t S hS_meas)
  have hindSc_F0_int : Integrable (indSc * F0) P := by
    rw [show indSc * F0 = Sᶜ.indicator F0 by ext ω; by_cases hω : ω ∈ S <;> simp [indSc, hω]]
    exact hF0_int.indicator (ℱ.le t Sᶜ hS_meas.compl)
  have hadd : P[fun ω' ↦ ‖wBar (t + 1) ω' - u‖ ^ 2 | ℱ t] =ᵐ[P]
      P[indS * F1 | ℱ t] + P[indSc * F0 | ℱ t] :=
    hsplit ▸ condExp_add hindS_F1_int hindSc_F0_int (ℱ t)
  have hpull1 := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_const.indicator hS_meas) hindS_F1_int hF1_int
  have hpull0 := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_const.indicator hS_meas.compl) hindSc_F0_int hF0_int
  have hF0_cond : P[F0 | ℱ t] = F0 := condExp_of_stronglyMeasurable (ℱ.le t) hF0_sm hF0_int
  have hdrift := sgd_drift_on_pre_stop hn hy hx hidx hindep hunif hε w₀ hu t
  filter_upwards [hadd, hpull1, hpull0, hdrift] with ω hω_add hω1 hω0 hω_drift
  have hval : P[fun ω' ↦ ‖wBar (t + 1) ω' - u‖ ^ 2 | ℱ t] ω =
      indS ω * P[F1 | ℱ t] ω + indSc ω * F0 ω := by
    have := hω_add
    rw [Pi.add_apply, hω1, hω0, Pi.mul_apply, Pi.mul_apply, hF0_cond] at this
    exact this
  rw [hval]
  by_cases hω : (t : WithTop ℕ) < sgdTau x y ε idx w₀ ω
  · have hwBar_t : stoppedProcess (sgdIterate x y ε idx w₀) (sgdTau x y ε idx w₀) t ω =
        sgdIterate x y ε idx w₀ t ω := stoppedProcess_eq_of_le (le_of_lt hω)
    have hite :
        (if (t : WithTop ℕ) < sgdTau x y ε idx w₀ ω then (2 * (n : ℝ))⁻¹ else 0) =
          (2 * (n : ℝ))⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd hω h
    dsimp only [indS, indSc]
    rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (not_not.2 hω), one_mul, zero_mul,
      add_zero, hite]
    simpa only [F0, wBar, w, τ, hwBar_t] using hω_drift hω
  · have hite :
        (if (t : WithTop ℕ) < sgdTau x y ε idx w₀ ω then (2 * (n : ℝ))⁻¹ else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hω
    dsimp only [indS, indSc]
    rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_mul, one_mul, zero_add,
      hite, sub_zero]

/-! ### Stopping-Time Finiteness, Expectation, and Tail Bounds -/

private lemma sgd_comparator_exists {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 4 * n) :
    ∃ u : EuclideanSpace ℝ (Fin d),
      logisticLoss x y u ≤ ε / (4 * n) ∧ ‖u‖ ^ 2 = Real.log (4 * n / ε) ^ 2 / γ ^ 2 := by
  rw [isSeparableMargin_iff] at hsep
  obtain ⟨wStar, hwStar⟩ := hsep
  have hγ : 0 < γ := by rw [isLinearlySeparableWith_iff] at hwStar; exact hwStar.1
  have hwNorm : ‖wStar‖ = 1 := by rw [isLinearlySeparableWith_iff] at hwStar; exact hwStar.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hratio_gt : 1 < 4 * (n : ℝ) / ε := (one_lt_div hε).2 hε_lt
  have hβ : 0 < Real.log (4 * (n : ℝ) / ε) := Real.log_pos hratio_gt
  let u : EuclideanSpace ℝ (Fin d) := (Real.log (4 * (n : ℝ) / ε) / γ) • wStar
  refine ⟨u, ?_, ?_⟩
  · have hle := logisticLoss_smul_wStar_le hn hwStar hβ.le
    have hexp : Real.exp (-Real.log (4 * (n : ℝ) / ε)) = ε / (4 * n) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rwa [hexp] at hle
  · dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ.le hγ.le), hwNorm, mul_one,
      div_pow]

private lemma sgd_stopped_potential_drift {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 4 * n)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹) :
    ∃ D : ℕ → Ω → ℝ, (∀ t ω, 0 ≤ D t ω) ∧ (∀ t, Integrable (D t) P) ∧
      (∀ ω, D 0 ω = Real.log (4 * n / ε) ^ 2 / γ ^ 2) ∧
      ∀ t, ∀ᵐ ω ∂P, P[D (t + 1) | shiftedFiltration idx hidx t] ω ≤
        D t ω - (if (t : WithTop ℕ) < sgdTau x y ε idx 0 ω then (2 * (n : ℝ))⁻¹ else 0) := by
  obtain ⟨u, hu_loss, hu_norm⟩ := sgd_comparator_exists hn hsep hε hε_lt
  let wBar := stoppedProcess (sgdIterate x y ε idx 0) (sgdTau x y ε idx 0)
  refine ⟨fun t ω ↦ ‖wBar t ω - u‖ ^ 2, fun _ _ ↦ sq_nonneg _, fun t ↦
    integrable_sq_dist_stopped_sgdIterate hsep.label_pm_one hsep.norm_x_le hε.le hidx 0 u t,
    fun ω ↦ ?_,
    sgd_stopped_drift_le hn hsep.label_pm_one hsep.norm_x_le hidx hindep hunif hε 0 hu_loss⟩
  have hw0 : wBar 0 ω = (0 : EuclideanSpace ℝ (Fin d)) := by
    dsimp only [wBar]
    rw [stoppedProcess_eq_of_le (by rw [sgdTau_def]; exact MeasureTheory.le_hittingAfter ω),
      sgdIterate_zero]
  simp [hw0, hu_norm]

private lemma logisticLoss_zero_le_of_four_mul_n_le {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) {ε : ℝ} (hε : 4 * (n : ℝ) ≤ ε) :
    logisticLoss x y 0 ≤ ε := by
  rw [logisticLoss_zero hn]
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  linarith

/-- Almost sure finiteness of the adaptive SGD hitting time `sgdTau` under linear separability
and independent uniform sampling. -/
theorem sgd_stoppingTime_ae_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹) :
    ∀ᵐ ω ∂P, sgdTau x y ε idx 0 ω < ⊤ := by
  by_cases hε_lt : ε < 4 * n
  · obtain ⟨D, hD_nn, hD_int, _, hdrift⟩ :=
      sgd_stopped_potential_drift hn hsep hε hε_lt hidx hindep hunif
    exact telescoping_stoppingTime_ae_lt_top hD_nn hD_int (isStoppingTime_sgdTau x y ε hidx 0)
      (inv_pos.2 (mul_pos two_pos (Nat.cast_pos.2 hn))) hdrift
  · have h0 := logisticLoss_zero_le_of_four_mul_n_le hn x y (not_lt.1 hε_lt)
    refine Eventually.of_forall fun ω ↦ ?_
    rw [sgdTau_eq_zero_of_logisticLoss_le idx h0 ω]
    exact WithTop.coe_lt_top 0

/-- Integrability of the real-valued adaptive SGD hitting time `(sgdTau x y ε idx 0 ω).untopD 0`
under linear separability and independent uniform sampling. -/
theorem sgd_stoppingTime_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹) :
    Integrable (fun ω ↦ (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ)) P := by
  by_cases hε_lt : ε < 4 * n
  · obtain ⟨D, hD_nn, hD_int, _, hdrift⟩ :=
      sgd_stopped_potential_drift hn hsep hε hε_lt hidx hindep hunif
    exact telescoping_stoppingTime_integrable hD_nn hD_int (isStoppingTime_sgdTau x y ε hidx 0)
      (inv_pos.2 (mul_pos two_pos (Nat.cast_pos.2 hn))) hdrift
  · have h0 := logisticLoss_zero_le_of_four_mul_n_le hn x y (not_lt.1 hε_lt)
    have hzero : (fun ω ↦ (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ)) = fun _ ↦ 0 := by
      ext ω; rw [sgdTau_eq_zero_of_logisticLoss_le idx h0 ω]; simp
    rw [hzero]
    exact integrable_zero Ω ℝ P

/-- Expected stopping-time bound for adaptive SGD initialized at `0`:
`𝔼[τ] ≤ (2n / γ²) * (log (4n / ε))²`. -/
theorem sgd_stoppingTime_expectation_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹) :
    ∫ ω, (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ) ∂P ≤
      2 * (n : ℝ) / γ ^ 2 * Real.log (4 * n / ε) ^ 2 := by
  by_cases hε_lt : ε < 4 * n
  · obtain ⟨D, hD_nn, hD_int, hD0, hdrift⟩ :=
      sgd_stopped_potential_drift hn hsep hε hε_lt hidx hindep hunif
    have hle := telescoping_stoppingTime_integral_le hD_nn hD_int
      (isStoppingTime_sgdTau x y ε hidx 0)
      (inv_pos.2 (mul_pos two_pos (Nat.cast_pos.2 hn))) hdrift
    have hint0 : ∫ ω, D 0 ω ∂P = Real.log (4 * n / ε) ^ 2 / γ ^ 2 := by
      simp_rw [hD0]; simp
    rw [hint0, div_inv_eq_mul] at hle
    have hrhs : Real.log (4 * (n : ℝ) / ε) ^ 2 / γ ^ 2 * (2 * (n : ℝ)) =
        2 * (n : ℝ) / γ ^ 2 * Real.log (4 * (n : ℝ) / ε) ^ 2 := by ring
    rwa [hrhs] at hle
  · have h0 := logisticLoss_zero_le_of_four_mul_n_le hn x y (not_lt.1 hε_lt)
    have hzero : (fun ω ↦ (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ)) = fun _ ↦ 0 := by
      ext ω; rw [sgdTau_eq_zero_of_logisticLoss_le idx h0 ω]; simp
    rw [hzero, integral_zero]
    positivity

/-- High-probability finite hitting-time bound for adaptive SGD when `ε ≠ 4n`: with probability
at least `1 - δ`, `sgdTau` takes a finite value strictly less than
`δ⁻¹ * (2n / γ²) * (log (4n / ε))²`. -/
theorem sgd_stoppingTime_tail_prob_fin {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε) (hε_ne : ε ≠ 4 * n)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ∃ k : ℕ, sgdTau x y ε idx 0 ω = (k : WithTop ℕ) ∧
        (k : ℝ) < (1 / δ) * (2 * (n : ℝ) / γ ^ 2 * Real.log (4 * n / ε) ^ 2)} := by
  let B : ℝ := 2 * (n : ℝ) / γ ^ 2 * Real.log (4 * (n : ℝ) / ε) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hratio_pos : 0 < 4 * (n : ℝ) / ε := by positivity
  have hratio_ne : 4 * (n : ℝ) / ε ≠ 1 := fun heq ↦
    hε_ne ((div_eq_one_iff_eq hε.ne').1 heq).symm
  have hlog_ne : Real.log (4 * (n : ℝ) / ε) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hratio_pos hratio_ne
  have hB : 0 < B := mul_pos (div_pos (mul_pos two_pos hn_pos) (sq_pos_of_pos hsep.gamma_pos))
    (sq_pos_of_ne_zero hlog_ne)
  have htail := markov_stoppingTime_lt_tail
    (sgd_stoppingTime_ae_lt_top hn hsep hε hidx hindep hunif)
    (sgd_stoppingTime_integrable hn hsep hε hidx hindep hunif)
    hB hδ (sgd_stoppingTime_expectation_le hn hsep hε hidx hindep hunif)
  have hsub : {ω | sgdTau x y ε idx 0 ω < (Nat.ceil (B / δ) : WithTop ℕ)} ⊆
      {ω | ∃ k : ℕ, sgdTau x y ε idx 0 ω = (k : WithTop ℕ) ∧
        (k : ℝ) < (1 / δ) * B} := by
    intro ω hω
    change sgdTau x y ε idx 0 ω < (Nat.ceil (B / δ) : WithTop ℕ) at hω
    cases hτ : sgdTau x y ε idx 0 ω with
    | top => simp [hτ] at hω
    | coe k =>
        rw [hτ] at hω
        have hlt_k : (k : ℝ) < B / δ := Nat.lt_ceil.1 (WithTop.coe_lt_coe.1 hω)
        refine ⟨k, hτ, ?_⟩
        rwa [one_div_mul_eq_div]
  exact htail.trans (measure_mono hsub)

/-- High-probability strict tail bound on `(sgdTau x y ε idx 0 ω).untopD 0` for `ε ≠ 4n`. -/
theorem sgd_stoppingTime_tail_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε) (hε_ne : ε ≠ 4 * n)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ) <
        (1 / δ) * (2 * (n : ℝ) / γ ^ 2 * Real.log (4 * n / ε) ^ 2)} := by
  have hfin := sgd_stoppingTime_tail_prob_fin hn hsep hε hε_ne hidx hindep hunif hδ
  have hsub : {ω | ∃ k : ℕ, sgdTau x y ε idx 0 ω = (k : WithTop ℕ) ∧
        (k : ℝ) < (1 / δ) * (2 * (n : ℝ) / γ ^ 2 * Real.log (4 * n / ε) ^ 2)} ⊆
      {ω | (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ) <
        (1 / δ) * (2 * (n : ℝ) / γ ^ 2 * Real.log (4 * n / ε) ^ 2)} := by
    rintro ω ⟨k, hk, hlt⟩
    change (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ) < _
    have huntop : (k : WithTop ℕ).untopD 0 = k := rfl
    rw [hk, huntop]
    exact hlt
  exact hfin.trans (measure_mono hsub)

/-- Non-strict high-probability tail bound on `(sgdTau x y ε idx 0 ω).untopD 0`, valid for all
`0 < ε` including the boundary case `ε = 4n`. -/
theorem sgd_stoppingTime_tail_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n d : ℕ}
    (hn : 0 < n) {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (hsep : IsSeparableMargin x y γ) {ε : ℝ} (hε : 0 < ε)
    {idx : ℕ → Ω → Fin n} (hidx : ∀ s, Measurable (idx s))
    {P : Measure Ω} [IsProbabilityMeasure P] (hindep : iIndepFun idx P)
    (hunif : ∀ s j, P {ω | idx s ω = j} = (n : ℝ≥0∞)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ) ≤
        (1 / δ) * (2 * (n : ℝ) / γ ^ 2 * Real.log (4 * n / ε) ^ 2)} := by
  by_cases hε_eq : ε = 4 * n
  · have h0 := logisticLoss_zero_le_of_four_mul_n_le hn x y hε_eq.ge
    have huniv : {ω | (((sgdTau x y ε idx 0 ω).untopD 0 : ℕ) : ℝ) ≤
        (1 / δ) * (2 * (n : ℝ) / γ ^ 2 * Real.log (4 * n / ε) ^ 2)} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [sgdTau_eq_zero_of_logisticLoss_le idx h0 ω]
      simp [hε_eq]
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hlt := sgd_stoppingTime_tail_prob hn hsep hε hε_eq hidx hindep hunif hδ
    exact hlt.trans (measure_mono fun ω (hω : _ < _) ↦ hω.le)

end Papers.arxiv_2602_18946

end
end
