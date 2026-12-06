module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaquan Zhang, Caiyan Qin, Haoyu Bian,
   Libin Cai, Yi Lu, Chaoning Zhang, Wei Dong, Yuanfang Guo, Yang Yang, Heng Tao Shen,
   "Autoregression-Free Neural Operators for Time-Dependent PDEs", arXiv:2605.25413v3,
   https://arxiv.org/abs/2605.25413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25413.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.SpecificLimits.DiscreteGronwall

/-!
# Error Propagation Analysis for Autoregressive and Autoregression-Free Neural Operators

Formalization of Section 3 and Appendix B of *Autoregression-Free Neural Operators for
Time-Dependent PDEs* (`arXiv:2605.25413v3`):
* Section 3.1 & Appendix B.1: Assumption 1 (`IsAutoregressiveLipschitz`), Proposition 1
  (`autoregressive_rollout_error_le`, `autoregressive_rollout_error_le_gronwall`,
  `autoregressive_rollout_error_le_semigroup`, `autoregressive_rollout_error_le_uniform`), and
  Remark 1 (`autoregressive_homogeneous_tendsto_atTop`,
  `autoregressive_encoder_decoder_feedback_le`).
* Section 3.2 & Appendix B.2: Assumptions 2–3 (`IsLatentDynamicsLipschitz`,
  `IsDecoderLipschitz`), Proposition 2 (`latent_rollout_error_le`, `afno_physical_error_le`,
  `afno_physical_rollout_error_le`, `afno_physical_error_le_induced`), and Remark 2
  (`latent_amplification_le_exp_horizon`, `latent_amplification_ceil_div_le_exp`,
  `latent_amplification_tendsto_exp`).
* Appendix B.3: Assumptions 4–5 (`IsFairOneStepConsistency`, `HasBoundedLatentGain`),
  `cumulativeRolloutError`, and Proposition 3 (`afno_cumulative_error_le`,
  `afno_cumulative_error_isBigO`, `sum_Icc_one_nat_mul`, `fno_cumulative_error_isTheta`,
  `fno_cumulative_error_isEquivalent_and_isTheta`, `two_mul_gain_factor_pos`,
  `rollout_error_ratio_mul_le`, `rollout_error_ratio_ge`, `rollout_error_ratio_isOmega`,
  `rollout_error_ratio_isOmega_of_tendsto`, `rollout_error_ratio_isOmega_from_prop2`).

## Formalization Notes

* `rollout_error_ratio_ge`, `rollout_error_ratio_isOmega`,
  `rollout_error_ratio_isOmega_of_tendsto`, and `rollout_error_ratio_isOmega_from_prop2` guard
  division by zero via `0 < cumulativeRolloutError eA K` (or eventual positivity); the
  cross-multiplied comparison `rollout_error_ratio_mul_le` avoids division altogether.
* `afno_physical_rollout_error_le` states the general Proposition 2 bound for `z = Ψ^[k] z₀`;
  when specializing to `inducedLatentFlow Enc ΦStep Dec` along `z_k = Enc u_k`,
  `afno_physical_error_le_induced` retains the `Dec ∘ Enc` discrepancy unless exact inversion
  `Dec (Enc u') = u'` is assumed (`afno_physical_error_le_induced_exact`).
-/

public section

open scoped BigOperators Topology NNReal
open Set Filter

namespace Papers.arxiv_2605_25413

private theorem lipschitzOnWith_norm_sub_le {E E' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] {K : ℝ≥0} {s : Set E} {f : E → E'} (hf : LipschitzOnWith K f s)
    {u v : E} (hu : u ∈ s) (hv : v ∈ s) : ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := by
  simpa only [dist_eq_norm] using hf.dist_le_mul u hu v hv

private theorem discrete_recurrence_rollout_le (u b : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ k, u (k + 1) ≤ c * u k + b k) (t₀ n : ℕ) :
    u (t₀ + n) ≤ c ^ n * u t₀ + ∑ i ∈ Finset.range n, c ^ i * b (t₀ + (n - 1 - i)) := by
  have hgr := discrete_gronwall_prod_general (u := u) (b := b) (c := fun _ ↦ c)
    (n₀ := t₀) (fun k _ ↦ hu k) (fun _ _ ↦ hc) (Nat.le_add_right t₀ n)
  have hprod : ∏ _i ∈ Finset.Ico t₀ (t₀ + n), c = c ^ n := by
    rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hsum : ∑ k ∈ Finset.Ico t₀ (t₀ + n), b k * ∏ _i ∈ Finset.Ico (k + 1) (t₀ + n), c =
      ∑ i ∈ Finset.range n, c ^ i * b (t₀ + (n - 1 - i)) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [Finset.prod_const, Nat.card_Ico,
      show t₀ + n - (t₀ + (n - 1 - i) + 1) = i by omega, mul_comm]
  rw [hprod, hsum, mul_comm (u t₀) (c ^ n)] at hgr; exact hgr

private theorem finset_Icc_one_eq_Ico (K : ℕ) : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

private theorem finset_Icc_one_succ (K : ℕ) :
    Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-! ### Section 3.1 & Appendix B.1: Autoregressive Rollout Error Propagation -/

/-- Assumption 1 (`arxiv.tex:247-251, 1591-1596`): `F` is Lipschitz on `U` with `L_F > 0`. -/
@[nolint defsWithUnderscore]
def IsAutoregressiveLipschitz {E : Type*} [NormedAddCommGroup E] (U : Set E) (F : E → E)
    (L_F : ℝ≥0) : Prop := 0 < (L_F : ℝ) ∧ LipschitzOnWith L_F F U

/-- Characterization of `IsAutoregressiveLipschitz`. -/
theorem isAutoregressiveLipschitz_iff {E : Type*} [NormedAddCommGroup E] (U : Set E)
    (F : E → E) (L_F : ℝ≥0) :
    IsAutoregressiveLipschitz U F L_F ↔ 0 < (L_F : ℝ) ∧ LipschitzOnWith L_F F U := by rfl

/-- Pointwise norm Lipschitz bound on `U` from `IsAutoregressiveLipschitz`. -/
theorem IsAutoregressiveLipschitz.norm_sub_le {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F) {u v : E} (hu : u ∈ U)
    (hv : v ∈ U) : ‖F u - F v‖ ≤ (L_F : ℝ) * ‖u - v‖ :=
  lipschitzOnWith_norm_sub_le ((isAutoregressiveLipschitz_iff U F L_F).mp hF).2 hu hv

/-- Single-step autoregressive error recursion (`arxiv.tex:283-287, 1604-1607`). -/
theorem autoregressive_one_step_error_le {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F ΦStep : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F) {uHat u : ℕ → E}
    {k : ℕ} (huHat_mem : uHat k ∈ U) (hu_mem : u k ∈ U) (huHat_step : uHat (k + 1) = F (uHat k))
    (hu_step : u (k + 1) = ΦStep (u k)) :
    ‖rolloutError uHat u (k + 1)‖ ≤
      (L_F : ℝ) * ‖rolloutError uHat u k‖ + localApproxError F ΦStep u k := by
  rw [rolloutError_apply, huHat_step, hu_step, localApproxError_apply, rolloutError_apply,
    ← sub_add_sub_cancel (F (uHat k)) (F (u k)) (ΦStep (u k))]
  exact (norm_add_le _ _).trans (add_le_add (hF.norm_sub_le huHat_mem hu_mem) le_rfl)

private theorem autoregressive_one_step_iterate_le {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F ΦStep : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F)
    (hF_maps : MapsTo F U U) (hΦ_maps : MapsTo ΦStep U U) {uHat₀ u₀ : E} (huHat₀ : uHat₀ ∈ U)
    (hu₀ : u₀ ∈ U) (k : ℕ) :
    ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) (k + 1)‖ ≤
      (L_F : ℝ) * ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) k‖ +
        localApproxError F ΦStep (rolloutIterate ΦStep u₀) k :=
  autoregressive_one_step_error_le hF
    (by rw [rolloutIterate_apply]; exact hF_maps.iterate k huHat₀)
    (by rw [rolloutIterate_apply]; exact hΦ_maps.iterate k hu₀)
    (rolloutIterate_succ F uHat₀ k) (rolloutIterate_succ ΦStep u₀ k)

/-- Proposition 1 (`arxiv.tex:253-267, 1598-1616`): multi-step autoregressive rollout bound. -/
theorem autoregressive_rollout_error_le {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F ΦStep : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F)
    (hF_maps : MapsTo F U U) (hΦ_maps : MapsTo ΦStep U U) {uHat₀ u₀ : E} (huHat₀ : uHat₀ ∈ U)
    (hu₀ : u₀ ∈ U) (t₀ n : ℕ) :
    ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) (t₀ + n)‖ ≤
      (L_F : ℝ) ^ n * ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) t₀‖ +
      ∑ i ∈ Finset.range n, (L_F : ℝ) ^ i *
        localApproxError F ΦStep (rolloutIterate ΦStep u₀) (t₀ + (n - 1 - i)) :=
  discrete_recurrence_rollout_le
    (fun k ↦ ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) k‖)
    (fun k ↦ localApproxError F ΦStep (rolloutIterate ΦStep u₀) k) L_F.coe_nonneg
    (autoregressive_one_step_iterate_le hF hF_maps hΦ_maps huHat₀ hu₀) t₀ n

/-- Product-form Grönwall counterpart of Proposition 1 via `discrete_gronwall_prod_general`. -/
theorem autoregressive_rollout_error_le_gronwall {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F ΦStep : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F)
    (hF_maps : MapsTo F U U) (hΦ_maps : MapsTo ΦStep U U) {uHat₀ u₀ : E} (huHat₀ : uHat₀ ∈ U)
    (hu₀ : u₀ ∈ U) {t₀ n : ℕ} (hn : t₀ ≤ n) :
    ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) n‖ ≤
      ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) t₀‖ *
        ∏ _i ∈ Finset.Ico t₀ n, (L_F : ℝ) +
      ∑ k ∈ Finset.Ico t₀ n, localApproxError F ΦStep (rolloutIterate ΦStep u₀) k *
        ∏ _i ∈ Finset.Ico (k + 1) n, (L_F : ℝ) :=
  discrete_gronwall_prod_general
    (u := fun k ↦ ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) k‖)
    (b := fun k ↦ localApproxError F ΦStep (rolloutIterate ΦStep u₀) k)
    (c := fun _ ↦ (L_F : ℝ)) (n₀ := t₀)
    (fun k _ ↦ autoregressive_one_step_iterate_le hF hF_maps hΦ_maps huHat₀ hu₀ k)
    (fun _ _ ↦ L_F.coe_nonneg) hn

/-- Semigroup specialization of Proposition 1 (`arxiv.tex:253-267`) for `u k = Φ (k * Δt) u₀`. -/
theorem autoregressive_rollout_error_le_semigroup {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F) (hF_maps : MapsTo F U U)
    (Φ : SemigroupFlow U) {Δt : ℝ} (hΔt : 0 ≤ Δt) {uHat₀ u₀ : E} (huHat₀ : uHat₀ ∈ U)
    (hu₀ : u₀ ∈ U) (t₀ n : ℕ) :
    ‖rolloutError (rolloutIterate F uHat₀) (fun k : ℕ ↦ Φ ((k : ℝ) * Δt) u₀) (t₀ + n)‖ ≤
      (L_F : ℝ) ^ n *
        ‖rolloutError (rolloutIterate F uHat₀) (fun k : ℕ ↦ Φ ((k : ℝ) * Δt) u₀) t₀‖ +
      ∑ i ∈ Finset.range n, (L_F : ℝ) ^ i *
        localApproxError F (Φ Δt) (fun k : ℕ ↦ Φ ((k : ℝ) * Δt) u₀) (t₀ + (n - 1 - i)) := by
  have hiter : (fun k : ℕ ↦ Φ ((k : ℝ) * Δt) u₀) = rolloutIterate (Φ Δt) u₀ := by
    ext k; rw [rolloutIterate_apply, Φ.iterate_eq hΔt k hu₀]
  rw [hiter]; exact autoregressive_rollout_error_le hF hF_maps (Φ.mapsTo hΔt) huHat₀ hu₀ t₀ n

/-- Uniform local-error bound for autoregressive rollout (Appendix B.1, `arxiv.tex:1617-1624`). -/
theorem autoregressive_rollout_error_le_uniform {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F ΦStep : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F)
    (hF_maps : MapsTo F U U) (hΦ_maps : MapsTo ΦStep U U) {uHat₀ u₀ : E} (huHat₀ : uHat₀ ∈ U)
    (hu₀ : u₀ ∈ U) {t₀ n : ℕ} {εBar : ℝ}
    (hε : ∀ k < n, localApproxError F ΦStep (rolloutIterate ΦStep u₀) (t₀ + k) ≤ εBar) :
    ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) (t₀ + n)‖ ≤
      (L_F : ℝ) ^ n * ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) t₀‖ +
      εBar * ∑ i ∈ Finset.range n, (L_F : ℝ) ^ i := by
  refine (autoregressive_rollout_error_le hF hF_maps hΦ_maps huHat₀ hu₀ t₀ n).trans ?_
  gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [mul_comm εBar]
  exact mul_le_mul_of_nonneg_left (hε _ (by have := Finset.mem_range.mp hi; omega))
    (pow_nonneg L_F.coe_nonneg i)

/-- Closed-form geometric series bound under uniform local error when `1 < (L_F : ℝ)`. -/
theorem autoregressive_rollout_error_le_uniform_geom {E : Type*} [NormedAddCommGroup E]
    {U : Set E} {F ΦStep : E → E} {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F)
    (hLF : 1 < (L_F : ℝ)) (hF_maps : MapsTo F U U) (hΦ_maps : MapsTo ΦStep U U) {uHat₀ u₀ : E}
    (huHat₀ : uHat₀ ∈ U) (hu₀ : u₀ ∈ U) {t₀ n : ℕ} {εBar : ℝ}
    (hε : ∀ k < n, localApproxError F ΦStep (rolloutIterate ΦStep u₀) (t₀ + k) ≤ εBar) :
    ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) (t₀ + n)‖ ≤
      (L_F : ℝ) ^ n * ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) t₀‖ +
      εBar * (((L_F : ℝ) ^ n - 1) / ((L_F : ℝ) - 1)) := by
  rw [← geom_sum_eq hLF.ne' n]
  exact autoregressive_rollout_error_le_uniform hF hF_maps hΦ_maps huHat₀ hu₀ hε

/-- Uniform local-error specialization when `L_F = 1`, yielding linear-in-`n` growth. -/
theorem autoregressive_rollout_error_le_one {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {F ΦStep : E → E} (hF : IsAutoregressiveLipschitz U F 1) (hF_maps : MapsTo F U U)
    (hΦ_maps : MapsTo ΦStep U U) {uHat₀ u₀ : E} (huHat₀ : uHat₀ ∈ U) (hu₀ : u₀ ∈ U)
    {t₀ n : ℕ} {εBar : ℝ}
    (hε : ∀ k < n, localApproxError F ΦStep (rolloutIterate ΦStep u₀) (t₀ + k) ≤ εBar) :
    ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) (t₀ + n)‖ ≤
      ‖rolloutError (rolloutIterate F uHat₀) (rolloutIterate ΦStep u₀) t₀‖ + (n : ℝ) * εBar := by
  simpa [mul_comm] using autoregressive_rollout_error_le_uniform hF hF_maps hΦ_maps huHat₀ hu₀ hε

/-- Remark 1 (`arxiv.tex:290-291`): homogeneous amplification diverges when `1 < (L_F : ℝ)`. -/
theorem autoregressive_homogeneous_tendsto_atTop {E : Type*} [NormedAddCommGroup E] {L_F : ℝ≥0}
    (hLF : 1 < (L_F : ℝ)) {uHat u : ℕ → E} {t₀ : ℕ} (herr : 0 < ‖rolloutError uHat u t₀‖) :
    Tendsto (fun n : ℕ ↦ (L_F : ℝ) ^ n * ‖rolloutError uHat u t₀‖) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hLF).atTop_mul_const herr

/-- Remark 1 (`arxiv.tex:291`): pre-step encoder-decoder feedback bound for
`uHat (k + 1) = F (Dec (Enc (uHat k)))`. -/
theorem autoregressive_encoder_decoder_feedback_le {E Fspace : Type*} [NormedAddCommGroup E]
    {U : Set E} {F ΦStep : E → E} {Enc : E → Fspace} {Dec : Fspace → E} {L_F : ℝ≥0}
    (hF : IsAutoregressiveLipschitz U F L_F) {uHat u : ℕ → E} {k : ℕ} (hu_mem : u k ∈ U)
    (hdec_mem : Dec (Enc (uHat k)) ∈ U) (huHat_step : uHat (k + 1) = F (Dec (Enc (uHat k))))
    (hu_step : u (k + 1) = ΦStep (u k)) :
    ‖rolloutError uHat u (k + 1)‖ ≤ (L_F : ℝ) * ‖rolloutError uHat u k‖ +
      (L_F : ℝ) * ‖reconResidualMap Enc Dec (uHat k)‖ + localApproxError F ΦStep u k := by
  rw [rolloutError_apply, huHat_step, hu_step, reconResidualMap_apply, localApproxError_apply,
    rolloutError_apply, ← sub_add_sub_cancel (F (Dec (Enc (uHat k)))) (F (u k)) (ΦStep (u k))]
  have h1 := hF.norm_sub_le hdec_mem hu_mem
  rw [← sub_add_sub_cancel (Dec (Enc (uHat k))) (uHat k) (u k)] at h1
  have h2 := mul_le_mul_of_nonneg_left (norm_add_le (Dec (Enc (uHat k)) - uHat k) (uHat k - u k))
    L_F.coe_nonneg
  linarith [norm_add_le (F (Dec (Enc (uHat k))) - F (u k)) (F (u k) - ΦStep (u k))]

/-- Remark 1 (`arxiv.tex:291`): post-step encoder-decoder feedback bound for
`uHat (k + 1) = Dec (Enc (F (uHat k)))`. -/
theorem autoregressive_encoder_decoder_post_feedback_le {E Fspace : Type*}
    [NormedAddCommGroup E] {U : Set E} {F ΦStep : E → E} {Enc : E → Fspace} {Dec : Fspace → E}
    {L_F : ℝ≥0} (hF : IsAutoregressiveLipschitz U F L_F) {uHat u : ℕ → E} {k : ℕ}
    (huHat_mem : uHat k ∈ U) (hu_mem : u k ∈ U)
    (huHat_step : uHat (k + 1) = Dec (Enc (F (uHat k)))) (hu_step : u (k + 1) = ΦStep (u k)) :
    ‖rolloutError uHat u (k + 1)‖ ≤ (L_F : ℝ) * ‖rolloutError uHat u k‖ +
      ‖reconResidualMap Enc Dec (F (uHat k))‖ + localApproxError F ΦStep u k := by
  rw [rolloutError_apply, huHat_step, hu_step, reconResidualMap_apply, localApproxError_apply,
    rolloutError_apply, show Dec (Enc (F (uHat k))) - ΦStep (u k) = (F (uHat k) - F (u k)) +
      (Dec (Enc (F (uHat k))) - F (uHat k)) + (F (u k) - ΦStep (u k)) by abel]
  have htri := (norm_add_le ((F (uHat k) - F (u k)) + (Dec (Enc (F (uHat k))) - F (uHat k)))
    (F (u k) - ΦStep (u k))).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [htri, hF.norm_sub_le huHat_mem hu_mem]

/-! ### Section 3.2 & Appendix B.2: Latent Space Error Propagation of AFNO -/

/-- Assumption 2 (`arxiv.tex:1675-1685`): `v(·, b)` is Lipschitz on `Z` with `L_v > 0`. -/
@[nolint defsWithUnderscore]
def IsLatentDynamicsLipschitz {F B : Type*} [NormedAddCommGroup F] (Z : Set F) (v : F → B → F)
    (b : B) (L_v : ℝ≥0) : Prop := 0 < (L_v : ℝ) ∧ LipschitzOnWith L_v (fun z ↦ v z b) Z

/-- Characterization of `IsLatentDynamicsLipschitz`. -/
theorem isLatentDynamicsLipschitz_iff {F B : Type*} [NormedAddCommGroup F] (Z : Set F)
    (v : F → B → F) (b : B) (L_v : ℝ≥0) :
    IsLatentDynamicsLipschitz Z v b L_v ↔
      0 < (L_v : ℝ) ∧ LipschitzOnWith L_v (fun z ↦ v z b) Z := by rfl

/-- Pointwise norm Lipschitz bound on `Z` from `IsLatentDynamicsLipschitz`. -/
theorem IsLatentDynamicsLipschitz.norm_sub_le {F B : Type*} [NormedAddCommGroup F] {Z : Set F}
    {v : F → B → F} {b : B} {L_v : ℝ≥0} (hv : IsLatentDynamicsLipschitz Z v b L_v)
    {z z' : F} (hz : z ∈ Z) (hz' : z' ∈ Z) : ‖v z b - v z' b‖ ≤ (L_v : ℝ) * ‖z - z'‖ :=
  lipschitzOnWith_norm_sub_le ((isLatentDynamicsLipschitz_iff Z v b L_v).mp hv).2 hz hz'

/-- Assumption 3 (`arxiv.tex:1687-1695`): `Dec` is Lipschitz on `Z` with `L_dec > 0`. -/
@[nolint defsWithUnderscore]
def IsDecoderLipschitz {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (Z : Set F)
    (Dec : F → E) (L_dec : ℝ≥0) : Prop := 0 < (L_dec : ℝ) ∧ LipschitzOnWith L_dec Dec Z

/-- Characterization of `IsDecoderLipschitz`. -/
theorem isDecoderLipschitz_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (Z : Set F) (Dec : F → E) (L_dec : ℝ≥0) :
    IsDecoderLipschitz Z Dec L_dec ↔ 0 < (L_dec : ℝ) ∧ LipschitzOnWith L_dec Dec Z := by rfl

/-- Pointwise norm Lipschitz bound on `Z` from `IsDecoderLipschitz`. -/
theorem IsDecoderLipschitz.norm_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {Z : Set F} {Dec : F → E} {L_dec : ℝ≥0}
    (hDec : IsDecoderLipschitz Z Dec L_dec) {z z' : F} (hz : z ∈ Z) (hz' : z' ∈ Z) :
    ‖Dec z - Dec z'‖ ≤ (L_dec : ℝ) * ‖z - z'‖ :=
  lipschitzOnWith_norm_sub_le ((isDecoderLipschitz_iff Z Dec L_dec).mp hDec).2 hz hz'

/-- Single-step latent error recursion (`arxiv.tex:414-418, 1720-1725`). -/
theorem latent_one_step_error_le {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Set F} {v : F → B → F} {b : B} {L_v : ℝ≥0} {Δt : ℝ}
    (hv : IsLatentDynamicsLipschitz Z v b L_v) (hΔt : 0 ≤ Δt) {ΨStep : F → F} {zHat z : ℕ → F}
    {k : ℕ} (hzHat_mem : zHat k ∈ Z) (hz_mem : z k ∈ Z)
    (hzHat_step : zHat (k + 1) = eulerStep v b Δt (zHat k)) (hz_step : z (k + 1) = ΨStep (z k)) :
    ‖rolloutError zHat z (k + 1)‖ ≤
      (1 + Δt * (L_v : ℝ)) * ‖rolloutError zHat z k‖ +
        latentConsistencyError v b Δt ΨStep z k := by
  rw [rolloutError_apply, hzHat_step, hz_step, latentConsistencyError_apply, rolloutError_apply,
    show eulerStep v b Δt (zHat k) - ΨStep (z k) = (zHat k - z k) +
      Δt • (v (zHat k) b - v (z k) b) + (eulerStep v b Δt (z k) - ΨStep (z k)) by
        simp only [eulerStep_apply, smul_sub]; abel]
  have htri := (norm_add_le ((zHat k - z k) + Δt • (v (zHat k) b - v (z k) b))
    (eulerStep v b Δt (z k) - ΨStep (z k))).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_smul, Real.norm_of_nonneg hΔt] at htri
  linarith [htri, mul_le_mul_of_nonneg_left (hv.norm_sub_le hzHat_mem hz_mem) hΔt]

/-- Proposition 2 latent multi-step bound (`arxiv.tex:420-431, 1726-1737`). -/
theorem latent_rollout_error_le {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Set F} {v : F → B → F} {b : B} {L_v : ℝ≥0} {Δt : ℝ}
    (hv : IsLatentDynamicsLipschitz Z v b L_v) (hΔt : 0 ≤ Δt)
    (hEuler_maps : MapsTo (eulerStep v b Δt) Z Z) {ΨStep : F → F} (hΨ_maps : MapsTo ΨStep Z Z)
    {zHat₀ z₀ : F} (hzHat₀ : zHat₀ ∈ Z) (hz₀ : z₀ ∈ Z) (t₀ n : ℕ) :
    ‖rolloutError (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) (t₀ + n)‖ ≤
      (1 + Δt * (L_v : ℝ)) ^ n *
        ‖rolloutError (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) t₀‖ +
      ∑ i ∈ Finset.range n, (1 + Δt * (L_v : ℝ)) ^ i *
        latentConsistencyError v b Δt ΨStep (rolloutIterate ΨStep z₀) (t₀ + (n - 1 - i)) :=
  discrete_recurrence_rollout_le
    (fun k ↦ ‖rolloutError (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) k‖)
    (fun k ↦ latentConsistencyError v b Δt ΨStep (rolloutIterate ΨStep z₀) k)
    (add_nonneg zero_le_one (mul_nonneg hΔt L_v.coe_nonneg))
    (fun k ↦ latent_one_step_error_le hv hΔt
      (by rw [latentRollout_apply]; exact hEuler_maps.iterate k hzHat₀)
      (by rw [rolloutIterate_apply]; exact hΨ_maps.iterate k hz₀)
      (latentRollout_succ v b Δt zHat₀ k) (rolloutIterate_succ ΨStep z₀ k)) t₀ n

/-- Uniform consistency-error bound for latent rollout (Appendix B.2, `arxiv.tex:1738-1746`). -/
theorem latent_rollout_error_le_uniform {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Set F} {v : F → B → F} {b : B} {L_v : ℝ≥0} {Δt : ℝ}
    (hv : IsLatentDynamicsLipschitz Z v b L_v) (hΔt : 0 ≤ Δt)
    (hEuler_maps : MapsTo (eulerStep v b Δt) Z Z) {ΨStep : F → F} (hΨ_maps : MapsTo ΨStep Z Z)
    {zHat₀ z₀ : F} (hzHat₀ : zHat₀ ∈ Z) (hz₀ : z₀ ∈ Z) {t₀ n : ℕ} {εBar_z : ℝ}
    (hε : ∀ k < n,
      latentConsistencyError v b Δt ΨStep (rolloutIterate ΨStep z₀) (t₀ + k) ≤ εBar_z) :
    ‖rolloutError (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) (t₀ + n)‖ ≤
      (1 + Δt * (L_v : ℝ)) ^ n *
        ‖rolloutError (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) t₀‖ +
      εBar_z * ∑ i ∈ Finset.range n, (1 + Δt * (L_v : ℝ)) ^ i := by
  have hc : 0 ≤ 1 + Δt * (L_v : ℝ) := add_nonneg zero_le_one (mul_nonneg hΔt L_v.coe_nonneg)
  refine (latent_rollout_error_le hv hΔt hEuler_maps hΨ_maps hzHat₀ hz₀ t₀ n).trans ?_
  gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [mul_comm εBar_z]
  exact mul_le_mul_of_nonneg_left (hε _ (by have := Finset.mem_range.mp hi; omega))
    (pow_nonneg hc i)

/-- Pointwise decoded error bound under Assumption 3 (`arxiv.tex:1747-1752`). -/
theorem decoded_error_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {Z : Set F}
    {Dec : F → E} {L_dec : ℝ≥0} (hDec : IsDecoderLipschitz Z Dec L_dec) {zHat z : ℕ → F} {k : ℕ}
    (hzHat_mem : zHat k ∈ Z) (hz_mem : z k ∈ Z) :
    ‖decodedError Dec zHat z k‖ ≤ (L_dec : ℝ) * ‖rolloutError zHat z k‖ := by
  rw [decodedError_apply, rolloutError_apply]; exact hDec.norm_sub_le hzHat_mem hz_mem

/-- Combined multi-step decoded error bound (`arxiv.tex:1747-1752`). -/
theorem decoded_rollout_error_le {E F B : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Z : Set F} {Dec : F → E} {v : F → B → F} {b : B} {L_dec L_v : ℝ≥0}
    {Δt : ℝ} (hDec : IsDecoderLipschitz Z Dec L_dec) (hv : IsLatentDynamicsLipschitz Z v b L_v)
    (hΔt : 0 ≤ Δt) (hEuler_maps : MapsTo (eulerStep v b Δt) Z Z) {ΨStep : F → F}
    (hΨ_maps : MapsTo ΨStep Z Z) {zHat₀ z₀ : F} (hzHat₀ : zHat₀ ∈ Z) (hz₀ : z₀ ∈ Z)
    (t₀ n : ℕ) :
    ‖decodedError Dec (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) (t₀ + n)‖ ≤
      (L_dec : ℝ) * ((1 + Δt * (L_v : ℝ)) ^ n *
          ‖rolloutError (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) t₀‖ +
        ∑ i ∈ Finset.range n, (1 + Δt * (L_v : ℝ)) ^ i *
          latentConsistencyError v b Δt ΨStep (rolloutIterate ΨStep z₀) (t₀ + (n - 1 - i))) :=
  (decoded_error_le hDec
    (by rw [latentRollout_apply]; exact hEuler_maps.iterate (t₀ + n) hzHat₀)
    (by rw [rolloutIterate_apply]; exact hΨ_maps.iterate (t₀ + n) hz₀)).trans
    (mul_le_mul_of_nonneg_left
      (latent_rollout_error_le hv hΔt hEuler_maps hΨ_maps hzHat₀ hz₀ t₀ n) L_dec.coe_nonneg)

/-- Physical-space prediction error decomposition (`arxiv.tex:433-443, 1820-1843`). -/
theorem afno_physical_error_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Z : Set F} {Dec : F → E} {L_dec : ℝ≥0} (hDec : IsDecoderLipschitz Z Dec L_dec)
    {zHat z : ℕ → F} {uHat u : ℕ → E} {t₀ n : ℕ} (hzHat_mem : zHat (t₀ + n) ∈ Z)
    (hz_mem : z (t₀ + n) ∈ Z) (huHat : uHat (t₀ + n) = Dec (zHat (t₀ + n))) :
    ‖uHat (t₀ + n) - u (t₀ + n)‖ ≤
      (L_dec : ℝ) * ‖rolloutError zHat z (t₀ + n)‖ + reconResidual Dec z u (t₀ + n) := by
  rw [huHat, reconResidual_apply,
    ← sub_add_sub_cancel (Dec (zHat (t₀ + n))) (Dec (z (t₀ + n))) (u (t₀ + n))]
  have hdec := decoded_error_le hDec hzHat_mem hz_mem; rw [decodedError_apply] at hdec
  exact (norm_add_le _ _).trans (add_le_add hdec le_rfl)

/-- Full AFNO physical-space multi-step error bound (`arxiv.tex:420-443`). -/
theorem afno_physical_rollout_error_le {E F B : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : Set F} {Dec : F → E} {v : F → B → F} {b : B}
    {L_dec L_v : ℝ≥0} {Δt : ℝ} (hDec : IsDecoderLipschitz Z Dec L_dec)
    (hv : IsLatentDynamicsLipschitz Z v b L_v) (hΔt : 0 ≤ Δt)
    (hEuler_maps : MapsTo (eulerStep v b Δt) Z Z) {ΨStep : F → F} (hΨ_maps : MapsTo ΨStep Z Z)
    {zHat₀ z₀ : F} (hzHat₀ : zHat₀ ∈ Z) (hz₀ : z₀ ∈ Z) {uHat u : ℕ → E} {t₀ n : ℕ}
    (huHat : uHat (t₀ + n) = Dec (latentRollout v b Δt zHat₀ (t₀ + n))) :
    ‖uHat (t₀ + n) - u (t₀ + n)‖ ≤
      (L_dec : ℝ) * ((1 + Δt * (L_v : ℝ)) ^ n *
          ‖rolloutError (latentRollout v b Δt zHat₀) (rolloutIterate ΨStep z₀) t₀‖ +
        ∑ i ∈ Finset.range n, (1 + Δt * (L_v : ℝ)) ^ i *
          latentConsistencyError v b Δt ΨStep (rolloutIterate ΨStep z₀) (t₀ + (n - 1 - i))) +
      reconResidual Dec (rolloutIterate ΨStep z₀) u (t₀ + n) := by
  refine (afno_physical_error_le hDec (z := rolloutIterate ΨStep z₀)
    (by rw [latentRollout_apply]; exact hEuler_maps.iterate (t₀ + n) hzHat₀)
    (by rw [rolloutIterate_apply]; exact hΨ_maps.iterate (t₀ + n) hz₀) huHat).trans ?_
  gcongr; exact latent_rollout_error_le hv hΔt hEuler_maps hΨ_maps hzHat₀ hz₀ t₀ n

/-- General induced-flow specialization (`ΨStep = inducedLatentFlow Enc ΦStep Dec`) without
exact inverse, retaining the explicit projection discrepancy and reconstruction residual. -/
theorem afno_physical_error_le_induced {E F B : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {Z : Set F} {Enc : E → F} {Dec : F → E}
    {ΦStep : E → E} {v : F → B → F} {b : B} {L_dec L_v : ℝ≥0} {Δt : ℝ}
    (hDec : IsDecoderLipschitz Z Dec L_dec) (hv : IsLatentDynamicsLipschitz Z v b L_v)
    (hΔt : 0 ≤ Δt) (hEuler_maps : MapsTo (eulerStep v b Δt) Z Z) (hEnc_maps : MapsTo Enc U Z)
    (hΦ_maps : MapsTo ΦStep U U) {zHat₀ : F} (hzHat₀ : zHat₀ ∈ Z) {u₀ : E} (hu₀ : u₀ ∈ U)
    (t₀ n : ℕ) :
    ‖Dec (latentRollout v b Δt zHat₀ (t₀ + n)) - rolloutIterate ΦStep u₀ (t₀ + n)‖ ≤
      (L_dec : ℝ) * ((1 + Δt * (L_v : ℝ)) ^ n *
          ‖rolloutError (latentRollout v b Δt zHat₀)
            (fun k ↦ Enc (rolloutIterate ΦStep u₀ k)) t₀‖ +
        ∑ i ∈ Finset.range n, (1 + Δt * (L_v : ℝ)) ^ i *
          (latentConsistencyError v b Δt (inducedLatentFlow Enc ΦStep Dec)
              (fun k ↦ Enc (rolloutIterate ΦStep u₀ k)) (t₀ + (n - 1 - i)) +
            ‖inducedLatentFlow Enc ΦStep Dec
                (Enc (rolloutIterate ΦStep u₀ (t₀ + (n - 1 - i)))) -
              Enc (rolloutIterate ΦStep u₀ (t₀ + (n - 1 - i) + 1))‖)) +
      reconResidual Dec (fun k ↦ Enc (rolloutIterate ΦStep u₀ k))
        (rolloutIterate ΦStep u₀) (t₀ + n) := by
  let z : ℕ → F := fun k ↦ Enc (rolloutIterate ΦStep u₀ k)
  let Ψ := inducedLatentFlow Enc ΦStep Dec
  have hz_mem : ∀ k, z k ∈ Z := fun k ↦
    hEnc_maps (by rw [rolloutIterate_apply]; exact hΦ_maps.iterate k hu₀)
  have hlat := discrete_recurrence_rollout_le
    (fun k ↦ ‖rolloutError (latentRollout v b Δt zHat₀) z k‖)
    (fun k ↦ latentConsistencyError v b Δt Ψ z k + ‖Ψ (z k) - z (k + 1)‖)
    (add_nonneg zero_le_one (mul_nonneg hΔt L_v.coe_nonneg)) (fun k ↦ by
      refine (latent_one_step_error_le hv hΔt (ΨStep := fun _ ↦ z (k + 1))
        (by rw [latentRollout_apply]; exact hEuler_maps.iterate k hzHat₀)
        (hz_mem k) (latentRollout_succ v b Δt zHat₀ k) rfl).trans (add_le_add le_rfl ?_)
      rw [latentConsistencyError_apply, latentConsistencyError_apply,
        ← sub_add_sub_cancel _ (Ψ (z k))]; exact norm_add_le _ _) t₀ n
  exact (afno_physical_error_le hDec
    (by rw [latentRollout_apply]; exact hEuler_maps.iterate (t₀ + n) hzHat₀) (hz_mem (t₀ + n))
    (uHat := fun k ↦ Dec (latentRollout v b Δt zHat₀ k))
    (u := rolloutIterate ΦStep u₀) rfl).trans (by gcongr)

/-- Induced-flow specialization (`ΨStep = inducedLatentFlow Enc ΦStep Dec`) when `Dec ∘ Enc`
acts as the identity along `u = rolloutIterate ΦStep u₀`. -/
theorem afno_physical_error_le_induced_exact {E F B : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {Z : Set F} {Enc : E → F} {Dec : F → E}
    {ΦStep : E → E} {v : F → B → F} {b : B} {L_dec L_v : ℝ≥0} {Δt : ℝ}
    (hDec : IsDecoderLipschitz Z Dec L_dec) (hv : IsLatentDynamicsLipschitz Z v b L_v)
    (hΔt : 0 ≤ Δt) (hEuler_maps : MapsTo (eulerStep v b Δt) Z Z) (hEnc_maps : MapsTo Enc U Z)
    (hΦ_maps : MapsTo ΦStep U U) (hInv : ∀ u' ∈ U, Dec (Enc u') = u') {zHat₀ : F}
    (hzHat₀ : zHat₀ ∈ Z) {u₀ : E} (hu₀ : u₀ ∈ U) (t₀ n : ℕ) :
    ‖Dec (latentRollout v b Δt zHat₀ (t₀ + n)) - rolloutIterate ΦStep u₀ (t₀ + n)‖ ≤
      (L_dec : ℝ) * ((1 + Δt * (L_v : ℝ)) ^ n *
          ‖rolloutError (latentRollout v b Δt zHat₀)
            (fun k ↦ Enc (rolloutIterate ΦStep u₀ k)) t₀‖ +
        ∑ i ∈ Finset.range n, (1 + Δt * (L_v : ℝ)) ^ i *
          latentConsistencyError v b Δt (inducedLatentFlow Enc ΦStep Dec)
            (fun k ↦ Enc (rolloutIterate ΦStep u₀ k)) (t₀ + (n - 1 - i))) := by
  refine (afno_physical_error_le_induced hDec hv hΔt hEuler_maps hEnc_maps hΦ_maps
    hzHat₀ hu₀ t₀ n).trans_eq ?_
  have hrec : reconResidual Dec (fun k ↦ Enc (rolloutIterate ΦStep u₀ k))
      (rolloutIterate ΦStep u₀) (t₀ + n) = 0 := by
    rw [reconResidual_apply, hInv _ (by rw [rolloutIterate_apply]; exact hΦ_maps.iterate _ hu₀),
      sub_self, norm_zero]
  rw [hrec, add_zero]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inducedLatentFlow_apply, hInv _ (by rw [rolloutIterate_apply]; exact hΦ_maps.iterate _ hu₀),
    ← rolloutIterate_succ ΦStep u₀, sub_self, norm_zero, add_zero]

/-- Remark 2 (`arxiv.tex:468-476, 1845-1864`): exponential horizon bound on `(1 + Δt * L_v)^n`. -/
theorem latent_amplification_le_exp_horizon {Δt L_v : ℝ} (hΔt : 0 ≤ Δt) (hLv : 0 ≤ L_v) (n : ℕ) :
    (1 + Δt * L_v) ^ n ≤ Real.exp (L_v * ((n : ℝ) * Δt)) := by
  have h1 : 1 + Δt * L_v ≤ Real.exp (Δt * L_v) := by linarith [Real.add_one_le_exp (Δt * L_v)]
  have h := pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hΔt hLv)) h1 n
  rwa [← Real.exp_nat_mul, show (n : ℝ) * (Δt * L_v) = L_v * ((n : ℝ) * Δt) by ring] at h

/-- Ceiling-step bridge via `TauCeti.one_add_mul_pow_ceil_div_le_exp` for `T ≥ 0, Δt ≥ 0`. -/
theorem latent_amplification_ceil_div_le_exp {L_v Δt T : ℝ} (hLv : 0 ≤ L_v) (hΔt : 0 ≤ Δt)
    (hT : 0 ≤ T) : (1 + Δt * L_v) ^ ⌈T / Δt⌉₊ ≤ Real.exp (L_v * (T + Δt)) := by
  rw [mul_comm Δt L_v]; exact TauCeti.one_add_mul_pow_ceil_div_le_exp hLv (add_nonneg hT hΔt)

/-- Remark 2 (`arxiv.tex:469-475, 1850-1863`): `(1 + (T / n) * L_v) ^ n → exp (L_v * T)`. -/
theorem latent_amplification_tendsto_exp (T L_v : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + (T / n) * L_v) ^ n) atTop (𝓝 (Real.exp (L_v * T))) :=
  (Real.tendsto_one_add_div_pow_exp (L_v * T)).congr fun _ ↦ by ring_nf

/-! ### Appendix B.3: Structural Comparison under Fair One-Step Consistency -/

/-- Assumption 4 (`arxiv.tex:1874-1910`): fair one-step consistency (`η > 0`, `0 < w < 1`). -/
@[nolint defsWithUnderscore]
def IsFairOneStepConsistency (εF εA : ℕ → ℝ) (η w : ℝ) : Prop :=
  0 < η ∧ (∀ k, εF k ≤ η) ∧ (∀ k, εA k ≤ η) ∧ 0 < w ∧ w < 1

/-- Characterization of `IsFairOneStepConsistency`. -/
theorem isFairOneStepConsistency_iff (εF εA : ℕ → ℝ) (η w : ℝ) :
    IsFairOneStepConsistency εF εA η w ↔
      0 < η ∧ (∀ k, εF k ≤ η) ∧ (∀ k, εA k ≤ η) ∧ 0 < w ∧ w < 1 := by rfl

/-- Assumption 5 (`arxiv.tex:1912-1924`): bounded average latent propagation gain `κ_A ≥ 0`. -/
@[nolint defsWithUnderscore]
def HasBoundedLatentGain (DA : ℕ → ℝ) (κ_A w η : ℝ) : Prop :=
  0 ≤ κ_A ∧ (∀ k, 0 ≤ DA k) ∧
    ∀ K : ℕ, ∑ i ∈ Finset.Icc 1 K, DA i ≤ κ_A * (K : ℝ) * (w * η)

/-- Characterization of `HasBoundedLatentGain`. -/
theorem hasBoundedLatentGain_iff (DA : ℕ → ℝ) (κ_A w η : ℝ) :
    HasBoundedLatentGain DA κ_A w η ↔ 0 ≤ κ_A ∧ (∀ k, 0 ≤ DA k) ∧
      ∀ K : ℕ, ∑ i ∈ Finset.Icc 1 K, DA i ≤ κ_A * (K : ℝ) * (w * η) := by rfl

/-- Cumulative rollout error `E_K = ∑_{i=1}^K e_i` over `K` steps (`arxiv.tex:1965-1969`). -/
@[nolint defsWithUnderscore]
def cumulativeRolloutError (e : ℕ → ℝ) (K : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 K, e i

/-- Definitional formula for `cumulativeRolloutError`. -/
theorem cumulativeRolloutError_def (e : ℕ → ℝ) :
    cumulativeRolloutError e = fun K ↦ ∑ i ∈ Finset.Icc 1 K, e i := by rfl

/-- Pointwise evaluation formula for `cumulativeRolloutError`. -/
theorem cumulativeRolloutError_apply (e : ℕ → ℝ) (K : ℕ) :
    cumulativeRolloutError e K = ∑ i ∈ Finset.Icc 1 K, e i := by rfl

/-- Base case `K = 0` for `cumulativeRolloutError`. -/
@[simp] theorem cumulativeRolloutError_zero (e : ℕ → ℝ) : cumulativeRolloutError e 0 = 0 := by
  simp [cumulativeRolloutError_apply]

/-- Inductive step `K ↦ K + 1` for `cumulativeRolloutError`. -/
theorem cumulativeRolloutError_succ (e : ℕ → ℝ) (K : ℕ) :
    cumulativeRolloutError e (K + 1) = cumulativeRolloutError e K + e (K + 1) := by
  rw [cumulativeRolloutError_apply, cumulativeRolloutError_apply, finset_Icc_one_succ,
    Finset.sum_insert (by simp), add_comm]

/-- Nonnegativity of `cumulativeRolloutError` for nonnegative step errors. -/
theorem cumulativeRolloutError_nonneg {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (K : ℕ) :
    0 ≤ cumulativeRolloutError e K := by
  rw [cumulativeRolloutError_apply]; exact Finset.sum_nonneg fun i _ ↦ he i

/-- Cumulative AFNO rollout error upper bound (`arxiv.tex:1975-1977, 2007-2043`). -/
theorem afno_cumulative_error_le {eA DA : ℕ → ℝ} {η w κ_A : ℝ}
    (hGain : HasBoundedLatentGain DA κ_A w η) (heA_le : ∀ i, eA i ≤ (1 - w) * η + DA i)
    (K : ℕ) : cumulativeRolloutError eA K ≤ (K : ℝ) * ((1 - w) + κ_A * w) * η := by
  obtain ⟨_, _, hDA⟩ := (hasBoundedLatentGain_iff DA κ_A w η).mp hGain
  have hsum : ∑ i ∈ Finset.Icc 1 K, eA i ≤ ∑ i ∈ Finset.Icc 1 K, ((1 - w) * η + DA i) :=
    Finset.sum_le_sum fun i _ ↦ heA_le i
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul] at hsum
  rw [cumulativeRolloutError_apply]; linarith [hDA K]

/-- Asymptotic linear upper bound `E_K^A = O(K η)` (`arxiv.tex:1976, 2042`). -/
theorem afno_cumulative_error_isBigO {εF εA eA DA : ℕ → ℝ} {η w κ_A : ℝ}
    (hCons : IsFairOneStepConsistency εF εA η w) (hGain : HasBoundedLatentGain DA κ_A w η)
    (heA_nonneg : ∀ i, 0 ≤ eA i) (heA_le : ∀ i, eA i ≤ (1 - w) * η + DA i) :
    cumulativeRolloutError eA =O[atTop] (fun K : ℕ ↦ (K : ℝ) * η) := by
  obtain ⟨hη, _, _, _, _⟩ := (isFairOneStepConsistency_iff εF εA η w).mp hCons
  refine Asymptotics.IsBigO.of_bound ((1 - w) + κ_A * w) (Eventually.of_forall fun K ↦ ?_)
  rw [Real.norm_of_nonneg (cumulativeRolloutError_nonneg heA_nonneg K),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg K) hη.le)]
  linarith [afno_cumulative_error_le hGain heA_le K]

/-- Proposition 2 connection for the AFNO cumulative error (`arxiv.tex:1975-1977, 2007-2043`). -/
theorem afno_cumulative_error_from_prop2 {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {Z : Set F} {Dec : F → E} {L_dec : ℝ≥0}
    (hDec : IsDecoderLipschitz Z Dec L_dec) {zHat z : ℕ → F} {u : ℕ → E}
    (hzHat : ∀ i, zHat i ∈ Z) (hz : ∀ i, z i ∈ Z) {εF εA : ℕ → ℝ} {η w κ_A : ℝ}
    (hCons : IsFairOneStepConsistency εF εA η w)
    (hGain : HasBoundedLatentGain (fun i ↦ (L_dec : ℝ) * ‖rolloutError zHat z i‖) κ_A w η)
    (hrec : ∀ i, reconResidual Dec z u i ≤ (1 - w) * η) :
    (∀ K, cumulativeRolloutError (fun i ↦ ‖Dec (zHat i) - u i‖) K ≤
        (K : ℝ) * ((1 - w) + κ_A * w) * η) ∧
      (cumulativeRolloutError (fun i ↦ ‖Dec (zHat i) - u i‖) =O[atTop]
        (fun K : ℕ ↦ (K : ℝ) * η)) := by
  have heA_le : ∀ i,
      ‖Dec (zHat i) - u i‖ ≤ (1 - w) * η + (L_dec : ℝ) * ‖rolloutError zHat z i‖ := fun i ↦ by
    have h := afno_physical_error_le hDec (by rw [zero_add]; exact hzHat i)
      (by rw [zero_add]; exact hz i) (uHat := fun k ↦ Dec (zHat k)) (u := u) (t₀ := 0) rfl
    rw [zero_add] at h; linarith [hrec i]
  exact ⟨afno_cumulative_error_le hGain heA_le,
    afno_cumulative_error_isBigO hCons hGain (fun _ ↦ norm_nonneg _) heA_le⟩

/-- Exact closed-form sum `∑_{i=1}^K i η = (K (K + 1) / 2) η` (`arxiv.tex:2000-2002`). -/
theorem sum_Icc_one_nat_mul (K : ℕ) (η : ℝ) :
    ∑ i ∈ Finset.Icc 1 K, (i : ℝ) * η = ((K : ℝ) * ((K : ℝ) + 1) / 2) * η := by
  induction K with
  | zero => simp
  | succ k ih => rw [finset_Icc_one_succ, Finset.sum_insert (by simp), ih]; push_cast; ring

private theorem sum_Icc_linear_lb {e : ℕ → ℝ} {c η : ℝ}
    (hle : ∀ i : ℕ, 1 ≤ i → c * (i : ℝ) * η ≤ e i) (K : ℕ) :
    c * (((K : ℝ) * ((K : ℝ) + 1) / 2) * η) ≤ cumulativeRolloutError e K := by
  rw [cumulativeRolloutError_apply, ← sum_Icc_one_nat_mul K η, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa [mul_assoc] using hle i (Finset.mem_Icc.mp hi).1

/-- Neutral linear-scaling regime (`arxiv.tex:1960-1973, 1989-2005`): `E_K^F = Θ(K² η)`. -/
theorem fno_cumulative_error_isTheta {eF : ℕ → ℝ} {c₁ c₂ η : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hη : 0 < η) (hlo : ∀ i : ℕ, 1 ≤ i → c₁ * (i : ℝ) * η ≤ eF i)
    (hup : ∀ i : ℕ, 1 ≤ i → eF i ≤ c₂ * (i : ℝ) * η) :
    cumulativeRolloutError eF =Θ[atTop] (fun K : ℕ ↦ (K : ℝ) ^ 2 * η) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hbound : ∀ K : ℕ, 1 ≤ K → (c₁ / 2) * ((K : ℝ) ^ 2 * η) ≤ cumulativeRolloutError eF K ∧
      cumulativeRolloutError eF K ≤ c₂ * ((K : ℝ) ^ 2 * η) := fun K hK ↦ by
    have hsum_up : cumulativeRolloutError eF K ≤ c₂ * (((K : ℝ) * ((K : ℝ) + 1) / 2) * η) := by
      rw [cumulativeRolloutError_apply, ← sum_Icc_one_nat_mul K η, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ by
        simpa [mul_assoc] using hup i (Finset.mem_Icc.mp hi).1
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hK2_lo : (K : ℝ) ^ 2 ≤ (K : ℝ) * ((K : ℝ) + 1) := by nlinarith
    have hK2_up : (K : ℝ) * ((K : ℝ) + 1) / 2 ≤ (K : ℝ) ^ 2 := by nlinarith
    exact ⟨le_trans (by rw [show (c₁ / 2) * ((K : ℝ) ^ 2 * η) =
        c₁ * (((K : ℝ) ^ 2 / 2) * η) by ring]; gcongr) (sum_Icc_linear_lb hlo K),
      hsum_up.trans (by gcongr)⟩
  refine ⟨Asymptotics.IsBigO.of_bound c₂ (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩),
      Asymptotics.IsBigO.of_bound (2 / c₁) (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)⟩ <;>
    obtain ⟨hloK, hupK⟩ := hbound K hK <;>
    rw [Real.norm_of_nonneg (le_trans (by positivity) hloK), Real.norm_of_nonneg (by positivity)]
  · exact hupK
  · exact le_trans (by field_simp [hc₁.ne']; rfl)
      (mul_le_mul_of_nonneg_left hloK (div_nonneg two_pos.le hc₁.le))

/-- Full asymptotic equivalence in the neutral accumulation regime (`arxiv.tex:1962-1973,
1991-2005`): if `eF i / (i * η) → 1`, then `E_K^F / ((K (K + 1) / 2) η) → 1` and
`E_K^F = Θ(K² η)`. -/
theorem fno_cumulative_error_isEquivalent_and_isTheta {eF : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (htend : Tendsto (fun i : ℕ ↦ eF i / ((i : ℝ) * η)) atTop (𝓝 1)) :
    Tendsto (fun K : ℕ ↦ cumulativeRolloutError eF K / (((K : ℝ) * ((K : ℝ) + 1) / 2) * η))
        atTop (𝓝 1) ∧
      cumulativeRolloutError eF =Θ[atTop] (fun K : ℕ ↦ (K : ℝ) ^ 2 * η) := by
  let S : ℕ → ℝ := fun K ↦ ((K : ℝ) * ((K : ℝ) + 1) / 2) * η
  have hlimit : Tendsto (fun K : ℕ ↦ cumulativeRolloutError eF K / S K) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hN_err : ∀ i ≥ N, |eF i - (i : ℝ) * η| ≤ (ε / 2) * ((i : ℝ) * η) := fun i hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) * η := mul_pos (Nat.cast_pos.mpr (by omega)) hη
      have hdist := hN₀ i (le_trans (le_max_left N₀ 1) hi)
      rw [Real.dist_eq, ← div_self hi_pos.ne', ← sub_div, abs_div, abs_of_pos hi_pos] at hdist
      exact (div_le_iff₀ hi_pos).mp hdist.le
    let C : ℝ := |∑ i ∈ Finset.Ico 1 N, (eF i - (i : ℝ) * η)|
    have hS_tend : Tendsto S atTop atTop :=
      (((tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds)).atTop_div_const two_pos).atTop_mul_const hη)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hS_tend.eventually_gt_atTop (2 * C / ε))
    refine ⟨max K₀ N, fun K hK ↦ ?_⟩
    have hK_N : N ≤ K := le_trans (le_max_right K₀ N) hK
    have hS_pos : 0 < S K := by
      have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega); dsimp [S]; positivity
    have hsplit : cumulativeRolloutError eF K - S K = ∑ i ∈ Finset.Ico 1 N, (eF i - (i : ℝ) * η) +
        ∑ i ∈ Finset.Ico N (K + 1), (eF i - (i : ℝ) * η) := by
      dsimp [S]; rw [cumulativeRolloutError_apply, ← sum_Icc_one_nat_mul K η,
        ← Finset.sum_sub_distrib, finset_Icc_one_eq_Ico]
      exact (Finset.sum_Ico_consecutive (fun i ↦ eF i - (i : ℝ) * η) hN1 (by omega)).symm
    have htail : |∑ i ∈ Finset.Ico N (K + 1), (eF i - (i : ℝ) * η)| ≤ (ε / 2) * S K :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i hi ↦ hN_err i (Finset.mem_Ico.mp hi).1).trans <| by
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (half_pos hε).le
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hN1 le_rfl)
            fun _ _ _ ↦ by positivity).trans_eq
              (by rw [← finset_Icc_one_eq_Ico, sum_Icc_one_nat_mul])
    have hC_lt : C < (ε / 2) * S K := by
      have hlt := mul_lt_mul_of_pos_left (hK₀ K (le_trans (le_max_left K₀ N) hK)) (half_pos hε)
      rwa [show (ε / 2) * (2 * C / ε) = C by field_simp [hε.ne']] at hlt
    have htri : |cumulativeRolloutError eF K - S K| ≤
        C + |∑ i ∈ Finset.Ico N (K + 1), (eF i - (i : ℝ) * η)| := by
      rw [hsplit]; exact abs_add_le _ _
    rw [Real.dist_eq, show cumulativeRolloutError eF K / S K - 1 =
        (cumulativeRolloutError eF K - S K) / S K by field_simp [hS_pos.ne'],
      abs_div, abs_of_pos hS_pos]
    exact (div_lt_iff₀ hS_pos).mpr (by linarith)
  have hinv : Tendsto (fun K : ℕ ↦ (1 : ℝ) / 2 + 1 / (2 * (K : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  have hdiv_tend : Tendsto (fun K : ℕ ↦ cumulativeRolloutError eF K / ((K : ℝ) ^ 2 * η))
      atTop (𝓝 (1 / 2)) := by
    have hmul := hlimit.mul hinv; rw [one_mul] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp [S]; field_simp [hK0, hη.ne']
  exact ⟨hlimit, (Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero hdiv_tend (by norm_num)).symm⟩

/-- Neutral realization from Proposition 1 (`arxiv.tex:1962-1964, 1991-2004`). -/
theorem fno_neutral_realization_from_prop1 {E : Type*} [NormedAddCommGroup E] (e : ℕ → E)
    {η : ℝ} (h0 : ‖e 0‖ = 0) (hstep : ∀ i, ‖e (i + 1)‖ = ‖e i‖ + η) :
    (∀ i, ‖e i‖ = (i : ℝ) * η) ∧
      ∀ K, cumulativeRolloutError (fun i ↦ ‖e i‖) K = ((K : ℝ) * ((K : ℝ) + 1) / 2) * η := by
  have hnorm : ∀ i, ‖e i‖ = (i : ℝ) * η := fun i ↦ by
    induction i with
    | zero => simpa using h0
    | succ k ih => rw [hstep k, ih]; push_cast; ring
  refine ⟨hnorm, fun K ↦ ?_⟩; rw [cumulativeRolloutError_apply]
  simpa only [Finset.sum_congr rfl fun i _ ↦ hnorm i] using sum_Icc_one_nat_mul K η

/-- Positivity of `2 * ((1 - w) + κ_A * w)` under Assumptions 4–5 (`arxiv.tex:1982, 2051`). -/
theorem two_mul_gain_factor_pos {w κ_A : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hκ : 0 ≤ κ_A) :
    0 < 2 * ((1 - w) + κ_A * w) := by nlinarith

private theorem gain_pos {εF εA DA : ℕ → ℝ} {η w κ_A : ℝ}
    (hCons : IsFairOneStepConsistency εF εA η w) (hGain : HasBoundedLatentGain DA κ_A w η) :
    0 < 2 * ((1 - w) + κ_A * w) :=
  two_mul_gain_factor_pos ((isFairOneStepConsistency_iff _ _ _ _).mp hCons).2.2.2.1
    ((isFairOneStepConsistency_iff _ _ _ _).mp hCons).2.2.2.2
    ((hasBoundedLatentGain_iff _ _ _ _).mp hGain).1

/-- Division-free cumulative error comparison (`arxiv.tex:1978-1985, 2044-2058`). -/
theorem rollout_error_ratio_mul_le {εF εA eF eA DA : ℕ → ℝ} {c₁ η w κ_A : ℝ} (hc₁ : 0 ≤ c₁)
    (hCons : IsFairOneStepConsistency εF εA η w) (hGain : HasBoundedLatentGain DA κ_A w η)
    (heF_lo : ∀ i : ℕ, 1 ≤ i → c₁ * (i : ℝ) * η ≤ eF i)
    (heA_le : ∀ i, eA i ≤ (1 - w) * η + DA i) (K : ℕ) :
    c₁ * ((K : ℝ) + 1) * cumulativeRolloutError eA K ≤
      2 * ((1 - w) + κ_A * w) * cumulativeRolloutError eF K := by
  have hA := mul_le_mul_of_nonneg_left (afno_cumulative_error_le hGain heA_le K)
    (mul_nonneg hc₁ (by positivity : 0 ≤ (K : ℝ) + 1))
  have hF := mul_le_mul_of_nonneg_left (sum_Icc_linear_lb heF_lo K) (gain_pos hCons hGain).le
  linarith

/-- Guarded ratio lower bound (`arxiv.tex:1980-1982, 2046-2052`) assuming
`0 < cumulativeRolloutError eA K` to prevent division-by-zero artifacts. -/
theorem rollout_error_ratio_ge {εF εA eF eA DA : ℕ → ℝ} {c₁ η w κ_A : ℝ} (hc₁ : 0 ≤ c₁)
    (hCons : IsFairOneStepConsistency εF εA η w) (hGain : HasBoundedLatentGain DA κ_A w η)
    (heF_lo : ∀ i : ℕ, 1 ≤ i → c₁ * (i : ℝ) * η ≤ eF i)
    (heA_le : ∀ i, eA i ≤ (1 - w) * η + DA i) {K : ℕ}
    (heA_pos : 0 < cumulativeRolloutError eA K) :
    c₁ * ((K : ℝ) + 1) / (2 * ((1 - w) + κ_A * w)) ≤
      cumulativeRolloutError eF K / cumulativeRolloutError eA K := by
  rw [div_le_div_iff₀ (gain_pos hCons hGain) heA_pos]
  linarith [rollout_error_ratio_mul_le hc₁ hCons hGain heF_lo heA_le K]

/-- Asymptotic ratio lower bound `E_K^F / E_K^A = Ω(K)` (`arxiv.tex:1984, 2055-2057`), guarded
by eventual positivity `∀ᶠ K in atTop, 0 < cumulativeRolloutError eA K`. -/
theorem rollout_error_ratio_isOmega {εF εA eF eA DA : ℕ → ℝ} {c₁ η w κ_A : ℝ} (hc₁ : 0 < c₁)
    (hCons : IsFairOneStepConsistency εF εA η w) (hGain : HasBoundedLatentGain DA κ_A w η)
    (heF_lo : ∀ i : ℕ, 1 ≤ i → c₁ * (i : ℝ) * η ≤ eF i)
    (heA_le : ∀ i, eA i ≤ (1 - w) * η + DA i)
    (heA_pos : ∀ᶠ K in atTop, 0 < cumulativeRolloutError eA K) :
    (fun K : ℕ ↦ (K : ℝ)) =O[atTop]
      (fun K : ℕ ↦ cumulativeRolloutError eF K / cumulativeRolloutError eA K) := by
  have hden := gain_pos hCons hGain
  let C : ℝ := 2 * ((1 - w) + κ_A * w) / c₁
  refine Asymptotics.IsBigO.of_bound C (heA_pos.mono fun K hK_pos ↦ ?_)
  have hratio_K : c₁ * (K : ℝ) / (2 * ((1 - w) + κ_A * w)) ≤
      cumulativeRolloutError eF K / cumulativeRolloutError eA K :=
    (by gcongr; linarith : c₁ * (K : ℝ) / (2 * ((1 - w) + κ_A * w)) ≤
        c₁ * ((K : ℝ) + 1) / (2 * ((1 - w) + κ_A * w))).trans
      (rollout_error_ratio_ge hc₁.le hCons hGain heF_lo heA_le hK_pos)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg K), Real.norm_of_nonneg
    (le_trans (div_nonneg (mul_nonneg hc₁.le (Nat.cast_nonneg K)) hden.le) hratio_K)]
  calc (K : ℝ) = C * (c₁ * (K : ℝ) / (2 * ((1 - w) + κ_A * w))) := by
        dsimp [C]
        rw [div_mul_div_comm, ← mul_assoc _ c₁ (K : ℝ), mul_comm c₁ _,
          mul_div_cancel_left₀ _ (mul_pos hden hc₁).ne']
    _ ≤ C * (cumulativeRolloutError eF K / cumulativeRolloutError eA K) :=
        mul_le_mul_of_nonneg_left hratio_K (div_pos hden hc₁).le

/-- Asymptotic ratio lower bound `E_K^F / E_K^A = Ω(K)` directly from the neutral FNO asymptotic
`e_i^F ~ i * η` (`arxiv.tex:1961-1985, 2044-2058`), guarded by eventual denominator positivity
`∀ᶠ K in atTop, 0 < cumulativeRolloutError eA K`. -/
theorem rollout_error_ratio_isOmega_of_tendsto {εF εA eF eA DA : ℕ → ℝ} {η w κ_A : ℝ}
    (hCons : IsFairOneStepConsistency εF εA η w) (hGain : HasBoundedLatentGain DA κ_A w η)
    (htend : Tendsto (fun i : ℕ ↦ eF i / ((i : ℝ) * η)) atTop (𝓝 1))
    (heA_le : ∀ i, eA i ≤ (1 - w) * η + DA i)
    (heA_pos : ∀ᶠ K in atTop, 0 < cumulativeRolloutError eA K) :
    (fun K : ℕ ↦ (K : ℝ)) =O[atTop]
      (fun K : ℕ ↦ cumulativeRolloutError eF K / cumulativeRolloutError eA K) := by
  obtain ⟨hη, _, _, _, _⟩ := (isFairOneStepConsistency_iff εF εA η w).mp hCons
  have hden := gain_pos hCons hGain
  have hF_equiv := (fno_cumulative_error_isEquivalent_and_isTheta hη htend).1
  have hF_ge : ∀ᶠ K : ℕ in atTop,
      (((K : ℝ) * ((K : ℝ) + 1) / 4) * η) ≤ cumulativeRolloutError eF K := by
    have hmem : ∀ᶠ K : ℕ in atTop,
        cumulativeRolloutError eF K / (((K : ℝ) * ((K : ℝ) + 1) / 2) * η) ∈
          Set.Ici (1 / 2 : ℝ) :=
      hF_equiv.eventually (Ici_mem_nhds (by norm_num))
    filter_upwards [hmem, eventually_ge_atTop 1] with K hK_mem hK1
    have hS_pos : 0 < ((K : ℝ) * ((K : ℝ) + 1) / 2) * η := by
      have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
      positivity
    have hle := (le_div_iff₀ hS_pos).mp hK_mem
    linarith
  let C : ℝ := 4 * ((1 - w) + κ_A * w)
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hF_ge, heA_pos, eventually_ge_atTop 1] with K hKF hKA_pos hK1
  have hKA_le : cumulativeRolloutError eA K ≤ (K : ℝ) * ((1 - w) + κ_A * w) * η :=
    afno_cumulative_error_le hGain heA_le K
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hmul : (K : ℝ) * cumulativeRolloutError eA K ≤
      C * cumulativeRolloutError eF K := by
    have h1 : (K : ℝ) * cumulativeRolloutError eA K ≤
        (K : ℝ) ^ 2 * (((1 - w) + κ_A * w) * η) := by
      have hmul' := mul_le_mul_of_nonneg_left hKA_le hK_pos.le
      linarith [show (K : ℝ) * ((K : ℝ) * ((1 - w) + κ_A * w) * η) =
          (K : ℝ) ^ 2 * (((1 - w) + κ_A * w) * η) by ring]
    have h2 : (K : ℝ) ^ 2 * (((1 - w) + κ_A * w) * η) ≤
        C * cumulativeRolloutError eF K := by
      have hK2 : (K : ℝ) ^ 2 ≤ (K : ℝ) * ((K : ℝ) + 1) := by nlinarith
      have hS2 : (K : ℝ) ^ 2 / 4 * η ≤ cumulativeRolloutError eF K := by
        have : (K : ℝ) ^ 2 / 4 * η ≤ ((K : ℝ) * ((K : ℝ) + 1) / 4) * η := by gcongr
        exact this.trans hKF
      have hC_mul := mul_le_mul_of_nonneg_left hS2 hC_pos.le
      linarith [show C * ((K : ℝ) ^ 2 / 4 * η) = (K : ℝ) ^ 2 * (((1 - w) + κ_A * w) * η) by
        dsimp [C]; ring]
    exact h1.trans h2
  have hdiv : (K : ℝ) ≤ C * (cumulativeRolloutError eF K / cumulativeRolloutError eA K) := by
    rw [mul_div_assoc', le_div_iff₀ hKA_pos]
    exact hmul
  have hKF_nonneg : 0 ≤ cumulativeRolloutError eF K := by
    have : 0 ≤ ((K : ℝ) * ((K : ℝ) + 1) / 4) * η := by positivity
    exact this.trans hKF
  rw [Real.norm_of_nonneg hK_pos.le, Real.norm_of_nonneg (div_nonneg hKF_nonneg hKA_pos.le)]
  exact hdiv

/-- Proposition 2 + Proposition 3 combined ratio bound (`arxiv.tex:1975-1985, 2007-2058`):
derives the AFNO per-step decomposition from `IsDecoderLipschitz` and `reconResidual ≤ (1 - w) * η`,
and concludes `E_K^F / E_K^A = Ω(K)` under `e_i^F ~ i * η` and eventual positivity of `E_K^A`. -/
theorem rollout_error_ratio_isOmega_from_prop2 {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {Z : Set F} {Dec : F → E} {L_dec : ℝ≥0}
    (hDec : IsDecoderLipschitz Z Dec L_dec) {zHat z : ℕ → F} {u : ℕ → E}
    (hzHat : ∀ i, zHat i ∈ Z) (hz : ∀ i, z i ∈ Z) {εF εA eF : ℕ → ℝ} {η w κ_A : ℝ}
    (hCons : IsFairOneStepConsistency εF εA η w)
    (hGain : HasBoundedLatentGain (fun i ↦ (L_dec : ℝ) * ‖rolloutError zHat z i‖) κ_A w η)
    (hrec : ∀ i, reconResidual Dec z u i ≤ (1 - w) * η)
    (htend : Tendsto (fun i : ℕ ↦ eF i / ((i : ℝ) * η)) atTop (𝓝 1))
    (heA_pos : ∀ᶠ K in atTop, 0 < cumulativeRolloutError (fun i ↦ ‖Dec (zHat i) - u i‖) K) :
    (fun K : ℕ ↦ (K : ℝ)) =O[atTop]
      (fun K : ℕ ↦ cumulativeRolloutError eF K /
        cumulativeRolloutError (fun i ↦ ‖Dec (zHat i) - u i‖) K) := by
  have heA_le : ∀ i,
      ‖Dec (zHat i) - u i‖ ≤ (1 - w) * η + (L_dec : ℝ) * ‖rolloutError zHat z i‖ := fun i ↦ by
    have h := afno_physical_error_le hDec (by rw [zero_add]; exact hzHat i)
      (by rw [zero_add]; exact hz i) (uHat := fun k ↦ Dec (zHat k)) (u := u) (t₀ := 0) rfl
    rw [zero_add] at h; linarith [hrec i]
  exact rollout_error_ratio_isOmega_of_tendsto hCons hGain htend heA_le heA_pos

end Papers.arxiv_2605_25413
