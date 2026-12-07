module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_00291.PhysicalControl
public import Papers.arxiv_2610_00291.SymmetricFrontier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strict Physical Gap with Noisy Observations and Statistical-Kinetic Obstruction

Formalization of Section 8, Theorem 8, the concrete
three-sample finite-cap certificate (Section 8.1), and Proposition 9 (Eq. (67),
Section 8.2) of *When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of
Binary Classification* (`arXiv:2610.00291v1`).

## Main declarations

- **Theorem 8**:
  - `combined_physical_gap_certificate`: explicit finite-cap lower bound
    $C_{T,\Lambda}(\varepsilon) - C_{I,\Lambda}(R_D^Y(\varepsilon)) \ge
    \frac{q_T^2 - q^2}{\mathsf{B}} - \frac{q \ln(1 + c)}{\tau \Lambda}$
    (Eq. (62)) from any interior-probability information and task
    witness encoders.
  - `strict_physical_gap_noisy_observations`: existence of a finite rate cap $\Lambda_0 > 0$ such
    that for every $\Lambda > \Lambda_0$, both problems are feasible and
    $C_{I,\Lambda}(R_D^Y(\varepsilon)) < C_{T,\Lambda}(\varepsilon)$, constructed via
    $\alpha$-rescaling of the task-optimal threshold encoder and $\beta$-rescaling of the
    symmetric Bayes rule.
- **Section 8.1 (`concrete_three_sample_certificate`)**:
  - `threeSampleBSCChannel`, `threeSampleCount`, `threeSampleInfoWitness`,
    `threeSampleTaskWitness`, and `concrete_three_sample_certificate` for $n = 3$, $\nu = 1/5$,
    $\varepsilon = 1/5$, $\tau = \mathsf{B} = 1$, and $\Lambda = 50$, certifying
    $C_{T,50}(1/5) - C_{I,50}(R_D^Y(1/5)) \ge 20883 / 1000000 > 0$.
- **Section 8.2 & Proposition 9**:
  - `terminalTraj_le_one_sub_exp`: $x_d(\tau) \le 1 - e^{-\Lambda \tau}$ under rate cap $\Lambda$.
  - `bayes_floor_obstruction`: $e(K_\Pi) \ge r + e^{-\Lambda \tau}(1/2 - r)$
    (Eq. (67)).
  - `bayesFloor_unattainable_at_finite_rate` and `necessary_rate_duration_bound`: unattainability
    of exact data Bayes error at finite $\Lambda \tau$ and necessary bound
    $\Lambda \tau \ge \ln \frac{1/2 - r}{\varepsilon - r}$.

## Source correspondence

In `main.tex` (`arXiv:2610.00291v1`):

- Section 8: Theorem 8 and
  Eq. (62).
- Section 8.1 (`A concrete finite-cap, finite-sample certificate`).
- Section 8.2 (`A statistical--kinetic feasibility obstruction`): Proposition 9 and
  Eq. (67).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Interval
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

/-! ### Theorem 8: Strict physical gap with noisy observations and finite rates -/

section Theorem7CombinedGap

variable {D : Type*} [Fintype D]

private lemma encoderMass_smul (W : DiscreteChannel Bool D) (α : ℝ) (k : D → ℝ) :
    encoderMass W (fun d ↦ α * k d) = α * encoderMass W k := by
  rw [encoderMass_def, encoderMass_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

private lemma encoderContrast_smul (W : DiscreteChannel Bool D) (α : ℝ) (k : D → ℝ) :
    encoderContrast W (fun d ↦ α * k d) = α * encoderContrast W k := by
  rw [encoderContrast_def, encoderContrast_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

private lemma taskOptTransport_le_encoderMass_of_feasible {W : DiscreteChannel Bool D} {T : D → D}
    (hW : IsSymmBinaryExperiment W T) {ε : ℝ} (hr : bayesFloor W < ε) (hε : ε < 1 / 2)
    {K : DiscreteChannel D Bool} (hK : K ∈ taskFeasible W ε) :
    taskOptTransport W ε ≤ encoderMass W (encoderProb K) := by
  rw [taskOptTransport_eq_sInf_taskFeasible hW hr.le hε.le]
  refine csInf_le
    ⟨0, by rintro _ ⟨K', _, rfl⟩; exact encoderMass_nonneg W (isEncoder_encoderProb K')⟩
    ⟨K, hK, rfl⟩

/-- **Explicit finite-cap certificate (Eq. (62), Theorem 8)**:
given an informative symmetric experiment `(W, T)` with $r < \varepsilon < 1/2$, an
information-feasible encoder `k_info` with $0 < q = q(k_{\mathrm{info}}) < q_T(\varepsilon)$ and
$\max_d k_{\mathrm{info}}(d) \le \kappa_{\mathrm{info}} < 1$, and a task-feasible encoder `k_task`
with $\max_d k_{\mathrm{task}}(d) \le \kappa_{\mathrm{task}} < 1$, whenever both satisfy their
regularization rate thresholds at cap $\Lambda$,
$C_{T,\Lambda}(\varepsilon) - C_{I,\Lambda}(R_D^Y(\varepsilon)) \ge
\frac{q_T^2 - q^2}{\mathsf{B}} - \frac{q \ln(1 + c)}{\tau \Lambda}$, which is strictly positive
whenever $\Lambda > \frac{\mathsf{B} q \ln(1 + c)}{\tau (q_T^2 - q^2)}$. -/
theorem combined_physical_gap_certificate {W : DiscreteChannel Bool D} {T : D → D}
    (hW : IsSymmBinaryExperiment W T) {ε τ B Λ : ℝ}
    (hr : bayesFloor W < ε) (hε : ε < 1 / 2) (hτ : 0 < τ) (hB : 0 < B)
    {k_info : D → ℝ} {κ_info : ℝ}
    (hk_info : IsEncoder k_info)
    (hq_info_pos : 0 < encoderMass W k_info)
    (hq_info_lt : encoderMass W k_info < taskOptTransport W ε)
    (hmi_info : minTargetInfo W ε ≤ targetMI W (encoderChannel k_info hk_info))
    (hκ_info1 : κ_info < 1)
    (hk_info_le : ∀ d : D, k_info d ≤ κ_info)
    (hΛ_I1 : (Real.exp (encoderMass W k_info / B) - 1)⁻¹ / τ < Λ)
    (hΛ_I2 : κ_info * (1 + (Real.exp (encoderMass W k_info / B) - 1)⁻¹) /
      (τ * (1 - κ_info)) ≤ Λ)
    {k_task : D → ℝ} {κ_task : ℝ}
    (hk_task : IsEncoder k_task)
    (htask : bayesRisk W (encoderChannel k_task hk_task) ≤ ε)
    (hq_task_pos : 0 < encoderMass W k_task)
    (hκ_task1 : κ_task < 1)
    (hk_task_le : ∀ d : D, k_task d ≤ κ_task)
    (hΛ_T1 : (Real.exp (encoderMass W k_task / B) - 1)⁻¹ / τ < Λ)
    (hΛ_T2 : κ_task * (1 + (Real.exp (encoderMass W k_task / B) - 1)⁻¹) /
      (τ * (1 - κ_task)) ≤ Λ) :
    let qT := taskOptTransport W ε
    let q := encoderMass W k_info
    let c := (Real.exp (q / B) - 1)⁻¹
    let gap := (qT ^ 2 - q ^ 2) / B - q * Real.log (1 + c) / (τ * Λ)
    taskMinEP W τ B Λ ε < ⊤ ∧
      infoMinEP W τ B Λ (minTargetInfo W ε) < ⊤ ∧
      ENNReal.ofReal (qT ^ 2 / B) ≤ taskMinEP W τ B Λ ε ∧
      infoMinEP W τ B Λ (minTargetInfo W ε) ≤
        ENNReal.ofReal (q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c)) ∧
      gap ≤ (taskMinEP W τ B Λ ε).toReal -
        (infoMinEP W τ B Λ (minTargetInfo W ε)).toReal ∧
      ENNReal.ofReal gap ≤
        taskMinEP W τ B Λ ε - infoMinEP W τ B Λ (minTargetInfo W ε) ∧
      (B * q * Real.log (1 + c) / (τ * (qT ^ 2 - q ^ 2)) < Λ →
        0 < gap ∧ infoMinEP W τ B Λ (minTargetInfo W ε) < taskMinEP W τ B Λ ε) := by
  dsimp only
  set qT := taskOptTransport W ε
  set q := encoderMass W k_info
  set c := (Real.exp (q / B) - 1)⁻¹
  have hΛ_pos : 0 < Λ :=
    (div_pos (inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hq_info_pos hB))))
      hτ).trans hΛ_I1
  obtain ⟨hadm_I, hend_I, _, hmob_I, hep_I, _, _⟩ := explicit_finite_cap_protocol
    W hτ hB hκ_info1 hk_info.nonneg hk_info_le hq_info_pos hΛ_I1 hΛ_I2
  have hch_I : encoderChannel (fun d ↦ regTraj τ k_info d τ) (isEncoder_terminalTraj hadm_I) =
      encoderChannel k_info hk_info := by congr 1; exact funext hend_I
  have hinfo_upper : infoMinEP W τ B Λ (minTargetInfo W ε) ≤
      ENNReal.ofReal (q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c)) :=
    hep_I ▸ infoMinEP_le_of_feasible hadm_I (by rw [mem_infoFeasible_iff, hch_I]; exact hmi_info)
      hmob_I
  obtain ⟨hadm_T, hend_T, _, hmob_T, hep_T, _, _⟩ := explicit_finite_cap_protocol
    W hτ hB hκ_task1 hk_task.nonneg hk_task_le hq_task_pos hΛ_T1 hΛ_T2
  have hch_T : encoderChannel (fun d ↦ regTraj τ k_task d τ) (isEncoder_terminalTraj hadm_T) =
      encoderChannel k_task hk_task := by congr 1; exact funext hend_T
  have htask_upper : taskMinEP W τ B Λ ε ≤
      ENNReal.ofReal ((encoderMass W k_task) ^ 2 / B +
        encoderMass W k_task / (τ * Λ) *
          Real.log (1 + (Real.exp (encoderMass W k_task / B) - 1)⁻¹)) :=
    hep_T ▸ taskMinEP_le_of_feasible hadm_T (by rw [mem_taskFeasible_iff, hch_T]; exact htask)
      hmob_T
  have hqT_pos : 0 < qT := (strict_finite_observation_gap hW hr hε).1
  have htask_lower : ENNReal.ofReal (qT ^ 2 / B) ≤ taskMinEP W τ B Λ ε := by
    refine le_taskMinEP fun x rP rM hadm hfeas hmob ↦ ?_
    have hmass_ge : qT ≤ encoderMass W (fun d ↦ x d τ) := by
      have h1 := taskOptTransport_le_encoderMass_of_feasible hW hr hε hfeas
      rwa [encoderProb_encoderChannel] at h1
    have hsq_le : qT ^ 2 / B ≤ (encoderMass W (fun d ↦ x d τ)) ^ 2 / B :=
      div_le_div_of_nonneg_right (by nlinarith) hB.le
    exact (ENNReal.ofReal_le_ofReal hsq_le).trans ((discrete_transport_bound W hadm).2 hB hmob)
  have htask_lt_top := htask_upper.trans_lt ENNReal.ofReal_lt_top
  have hinfo_lt_top := hinfo_upper.trans_lt ENNReal.ofReal_lt_top
  have hc_pos : 0 < c :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hq_info_pos hB)))
  have hlog_pos : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  have htoReal_T : qT ^ 2 / B ≤ (taskMinEP W τ B Λ ε).toReal := by
    simpa [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg qT) hB.le)] using
      ENNReal.toReal_mono htask_lt_top.ne htask_lower
  have htoReal_I : (infoMinEP W τ B Λ (minTargetInfo W ε)).toReal ≤
      q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c) := by
    have hpos : 0 ≤ q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c) :=
      add_nonneg (div_nonneg (sq_nonneg q) hB.le)
        (mul_nonneg (div_nonneg hq_info_pos.le (mul_pos hτ hΛ_pos).le) hlog_pos.le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinfo_upper).trans_eq
      (ENNReal.toReal_ofReal hpos)
  set gap := (qT ^ 2 - q ^ 2) / B - q * Real.log (1 + c) / (τ * Λ)
  have hreal_gap : gap ≤
      (taskMinEP W τ B Λ ε).toReal - (infoMinEP W τ B Λ (minTargetInfo W ε)).toReal := by
    have halg : gap = qT ^ 2 / B - (q ^ 2 / B + q / (τ * Λ) * Real.log (1 + c)) := by
      dsimp [gap]; ring
    linarith
  have henn_gap : ENNReal.ofReal gap ≤
      taskMinEP W τ B Λ ε - infoMinEP W τ B Λ (minTargetInfo W ε) := by
    rcases le_total gap 0 with hle | hgt
    · rw [ENNReal.ofReal_of_nonpos hle]; exact bot_le
    · have hinfo_le_task : infoMinEP W τ B Λ (minTargetInfo W ε) ≤ taskMinEP W τ B Λ ε :=
        (ENNReal.toReal_le_toReal hinfo_lt_top.ne htask_lt_top.ne).mp (by linarith)
      rw [← ENNReal.ofReal_toReal htask_lt_top.ne, ← ENNReal.ofReal_toReal hinfo_lt_top.ne,
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal_gap
  refine ⟨htask_lt_top, hinfo_lt_top, htask_lower, hinfo_upper, hreal_gap, henn_gap, fun hstr ↦ ?_⟩
  have hdiff_pos : 0 < qT ^ 2 - q ^ 2 := by nlinarith
  have hmul := (div_lt_iff₀ (mul_pos hτ hdiff_pos)).mp hstr
  have hgap_pos : 0 < gap := by
    dsimp [gap]; rw [sub_pos, div_lt_div_iff₀ (mul_pos hτ hΛ_pos) hB]; nlinarith
  have htoReal_T_pos : 0 < (taskMinEP W τ B Λ ε).toReal :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hqT_pos) hB) htoReal_T
  have hstrict_enn : infoMinEP W τ B Λ (minTargetInfo W ε) < taskMinEP W τ B Λ ε := by
    rw [← ENNReal.ofReal_toReal hinfo_lt_top.ne, ← ENNReal.ofReal_toReal htask_lt_top.ne,
      ENNReal.ofReal_lt_ofReal_iff htoReal_T_pos]
    linarith
  exact ⟨hgap_pos, hstrict_enn⟩

/-- **Theorem 8 (Strict physical gap with noisy observations and finite
rates)**: for every informative finite symmetric experiment `(W, T)`, interior error target
$r < \varepsilon < 1/2$, duration $\tau > 0$, and mobility budget $\mathsf{B} > 0$, there exists
a finite rate cap $\Lambda_0 > 0$ such that for all $\Lambda > \Lambda_0$, both physical writing
problems are feasible and $C_{I,\Lambda}(R_D^Y(\varepsilon)) < C_{T,\Lambda}(\varepsilon)$. -/
theorem strict_physical_gap_noisy_observations {W : DiscreteChannel Bool D} {T : D → D}
    (hW : IsSymmBinaryExperiment W T) {ε τ B : ℝ}
    (hr : bayesFloor W < ε) (hε : ε < 1 / 2) (hτ : 0 < τ) (hB : 0 < B) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ Λ : ℝ, Λ₀ < Λ →
      taskMinEP W τ B Λ ε < ⊤ ∧
        infoMinEP W τ B Λ (minTargetInfo W ε) < ⊤ ∧
        infoMinEP W τ B Λ (minTargetInfo W ε) < taskMinEP W τ B Λ ε := by
  set qT := taskOptTransport W ε
  obtain ⟨hqT_pos, hqT_lt_p, hp_half, _⟩ := strict_finite_observation_gap hW hr hε
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq hW hr.le hε.le
  have hqT_01 : qT ∈ Icc (0 : ℝ) 1 := ⟨hqT_mem.1, hqT_mem.2.trans (by norm_num)⟩
  have hqT_lt_half : qT < 1 / 2 := lt_of_lt_of_le hqT_lt_p hp_half
  have hδ_pos : 0 < 1 / 2 - ε := sub_pos.mpr hε
  have hA_le_qT : 1 / 2 - ε ≤ qT := by
    rw [← hqT_eq]; exact confidenceFrontier_le_self W hqT_01.1 hqT_01.2
  have hstrict_fano : rateDistortion ε < miCurve qT (1 / 2 - ε) := by
    have hfano := rateDistortion_lt_miCurve (q := qT) (A := 1 / 2 - ε)
      hδ_pos.ne' (by rwa [abs_of_pos hδ_pos]) hqT_lt_half
    rwa [abs_of_pos hδ_pos, sub_sub_cancel] at hfano
  let g : ℝ → ℝ := fun α ↦ miCurve (α * qT) (α * (1 / 2 - ε))
  have hg_cont : Continuous g :=
    continuous_miCurve.comp ((continuous_id.mul continuous_const).prodMk
      (continuous_id.mul continuous_const))
  have hg_one : rateDistortion ε < g 1 := by simpa [g] using hstrict_fano
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
    (g 1 - rateDistortion ε) (sub_pos.mpr hg_one)
  let α : ℝ := 1 - min (1 / 2) (δ₁ / 2)
  have hα_pos : 0 < α := by
    dsimp [α]; linarith [min_le_left (1 / 2 : ℝ) (δ₁ / 2)]
  have hα_lt_one : α < 1 := by
    dsimp [α]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ₁_pos)]
  have hα_dist : dist α 1 < δ₁ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    dsimp [α]; linarith [min_le_right (1 / 2 : ℝ) (δ₁ / 2)]
  have hg_α : rateDistortion ε < g α := by
    have h1 := hδ₁_ball hα_dist
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  let kT := thresholdKernel W (scoreOrder W) qT
  have hkT := isEncoder_thresholdKernel W (scoreOrder W) qT
  let k_info : D → ℝ := fun d ↦ α * kT d
  have hk_info : IsEncoder k_info := isEncoder_iff.mpr fun d ↦
    ⟨mul_nonneg hα_pos.le (hkT.nonneg d),
      (mul_le_mul_of_nonneg_left (hkT.le_one d) hα_pos.le).trans (by linarith)⟩
  have hk_info_le : ∀ d : D, k_info d ≤ α := fun d ↦ by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (hkT.le_one d) hα_pos.le
  have hmass_info : encoderMass W k_info = α * qT := by
    rw [encoderMass_smul, encoderMass_thresholdKernel W (scoreOrder W) hqT_01.1 hqT_01.2]
  have hcontr_info : encoderContrast W k_info = α * (1 / 2 - ε) := by
    rw [encoderContrast_smul, encoderContrast_thresholdKernel_scoreOrder W qT, hqT_eq]
  have hq_info_pos : 0 < encoderMass W k_info := by rw [hmass_info]; exact mul_pos hα_pos hqT_pos
  have hq_info_lt : encoderMass W k_info < qT := by
    rw [hmass_info]; nlinarith
  have hmi_info : minTargetInfo W ε ≤ targetMI W (encoderChannel k_info hk_info) := by
    rw [minTargetInfo_eq_rateDistortion hW hr.le hε.le, targetMI_encoderChannel,
      hmass_info, hcontr_info, ← miCurve_def]
    exact hg_α.le
  let S := totalContrast W
  have hS_pos : 0 < S := hW.totalContrast_pos
  have hδ_lt_S : 1 / 2 - ε < S := by rw [bayesFloor_def] at hr; dsimp [S]; linarith
  let β : ℝ := ((1 / 2 - ε) / S + 1) / 2
  have hβ0_lt_one : (1 / 2 - ε) / S < 1 := (div_lt_one hS_pos).mpr hδ_lt_S
  have hβ_pos : 0 < β := by
    dsimp [β]; linarith [div_nonneg hδ_pos.le hS_pos.le]
  have hβ_lt_one : β < 1 := by dsimp [β]; linarith
  have hβ_gt_ratio : (1 / 2 - ε) / S < β := by dsimp [β]; linarith
  let kB := bayesOptimalEncoder W
  have hkB := isEncoder_bayesOptimalEncoder W
  let k_task : D → ℝ := fun d ↦ β * kB d
  have hk_task : IsEncoder k_task := isEncoder_iff.mpr fun d ↦
    ⟨mul_nonneg hβ_pos.le (hkB.nonneg d),
      (mul_le_mul_of_nonneg_left (hkB.le_one d) hβ_pos.le).trans (by linarith)⟩
  have hk_task_le : ∀ d : D, k_task d ≤ β := fun d ↦ by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (hkB.le_one d) hβ_pos.le
  have hmass_task : encoderMass W k_task = β * (1 / 2) := by
    rw [encoderMass_smul, encoderMass_bayesOptimalEncoder_of_symm hW]
  have hq_task_pos : 0 < encoderMass W k_task := by rw [hmass_task]; linarith
  have hcontr_task : encoderContrast W k_task = β * S := by
    rw [encoderContrast_smul, encoderContrast_bayesOptimalEncoder W]
  have htask_feas : bayesRisk W (encoderChannel k_task hk_task) ≤ ε := by
    rw [bayesRisk_encoderChannel, bayesRiskKernel_def, hcontr_task,
      abs_of_nonneg (mul_nonneg hβ_pos.le hS_pos.le)]
    have hmul := (div_lt_iff₀ hS_pos).mp hβ_gt_ratio
    linarith
  set qI := encoderMass W k_info
  set qK := encoderMass W k_task
  set cI := (Real.exp (qI / B) - 1)⁻¹
  set cK := (Real.exp (qK / B) - 1)⁻¹
  let tI1 := cI / τ
  let tI2 := α * (1 + cI) / (τ * (1 - α))
  let tT1 := cK / τ
  let tT2 := β * (1 + cK) / (τ * (1 - β))
  let tStr := B * qI * Real.log (1 + cI) / (τ * (qT ^ 2 - qI ^ 2))
  let Λ₀ := max (1 : ℝ) (max (max tI1 tI2) (max (max tT1 tT2) tStr))
  refine ⟨Λ₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun Λ hΛ ↦ ?_⟩
  have h1 : tI1 < Λ := (le_trans (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hΛ
  have h2 : tI2 ≤ Λ := ((le_trans (le_max_right _ _)
    ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hΛ).le
  have h3 : tT1 < Λ := (le_trans ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hΛ
  have h4 : tT2 ≤ Λ := ((le_trans ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hΛ).le
  have h5 : tStr < Λ := (le_trans (le_max_right _ _)
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hΛ
  obtain ⟨ht_top, hi_top, _, _, _, _, hstrict_imp⟩ := combined_physical_gap_certificate
    hW hr hε hτ hB hk_info hq_info_pos hq_info_lt hmi_info hα_lt_one hk_info_le h1 h2
    hk_task htask_feas hq_task_pos hβ_lt_one hk_task_le h3 h4
  exact ⟨ht_top, hi_top, (hstrict_imp h5).2⟩

end Theorem7CombinedGap

/-! ### Section 8.1: Concrete finite-cap, finite-sample certificate -/

section ConcreteThreeSampleCertificate

/-- Three-sample i.i.d. $\mathrm{BSC}(1/5)$ observation channel
$W(x \mid y) = \prod_{i=1}^3 \bigl((4/5)\mathbf{1}_{x_i = y} +
(1/5)\mathbf{1}_{x_i \ne y}\bigr)$. -/
def threeSampleBSCChannel : DiscreteChannel Bool (Fin 3 → Bool) :=
  fun y ↦ PMF.ofFintype
    (fun x : Fin 3 → Bool ↦
      ∏ i : Fin 3, if x i = y then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5))
    (by
      rw [← Fintype.prod_sum (fun (_ : Fin 3) (b : Bool) ↦
        if b = y then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5))]
      have hfactor : ∀ _ : Fin 3,
          (∑ b : Bool, if b = y then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5)) = 1 :=
        fun _ ↦ by
          rw [Fintype.sum_bool]
          cases y
          · simp only [↓reduceIte, Bool.true_eq_false]
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, ENNReal.ofReal_one]
          · simp only [↓reduceIte, Bool.false_eq_true]
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              show (4 : ℝ) / 5 + 1 / 5 = 1 by norm_num, ENNReal.ofReal_one]
      exact Finset.prod_eq_one fun i _ ↦ hfactor i)

/-- Definitional expansion of `threeSampleBSCChannel`. -/
lemma threeSampleBSCChannel_def :
    threeSampleBSCChannel = fun y ↦ PMF.ofFintype
      (fun x : Fin 3 → Bool ↦
        ∏ i : Fin 3, if x i = y then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5))
      (by
        rw [← Fintype.prod_sum (fun (_ : Fin 3) (b : Bool) ↦
          if b = y then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5))]
        have hfactor : ∀ _ : Fin 3,
            (∑ b : Bool, if b = y then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5)) = 1 :=
          fun _ ↦ by
            rw [Fintype.sum_bool]
            cases y
            · simp only [↓reduceIte, Bool.true_eq_false]
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
                show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, ENNReal.ofReal_one]
            · simp only [↓reduceIte, Bool.false_eq_true]
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
                show (4 : ℝ) / 5 + 1 / 5 = 1 by norm_num, ENNReal.ofReal_one]
        exact Finset.prod_eq_one fun i _ ↦ hfactor i) := by rfl

@[simp, grind =]
theorem threeSampleBSCChannel_apply (y : Bool) (x : Fin 3 → Bool) :
    threeSampleBSCChannel y x =
      ∏ i : Fin 3, if x i = y then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (1 / 5) := by rfl

/-- Real-valued transition probability of `threeSampleBSCChannel`. -/
theorem toReal_threeSampleBSCChannel_apply (y : Bool) (x : Fin 3 → Bool) :
    (threeSampleBSCChannel y x).toReal =
      ∏ i : Fin 3, if x i = y then (4 / 5 : ℝ) else 1 / 5 := by
  rw [threeSampleBSCChannel_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 5)]

/-- Number of `true` samples in a 3-bit observation $x \in \{0, 1\}^3$. -/
def threeSampleCount (x : Fin 3 → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 ↦ x i = true).card

/-- Definitional expansion of `threeSampleCount`. -/
lemma threeSampleCount_def (x : Fin 3 → Bool) :
    threeSampleCount x = (Finset.univ.filter fun i : Fin 3 ↦ x i = true).card := by rfl

/-- `threeSampleCount x ≤ 3` for every `x : Fin 3 → Bool`. -/
theorem threeSampleCount_le_three (x : Fin 3 → Bool) : threeSampleCount x ≤ 3 := by
  rw [threeSampleCount_def]
  exact (Finset.card_le_univ _).trans_eq (by simp)

/-- Bitwise complement involution on `Fin 3 → Bool`. -/
def threeSampleInvolution (x : Fin 3 → Bool) : Fin 3 → Bool := fun i ↦ !(x i)

/-- Definitional expansion of `threeSampleInvolution`. -/
lemma threeSampleInvolution_def (x : Fin 3 → Bool) :
    threeSampleInvolution x = fun i ↦ !(x i) := by rfl

private def threeSampleTuple : Fin 8 → (Fin 3 → Bool)
  | ⟨0, _⟩ => ![true, true, true]
  | ⟨1, _⟩ => ![true, true, false]
  | ⟨2, _⟩ => ![true, false, true]
  | ⟨3, _⟩ => ![false, true, true]
  | ⟨4, _⟩ => ![true, false, false]
  | ⟨5, _⟩ => ![false, true, false]
  | ⟨6, _⟩ => ![false, false, true]
  | ⟨7, _⟩ => ![false, false, false]

private def threeSampleIndex (x : Fin 3 → Bool) : Fin 8 :=
  match x 0, x 1, x 2 with
  | true, true, true => ⟨0, by omega⟩
  | true, true, false => ⟨1, by omega⟩
  | true, false, true => ⟨2, by omega⟩
  | false, true, true => ⟨3, by omega⟩
  | true, false, false => ⟨4, by omega⟩
  | false, true, false => ⟨5, by omega⟩
  | false, false, true => ⟨6, by omega⟩
  | false, false, false => ⟨7, by omega⟩

private def threeSampleEquiv : Fin 8 ≃ (Fin 3 → Bool) where
  toFun := threeSampleTuple
  invFun := threeSampleIndex
  left_inv k := by fin_cases k <;> rfl
  right_inv x := by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      ext i <;> fin_cases i <;> simp [threeSampleTuple, threeSampleIndex, hx0, hx1, hx2]

private lemma threeSampleCount_equiv (k : Fin 8) :
    threeSampleCount (threeSampleEquiv k) =
      if k.val = 0 then 3 else if k.val ≤ 3 then 2 else if k.val ≤ 6 then 1 else 0 := by
  fin_cases k <;> decide

private lemma obsWeight_threeSample_equiv (k : Fin 8) :
    obsWeight threeSampleBSCChannel (threeSampleEquiv k) =
      if k.val = 0 ∨ k.val = 7 then 13 / 50 else 2 / 25 := by
  rw [obsWeight_def, toReal_threeSampleBSCChannel_apply, toReal_threeSampleBSCChannel_apply,
    Fin.prod_univ_three, Fin.prod_univ_three]
  fin_cases k <;> simp [threeSampleEquiv, threeSampleTuple] <;> norm_num

private lemma postScore_threeSample_equiv (k : Fin 8) :
    postScore threeSampleBSCChannel (threeSampleEquiv k) =
      if k.val = 0 then 63 / 65
      else if k.val ≤ 3 then 3 / 5
      else if k.val ≤ 6 then -(3 / 5)
      else -(63 / 65) := by
  rw [postScore_def, toReal_threeSampleBSCChannel_apply, toReal_threeSampleBSCChannel_apply,
    Fin.prod_univ_three, Fin.prod_univ_three]
  fin_cases k <;> simp [threeSampleEquiv, threeSampleTuple] <;> norm_num

private lemma obsWeight_threeSample_eq_of_count (x : Fin 3 → Bool) :
    obsWeight threeSampleBSCChannel x =
      if threeSampleCount x = 3 ∨ threeSampleCount x = 0 then 13 / 50 else 2 / 25 := by
  rw [← threeSampleEquiv.apply_symm_apply x]
  generalize threeSampleEquiv.symm x = k
  rw [obsWeight_threeSample_equiv k, threeSampleCount_equiv k]
  fin_cases k <;> simp

private lemma postScore_threeSample_eq_of_count (x : Fin 3 → Bool) :
    postScore threeSampleBSCChannel x =
      if threeSampleCount x = 3 then 63 / 65
      else if threeSampleCount x = 2 then 3 / 5
      else if threeSampleCount x = 1 then -(3 / 5)
      else -(63 / 65) := by
  rw [← threeSampleEquiv.apply_symm_apply x]
  generalize threeSampleEquiv.symm x = k
  rw [postScore_threeSample_equiv k, threeSampleCount_equiv k]
  fin_cases k <;> simp

/-- `threeSampleBSCChannel` with bitwise negation is an informative symmetric binary experiment. -/
theorem isSymmBinaryExperiment_threeSampleBSCChannel :
    IsSymmBinaryExperiment threeSampleBSCChannel threeSampleInvolution := by
  refine isSymmBinaryExperiment_iff.mpr
    ⟨fun x ↦ funext fun i ↦ Bool.not_not (x i), fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [threeSampleBSCChannel_apply, threeSampleBSCChannel_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [threeSampleInvolution_def]
    cases hxi : x i <;> simp [hxi]
  · rw [obsWeight_threeSample_eq_of_count]; split_ifs <;> norm_num
  · rw [totalContrast_def, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
    simp_rw [obsWeight_threeSample_equiv, postScore_threeSample_equiv]
    norm_num

/-- Total observation weights grouped by `threeSampleCount` are $(0.26, 0.24, 0.24, 0.26)$ for
counts $3, 2, 1, 0$. -/
theorem threeSample_count_weights :
    (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ threeSampleCount x = 3),
        obsWeight threeSampleBSCChannel x) = 13 / 50 ∧
      (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ threeSampleCount x = 2),
        obsWeight threeSampleBSCChannel x) = 6 / 25 ∧
      (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ threeSampleCount x = 1),
        obsWeight threeSampleBSCChannel x) = 6 / 25 ∧
      (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ threeSampleCount x = 0),
        obsWeight threeSampleBSCChannel x) = 13 / 50 := by
  simp_rw [Finset.sum_filter, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight,
    threeSampleCount_equiv, obsWeight_threeSample_equiv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Posterior confidence scores of `threeSampleBSCChannel` for counts $3, 2, 1, 0$ are
$63/65, 3/5, -3/5, -63/65$. -/
theorem threeSample_count_scores (x : Fin 3 → Bool) :
    (threeSampleCount x = 3 → postScore threeSampleBSCChannel x = 63 / 65) ∧
      (threeSampleCount x = 2 → postScore threeSampleBSCChannel x = 3 / 5) ∧
      (threeSampleCount x = 1 → postScore threeSampleBSCChannel x = -(3 / 5)) ∧
      (threeSampleCount x = 0 → postScore threeSampleBSCChannel x = -(63 / 65)) := by
  rw [postScore_threeSample_eq_of_count]
  refine ⟨fun h ↦ by simp [h], fun h ↦ by simp [h], fun h ↦ by simp [h], fun h ↦ by simp [h]⟩

/-- Three-sample Bayes error floor $r_3 = 13 / 125 = 0.104$. -/
theorem bayesFloor_threeSampleBSCChannel : bayesFloor threeSampleBSCChannel = 13 / 125 := by
  rw [bayesFloor_def, totalContrast_def, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
  simp_rw [obsWeight_threeSample_equiv, postScore_threeSample_equiv]
  norm_num

/-- Optimal task-constrained transport cost for `threeSampleBSCChannel` at $\varepsilon = 1 / 5$
is $q_T = 17 / 50 = 0.34$. -/
theorem taskOptTransport_threeSampleBSCChannel :
    taskOptTransport threeSampleBSCChannel (1 / 5) = 17 / 50 := by
  have hsymm := isSymmBinaryExperiment_threeSampleBSCChannel
  have hr : bayesFloor threeSampleBSCChannel ≤ 1 / 5 := by
    rw [bayesFloor_threeSampleBSCChannel]; norm_num
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq hsymm hr (by norm_num)
  have hqT_01 : taskOptTransport threeSampleBSCChannel (1 / 5) ∈ Icc (0 : ℝ) 1 :=
    ⟨hqT_mem.1, hqT_mem.2.trans (by norm_num)⟩
  let k17 : (Fin 3 → Bool) → ℝ := fun x ↦
    if threeSampleEquiv.symm x = ⟨0, by omega⟩ ∨ threeSampleEquiv.symm x = ⟨1, by omega⟩
    then 1 else 0
  have hk17 : IsEncoder k17 := isEncoder_iff.mpr fun x ↦ by
    dsimp [k17]; split_ifs <;> constructor <;> norm_num
  have hmass17 : encoderMass threeSampleBSCChannel k17 = 17 / 50 := by
    rw [encoderMass_def, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
    simp_rw [k17, Equiv.symm_apply_apply, obsWeight_threeSample_equiv]
    norm_num
  have hcontr17 : encoderContrast threeSampleBSCChannel k17 = 3 / 10 := by
    rw [encoderContrast_def, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
    simp_rw [k17, Equiv.symm_apply_apply, obsWeight_threeSample_equiv, postScore_threeSample_equiv]
    norm_num
  have hA17 : 1 / 2 - 1 / 5 ≤ confidenceFrontier threeSampleBSCChannel (17 / 50) := by
    have hle := encoderContrast_le_confidenceFrontier threeSampleBSCChannel hk17 hmass17
    linarith
  have hle_17 : taskOptTransport threeSampleBSCChannel (1 / 5) ≤ 17 / 50 := by
    rw [taskOptTransport_def]
    exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨by norm_num, by norm_num⟩, hA17⟩
  let kStar := thresholdKernel threeSampleBSCChannel (scoreOrder threeSampleBSCChannel)
    (taskOptTransport threeSampleBSCChannel (1 / 5))
  have hkStar := isEncoder_thresholdKernel threeSampleBSCChannel (scoreOrder threeSampleBSCChannel)
    (taskOptTransport threeSampleBSCChannel (1 / 5))
  have hdual : encoderContrast threeSampleBSCChannel kStar -
      (3 / 5) * encoderMass threeSampleBSCChannel kStar ≤ 12 / 125 := by
    rw [encoderContrast_def, encoderMass_def, ← threeSampleEquiv.sum_comp,
      ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp_rw [obsWeight_threeSample_equiv, postScore_threeSample_equiv]
    have h0 := isEncoder_iff.mp hkStar (threeSampleEquiv 0)
    have h1 := isEncoder_iff.mp hkStar (threeSampleEquiv 1)
    have h2 := isEncoder_iff.mp hkStar (threeSampleEquiv 2)
    have h3 := isEncoder_iff.mp hkStar (threeSampleEquiv 3)
    have h4 := isEncoder_iff.mp hkStar (threeSampleEquiv 4)
    have h5 := isEncoder_iff.mp hkStar (threeSampleEquiv 5)
    have h6 := isEncoder_iff.mp hkStar (threeSampleEquiv 6)
    have h7 := isEncoder_iff.mp hkStar (threeSampleEquiv 7)
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    linarith
  rw [encoderContrast_thresholdKernel_scoreOrder, hqT_eq,
    encoderMass_thresholdKernel threeSampleBSCChannel (scoreOrder threeSampleBSCChannel)
      hqT_01.1 hqT_01.2] at hdual
  linarith

/-- Concrete information-feasible witness encoder (`0.92` on count 3, `0.23` on count 2, `0` on
counts 1 and 0) for the three-sample certificate in Section 8.1. -/
def threeSampleInfoWitness (x : Fin 3 → Bool) : ℝ :=
  if threeSampleCount x = 3 then 23 / 25
  else if threeSampleCount x = 2 then 23 / 100
  else 0

/-- Definitional expansion of `threeSampleInfoWitness`. -/
lemma threeSampleInfoWitness_def (x : Fin 3 → Bool) :
    threeSampleInfoWitness x =
      if threeSampleCount x = 3 then 23 / 25
      else if threeSampleCount x = 2 then 23 / 100
      else 0 := by rfl

/-- `threeSampleInfoWitness` is a valid encoder with write probabilities at most `23 / 25`. -/
theorem isEncoder_threeSampleInfoWitness : IsEncoder threeSampleInfoWitness :=
  isEncoder_iff.mpr fun _ ↦ by
    rw [threeSampleInfoWitness_def]; split_ifs <;> constructor <;> norm_num

/-- Pointwise upper bound `threeSampleInfoWitness x ≤ 23 / 25`. -/
theorem threeSampleInfoWitness_le (x : Fin 3 → Bool) : threeSampleInfoWitness x ≤ 23 / 25 := by
  rw [threeSampleInfoWitness_def]; split_ifs <;> norm_num

/-- Transported mass of `threeSampleInfoWitness` is $q = 184 / 625 = 0.2944$. -/
theorem encoderMass_threeSampleInfoWitness :
    encoderMass threeSampleBSCChannel threeSampleInfoWitness = 184 / 625 := by
  rw [encoderMass_def, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
  simp_rw [threeSampleInfoWitness_def, threeSampleCount_equiv, obsWeight_threeSample_equiv]
  norm_num

/-- Posterior contrast of `threeSampleInfoWitness` is $A = 828 / 3125 = 0.26496$. -/
theorem encoderContrast_threeSampleInfoWitness :
    encoderContrast threeSampleBSCChannel threeSampleInfoWitness = 828 / 3125 := by
  rw [encoderContrast_def, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
  simp_rw [threeSampleInfoWitness_def, threeSampleCount_equiv, obsWeight_threeSample_equiv,
    postScore_threeSample_equiv]
  norm_num

/-- Bayes error of `threeSampleInfoWitness` is $e = 1469 / 6250 = 0.23504 > 1 / 5$. -/
theorem bayesRisk_threeSampleInfoWitness :
    bayesRisk threeSampleBSCChannel
        (encoderChannel threeSampleInfoWitness isEncoder_threeSampleInfoWitness) =
      1469 / 6250 := by
  rw [bayesRisk_encoderChannel, bayesRiskKernel_def, encoderContrast_threeSampleInfoWitness]
  norm_num

/-- Concrete task-feasible witness encoder (`29 / 33` on counts 2 and 3, `0` on counts 0 and 1) for
the three-sample certificate in Section 8.1. -/
def threeSampleTaskWitness (x : Fin 3 → Bool) : ℝ :=
  if threeSampleCount x = 3 ∨ threeSampleCount x = 2 then 29 / 33 else 0

/-- Definitional expansion of `threeSampleTaskWitness`. -/
lemma threeSampleTaskWitness_def (x : Fin 3 → Bool) :
    threeSampleTaskWitness x =
      if threeSampleCount x = 3 ∨ threeSampleCount x = 2 then 29 / 33 else 0 := by rfl

/-- `threeSampleTaskWitness` is a valid encoder with write probabilities at most `29 / 33`. -/
theorem isEncoder_threeSampleTaskWitness : IsEncoder threeSampleTaskWitness :=
  isEncoder_iff.mpr fun _ ↦ by
    rw [threeSampleTaskWitness_def]; split_ifs <;> constructor <;> norm_num

/-- Pointwise upper bound `threeSampleTaskWitness x ≤ 29 / 33`. -/
theorem threeSampleTaskWitness_le (x : Fin 3 → Bool) : threeSampleTaskWitness x ≤ 29 / 33 := by
  rw [threeSampleTaskWitness_def]; split_ifs <;> norm_num

/-- Transported mass of `threeSampleTaskWitness` is $q = 29 / 66$. -/
theorem encoderMass_threeSampleTaskWitness :
    encoderMass threeSampleBSCChannel threeSampleTaskWitness = 29 / 66 := by
  rw [encoderMass_def, ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
  simp_rw [threeSampleTaskWitness_def, threeSampleCount_equiv, obsWeight_threeSample_equiv]
  norm_num

/-- Bayes error of `threeSampleTaskWitness` is $e = 19 / 125 = 0.152 < 1 / 5$. -/
theorem bayesRisk_threeSampleTaskWitness :
    bayesRisk threeSampleBSCChannel
        (encoderChannel threeSampleTaskWitness isEncoder_threeSampleTaskWitness) =
      19 / 125 := by
  rw [bayesRisk_encoderChannel, bayesRiskKernel_def, encoderContrast_def,
    ← threeSampleEquiv.sum_comp, Fin.sum_univ_eight]
  simp_rw [threeSampleTaskWitness_def, threeSampleCount_equiv, obsWeight_threeSample_equiv,
    postScore_threeSample_equiv]
  norm_num

private lemma nonneg_at_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Icc 0 u)) (hderiv : ∀ x ∈ Ioo 0 u, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Ioo 0 u, 0 ≤ f' x) : 0 ≤ f u := by
  have hint : interior (Icc (0 : ℝ) u) = Ioo 0 u := interior_Icc
  have hmono : MonotoneOn f (Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
      (fun x hx ↦ (hderiv x (hint ▸ hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [hint] at hx; rw [(hderiv x hx).deriv]; exact hnonneg x hx
  linarith [hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0]

private lemma continuousOn_log_add_sub_log_sub {u : ℝ} (hu1 : u < 1) :
    ContinuousOn (fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x)) (Icc 0 u) :=
  (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn fun x hx ↦ by
    rcases mem_Icc.mp hx with ⟨hx0, _⟩; exact (by linarith : (0 : ℝ) < 1 + x).ne').sub
    (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn fun x hx ↦ by
      rcases mem_Icc.mp hx with ⟨_, hxu⟩; exact (by linarith : (0 : ℝ) < 1 - x).ne')

private lemma log_rat_bounds {r : ℝ} (hr : 1 < r) :
    2 * ((r - 1) / (r + 1)) + 2 / 3 * ((r - 1) / (r + 1)) ^ 3 ≤ Real.log r ∧
      Real.log r ≤ 2 * ((r - 1) / (r + 1)) + 2 / 3 * ((r - 1) / (r + 1)) ^ 3 +
        2 * ((r - 1) / (r + 1)) ^ 5 / (5 * (1 - ((r - 1) / (r + 1)) ^ 2)) := by
  set u := (r - 1) / (r + 1)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_eq : (1 + u) / (1 - u) = r := by
    dsimp [u]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  have hlo : 2 * u + 2 / 3 * u ^ 3 ≤ Real.log ((1 + u) / (1 - u)) := by
    let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - (2 * x + 2 / 3 * x ^ 3)
    have h0 : 0 ≤ g u := nonneg_at_of_hasDerivAt_nonneg
      (f' := fun x ↦ 2 * x ^ 4 / ((1 + x) * (1 - x))) hu0 (by simp [g])
      ((continuousOn_log_add_sub_log_sub hu1).sub (by fun_prop))
      (fun x hx ↦ by
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have h1mx : 0 < 1 - x := by linarith [hx.2, hu1]
        have h1 := (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_add (1 : ℝ))
        have h2 := (Real.hasDerivAt_log h1mx.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
        have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t + 2 / 3 * t ^ 3) (2 + 2 * x ^ 2) x :=
          (((hasDerivAt_id x).const_mul 2).add
            ((hasDerivAt_pow 3 x).const_mul (2 / 3))).congr_deriv (by norm_num; ring)
        refine ((h1.sub h2).sub h3).congr_deriv ?_; field_simp [h1x.ne', h1mx.ne']; ring)
      (fun x hx ↦ div_nonneg (by positivity)
        (mul_pos (by linarith [hx.1]) (by linarith [hx.2, hu1])).le)
    dsimp [g] at h0; rw [Real.log_div (by linarith) (by linarith)]; linarith
  have hhi : Real.log ((1 + u) / (1 - u)) ≤
      2 * u + 2 / 3 * u ^ 3 + 2 * u ^ 5 / (5 * (1 - u ^ 2)) := by
    let h : ℝ → ℝ := fun x ↦
      2 * x + 2 / 3 * x ^ 3 + 2 * x ^ 5 / (5 * (1 - x ^ 2)) -
        (Real.log (1 + x) - Real.log (1 - x))
    have h0 : 0 ≤ h u := nonneg_at_of_hasDerivAt_nonneg
      (f' := fun x ↦ 4 * x ^ 6 / (5 * (1 - x ^ 2) ^ 2)) hu0 (by simp [h])
      ((((by fun_prop : Continuous (fun x : ℝ ↦ 2 * x + 2 / 3 * x ^ 3)).continuousOn).add
        ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * x ^ 5)).continuousOn.div
          (by fun_prop : Continuous (fun x : ℝ ↦ 5 * (1 - x ^ 2))).continuousOn fun x hx ↦ by
            rcases mem_Icc.mp hx with ⟨hx0, hxu⟩; have : x ^ 2 < 1 := by nlinarith
            exact (by linarith : (0 : ℝ) < 5 * (1 - x ^ 2)).ne')).sub
        (continuousOn_log_add_sub_log_sub hu1))
      (fun x hx ↦ by
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have h1mx : 0 < 1 - x := by linarith [hx.2, hu1]
        have hxsq : x ^ 2 < 1 := by nlinarith [hx.1, hx.2, hu1]
        have h1x2 : 1 - x ^ 2 ≠ 0 := by linarith
        have h5x2 : 5 * (1 - x ^ 2) ≠ 0 := by linarith
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t + 2 / 3 * t ^ 3) (2 + 2 * x ^ 2) x :=
          (((hasDerivAt_id x).const_mul 2).add
            ((hasDerivAt_pow 3 x).const_mul (2 / 3))).congr_deriv (by norm_num; ring)
        have ha : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 5) (10 * x ^ 4) x :=
          ((hasDerivAt_pow 5 x).const_mul 2).congr_deriv (by norm_num; ring)
        have hb : HasDerivAt (fun t : ℝ ↦ 5 * (1 - t ^ 2)) (-10 * x) x :=
          (((hasDerivAt_pow 2 x).const_sub 1).const_mul 5).congr_deriv (by norm_num; ring)
        have h3 := (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_add (1 : ℝ))
        have h4 := (Real.hasDerivAt_log h1mx.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
        refine (((h1.add (ha.div hb (by positivity))).sub (h3.sub h4))).congr_deriv ?_
        field_simp [h1x.ne', h1mx.ne', h1x2, h5x2]; ring)
      (fun x _ ↦ div_nonneg (by positivity) (by positivity))
    dsimp [h] at h0; rw [Real.log_div (by linarith) (by linarith)]; linarith
  rw [← hr_eq]
  exact ⟨hlo, hhi⟩

private lemma targetMI_threeSampleInfoWitness_gt_rateDistortion :
    rateDistortion (1 / 5) <
      targetMI threeSampleBSCChannel
        (encoderChannel threeSampleInfoWitness isEncoder_threeSampleInfoWitness) := by
  have hl2_lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl32 := log_rat_bounds (by norm_num : (1 : ℝ) < 3 / 2)
  have hl87 := log_rat_bounds (by norm_num : (1 : ℝ) < 8 / 7)
  have hl17 := log_rat_bounds (by norm_num : (1 : ℝ) < 17 / 16)
  have hl19 := log_rat_bounds (by norm_num : (1 : ℝ) < 19 / 16)
  have hl337 := log_rat_bounds (by norm_num : (1 : ℝ) < 337 / 256)
  norm_num at hl32 hl87 hl17 hl19 hl337
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog7 : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have hdiv : Real.log (8 / 7) = Real.log 8 - Real.log 7 :=
      Real.log_div (by norm_num) (by norm_num)
    linarith
  have hlog17 : Real.log 17 = 4 * Real.log 2 + Real.log (17 / 16) := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
    have hmul : Real.log 17 = Real.log 16 + Real.log (17 / 16) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlog19 : Real.log 19 = 4 * Real.log 2 + Real.log (19 / 16) := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
    have hmul : Real.log 19 = Real.log 16 + Real.log (19 / 16) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlog337 : Real.log 337 = 8 * Real.log 2 + Real.log (337 / 256) := by
    have h256 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; push_cast; ring
    have hmul : Real.log 337 = Real.log 256 + Real.log (337 / 256) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hR_eq : rateDistortion (1 / 5) = 13 / 5 * Real.log 2 - Real.log 5 := by
    rw [rateDistortion_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hmi_eq :
      targetMI threeSampleBSCChannel
          (encoderChannel threeSampleInfoWitness isEncoder_threeSampleInfoWitness) =
        -(184 / 625) * Real.log 2 + (1377 / 3125) * Real.log 3 - Real.log 5 -
          (882 / 625) * Real.log 7 + (1377 / 6250) * Real.log 17 +
          (874 / 3125) * Real.log 19 + (3033 / 6250) * Real.log 337 := by
    rw [targetMI_encoderChannel, encoderMass_threeSampleInfoWitness,
      encoderContrast_threeSampleInfoWitness,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [show (184 : ℝ) / 625 - 828 / 3125 = 92 / 3125 by norm_num,
      show (184 : ℝ) / 625 + 828 / 3125 = 1748 / 3125 by norm_num,
      show (1 : ℝ) - 184 / 625 = 441 / 625 by norm_num,
      show (1 : ℝ) - 92 / 3125 = 3033 / 3125 by norm_num,
      show (1 : ℝ) - 1748 / 3125 = 1377 / 3125 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (625 : ℝ) = 5 ^ 4 by norm_num, show (3125 : ℝ) = 5 ^ 5 by norm_num,
      show (184 : ℝ) = 2 ^ 3 * 23 by norm_num, show (441 : ℝ) = 3 ^ 2 * 7 ^ 2 by norm_num,
      show (92 : ℝ) = 2 ^ 2 * 23 by norm_num, show (3033 : ℝ) = 3 ^ 2 * 337 by norm_num,
      show (1748 : ℝ) = 2 ^ 2 * 19 * 23 by norm_num, show (1377 : ℝ) = 3 ^ 4 * 17 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    simp_rw [Real.log_pow]
    push_cast
    ring
  linarith

/-- **Concrete three-sample certificate (Section 8.1)**: for $n = 3$, $\nu = 1/5$,
$\varepsilon = 1/5$, $\tau = \mathsf{B} = 1$, and $\Lambda = 50$, $r_3 = 13/125$, $q_T = 17/50$,
the information witness has $q = 184/625$, $A = 828/3125$, $e = 1469/6250 > 1/5$,
$I(Y; M) > R(1/5)$, and $C_{I,50}(R_D^Y(1/5)) \le 94717/1000000$, while the task witness has
$e = 19/125 < 1/5$, $C_{T,50}(1/5) \ge 289/2500$, and
$C_{T,50}(1/5) - C_{I,50}(R_D^Y(1/5)) \ge 20883/1000000 > 0$. -/
theorem concrete_three_sample_certificate :
    bayesFloor threeSampleBSCChannel = 13 / 125 ∧
      taskOptTransport threeSampleBSCChannel (1 / 5) = 17 / 50 ∧
      encoderMass threeSampleBSCChannel threeSampleInfoWitness = 184 / 625 ∧
      encoderContrast threeSampleBSCChannel threeSampleInfoWitness = 828 / 3125 ∧
      bayesRisk threeSampleBSCChannel
          (encoderChannel threeSampleInfoWitness isEncoder_threeSampleInfoWitness) =
        1469 / 6250 ∧
      rateDistortion (1 / 5) <
        targetMI threeSampleBSCChannel
          (encoderChannel threeSampleInfoWitness isEncoder_threeSampleInfoWitness) ∧
      bayesRisk threeSampleBSCChannel
          (encoderChannel threeSampleTaskWitness isEncoder_threeSampleTaskWitness) =
        19 / 125 ∧
      taskMinEP threeSampleBSCChannel 1 1 50 (1 / 5) < ⊤ ∧
      infoMinEP threeSampleBSCChannel 1 1 50
          (minTargetInfo threeSampleBSCChannel (1 / 5)) < ⊤ ∧
      ENNReal.ofReal (289 / 2500) ≤ taskMinEP threeSampleBSCChannel 1 1 50 (1 / 5) ∧
      infoMinEP threeSampleBSCChannel 1 1 50
          (minTargetInfo threeSampleBSCChannel (1 / 5)) ≤
        ENNReal.ofReal (94717 / 1000000) ∧
      (20883 / 1000000 : ℝ) ≤
        (taskMinEP threeSampleBSCChannel 1 1 50 (1 / 5)).toReal -
          (infoMinEP threeSampleBSCChannel 1 1 50
            (minTargetInfo threeSampleBSCChannel (1 / 5))).toReal ∧
      ENNReal.ofReal (20883 / 1000000) ≤
        taskMinEP threeSampleBSCChannel 1 1 50 (1 / 5) -
          infoMinEP threeSampleBSCChannel 1 1 50
            (minTargetInfo threeSampleBSCChannel (1 / 5)) := by
  have hsymm := isSymmBinaryExperiment_threeSampleBSCChannel
  have hr_eq := bayesFloor_threeSampleBSCChannel
  have hqT_eq := taskOptTransport_threeSampleBSCChannel
  have hmass_I := encoderMass_threeSampleInfoWitness
  have hcontr_I := encoderContrast_threeSampleInfoWitness
  have hrisk_I := bayesRisk_threeSampleInfoWitness
  have hmi_gt := targetMI_threeSampleInfoWitness_gt_rateDistortion
  have hmass_T := encoderMass_threeSampleTaskWitness
  have hrisk_T := bayesRisk_threeSampleTaskWitness
  have hmin_eq : minTargetInfo threeSampleBSCChannel (1 / 5) = rateDistortion (1 / 5) :=
    minTargetInfo_eq_rateDistortion hsymm (by rw [hr_eq]; norm_num) (by norm_num)
  have hexp_I_lo : (1342319 / 1000000 : ℝ) ≤ Real.exp ((184 / 625) / 1) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (184 / 625) / 1) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum ⊢
    linarith
  have hcI_le : (Real.exp ((184 / 625) / 1) - 1)⁻¹ ≤ 1000000 / 342319 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hcI_pos : 0 < (Real.exp ((184 / 625) / 1) - 1)⁻¹ :=
    inv_pos.mpr (by linarith)
  have hexp_T_lo : (95 / 66 : ℝ) ≤ Real.exp ((29 / 66) / 1) := by
    linarith [Real.add_one_le_exp ((29 / 66) / 1)]
  have hcT_le : (Real.exp ((29 / 66) / 1) - 1)⁻¹ ≤ 66 / 29 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hl2_hi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog_sub := log_rat_bounds (by norm_num : (1 : ℝ) < 1369276 / 1342319)
  norm_num at hlog_sub
  have hlog1cI_le : Real.log (1 + (Real.exp ((184 / 625) / 1) - 1)⁻¹) ≤ 1366413 / 1000000 := by
    have h1 : Real.log (1 + (Real.exp ((184 / 625) / 1) - 1)⁻¹) ≤
        Real.log (1342319 / 342319) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (1342319 / 342319) =
        2 * Real.log 2 - Real.log (1369276 / 1342319) := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hdiv1 : Real.log (1342319 / 342319) = Real.log 1342319 - Real.log 342319 :=
        Real.log_div (by norm_num) (by norm_num)
      have hdiv2 : Real.log (1369276 / 1342319) = Real.log 1369276 - Real.log 1342319 :=
        Real.log_div (by norm_num) (by norm_num)
      have hmul : Real.log 1369276 = Real.log 4 + Real.log 342319 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith
    linarith
  obtain ⟨ht_top, hi_top, ht_low, hi_up, hgap_real, hgap_enn, _⟩ :=
    combined_physical_gap_certificate (ε := 1 / 5) (τ := 1) (B := 1) (Λ := 50) hsymm
      (by rw [hr_eq]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      isEncoder_threeSampleInfoWitness
      (by rw [hmass_I]; norm_num)
      (by rw [hmass_I, hqT_eq]; norm_num)
      (by rw [hmin_eq]; exact hmi_gt.le)
      (by norm_num : (23 / 25 : ℝ) < 1)
      threeSampleInfoWitness_le
      (by rw [hmass_I]; linarith)
      (by rw [hmass_I]; norm_num; linarith)
      isEncoder_threeSampleTaskWitness
      (by rw [hrisk_T]; norm_num)
      (by rw [hmass_T]; norm_num)
      (by norm_num : (29 / 33 : ℝ) < 1)
      threeSampleTaskWitness_le
      (by rw [hmass_T]; linarith)
      (by rw [hmass_T]; norm_num; linarith)
  rw [hqT_eq] at ht_low hgap_real hgap_enn
  rw [hmass_I] at hi_up hgap_real hgap_enn
  have hupper_num : (184 / 625 : ℝ) ^ 2 / 1 +
      (184 / 625) / (1 * 50) * Real.log (1 + (Real.exp ((184 / 625) / 1) - 1)⁻¹) ≤
        94717 / 1000000 := by
    linarith
  have hgap_num : (20883 / 1000000 : ℝ) ≤
      ((17 / 50 : ℝ) ^ 2 - (184 / 625) ^ 2) / 1 -
        (184 / 625) * Real.log (1 + (Real.exp ((184 / 625) / 1) - 1)⁻¹) / (1 * 50) := by
    linarith
  refine ⟨hr_eq, hqT_eq, hmass_I, hcontr_I, hrisk_I, hmi_gt, hrisk_T, ht_top, hi_top, ?_,
    hi_up.trans (ENNReal.ofReal_le_ofReal hupper_num), hgap_num.trans hgap_real,
    (ENNReal.ofReal_le_ofReal hgap_num).trans hgap_enn⟩
  convert ht_low using 2
  norm_num

end ConcreteThreeSampleCertificate

/-! ### Section 8.2 & Proposition 9: Statistical--kinetic feasibility obstruction -/

section StatisticalKineticObstruction

/-- Under any admissible protocol with forward rate bounded by $\Lambda$ over duration $\tau$,
each conditional write probability satisfies $x_d(\tau) \le 1 - e^{-\Lambda \tau}$. -/
theorem terminalTraj_le_one_sub_exp {D : Type*} {τ Λ : ℝ} {x rPlus rMinus : D → ℝ → ℝ}
    (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) (d : D) :
    x d τ ≤ 1 - Real.exp (-Λ * τ) := by
  let f : ℝ → ℝ := fun t ↦ (1 - x d t) * rPlus d t - x d t * rMinus d t
  let X : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  let G : ℝ → ℝ := fun t ↦ Real.exp (Λ * t) * (1 - X t)
  have hf_int : IntervalIntegrable f volume 0 τ := h.intervalIntegrable_rhs d
  have hX_ac : AbsolutelyContinuousOnInterval X 0 τ :=
    IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hf_int (c := 0) (by simp)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (Λ * t)) 0 τ :=
    (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (Λ * t))).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 τ :=
    (by fun_prop : ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  have hG_ac : AbsolutelyContinuousOnInterval G 0 τ :=
    hexp_ac.fun_mul (hconst_ac.sub hX_ac)
  have hG_ftc : ∫ t in (0 : ℝ)..τ, deriv G t = G τ - G 0 := hG_ac.integral_deriv_eq_sub
  have hu : uIcc (0 : ℝ) τ = Icc (0 : ℝ) τ := uIcc_of_le h.duration_pos.le
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) τ)] deriv G := by
    rw [← hu]
    filter_upwards [ae_restrict_of_ae (IntervalIntegrable.ae_hasDerivAt_integral hf_int),
      ae_restrict_mem measurableSet_Icc] with t hX_d ht
    have ht_mem : t ∈ Icc (0 : ℝ) τ := hu ▸ ht
    have hX_eq : X t = x d t := (h.master_eq d ht_mem).symm
    have hX_deriv : HasDerivAt X (f t) t := hX_d ht 0 (by simp)
    have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (Λ * s)) (Real.exp (Λ * t) * Λ) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (Λ * t)).comp t
        ((hasDerivAt_id t).const_mul Λ)
    have hG_deriv : HasDerivAt G
        (Real.exp (Λ * t) * Λ * (1 - X t) + Real.exp (Λ * t) * (0 - f t)) t :=
      hexp_deriv.mul ((hasDerivAt_const t (1 : ℝ)).sub hX_deriv)
    change 0 ≤ deriv G t
    rw [hG_deriv.deriv, hX_eq]
    have hdiff_nonneg : 0 ≤ Λ * (1 - x d t) - f t := by
      dsimp [f]
      have h1 : 0 ≤ (1 - x d t) * (Λ - rPlus d t) :=
        mul_nonneg (sub_nonneg.mpr (h.traj_le_one d ht_mem))
          (sub_nonneg.mpr (h.ratePlus_le d ht_mem))
      have h2 : 0 ≤ x d t * rMinus d t :=
        mul_nonneg (h.traj_nonneg d ht_mem) (h.rateMinus_nonneg d ht_mem)
      linarith
    have hlin : Real.exp (Λ * t) * Λ * (1 - x d t) + Real.exp (Λ * t) * (0 - f t) =
        Real.exp (Λ * t) * (Λ * (1 - x d t) - f t) := by ring
    rw [hlin]
    exact mul_nonneg (Real.exp_nonneg _) hdiff_nonneg
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..τ, deriv G t :=
    intervalIntegral.integral_nonneg_of_ae_restrict h.duration_pos.le hae_nonneg
  have hG0 : G 0 = 1 := by simp [G, X]
  have hGτ : G τ = Real.exp (Λ * τ) * (1 - x d τ) := by
    dsimp [G, X]
    rw [← h.master_eq d ⟨h.duration_pos.le, le_rfl⟩]
  have h1_le : 1 ≤ Real.exp (Λ * τ) * (1 - x d τ) := by linarith
  have hexp_mul := mul_le_mul_of_nonneg_left h1_le (Real.exp_nonneg (-Λ * τ))
  rw [mul_one, ← mul_assoc, ← Real.exp_add,
    show -Λ * τ + Λ * τ = 0 by ring, Real.exp_zero, one_mul] at hexp_mul
  linarith

/-- **Proposition 9 (Eq. (67), Bayes-floor obstruction at finite rate)**:
for every admissible protocol with forward rate bounded by $\Lambda$ and duration $\tau$,
$e(K_\Pi) \ge r + e^{-\Lambda \tau}(1/2 - r)$. -/
theorem bayes_floor_obstruction {D : Type*} [Fintype D] (W : DiscreteChannel Bool D)
    {τ Λ : ℝ} {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) :
    bayesFloor W + Real.exp (-Λ * τ) * (1 / 2 - bayesFloor W) ≤
      bayesRisk W (encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h)) := by
  set γ : ℝ := 1 - Real.exp (-Λ * τ)
  have hγ_nonneg : 0 ≤ γ := by
    dsimp [γ]
    have hΛ_pos : 0 < Λ := ((isAdmissibleProtocol_def _ _ _ _ _).mp h).2.1
    have hneg : -Λ * τ ≤ 0 := by nlinarith [h.duration_pos, hΛ_pos]
    linarith [Real.exp_le_one_iff.mpr hneg]
  have hx_bound : ∀ d : D, 0 ≤ x d τ ∧ x d τ ≤ γ := fun d ↦
    ⟨h.traj_nonneg d ⟨h.duration_pos.le, le_rfl⟩, terminalTraj_le_one_sub_exp h d⟩
  have hA_upper : encoderContrast W (fun d ↦ x d τ) ≤ γ * totalContrast W := by
    rw [encoderContrast_def, totalContrast_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hw := obsWeight_nonneg W d
    have hs_le : postScore W d ≤ max (postScore W d) 0 := le_max_left _ _
    have hmax_nonneg : 0 ≤ max (postScore W d) 0 := le_max_right _ _
    calc obsWeight W d * postScore W d * x d τ
        ≤ obsWeight W d * max (postScore W d) 0 * x d τ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le hw) (hx_bound d).1
      _ ≤ obsWeight W d * max (postScore W d) 0 * γ :=
          mul_le_mul_of_nonneg_left (hx_bound d).2 (mul_nonneg hw hmax_nonneg)
      _ = γ * (obsWeight W d * max (postScore W d) 0) := by ring
  have hA_lower : -(γ * totalContrast W) ≤ encoderContrast W (fun d ↦ x d τ) := by
    have hneg_eq : -encoderContrast W (fun d ↦ x d τ) =
        encoderContrast W (fun d ↦ γ - x d τ) := by
      rw [encoderContrast_def, encoderContrast_def]
      have hzero : (∑ d : D, obsWeight W d * postScore W d * γ) = 0 := by
        rw [← Finset.sum_mul, sum_obsWeight_mul_postScore_eq_zero, zero_mul]
      calc -(∑ d : D, obsWeight W d * postScore W d * x d τ)
          = (∑ d : D, obsWeight W d * postScore W d * γ) -
              ∑ d : D, obsWeight W d * postScore W d * x d τ := by rw [hzero, zero_sub]
        _ = ∑ d : D, obsWeight W d * postScore W d * (γ - x d τ) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    suffices hup : encoderContrast W (fun d ↦ γ - x d τ) ≤ γ * totalContrast W by linarith
    rw [encoderContrast_def, totalContrast_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hw := obsWeight_nonneg W d
    have hs_le : postScore W d ≤ max (postScore W d) 0 := le_max_left _ _
    have hmax_nonneg : 0 ≤ max (postScore W d) 0 := le_max_right _ _
    calc obsWeight W d * postScore W d * (γ - x d τ)
        ≤ obsWeight W d * max (postScore W d) 0 * (γ - x d τ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le hw)
            (sub_nonneg.mpr (hx_bound d).2)
      _ ≤ obsWeight W d * max (postScore W d) 0 * γ :=
          mul_le_mul_of_nonneg_left (sub_le_self γ (hx_bound d).1) (mul_nonneg hw hmax_nonneg)
      _ = γ * (obsWeight W d * max (postScore W d) 0) := by ring
  have habs_le : |encoderContrast W (fun d ↦ x d τ)| ≤ γ * totalContrast W :=
    abs_le.mpr ⟨hA_lower, hA_upper⟩
  rw [bayesRisk_encoderChannel, bayesRiskKernel_def, bayesFloor_def]
  have halg : 1 / 2 - totalContrast W + Real.exp (-Λ * τ) * (1 / 2 - (1 / 2 - totalContrast W)) =
      1 / 2 - γ * totalContrast W := by dsimp [γ]; ring
  linarith

/-- **Unattainability of the data Bayes error floor at finite rate**: an informative symmetric
experiment cannot attain its exact data Bayes error $r$ in finite time $\tau$ under a finite rate
cap $\Lambda$. -/
theorem bayesFloor_unattainable_at_finite_rate {D : Type*} [Fintype D]
    {W : DiscreteChannel Bool D} {T : D → D} (hW : IsSymmBinaryExperiment W T)
    {τ Λ : ℝ} {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus) :
    bayesFloor W < bayesRisk W (encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h)) := by
  have hr_lt : bayesFloor W < 1 / 2 := bayesFloor_lt_half hW
  have hpos : 0 < Real.exp (-Λ * τ) * (1 / 2 - bayesFloor W) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hr_lt)
  linarith [bayes_floor_obstruction W h]

/-- **Necessary duration-rate bound (Proposition 9)**: achieving target classification error
$\varepsilon \in (r, 1/2)$ requires $\Lambda \tau \ge \ln \frac{1/2 - r}{\varepsilon - r}$. -/
theorem necessary_rate_duration_bound {D : Type*} [Fintype D] (W : DiscreteChannel Bool D)
    {τ Λ ε : ℝ} {x rPlus rMinus : D → ℝ → ℝ} (h : IsAdmissibleProtocol τ Λ x rPlus rMinus)
    (hr : bayesFloor W < ε) (hε : ε < 1 / 2)
    (htask : bayesRisk W (encoderChannel (fun d ↦ x d τ) (isEncoder_terminalTraj h)) ≤ ε) :
    Real.log ((1 / 2 - bayesFloor W) / (ε - bayesFloor W)) ≤ Λ * τ := by
  have hobs := bayes_floor_obstruction W h
  have h1 : Real.exp (-Λ * τ) * (1 / 2 - bayesFloor W) ≤ ε - bayesFloor W := by linarith
  have hnum_pos : 0 < 1 / 2 - bayesFloor W := by linarith
  have hden_pos : 0 < ε - bayesFloor W := sub_pos.mpr hr
  have hexp_pos : 0 < Real.exp (-Λ * τ) := Real.exp_pos _
  have hratio_le : (1 / 2 - bayesFloor W) / (ε - bayesFloor W) ≤ Real.exp (Λ * τ) := by
    rw [div_le_iff₀ hden_pos]
    have hmul : (1 / 2 - bayesFloor W) * Real.exp (-Λ * τ) ≤
        (ε - bayesFloor W) * 1 := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (Λ * τ))
    have hcancel : Real.exp (Λ * τ) * ((1 / 2 - bayesFloor W) * Real.exp (-Λ * τ)) =
        1 / 2 - bayesFloor W := by
      calc Real.exp (Λ * τ) * ((1 / 2 - bayesFloor W) * Real.exp (-Λ * τ))
          = (1 / 2 - bayesFloor W) * (Real.exp (Λ * τ) * Real.exp (-Λ * τ)) := by ring
        _ = (1 / 2 - bayesFloor W) * Real.exp (Λ * τ + -Λ * τ) := by rw [← Real.exp_add]
        _ = 1 / 2 - bayesFloor W := by
              rw [show Λ * τ + -Λ * τ = 0 by ring, Real.exp_zero, mul_one]
    linarith
  calc Real.log ((1 / 2 - bayesFloor W) / (ε - bayesFloor W))
      ≤ Real.log (Real.exp (Λ * τ)) := Real.log_le_log (div_pos hnum_pos hden_pos) hratio_le
    _ = Λ * τ := Real.log_exp (Λ * τ)

end StatisticalKineticObstruction

end Papers.arxiv_2610_00291
