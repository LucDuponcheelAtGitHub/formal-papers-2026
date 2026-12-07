module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.PreJumpExit
public import Papers.arxiv_2604_02518.Viscosity

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2604_02518.Boundary
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped Jump-Diffusion Itô/Dynkin Expectation Formula

This module proves the stopped jump-diffusion Itô/Dynkin expectation identity
`integral_stopped_jumpDiffusion_eq_ideOperator` for `ideOperator` and admissible test functions
`IsTestFunction`, combining localized Brownian Itô calculus on the jump-free diffusion up to
`preJumpExitTime` with exponential Fubini integration of the first positive jump arrival.

## Main declarations

* `Papers.«arxiv-2604.02518».integrable_stopped_jumpDiffusion`: integrability of
  `φ(stoppedCapitalAtRuin p u (preJumpExitTime p u x₀ ε h) ·)`.
* `Papers.«arxiv-2604.02518».integrable_ideOperator_jumpFree`: integrability of
  `∫_0^θ (L φ)(Y^u_s) ds`.
* `Papers.«arxiv-2604.02518».integral_stopped_jumpDiffusion_eq_ideOperator`: stopped
  jump-diffusion Dynkin expectation formula for admissible test functions `IsTestFunction`.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:existence}`):
  stopped jump-diffusion Itô/Dynkin expectation identity used in Theorems 2 and 3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

private lemma brownianIntegrable_of_global_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H) {K : ℝ} (hbdd : ∀ t ω, |H t ω| ≤ K) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun T ↦ ?_⟩
  refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable K ?_
  exact .of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hbdd q.1 q.2

private lemma integral_stopped_jumpFree_contDiffOn_bounds (p : ModelParams) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) {x₀ ε u : ℝ} (hε_lt : ε < x₀) (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε))
    (h : ℝ≥0) :
    let φ₀ : ℝ → ℝ := fun x ↦ φ (max 0 x)
    let θ := preJumpExitTime p u x₀ ε h
    let H_diff : ℝ≥0 → SampleSpace → ℝ := fun t ω ↦
      if (t : WithTop ℝ≥0) ≤ θ ω then
        deriv φ₀ (jumpFreeProcess p u (t : ℝ) ω) * (p.σ * jumpFreeProcess p u (t : ℝ) ω) else 0
    let H_drift : ℝ≥0 → SampleSpace → ℝ := fun t ω ↦
      if (t : WithTop ℝ≥0) ≤ θ ω then
        deriv φ₀ (jumpFreeProcess p u (t : ℝ) ω) * (p.a * jumpFreeProcess p u (t : ℝ) ω - p.c) +
          (1 / 2) * deriv (deriv φ₀) (jumpFreeProcess p u (t : ℝ) ω) *
            (p.σ * jumpFreeProcess p u (t : ℝ) ω) ^ 2 else 0
    (∃ C₁ : ℝ, ∀ t ω, |H_diff t ω| ≤ C₁) ∧
      (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ t ω, |H_drift t ω| ≤ C₂) := by
  intro φ₀ θ H_diff H_drift
  rw [isTestFunction_def] at hφ
  rcases hφ with ⟨hφ2, _, _, _⟩
  have hφ₀_eqOn : EqOn φ₀ φ (Ioi 0) := fun x hx ↦ congrArg φ (max_eq_right (mem_Ioi.mp hx).le)
  have hderiv1_eq : ∀ x > 0, deriv φ₀ x = deriv φ x := fun x hx ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hφ₀_eqOn)
  have hderiv2_eq : ∀ x > 0, deriv (deriv φ₀) x = deriv (deriv φ) x := fun x hx ↦
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hderiv1_eq y hy)
  have hord : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hd1_cont : ContinuousOn (deriv φ) (Ioi 0) :=
    (hφ2.deriv_of_isOpen isOpen_Ioi hord).continuousOn
  have hd2_cont : ContinuousOn (deriv (deriv φ)) (Ioi 0) :=
    ((hφ2.deriv_of_isOpen isOpen_Ioi hord).deriv_of_isOpen isOpen_Ioi
      (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn
  have hK_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ Ioi (0 : ℝ) := fun _ hx ↦
    (sub_pos.mpr hε_lt).trans_le hx.1
  have hx0_pos : 0 < x₀ + ε := by linarith [hu.1, hu.2]
  obtain ⟨Md1, hMd1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd1_cont.mono hK_sub)
  obtain ⟨Md2, hMd2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd2_cont.mono hK_sub)
  have hd1_le : ∀ y ∈ Icc (x₀ - ε) (x₀ + ε), |deriv φ y| ≤ max 0 Md1 := fun y hy ↦ by
    have h1 : ‖deriv φ y‖ ≤ Md1 := hMd1 y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 0 Md1)
  have hd2_le : ∀ y ∈ Icc (x₀ - ε) (x₀ + ε), |deriv (deriv φ) y| ≤ max 0 Md2 := fun y hy ↦ by
    have h1 : ‖deriv (deriv φ) y‖ ≤ Md2 := hMd2 y hy
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 0 Md2)
  refine ⟨⟨max 0 Md1 * (p.σ * (x₀ + ε)), fun t ω ↦ ?_⟩,
    ⟨max 0 Md1 * (|p.a| * (x₀ + ε) + p.c) + (1 / 2) * max 0 Md2 * (p.σ * (x₀ + ε)) ^ 2, ?_,
      fun t ω ↦ ?_⟩⟩
  · dsimp only [H_diff]
    split_ifs with ht
    · have hmem := jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
        (ht.trans (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω))
      have hy_pos : 0 < jumpFreeProcess p u (t : ℝ) ω := hK_sub hmem
      rw [hderiv1_eq _ hy_pos, abs_mul, abs_mul, abs_of_pos p.σ_pos, abs_of_pos hy_pos]
      exact mul_le_mul (hd1_le _ hmem) (mul_le_mul_of_nonneg_left hmem.2 p.σ_pos.le)
        (mul_nonneg p.σ_pos.le hy_pos.le) (le_max_left 0 Md1)
    · rw [abs_zero]
      exact mul_nonneg (le_max_left 0 Md1) (mul_nonneg p.σ_pos.le hx0_pos.le)
  · exact add_nonneg
      (mul_nonneg (le_max_left 0 Md1)
        (add_nonneg (mul_nonneg (abs_nonneg _) hx0_pos.le) p.c_pos.le))
      (mul_nonneg (mul_nonneg (by norm_num) (le_max_left 0 Md2)) (sq_nonneg _))
  · dsimp only [H_drift]
    split_ifs with ht
    · have hmem := jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
        (ht.trans (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω))
      have hy_pos : 0 < jumpFreeProcess p u (t : ℝ) ω := hK_sub hmem
      rw [hderiv1_eq _ hy_pos, hderiv2_eq _ hy_pos]
      have hlin_le : |p.a * jumpFreeProcess p u (t : ℝ) ω - p.c| ≤ |p.a| * (x₀ + ε) + p.c := by
        calc |p.a * jumpFreeProcess p u (t : ℝ) ω - p.c|
            ≤ |p.a * jumpFreeProcess p u (t : ℝ) ω| + |p.c| := abs_sub _ _
          _ = |p.a| * jumpFreeProcess p u (t : ℝ) ω + p.c := by
              rw [abs_mul, abs_of_pos hy_pos, abs_of_pos p.c_pos]
          _ ≤ |p.a| * (x₀ + ε) + p.c :=
              add_le_add_left (mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg _)) _
      have hsq_le : (p.σ * jumpFreeProcess p u (t : ℝ) ω) ^ 2 ≤ (p.σ * (x₀ + ε)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg p.σ_pos.le hy_pos.le)
          (mul_le_mul_of_nonneg_left hmem.2 p.σ_pos.le) 2
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (hd1_le _ hmem) hlin_le (abs_nonneg _) (le_max_left 0 Md1)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg (p.σ * jumpFreeProcess p u (t : ℝ) ω))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hd2_le _ hmem) (by norm_num)) hsq_le
          (sq_nonneg _) (mul_nonneg (by norm_num) (le_max_left 0 Md2))
    · rw [abs_zero]
      exact add_nonneg
        (mul_nonneg (le_max_left 0 Md1)
          (add_nonneg (mul_nonneg (abs_nonneg _) hx0_pos.le) p.c_pos.le))
        (mul_nonneg (mul_nonneg (by norm_num) (le_max_left 0 Md2)) (sq_nonneg _))

private lemma integral_stopped_jumpFree_contDiffOn (p : ModelParams) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) {x₀ ε u : ℝ} (hε_lt : ε < x₀)
    (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    (Integrable (fun ω ↦ φ (jumpFreeProcess p u ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ) ω))
        p.sampleMeasure) ∧
      (Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
        ((p.σ ^ 2 * (jumpFreeProcess p u (s : ℝ) ω) ^ 2 / 2) *
            deriv (deriv φ) (jumpFreeProcess p u (s : ℝ) ω) +
          (p.a * jumpFreeProcess p u (s : ℝ) ω - p.c) *
            deriv φ (jumpFreeProcess p u (s : ℝ) ω)) ∂nnvolume) p.sampleMeasure) ∧
      (∫ ω, φ (jumpFreeProcess p u ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ) ω)
          ∂p.sampleMeasure =
        φ u + ∫ ω, (∫ s in Ioc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
          ((p.σ ^ 2 * (jumpFreeProcess p u (s : ℝ) ω) ^ 2 / 2) *
              deriv (deriv φ) (jumpFreeProcess p u (s : ℝ) ω) +
            (p.a * jumpFreeProcess p u (s : ℝ) ω - p.c) *
              deriv φ (jumpFreeProcess p u (s : ℝ) ω)) ∂nnvolume) ∂p.sampleMeasure) := by
  classical
  have hφ_orig := hφ
  rw [isTestFunction_def] at hφ
  rcases hφ with ⟨hφ2, hφc, Mφ, hMφ⟩
  set φ₀ : ℝ → ℝ := fun x ↦ φ (max 0 x)
  have hφ₀_cont : Continuous φ₀ :=
    hφc.comp_continuous (continuous_const.max continuous_id) fun x ↦ le_max_left 0 x
  have hφ₀_eqOn : EqOn φ₀ φ (Ioi 0) := fun x hx ↦ congrArg φ (max_eq_right (mem_Ioi.mp hx).le)
  have hderiv1_eq : ∀ x > 0, deriv φ₀ x = deriv φ x := fun x hx ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hφ₀_eqOn)
  have hderiv2_eq : ∀ x > 0, deriv (deriv φ₀) x = deriv (deriv φ) x := fun x hx ↦
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hderiv1_eq y hy)
  set θ := preJumpExitTime p u x₀ ε h
  have hθ_stop := isStoppingTime_preJumpExitTime p u x₀ ε h
  have hY := isItoProcess_jumpFreeProcess p u
  have hW := hY.isFilteredPreBrownian
  have hYU : ∀ᵐ ω ∂p.sampleMeasure, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ θ ω →
      jumpFreeProcess p u (t : ℝ) ω ∈ Ioi (0 : ℝ) := by
    filter_upwards [preJumpExitTime_lt_ruinTime_ae p hε_lt hu h] with ω hω t ht
    exact (sub_pos.mpr hε_lt).trans_le (hω.2.2 t ht).1
  have hIto := hY.stoppedProcess_comp_contDiffOn hθ_stop isOpen_Ioi (hφ2.congr hφ₀_eqOn)
    hφ₀_cont.measurable hYU
  have hK_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ Ioi (0 : ℝ) := fun _ hx ↦
    (sub_pos.mpr hε_lt).trans_le hx.1
  obtain ⟨⟨C₁, hH_bdd⟩, ⟨C₂, _, hdrift_bdd⟩⟩ :=
    integral_stopped_jumpFree_contDiffOn_bounds p hφ_orig hε_lt hu h
  set H_diff : ℝ≥0 → SampleSpace → ℝ := fun t ω ↦
    if (t : WithTop ℝ≥0) ≤ θ ω then
      deriv φ₀ (jumpFreeProcess p u (t : ℝ) ω) * (p.σ * jumpFreeProcess p u (t : ℝ) ω) else 0
  set H_drift : ℝ≥0 → SampleSpace → ℝ := fun t ω ↦
    if (t : WithTop ℝ≥0) ≤ θ ω then
      deriv φ₀ (jumpFreeProcess p u (t : ℝ) ω) * (p.a * jumpFreeProcess p u (t : ℝ) ω - p.c) +
        (1 / 2) * deriv (deriv φ₀) (jumpFreeProcess p u (t : ℝ) ω) *
          (p.σ * jumpFreeProcess p u (t : ℝ) ω) ^ 2 else 0
  have hH_bi : BrownianIntegrable riskFiltration p.sampleMeasure H_diff :=
    brownianIntegrable_of_global_bound hIto.locallyBrownianIntegrable_diff.isStronglyPredictable
      hH_bdd
  have hLHS_eq : ∀ ω, MeasureTheory.stoppedProcess
      (fun (t : ℝ≥0) ω' ↦ φ₀ (jumpFreeProcess p u (t : ℝ) ω')) θ h ω =
        φ (jumpFreeProcess p u ((θ ω).untopA : ℝ) ω) := by
    intro ω
    have hθ_le_h : θ ω ≤ (h : WithTop ℝ≥0) := by
      dsimp [θ]; rw [preJumpExitTime_def]; exact min_le_right _ _
    have hstop : MeasureTheory.stoppedProcess
        (fun (t : ℝ≥0) ω' ↦ φ₀ (jumpFreeProcess p u (t : ℝ) ω')) θ h ω =
          φ₀ (jumpFreeProcess p u ((θ ω).untopA : ℝ) ω) := by
      rcases eq_or_lt_of_le hθ_le_h with heq | hlt
      · rw [stoppedProcess_eq_of_le heq.ge]
        have huntop : (θ ω).untopA = h := by rw [heq]; rfl
        rw [huntop]
      · exact stoppedProcess_eq_of_ge hlt.le
    rw [hstop]
    have hmem := jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
      ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le
        (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω))
    exact hφ₀_eqOn (hK_sub hmem)
  have hLHS_int : Integrable (fun ω ↦ φ (jumpFreeProcess p u ((θ ω).untopA : ℝ) ω))
      p.sampleMeasure := by
    have hsm : StronglyMeasurable (fun ω ↦ φ (jumpFreeProcess p u ((θ ω).untopA : ℝ) ω)) := by
      rw [show (fun ω ↦ φ (jumpFreeProcess p u ((θ ω).untopA : ℝ) ω)) =
        MeasureTheory.stoppedProcess
          (fun (t : ℝ≥0) ω' ↦ φ₀ (jumpFreeProcess p u (t : ℝ) ω')) θ h from
        funext fun ω ↦ (hLHS_eq ω).symm]
      exact (hIto.stronglyAdapted_X h).mono (riskFiltration.le h)
    refine Integrable.of_bound hsm.aestronglyMeasurable (max 0 Mφ) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hmem := jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
      ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le
        (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω))
    exact (hMφ _ (hK_sub hmem).le).trans (le_max_right 0 Mφ)
  have hDrift_eq : ∀ ω,
      (∫ s in Ioc (0 : ℝ≥0) h, H_drift s ω ∂nnvolume) =
        ∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
          ((p.σ ^ 2 * (jumpFreeProcess p u (s : ℝ) ω) ^ 2 / 2) *
              deriv (deriv φ) (jumpFreeProcess p u (s : ℝ) ω) +
            (p.a * jumpFreeProcess p u (s : ℝ) ω - p.c) *
              deriv φ (jumpFreeProcess p u (s : ℝ) ω)) ∂nnvolume := by
    intro ω
    have hθ_coe : ((θ ω).untopA : WithTop ℝ≥0) = θ ω :=
      coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)
    have hθ_le_h : (θ ω).untopA ≤ h := WithTop.coe_le_coe.mp
      (hθ_coe.trans_le (by dsimp [θ]; rw [preJumpExitTime_def]; exact min_le_right _ _))
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1 with s
    by_cases hs : s ∈ Ioc (0 : ℝ≥0) (θ ω).untopA
    · have hsh : s ∈ Ioc (0 : ℝ≥0) h := ⟨hs.1, hs.2.trans hθ_le_h⟩
      have hsθ : (s : WithTop ℝ≥0) ≤ θ ω := hθ_coe ▸ WithTop.coe_le_coe.mpr hs.2
      rw [indicator_of_mem hsh, indicator_of_mem hs]
      dsimp only [H_drift]; rw [ite_eq_left hsθ]
      have hy_pos : 0 < jumpFreeProcess p u (s : ℝ) ω :=
        hK_sub (jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
          (hsθ.trans (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω)))
      rw [hderiv1_eq _ hy_pos, hderiv2_eq _ hy_pos]; ring
    · rw [indicator_of_notMem hs]
      by_cases hsh : s ∈ Ioc (0 : ℝ≥0) h
      · have hnot : ¬ (s : WithTop ℝ≥0) ≤ θ ω := fun hle ↦
          hs ⟨hsh.1, WithTop.coe_le_coe.mp (hle.trans_eq hθ_coe.symm)⟩
        rw [indicator_of_mem hsh]; dsimp only [H_drift]; rw [ite_eq_right hnot]
      · rw [indicator_of_notMem hsh]
  have hDrift_int : Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) h, H_drift s ω ∂nnvolume)
      p.sampleMeasure := by
    have hsm : StronglyMeasurable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) h, H_drift s ω ∂nnvolume) :=
      ((isStronglyPredictable_integral_Ioc hIto.stronglyPredictable_drift).stronglyAdapted h).mono
        (riskFiltration.le h)
    refine Integrable.of_bound hsm.aestronglyMeasurable (C₂ * (h : ℝ)) (.of_forall fun ω ↦ ?_)
    calc ‖∫ s in Ioc (0 : ℝ≥0) h, H_drift s ω ∂nnvolume‖
        ≤ ∫ s in Ioc (0 : ℝ≥0) h, ‖H_drift s ω‖ ∂nnvolume := norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Ioc (0 : ℝ≥0) h, C₂ ∂nnvolume :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (integrableOn_const (hs := by simp) (hC := ENNReal.coe_ne_top))
            (.of_forall fun s ↦ by
              change ‖H_drift s ω‖ ≤ C₂
              rw [Real.norm_eq_abs]; exact hdrift_bdd s ω)
      _ = C₂ * (h : ℝ) := by
          rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
            smul_eq_mul, mul_comm]
  have hae_ito : (fun ω ↦ φ (jumpFreeProcess p u ((θ ω).untopA : ℝ) ω)) =ᵐ[p.sampleMeasure]
      fun ω ↦ φ u + (∫ s in Ioc (0 : ℝ≥0) h, H_drift s ω ∂nnvolume) +
        hW.itoIntegral H_diff h ω := by
    filter_upwards [hIto.eq_indist,
      (hW.localItoIntegral_eq_itoIntegral_indist hY.ae_continuous_W hH_bi).ae_eq_eval h]
      with ω heq hloc
    have hh := heq h
    have h0 : MeasureTheory.stoppedProcess
        (fun (t : ℝ≥0) ω' ↦ φ₀ (jumpFreeProcess p u (t : ℝ) ω')) θ 0 ω = φ u := by
      have h0le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ θ ω := WithTop.coe_zero (α := ℝ≥0) ▸ bot_le
      rw [stoppedProcess_eq_of_le h0le, NNReal.coe_zero, jumpFreeProcess_zero]
      exact hφ₀_eqOn ((sub_pos.mpr hε_lt).trans hu.1)
    rw [hLHS_eq ω, h0, hloc] at hh
    exact hh
  have hI_int : Integrable (fun ω ↦ hW.itoIntegral H_diff h ω) p.sampleMeasure :=
    (hW.memLp_itoIntegral hY.ae_continuous_W hH_bi h).integrable one_le_two
  refine ⟨hLHS_int, hDrift_int.congr (.of_forall hDrift_eq), ?_⟩
  rw [integral_congr_ae hae_ito,
    integral_add (f := fun ω ↦ φ u + ∫ s in Ioc (0 : ℝ≥0) h, H_drift s ω ∂nnvolume)
      ((integrable_const (φ u)).add hDrift_int) hI_int,
    hW.integral_itoIntegral_eq_zero hY.ae_continuous_W hH_bi h, add_zero,
    integral_add (f := fun _ ↦ φ u) (integrable_const (φ u)) hDrift_int,
    integral_const, probReal_univ, one_smul]
  congr 1
  exact integral_congr_ae (.of_forall hDrift_eq)

private lemma jumpFreeProcess_depends_on_fst (p : ModelParams) (u t : ℝ) (ω : SampleSpace) :
    jumpFreeProcess p u t ω = jumpFreeProcess p u t (ω.1, (0, 0)) := by
  have hgbm : ∀ s : ℝ, gbmFactor p s ω = gbmFactor p s (ω.1, (0, 0)) := fun s ↦ by
    rw [gbmFactor_def, gbmFactor_def, brownianDriver_def, brownianDriver_def]
  rw [jumpFreeProcess_def, jumpFreeProcess_def, hgbm t]
  congr 3
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [hgbm s]

private lemma exitTimeJumpFree_depends_on_fst (p : ModelParams) (u x₀ ε : ℝ) (ω : SampleSpace) :
    exitTimeJumpFree p u x₀ ε ω = exitTimeJumpFree p u x₀ ε (ω.1, (0, 0)) := by
  rw [exitTimeJumpFree_def, exitTimeJumpFree_def]
  congr 1; ext τ
  simp only [mem_ofPred_eq]
  congr! 3 with t _
  rw [jumpFreeProcess_depends_on_fst p u (t : ℝ) ω]

private lemma expMeasure_integral_indicator_Iic (r : ℝ) (hr : 0 < r) (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg_cont : Continuous g) :
    (∫ t : ℝ, (if t.toNNReal ≤ T then g t.toNNReal else 0) ∂expMeasure r) =
      ∫ t : ℝ, (∫ s in Ioc (0 : ℝ≥0) (min T t.toNNReal), r * g s ∂nnvolume) ∂expMeasure r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc (0 : ℝ≥0) T))
  set Cg := max 0 Mg
  have hCg : ∀ s ≤ T, |g s| ≤ Cg := fun s hs ↦ by
    have h1 : ‖g s‖ ≤ Mg := hMg s ⟨bot_le, hs⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 0 Mg)
  have hLHS : (∫ t : ℝ, (if t.toNNReal ≤ T then g t.toNNReal else 0) ∂expMeasure r) =
      ∫ s in Ioc (0 : ℝ≥0) T, r * Real.exp (-(r * (s : ℝ))) * g s ∂nnvolume := by
    have hcongr_nn : (∫ s in Ioc (0 : ℝ≥0) T,
        r * Real.exp (-(r * (s : ℝ))) * g (s : ℝ).toNNReal ∂nnvolume) =
        ∫ s in Ioc (0 : ℝ≥0) T, r * Real.exp (-(r * (s : ℝ))) * g s ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [Real.toNNReal_coe]
    rw [integral_expMeasure_eq_integral_Ioi hr, ← hcongr_nn,
      setIntegral_nnvolume_Ioc_eq_intervalIntegral
        (f := fun x ↦ r * Real.exp (-(r * x)) * g x.toNNReal) T,
      intervalIntegral.integral_of_le T.coe_nonneg,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioc (0 : ℝ) (T : ℝ)
    · have ht_nn : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
      rw [indicator_of_mem ht.1, indicator_of_mem ht, smul_eq_mul, ite_eq_left ht_nn]
    · rw [indicator_of_notMem ht]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · have hnot : ¬ t.toNNReal ≤ T := fun hle ↦ ht ⟨ht0, Real.toNNReal_le_iff_le_coe.mp hle⟩
        rw [indicator_of_mem ht0, ite_eq_right hnot, smul_zero]
      · rw [indicator_of_notMem ht0]
  let F : ℝ≥0 × ℝ → ℝ := fun q ↦ if (q.1 : ℝ) < q.2 then r * g q.1 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_fst)
      measurable_snd)
      (measurable_const.mul (hg_cont.measurable.comp measurable_fst)) measurable_const
  have : IsFiniteMeasure (nnvolume.restrict (Ioc (0 : ℝ≥0) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hF_int : Integrable F ((nnvolume.restrict (Ioc (0 : ℝ≥0) T)).prod (expMeasure r)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (r * Cg) ?_
    have hnull : ((nnvolume.restrict (Ioc (0 : ℝ≥0) T)).prod (expMeasure r))
        ((Ioc (0 : ℝ≥0) T)ᶜ ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
    have hq1 : q.1 ∈ Ioc (0 : ℝ≥0) T := by simpa using hq
    dsimp only [F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hCg q.1 hq1.2) hr.le
    · rw [norm_zero]; exact mul_nonneg hr.le (le_max_left 0 Mg)
  have hRHS1 : (∫ t : ℝ, (∫ s in Ioc (0 : ℝ≥0) (min T t.toNNReal), r * g s ∂nnvolume)
        ∂expMeasure r) =
      ∫ t : ℝ, (∫ s in Ioc (0 : ℝ≥0) T, F (s, t) ∂nnvolume) ∂expMeasure r := by
    refine integral_congr_ae ((ae_pos_expMeasure r).mono fun t ht ↦ ?_)
    change (∫ s in Ioc (0 : ℝ≥0) (min T t.toNNReal), r * g s ∂nnvolume) =
      ∫ s in Ioc (0 : ℝ≥0) T, F (s, t) ∂nnvolume
    have hIoo_L : nnvolume.restrict (Ioc (0 : ℝ≥0) (min T t.toNNReal)) =
        nnvolume.restrict (Ioo (0 : ℝ≥0) (min T t.toNNReal)) :=
      restrict_Ioo_eq_restrict_Ioc.symm
    have hIoo_R : nnvolume.restrict (Ioc (0 : ℝ≥0) T) = nnvolume.restrict (Ioo (0 : ℝ≥0) T) :=
      restrict_Ioo_eq_restrict_Ioc.symm
    rw [hIoo_L, hIoo_R, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    congr 1 with s
    by_cases hs : s ∈ Ioo (0 : ℝ≥0) (min T t.toNNReal)
    · have hsT : s ∈ Ioo (0 : ℝ≥0) T := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
      have hst : (s : ℝ) < t := by
        have hlt := hs.2.trans_le (min_le_right _ _)
        rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le] at hlt
      rw [indicator_of_mem hs, indicator_of_mem hsT]
      dsimp only [F]; rw [ite_eq_left hst]
    · rw [indicator_of_notMem hs]
      by_cases hsT : s ∈ Ioo (0 : ℝ≥0) T
      · have hnot : ¬ (s : ℝ) < t := fun hlt ↦ hs ⟨hsT.1, lt_min hsT.2 (by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]; exact hlt)⟩
        rw [indicator_of_mem hsT]
        dsimp only [F]; rw [ite_eq_right hnot]
      · rw [indicator_of_notMem hsT]
  have hRHS2 : (∫ s in Ioc (0 : ℝ≥0) T, (∫ t : ℝ, F (s, t) ∂expMeasure r) ∂nnvolume) =
      ∫ s in Ioc (0 : ℝ≥0) T, r * Real.exp (-(r * (s : ℝ))) * g s ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hF_ind : (fun t : ℝ ↦ F (s, t)) = (Ioi (s : ℝ)).indicator (fun _ ↦ r * g s) := by
      ext t; dsimp only [F]
      by_cases ht : (s : ℝ) < t
      · rw [ite_eq_left ht, indicator_of_mem ht]
      · rw [ite_eq_right ht, indicator_of_notMem ht]
    rw [hF_ind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      measureReal_Ioi_expMeasure hr (s : ℝ), ite_eq_left s.coe_nonneg]
    ring
  rw [hLHS, hRHS1, ← integral_prod_symm F hF_int, integral_prod F hF_int, hRHS2]

private lemma measurable_wienerExitTime (p : ModelParams) (u x₀ ε : ℝ) (h : ℝ≥0) :
    Measurable (fun x : ℕ → C(unitInterval, ℝ) ↦
      (min (exitTimeJumpFree p u x₀ ε (x, (0, 0))) (h : WithTop ℝ≥0)).untopA) := by
  let τ_h : SampleSpace → WithTop ℝ≥0 :=
    fun ω ↦ min (exitTimeJumpFree p u x₀ ε ω) (h : WithTop ℝ≥0)
  have hτh_ne : ∀ ω, τ_h ω ≠ ⊤ := fun ω ↦
    ne_top_of_le_ne_top (b := (h : WithTop ℝ≥0)) WithTop.coe_ne_top (min_le_right _ _)
  have hst : Measurable (fun ω : SampleSpace ↦ (τ_h ω).untopA) := by
    let m := (isStoppingTime_exitTimeJumpFree p u x₀ ε).min
      (isStoppingTime_const riskFiltration h)
    rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
    refine measurable_generateFrom ?_; rintro _ ⟨a, rfl⟩
    have heq : (fun ω : SampleSpace ↦ (τ_h ω).untopA) ⁻¹' Iic a =
        {ω : SampleSpace | τ_h ω ≤ (a : WithTop ℝ≥0)} := by
      ext ω; simp [← WithTop.coe_le_coe, coe_untopA_eq (hτh_ne ω)]
    rw [heq]; exact riskFiltration.le a _ (m a)
  exact hst.comp (measurable_id.prodMk measurable_const)

private lemma integrable_jumpRateIntegral_prod (p : ModelParams) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) (u x₀ ε : ℝ) (h : ℝ≥0) :
    let sMax : (ℕ → C(unitInterval, ℝ)) → ℝ≥0 := fun x ↦
      (min (exitTimeJumpFree p u x₀ ε (x, (0, 0))) (h : WithTop ℝ≥0)).untopA
    let R_fn : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun xt ↦
      ∫ s in Ioc (0 : ℝ≥0) (min (sMax xt.1) xt.2.toNNReal),
        (p.lam * ∫ z in Ioi (0 : ℝ),
          (φ (max 0 (jumpFreeProcess p u (s : ℝ) (xt.1, (0, 0)) + z)) -
            φ (max 0 (jumpFreeProcess p u (s : ℝ) (xt.1, (0, 0))))) ∂p.jumpMeasure) ∂nnvolume
    Measurable R_fn ∧ Integrable R_fn (stdWienerInfinitePi.prod (expMeasure p.lam)) := by
  intro sMax R_fn
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  rw [isTestFunction_def] at hφ
  rcases hφ with ⟨_, hφc, Mφ, hMφ⟩
  set Cφ := max 0 Mφ
  have hφ₀_cont : Continuous (fun r : ℝ ↦ φ (max 0 r)) :=
    hφc.comp_continuous (continuous_const.max continuous_id) fun r ↦ le_max_left 0 r
  have hφ₀_bdd : ∀ r : ℝ, |φ (max 0 r)| ≤ Cφ := fun r ↦
    (hMφ (max 0 r) (le_max_left 0 r)).trans (le_max_right 0 Mφ)
  have hsMax_meas : Measurable sMax := measurable_wienerExitTime p u x₀ ε h
  have hmin_le : ∀ xt : (ℕ → C(unitInterval, ℝ)) × ℝ, min (sMax xt.1) xt.2.toNNReal ≤ h := by
    intro xt
    have hne : min (exitTimeJumpFree p u x₀ ε (xt.1, (0, 0))) (h : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top (b := (h : WithTop ℝ≥0)) WithTop.coe_ne_top (min_le_right _ _)
    exact (min_le_left _ _).trans <| WithTop.coe_le_coe.mp <|
      (coe_untopA_eq hne).trans_le (min_le_right _ _)
  have hY_meas : Measurable (fun q : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      jumpFreeProcess p u (q.1 : ℝ) (q.2, (0, 0))) := by
    have hpred := (isItoProcess_jumpFreeProcess p u).isStronglyPredictable_X
    have hm := (hpred.mono riskFiltration.predictable_le_prod).measurable
    exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hg2_meas : Measurable (fun q : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      p.lam * ∫ z in Ioi (0 : ℝ),
        (φ (max 0 (jumpFreeProcess p u (q.1 : ℝ) (q.2, (0, 0)) + z)) -
          φ (max 0 (jumpFreeProcess p u (q.1 : ℝ) (q.2, (0, 0))))) ∂p.jumpMeasure) := by
    let H_in : (ℝ≥0 × (ℕ → C(unitInterval, ℝ))) × ℝ → ℝ := fun qz ↦
      φ (max 0 (jumpFreeProcess p u (qz.1.1 : ℝ) (qz.1.2, (0, 0)) + qz.2)) -
        φ (max 0 (jumpFreeProcess p u (qz.1.1 : ℝ) (qz.1.2, (0, 0))))
    have hHin : Measurable H_in :=
      (hφ₀_cont.measurable.comp ((hY_meas.comp measurable_fst).add measurable_snd)).sub
        (hφ₀_cont.measurable.comp (hY_meas.comp measurable_fst))
    exact measurable_const.mul
      (hHin.stronglyMeasurable.integral_prod_right'
        (ν := p.jumpMeasure.restrict (Ioi 0))).measurable
  have hR_meas : Measurable R_fn := by
    have hR_eq : R_fn = fun xt ↦
        ∫ s in Ioc (0 : ℝ≥0) h,
          (if s ≤ min (sMax xt.1) xt.2.toNNReal then
            p.lam * ∫ z in Ioi (0 : ℝ),
              (φ (max 0 (jumpFreeProcess p u (s : ℝ) (xt.1, (0, 0)) + z)) -
                φ (max 0 (jumpFreeProcess p u (s : ℝ) (xt.1, (0, 0))))) ∂p.jumpMeasure
          else 0) ∂nnvolume := by
      ext xt; dsimp only [R_fn]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with s
      by_cases hs : s ∈ Ioc (0 : ℝ≥0) (min (sMax xt.1) xt.2.toNNReal)
      · have hsh : s ∈ Ioc (0 : ℝ≥0) h := ⟨hs.1, hs.2.trans (hmin_le xt)⟩
        rw [indicator_of_mem hs, indicator_of_mem hsh, ite_eq_left hs.2]
      · rw [indicator_of_notMem hs]
        by_cases hsh : s ∈ Ioc (0 : ℝ≥0) h
        · rw [indicator_of_mem hsh, ite_eq_right (fun hle ↦ hs ⟨hsh.1, hle⟩)]
        · rw [indicator_of_notMem hsh]
    rw [hR_eq]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc (0 : ℝ≥0) h)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hite_m : Measurable (fun q : ℝ≥0 × ((ℕ → C(unitInterval, ℝ)) × ℝ) ↦
        if q.1 ≤ min (sMax q.2.1) q.2.2.toNNReal then
          p.lam * ∫ z in Ioi (0 : ℝ),
            (φ (max 0 (jumpFreeProcess p u (q.1 : ℝ) (q.2.1, (0, 0)) + z)) -
              φ (max 0 (jumpFreeProcess p u (q.1 : ℝ) (q.2.1, (0, 0))))) ∂p.jumpMeasure
        else 0) :=
      Measurable.ite
        (measurableSet_le measurable_fst
          ((hsMax_meas.comp (measurable_fst.comp measurable_snd)).min
            (measurable_real_toNNReal.comp (measurable_snd.comp measurable_snd))))
        (hg2_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        measurable_const
    exact (hite_m.stronglyMeasurable.integral_prod_left'
      (μ := nnvolume.restrict (Ioc (0 : ℝ≥0) h))).measurable
  refine ⟨hR_meas, Integrable.of_bound hR_meas.aestronglyMeasurable
    (p.lam * (2 * Cφ) * (h : ℝ)) (.of_forall fun xt ↦ ?_)⟩
  calc ‖R_fn xt‖
      ≤ ∫ _s in Ioc (0 : ℝ≥0) (min (sMax xt.1) xt.2.toNNReal), (p.lam * (2 * Cφ)) ∂nnvolume := by
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (integrableOn_const (hs := by simp) (hC := ENNReal.coe_ne_top))
            (.of_forall fun s ↦ ?_))
        change ‖p.lam * _‖ ≤ p.lam * (2 * Cφ)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos p.lam_pos]
        refine mul_le_mul_of_nonneg_left ?_ p.lam_pos.le
        calc ‖∫ z in Ioi (0 : ℝ), _ ∂p.jumpMeasure‖
            ≤ ∫ _z in Ioi (0 : ℝ), (2 * Cφ) ∂p.jumpMeasure := by
              refine (norm_integral_le_integral_norm _).trans
                (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                  (integrableOn_const (hs := measure_ne_top p.jumpMeasure _)
                    (hC := ENNReal.coe_ne_top))
                  (.of_forall fun z ↦ ?_))
              change ‖φ (max 0 _) - φ (max 0 _)‖ ≤ 2 * Cφ
              rw [Real.norm_eq_abs]
              calc |φ (max 0 _) - φ (max 0 _)|
                  ≤ |φ (max 0 _)| + |φ (max 0 _)| := abs_sub _ _
                _ ≤ Cφ + Cφ := add_le_add (hφ₀_bdd _) (hφ₀_bdd _)
                _ = 2 * Cφ := by ring
          _ = 2 * Cφ := by
              rw [setIntegral_const, Measure.real_def, jumpMeasure_Ioi_eq_one p,
                ENNReal.toReal_one, smul_eq_mul, one_mul]
    _ = p.lam * (2 * Cφ) * ((min (sMax xt.1) xt.2.toNNReal : ℝ≥0) : ℝ) := by
        rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, smul_eq_mul, mul_comm]
    _ ≤ p.lam * (2 * Cφ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hmin_le xt))
          (mul_nonneg p.lam_pos.le (mul_nonneg zero_le_two (le_max_left 0 Mφ)))

private lemma integral_jump_fubini (p : ModelParams) {φ : ℝ → ℝ} (hφ : IsTestFunction φ)
    {x₀ ε u : ℝ} (hε_lt : ε < x₀) (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    let τ_h : SampleSpace → WithTop ℝ≥0 :=
      fun ω ↦ min (exitTimeJumpFree p u x₀ ε ω) (h : WithTop ℝ≥0)
    (Integrable (fun ω : SampleSpace ↦
        if ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ τ_h ω then
          φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω + jumpSize ω 0) -
            φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω)
        else 0) p.sampleMeasure) ∧
      (Integrable (fun ω : SampleSpace ↦
        ∫ s in Ioc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
          (p.lam * ∫ z in Ioi (0 : ℝ),
            (φ (jumpFreeProcess p u (s : ℝ) ω + z) -
              φ (jumpFreeProcess p u (s : ℝ) ω)) ∂p.jumpMeasure) ∂nnvolume)
        p.sampleMeasure) ∧
      (∫ ω : SampleSpace,
          (if ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ τ_h ω then
            φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω + jumpSize ω 0) -
              φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω)
          else 0) ∂p.sampleMeasure =
        ∫ ω : SampleSpace,
          (∫ s in Ioc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
            (p.lam * ∫ z in Ioi (0 : ℝ),
              (φ (jumpFreeProcess p u (s : ℝ) ω + z) -
                φ (jumpFreeProcess p u (s : ℝ) ω)) ∂p.jumpMeasure) ∂nnvolume)
          ∂p.sampleMeasure) := by
  intro τ_h
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have hφ_orig := hφ
  rw [isTestFunction_def] at hφ
  rcases hφ with ⟨_, hφc, Mφ, hMφ⟩
  set Cφ := max 0 Mφ
  have hφ₀_cont : Continuous (fun r : ℝ ↦ φ (max 0 r)) :=
    hφc.comp_continuous (continuous_const.max continuous_id) fun r ↦ le_max_left 0 r
  have hφ₀_bdd : ∀ r : ℝ, |φ (max 0 r)| ≤ Cφ := fun r ↦
    (hMφ (max 0 r) (le_max_left 0 r)).trans (le_max_right 0 Mφ)
  have hτh_ne : ∀ ω, τ_h ω ≠ ⊤ := fun ω ↦
    ne_top_of_le_ne_top (b := (h : WithTop ℝ≥0)) WithTop.coe_ne_top (min_le_right _ _)
  let sMax : (ℕ → C(unitInterval, ℝ)) → ℝ≥0 := fun x ↦ (τ_h (x, (0, 0))).untopA
  have hsMax_eq : ∀ ω : SampleSpace, (τ_h ω).untopA = sMax ω.1 := fun ω ↦ by
    dsimp [sMax, τ_h]; rw [exitTimeJumpFree_depends_on_fst p u x₀ ε ω]
  have hsMax_meas : Measurable sMax := measurable_wienerExitTime p u x₀ ε h
  have hY_meas : Measurable (fun q : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      jumpFreeProcess p u (q.1 : ℝ) (q.2, (0, 0))) := by
    have hpred := (isItoProcess_jumpFreeProcess p u).isStronglyPredictable_X
    have hm := (hpred.mono riskFiltration.predictable_le_prod).measurable
    exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let proj : SampleSpace → (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) :=
    fun ω ↦ (ω.1, (ω.2.1 0, ω.2.2 0))
  have hmp_proj : MeasurePreserving proj p.sampleMeasure
      (stdWienerInfinitePi.prod ((expMeasure p.lam).prod p.jumpMeasure)) := by
    rw [ModelParams.sampleMeasure_def]
    exact (MeasurePreserving.id stdWienerInfinitePi).prod
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure p.lam) 0).prod
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ p.jumpMeasure) 0))
  let K : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) → ℝ := fun z ↦
    if z.2.1.toNNReal ≤ sMax z.1 then
      φ (max 0 (jumpFreeProcess p u (z.2.1.toNNReal : ℝ) (z.1, (0, 0)) + max 0 z.2.2)) -
        φ (max 0 (jumpFreeProcess p u (z.2.1.toNNReal : ℝ) (z.1, (0, 0))))
    else 0
  have hK_meas : Measurable K := by
    have hmT : Measurable (fun z : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦ z.2.1.toNNReal) :=
      measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd)
    have hmY : Measurable (fun z : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
        jumpFreeProcess p u (z.2.1.toNNReal : ℝ) (z.1, (0, 0))) :=
      hY_meas.comp (hmT.prodMk measurable_fst)
    have hmξ : Measurable (fun z : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦ max (0 : ℝ) z.2.2) :=
      measurable_const.max (measurable_snd.comp measurable_snd)
    exact Measurable.ite (measurableSet_le hmT (hsMax_meas.comp measurable_fst))
      ((hφ₀_cont.measurable.comp (hmY.add hmξ)).sub (hφ₀_cont.measurable.comp hmY))
      measurable_const
  have hK_bdd : ∀ z, |K z| ≤ 2 * Cφ := fun z ↦ by
    dsimp only [K]; split_ifs
    · calc |φ (max 0 _) - φ (max 0 _)|
          ≤ |φ (max 0 _)| + |φ (max 0 _)| := abs_sub _ _
        _ ≤ Cφ + Cφ := add_le_add (hφ₀_bdd _) (hφ₀_bdd _)
        _ = 2 * Cφ := by ring
    · rw [abs_zero]; exact mul_nonneg zero_le_two (le_max_left 0 Mφ)
  have hK_int : Integrable K
      (stdWienerInfinitePi.prod ((expMeasure p.lam).prod p.jumpMeasure)) :=
    Integrable.of_bound hK_meas.aestronglyMeasurable (2 * Cφ)
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hK_bdd z)
  have hJ_ae_eq : (fun ω : SampleSpace ↦
      if ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ τ_h ω then
        φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω + jumpSize ω 0) -
          φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω)
      else 0) =ᵐ[p.sampleMeasure] (K ∘ proj) := by
    filter_upwards [ae_forall_interarrivalTime_pos p, ae_forall_jumpSize_nonneg p]
      with ω hint_pos hjump
    have hT0 : arrivalTime ω 0 = ω.2.1 0 := by
      have hp := hint_pos 0; rw [interarrivalTime_def] at hp
      have hw : 0 < ω.2.1 0 := by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at hp; exact lt_irrefl 0 hp
      rw [arrivalTime_def, Finset.range_one, Finset.sum_singleton, interarrivalTime_def,
        max_eq_right hw.le]
    have hξ0 : max 0 (ω.2.2 0) = jumpSize ω 0 := by
      rw [← jumpSize_def ω 0, max_eq_right (hjump 0)]
    have hcond_iff : (((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ τ_h ω) ↔
        (ω.2.1 0).toNNReal ≤ sMax ω.1 := by
      have hc1 := coe_untopA_eq (hτh_ne ω)
      rw [hT0, ← hsMax_eq ω]; nth_rw 1 [← hc1]; exact WithTop.coe_le_coe
    dsimp only [Function.comp_apply, K, proj]
    by_cases hc : (ω.2.1 0).toNNReal ≤ sMax ω.1
    · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc, hT0, hξ0,
        ← jumpFreeProcess_depends_on_fst p u ((ω.2.1 0).toNNReal : ℝ) ω]
      have hle_exit : ((ω.2.1 0).toNNReal : WithTop ℝ≥0) ≤ exitTimeJumpFree p u x₀ ε ω := by
        have h1 := (hcond_iff.mpr hc).trans (min_le_left _ _); rwa [hT0] at h1
      have hY_pos : 0 < jumpFreeProcess p u ((ω.2.1 0).toNNReal : ℝ) ω :=
        (sub_pos.mpr hε_lt).trans_le
          (jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu hle_exit).1
      rw [max_eq_right (add_nonneg hY_pos.le (hjump 0)), max_eq_right hY_pos.le]
    · rw [ite_eq_right (mt hcond_iff.mp hc), ite_eq_right hc]
  let R_fn : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun xt ↦
    ∫ s in Ioc (0 : ℝ≥0) (min (sMax xt.1) xt.2.toNNReal),
      (p.lam * ∫ z in Ioi (0 : ℝ),
        (φ (max 0 (jumpFreeProcess p u (s : ℝ) (xt.1, (0, 0)) + z)) -
          φ (max 0 (jumpFreeProcess p u (s : ℝ) (xt.1, (0, 0))))) ∂p.jumpMeasure) ∂nnvolume
  obtain ⟨hR_meas, hR_int⟩ := integrable_jumpRateIntegral_prod p hφ_orig u x₀ ε h
  have hmp_xt : MeasurePreserving (fun ω : SampleSpace ↦ (ω.1, ω.2.1 0)) p.sampleMeasure
      (stdWienerInfinitePi.prod (expMeasure p.lam)) := by
    have hfst_snd : (fun ω : SampleSpace ↦ (ω.1, ω.2.1 0)) =
        (fun z : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦ (z.1, z.2.1)) ∘ proj := rfl
    rw [hfst_snd]
    exact ((MeasurePreserving.id stdWienerInfinitePi).prod measurePreserving_fst).comp hmp_proj
  have hR_ae_eq : (fun ω : SampleSpace ↦ R_fn (ω.1, ω.2.1 0)) =ᵐ[p.sampleMeasure]
      fun ω : SampleSpace ↦
        ∫ s in Ioc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
          (p.lam * ∫ z in Ioi (0 : ℝ),
            (φ (jumpFreeProcess p u (s : ℝ) ω + z) -
              φ (jumpFreeProcess p u (s : ℝ) ω)) ∂p.jumpMeasure) ∂nnvolume := by
    filter_upwards [ae_forall_interarrivalTime_pos p] with ω hint_pos
    have hT0 : arrivalTime ω 0 = ω.2.1 0 := by
      have hp := hint_pos 0; rw [interarrivalTime_def] at hp
      have hw : 0 < ω.2.1 0 := by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at hp; exact lt_irrefl 0 hp
      rw [arrivalTime_def, Finset.range_one, Finset.sum_singleton, interarrivalTime_def,
        max_eq_right hw.le]
    have huntop_eq : min (sMax ω.1) (ω.2.1 0).toNNReal =
        (preJumpExitTime p u x₀ ε h ω).untopA := by
      apply WithTop.coe_injective
      rw [WithTop.coe_min, ← hsMax_eq ω, coe_untopA_eq (hτh_ne ω),
        coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω), ← hT0, preJumpExitTime_def]
      dsimp only [τ_h]; exact min_right_comm _ _ _
    dsimp only [R_fn]; rw [huntop_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_exit : (s : WithTop ℝ≥0) ≤ exitTimeJumpFree p u x₀ ε ω :=
      (WithTop.coe_le_coe.mpr hs.2).trans
        ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le
          (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω))
    have hY_pos : 0 < jumpFreeProcess p u (s : ℝ) ω :=
      (sub_pos.mpr hε_lt).trans_le (jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu hs_exit).1
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [← jumpFreeProcess_depends_on_fst p u (s : ℝ) ω,
      max_eq_right (add_nonneg hY_pos.le (mem_Ioi.mp hz).le), max_eq_right hY_pos.le]
  have hslice_eq : ∀ x : ℕ → C(unitInterval, ℝ),
      (∫ yz : ℝ × ℝ, K (x, yz) ∂((expMeasure p.lam).prod p.jumpMeasure)) =
        ∫ t : ℝ, R_fn (x, t) ∂expMeasure p.lam := by
    intro x
    have hKx_meas : Measurable (fun yz : ℝ × ℝ ↦ K (x, yz)) :=
      hK_meas.comp (measurable_const.prodMk measurable_id)
    have hKx_int : Integrable (fun yz : ℝ × ℝ ↦ K (x, yz))
        ((expMeasure p.lam).prod p.jumpMeasure) :=
      Integrable.of_bound hKx_meas.aestronglyMeasurable (2 * Cφ)
        (.of_forall fun yz ↦ by rw [Real.norm_eq_abs]; exact hK_bdd (x, yz))
    rw [integral_prod _ hKx_int]
    let g : ℝ≥0 → ℝ := fun s ↦
      ∫ z in Ioi (0 : ℝ),
        (φ (max 0 (jumpFreeProcess p u (s : ℝ) (x, (0, 0)) + z)) -
          φ (max 0 (jumpFreeProcess p u (s : ℝ) (x, (0, 0))))) ∂p.jumpMeasure
    have hg_cont : Continuous g := by
      refine continuous_of_dominated
        (F := fun (s : ℝ≥0) (z : ℝ) ↦
          φ (max 0 (jumpFreeProcess p u (s : ℝ) (x, (0, 0)) + z)) -
            φ (max 0 (jumpFreeProcess p u (s : ℝ) (x, (0, 0)))))
        (bound := fun _ ↦ 2 * Cφ) ?_ ?_ ?_ ?_
      · intro s
        exact ((hφ₀_cont.comp (continuous_const.add continuous_id)).sub continuous_const
          ).measurable.aestronglyMeasurable
      · intro s
        filter_upwards with z
        rw [Real.norm_eq_abs]
        calc |φ (max 0 _) - φ (max 0 _)|
            ≤ |φ (max 0 _)| + |φ (max 0 _)| := abs_sub _ _
          _ ≤ Cφ + Cφ := add_le_add (hφ₀_bdd _) (hφ₀_bdd _)
          _ = 2 * Cφ := by ring
      · exact integrableOn_const (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top)
      · filter_upwards with z
        have hcY : Continuous (fun s : ℝ≥0 ↦ jumpFreeProcess p u (s : ℝ) (x, (0, 0))) :=
          (continuous_jumpFreeProcess p u (x, (0, 0))).comp NNReal.continuous_coe
        exact (hφ₀_cont.comp (hcY.add continuous_const)).sub (hφ₀_cont.comp hcY)
    have hstep1 : (∫ t : ℝ, (∫ z : ℝ, K (x, (t, z)) ∂p.jumpMeasure) ∂expMeasure p.lam) =
        ∫ t : ℝ, (if t.toNNReal ≤ sMax x then g t.toNNReal else 0) ∂expMeasure p.lam := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : t.toNNReal ≤ sMax x
      · dsimp only [K]; simp only [ht, ↓reduceIte]
        have hae_pos : ∀ᵐ z ∂p.jumpMeasure, z ∈ Ioi (0 : ℝ) := by
          rw [ae_iff]
          have hc : {z : ℝ | ¬ z ∈ Ioi (0 : ℝ)} = Iic 0 := by ext z; simp
          rw [hc]; exact p.jumpMeasure_nonpos_eq_zero
        rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
          (hae_pos.mono fun _ hz hnot ↦ absurd hz hnot)]
        exact setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
          rw [max_eq_right (mem_Ioi.mp hz).le]
      · dsimp only [K]; simp [ht]
    rw [hstep1, expMeasure_integral_indicator_Iic p.lam p.lam_pos (sMax x) hg_cont]
  refine ⟨(hmp_proj.integrable_comp_of_integrable hK_int).congr hJ_ae_eq.symm,
    (hmp_xt.integrable_comp_of_integrable hR_int).congr hR_ae_eq, ?_⟩
  have hproj_int : (∫ ω, K (proj ω) ∂p.sampleMeasure) =
      ∫ z, K z ∂(stdWienerInfinitePi.prod ((expMeasure p.lam).prod p.jumpMeasure)) := by
    rw [← hmp_proj.map_eq, integral_map hmp_proj.measurable.aemeasurable
      (hmp_proj.map_eq ▸ hK_meas.aestronglyMeasurable)]
  have hxt_int : (∫ xt, R_fn xt ∂(stdWienerInfinitePi.prod (expMeasure p.lam))) =
      ∫ ω, R_fn (ω.1, ω.2.1 0) ∂p.sampleMeasure := by
    rw [← hmp_xt.map_eq, integral_map hmp_xt.measurable.aemeasurable
      (hmp_xt.map_eq ▸ hR_meas.aestronglyMeasurable)]
  rw [integral_congr_ae hJ_ae_eq, Function.comp_def, hproj_int, integral_prod K hK_int,
    integral_congr_ae (.of_forall hslice_eq), ← integral_prod R_fn hR_int, hxt_int,
    integral_congr_ae hR_ae_eq]

private lemma stopped_jumpDiffusion_split_ae (p : ModelParams) (φ : ℝ → ℝ)
    {x₀ ε u : ℝ} (hε_lt : ε < x₀) (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    let θ := preJumpExitTime p u x₀ ε h
    let τ_h : SampleSpace → WithTop ℝ≥0 :=
      fun ω ↦ min (exitTimeJumpFree p u x₀ ε ω) (h : WithTop ℝ≥0)
    (fun ω ↦ φ (stoppedCapitalAtRuin p u θ ω)) =ᵐ[p.sampleMeasure]
      fun ω ↦ φ (jumpFreeProcess p u ((θ ω).untopA : ℝ) ω) +
        (if ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ τ_h ω then
          φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω + jumpSize ω 0) -
            φ (jumpFreeProcess p u ((arrivalTime ω 0).toNNReal : ℝ) ω)
        else 0) := by
  intro θ τ_h
  filter_upwards [preJumpExitTime_lt_ruinTime_ae p hε_lt hu h,
    ae_forall_interarrivalTime_pos p] with ω hruin hint_pos
  have hT0_pos : 0 < arrivalTime ω 0 := by
    rw [arrivalTime_def, Finset.range_one, Finset.sum_singleton]; exact hint_pos 0
  have hθ_eq_min : preJumpExitTime p u x₀ ε h ω =
      min (τ_h ω) ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) := by
    dsimp only [τ_h]; rw [preJumpExitTime_def]; exact min_right_comm _ _ _
  rw [stoppedCapitalAtRuin_def, min_eq_left hruin.1.le]
  by_cases hc : ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ τ_h ω
  · rw [ite_eq_left hc]
    have hθ_val : (θ ω).untopA = (arrivalTime ω 0).toNNReal := by
      apply WithTop.coe_injective
      rw [coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω), hθ_eq_min, min_eq_right hc]
    have hθ_real : ((θ ω).untopA : ℝ) = arrivalTime ω 0 := by
      rw [hθ_val, Real.coe_toNNReal _ hT0_pos.le]
    have hT_gt : ∀ k : ℕ, k ≠ 0 → arrivalTime ω 0 < arrivalTime ω k := fun k hk ↦ by
      have h1 : arrivalTime ω 0 < arrivalTime ω 1 := by
        rw [arrivalTime_def, arrivalTime_def]
        rw [Finset.sum_range_succ (n := 1)]
        exact lt_add_of_pos_right _ (hint_pos 1)
      exact h1.trans_le (arrivalTime_mono ω (Nat.one_le_iff_ne_zero.mpr hk))
    have hcap : capitalProcess p u ((θ ω).untopA : ℝ) ω =
        jumpFreeProcess p u ((θ ω).untopA : ℝ) ω + jumpSize ω 0 := by
      rw [hθ_real, capitalProcess_def, jumpFreeProcess_def]
      have htsum : (∑' k : ℕ, if arrivalTime ω k ≤ arrivalTime ω 0 then
          (gbmFactor p (arrivalTime ω k) ω)⁻¹ * jumpSize ω k else 0) =
          (gbmFactor p (arrivalTime ω 0) ω)⁻¹ * jumpSize ω 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro k hk; rw [ite_eq_right (not_le_of_gt (hT_gt k hk))]
      rw [htsum, mul_add, mul_inv_cancel_left₀ (gbmFactor_pos p _ ω).ne']
    rw [hcap, hθ_val]; ring
  · rw [ite_eq_right hc, add_zero]
    have hlt_T0 : ((θ ω).untopA : ℝ) < arrivalTime ω 0 := by
      have hlt_wt : ((θ ω).untopA : WithTop ℝ≥0) < ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) := by
        rw [coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω), hθ_eq_min,
          min_eq_left (le_of_not_ge hc)]
        exact lt_of_not_ge hc
      rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT0_pos.le] at hlt_wt
      exact hlt_wt
    rw [capitalProcess_eq_jumpFreeProcess_of_lt_firstArrival p u _ ω hlt_T0]

/-- **Stopped jump-diffusion Itô/Dynkin formula**: for any admissible test function
`φ ∈ C^2((0, ∞)) ∩ C_b([0, ∞))`, corridor `(x₀ - ε, x₀ + ε) ⊂ (0, ∞)` with `u ∈ (x₀ - ε, x₀ + ε)`,
and deterministic horizon `h : ℝ≥0`, stopping at `θ = preJumpExitTime p u x₀ ε h` satisfies
`E[φ(X^u_{θ ∧ τ})] = φ(u) + E[∫_0^θ (L φ)(Y^u_s) ds]`. -/
theorem integral_stopped_jumpDiffusion_eq_ideOperator (p : ModelParams) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) {x₀ ε u : ℝ} (hε_lt : ε < x₀)
    (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    ∫ ω, φ (stoppedCapitalAtRuin p u (preJumpExitTime p u x₀ ε h) ω) ∂p.sampleMeasure =
      φ u + ∫ ω, (∫ s in Ioc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
        ideOperator p φ (jumpFreeProcess p u (s : ℝ) ω) ∂nnvolume) ∂p.sampleMeasure := by
  obtain ⟨hY_int, hDrift_int, hY_eq⟩ :=
    integral_stopped_jumpFree_contDiffOn p hφ hε_lt hu h
  obtain ⟨hJ_int, hJump_int, hJ_eq⟩ := integral_jump_fubini p hφ hε_lt hu h
  have hsplit := stopped_jumpDiffusion_split_ae p φ hε_lt hu h
  rw [integral_congr_ae hsplit, integral_add hY_int hJ_int, hY_eq, hJ_eq, add_assoc,
    ← integral_add hDrift_int hJump_int]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [isTestFunction_def] at hφ
  rcases hφ with ⟨hφ2, hφc, Mφ, hMφ⟩
  have hord : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hK_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ Ioi (0 : ℝ) := fun _ hx ↦
    (sub_pos.mpr hε_lt).trans_le hx.1
  have hY_mem : ∀ s ∈ Icc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
      jumpFreeProcess p u (s : ℝ) ω ∈ Icc (x₀ - ε) (x₀ + ε) := fun s hs ↦
    jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
      ((WithTop.coe_le_coe.mpr hs.2).trans
        ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le
          (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω)))
  have hcY : Continuous (fun s : ℝ≥0 ↦ jumpFreeProcess p u (s : ℝ) ω) :=
    (continuous_jumpFreeProcess p u ω).comp NNReal.continuous_coe
  have hInt1 : IntegrableOn (fun s : ℝ≥0 ↦
      (p.σ ^ 2 * (jumpFreeProcess p u (s : ℝ) ω) ^ 2 / 2) *
          deriv (deriv φ) (jumpFreeProcess p u (s : ℝ) ω) +
        (p.a * jumpFreeProcess p u (s : ℝ) ω - p.c) *
          deriv φ (jumpFreeProcess p u (s : ℝ) ω))
      (Ioc 0 (preJumpExitTime p u x₀ ε h ω).untopA) nnvolume := by
    have hd1 : ContinuousOn (deriv φ) (Ioi 0) := (hφ2.deriv_of_isOpen isOpen_Ioi hord).continuousOn
    have hd2 : ContinuousOn (deriv (deriv φ)) (Ioi 0) :=
      ((hφ2.deriv_of_isOpen isOpen_Ioi hord).deriv_of_isOpen isOpen_Ioi
        (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn
    have hc_comb : ContinuousOn (fun s : ℝ≥0 ↦
        (p.σ ^ 2 * (jumpFreeProcess p u (s : ℝ) ω) ^ 2 / 2) *
            deriv (deriv φ) (jumpFreeProcess p u (s : ℝ) ω) +
          (p.a * jumpFreeProcess p u (s : ℝ) ω - p.c) *
            deriv φ (jumpFreeProcess p u (s : ℝ) ω))
        (Icc 0 (preJumpExitTime p u x₀ ε h ω).untopA) :=
      (((continuousOn_const.mul (hcY.continuousOn.pow 2)).div_const 2).mul
        (hd2.comp hcY.continuousOn fun s hs ↦ hK_sub (hY_mem s hs))).add
        (((continuousOn_const.mul hcY.continuousOn).sub continuousOn_const).mul
          (hd1.comp hcY.continuousOn fun s hs ↦ hK_sub (hY_mem s hs)))
    exact (hc_comb.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hInt2 : IntegrableOn (fun s : ℝ≥0 ↦
      p.lam * ∫ z in Ioi (0 : ℝ),
        (φ (jumpFreeProcess p u (s : ℝ) ω + z) -
          φ (jumpFreeProcess p u (s : ℝ) ω)) ∂p.jumpMeasure)
      (Ioc 0 (preJumpExitTime p u x₀ ε h ω).untopA) nnvolume := by
    have hφ₀_cont : Continuous (fun r : ℝ ↦ φ (max 0 r)) :=
      hφc.comp_continuous (continuous_const.max continuous_id) fun r ↦ le_max_left 0 r
    set Cφ := max 0 Mφ
    have hφ₀_bdd : ∀ r : ℝ, |φ (max 0 r)| ≤ Cφ := fun r ↦
      (hMφ (max 0 r) (le_max_left 0 r)).trans (le_max_right 0 Mφ)
    have hc_full : Continuous (fun s : ℝ≥0 ↦
        p.lam * ∫ z in Ioi (0 : ℝ),
          (φ (max 0 (jumpFreeProcess p u (s : ℝ) ω + z)) -
            φ (max 0 (jumpFreeProcess p u (s : ℝ) ω))) ∂p.jumpMeasure) := by
      refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ 2 * Cφ) ?_ ?_ ?_ ?_)
      · intro s
        exact ((hφ₀_cont.comp (continuous_const.add continuous_id)).sub continuous_const
          ).measurable.aestronglyMeasurable
      · intro s; filter_upwards with z; rw [Real.norm_eq_abs]
        calc |φ (max 0 _) - φ (max 0 _)|
            ≤ |φ (max 0 _)| + |φ (max 0 _)| := abs_sub _ _
          _ ≤ Cφ + Cφ := add_le_add (hφ₀_bdd _) (hφ₀_bdd _)
          _ = 2 * Cφ := by ring
      · exact integrableOn_const (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top)
      · filter_upwards with z
        exact (hφ₀_cont.comp (hcY.add continuous_const)).sub (hφ₀_cont.comp hcY)
    have hc_jump : ContinuousOn (fun s : ℝ≥0 ↦
        p.lam * ∫ z in Ioi (0 : ℝ),
          (φ (jumpFreeProcess p u (s : ℝ) ω + z) -
            φ (jumpFreeProcess p u (s : ℝ) ω)) ∂p.jumpMeasure)
        (Icc 0 (preJumpExitTime p u x₀ ε h ω).untopA) := by
      refine hc_full.continuousOn.congr fun s hs ↦ ?_
      have hy_pos : 0 < jumpFreeProcess p u (s : ℝ) ω := hK_sub (hY_mem s hs)
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [max_eq_right (add_nonneg hy_pos.le (mem_Ioi.mp hz).le), max_eq_right hy_pos.le]
    exact (hc_jump.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← integral_add hInt1 hInt2]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (ideOperator_def p φ _).symm

/-- Integrability of `φ(stoppedCapitalAtRuin p u (preJumpExitTime p u x₀ ε h) ·)` under
`p.sampleMeasure` for any admissible test function `φ`. -/
theorem integrable_stopped_jumpDiffusion (p : ModelParams) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) {x₀ ε u : ℝ} (hε_lt : ε < x₀)
    (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    Integrable (fun ω ↦ φ (stoppedCapitalAtRuin p u (preJumpExitTime p u x₀ ε h) ω))
      p.sampleMeasure := by
  obtain ⟨hY_int, _, _⟩ := integral_stopped_jumpFree_contDiffOn p hφ hε_lt hu h
  obtain ⟨hJ_int, _, _⟩ := integral_jump_fubini p hφ hε_lt hu h
  exact (hY_int.add hJ_int).congr (stopped_jumpDiffusion_split_ae p φ hε_lt hu h).symm

/-- Integrability of the localized generator integral
`ω ↦ ∫ s in Ioc 0 (preJumpExitTime p u x₀ ε h ω).untopA, ideOperator p φ (jumpFreeProcess p u s ω)`
under `p.sampleMeasure` for any admissible test function `φ`. -/
theorem integrable_ideOperator_jumpFree (p : ModelParams) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) {x₀ ε u : ℝ} (hε_lt : ε < x₀)
    (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
      ideOperator p φ (jumpFreeProcess p u (s : ℝ) ω) ∂nnvolume) p.sampleMeasure := by
  obtain ⟨_, hDrift_int, _⟩ := integral_stopped_jumpFree_contDiffOn p hφ hε_lt hu h
  obtain ⟨_, hJump_int, _⟩ := integral_jump_fubini p hφ hε_lt hu h
  refine (hDrift_int.add hJump_int).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [isTestFunction_def] at hφ
  rcases hφ with ⟨hφ2, hφc, Mφ, hMφ⟩
  have hord : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hK_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ Ioi (0 : ℝ) := fun _ hx ↦
    (sub_pos.mpr hε_lt).trans_le hx.1
  have hY_mem : ∀ s ∈ Icc (0 : ℝ≥0) (preJumpExitTime p u x₀ ε h ω).untopA,
      jumpFreeProcess p u (s : ℝ) ω ∈ Icc (x₀ - ε) (x₀ + ε) := fun s hs ↦
    jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
      ((WithTop.coe_le_coe.mpr hs.2).trans
        ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le
          (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω)))
  have hcY : Continuous (fun s : ℝ≥0 ↦ jumpFreeProcess p u (s : ℝ) ω) :=
    (continuous_jumpFreeProcess p u ω).comp NNReal.continuous_coe
  have hInt1 : IntegrableOn (fun s : ℝ≥0 ↦
      (p.σ ^ 2 * (jumpFreeProcess p u (s : ℝ) ω) ^ 2 / 2) *
          deriv (deriv φ) (jumpFreeProcess p u (s : ℝ) ω) +
        (p.a * jumpFreeProcess p u (s : ℝ) ω - p.c) *
          deriv φ (jumpFreeProcess p u (s : ℝ) ω))
      (Ioc 0 (preJumpExitTime p u x₀ ε h ω).untopA) nnvolume := by
    have hd1 : ContinuousOn (deriv φ) (Ioi 0) := (hφ2.deriv_of_isOpen isOpen_Ioi hord).continuousOn
    have hd2 : ContinuousOn (deriv (deriv φ)) (Ioi 0) :=
      ((hφ2.deriv_of_isOpen isOpen_Ioi hord).deriv_of_isOpen isOpen_Ioi
        (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn
    have hc_comb : ContinuousOn (fun s : ℝ≥0 ↦
        (p.σ ^ 2 * (jumpFreeProcess p u (s : ℝ) ω) ^ 2 / 2) *
            deriv (deriv φ) (jumpFreeProcess p u (s : ℝ) ω) +
          (p.a * jumpFreeProcess p u (s : ℝ) ω - p.c) *
            deriv φ (jumpFreeProcess p u (s : ℝ) ω))
        (Icc 0 (preJumpExitTime p u x₀ ε h ω).untopA) :=
      (((continuousOn_const.mul (hcY.continuousOn.pow 2)).div_const 2).mul
        (hd2.comp hcY.continuousOn fun s hs ↦ hK_sub (hY_mem s hs))).add
        (((continuousOn_const.mul hcY.continuousOn).sub continuousOn_const).mul
          (hd1.comp hcY.continuousOn fun s hs ↦ hK_sub (hY_mem s hs)))
    exact (hc_comb.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hInt2 : IntegrableOn (fun s : ℝ≥0 ↦
      p.lam * ∫ z in Ioi (0 : ℝ),
        (φ (jumpFreeProcess p u (s : ℝ) ω + z) -
          φ (jumpFreeProcess p u (s : ℝ) ω)) ∂p.jumpMeasure)
      (Ioc 0 (preJumpExitTime p u x₀ ε h ω).untopA) nnvolume := by
    have hφ₀_cont : Continuous (fun r : ℝ ↦ φ (max 0 r)) :=
      hφc.comp_continuous (continuous_const.max continuous_id) fun r ↦ le_max_left 0 r
    set Cφ := max 0 Mφ
    have hφ₀_bdd : ∀ r : ℝ, |φ (max 0 r)| ≤ Cφ := fun r ↦
      (hMφ (max 0 r) (le_max_left 0 r)).trans (le_max_right 0 Mφ)
    have hc_full : Continuous (fun s : ℝ≥0 ↦
        p.lam * ∫ z in Ioi (0 : ℝ),
          (φ (max 0 (jumpFreeProcess p u (s : ℝ) ω + z)) -
            φ (max 0 (jumpFreeProcess p u (s : ℝ) ω))) ∂p.jumpMeasure) := by
      refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ 2 * Cφ) ?_ ?_ ?_ ?_)
      · intro s
        exact ((hφ₀_cont.comp (continuous_const.add continuous_id)).sub continuous_const
          ).measurable.aestronglyMeasurable
      · intro s; filter_upwards with z; rw [Real.norm_eq_abs]
        calc |φ (max 0 _) - φ (max 0 _)|
            ≤ |φ (max 0 _)| + |φ (max 0 _)| := abs_sub _ _
          _ ≤ Cφ + Cφ := add_le_add (hφ₀_bdd _) (hφ₀_bdd _)
          _ = 2 * Cφ := by ring
      · exact integrableOn_const (hs := measure_ne_top p.jumpMeasure _) (hC := ENNReal.coe_ne_top)
      · filter_upwards with z
        exact (hφ₀_cont.comp (hcY.add continuous_const)).sub (hφ₀_cont.comp hcY)
    have hc_jump : ContinuousOn (fun s : ℝ≥0 ↦
        p.lam * ∫ z in Ioi (0 : ℝ),
          (φ (jumpFreeProcess p u (s : ℝ) ω + z) -
            φ (jumpFreeProcess p u (s : ℝ) ω)) ∂p.jumpMeasure)
        (Icc 0 (preJumpExitTime p u x₀ ε h ω).untopA) := by
      refine hc_full.continuousOn.congr fun s hs ↦ ?_
      have hy_pos : 0 < jumpFreeProcess p u (s : ℝ) ω := hK_sub (hY_mem s hs)
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [max_eq_right (add_nonneg hy_pos.le (mem_Ioi.mp hz).le), max_eq_right hy_pos.le]
    exact (hc_jump.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← integral_add hInt1 hInt2]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (ideOperator_def p φ _).symm

end Papers.arxiv_2604_02518
