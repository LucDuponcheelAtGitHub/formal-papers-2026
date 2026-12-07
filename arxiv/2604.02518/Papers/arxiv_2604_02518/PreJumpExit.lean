module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2604_02518.MarkovShift

import PaperLib.Probability.BrownianMotion.ParabolicSurvival.GrowthTubes
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2604_02518.Boundary
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Pre-Jump Corridor Exit Stopping Times and Jump-Free Itô Representations

This module constructs the pre-first-jump corridor exit stopping time `preJumpExitTime` for the
Cramér–Lundberg risk process with investments, proves its ruin-avoidance and corridor-confinement
properties, proves a uniform strictly positive lower bound on the expected localized exit time over
compact interior sub-intervals, and establishes that `gbmFactor` and `jumpFreeProcess` are
canonical continuous Brownian Itô processes (`ProbabilityTheory.IsItoProcess`).

## Main declarations

* `Papers.«arxiv-2604.02518».exitTimeJumpFree`, `exitTimeJumpFree_def`,
  `isStoppingTime_exitTimeJumpFree`, `jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree`: first exit
  time of `jumpFreeProcess` from `(x₀ - ε, x₀ + ε)` and pathwise corridor confinement.
* `Papers.«arxiv-2604.02518».preJumpExitTime`, `preJumpExitTime_def`,
  `isStoppingTime_preJumpExitTime`, `preJumpExitTime_ne_top`, `preJumpExitTime_lt_ruinTime_ae`:
  localized pre-first-jump stopping time `θ = τ_exit(Y^u) ∧ T₁ ∧ h` and its ruin-avoidance and
  corridor-confinement properties.
* `Papers.«arxiv-2604.02518».exists_pos_lower_bound_integral_preJumpExitTime`:
  uniform positive lower bound on `E[(preJumpExitTime p u x₀ ε h).untopA]` for
  `u ∈ [x₀ - ε / 2, x₀ + ε / 2]`.
* `Papers.«arxiv-2604.02518».setIntegral_nnvolume_Ioc_eq_intervalIntegral`,
  `isItoProcess_gbmFactor`, `isItoProcess_jumpFreeProcess`:
  `IsItoProcess` representations of the geometric Brownian factor and the jump-free diffusion.

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:existence}`):
  pre-jump corridor exit stopping times, jump-free diffusion Itô representation, and uniform
  strictly positive lower bound on expected localized exit time used in Theorems 2 and 3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

/-! ### 1. Pre-jump corridor exit stopping times and pathwise confinement -/

/-- First exit time of the continuous jump-free diffusion `jumpFreeProcess p u` from the open
corridor `(x₀ - ε, x₀ + ε)`, valued in `WithTop ℝ≥0` (`⊤` if it never exits). -/
def exitTimeJumpFree (p : ModelParams) (u x₀ ε : ℝ) (ω : SampleSpace) : WithTop ℝ≥0 :=
  sInf {τ : WithTop ℝ≥0 | ∃ t : ℝ≥0, τ = (t : WithTop ℝ≥0) ∧
    (jumpFreeProcess p u (t : ℝ) ω ≤ x₀ - ε ∨ x₀ + ε ≤ jumpFreeProcess p u (t : ℝ) ω)}

/-- Definitional unfolding of `exitTimeJumpFree`. -/
theorem exitTimeJumpFree_def (p : ModelParams) (u x₀ ε : ℝ) (ω : SampleSpace) :
    exitTimeJumpFree p u x₀ ε ω =
      sInf {τ : WithTop ℝ≥0 | ∃ t : ℝ≥0, τ = (t : WithTop ℝ≥0) ∧
        (jumpFreeProcess p u (t : ℝ) ω ≤ x₀ - ε ∨ x₀ + ε ≤ jumpFreeProcess p u (t : ℝ) ω)} := by
  rw [exitTimeJumpFree]

/-- Localized pre-first-jump stopping time `θ = τ_exit(Y^u) ∧ T₁ ∧ h`, stopping at whichever comes
first among exit of `jumpFreeProcess p u` from `(x₀ - ε, x₀ + ε)`, the first jump arrival
`(arrivalTime ω 0).toNNReal`, or the deterministic horizon `h`. -/
def preJumpExitTime (p : ModelParams) (u x₀ ε : ℝ) (h : ℝ≥0) (ω : SampleSpace) : WithTop ℝ≥0 :=
  min (min (exitTimeJumpFree p u x₀ ε ω) ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0))
    (h : WithTop ℝ≥0)

/-- Definitional unfolding of `preJumpExitTime`. -/
theorem preJumpExitTime_def (p : ModelParams) (u x₀ ε : ℝ) (h : ℝ≥0) (ω : SampleSpace) :
    preJumpExitTime p u x₀ ε h ω =
      min (min (exitTimeJumpFree p u x₀ ε ω) ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0))
        (h : WithTop ℝ≥0) := by
  rw [preJumpExitTime]

private lemma exitTimeJumpFree_eq_hittingAfter (p : ModelParams) (u x₀ ε : ℝ) :
    exitTimeJumpFree p u x₀ ε =
      hittingAfter (fun (t : ℝ≥0) ω ↦ jumpFreeProcess p u (t : ℝ) ω)
        (Ioo (x₀ - ε) (x₀ + ε))ᶜ 0 := by
  classical
  ext ω
  have hdef := congrFun
    (hittingAfter_def (fun (t : ℝ≥0) ω' ↦ jumpFreeProcess p u (t : ℝ) ω')
      (Ioo (x₀ - ε) (x₀ + ε))ᶜ 0) ω
  rw [exitTimeJumpFree_def, hdef]
  have hmem : ∀ t : ℝ≥0, jumpFreeProcess p u (t : ℝ) ω ∈ (Ioo (x₀ - ε) (x₀ + ε))ᶜ ↔
      jumpFreeProcess p u (t : ℝ) ω ≤ x₀ - ε ∨ x₀ + ε ≤ jumpFreeProcess p u (t : ℝ) ω := by
    intro t
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]
  split_ifs with hex
  · rcases hex with ⟨t₀, -, ht₀⟩
    let S : Set ℝ≥0 := {t : ℝ≥0 | jumpFreeProcess p u (t : ℝ) ω ∈ (Ioo (x₀ - ε) (x₀ + ε))ᶜ}
    have hS_ne : S.Nonempty := ⟨t₀, ht₀⟩
    have h1 : ({i : ℝ≥0 | 0 ≤ i ∧ jumpFreeProcess p u (i : ℝ) ω ∈ (Ioo (x₀ - ε) (x₀ + ε))ᶜ}) =
        S := by ext i; simp [S]
    rw [h1]
    apply le_antisymm
    · set T_set : Set (WithTop ℝ≥0) := {τ : WithTop ℝ≥0 | ∃ t : ℝ≥0, τ = (t : WithTop ℝ≥0) ∧
        (jumpFreeProcess p u (t : ℝ) ω ≤ x₀ - ε ∨ x₀ + ε ≤ jumpFreeProcess p u (t : ℝ) ω)}
      have hne_top : sInf T_set ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨t₀, rfl, (hmem t₀).mp ht₀⟩)
      rw [← coe_untopA_eq hne_top, WithTop.coe_le_coe]
      by_contra hlt; push Not at hlt
      obtain ⟨t, htS, htu⟩ := exists_lt_of_csInf_lt hS_ne hlt
      have hle : sInf T_set ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, rfl, (hmem t).mp htS⟩
      rw [← coe_untopA_eq hne_top, WithTop.coe_le_coe] at hle
      exact not_lt_of_ge hle htu
    · refine le_sInf ?_
      rintro τ ⟨t, rfl, ht⟩
      exact WithTop.coe_le_coe.mpr (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ((hmem t).mpr ht))
  · rw [sInf_eq_top]
    rintro τ ⟨t, rfl, ht⟩
    exact absurd ⟨t, bot_le, (hmem t).mpr ht⟩ hex

private lemma adapted_jumpFreeProcess (p : ModelParams) (u : ℝ) :
    Adapted riskFiltration (fun (t : ℝ≥0) ω ↦ jumpFreeProcess p u (t : ℝ) ω) := by
  intro t
  have heq : (fun ω : SampleSpace ↦ jumpFreeProcess p u (t : ℝ) ω) =
      fun ω ↦ gbmFactor p (t : ℝ) ω * (u - p.c * (∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹)) :=
    funext fun ω ↦ jumpFreeProcess_def p u (t : ℝ) ω
  change Measurable[riskFiltration t] (fun ω ↦ jumpFreeProcess p u (t : ℝ) ω)
  rw [heq]
  exact (measurable_gbmFactor_comp_riskFiltration p measurable_const (fun _ ↦ le_rfl)).mul
    (measurable_const.sub (measurable_const.mul
      (measurable_integral_inv_gbmFactor_comp_riskFiltration p measurable_const (fun _ ↦ le_rfl))))

/-- `exitTimeJumpFree p u x₀ ε` is a `riskFiltration`-stopping time. -/
theorem isStoppingTime_exitTimeJumpFree (p : ModelParams) (u x₀ ε : ℝ) :
    IsStoppingTime riskFiltration (exitTimeJumpFree p u x₀ ε) := by
  rw [exitTimeJumpFree_eq_hittingAfter]
  exact (adapted_jumpFreeProcess p u).isStoppingTime_hittingAfter_compl_of_isOpen
    (fun ω ↦ (continuous_jumpFreeProcess p u ω).comp NNReal.continuous_coe) isOpen_Ioo 0

private lemma isStoppingTime_firstArrival :
    IsStoppingTime riskFiltration
      (fun ω : SampleSpace ↦ ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0)) := by
  intro t
  have heq : {ω : SampleSpace | ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      {ω : SampleSpace | arrivalTime ω 0 ≤ (t : ℝ)} := by
    ext ω
    change ((arrivalTime ω 0).toNNReal : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔
      arrivalTime ω 0 ≤ (t : ℝ)
    rw [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
  rw [heq]
  exact measurableSet_arrivalTime_le_riskFiltration le_rfl 0

/-- `preJumpExitTime p u x₀ ε h` is a `riskFiltration`-stopping time. -/
theorem isStoppingTime_preJumpExitTime (p : ModelParams) (u x₀ ε : ℝ) (h : ℝ≥0) :
    IsStoppingTime riskFiltration (preJumpExitTime p u x₀ ε h) :=
  ((isStoppingTime_exitTimeJumpFree p u x₀ ε).min isStoppingTime_firstArrival).min
    (isStoppingTime_const riskFiltration h)

/-- `preJumpExitTime` is bounded above by the deterministic horizon `h` and is therefore never
`⊤`. -/
theorem preJumpExitTime_ne_top (p : ModelParams) (u x₀ ε : ℝ) (h : ℝ≥0) (ω : SampleSpace) :
    preJumpExitTime p u x₀ ε h ω ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := (h : WithTop ℝ≥0)) WithTop.coe_ne_top ?_
  rw [preJumpExitTime_def]
  exact min_le_right _ _

/-- `preJumpExitTime` is bounded above by `exitTimeJumpFree`. -/
theorem preJumpExitTime_le_exitTimeJumpFree (p : ModelParams) (u x₀ ε : ℝ) (h : ℝ≥0)
    (ω : SampleSpace) :
    preJumpExitTime p u x₀ ε h ω ≤ exitTimeJumpFree p u x₀ ε ω := by
  rw [preJumpExitTime_def]
  exact (min_le_left _ _).trans (min_le_left _ _)

/-- For `u ∈ (x₀ - ε, x₀ + ε)` and `(s : WithTop ℝ≥0) ≤ exitTimeJumpFree p u x₀ ε ω`, the
continuous jump-free diffusion stays inside the closed corridor `[x₀ - ε, x₀ + ε]`. -/
theorem jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree (p : ModelParams) {u x₀ ε : ℝ}
    (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) {ω : SampleSpace} {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ exitTimeJumpFree p u x₀ ε ω) :
    jumpFreeProcess p u (s : ℝ) ω ∈ Icc (x₀ - ε) (x₀ + ε) := by
  have hs_mem : ∀ r : ℝ≥0, r < s → jumpFreeProcess p u (r : ℝ) ω ∈ Ioo (x₀ - ε) (x₀ + ε) := by
    intro r hrs
    by_contra hnot
    have hexit_le : exitTimeJumpFree p u x₀ ε ω ≤ (r : WithTop ℝ≥0) := by
      rw [exitTimeJumpFree_eq_hittingAfter]
      exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ r) hnot
    exact not_lt_of_ge (hs.trans hexit_le) (WithTop.coe_lt_coe.mpr hrs)
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with hs0 | hs_pos
  · rw [← hs0]; simp [jumpFreeProcess_zero, hu.1.le, hu.2.le]
  · let seq : ℕ → ℝ≥0 := fun n ↦ ⟨(s : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)),
      mul_nonneg s.coe_nonneg (by positivity)⟩
    have hseq_lt : ∀ n : ℕ, seq n < s := fun n ↦ by
      rw [← NNReal.coe_lt_coe]
      have hs_r : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs_pos
      have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      exact mul_lt_of_lt_one_right hs_r hlt1
    have hseq_tend : Tendsto seq atTop (𝓝 s) := by
      rw [← NNReal.tendsto_coe]
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      have h2 := tendsto_const_nhds (x := (s : ℝ)).mul h1
      rw [mul_one] at h2
      refine h2.congr fun n ↦ ?_
      change (s : ℝ) * (1 - 1 / ((n : ℝ) + 1)) = (s : ℝ) * ((n : ℝ) / ((n : ℝ) + 1))
      congr 1
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hlim : Tendsto (fun n ↦ jumpFreeProcess p u (seq n : ℝ) ω) atTop
        (𝓝 (jumpFreeProcess p u (s : ℝ) ω)) :=
      (((continuous_jumpFreeProcess p u ω).comp NNReal.continuous_coe).tendsto s).comp hseq_tend
    exact ⟨ge_of_tendsto' hlim fun n ↦ (hs_mem (seq n) (hseq_lt n)).1.le,
      le_of_tendsto' hlim fun n ↦ (hs_mem (seq n) (hseq_lt n)).2.le⟩

/-- When `ε < x₀` and `u ∈ (x₀ - ε, x₀ + ε)`, almost surely under `p.sampleMeasure` the
stopping time `preJumpExitTime p u x₀ ε h` occurs strictly before ruin, the stopped capital at ruin
remains at least `x₀ - ε`, and `jumpFreeProcess p u` stays in `[x₀ - ε, x₀ + ε]` up to `θ`. -/
theorem preJumpExitTime_lt_ruinTime_ae (p : ModelParams) {u x₀ ε : ℝ}
    (hε_lt : ε < x₀) (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    ∀ᵐ ω ∂p.sampleMeasure,
      preJumpExitTime p u x₀ ε h ω < ruinTime p u ω ∧
      x₀ - ε ≤ stoppedCapitalAtRuin p u (preJumpExitTime p u x₀ ε h) ω ∧
      ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ preJumpExitTime p u x₀ ε h ω →
        jumpFreeProcess p u (s : ℝ) ω ∈ Icc (x₀ - ε) (x₀ + ε) := by
  filter_upwards [ae_forall_jumpSize_nonneg p] with ω hjump
  set θ := preJumpExitTime p u x₀ ε h ω
  have hθ_ne : θ ≠ ⊤ := preJumpExitTime_ne_top p u x₀ ε h ω
  set θ₀ : ℝ≥0 := θ.untopA
  have hθ_eq : (θ₀ : WithTop ℝ≥0) = θ := coe_untopA_eq hθ_ne
  have hθ_exit : θ ≤ exitTimeJumpFree p u x₀ ε ω := by
    dsimp [θ]; rw [preJumpExitTime_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hcorridor : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ θ →
      jumpFreeProcess p u (s : ℝ) ω ∈ Icc (x₀ - ε) (x₀ + ε) := fun s hs ↦
    jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu (hs.trans hθ_exit)
  have hYθ_ge : x₀ - ε ≤ jumpFreeProcess p u (θ₀ : ℝ) ω :=
    (hcorridor θ₀ (hθ_eq ▸ le_rfl)).1
  have hpos_at_θ : 0 < jumpFreeProcess p u (θ₀ : ℝ) ω :=
    (sub_pos.mpr hε_lt).trans_le hYθ_ge
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const ((continuous_jumpFreeProcess p u ω).comp NNReal.continuous_coe))
    θ₀ hpos_at_θ
  set δ₀ : ℝ≥0 := ⟨δ / 2, (half_pos hδ_pos).le⟩
  have hδ₀_pos : 0 < δ₀ := by rw [← NNReal.coe_pos]; exact half_pos hδ_pos
  have hlt_ruin : θ < ruinTime p u ω := by
    have hlt_step : θ < ((θ₀ + δ₀ : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← hθ_eq, WithTop.coe_lt_coe]
      exact lt_add_of_pos_right θ₀ hδ₀_pos
    refine hlt_step.trans_le ?_
    rw [ruinTime_def]
    refine le_sInf ?_
    rintro τ ⟨t, rfl, ht⟩
    rw [WithTop.coe_le_coe]
    by_contra hlt
    push Not at hlt
    have hpos_t : 0 < jumpFreeProcess p u (t : ℝ) ω := by
      rcases le_or_gt t θ₀ with htθ | htθ
      · exact (sub_pos.mpr hε_lt).trans_le (hcorridor t (hθ_eq ▸ WithTop.coe_le_coe.mpr htθ)).1
      · refine hδ_ball ?_
        rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr htθ))]
        have hlt_real : (t : ℝ) < (θ₀ : ℝ) + δ / 2 := NNReal.coe_lt_coe.mpr hlt
        linarith
    exact not_lt_of_ge ht (hpos_t.trans_le (jumpFreeProcess_le_capitalProcess p u (t : ℝ) ω hjump))
  refine ⟨hlt_ruin, ?_, hcorridor⟩
  rw [stoppedCapitalAtRuin_def, min_eq_left hlt_ruin.le]
  exact hYθ_ge.trans (jumpFreeProcess_le_capitalProcess p u (θ₀ : ℝ) ω hjump)

/-! ### 2. Continuous Brownian Itô process representations -/

private lemma isItoProcess_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hlin : ContDiff ℝ 2 (fun x : ℝ ↦ c * x) := contDiff_const.mul contDiff_id
  have hcomp := hX.comp_contDiff hlin
  have hd1 : deriv (fun x : ℝ ↦ c * x) = fun _ : ℝ ↦ c := by
    ext x; simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ c * x)) = fun _ : ℝ ↦ 0 := by
    rw [hd1]; ext x; simp
  have hμ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * μ t ω +
        (1 / 2) * deriv (deriv (fun x : ℝ ↦ c * x)) (X t ω) * (σ t ω) ^ 2) =
      fun t ω ↦ c * μ t ω := by
    ext t ω; rw [hd2, hd1]; ring
  have hσ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * σ t ω) =
      fun t ω ↦ c * σ t ω := by
    ext t ω; rw [hd1]
  rwa [hμ_eq, hσ_eq] at hcomp

private lemma isItoProcess_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ (X t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * μ t ω + (σ t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * σ t ω) := by
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hcomp := hX.comp_contDiff hF
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hd1]; ext x; simp
  have hμ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ x ^ 2) (X t ω) * μ t ω +
        (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (X t ω) * (σ t ω) ^ 2) =
      fun t ω ↦ 2 * X t ω * μ t ω + (σ t ω) ^ 2 := by
    ext t ω; rw [hd2, hd1]; ring
  have hσ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ x ^ 2) (X t ω) * σ t ω) =
      fun t ω ↦ 2 * X t ω * σ t ω := by
    ext t ω; rw [hd1]
  rwa [hμ_eq, hσ_eq] at hcomp

private lemma isItoProcess_congr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ X' μ' σ' : ℝ≥0 → Ω → ℝ} (h : IsItoProcess ℱ W P X μ σ)
    (hX : ∀ t ω, X t ω = X' t ω) (hμ : ∀ t ω, μ t ω = μ' t ω) (hσ : ∀ t ω, σ t ω = σ' t ω) :
    IsItoProcess ℱ W P X' μ' σ' := by
  have eX : X = X' := funext fun t ↦ funext (hX t)
  have eμ : μ = μ' := funext fun t ↦ funext (hμ t)
  have eσ : σ = σ' := funext fun t ↦ funext (hσ t)
  rwa [← eX, ← eμ, ← eσ]

private lemma isItoProcess_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hpol := isItoProcess_const_mul
    (((isItoProcess_sq (h₁.add h₂)).add (isItoProcess_const_mul (isItoProcess_sq h₁) (-1))).add
      (isItoProcess_const_mul (isItoProcess_sq h₂) (-1))) (1 / 2)
  refine isItoProcess_congr hpol (fun t ω ↦ ?_) (fun t ω ↦ ?_) (fun t ω ↦ ?_) <;>
    (simp only [Pi.add_apply]; ring)

private lemma isItoProcess_finiteVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (u₀ : ℝ) {μ : ℝ≥0 → Ω → ℝ} (hμ_pred : IsStronglyPredictable ℱ μ)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    IsItoProcess ℱ W P (fun t ω ↦ u₀ + ∫ s in Ioc 0 t, μ s ω ∂nnvolume) μ 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX_pred : IsStronglyPredictable ℱ (fun t ω ↦ u₀ + ∫ s in Ioc 0 t, μ s ω ∂nnvolume) :=
    stronglyMeasurable_const.add (isStronglyPredictable_integral_Ioc hμ_pred)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ u₀ + ∫ s in Ioc 0 t, μ s ω ∂nnvolume) := by
    filter_upwards [hμ_int] with ω hi
    exact continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)
  refine ⟨hW, hc, hX_pred, hX_cont, hμ_pred, hμ_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp [h0 t]

/-- Set integral over `Ioc (0 : ℝ≥0) t` with respect to `nnvolume` equals the `ℝ`-interval integral
from `0` to `(t : ℝ)`. -/
theorem setIntegral_nnvolume_Ioc_eq_intervalIntegral {f : ℝ → ℝ} (t : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ≥0) t, f (s : ℝ) ∂nnvolume) = ∫ x in (0 : ℝ)..(t : ℝ), f x := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ≥0) t := by
    ext s; simp
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  have hmap : (nnvolume.restrict (Ioc (0 : ℝ≥0) t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap, hemb.integral_map]

/-- `gbmFactor` is a continuous Brownian Itô process on `(riskFiltration, brownianDriver,
p.sampleMeasure)` with drift `a * gbmFactor` and diffusion `σ * gbmFactor`. -/
theorem isItoProcess_gbmFactor (p : ModelParams) :
    IsItoProcess riskFiltration (fun t ω ↦ brownianDriver ω t) p.sampleMeasure
      (fun t ω ↦ gbmFactor p (t : ℝ) ω)
      (fun t ω ↦ p.a * gbmFactor p (t : ℝ) ω)
      (fun t ω ↦ p.σ * gbmFactor p (t : ℝ) ω) := by
  have hW := isFilteredPreBrownianReal_brownianDriver_riskFiltration p
  have hcW : ∀ᵐ ω ∂p.sampleMeasure, Continuous (fun t ↦ brownianDriver ω t) :=
    .of_forall continuous_brownianDriver
  have hW_pred : IsStronglyPredictable riskFiltration (fun t ω ↦ brownianDriver ω t) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ (measurable_brownianDriver_riskFiltration le_rfl).stronglyMeasurable)
      continuous_brownianDriver
  have hconst_pred : IsStronglyPredictable riskFiltration
      (fun (_ : ℝ≥0) (_ : SampleSpace) ↦ p.a - p.σ ^ 2 / 2) := stronglyMeasurable_const
  have h_lin := isItoProcess_finiteVar hW hcW 0 hconst_pred
    (.of_forall fun _ _ ↦ integrableOn_const (hs := by simp) (hC := ENNReal.coe_ne_top))
  have h_bm := isItoProcess_const_mul (IsItoProcess.of_brownian hW hcW hW_pred) p.σ
  have hcomp := (h_lin.add h_bm).comp_contDiff Real.contDiff_exp
  have hZ_eq : ∀ t ω, (0 + ∫ _s in Ioc (0 : ℝ≥0) t, (p.a - p.σ ^ 2 / 2) ∂nnvolume) +
      p.σ * brownianDriver ω t = (p.a - p.σ ^ 2 / 2) * (t : ℝ) + p.σ * brownianDriver ω t := by
    intro t ω
    rw [zero_add, setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, smul_eq_mul, mul_comm (t : ℝ)]
  have hexp_eq : ∀ t : ℝ≥0, ∀ ω,
      Real.exp ((p.a - p.σ ^ 2 / 2) * (t : ℝ) + p.σ * brownianDriver ω t) =
        gbmFactor p (t : ℝ) ω := by
    intro t ω; rw [gbmFactor_def, Real.toNNReal_coe]
  refine isItoProcess_congr hcomp (fun t ω ↦ ?_) (fun t ω ↦ ?_) (fun t ω ↦ ?_)
  · simp only [Pi.add_apply]; rw [hZ_eq t ω, hexp_eq t ω]
  · rw [Real.deriv_exp, Real.deriv_exp]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.one_apply]
    rw [hZ_eq t ω, hexp_eq t ω]; ring
  · rw [Real.deriv_exp]
    simp only [Pi.add_apply, Pi.zero_apply, Pi.one_apply]
    rw [hZ_eq t ω, hexp_eq t ω]; ring

/-- `jumpFreeProcess p u` is a continuous Brownian Itô process on `(riskFiltration,
brownianDriver, p.sampleMeasure)` with drift `a * jumpFreeProcess p u - c` and diffusion
`σ * jumpFreeProcess p u`. -/
theorem isItoProcess_jumpFreeProcess (p : ModelParams) (u : ℝ) :
    IsItoProcess riskFiltration (fun t ω ↦ brownianDriver ω t) p.sampleMeasure
      (fun t ω ↦ jumpFreeProcess p u (t : ℝ) ω)
      (fun t ω ↦ p.a * jumpFreeProcess p u (t : ℝ) ω - p.c)
      (fun t ω ↦ p.σ * jumpFreeProcess p u (t : ℝ) ω) := by
  have hE := isItoProcess_gbmFactor p
  have hinv_pred : IsStronglyPredictable riskFiltration
      (fun (t : ℝ≥0) ω ↦ -p.c * (gbmFactor p (t : ℝ) ω)⁻¹) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ (measurable_const.mul
        (measurable_gbmFactor_comp_riskFiltration p measurable_const (fun _ ↦ le_rfl)).inv
        ).stronglyMeasurable)
      (fun ω ↦ continuous_const.mul
        (((continuous_gbmFactor p ω).comp NNReal.continuous_coe).inv₀
          fun s ↦ (gbmFactor_pos p (s : ℝ) ω).ne'))
  have hinv_int : ∀ᵐ ω ∂p.sampleMeasure, ∀ T : ℝ≥0,
      IntegrableOn (fun s : ℝ≥0 ↦ -p.c * (gbmFactor p (s : ℝ) ω)⁻¹) (Ioc 0 T) nnvolume := by
    refine .of_forall fun ω T ↦ ?_
    have hc : Continuous (fun s : ℝ≥0 ↦ -p.c * (gbmFactor p (s : ℝ) ω)⁻¹) :=
      continuous_const.mul
        (((continuous_gbmFactor p ω).comp NNReal.continuous_coe).inv₀
          fun s ↦ (gbmFactor_pos p (s : ℝ) ω).ne')
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hFV := isItoProcess_finiteVar hE.isFilteredPreBrownian hE.ae_continuous_W u
    hinv_pred hinv_int
  have hprod := isItoProcess_mul hE hFV
  have hFV_eq : ∀ (t : ℝ≥0) ω,
      u + (∫ s in Ioc (0 : ℝ≥0) t, (-p.c * (gbmFactor p (s : ℝ) ω)⁻¹) ∂nnvolume) =
        u - p.c * (∫ x in (0 : ℝ)..(t : ℝ), (gbmFactor p x ω)⁻¹) := by
    intro t ω
    rw [integral_const_mul,
      setIntegral_nnvolume_Ioc_eq_intervalIntegral (f := fun x ↦ (gbmFactor p x ω)⁻¹) t]
    ring
  refine isItoProcess_congr hprod (fun t ω ↦ ?_) (fun t ω ↦ ?_) (fun t ω ↦ ?_)
  · rw [hFV_eq t ω, jumpFreeProcess_def]
  · simp only [Pi.zero_apply, mul_zero, add_zero, hFV_eq t ω]
    have hpos := (gbmFactor_pos p (t : ℝ) ω).ne'
    rw [jumpFreeProcess_def]
    field_simp [hpos]; ring
  · simp only [Pi.zero_apply, mul_zero, zero_add, hFV_eq t ω, jumpFreeProcess_def]
    ring

/-! ### 3. Uniform positive lower bound on expected localized exit time -/

private lemma exitTimeJumpFree_ge_of_small_brownian (p : ModelParams) {x₀ ε u : ℝ}
    (hε : 0 < ε) (hε_lt : ε < x₀) (hu : u ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2))
    {δ : ℝ≥0} {η r : ℝ} (hr_pos : 0 < r)
    (hδ_drift : |p.a - p.σ ^ 2 / 2| * (δ : ℝ) + p.σ * η ≤ r)
    (hr_bound : (x₀ + ε / 2) * (Real.exp r - 1) + p.c * (δ : ℝ) * Real.exp (2 * r) < ε / 2)
    {ω : SampleSpace} (hW : ∀ s ∈ Icc (0 : ℝ≥0) δ, |brownianDriver ω s| < η) :
    (δ : WithTop ℝ≥0) ≤ exitTimeJumpFree p u x₀ ε ω := by
  have hu_pos : 0 < u := by linarith [hu.1]
  have hgbm_bounds : ∀ s ∈ Icc (0 : ℝ≥0) δ,
      Real.exp (-r) ≤ gbmFactor p (s : ℝ) ω ∧ gbmFactor p (s : ℝ) ω ≤ Real.exp r := by
    intro s hs
    rw [gbmFactor_def, Real.toNNReal_coe]
    have habs : |(p.a - p.σ ^ 2 / 2) * (s : ℝ) + p.σ * brownianDriver ω s| ≤ r := by
      calc |(p.a - p.σ ^ 2 / 2) * (s : ℝ) + p.σ * brownianDriver ω s|
          ≤ |(p.a - p.σ ^ 2 / 2) * (s : ℝ)| + |p.σ * brownianDriver ω s| := abs_add_le _ _
        _ = |p.a - p.σ ^ 2 / 2| * (s : ℝ) + p.σ * |brownianDriver ω s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg s.coe_nonneg, abs_of_pos p.σ_pos]
        _ ≤ |p.a - p.σ ^ 2 / 2| * (δ : ℝ) + p.σ * η :=
            add_le_add (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hW s hs).le p.σ_pos.le)
        _ ≤ r := hδ_drift
    exact ⟨Real.exp_le_exp.mpr (neg_le_of_abs_le habs), Real.exp_le_exp.mpr (le_of_abs_le habs)⟩
  have hstay : ∀ t ∈ Icc (0 : ℝ≥0) δ,
      jumpFreeProcess p u (t : ℝ) ω ∈ Ioo (x₀ - ε) (x₀ + ε) := by
    intro t ht
    obtain ⟨hE_lo, hE_hi⟩ := hgbm_bounds t ht
    have hE_diff : |gbmFactor p (t : ℝ) ω - 1| ≤ Real.exp r - 1 := by
      rw [abs_le]
      refine ⟨?_, by linarith⟩
      have hsq : 0 ≤ (Real.exp r - 1) ^ 2 := sq_nonneg _
      have hinv : Real.exp (-r) * Real.exp r = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos r]
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹ :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦
        inv_nonneg.mpr (gbmFactor_pos p s ω).le
    have hint_le : (∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹) ≤ (δ : ℝ) * Real.exp r := by
      have hc : Continuous (fun s : ℝ ↦ (gbmFactor p s ω)⁻¹) :=
        (continuous_gbmFactor p ω).inv₀ fun s ↦ (gbmFactor_pos p s ω).ne'
      calc (∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹)
          ≤ ∫ _s in (0 : ℝ)..(t : ℝ), Real.exp r := by
            refine intervalIntegral.integral_mono_on t.coe_nonneg (hc.intervalIntegrable _ _)
              intervalIntegrable_const fun s hs ↦ ?_
            have hsnn : s.toNNReal ∈ Icc (0 : ℝ≥0) δ :=
              ⟨bot_le, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht.2⟩
            have hlo := (hgbm_bounds s.toNNReal hsnn).1
            rw [Real.coe_toNNReal s hs.1, Real.exp_neg] at hlo
            calc (gbmFactor p s ω)⁻¹ ≤ ((Real.exp r)⁻¹)⁻¹ :=
                  (inv_le_inv₀ (gbmFactor_pos p s ω) (inv_pos.mpr (Real.exp_pos r))).mpr hlo
              _ = Real.exp r := inv_inv _
        _ = (t : ℝ) * Real.exp r := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ (δ : ℝ) * Real.exp r :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.2) (Real.exp_pos r).le
    have hdiff_lt : |jumpFreeProcess p u (t : ℝ) ω - u| < ε / 2 := by
      have heq : jumpFreeProcess p u (t : ℝ) ω - u =
          (gbmFactor p (t : ℝ) ω - 1) * u -
            gbmFactor p (t : ℝ) ω * (p.c * ∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹) := by
        rw [jumpFreeProcess_def]; ring
      rw [heq]
      calc |(gbmFactor p (t : ℝ) ω - 1) * u -
              gbmFactor p (t : ℝ) ω * (p.c * ∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹)|
          ≤ |(gbmFactor p (t : ℝ) ω - 1) * u| +
              |gbmFactor p (t : ℝ) ω * (p.c * ∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹)| :=
            abs_sub _ _
        _ = |gbmFactor p (t : ℝ) ω - 1| * u +
              gbmFactor p (t : ℝ) ω * (p.c * ∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹) := by
            rw [abs_mul, abs_of_pos hu_pos, abs_mul, abs_of_pos (gbmFactor_pos p _ ω),
              abs_of_nonneg (mul_nonneg p.c_pos.le hint_nonneg)]
        _ ≤ (Real.exp r - 1) * (x₀ + ε / 2) +
              Real.exp r * (p.c * ((δ : ℝ) * Real.exp r)) :=
            add_le_add
              (mul_le_mul hE_diff hu.2 hu_pos.le (sub_nonneg.mpr (Real.one_le_exp hr_pos.le)))
              (mul_le_mul hE_hi (mul_le_mul_of_nonneg_left hint_le p.c_pos.le)
                (mul_nonneg p.c_pos.le hint_nonneg) (Real.exp_pos r).le)
        _ = (x₀ + ε / 2) * (Real.exp r - 1) + p.c * (δ : ℝ) * Real.exp (2 * r) := by
            rw [show 2 * r = r + r by ring, Real.exp_add]; ring
        _ < ε / 2 := hr_bound
    have hlt := abs_lt.mp hdiff_lt
    exact ⟨by linarith [hu.1, hlt.1], by linarith [hu.2, hlt.2]⟩
  rw [exitTimeJumpFree_def]
  refine le_sInf ?_
  rintro τ ⟨t, rfl, ht⟩
  rw [WithTop.coe_le_coe]
  by_contra hlt; push Not at hlt
  have hmem := hstay t ⟨bot_le, hlt.le⟩
  rcases ht with hle | hge
  · exact not_lt_of_ge hle hmem.1
  · exact not_lt_of_ge hge hmem.2

private lemma measurableSet_gluedWiener_sup_le (δ : ℝ≥0) (c : ℝ) :
    MeasurableSet {x : ℕ → C(unitInterval, ℝ) |
      ∀ s ∈ Icc (0 : ℝ≥0) δ, |gluedWienerProcess s x| ≤ c} := by
  have heq : {x : ℕ → C(unitInterval, ℝ) | ∀ s ∈ Icc (0 : ℝ≥0) δ, |gluedWienerProcess s x| ≤ c} =
      (⋂ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ δ),
        {x : ℕ → C(unitInterval, ℝ) | |gluedWienerProcess (q : ℝ≥0) x| ≤ c}) ∩
      {x : ℕ → C(unitInterval, ℝ) | |gluedWienerProcess δ x| ≤ c} := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨fun q hq ↦ hx (q : ℝ≥0) ⟨bot_le, hq⟩, hx δ ⟨bot_le, le_rfl⟩⟩
    · rintro ⟨hqx, hδx⟩ s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hδx
      · by_contra hgt; push Not at hgt
        have hopen : IsOpen {t : ℝ≥0 | c < |gluedWienerProcess t x|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_gluedWienerProcess x))
        obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hopen s hgt
        obtain ⟨q, hsq, hq_lt⟩ := exists_rat_btwn
          (lt_min (NNReal.coe_lt_coe.mpr hs_lt) (lt_add_of_pos_right (s : ℝ) hr₀_pos))
        let qnn : ℚ≥0 := ⟨q, by exact_mod_cast (s.coe_nonneg.trans hsq.le)⟩
        have hq_coe : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
        have hq_le_δ : (qnn : ℝ≥0) ≤ δ := by
          rw [← NNReal.coe_le_coe, hq_coe]; exact (hq_lt.trans_le (min_le_left _ _)).le
        have hq_ball : (qnn : ℝ≥0) ∈ Metric.ball s r₀ := by
          rw [Metric.mem_ball, NNReal.dist_eq, hq_coe, abs_of_pos (sub_pos.mpr hsq)]
          linarith [hq_lt.trans_le (min_le_right _ _)]
        exact not_lt_of_ge (hqx qnn hq_le_δ) (hr₀_ball hq_ball)
  rw [heq]
  refine (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_).inter ?_
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_gluedWienerProcess _))
      measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_gluedWienerProcess δ))
      measurable_const

/-- **Uniform positive lower bound on expected pre-jump exit time**: for any open corridor
`(x₀ - ε, x₀ + ε) ⊂ (0, ∞)` and positive horizon `h > 0`, there exists `c₀ > 0` such that
`c₀ ≤ E[(preJumpExitTime p u x₀ ε h).untopA]` for every initial capital
`u ∈ [x₀ - ε / 2, x₀ + ε / 2]`. -/
theorem exists_pos_lower_bound_integral_preJumpExitTime (p : ModelParams) {x₀ ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < x₀) {h : ℝ≥0} (hh : 0 < h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2),
      c₀ ≤ ∫ ω, ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ) ∂p.sampleMeasure := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have hx0_pos : 0 < x₀ + ε / 2 := by linarith
  obtain ⟨r, hr_pos, hr_exp⟩ : ∃ r : ℝ, 0 < r ∧ (x₀ + ε / 2) * (Real.exp r - 1) < ε / 4 := by
    have htend : Tendsto (fun r : ℝ ↦ (x₀ + ε / 2) * (Real.exp r - 1)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x₀ + ε / 2)).mul
        ((Real.continuous_exp.tendsto 0).sub (tendsto_const_nhds (x := (1 : ℝ))))
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 4) (by positivity)
    refine ⟨ρ / 2, half_pos hρ_pos, ?_⟩
    have hlt := hρ (x := ρ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hρ_pos)]; linarith)
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  set δ_r : ℝ := min (min (h : ℝ) (r / (2 * (|p.a - p.σ ^ 2 / 2| + 1))))
    (ε / (8 * (p.c * Real.exp (2 * r))))
  have hδ_r_pos : 0 < δ_r := by
    have hh_r : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    have hc := p.c_pos
    exact lt_min (lt_min hh_r (by positivity)) (by positivity)
  set δ : ℝ≥0 := ⟨δ_r, hδ_r_pos.le⟩
  have hδ_pos : 0 < δ := NNReal.coe_pos.mp hδ_r_pos
  have hδ_le_h : δ ≤ h := NNReal.coe_le_coe.mp ((min_le_left _ _).trans (min_le_left _ _))
  set η : ℝ := r / (2 * p.σ)
  have hη_pos : 0 < η := div_pos hr_pos (mul_pos zero_lt_two p.σ_pos)
  have hδ_drift : |p.a - p.σ ^ 2 / 2| * (δ : ℝ) + p.σ * η ≤ r := by
    have h1 : (δ : ℝ) ≤ r / (2 * (|p.a - p.σ ^ 2 / 2| + 1)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 : |p.a - p.σ ^ 2 / 2| * (δ : ℝ) ≤ r / 2 := by
      calc |p.a - p.σ ^ 2 / 2| * (δ : ℝ)
          ≤ (|p.a - p.σ ^ 2 / 2| + 1) * (r / (2 * (|p.a - p.σ ^ 2 / 2| + 1))) :=
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ = r / 2 := by field_simp [show |p.a - p.σ ^ 2 / 2| + 1 ≠ 0 by positivity]
    have h3 : p.σ * η = r / 2 := by dsimp [η]; field_simp [p.σ_pos.ne']
    linarith
  have hr_bound : (x₀ + ε / 2) * (Real.exp r - 1) + p.c * (δ : ℝ) * Real.exp (2 * r) < ε / 2 := by
    have h1 : (δ : ℝ) ≤ ε / (8 * (p.c * Real.exp (2 * r))) := min_le_right _ _
    have hc : 0 < p.c * Real.exp (2 * r) := mul_pos p.c_pos (Real.exp_pos _)
    have h2 : p.c * (δ : ℝ) * Real.exp (2 * r) ≤ ε / 8 := by
      calc p.c * (δ : ℝ) * Real.exp (2 * r)
          = (δ : ℝ) * (p.c * Real.exp (2 * r)) := by ring
        _ ≤ (ε / (8 * (p.c * Real.exp (2 * r)))) * (p.c * Real.exp (2 * r)) :=
            mul_le_mul_of_nonneg_right h1 hc.le
        _ = ε / 8 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hc.ne']
    linarith
  let A_W : Set (ℕ → C(unitInterval, ℝ)) :=
    {x | ∀ s ∈ Icc (0 : ℝ≥0) δ, |gluedWienerProcess s x| ≤ η / 2}
  have hAW_meas : MeasurableSet A_W := measurableSet_gluedWiener_sup_le δ (η / 2)
  have hAW_pos : 0 < stdWienerInfinitePi A_W :=
    (isBrownianReal_gluedWienerProcess.measure_sup_abs_lt_pos hδ_pos (half_pos hη_pos)).trans_le
      (measure_mono fun x hx s hs ↦ (hx s hs).le)
  let E : Set SampleSpace := (fun ω : SampleSpace ↦ (ω.1, ω.2.1 0)) ⁻¹' (A_W ×ˢ Ioi (δ : ℝ))
  have hmp_xt : MeasurePreserving (fun ω : SampleSpace ↦ (ω.1, ω.2.1 0)) p.sampleMeasure
      (stdWienerInfinitePi.prod (expMeasure p.lam)) := by
    rw [ModelParams.sampleMeasure_def]
    exact (MeasurePreserving.id stdWienerInfinitePi).prod
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure p.lam) 0).comp
        measurePreserving_fst)
  have hE_meas : MeasurableSet E := (hAW_meas.prod measurableSet_Ioi).preimage hmp_xt.measurable
  have hE_pos : 0 < p.sampleMeasure.real E := by
    have hE_enn : p.sampleMeasure E = stdWienerInfinitePi A_W * expMeasure p.lam (Ioi (δ : ℝ)) := by
      dsimp only [E]
      rw [hmp_xt.measure_preimage (hAW_meas.prod measurableSet_Ioi).nullMeasurableSet,
        Measure.prod_prod]
    rw [measureReal_def, hE_enn, ENNReal.toReal_mul]
    have h1 : 0 < (stdWienerInfinitePi A_W).toReal :=
      ENNReal.toReal_pos hAW_pos.ne' (measure_ne_top _ _)
    have h2 : 0 < (expMeasure p.lam (Ioi (δ : ℝ))).toReal := by
      rw [← measureReal_def, measureReal_Ioi_expMeasure p.lam_pos (δ : ℝ),
        ite_eq_left δ.coe_nonneg]
      exact Real.exp_pos _
    exact mul_pos h1 h2
  refine ⟨(δ : ℝ) * p.sampleMeasure.real E, mul_pos (NNReal.coe_pos.mpr hδ_pos) hE_pos, ?_⟩
  intro u hu
  have hθ_meas : Measurable (fun ω : SampleSpace ↦
      ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ)) := by
    have hst : Measurable (fun ω : SampleSpace ↦ (preJumpExitTime p u x₀ ε h ω).untopA) := by
      rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
      refine measurable_generateFrom ?_; rintro _ ⟨a, rfl⟩
      have heq : (fun ω : SampleSpace ↦ (preJumpExitTime p u x₀ ε h ω).untopA) ⁻¹' Iic a =
          {ω : SampleSpace | preJumpExitTime p u x₀ ε h ω ≤ (a : WithTop ℝ≥0)} := by
        ext ω; simp [← WithTop.coe_le_coe, coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)]
      rw [heq]; exact riskFiltration.le a _ (isStoppingTime_preJumpExitTime p u x₀ ε h a)
    exact NNReal.continuous_coe.measurable.comp hst
  have hθ_int : Integrable (fun ω : SampleSpace ↦
      ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ)) p.sampleMeasure := by
    refine Integrable.of_bound hθ_meas.aestronglyMeasurable (h : ℝ) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe]
    have hle : preJumpExitTime p u x₀ ε h ω ≤ (h : WithTop ℝ≥0) := by
      rw [preJumpExitTime_def]; exact min_le_right _ _
    exact WithTop.coe_le_coe.mp ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le hle)
  have hmono : ∀ ω : SampleSpace,
      E.indicator (fun _ ↦ (δ : ℝ)) ω ≤ ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, NNReal.coe_le_coe, ← WithTop.coe_le_coe,
        coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω), preJumpExitTime_def]
      refine le_min (le_min ?_ ?_) (WithTop.coe_le_coe.mpr hδ_le_h)
      · refine exitTimeJumpFree_ge_of_small_brownian p hε hε_lt hu hr_pos hδ_drift hr_bound
          fun s hs ↦ ?_
        rw [brownianDriver_def]
        exact (hω.1 s hs).trans_lt (half_lt_self hη_pos)
      · have hw_gt : (δ : ℝ) < ω.2.1 0 := hω.2
        have hw_pos : 0 < ω.2.1 0 := (NNReal.coe_pos.mpr hδ_pos).trans hw_gt
        have hT0 : arrivalTime ω 0 = ω.2.1 0 := by
          rw [arrivalTime_def, Finset.range_one, Finset.sum_singleton, interarrivalTime_def,
            max_eq_right hw_pos.le]
        rw [hT0, WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hw_pos.le]
        exact hw_gt.le
    · rw [indicator_of_notMem hω]; exact NNReal.coe_nonneg _
  calc (δ : ℝ) * p.sampleMeasure.real E
      = ∫ ω, E.indicator (fun _ ↦ (δ : ℝ)) ω ∂p.sampleMeasure := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ) ∂p.sampleMeasure :=
          integral_mono ((integrable_const (δ : ℝ)).indicator hE_meas) hθ_int hmono

end Papers.arxiv_2604_02518
