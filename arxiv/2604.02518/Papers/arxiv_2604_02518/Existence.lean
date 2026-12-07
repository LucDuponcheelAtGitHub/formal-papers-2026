module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.DynamicProgramming
public import Papers.arxiv_2604_02518.JumpDiffusionIto
public import Papers.arxiv_2604_02518.Regularity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Existence, Smoothness, and Classical Correctness for the Survival Probability

This module proves that the survival probability $\Phi(u) = \mathbb{P}(\tau = \infty \mid X_0 = u)$
is a viscosity subsolution (Theorem 2), a viscosity supersolution (Theorem 3), and hence a
viscosity solution of the boundary value problem under the net profit condition $a > \sigma^2 / 2$
(Corollary 1, `\label{cor:visc_existence}`), and combines this existence result with the comparison
and local elliptic regularity theory (`Regularity.lean`) to establish interior $C^2((0, \infty))$
smoothness of $\Phi$ (Theorem 5, `\label{thm:smoothness}`), unique viscosity BVP characterization,
and unique classical $C^2((0, \infty)) \cap C_b([0, \infty))$ BVP characterization (Theorem 6).

## Main declarations

* `Papers.«arxiv-2604.02518».ae_capitalProcess_untopA_ruinTime_eq_zero`: almost surely on
  `{τ < ∞}`, `X^u_τ = 0`.
* `Papers.«arxiv-2604.02518».isViscositySubsolution_survivalProb`: Theorem 2 ($\Phi$ is a viscosity
  subsolution of $\mathcal{L}\Phi = 0$ on $(0, \infty)$).
* `Papers.«arxiv-2604.02518».isViscositySupersolution_survivalProb`: Theorem 3 ($\Phi$ is a
  viscosity supersolution of $\mathcal{L}\Phi = 0$ on $(0, \infty)$).
* `Papers.«arxiv-2604.02518».isViscositySolution_survivalProb`: $\Phi$ is a viscosity solution of
  $\mathcal{L}\Phi = 0$ on $(0, \infty)$.
* `Papers.«arxiv-2604.02518».satisfiesBoundaryConditions_survivalProb`: under the net profit
  condition $a > \sigma^2 / 2$, $\Phi$ satisfies $\Phi(0) = 0$ and
  $\lim_{u \to \infty} \Phi(u) = 1$.
* `Papers.«arxiv-2604.02518».isViscosityBVPSolution_survivalProb`: Corollary 1
  (`\label{cor:visc_existence}`), $\Phi$ is a viscosity solution of the boundary value problem.
* `Papers.«arxiv-2604.02518».eq_survivalProb_of_isViscositySolution_bounded`,
  `Papers.«arxiv-2604.02518».eq_survivalProb_of_isViscosityBVPSolution`: under net profit and full
  positive jump support, $\Phi$ is the unique bounded (`B([0, ∞))`, respectively `[0, 1]`-valued)
  viscosity BVP solution right-continuous at zero.
* `Papers.«arxiv-2604.02518».contDiffOn_two_survivalProb`: Theorem 5 (`\label{thm:smoothness}`)
  specialized to the survival probability $\Phi \in C^2((0, \infty))$.
* `Papers.«arxiv-2604.02518».isClassicalBVPSolution_survivalProb`,
  `Papers.«arxiv-2604.02518».eq_survivalProb_of_isClassicalBVPSolution`,
  `Papers.«arxiv-2604.02518».existsUniqueOn_isClassicalBVPSolution`: Theorem 6 (existence and
  uniqueness of the classical $C^2((0, \infty)) \cap C_b([0, \infty))$ solution to the BVP).

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:model}`,
  `\label{sec:existence}`, `\label{sec:regularity}`):
  - Section 2 (line 88) & Theorem 1 proof (line 196):
    `ae_capitalProcess_untopA_ruinTime_eq_zero`.
  - Theorem 2 (lines 200–223): `isViscositySubsolution_survivalProb`.
  - Theorem 3 (lines 225–233): `isViscositySupersolution_survivalProb`.
  - `\label{cor:visc_existence}` (Corollary 1, lines 235–238):
    `isViscosityBVPSolution_survivalProb`.
  - Corollary 2 (lines 296–302, uniqueness specialized to `survivalProb`):
    `eq_survivalProb_of_isViscositySolution_bounded`, `eq_survivalProb_of_isViscosityBVPSolution`.
  - `\label{thm:smoothness}` (Theorem 5, lines 311–339): `contDiffOn_two_survivalProb`.
  - Theorem 6 (lines 343–359): `isClassicalBVPSolution_survivalProb`,
    `eq_survivalProb_of_isClassicalBVPSolution`, `existsUniqueOn_isClassicalBVPSolution`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

/-! ### Section 1: Ruin Boundary Value, Stopped Integrability, and Generator Bounds -/

/-- Almost surely under `p.sampleMeasure`, for any initial capital `u ≥ 0`, whenever ruin occurs in
finite time (`ruinTime p u ω < ⊤`), the capital at the ruin time is exactly zero (`X^u_τ = 0`). -/
theorem ae_capitalProcess_untopA_ruinTime_eq_zero (p : ModelParams) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᵐ ω ∂p.sampleMeasure, ruinTime p u ω < ⊤ →
      capitalProcess p u (ruinTime p u ω).untopA ω = 0 := by
  filter_upwards [ae_tendsto_arrival_nnInterarrival p, ae_forall_jumpSize_nonneg p,
    ae_forall_interarrivalTime_pos p] with ω hnonexp hjump hinter hruin
  have hnonexp_real := tendsto_arrivalTime_of_nonexp hnonexp
  have hle0 := capitalProcess_untopA_ruinTime_nonpos p u ω hjump hnonexp_real hruin
  refine le_antisymm hle0 ?_
  by_contra hneg
  push Not at hneg
  set τ₀ : ℝ≥0 := (ruinTime p u ω).untopA
  have hτ_eq : ((τ₀ : ℝ≥0) : WithTop ℝ≥0) = ruinTime p u ω := coe_untopA_eq hruin.ne
  have h0_pos : 0 < arrivalTime ω 0 := by
    rw [arrivalTime_def, Finset.sum_range_one]
    exact hinter 0
  have hτ_pos : 0 < τ₀ := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, NNReal.coe_zero, capitalProcess_zero_of_firstArrival_pos p u ω h0_pos] at hneg
    linarith
  let contPart : ℝ → ℝ := fun r ↦ u - p.c * (∫ v in (0 : ℝ)..r, (gbmFactor p v ω)⁻¹)
  have hcont : Continuous contPart := continuous_const.sub (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ ((continuous_gbmFactor p ω).inv₀
      fun v ↦ (gbmFactor_pos p v ω).ne').intervalIntegrable a b) 0))
  have hneg_part : contPart (τ₀ : ℝ) + jumpSum p (τ₀ : ℝ) ω < 0 :=
    neg_of_mul_neg_right (by rwa [capitalProcess_def, ← jumpSum_def] at hneg)
      (gbmFactor_pos p (τ₀ : ℝ) ω).le
  set K : ℕ := renewalCountNat nnInterarrival τ₀ ω
  have hj_fin : jumpSum p (τ₀ : ℝ) ω =
      ∑ j ∈ Finset.range K, (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j := by
    rw [jumpSum_def, ← (summable_jumpTerm p (τ₀ : ℝ) ω hnonexp_real).sum_add_tsum_nat_add K]
    have htail : (∑' i : ℕ, if arrivalTime ω (i + K) ≤ (τ₀ : ℝ) then
        (gbmFactor p (arrivalTime ω (i + K)) ω)⁻¹ * jumpSize ω (i + K) else 0) = 0 := by
      convert tsum_zero with i
      have hnot : ¬ arrivalTime ω (i + K) ≤ (τ₀ : ℝ) := by
        rw [arrivalTime_le_iff_lt_renewalCountNat hnonexp]; omega
      simp only [hnot, ite_false]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(arrivalTime_le_iff_lt_renewalCountNat hnonexp j).mpr (Finset.mem_range.mp hj)]
  have hstrict_arr : ∀ j ∈ Finset.range K, arrivalTime ω j < (τ₀ : ℝ) := by
    intro j hj
    rcases lt_or_eq_of_le
      ((arrivalTime_le_iff_lt_renewalCountNat hnonexp j).mpr (Finset.mem_range.mp hj))
      with hlt | heq
    · exact hlt
    · exfalso
      have hj_eq : j + 1 = K := by
        by_contra hne
        have hlt_K : j + 1 < K := Nat.lt_of_le_of_ne (Finset.mem_range.mp hj) hne
        have hle_next := (arrivalTime_le_iff_lt_renewalCountNat hnonexp (j + 1)).mpr hlt_K
        have hstep : arrivalTime ω (j + 1) = arrivalTime ω j + interarrivalTime ω (j + 1) := by
          rw [arrivalTime_def, arrivalTime_def, Finset.sum_range_succ]
        linarith [hinter (j + 1)]
      have hpre_neg : contPart (τ₀ : ℝ) +
          ∑ m ∈ Finset.range j, (gbmFactor p (arrivalTime ω m) ω)⁻¹ * jumpSize ω m < 0 := by
        rw [hj_fin, ← hj_eq, Finset.sum_range_succ] at hneg_part
        linarith [mul_nonneg (inv_nonneg.mpr (gbmFactor_pos p (arrivalTime ω j) ω).le) (hjump j)]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (τ₀ : ℝ)))
        (-(contPart (τ₀ : ℝ) +
          ∑ m ∈ Finset.range j, (gbmFactor p (arrivalTime ω m) ω)⁻¹ * jumpSize ω m) / 2)
        (half_pos (neg_pos.mpr hpre_neg))
      let s_real := max ((τ₀ : ℝ) / 2) ((τ₀ : ℝ) - δ / 2)
      have hs_pos : 0 < s_real := lt_max_of_lt_left (half_pos (NNReal.coe_pos.mpr hτ_pos))
      have hs_lt : s_real < (τ₀ : ℝ) :=
        max_lt (half_lt_self (NNReal.coe_pos.mpr hτ_pos)) (sub_lt_self _ (half_pos hδ_pos))
      let s : ℝ≥0 := ⟨s_real, hs_pos.le⟩
      have hs_cap : capitalProcess p u (s : ℝ) ω ≤ 0 := by
        rw [capitalProcess_def, ← jumpSum_def]
        refine mul_nonpos_of_nonneg_of_nonpos (gbmFactor_pos p (s : ℝ) ω).le ?_
        have hjs_le : jumpSum p (s : ℝ) ω ≤
            ∑ m ∈ Finset.range j, (gbmFactor p (arrivalTime ω m) ω)⁻¹ * jumpSize ω m := by
          rw [jumpSum_def, ← (summable_jumpTerm p (s : ℝ) ω hnonexp_real).sum_add_tsum_nat_add j]
          have htail : (∑' i : ℕ, if arrivalTime ω (i + j) ≤ (s : ℝ) then
              (gbmFactor p (arrivalTime ω (i + j)) ω)⁻¹ * jumpSize ω (i + j) else 0) = 0 := by
            convert tsum_zero with i
            have hnot : ¬ arrivalTime ω (i + j) ≤ (s : ℝ) := not_le.mpr
              (hs_lt.trans_le (heq ▸ arrivalTime_mono ω (Nat.le_add_left j i)))
            simp only [hnot, ite_false]
          rw [htail, add_zero]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (inv_nonneg.mpr (gbmFactor_pos p _ ω).le) (hjump m)
        have hcd := abs_lt.mp (hδ (show dist (s : ℝ) (τ₀ : ℝ) < δ by
          rw [Real.dist_eq]; change |s_real - (τ₀ : ℝ)| < δ
          rw [abs_of_neg (sub_neg.mpr hs_lt)]
          linarith [le_max_right ((τ₀ : ℝ) / 2) ((τ₀ : ℝ) - δ / 2)]))
        linarith
      have hruin_le : ruinTime p u ω ≤ (s : WithTop ℝ≥0) := by
        rw [ruinTime_def]; exact sInf_le ⟨s, rfl, hs_cap⟩
      exact not_lt_of_ge (hτ_eq.symm ▸ hruin_le)
        (WithTop.coe_lt_coe.mpr (show s < τ₀ from hs_lt))
  let lb : ℝ := Finset.sup' (insert 0 (Finset.image (arrivalTime ω) (Finset.range K)))
    (Finset.insert_nonempty _ _) id
  have hlb_lt : lb < (τ₀ : ℝ) := by
    rw [Finset.sup'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_im
    · exact NNReal.coe_pos.mpr hτ_pos
    · rcases Finset.mem_image.mp hx_im with ⟨j, hj, rfl⟩
      exact hstrict_arr j hj
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (τ₀ : ℝ)))
    (-(contPart (τ₀ : ℝ) + jumpSum p (τ₀ : ℝ) ω) / 2) (half_pos (neg_pos.mpr hneg_part))
  let s_real := max ((lb + (τ₀ : ℝ)) / 2) ((τ₀ : ℝ) - δ / 2)
  have hlb_nn : 0 ≤ lb := Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)
  have hs_pos : 0 < s_real := lt_max_of_lt_left (by linarith [NNReal.coe_pos.mpr hτ_pos])
  have hs_lt : s_real < (τ₀ : ℝ) :=
    max_lt (by linarith) (sub_lt_self _ (half_pos hδ_pos))
  let s : ℝ≥0 := ⟨s_real, hs_pos.le⟩
  have hs_js : jumpSum p (s : ℝ) ω = jumpSum p (τ₀ : ℝ) ω := by
    rw [hj_fin, jumpSum_def, ← (summable_jumpTerm p (s : ℝ) ω hnonexp_real).sum_add_tsum_nat_add K]
    have htail : (∑' i : ℕ, if arrivalTime ω (i + K) ≤ (s : ℝ) then
        (gbmFactor p (arrivalTime ω (i + K)) ω)⁻¹ * jumpSize ω (i + K) else 0) = 0 := by
      convert tsum_zero with i
      have hnot : ¬ arrivalTime ω (i + K) ≤ (s : ℝ) := fun hle ↦ by
        have hle' := hle.trans hs_lt.le
        rw [arrivalTime_le_iff_lt_renewalCountNat hnonexp] at hle'
        omega
      simp only [hnot, ite_false]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le_lb : arrivalTime ω j ≤ lb :=
      Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
    have hj_le_s : arrivalTime ω j ≤ (s : ℝ) := by
      change arrivalTime ω j ≤ s_real
      linarith [le_max_left ((lb + (τ₀ : ℝ)) / 2) ((τ₀ : ℝ) - δ / 2)]
    simp [hj_le_s]
  have hs_cap : capitalProcess p u (s : ℝ) ω ≤ 0 := by
    rw [capitalProcess_def, ← jumpSum_def, hs_js]
    refine mul_nonpos_of_nonneg_of_nonpos (gbmFactor_pos p (s : ℝ) ω).le ?_
    have hcd := abs_lt.mp (hδ (show dist (s : ℝ) (τ₀ : ℝ) < δ by
      rw [Real.dist_eq]; change |s_real - (τ₀ : ℝ)| < δ
      rw [abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right ((lb + (τ₀ : ℝ)) / 2) ((τ₀ : ℝ) - δ / 2)]))
    linarith
  have hruin_le : ruinTime p u ω ≤ (s : WithTop ℝ≥0) := by
    rw [ruinTime_def]; exact sInf_le ⟨s, rfl, hs_cap⟩
  exact not_lt_of_ge (hτ_eq.symm ▸ hruin_le)
    (WithTop.coe_lt_coe.mpr (show s < τ₀ from hs_lt))

private lemma abs_survivalProb_le_one (p : ModelParams) (u : ℝ) :
    |survivalProb p u| ≤ 1 :=
  abs_le.mpr ⟨by linarith [survivalProb_nonneg p u], survivalProb_le_one p u⟩

private lemma integrable_stopped_survivalProb (p : ModelParams) {x₀ ε u : ℝ}
    (hε_lt : ε < x₀) (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) :
    Integrable (fun ω ↦ survivalProb p (stoppedCapitalAtRuin p u (preJumpExitTime p u x₀ ε h) ω))
      p.sampleMeasure := by
  let θ := preJumpExitTime p u x₀ ε h
  have hθ_stop := isStoppingTime_preJumpExitTime p u x₀ ε h
  let θn : ℕ → SampleSpace → WithTop ℝ≥0 := fun n ω ↦ TauCeti.dyadicCeilTime n (θ ω)
  have hθn_meas : ∀ n : ℕ,
      Measurable (fun ω ↦ survivalProb p (capitalProcess p u ((θn n ω).untopA : ℝ) ω)) := by
    intro n
    have hcount : (range (θn n)).Countable := TauCeti.countable_range_dyadicCeilTime θ n
    have hstop_n : IsStoppingTime riskFiltration (θn n) := hθ_stop.dyadicCeilTime n
    have hfin_n : ∀ ω, θn n ω ≠ ⊤ := fun ω ↦
      (TauCeti.dyadicCeilTime_eq_top_iff n (θ ω)).not.mpr (preJumpExitTime_ne_top p u x₀ ε h ω)
    let S := {s : ℝ≥0 // ∃ ω, θn n ω = (s : WithTop ℝ≥0)}
    have : Countable (range (θn n)) := hcount.to_subtype
    have : Countable S := Function.Injective.countable
      (f := fun s : S ↦ (⟨(s.1 : WithTop ℝ≥0), s.2⟩ : range (θn n)))
      fun _ _ hs ↦ Subtype.ext (WithTop.coe_inj.mp (Subtype.mk.inj hs))
    have heq_sum : (fun ω ↦ capitalProcess p u ((θn n ω).untopA : ℝ) ω) =
        fun ω ↦ ∑' s : S, ({ω' | θn n ω' = (s.1 : WithTop ℝ≥0)}).indicator
          (fun ω' ↦ capitalProcess p u (s.1 : ℝ) ω') ω := by
      ext ω
      let s₀ : S := ⟨(θn n ω).untopA, ω, (coe_untopA_eq (hfin_n ω)).symm⟩
      rw [tsum_eq_single s₀]
      · rw [indicator_of_mem (coe_untopA_eq (hfin_n ω)).symm]
      · intro s hs
        refine indicator_of_notMem (fun hmem ↦ hs (Subtype.ext ?_)) _
        exact WithTop.coe_inj.mp ((hmem : θn n ω = (s.1 : WithTop ℝ≥0)).symm.trans
          (coe_untopA_eq (hfin_n ω)).symm)
    rw [show (fun ω ↦ survivalProb p (capitalProcess p u ((θn n ω).untopA : ℝ) ω)) =
        survivalProb p ∘ (fun ω ↦ capitalProcess p u ((θn n ω).untopA : ℝ) ω) from rfl, heq_sum]
    refine (survivalProb_mono p).measurable.comp (Measurable.tsum fun s ↦ ?_)
    have hset : MeasurableSet {ω' | θn n ω' = (s.1 : WithTop ℝ≥0)} :=
      riskFiltration.le s.1 _ (hstop_n.measurableSet_eq s.1)
    have hm_cap : Measurable (fun ω' ↦ capitalProcess p u (s.1 : ℝ) ω') :=
      (stronglyAdapted_capitalProcess p u s.1).measurable.mono (riskFiltration.le s.1) le_rfl
    exact hm_cap.indicator hset
  have hae_tend : ∀ᵐ ω ∂p.sampleMeasure,
      Tendsto (fun n ↦ survivalProb p (capitalProcess p u ((θn n ω).untopA : ℝ) ω)) atTop
        (𝓝 (survivalProb p (stoppedCapitalAtRuin p u θ ω))) := by
    filter_upwards [preJumpExitTime_lt_ruinTime_ae p hε_lt hu h,
      ae_tendsto_arrival_nnInterarrival p] with ω hruin hnonexp
    set t₀ := (θ ω).untopA
    have hrc : ContinuousWithinAt (fun t : ℝ≥0 ↦ capitalProcess p u (t : ℝ) ω) (Ici t₀) t₀ := by
      set k := renewalCountNat nnInterarrival t₀ ω
      have htk : (t₀ : ℝ) < arrivalTime ω k := by
        by_contra hle; push Not at hle
        exact lt_irrefl k ((arrivalTime_le_iff_lt_renewalCountNat hnonexp k).mp hle)
      have hcont_all : Continuous (fun t : ℝ≥0 ↦ gbmFactor p (t : ℝ) ω *
          (u - p.c * (∫ v in (0 : ℝ)..(t : ℝ), (gbmFactor p v ω)⁻¹) +
            jumpSum p (t₀ : ℝ) ω)) := by
        have hinv := (continuous_gbmFactor p ω).inv₀ fun v ↦ (gbmFactor_pos p v ω).ne'
        exact ((continuous_gbmFactor p ω).comp NNReal.continuous_coe).mul
          ((continuous_const.sub (continuous_const.mul
            ((intervalIntegral.continuous_primitive
              (fun a b ↦ hinv.intervalIntegrable a b) 0).comp
              NNReal.continuous_coe))).add continuous_const)
      refine (hcont_all.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
        (by rw [capitalProcess_def, ← jumpSum_def])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
        (show t₀ < ⟨arrivalTime ω k, arrivalTime_nonneg ω k⟩ by exact_mod_cast htk))]
        with t ht_ge ht_lt
      rw [capitalProcess_def, ← jumpSum_def,
        jumpSum_eq_of_lt_nextArrival p (NNReal.coe_le_coe.mpr ht_ge) hnonexp ht_lt]
    have hstop_tend : Tendsto (fun n ↦ capitalProcess p u ((θn n ω).untopA : ℝ) ω) atTop
        (𝓝 (capitalProcess p u (t₀ : ℝ) ω)) := by
      simpa only [MeasureTheory.stoppedValue] using
        TauCeti.tendsto_stoppedValue_of_tendsto_of_le
          (fun t : ℝ≥0 ↦ fun ω' ↦ capitalProcess p u (t : ℝ) ω')
          (σ := θn) (τ := θ) (ω := ω) (preJumpExitTime_ne_top p u x₀ ε h ω)
          (TauCeti.tendsto_dyadicCeilTime (θ ω))
          (Eventually.of_forall fun n ↦ TauCeti.le_dyadicCeilTime n (θ ω)) hrc
    have hstop_eq : stoppedCapitalAtRuin p u θ ω = capitalProcess p u (t₀ : ℝ) ω := by
      rw [stoppedCapitalAtRuin_def, min_eq_left hruin.1.le]
    have hpos : 0 < capitalProcess p u (t₀ : ℝ) ω :=
      hstop_eq ▸ (sub_pos.mpr hε_lt).trans_le hruin.2.1
    rw [hstop_eq]
    exact ((continuousOn_survivalProb_Ici p _ hpos.le).continuousAt
      (Ici_mem_nhds hpos)).tendsto.comp hstop_tend
  have haesm : AEStronglyMeasurable (fun ω ↦ survivalProb p (stoppedCapitalAtRuin p u θ ω))
      p.sampleMeasure :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hθn_meas n).aestronglyMeasurable) hae_tend
  refine Integrable.of_bound haesm 1 (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (survivalProb_nonneg p _)]
  exact survivalProb_le_one p _

private lemma integrable_preJumpExitTime_real (p : ModelParams) (u x₀ ε : ℝ) (h : ℝ≥0) :
    Integrable (fun ω : SampleSpace ↦ ((preJumpExitTime p u x₀ ε h ω).untopA : ℝ))
      p.sampleMeasure := by
  have hst : Measurable (fun ω : SampleSpace ↦ (preJumpExitTime p u x₀ ε h ω).untopA) := by
    rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
    refine measurable_generateFrom ?_; rintro _ ⟨a, rfl⟩
    have heq : (fun ω : SampleSpace ↦ (preJumpExitTime p u x₀ ε h ω).untopA) ⁻¹' Iic a =
        {ω : SampleSpace | preJumpExitTime p u x₀ ε h ω ≤ (a : WithTop ℝ≥0)} := by
      ext ω; simp [← WithTop.coe_le_coe, coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)]
    rw [heq]; exact riskFiltration.le a _ (isStoppingTime_preJumpExitTime p u x₀ ε h a)
  refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp hst).aestronglyMeasurable
    (h : ℝ) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe]
  have hle : preJumpExitTime p u x₀ ε h ω ≤ (h : WithTop ℝ≥0) := by
    rw [preJumpExitTime_def]; exact min_le_right _ _
  exact WithTop.coe_le_coe.mp ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le hle)

private lemma continuousOn_ideOperator_jumpFree (p : ModelParams) {φ : ℝ → ℝ}
    (hφ : IsTestFunction φ) {x₀ ε u : ℝ} (hε_lt : ε < x₀)
    (hu : u ∈ Ioo (x₀ - ε) (x₀ + ε)) (h : ℝ≥0) (ω : SampleSpace) :
    ContinuousOn (fun s : ℝ≥0 ↦ ideOperator p φ (jumpFreeProcess p u (s : ℝ) ω))
      (Icc 0 (preJumpExitTime p u x₀ ε h ω).untopA) := by
  refine (continuousOn_ideOperator p hφ).comp
    ((continuous_jumpFreeProcess p u ω).comp NNReal.continuous_coe).continuousOn fun s hs ↦ ?_
  have hmem := jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hu
    ((WithTop.coe_le_coe.mpr hs.2).trans
      ((coe_untopA_eq (preJumpExitTime_ne_top p u x₀ ε h ω)).trans_le
        (preJumpExitTime_le_exitTimeJumpFree p u x₀ ε h ω)))
  exact (sub_pos.mpr hε_lt).trans_le hmem.1

/-! ### Section 2: Viscosity Subsolution, Supersolution, and BVP Existence -/

/-- The survival probability `survivalProb p` is a viscosity subsolution of the
integro-differential equation `L Φ = 0` on `(0, ∞)`. -/
theorem isViscositySubsolution_survivalProb (p : ModelParams) :
    IsViscositySubsolution p (survivalProb p) := by
  rw [isViscositySubsolution_def]
  intro x₀ hx₀ φ hφ heq ⟨ε₁, hε₁, hloc, hglob⟩
  by_contra hneg
  push Not at hneg
  set δ : ℝ := -ideOperator p φ x₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hL_cont : ContinuousAt (ideOperator p φ) x₀ :=
    (continuousOn_ideOperator p hφ).continuousAt (isOpen_Ioi.mem_nhds hx₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.continuousAt_iff.mp hL_cont δ hδ_pos
  set ε : ℝ := min (min (ε₁ / 2) (r / 2)) (x₀ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₁) (half_pos hr_pos)) (half_pos hx₀)
  have hε_lt_x₀ : ε < x₀ := (min_le_right _ _).trans_lt (half_lt_self hx₀)
  have hL_le : ∀ y ∈ Icc (x₀ - ε) (x₀ + ε), ideOperator p φ y ≤ -δ := fun y hy ↦ by
    have hdist : dist y x₀ < r := by
      rw [Real.dist_eq, abs_lt]
      have hε_r : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using hr_sub hdist)).2
    dsimp [δ] at hclose ⊢
    linarith
  have htouch_ge : ∀ x : ℝ, x₀ - ε ≤ x → survivalProb p x ≤ φ x := fun x hx ↦ by
    have hx_nn : 0 ≤ x := (sub_pos.mpr hε_lt_x₀).le.trans hx
    have husc_le : uscEnv (survivalProb p) x ≤ φ x := by
      rcases lt_or_ge x x₀ with hlt | hge
      · have hε_ε₁ : ε < ε₁ :=
          ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)
        exact hloc x ⟨by linarith, by linarith⟩ hx_nn
      · exact hglob x hge
    exact (apply_le_uscEnv (fun y _ ↦ abs_survivalProb_le_one p y) hx_nn).trans husc_le
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
    exists_pos_lower_bound_integral_preJumpExitTime p hε_pos hε_lt_x₀ (h := (1 : ℝ≥0)) zero_lt_one
  obtain ⟨xn, hxn_pos, hxn_tend, hΦ_tend⟩ :=
    exists_seq_tendsto_uscEnv (fun y _ ↦ abs_survivalProb_le_one p y) hx₀
  have hev_box : ∀ᶠ n : ℕ in atTop, xn n ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2) := by
    filter_upwards [hxn_tend.eventually
      (Icc_mem_nhds (by linarith [hε_pos] : x₀ - ε / 2 < x₀)
        (by linarith [hε_pos] : x₀ < x₀ + ε / 2))] with n hn
    exact hn
  have hineq_n : ∀ᶠ n : ℕ in atTop, survivalProb p (xn n) ≤ φ (xn n) - δ * c₀ := by
    refine hev_box.mono fun n hn ↦ ?_
    have hn_oo : xn n ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith [hn.1], by linarith [hn.2]⟩
    let θ := preJumpExitTime p (xn n) x₀ ε 1
    have hdpp : survivalProb p (xn n) =
        ∫ ω, survivalProb p (stoppedCapitalAtRuin p (xn n) θ ω) ∂p.sampleMeasure :=
      survivalProb_eq_integral_stopped p (hxn_pos n)
        (isStoppingTime_preJumpExitTime p (xn n) x₀ ε 1)
        (preJumpExitTime_ne_top p (xn n) x₀ ε 1)
    have hdom_ae : (fun ω ↦ survivalProb p (stoppedCapitalAtRuin p (xn n) θ ω)) ≤ᵐ[p.sampleMeasure]
        fun ω ↦ φ (stoppedCapitalAtRuin p (xn n) θ ω) := by
      filter_upwards [preJumpExitTime_lt_ruinTime_ae p hε_lt_x₀ hn_oo 1] with ω hruin
      exact htouch_ge _ hruin.2.1
    have hLHS_le : survivalProb p (xn n) ≤
        ∫ ω, φ (stoppedCapitalAtRuin p (xn n) θ ω) ∂p.sampleMeasure := by
      rw [hdpp]
      exact integral_mono_ae
        (integrable_stopped_survivalProb p hε_lt_x₀ hn_oo 1)
        (integrable_stopped_jumpDiffusion p hφ hε_lt_x₀ hn_oo 1) hdom_ae
    have hito := integral_stopped_jumpDiffusion_eq_ideOperator p hφ hε_lt_x₀ hn_oo 1
    have hgen_le : ∀ ω : SampleSpace,
        (∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
          ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume) ≤
        -δ * ((θ ω).untopA : ℝ) := fun ω ↦ by
      have hc_on := continuousOn_ideOperator_jumpFree p hφ hε_lt_x₀ hn_oo 1 ω
      calc (∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
              ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume)
          ≤ ∫ _s in Ioc (0 : ℝ≥0) (θ ω).untopA, (-δ) ∂nnvolume := by
            refine setIntegral_mono_on
              ((hc_on.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
              (integrableOn_const (hs := by simp) (hC := ENNReal.coe_ne_top))
              measurableSet_Ioc fun s hs ↦ hL_le _ ?_
            exact jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hn_oo
              ((WithTop.coe_le_coe.mpr hs.2).trans
                ((coe_untopA_eq (preJumpExitTime_ne_top p (xn n) x₀ ε 1 ω)).trans_le
                  (preJumpExitTime_le_exitTimeJumpFree p (xn n) x₀ ε 1 ω)))
        _ = -δ * ((θ ω).untopA : ℝ) := by
            rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
              smul_eq_mul, mul_comm]
    have hint_gen_le :
        (∫ ω, (∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
          ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume) ∂p.sampleMeasure) ≤
        -δ * c₀ := by
      calc (∫ ω, (∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
              ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume) ∂p.sampleMeasure)
          ≤ ∫ ω, (-δ * ((θ ω).untopA : ℝ)) ∂p.sampleMeasure :=
            integral_mono (integrable_ideOperator_jumpFree p hφ hε_lt_x₀ hn_oo 1)
              ((integrable_preJumpExitTime_real p (xn n) x₀ ε 1).const_mul (-δ)) hgen_le
        _ = -δ * ∫ ω, ((θ ω).untopA : ℝ) ∂p.sampleMeasure := integral_const_mul _ _
        _ ≤ -δ * c₀ := by nlinarith [hc₀_le (xn n) hn]
    linarith [hLHS_le, hito, hint_gen_le]
  have hφ_cont : ContinuousAt φ x₀ :=
    (((isTestFunction_def φ).mp hφ).2.1 x₀ hx₀.le).continuousAt (Ici_mem_nhds hx₀)
  have hlim_rhs : Tendsto (fun n ↦ φ (xn n) - δ * c₀) atTop (𝓝 (φ x₀ - δ * c₀)) :=
    (hφ_cont.tendsto.comp hxn_tend).sub tendsto_const_nhds
  rw [heq] at hΦ_tend
  have hlim_le := le_of_tendsto_of_tendsto hΦ_tend hlim_rhs hineq_n
  linarith [mul_pos hδ_pos hc₀_pos]

/-- The survival probability `survivalProb p` is a viscosity supersolution of the
integro-differential equation `L Φ = 0` on `(0, ∞)`. -/
theorem isViscositySupersolution_survivalProb (p : ModelParams) :
    IsViscositySupersolution p (survivalProb p) := by
  rw [isViscositySupersolution_def]
  intro x₀ hx₀ φ hφ heq ⟨ε₁, hε₁, hloc, hglob⟩
  by_contra hpos
  push Not at hpos
  set δ : ℝ := ideOperator p φ x₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hL_cont : ContinuousAt (ideOperator p φ) x₀ :=
    (continuousOn_ideOperator p hφ).continuousAt (isOpen_Ioi.mem_nhds hx₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.continuousAt_iff.mp hL_cont δ hδ_pos
  set ε : ℝ := min (min (ε₁ / 2) (r / 2)) (x₀ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₁) (half_pos hr_pos)) (half_pos hx₀)
  have hε_lt_x₀ : ε < x₀ := (min_le_right _ _).trans_lt (half_lt_self hx₀)
  have hL_ge : ∀ y ∈ Icc (x₀ - ε) (x₀ + ε), δ ≤ ideOperator p φ y := fun y hy ↦ by
    have hdist : dist y x₀ < r := by
      rw [Real.dist_eq, abs_lt]
      have hε_r : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using hr_sub hdist)).1
    dsimp [δ] at hclose ⊢
    linarith
  have htouch_le : ∀ x : ℝ, x₀ - ε ≤ x → φ x ≤ survivalProb p x := fun x hx ↦ by
    have hx_nn : 0 ≤ x := (sub_pos.mpr hε_lt_x₀).le.trans hx
    have hlsc_ge : φ x ≤ lscEnv (survivalProb p) x := by
      rcases lt_or_ge x x₀ with hlt | hge
      · have hε_ε₁ : ε < ε₁ :=
          ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)
        exact hloc x ⟨by linarith, by linarith⟩ hx_nn
      · exact hglob x hge
    exact hlsc_ge.trans (lscEnv_le_apply (fun y _ ↦ abs_survivalProb_le_one p y) hx_nn)
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
    exists_pos_lower_bound_integral_preJumpExitTime p hε_pos hε_lt_x₀ (h := (1 : ℝ≥0)) zero_lt_one
  obtain ⟨xn, hxn_pos, hxn_tend, hΦ_tend⟩ :=
    exists_seq_tendsto_lscEnv (fun y _ ↦ abs_survivalProb_le_one p y) hx₀
  have hev_box : ∀ᶠ n : ℕ in atTop, xn n ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2) := by
    filter_upwards [hxn_tend.eventually
      (Icc_mem_nhds (by linarith [hε_pos] : x₀ - ε / 2 < x₀)
        (by linarith [hε_pos] : x₀ < x₀ + ε / 2))] with n hn
    exact hn
  have hineq_n : ∀ᶠ n : ℕ in atTop, φ (xn n) + δ * c₀ ≤ survivalProb p (xn n) := by
    refine hev_box.mono fun n hn ↦ ?_
    have hn_oo : xn n ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith [hn.1], by linarith [hn.2]⟩
    let θ := preJumpExitTime p (xn n) x₀ ε 1
    have hdpp : survivalProb p (xn n) =
        ∫ ω, survivalProb p (stoppedCapitalAtRuin p (xn n) θ ω) ∂p.sampleMeasure :=
      survivalProb_eq_integral_stopped p (hxn_pos n)
        (isStoppingTime_preJumpExitTime p (xn n) x₀ ε 1)
        (preJumpExitTime_ne_top p (xn n) x₀ ε 1)
    have hdom_ae : (fun ω ↦ φ (stoppedCapitalAtRuin p (xn n) θ ω)) ≤ᵐ[p.sampleMeasure]
        fun ω ↦ survivalProb p (stoppedCapitalAtRuin p (xn n) θ ω) := by
      filter_upwards [preJumpExitTime_lt_ruinTime_ae p hε_lt_x₀ hn_oo 1] with ω hruin
      exact htouch_le _ hruin.2.1
    have hLHS_ge : ∫ ω, φ (stoppedCapitalAtRuin p (xn n) θ ω) ∂p.sampleMeasure ≤
        survivalProb p (xn n) := by
      rw [hdpp]
      exact integral_mono_ae
        (integrable_stopped_jumpDiffusion p hφ hε_lt_x₀ hn_oo 1)
        (integrable_stopped_survivalProb p hε_lt_x₀ hn_oo 1) hdom_ae
    have hito := integral_stopped_jumpDiffusion_eq_ideOperator p hφ hε_lt_x₀ hn_oo 1
    have hgen_ge : ∀ ω : SampleSpace,
        δ * ((θ ω).untopA : ℝ) ≤
        ∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
          ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume := fun ω ↦ by
      have hc_on := continuousOn_ideOperator_jumpFree p hφ hε_lt_x₀ hn_oo 1 ω
      calc δ * ((θ ω).untopA : ℝ)
          = ∫ _s in Ioc (0 : ℝ≥0) (θ ω).untopA, δ ∂nnvolume := by
            rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
              smul_eq_mul, mul_comm]
        _ ≤ ∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
              ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume := by
            refine setIntegral_mono_on
              (integrableOn_const (hs := by simp) (hC := ENNReal.coe_ne_top))
              ((hc_on.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
              measurableSet_Ioc fun s hs ↦ hL_ge _ ?_
            exact jumpFreeProcess_mem_Icc_of_le_exitTimeJumpFree p hn_oo
              ((WithTop.coe_le_coe.mpr hs.2).trans
                ((coe_untopA_eq (preJumpExitTime_ne_top p (xn n) x₀ ε 1 ω)).trans_le
                  (preJumpExitTime_le_exitTimeJumpFree p (xn n) x₀ ε 1 ω)))
    have hint_gen_ge :
        δ * c₀ ≤
        ∫ ω, (∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
          ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume) ∂p.sampleMeasure := by
      calc δ * c₀
          ≤ δ * ∫ ω, ((θ ω).untopA : ℝ) ∂p.sampleMeasure :=
            mul_le_mul_of_nonneg_left (hc₀_le (xn n) hn) hδ_pos.le
        _ = ∫ ω, (δ * ((θ ω).untopA : ℝ)) ∂p.sampleMeasure := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, (∫ s in Ioc (0 : ℝ≥0) (θ ω).untopA,
              ideOperator p φ (jumpFreeProcess p (xn n) (s : ℝ) ω) ∂nnvolume) ∂p.sampleMeasure :=
            integral_mono ((integrable_preJumpExitTime_real p (xn n) x₀ ε 1).const_mul δ)
              (integrable_ideOperator_jumpFree p hφ hε_lt_x₀ hn_oo 1) hgen_ge
    linarith [hLHS_ge, hito, hint_gen_ge]
  have hφ_cont : ContinuousAt φ x₀ :=
    (((isTestFunction_def φ).mp hφ).2.1 x₀ hx₀.le).continuousAt (Ici_mem_nhds hx₀)
  have hlim_lhs : Tendsto (fun n ↦ φ (xn n) + δ * c₀) atTop (𝓝 (φ x₀ + δ * c₀)) :=
    (hφ_cont.tendsto.comp hxn_tend).add tendsto_const_nhds
  rw [heq] at hΦ_tend
  have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hΦ_tend hineq_n
  linarith [mul_pos hδ_pos hc₀_pos]

/-- The survival probability `survivalProb p` is a viscosity solution of `L Φ = 0` on `(0, ∞)`. -/
theorem isViscositySolution_survivalProb (p : ModelParams) :
    IsViscositySolution p (survivalProb p) := by
  rw [isViscositySolution_def]
  exact ⟨isViscositySubsolution_survivalProb p, isViscositySupersolution_survivalProb p⟩

/-- Under the net profit condition `a > σ^2 / 2`, `survivalProb p` satisfies the boundary
conditions `Φ(0) = 0` and `lim_{u → ∞} Φ(u) = 1`. -/
theorem satisfiesBoundaryConditions_survivalProb (p : ModelParams)
    (hnp : p.SatisfiesNetProfit) :
    SatisfiesBoundaryConditions (survivalProb p) := by
  rw [satisfiesBoundaryConditions_def]
  exact ⟨survivalProb_of_nonpos p le_rfl, tendsto_survivalProb_atTop p hnp⟩

/-- Under the net profit condition `a > σ^2 / 2`, the survival probability `survivalProb p` is a
viscosity solution of the boundary value problem (`\label{cor:visc_existence}`). -/
theorem isViscosityBVPSolution_survivalProb (p : ModelParams) (hnp : p.SatisfiesNetProfit) :
    IsViscosityBVPSolution p (survivalProb p) := by
  rw [isViscosityBVPSolution_def]
  exact ⟨fun u _ ↦ ⟨survivalProb_nonneg p u, survivalProb_le_one p u⟩,
    isViscositySolution_survivalProb p, satisfiesBoundaryConditions_survivalProb p hnp⟩

/-! ### Section 3: Uniqueness, Interior $C^2$ Smoothness, and Classical Solution -/

/-- Under the net profit condition and full positive jump support, any bounded function
`w ∈ B([0, ∞))` that is a viscosity solution of `L w = 0` on `(0, ∞)`, satisfies `w(0) = 0` and
`lim_{u → ∞} w(u) = 1`, and is right-continuous at `0` coincides with `survivalProb p` on
`[0, ∞)`. -/
theorem eq_survivalProb_of_isViscositySolution_bounded (p : ModelParams)
    (hnp : p.SatisfiesNetProfit) (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |w u| ≤ M)
    (hw_sol : IsViscositySolution p w) (hw_bc : SatisfiesBoundaryConditions w)
    (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    ∀ u : ℝ, 0 ≤ u → w u = survivalProb p u :=
  unique_isViscositySolution_bounded p hsupp hw_bdd
    ⟨1, fun u _ ↦ abs_survivalProb_le_one p u⟩
    hw_sol (isViscositySolution_survivalProb p) hw_bc
    (satisfiesBoundaryConditions_survivalProb p hnp) hw0
    (continuousWithinAt_survivalProb_Ici_zero p)

/-- Under the net profit condition and full positive jump support, any `[0, 1]`-valued viscosity
BVP solution `w` that is right-continuous at `0` coincides with `survivalProb p` on `[0, ∞)`. -/
theorem eq_survivalProb_of_isViscosityBVPSolution (p : ModelParams)
    (hnp : p.SatisfiesNetProfit) (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw : IsViscosityBVPSolution p w) (hw0 : ContinuousWithinAt w (Ici 0) 0) :
    ∀ u : ℝ, 0 ≤ u → w u = survivalProb p u :=
  unique_isViscosityBVPSolution p hsupp hw (isViscosityBVPSolution_survivalProb p hnp) hw0
    (continuousWithinAt_survivalProb_Ici_zero p)

/-- Under the net profit condition `a > σ^2 / 2` and full positive jump support, the survival
probability `survivalProb p` belongs to `C^2((0, ∞))` (`\label{thm:smoothness}`). -/
theorem contDiffOn_two_survivalProb (p : ModelParams)
    (hnp : p.SatisfiesNetProfit) (hsupp : p.HasFullPositiveSupport) :
    ContDiffOn ℝ 2 (survivalProb p) (Ioi 0) :=
  contDiffOn_two_of_isViscosityBVPSolution p hsupp (isViscosityBVPSolution_survivalProb p hnp)
    (continuousWithinAt_survivalProb_Ici_zero p)

/-- Under the net profit condition `a > σ^2 / 2` and full positive jump support, `survivalProb p`
is a classical `C^2((0, ∞)) ∩ C_b([0, ∞))` solution of the boundary value problem:
- `(σ^2 u^2 / 2) Φ''(u) + (a u - c) Φ'(u) - λ Φ(u) + λ ∫_{(0, ∞)} Φ(u + y) dF(y) = 0` for `u > 0`,
- `Φ(0) = 0`,
- `lim_{u → ∞} Φ(u) = 1`. -/
theorem isClassicalBVPSolution_survivalProb (p : ModelParams)
    (hnp : p.SatisfiesNetProfit) (hsupp : p.HasFullPositiveSupport) :
    IsClassicalBVPSolution p (survivalProb p) :=
  isClassicalBVPSolution_of_isViscosityBVPSolution p hsupp
    (isViscosityBVPSolution_survivalProb p hnp) (continuousWithinAt_survivalProb_Ici_zero p)

/-- Under the net profit condition `a > σ^2 / 2` and full positive jump support, every classical
solution `w ∈ C^2((0, ∞)) ∩ C_b([0, ∞))` of the boundary value problem coincides with
`survivalProb p` throughout `[0, ∞)`. -/
theorem eq_survivalProb_of_isClassicalBVPSolution (p : ModelParams)
    (hnp : p.SatisfiesNetProfit) (hsupp : p.HasFullPositiveSupport) {w : ℝ → ℝ}
    (hw : IsClassicalBVPSolution p w) :
    ∀ u : ℝ, 0 ≤ u → w u = survivalProb p u :=
  unique_isClassicalBVPSolution p hsupp hw (isClassicalBVPSolution_survivalProb p hnp hsupp)

/-- **Existence and uniqueness of the classical BVP solution**: under the net profit condition
`a > σ^2 / 2` and full positive jump support, `survivalProb p` is a classical solution of the
boundary value problem and any classical solution agrees with `survivalProb p` on `[0, ∞)`. -/
theorem existsUniqueOn_isClassicalBVPSolution (p : ModelParams)
    (hnp : p.SatisfiesNetProfit) (hsupp : p.HasFullPositiveSupport) :
    IsClassicalBVPSolution p (survivalProb p) ∧
      ∀ w : ℝ → ℝ, IsClassicalBVPSolution p w → ∀ u : ℝ, 0 ≤ u → w u = survivalProb p u :=
  ⟨isClassicalBVPSolution_survivalProb p hnp hsupp,
    fun _ hw ↦ eq_survivalProb_of_isClassicalBVPSolution p hnp hsupp hw⟩

/-- Concrete benchmark verification: `ModelParams.expStandard` jointly satisfies the net profit
condition and full positive jump support, so `survivalProb ModelParams.expStandard` is the unique
classical `C^2((0, ∞))` solution of the boundary value problem on `[0, ∞)`. -/
theorem isClassicalBVPSolution_survivalProb_expStandard :
    IsClassicalBVPSolution ModelParams.expStandard (survivalProb ModelParams.expStandard) ∧
      ∀ w : ℝ → ℝ, IsClassicalBVPSolution ModelParams.expStandard w →
        ∀ u : ℝ, 0 ≤ u → w u = survivalProb ModelParams.expStandard u :=
  existsUniqueOn_isClassicalBVPSolution ModelParams.expStandard
    ModelParams.satisfiesNetProfit_expStandard ModelParams.hasFullPositiveSupport_expStandard

end Papers.arxiv_2604_02518
