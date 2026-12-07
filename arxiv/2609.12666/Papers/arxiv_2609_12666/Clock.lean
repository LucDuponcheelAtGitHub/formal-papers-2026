module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Vrins, Damiano Brigo, "Exact
   calibration of structural models via time-change", arXiv:2609.12666 (v2),
   https://arxiv.org/abs/2609.12666. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.Probability.Hazard
import TauCeti.Probability.Process.HittingTime
import TauCeti.Topology.Separation.InvFunOn

/-!
# Clocks, Regular Survival Curves, and the Implied Time-Change

This module formalizes the foundational structural-model setup, clock definitions, regularity
conditions, and implied-clock inversion results from Sections 1–2 of Frédéric Vrins and
Damiano Brigo, *Exact calibration of structural models via time-change* (`arXiv:2609.12666v2`),
under standard Lean axioms.

## Main declarations

* **Running infimum and first-passage survival**: `runningInf`, `firstPassageBelow`,
  `barrierFirstPassage`, `survivalProb`, `fptSurvival`, `barrierSurvival`, with pathwise duality
  to `ProbabilityTheory.processRunningMax` and `ProbabilityTheory.levelPassageTime`, stopping-time
  and measurability results, and `fptSurvival_eq_prob_lt_runningInf`,
  `barrierSurvival_eq_prob_lt_runningInf`.
* **Deterministic clocks and time-change invariance**: `IsClockWeak`, `IsClockRate`, `IsClock`,
  the equivalence `isClock_iff_isClockWeak_and_ae_deriv_pos`, `clockTimeChange`, and the
  time-changed running-infimum identity `runningInf_clockTimeChange_eq` /
  `fptSurvival_clockTimeChange_eq`.
* **Implied clocks, regular survival curves, and hazard reconstruction**: `IsImpliedClock`,
  `IsRegularSurvival`, `hazardRate`, `cumHazard`, `AssumptionA1`, null-set pullback under
  monotone/antitone absolutely continuous maps, precomposition invariance
  `IsRegularSurvival.comp_isClock`, inverse absolute continuity
  `IsRegularSurvival.absolutelyContinuousOnInterval_survivalInv` and
  `IsRegularSurvival.ae_hasDerivAt_survivalInv`, and uniqueness/regularity of `impliedClock`.
* **Concrete witness**: `isRegularSurvival_exp_neg_mul`, `isClock_mul`, and
  `exists_regularSurvival_and_impliedClock_witness`.

## Source correspondence

* Frédéric Vrins and Damiano Brigo, *Exact calibration of structural models via time-change*,
  `arXiv:2609.12666v2`, Sections 1–2:
  * First-passage default time and survival probability: `runningInf`, `firstPassageBelow`,
    `barrierFirstPassage`, `survivalProb`, `fptSurvival`, `barrierSurvival`.
  * Deterministic clock and clock rate: `IsClockWeak`, `IsClockRate`, `IsClock`,
    `isClock_iff_isClockWeak_and_ae_deriv_pos`.
  * Time-changed running infimum: `clockTimeChange`, `runningInf_clockTimeChange_eq`,
    `fptSurvival_clockTimeChange_eq`.
  * Implied clock, regular survival function, hazard rate, and standing regularity assumption:
    `IsImpliedClock`, `IsRegularSurvival`, `hazardRate`, `cumHazard`, `AssumptionA1`.
  * Precomposition invariance under a clock: `IsRegularSurvival.comp_isClock`,
    `isRegularSurvival_fptSurvival_clockTimeChange`.
  * Existence, uniqueness, and derivative of the implied clock: `survivalInv`, `impliedClock`,
    `impliedClock_isImpliedClock`, `impliedClock_unique`, `impliedClock_isClock`,
    `impliedClock_ae_deriv_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_12666

/-! ### 1. Running Infimum, First-Passage Time, and Survival Probabilities -/

section FirstPassage

variable {Ω : Type*}

/-- **Running infimum** of a real-valued process `X` up to horizon `t : ℝ≥0`. -/
def runningInf (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sInf ((fun s ↦ X s ω) '' Set.Icc 0 t)

/-- Definitional unfolding of `runningInf`. -/
theorem runningInf_def (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningInf X t ω = sInf ((fun s ↦ X s ω) '' Set.Icc 0 t) := rfl

/-- At time `t = 0`, `runningInf X 0 ω` equals `X 0 ω`. -/
@[simp, grind =]
theorem runningInf_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    runningInf X 0 ω = X 0 ω := by
  simp [runningInf_def]

/-- Relation between `runningInf` and `ProbabilityTheory.processRunningMax` of `-X`. -/
theorem runningInf_eq_neg_processRunningMax_neg (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningInf X t ω = -processRunningMax (fun s ω' ↦ -X s ω') t ω := by
  rw [runningInf_def, processRunningMax_def, ← Real.sInf_neg]
  congr 1
  ext y
  simp only [Set.mem_neg, mem_image]
  constructor
  · rintro ⟨s, hs, hys⟩
    exact ⟨s, hs, by linarith⟩
  · rintro ⟨s, hs, hys⟩
    exact ⟨s, hs, by linarith⟩

/-- On a continuous path, `runningInf X t ω` is attained at some time `s ∈ [0, t]`. -/
theorem exists_mem_Icc_eq_runningInf {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (t : ℝ≥0) :
    ∃ s ∈ Set.Icc 0 t, X s ω = runningInf X t ω := by
  obtain ⟨s, hs, heq⟩ := exists_mem_Icc_eq_processRunningMax
    (X := fun s ω' ↦ -X s ω') hcont.fun_neg t
  refine ⟨s, hs, ?_⟩
  rw [runningInf_eq_neg_processRunningMax_neg, ← heq, neg_neg]

/-- Pointwise bound `runningInf X t ω ≤ X s ω` for `s ∈ [0, t]` on a continuous path. -/
theorem runningInf_le_of_mem_Icc {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) {s t : ℝ≥0} (hs : s ∈ Set.Icc 0 t) :
    runningInf X t ω ≤ X s ω := by
  rw [runningInf_eq_neg_processRunningMax_neg]
  exact neg_le.mp (le_processRunningMax_of_mem_Icc (X := fun s ω' ↦ -X s ω') hcont.fun_neg hs)

/-- Lower-bound characterization `k ≤ runningInf X t ω ↔ ∀ s ∈ [0, t], k ≤ X s ω` on a
continuous path. -/
theorem le_runningInf_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (t : ℝ≥0) (k : ℝ) :
    k ≤ runningInf X t ω ↔ ∀ s ∈ Set.Icc 0 t, k ≤ X s ω := by
  rw [runningInf_eq_neg_processRunningMax_neg, le_neg,
    processRunningMax_le_iff (X := fun s ω' ↦ -X s ω') hcont.fun_neg t (-k)]
  simp only [neg_le_neg_iff]

/-- Strict lower-bound characterization `k < runningInf X t ω ↔ ∀ s ∈ [0, t], k < X s ω` on a
continuous path. -/
theorem lt_runningInf_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (t : ℝ≥0) (k : ℝ) :
    k < runningInf X t ω ↔ ∀ s ∈ Set.Icc 0 t, k < X s ω := by
  refine ⟨fun h s hs ↦ h.trans_le (runningInf_le_of_mem_Icc hcont hs), fun h ↦ ?_⟩
  obtain ⟨s, hs, heq⟩ := exists_mem_Icc_eq_runningInf hcont t
  exact heq ▸ h s hs

/-- `runningInf X t` is Borel measurable whenever every coordinate `X s` is measurable and sample
paths are everywhere continuous. -/
@[fun_prop]
theorem measurable_runningInf {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) (t : ℝ≥0) :
    Measurable (runningInf X t) := by
  have heq : runningInf X t = fun ω ↦ -processRunningMax (fun s ω' ↦ -X s ω') t ω :=
    funext fun ω ↦ runningInf_eq_neg_processRunningMax_neg X t ω
  rw [heq]
  exact (measurable_processRunningMax (fun s ↦ (hmeas s).neg) (fun ω ↦ (hcont ω).fun_neg) t).neg

/-- **First-passage time below a constant level** `k` for a real-valued process `X`. -/
def firstPassageBelow (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  hittingAfter X (Set.Iic k) 0 ω

/-- Definitional unfolding of `firstPassageBelow`. -/
theorem firstPassageBelow_def (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    firstPassageBelow X k ω = hittingAfter X (Set.Iic k) 0 ω := rfl

/-- Relation between `firstPassageBelow` and `ProbabilityTheory.levelPassageTime` of `-X`. -/
theorem firstPassageBelow_eq_levelPassageTime_neg (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    firstPassageBelow X k ω = levelPassageTime (fun t ω' ↦ -X t ω') (-k) ω := by
  classical
  simp only [firstPassageBelow_def, levelPassageTime_def, hittingAfter_def, mem_Iic, mem_Ici,
    neg_le_neg_iff]

/-- Pathwise duality `firstPassageBelow X k ω ≤ t ↔ runningInf X t ω ≤ k` for continuous
paths. -/
theorem firstPassageBelow_le_iff_runningInf_le {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (t : ℝ≥0) (k : ℝ) :
    firstPassageBelow X k ω ≤ t ↔ runningInf X t ω ≤ k := by
  rw [firstPassageBelow_eq_levelPassageTime_neg,
    levelPassageTime_le_iff_le_processRunningMax (X := fun t ω' ↦ -X t ω') hcont.fun_neg t (-k),
    runningInf_eq_neg_processRunningMax_neg, neg_le]

/-- Strict survival equivalence `(t : WithTop ℝ≥0) < firstPassageBelow X k ω ↔
k < runningInf X t ω` for continuous paths. -/
theorem lt_firstPassageBelow_iff_lt_runningInf {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (t : ℝ≥0) (k : ℝ) :
    (t : WithTop ℝ≥0) < firstPassageBelow X k ω ↔ k < runningInf X t ω := by
  rw [← not_le, ← not_le, firstPassageBelow_le_iff_runningInf_le hcont t k]

/-- `firstPassageBelow X k` is an `ℱ`-stopping time for an `ℱ`-adapted process with everywhere
continuous paths. -/
theorem isStoppingTime_firstPassageBelow {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω)) (k : ℝ) :
    IsStoppingTime ℱ (firstPassageBelow X k) :=
  Adapted.isStoppingTime_hittingAfter_of_isClosed hX hcont isClosed_Iic 0

/-- `firstPassageBelow X k` is Borel measurable whenever every coordinate `X t` is measurable and
sample paths are everywhere continuous. -/
@[fun_prop]
theorem measurable_firstPassageBelow {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) (k : ℝ) :
    Measurable (firstPassageBelow X k) := by
  have heq : firstPassageBelow X k = fun ω ↦ levelPassageTime (fun t ω' ↦ -X t ω') (-k) ω :=
    funext fun ω ↦ firstPassageBelow_eq_levelPassageTime_neg X k ω
  rw [heq]
  exact measurable_levelPassageTime (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).fun_neg) (-k)

/-- **First-passage time below a deterministic barrier** `k : ℝ → ℝ` for a process `S`. -/
def barrierFirstPassage (S : ℝ≥0 → Ω → ℝ) (k : ℝ → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  hittingAfter (fun t ω' ↦ S t ω' - k (t : ℝ)) (Set.Iic 0) 0 ω

/-- Definitional unfolding of `barrierFirstPassage`. -/
theorem barrierFirstPassage_def (S : ℝ≥0 → Ω → ℝ) (k : ℝ → ℝ) (ω : Ω) :
    barrierFirstPassage S k ω = hittingAfter (fun t ω' ↦ S t ω' - k (t : ℝ)) (Set.Iic 0) 0 ω :=
  rfl

/-- For a constant barrier `fun _ ↦ c`, `barrierFirstPassage` reduces to `firstPassageBelow`. -/
theorem barrierFirstPassage_const_eq (S : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) :
    barrierFirstPassage S (fun _ ↦ c) ω = firstPassageBelow S c ω := by
  classical
  simp only [barrierFirstPassage_def, firstPassageBelow_def, hittingAfter_def, mem_Iic,
    sub_nonpos]

/-- Strict survival equivalence for `barrierFirstPassage` when `S · ω` is continuous and `k` is
continuous on `[0, ∞)`. -/
theorem lt_barrierFirstPassage_iff {S : ℝ≥0 → Ω → ℝ} {k : ℝ → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) (hk : ContinuousOn k (Set.Ici 0)) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < barrierFirstPassage S k ω ↔
      0 < runningInf (fun s ω' ↦ S s ω' - k (s : ℝ)) t ω := by
  have hk_nn : Continuous (fun s : ℝ≥0 ↦ k (s : ℝ)) :=
    hk.comp_continuous NNReal.continuous_coe fun s ↦ s.coe_nonneg
  exact lt_firstPassageBelow_iff_lt_runningInf
    (X := fun s ω' ↦ S s ω' - k (s : ℝ)) (hS.fun_sub hk_nn) t 0

/-- **Survival probability curve** `P.real {ω | t < τ ω}` of an extended stopping time `τ` at
nonnegative real times (clamped at `0` via `Real.toNNReal`). -/
def survivalProb {mΩ : MeasurableSpace Ω} (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (t : ℝ) : ℝ :=
  P.real {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω}

/-- Definitional unfolding of `survivalProb`. -/
theorem survivalProb_def {mΩ : MeasurableSpace Ω} (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ) :
    survivalProb P τ t = P.real {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω} := rfl

/-- **Latent first-passage survival probability** `P(τ_k^X > t)` below constant threshold `k`. -/
def fptSurvival {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (k t : ℝ) : ℝ :=
  survivalProb P (firstPassageBelow X k) t

/-- Definitional unfolding of `fptSurvival`. -/
theorem fptSurvival_def {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (k t : ℝ) :
    fptSurvival P X k t = survivalProb P (firstPassageBelow X k) t := rfl

/-- **Barrier first-passage survival probability** `P(τ > t)` below deterministic barrier `k`. -/
def barrierSurvival {mΩ : MeasurableSpace Ω} (P : Measure Ω) (S : ℝ≥0 → Ω → ℝ) (k : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  survivalProb P (barrierFirstPassage S k) t

/-- Definitional unfolding of `barrierSurvival`. -/
theorem barrierSurvival_def {mΩ : MeasurableSpace Ω} (P : Measure Ω) (S : ℝ≥0 → Ω → ℝ)
    (k : ℝ → ℝ) (t : ℝ) :
    barrierSurvival P S k t = survivalProb P (barrierFirstPassage S k) t := rfl

/-- For almost surely continuous paths and `0 ≤ t`, `fptSurvival` equals the probability that the
running infimum strictly exceeds `k`. -/
theorem fptSurvival_eq_prob_lt_runningInf {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P X k t = P.real {ω | k < runningInf X ⟨t, ht⟩ ω} := by
  have htn : t.toNNReal = ⟨t, ht⟩ := Real.toNNReal_of_nonneg ht
  rw [fptSurvival_def, survivalProb_def, htn]
  refine measureReal_congr ?_
  filter_upwards [hcont] with ω hω
  exact lt_firstPassageBelow_iff_lt_runningInf hω ⟨t, ht⟩ k

/-- For a probability measure and almost surely continuous paths starting strictly above `k`, the
first-passage survival at `t = 0` equals `1`. -/
theorem fptSurvival_zero_eq_one {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) {k : ℝ}
    (h0 : ∀ᵐ ω ∂P, k < X 0 ω) :
    fptSurvival P X k 0 = 1 := by
  rw [fptSurvival_eq_prob_lt_runningInf hcont k le_rfl]
  have heq : {ω | k < runningInf X ⟨0, le_rfl⟩ ω} =ᵐ[P] (Set.univ : Set Ω) := by
    filter_upwards [h0] with ω hω
    refine ⟨fun _ ↦ mem_univ ω, fun _ ↦ ?_⟩
    change k < runningInf X 0 ω
    rw [runningInf_zero]
    exact hω
  rw [measureReal_congr heq, probReal_univ]

/-- For almost surely continuous paths `S` and a continuous barrier `k` on `[0, ∞)`,
`barrierSurvival` equals the probability that the running infimum of `S - k` is strictly
positive. -/
theorem barrierSurvival_eq_prob_lt_runningInf {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : ℝ≥0 → Ω → ℝ} {k : ℝ → ℝ} (hS : ∀ᵐ ω ∂P, Continuous (S · ω))
    (hk : ContinuousOn k (Set.Ici 0)) (t : ℝ) :
    barrierSurvival P S k t =
      P.real {ω | 0 < runningInf (fun s ω' ↦ S s ω' - k (s : ℝ)) t.toNNReal ω} := by
  rw [barrierSurvival_def, survivalProb_def]
  refine measureReal_congr ?_
  filter_upwards [hS] with ω hω
  exact lt_barrierFirstPassage_iff hω hk t.toNNReal

end FirstPassage

/-! ### 2. Deterministic Clocks and Time-Changed Running Infima -/

section Clocks

/-- **Weak clock predicate**: `Θ 0 = 0`, strictly increasing on `[0, ∞)`, divergent to `+∞`,
and absolutely continuous on every compact interval `[0, T]`. -/
def IsClockWeak (Θ : ℝ → ℝ) : Prop :=
  Θ 0 = 0 ∧ StrictMonoOn Θ (Set.Ici 0) ∧ Tendsto Θ atTop atTop ∧
    ∀ T ≥ 0, AbsolutelyContinuousOnInterval Θ 0 T

/-- Characterization of `IsClockWeak`. -/
theorem isClockWeak_iff (Θ : ℝ → ℝ) :
    IsClockWeak Θ ↔
      Θ 0 = 0 ∧ StrictMonoOn Θ (Set.Ici 0) ∧ Tendsto Θ atTop atTop ∧
        ∀ T ≥ 0, AbsolutelyContinuousOnInterval Θ 0 T := Iff.rfl

/-- **Clock rate predicate**: locally integrable on `[0, ∞)`, strictly positive almost everywhere
on `(0, ∞)`, with divergent integral at `+∞`. -/
def IsClockRate (θ : ℝ → ℝ) : Prop :=
  (∀ T ≥ 0, IntervalIntegrable θ volume 0 T) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), 0 < θ s) ∧
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop

/-- Characterization of `IsClockRate`. -/
theorem isClockRate_iff (θ : ℝ → ℝ) :
    IsClockRate θ ↔
      (∀ T ≥ 0, IntervalIntegrable θ volume 0 T) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), 0 < θ s) ∧
        Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop := Iff.rfl

/-- **Deterministic clock**: an indefinite integral of a `IsClockRate` density on `[0, ∞)`. -/
def IsClock (Θ : ℝ → ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, IsClockRate θ ∧ ∀ t ≥ 0, Θ t = ∫ s in (0 : ℝ)..t, θ s

/-- Characterization of `IsClock`. -/
theorem isClock_iff (Θ : ℝ → ℝ) :
    IsClock Θ ↔ ∃ θ : ℝ → ℝ, IsClockRate θ ∧ ∀ t ≥ 0, Θ t = ∫ s in (0 : ℝ)..t, θ s := Iff.rfl

private theorem setIntegral_Ioc_pos_of_ae_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntegrableOn f (Set.Ioc a b) volume)
    (hf_pos : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), 0 < f x) :
    0 < ∫ x in Set.Ioc a b, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.mono hf_pos fun _ h ↦ h.le)
    hf_int]
  have hae : ∀ᵐ x ∂volume, x ∈ Set.Ioc a b → 0 < f x :=
    (ae_restrict_iff' measurableSet_Ioc).mp hf_pos
  have hsupp : Function.support f ∩ Set.Ioc a b =ᵐ[volume] Set.Ioc a b := by
    filter_upwards [hae] with x hx
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Function.mem_support.mpr (hx h).ne', h⟩⟩
  rw [measure_congr hsupp, Real.volume_Ioc, ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

private theorem ae_Ioi_of_forall_Ioo {P : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) ((n : ℝ) + 1))), P t) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), P t := by
  have heq : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext s
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_gt s; ⟨n, hs, by linarith⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
  rw [ae_restrict_iff' measurableSet_Ioi, heq]
  have hnull : ∀ n : ℕ, volume {t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) + 1) | ¬P t} = 0 := by
    intro n
    have hn := (ae_restrict_iff' measurableSet_Ioo).mp (h n)
    rw [ae_iff] at hn
    simpa only [not_imp] using hn
  have hU := measure_iUnion_null hnull
  rw [measure_eq_zero_iff_ae_notMem] at hU
  filter_upwards [hU] with t ht hmem
  rw [mem_iUnion] at hmem
  obtain ⟨n, hn⟩ := hmem
  by_contra hP
  exact ht (mem_iUnion.mpr ⟨n, ⟨hn, hP⟩⟩)

private theorem continuousOn_Ici_of_ac {f : ℝ → ℝ}
    (hac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval f 0 T) :
    ContinuousOn f (Set.Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hc : ContinuousOn f (Set.Icc 0 (t + 1)) := by
    simpa only [uIcc_of_le hT] using (hac (t + 1) hT).continuousOn
  refine (hc.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  have hmem : Set.Ico 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [show Set.Ico 0 (t + 1) = Set.Ici 0 ∩ Set.Iio (t + 1) by ext x; simp]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  exact mem_of_superset hmem Set.Ico_subset_Icc_self

private theorem ae_differentiableAt_Ioi_of_ac {f : ℝ → ℝ}
    (hac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval f 0 T) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), DifferentiableAt ℝ f s := by
  refine ae_Ioi_of_forall_Ioo fun n ↦ ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(hac ((n : ℝ) + 1) hn).ae_differentiableAt] with s hs hmem
  exact hs (uIcc_of_le hn ▸ Ioo_subset_Icc_self hmem)

/-- **Characterization of clocks**: `Θ` is a clock if and only if it satisfies `IsClockWeak`
and has strictly positive derivative almost everywhere on `(0, ∞)`. -/
theorem isClock_iff_isClockWeak_and_ae_deriv_pos {Θ : ℝ → ℝ} :
    IsClock Θ ↔ IsClockWeak Θ ∧ ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), 0 < deriv Θ s := by
  constructor
  · rintro ⟨θ, ⟨hθ_int, hθ_pos, hθ_top⟩, hΘ_eq⟩
    have hΘ_zero : Θ 0 = 0 := by simp [hΘ_eq 0 le_rfl]
    have hΘ_ac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval Θ 0 T := fun T hT ↦ by
      have hac := (hθ_int T hT).absolutelyContinuousOnInterval_intervalIntegral
        (c := 0) left_mem_uIcc
      refine hac.congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht
      exact (hΘ_eq t ht.1).symm
    have hΘ_top : Tendsto Θ atTop atTop :=
      hθ_top.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (hΘ_eq t ht).symm)
    have hΘ_mono : StrictMonoOn Θ (Set.Ici 0) := fun x hx y hy hxy ↦ by
      rw [mem_Ici] at hx hy
      rw [hΘ_eq x hx, hΘ_eq y hy, ← sub_pos,
        intervalIntegral.integral_interval_sub_left (hθ_int y hy) (hθ_int x hx),
        intervalIntegral.integral_of_le hxy.le]
      have hsub : Set.Ioc x y ⊆ Set.Ioi 0 := fun s hs ↦ hx.trans_lt hs.1
      have hpos_ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc x y)), 0 < θ s :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hθ_pos
      have hint_ioc : IntegrableOn θ (Set.Ioc x y) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp
          ((hθ_int y hy).mono_set (by
            rw [uIcc_of_le hxy.le, uIcc_of_le hy]
            exact Icc_subset_Icc hx le_rfl))
      exact setIntegral_Ioc_pos_of_ae_pos hxy hint_ioc hpos_ioc
    have hae_deriv_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), deriv Θ s = θ s := by
      refine ae_Ioi_of_forall_Ioo fun n ↦ ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(hθ_int ((n : ℝ) + 1) hn).ae_hasDerivAt_integral] with s hs hmem
      have hd := hs (uIcc_of_le hn ▸ Ioo_subset_Icc_self hmem) 0 left_mem_uIcc
      have hcon : (fun r ↦ ∫ u in (0 : ℝ)..r, θ u) =ᶠ[𝓝 s] Θ := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
        exact (hΘ_eq r hr.1.le).symm
      exact (hd.congr_of_eventuallyEq hcon.symm).deriv
    refine ⟨⟨hΘ_zero, hΘ_mono, hΘ_top, hΘ_ac⟩, ?_⟩
    filter_upwards [hθ_pos, hae_deriv_eq] with s hs heq
    rwa [heq]
  · rintro ⟨⟨hΘ_zero, _, hΘ_top, hΘ_ac⟩, hpos⟩
    refine ⟨deriv Θ, ⟨fun T hT ↦ (hΘ_ac T hT).intervalIntegrable_deriv, hpos, ?_⟩,
      fun t ht ↦ ?_⟩
    · refine hΘ_top.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
      dsimp only
      rw [(hΘ_ac t ht).integral_deriv_eq_sub, hΘ_zero, sub_zero]
    · rw [(hΘ_ac t ht).integral_deriv_eq_sub, hΘ_zero, sub_zero]

/-- A clock satisfies `IsClockWeak`. -/
theorem IsClock.isClockWeak {Θ : ℝ → ℝ} (hΘ : IsClock Θ) : IsClockWeak Θ :=
  (isClock_iff_isClockWeak_and_ae_deriv_pos.mp hΘ).1

/-- A clock is differentiable almost everywhere on `(0, ∞)`. -/
theorem IsClock.ae_hasDerivAt {Θ : ℝ → ℝ} (hΘ : IsClock Θ) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), HasDerivAt Θ (deriv Θ s) s :=
  (ae_differentiableAt_Ioi_of_ac hΘ.isClockWeak.2.2.2).mono fun _ h ↦ h.hasDerivAt

/-- A clock has strictly positive derivative almost everywhere on `(0, ∞)`. -/
theorem IsClock.ae_deriv_pos {Θ : ℝ → ℝ} (hΘ : IsClock Θ) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), 0 < deriv Θ s :=
  (isClock_iff_isClockWeak_and_ae_deriv_pos.mp hΘ).2

/-- A weak clock is nonnegative on `[0, ∞)`. -/
theorem IsClockWeak.nonneg {Θ : ℝ → ℝ} (hΘ : IsClockWeak Θ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Θ t :=
  hΘ.1 ▸ hΘ.2.1.monotoneOn self_mem_Ici ht ht

/-- A clock is nonnegative on `[0, ∞)`. -/
theorem IsClock.nonneg {Θ : ℝ → ℝ} (hΘ : IsClock Θ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Θ t :=
  hΘ.isClockWeak.nonneg ht

/-- A weak clock is strictly positive on `(0, ∞)`. -/
theorem IsClockWeak.pos {Θ : ℝ → ℝ} (hΘ : IsClockWeak Θ) {t : ℝ} (ht : 0 < t) : 0 < Θ t :=
  hΘ.1 ▸ hΘ.2.1 self_mem_Ici ht.le ht

/-- A clock is strictly positive on `(0, ∞)`. -/
theorem IsClock.pos {Θ : ℝ → ℝ} (hΘ : IsClock Θ) {t : ℝ} (ht : 0 < t) : 0 < Θ t :=
  hΘ.isClockWeak.pos ht

/-- A weak clock is continuous on `[0, ∞)`. -/
theorem IsClockWeak.continuousOn {Θ : ℝ → ℝ} (hΘ : IsClockWeak Θ) :
    ContinuousOn Θ (Set.Ici 0) :=
  continuousOn_Ici_of_ac hΘ.2.2.2

/-- A clock is continuous on `[0, ∞)`. -/
theorem IsClock.continuousOn {Θ : ℝ → ℝ} (hΘ : IsClock Θ) :
    ContinuousOn Θ (Set.Ici 0) :=
  hΘ.isClockWeak.continuousOn

/-- The derivative of a clock is interval integrable on `[0, T]` for every `T ≥ 0`. -/
theorem IsClock.intervalIntegrable_deriv {Θ : ℝ → ℝ} (hΘ : IsClock Θ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (deriv Θ) volume 0 T :=
  (hΘ.isClockWeak.2.2.2 T hT).intervalIntegrable_deriv

/-- **Time-changed process** `X^Θ_t(ω) = X_{Θ(t)}(ω)` (using `(Θ t).toNNReal` on `ℝ≥0`). -/
def clockTimeChange {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Θ : ℝ → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ X (Θ (t : ℝ)).toNNReal ω

/-- Definitional unfolding of `clockTimeChange`. -/
theorem clockTimeChange_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Θ : ℝ → ℝ) :
    clockTimeChange X Θ = fun (t : ℝ≥0) ω ↦ X (Θ (t : ℝ)).toNNReal ω := rfl

/-- Pointwise evaluation of `clockTimeChange`. -/
@[simp, grind =]
theorem clockTimeChange_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Θ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    clockTimeChange X Θ t ω = X (Θ (t : ℝ)).toNNReal ω := rfl

/-- **Time-changed running infimum identity**: if `Θ 0 = 0`, `Θ` is continuous and monotone on
`[0, ∞)`, then `(X^Θ)` up to `t` has the same running infimum as `X` up to `Θ(t)`. -/
theorem runningInf_clockTimeChange_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {Θ : ℝ → ℝ}
    (h0 : Θ 0 = 0) (hcont : ContinuousOn Θ (Set.Ici 0)) (hmono : MonotoneOn Θ (Set.Ici 0))
    (t : ℝ≥0) (ω : Ω) :
    runningInf (clockTimeChange X Θ) t ω = runningInf X (Θ (t : ℝ)).toNNReal ω := by
  have hΘt_nonneg : 0 ≤ Θ (t : ℝ) := h0 ▸ hmono self_mem_Ici t.coe_nonneg t.coe_nonneg
  have himg : (fun s : ℝ≥0 ↦ (Θ (s : ℝ)).toNNReal) '' Set.Icc 0 t =
      Set.Icc 0 (Θ (t : ℝ)).toNNReal := by
    ext u
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨bot_le, Real.toNNReal_le_toNNReal
        (hmono s.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.mpr hs.2))⟩
    · intro hu
      have hu_mem : (u : ℝ) ∈ Set.Icc (Θ 0) (Θ (t : ℝ)) := by
        rw [h0]
        refine ⟨u.coe_nonneg, ?_⟩
        simpa only [Real.coe_toNNReal _ hΘt_nonneg] using NNReal.coe_le_coe.mpr hu.2
      obtain ⟨s_real, hs_mem, hs_eq⟩ := intermediate_value_Icc t.coe_nonneg
        (hcont.mono Icc_subset_Ici_self) hu_mem
      refine ⟨⟨s_real, hs_mem.1⟩, ⟨bot_le, hs_mem.2⟩, ?_⟩
      ext
      change ((Θ s_real).toNNReal : ℝ) = u
      rw [hs_eq, Real.coe_toNNReal _ u.coe_nonneg]
  rw [runningInf_def, runningInf_def]
  congr 1
  calc
    (fun s ↦ clockTimeChange X Θ s ω) '' Set.Icc 0 t
        = (fun r ↦ X r ω) '' ((fun s : ℝ≥0 ↦ (Θ (s : ℝ)).toNNReal) '' Set.Icc 0 t) := by
          rw [Set.image_image]
          rfl
    _ = (fun r ↦ X r ω) '' Set.Icc 0 (Θ (t : ℝ)).toNNReal := by rw [himg]

/-- Time-changed running infimum identity for a weak clock. -/
theorem IsClockWeak.runningInf_clockTimeChange_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {Θ : ℝ → ℝ}
    (hΘ : IsClockWeak Θ) (t : ℝ≥0) (ω : Ω) :
    runningInf (clockTimeChange X Θ) t ω = runningInf X (Θ (t : ℝ)).toNNReal ω :=
  Papers.arxiv_2609_12666.runningInf_clockTimeChange_eq X hΘ.1 hΘ.continuousOn
    hΘ.2.1.monotoneOn t ω

/-- Time-changed running infimum identity for a clock. -/
theorem IsClock.runningInf_clockTimeChange_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {Θ : ℝ → ℝ}
    (hΘ : IsClock Θ) (t : ℝ≥0) (ω : Ω) :
    runningInf (clockTimeChange X Θ) t ω = runningInf X (Θ (t : ℝ)).toNNReal ω :=
  hΘ.isClockWeak.runningInf_clockTimeChange_eq X t ω

/-- **Time-change survival formula**: for almost surely continuous paths `X` and a continuous
monotone time-change `Θ` with `Θ 0 = 0`, `fptSurvival P (clockTimeChange X Θ) k t =
fptSurvival P X k (Θ t)` for all `t ≥ 0`. -/
theorem fptSurvival_clockTimeChange_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {Θ : ℝ → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (h0 : Θ 0 = 0) (hcontΘ : ContinuousOn Θ (Set.Ici 0)) (hmono : MonotoneOn Θ (Set.Ici 0))
    (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fptSurvival P (clockTimeChange X Θ) k t = fptSurvival P X k (Θ t) := by
  have hΘ_nonneg : 0 ≤ Θ t := h0 ▸ hmono self_mem_Ici ht ht
  have hcont_tc : ∀ᵐ ω ∂P, Continuous (clockTimeChange X Θ · ω) := by
    filter_upwards [hcont] with ω hω
    have hΘ_nn : Continuous (fun s : ℝ≥0 ↦ (Θ (s : ℝ)).toNNReal) :=
      continuous_real_toNNReal.comp
        (hcontΘ.comp_continuous NNReal.continuous_coe fun s ↦ s.coe_nonneg)
    exact hω.comp hΘ_nn
  rw [fptSurvival_eq_prob_lt_runningInf hcont_tc k ht,
    fptSurvival_eq_prob_lt_runningInf hcont k hΘ_nonneg]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [runningInf_clockTimeChange_eq X h0 hcontΘ hmono ⟨t, ht⟩ ω,
    show (⟨Θ t, hΘ_nonneg⟩ : ℝ≥0) = (Θ t).toNNReal from (Real.toNNReal_of_nonneg hΘ_nonneg).symm]
  rfl

end Clocks

/-! ### 3. Implied Clock, Regular Survival Functions, Hazard Rate, and Inversion -/

section RegularSurvival

/-- **Implied clock relation**: `Θ` calibrates the latent curve `G_X` to the target curve `G`
if `G_X (Θ t) = G t` for all `t ≥ 0`. -/
def IsImpliedClock (G G_X Θ : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, G_X (Θ t) = G t

/-- Characterization of `IsImpliedClock`. -/
@[simp, grind =]
theorem isImpliedClock_iff (G G_X Θ : ℝ → ℝ) :
    IsImpliedClock G G_X Θ ↔ ∀ t ≥ 0, G_X (Θ t) = G t := Iff.rfl

/-- **Regular survival function**: `G : [0, ∞) → (0, 1]` with `G 0 = 1`, `G(t) → 0` as
`t → ∞`, absolutely continuous on every compact interval `[0, T]`, and `deriv G t < 0` almost
everywhere on `(0, ∞)`. -/
def IsRegularSurvival (G : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, G t ∈ Set.Ioc 0 1) ∧ G 0 = 1 ∧ Tendsto G atTop (𝓝 0) ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval G 0 T) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), deriv G t < 0)

/-- Characterization of `IsRegularSurvival`. -/
theorem isRegularSurvival_iff (G : ℝ → ℝ) :
    IsRegularSurvival G ↔
      (∀ t ≥ 0, G t ∈ Set.Ioc 0 1) ∧ G 0 = 1 ∧ Tendsto G atTop (𝓝 0) ∧
        (∀ T ≥ 0, AbsolutelyContinuousOnInterval G 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), deriv G t < 0) := Iff.rfl

/-- Positivity of a regular survival function on `[0, ∞)`. -/
theorem IsRegularSurvival.pos {G : ℝ → ℝ} (hG : IsRegularSurvival G) {t : ℝ} (ht : 0 ≤ t) :
    0 < G t :=
  (hG.1 t ht).1

/-- Upper bound `G t ≤ 1` for a regular survival function on `[0, ∞)`. -/
theorem IsRegularSurvival.le_one {G : ℝ → ℝ} (hG : IsRegularSurvival G) {t : ℝ} (ht : 0 ≤ t) :
    G t ≤ 1 :=
  (hG.1 t ht).2

/-- Continuity of a regular survival function on `[0, ∞)`. -/
theorem IsRegularSurvival.continuousOn {G : ℝ → ℝ} (hG : IsRegularSurvival G) :
    ContinuousOn G (Set.Ici 0) :=
  continuousOn_Ici_of_ac hG.2.2.2.1

/-- Strict antitonicity of a regular survival function on `[0, ∞)`. -/
theorem IsRegularSurvival.strictAntiOn {G : ℝ → ℝ} (hG : IsRegularSurvival G) :
    StrictAntiOn G (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  have hac : AbsolutelyContinuousOnInterval G x y :=
    (hG.2.2.2.1 y hy).mono
      (by rw [uIcc_of_le hxy.le, uIcc_of_le hy]; exact Icc_subset_Icc hx le_rfl)
  have hsub : G x - G y = ∫ t in Set.Ioc x y, -deriv G t := by
    have hftc := hac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hxy.le] at hftc
    rw [integral_neg, hftc, neg_sub]
  rw [← sub_pos, hsub]
  have hsub_ioi : Set.Ioc x y ⊆ Set.Ioi 0 := fun s hs ↦ hx.trans_lt hs.1
  have hpos_ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc x y)), 0 < -deriv G s :=
    Filter.Eventually.mono (ae_mono (Measure.restrict_mono hsub_ioi le_rfl) hG.2.2.2.2)
      fun _ h ↦ neg_pos.mpr h
  have hint_ioc : IntegrableOn (fun s ↦ -deriv G s) (Set.Ioc x y) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp hac.intervalIntegrable_deriv.neg
  exact setIntegral_Ioc_pos_of_ae_pos hxy hint_ioc hpos_ioc

/-- Strict upper bound `G t < 1` for `0 < t`. -/
theorem IsRegularSurvival.lt_one_of_pos {G : ℝ → ℝ} (hG : IsRegularSurvival G) {t : ℝ}
    (ht : 0 < t) :
    G t < 1 :=
  hG.2.1 ▸ hG.strictAntiOn self_mem_Ici ht.le ht

/-- A regular survival function maps `[0, ∞)` onto `(0, 1]`. -/
theorem IsRegularSurvival.range_eq_Ioc {G : ℝ → ℝ} (hG : IsRegularSurvival G) :
    G '' Set.Ici 0 = Set.Ioc 0 1 := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact hG.1 t ht
  · intro hy
    rcases hy.2.eq_or_lt with rfl | hylt
    · exact ⟨0, self_mem_Ici, hG.2.1⟩
    · obtain ⟨T, hT⟩ := ((hG.2.2.1.eventually (eventually_lt_nhds hy.1)).and
        (eventually_ge_atTop 0)).exists
      have hmem : y ∈ Set.Icc (G T) (G 0) := ⟨hT.1.le, hG.2.1.symm ▸ hylt.le⟩
      obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc' hT.2
        (hG.continuousOn.mono Icc_subset_Ici_self) hmem
      exact ⟨t, ht.1, hGt⟩

/-- A regular survival function is differentiable almost everywhere on `(0, ∞)`. -/
theorem IsRegularSurvival.ae_hasDerivAt {G : ℝ → ℝ} (hG : IsRegularSurvival G) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), HasDerivAt G (deriv G t) t :=
  (ae_differentiableAt_Ioi_of_ac hG.2.2.2.1).mono fun _ h ↦ h.hasDerivAt

/-- Congruence of `IsRegularSurvival` on `[0, ∞)`. -/
theorem IsRegularSurvival.congr_Ici {G₁ G₂ : ℝ → ℝ} (hG₁ : IsRegularSurvival G₁)
    (heq : Set.EqOn G₁ G₂ (Set.Ici 0)) :
    IsRegularSurvival G₂ := by
  refine ⟨fun t ht ↦ heq ht ▸ hG₁.1 t ht, heq self_mem_Ici ▸ hG₁.2.1,
    hG₁.2.2.1.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ heq ht),
    fun T hT ↦ (hG₁.2.2.2.1 T hT).congr fun t ht ↦ heq (uIcc_of_le hT ▸ ht).1, ?_⟩
  filter_upwards [hG₁.2.2.2.2, ae_restrict_mem measurableSet_Ioi] with t ht hmem
  have hloc : G₁ =ᶠ[𝓝 t] G₂ :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hmem) fun s hs ↦ heq (le_of_lt hs)
  rwa [← hloc.deriv_eq]

/-- **Hazard rate** `h(t) = -G'(t) / G(t)` associated with a survival curve `G`. -/
def hazardRate (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv G t / G t

/-- Definitional unfolding of `hazardRate`. -/
theorem hazardRate_def (G : ℝ → ℝ) (t : ℝ) :
    hazardRate G t = -deriv G t / G t := rfl

/-- **Cumulative hazard** `H(t) = ∫ s in 0..t, h(s)` associated with a survival curve `G`. -/
def cumHazard (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, hazardRate G s

/-- Definitional unfolding of `cumHazard`. -/
theorem cumHazard_def (G : ℝ → ℝ) (t : ℝ) :
    cumHazard G t = ∫ s in (0 : ℝ)..t, hazardRate G s := rfl

private theorem hazard_reconstruction {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (hazardRate G) volume 0 t ∧ G t = Real.exp (-cumHazard G t) := by
  have hderiv : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt G (-(-deriv G s)) s := by
    have hd := (hG.2.2.2.1 t ht).ae_differentiableAt
    filter_upwards [hd] with s hs hmem
    simpa only [neg_neg] using (hs (uIoc_subset_uIcc hmem)).hasDerivAt
  have hpos : ∀ s ∈ uIcc 0 t, 0 < G s := fun s hs ↦
    hG.pos (uIcc_of_le ht ▸ hs).1
  have hsurv := TauCeti.Probability.survival_eq_exp_integral_hazard (hG.2.2.2.1 t ht) hpos hderiv
  simp only [hG.2.1, one_mul] at hsurv
  exact hsurv

/-- The hazard rate of a regular survival function is interval integrable on `[0, T]` for every
`T ≥ 0`. -/
theorem IsRegularSurvival.intervalIntegrable_hazardRate {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (hazardRate G) volume 0 T :=
  (hazard_reconstruction hG hT).1

/-- The hazard rate of a regular survival function is strictly positive almost everywhere on
`(0, ∞)`. -/
theorem IsRegularSurvival.ae_hazardRate_pos {G : ℝ → ℝ} (hG : IsRegularSurvival G) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), 0 < hazardRate G s := by
  filter_upwards [hG.2.2.2.2, ae_restrict_mem measurableSet_Ioi] with s hs hmem
  exact div_pos (neg_pos.mpr hs) (hG.pos (le_of_lt hmem))

/-- **Hazard reconstruction**: `G t = exp (-cumHazard G t)` for every `t ≥ 0`. -/
theorem IsRegularSurvival.eq_exp_neg_cumHazard {G : ℝ → ℝ} (hG : IsRegularSurvival G)
    {t : ℝ} (ht : 0 ≤ t) :
    G t = Real.exp (-cumHazard G t) :=
  (hazard_reconstruction hG ht).2

/-- Almost everywhere on `(0, ∞)`, `-deriv G s = hazardRate G s * G s`. -/
theorem IsRegularSurvival.ae_neg_deriv_eq_hazardRate_mul {G : ℝ → ℝ}
    (hG : IsRegularSurvival G) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), -deriv G s = hazardRate G s * G s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hmem
  rw [hazardRate_def, div_mul_cancel₀ _ (hG.pos (le_of_lt hmem)).ne']

/-- **Standing regularity assumption**: both target curve `G` and latent survival curve `G_X` are
regular survival functions. -/
def AssumptionA1 (G G_X : ℝ → ℝ) : Prop :=
  IsRegularSurvival G ∧ IsRegularSurvival G_X

/-- Characterization of `AssumptionA1`. -/
theorem assumptionA1_iff (G G_X : ℝ → ℝ) :
    AssumptionA1 G G_X ↔ IsRegularSurvival G ∧ IsRegularSurvival G_X := Iff.rfl

/-! #### Null-set pullback under monotone and antitone absolutely continuous maps -/

/-- **Null-set pullback for monotone AC maps**: if `Φ` is monotone and AC on `[a, b]` with
`deriv Φ > 0` a.e. on `(a, b)`, then the preimage in `[a, b]` of any Lebesgue null set has
Lebesgue measure zero. -/
theorem measure_preimage_eq_zero_of_absolutelyContinuousOnInterval_monotoneOn
    {Φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hΦ : AbsolutelyContinuousOnInterval Φ a b)
    (hmono : MonotoneOn Φ (Set.Icc a b))
    (hpos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < deriv Φ t)
    {N : Set ℝ} (hN : volume N = 0) :
    volume {t ∈ Set.Icc a b | Φ t ∈ N} = 0 := by
  obtain ⟨N₀, hNN₀, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null hN
  have hsub : {t ∈ Set.Icc a b | Φ t ∈ N} ⊆ {t ∈ Set.Icc a b | Φ t ∈ N₀} :=
    fun _ ht ↦ ⟨ht.1, hNN₀ ht.2⟩
  refine measure_mono_null hsub ?_
  let μ := volume.restrict (Set.Icc a b)
  let ν := μ.withDensity (fun t ↦ ENNReal.ofReal (deriv Φ t))
  have hmap := hΦ.map_withDensity_deriv_of_monotoneOn hab hmono
  have hΦμ : AEMeasurable Φ μ := by
    refine ContinuousOn.aemeasurable ?_ measurableSet_Icc
    simpa only [uIcc_of_le hab] using hΦ.continuousOn
  have hΦν : AEMeasurable Φ ν := hΦμ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hν_pre : ν (Φ ⁻¹' N₀) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hΦν hN₀_meas, hmap,
      Measure.restrict_apply hN₀_meas]
    exact measure_mono_null inter_subset_left hN₀_null
  obtain ⟨g, hg_meas, hΦg⟩ := hΦμ
  have hpre_eq : Φ ⁻¹' N₀ =ᵐ[μ] g ⁻¹' N₀ := by
    filter_upwards [hΦg] with t ht
    simp [ht]
  have hΦg_ν : Φ =ᵐ[ν] g := by
    rw [EventuallyEq, ae_iff] at hΦg ⊢
    exact withDensity_absolutelyContinuous _ _ hΦg
  have hpre_ν : Φ ⁻¹' N₀ =ᵐ[ν] g ⁻¹' N₀ := by
    filter_upwards [hΦg_ν] with t ht
    simp [ht]
  have hν_g : ν (g ⁻¹' N₀) = 0 := by rwa [← measure_congr hpre_ν]
  have hlin : ∫⁻ t in g ⁻¹' N₀, ENNReal.ofReal (deriv Φ t) ∂μ = 0 := by
    rwa [← withDensity_apply _ (hg_meas hN₀_meas)]
  have hzero_ae : ∀ᵐ t ∂(μ.restrict (g ⁻¹' N₀)), ENNReal.ofReal (deriv Φ t) = 0 :=
    (lintegral_eq_zero_iff' (measurable_deriv Φ).ennreal_ofReal.aemeasurable).mp hlin
  have hpos_μ : ∀ᵐ t ∂μ, 0 < deriv Φ t := by
    rwa [show μ = volume.restrict (Set.Ioo a b) from
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm]
  have hpos_res : ∀ᵐ t ∂(μ.restrict (g ⁻¹' N₀)), 0 < deriv Φ t :=
    ae_mono Measure.restrict_le_self hpos_μ
  have hμ_g : μ (g ⁻¹' N₀) = 0 := by
    rw [← Measure.restrict_apply_univ (g ⁻¹' N₀)]
    have hbot : ∀ᵐ t ∂(μ.restrict (g ⁻¹' N₀)), False := by
      filter_upwards [hzero_ae, hpos_res] with t ht0 htpos
      exact (ENNReal.ofReal_pos.mpr htpos).ne' ht0
    simpa [ae_iff] using hbot
  have hμ_Φ : μ (Φ ⁻¹' N₀) = 0 := (measure_congr hpre_eq).trans hμ_g
  rw [Measure.restrict_apply' measurableSet_Icc, inter_comm] at hμ_Φ
  exact hμ_Φ

/-- **Null-set pullback for antitone AC maps**: if `Φ` is antitone and AC on `[a, b]` with
`deriv Φ < 0` a.e. on `(a, b)`, then the preimage in `[a, b]` of any Lebesgue null set has
Lebesgue measure zero. -/
theorem measure_preimage_eq_zero_of_absolutelyContinuousOnInterval_antitoneOn
    {Φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hΦ : AbsolutelyContinuousOnInterval Φ a b)
    (hanti : AntitoneOn Φ (Set.Icc a b))
    (hneg : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), deriv Φ t < 0)
    {N : Set ℝ} (hN : volume N = 0) :
    volume {t ∈ Set.Icc a b | Φ t ∈ N} = 0 := by
  obtain ⟨N₀, hNN₀, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null hN
  let negN₀ : Set ℝ := Neg.neg ⁻¹' N₀
  have hnegN₀ : volume negN₀ = 0 := by
    dsimp only [negN₀]
    rw [← Measure.map_apply measurable_neg hN₀_meas, Measure.map_neg_eq_self]
    exact hN₀_null
  have hpos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < deriv (-Φ) t := by
    filter_upwards [hneg] with t ht
    rw [deriv.neg]
    exact neg_pos.mpr ht
  have hres := measure_preimage_eq_zero_of_absolutelyContinuousOnInterval_monotoneOn hab
    hΦ.neg hanti.neg hpos hnegN₀
  refine measure_mono_null
    (fun t ht ↦ show t ∈ Set.Icc a b ∧ (-Φ) t ∈ negN₀ from ⟨ht.1, ?_⟩) hres
  change -(-Φ t) ∈ N₀
  rw [neg_neg]
  exact hNN₀ ht.2

private theorem ae_comp_Ioi_of_null_pullback {Φ : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hpull : ∀ (n : ℕ) (N : Set ℝ), volume N = 0 →
      volume {t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) | Φ t ∈ N} = 0)
    (hmap : ∀ t ∈ Set.Ioi 0, Φ t ∈ S) {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume.restrict S), P y) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), P (Φ t) := by
  let N : Set ℝ := {y ∈ S | ¬P y}
  have hN : volume N = 0 := by
    rw [ae_restrict_iff' hS, ae_iff] at hP
    simpa only [not_imp] using hP
  have hU := measure_iUnion_null fun n ↦ hpull n N hN
  have hsub : {t ∈ Set.Ioi 0 | ¬P (Φ t)} ⊆
      ⋃ n : ℕ, {t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1) | Φ t ∈ N} := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact mem_iUnion.mpr ⟨n, ⟨⟨ht.1.le, by linarith⟩, hmap t ht.1, ht.2⟩⟩
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  simpa only [not_imp] using measure_mono_null hsub hU

private theorem ae_comp_Ioi_of_monotoneOn {Φ : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hΦ : ∀ T ≥ 0, AbsolutelyContinuousOnInterval Φ 0 T) (hmono : MonotoneOn Φ (Set.Ici 0))
    (hpos : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), 0 < deriv Φ t)
    (hmap : ∀ t ∈ Set.Ioi 0, Φ t ∈ S) {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume.restrict S), P y) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), P (Φ t) :=
  ae_comp_Ioi_of_null_pullback hS (fun n _ hN ↦
    let hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    measure_preimage_eq_zero_of_absolutelyContinuousOnInterval_monotoneOn hn
      (hΦ ((n : ℝ) + 1) hn) (hmono.mono Icc_subset_Ici_self)
      (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hpos) hN) hmap hP

private theorem ae_comp_Ioi_of_antitoneOn {Φ : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hΦ : ∀ T ≥ 0, AbsolutelyContinuousOnInterval Φ 0 T) (hanti : AntitoneOn Φ (Set.Ici 0))
    (hneg : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), deriv Φ t < 0)
    (hmap : ∀ t ∈ Set.Ioi 0, Φ t ∈ S) {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume.restrict S), P y) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), P (Φ t) :=
  ae_comp_Ioi_of_null_pullback hS (fun n _ hN ↦
    let hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    measure_preimage_eq_zero_of_absolutelyContinuousOnInterval_antitoneOn hn
      (hΦ ((n : ℝ) + 1) hn) (hanti.mono Icc_subset_Ici_self)
      (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hneg) hN) hmap hP

/-! #### Precomposition invariance under a clock -/

/-- **Precomposition invariance of regular survival curves**: if `G` is a regular survival
function and `Θ` is a clock, then `G ∘ Θ` is a regular survival function. -/
theorem IsRegularSurvival.comp_isClock {G Θ : ℝ → ℝ} (hG : IsRegularSurvival G)
    (hΘ : IsClock Θ) :
    IsRegularSurvival (G ∘ Θ) := by
  have hΘw := hΘ.isClockWeak
  refine ⟨fun t ht ↦ hG.1 (Θ t) (hΘ.nonneg ht), ?_, hG.2.2.1.comp hΘw.2.2.1, ?_, ?_⟩
  · simp [hΘw.1, hG.2.1]
  · intro T hT
    have hΘT := hΘ.nonneg hT
    have hmap : MapsTo Θ (uIcc 0 T) (uIcc 0 (Θ T)) := by
      rw [uIcc_of_le hT, uIcc_of_le hΘT]
      intro t ht
      exact ⟨hΘ.nonneg ht.1, hΘw.2.1.monotoneOn ht.1 hT ht.2⟩
    exact (hG.2.2.2.1 (Θ T) hΘT).comp_monotoneOn (hΘw.2.2.2 T hT)
      (by rw [uIcc_of_le hT]; exact hΘw.2.1.monotoneOn.mono Icc_subset_Ici_self) hmap
  · have hae_chain : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        deriv (G ∘ Θ) t = deriv Θ t * deriv G (Θ t) := by
      refine ae_Ioi_of_forall_Ioo fun n ↦ ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hΘn : 0 ≤ Θ ((n : ℝ) + 1) := hΘ.nonneg hn
      have hmap : MapsTo Θ (Set.Icc 0 ((n : ℝ) + 1)) (uIcc 0 (Θ ((n : ℝ) + 1))) := by
        rw [uIcc_of_le hΘn]
        intro t ht
        exact ⟨hΘ.nonneg ht.1, hΘw.2.1.monotoneOn ht.1 hn ht.2⟩
      have hdc := (hG.2.2.2.1 (Θ ((n : ℝ) + 1)) hΘn).ae_deriv_comp_of_monotoneOn
        (hΘw.2.2.2 ((n : ℝ) + 1) hn) hn (hΘw.2.1.monotoneOn.mono Icc_subset_Ici_self) hmap
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hdc] with t ht hmem
      simpa only [smul_eq_mul] using ht (uIcc_of_le hn ▸ Ioo_subset_Icc_self hmem)
    have hG_neg : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), deriv G (Θ t) < 0 :=
      ae_comp_Ioi_of_monotoneOn measurableSet_Ioi hΘw.2.2.2 hΘw.2.1.monotoneOn hΘ.ae_deriv_pos
        (fun t ht ↦ hΘ.pos ht) hG.2.2.2.2
    filter_upwards [hae_chain, hΘ.ae_deriv_pos, hG_neg] with t hchain hpos hneg
    rw [hchain]
    exact mul_neg_of_pos_of_neg hpos hneg

/-- If the latent first-passage survival curve `t ↦ fptSurvival P X k t` is regular and `Θ` is
a clock, then the time-changed survival curve `t ↦ fptSurvival P (clockTimeChange X Θ) k t` is
also regular. -/
theorem isRegularSurvival_fptSurvival_clockTimeChange {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {Θ : ℝ → ℝ} (k : ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hGX : IsRegularSurvival (fun t ↦ fptSurvival P X k t)) (hΘ : IsClock Θ) :
    IsRegularSurvival (fun t ↦ fptSurvival P (clockTimeChange X Θ) k t) := by
  refine (hGX.comp_isClock hΘ).congr_Ici fun t ht ↦ ?_
  exact (fptSurvival_clockTimeChange_eq hcont hΘ.isClockWeak.1 hΘ.continuousOn
    hΘ.isClockWeak.2.1.monotoneOn k ht).symm

/-! #### Survival inverse, inverse absolute continuity, and implied clock -/

/-- **Right-continuous inverse** of a survival curve `F`: `F⁻¹(y) = sSup {t ≥ 0 | y ≤ F t}`. -/
def survivalInv (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ y ≤ F t}

/-- Definitional unfolding of `survivalInv`. -/
theorem survivalInv_def (F : ℝ → ℝ) (y : ℝ) :
    survivalInv F y = sSup {t : ℝ | 0 ≤ t ∧ y ≤ F t} := rfl

/-- For `y ∈ (0, 1]` and a regular survival function `F`, `0 ≤ survivalInv F y` and
`F (survivalInv F y) = y`. -/
theorem IsRegularSurvival.survivalInv_apply_mem {F : ℝ → ℝ} (hF : IsRegularSurvival F)
    {y : ℝ} (hy : y ∈ Set.Ioc 0 1) :
    0 ≤ survivalInv F y ∧ F (survivalInv F y) = y := by
  have himg : y ∈ F '' Set.Ici 0 := hF.range_eq_Ioc ▸ hy
  obtain ⟨t₀, ht₀, hFt₀⟩ := himg
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ y ≤ F t}
  have ht₀_mem : t₀ ∈ S := ⟨ht₀, hFt₀.ge⟩
  have hS_le : ∀ t ∈ S, t ≤ t₀ := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    exact (hF.strictAntiOn ht₀ ht.1 hlt).not_ge (hFt₀ ▸ ht.2)
  have hS_bdd : BddAbove S := ⟨t₀, hS_le⟩
  have hsup_eq : sSup S = t₀ := le_antisymm (csSup_le ⟨t₀, ht₀_mem⟩ hS_le)
    (le_csSup hS_bdd ht₀_mem)
  change 0 ≤ sSup S ∧ F (sSup S) = y
  rw [hsup_eq]
  exact ⟨ht₀, hFt₀⟩

/-- Left inverse identity `survivalInv F (F t) = t` for `t ≥ 0`. -/
theorem IsRegularSurvival.survivalInv_comp {F : ℝ → ℝ} (hF : IsRegularSurvival F)
    {t : ℝ} (ht : 0 ≤ t) :
    survivalInv F (F t) = t := by
  obtain ⟨h0, hFt⟩ := hF.survivalInv_apply_mem (hF.1 t ht)
  exact hF.strictAntiOn.injOn h0 ht hFt

/-- At `y = 1`, `survivalInv F 1 = 0`. -/
theorem IsRegularSurvival.survivalInv_one {F : ℝ → ℝ} (hF : IsRegularSurvival F) :
    survivalInv F 1 = 0 := by
  simpa [hF.2.1] using hF.survivalInv_comp le_rfl

/-- Strict antitonicity of `survivalInv F` on `(0, 1]`. -/
theorem IsRegularSurvival.strictAntiOn_survivalInv {F : ℝ → ℝ} (hF : IsRegularSurvival F) :
    StrictAntiOn (survivalInv F) (Set.Ioc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨ht₁, hFt₁⟩ := hF.survivalInv_apply_mem hy₁
  obtain ⟨ht₂, hFt₂⟩ := hF.survivalInv_apply_mem hy₂
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · exact hlt.ne (hFt₁ ▸ hFt₂ ▸ heq ▸ rfl)
  · exact hlt.not_ge (hFt₁ ▸ hFt₂ ▸ (hF.strictAntiOn ht₁ ht₂ hgt).le)

/-- Continuity of `survivalInv F` on `(0, 1]`. -/
theorem IsRegularSurvival.continuousOn_survivalInv {F : ℝ → ℝ} (hF : IsRegularSurvival F) :
    ContinuousOn (survivalInv F) (Set.Ioc 0 1) := by
  intro y hy
  have ha_mem : y / 2 ∈ Set.Ioc 0 1 := ⟨half_pos hy.1, by linarith [hy.2]⟩
  let a := y / 2
  let t_a := survivalInv F a
  have ht_a_nonneg : 0 ≤ t_a := (hF.survivalInv_apply_mem ha_mem).1
  let K : Set ℝ := Set.Icc 0 t_a
  have hK_cont : ContinuousOn F K := hF.continuousOn.mono Icc_subset_Ici_self
  have hK_inj : K.InjOn F := hF.strictAntiOn.injOn.mono Icc_subset_Ici_self
  have hinv_cont := hK_cont.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl hK_inj
    (by simp)
  have hFK : F '' K = Set.Icc a 1 := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hFt_a : F t_a = a := (hF.survivalInv_apply_mem ha_mem).2
      exact ⟨hFt_a ▸ hF.strictAntiOn.antitoneOn ht.1 ht_a_nonneg ht.2, hF.le_one ht.1⟩
    · intro hz
      have hz_mem : z ∈ Set.Ioc 0 1 := ⟨ha_mem.1.trans_le hz.1, hz.2⟩
      obtain ⟨htz, hFtz⟩ := hF.survivalInv_apply_mem hz_mem
      have htz_le : survivalInv F z ≤ t_a :=
        hF.strictAntiOn_survivalInv.antitoneOn ha_mem hz_mem hz.1
      exact ⟨survivalInv F z, ⟨htz, htz_le⟩, hFtz⟩
  have hEq : Set.EqOn (Function.invFunOn F K) (survivalInv F) (Set.Icc a 1) := by
    intro z hz
    have hz_mem : z ∈ Set.Ioc 0 1 := ⟨ha_mem.1.trans_le hz.1, hz.2⟩
    have htz_mem : survivalInv F z ∈ K :=
      ⟨(hF.survivalInv_apply_mem hz_mem).1,
        hF.strictAntiOn_survivalInv.antitoneOn ha_mem hz_mem hz.1⟩
    have hFz : F (survivalInv F z) = z := (hF.survivalInv_apply_mem hz_mem).2
    exact hK_inj (Function.invFunOn_mem (hFK.ge hz)) htz_mem
      ((Function.invFunOn_eq (hFK.ge hz)).trans hFz.symm)
  rw [hFK] at hinv_cont
  have hcont_Icc : ContinuousOn (survivalInv F) (Set.Icc a 1) :=
    hinv_cont.congr fun z hz ↦ (hEq hz).symm
  have hy_icc : y ∈ Set.Icc a 1 := ⟨by dsimp [a]; linarith [hy.1], hy.2⟩
  refine (hcont_Icc.continuousWithinAt hy_icc).mono_of_mem_nhdsWithin ?_
  have hmem : Set.Ioc a 1 ∈ 𝓝[Set.Ioc 0 1] y := by
    rw [show Set.Ioc a 1 = Set.Ioc 0 1 ∩ Set.Ioi a by
      ext z
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
      exact ⟨fun ⟨haz, hz1⟩ ↦ ⟨⟨ha_mem.1.trans haz, hz1⟩, haz⟩,
        fun ⟨⟨_, hz1⟩, haz⟩ ↦ ⟨haz, hz1⟩⟩]
    exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (by dsimp [a]; linarith [hy.1]))
  exact mem_of_superset hmem Set.Ioc_subset_Icc_self

/-- Divergence `survivalInv F y → +∞` as `y → 0+`. -/
theorem IsRegularSurvival.tendsto_survivalInv_nhdsGT_zero {F : ℝ → ℝ} (hF : IsRegularSurvival F) :
    Tendsto (survivalInv F) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let M' := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hM'_ge : M ≤ M' := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hmem : Set.Ioo 0 (F M') ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (hF.pos hM'_pos.le)
  filter_upwards [hmem] with y hy
  have hy_mem : y ∈ Set.Ioc 0 1 := ⟨hy.1, hy.2.le.trans (hF.le_one hM'_pos.le)⟩
  have hlt : M' < survivalInv F y :=
    hF.survivalInv_comp hM'_pos.le ▸ hF.strictAntiOn_survivalInv hy_mem (hF.1 M' hM'_pos.le) hy.2
  exact hM'_ge.trans hlt.le

private theorem survivalInv_integral_repr {F : ℝ → ℝ} (hF : IsRegularSurvival F)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun v ↦ 1 / deriv F (survivalInv F v)) volume a b ∧
      (∀ y ∈ Set.Icc a b,
        survivalInv F y =
          survivalInv F a + ∫ v in a..y, (1 / deriv F (survivalInv F v))) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Icc a b)), deriv F (survivalInv F y) < 0) := by
  have ha_mem : a ∈ Set.Ioc 0 1 := ⟨ha, hab.trans hb⟩
  have hb_mem : b ∈ Set.Ioc 0 1 := ⟨ha.trans_le hab, hb⟩
  let t_a := survivalInv F a
  let t_b := survivalInv F b
  have ht_b_nonneg : 0 ≤ t_b := (hF.survivalInv_apply_mem hb_mem).1
  have ht_b_le_a : t_b ≤ t_a := hF.strictAntiOn_survivalInv.antitoneOn ha_mem hb_mem hab
  have hFt_a : F t_a = a := (hF.survivalInv_apply_mem ha_mem).2
  have hFt_b : F t_b = b := (hF.survivalInv_apply_mem hb_mem).2
  let Φ : ℝ → ℝ := fun t ↦ -F t
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t_b t_a := by
    have hac0 := hF.2.2.2.1 t_a (ht_b_nonneg.trans ht_b_le_a)
    refine (hac0.mono ?_).neg
    rw [uIcc_of_le ht_b_le_a, uIcc_of_le (ht_b_nonneg.trans ht_b_le_a)]
    exact Icc_subset_Icc ht_b_nonneg le_rfl
  have hΦ_mono : MonotoneOn Φ (Set.Icc t_b t_a) := fun s hs t ht hst ↦
    neg_le_neg (hF.strictAntiOn.antitoneOn (ht_b_nonneg.trans hs.1) (ht_b_nonneg.trans ht.1) hst)
  let μ := volume.restrict (Set.Icc t_b t_a)
  let ν := μ.withDensity (fun t ↦ ENNReal.ofReal (deriv Φ t))
  have hΦ_pos : ∀ᵐ t ∂μ, 0 < deriv Φ t := by
    rw [show μ = volume.restrict (Set.Ioo t_b t_a) from
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm]
    have hsub_oo : Set.Ioo t_b t_a ⊆ Set.Ioi 0 :=
      (Ioo_subset_Ioi_self : Set.Ioo t_b t_a ⊆ Set.Ioi t_b).trans (Ioi_subset_Ioi ht_b_nonneg)
    have hae := ae_mono (Measure.restrict_mono hsub_oo le_rfl) hF.2.2.2.2
    filter_upwards [hae] with t ht
    rw [show deriv Φ t = deriv (-F) t from rfl, deriv.neg]
    exact neg_pos.mpr ht
  have hmap : Measure.map Φ ν = volume.restrict (Set.Icc (-b) (-a)) := by
    have hm := hΦ_ac.map_withDensity_deriv_of_monotoneOn ht_b_le_a hΦ_mono
    rw [show Φ t_b = -b from by simp [Φ, hFt_b],
      show Φ t_a = -a from by simp [Φ, hFt_a]] at hm
    exact hm
  have hΦμ : AEMeasurable Φ μ := by
    refine ContinuousOn.aemeasurable ?_ measurableSet_Icc
    simpa only [uIcc_of_le ht_b_le_a] using hΦ_ac.continuousOn
  have hΦν : AEMeasurable Φ ν := hΦμ.mono_ac (withDensity_absolutelyContinuous _ _)
  let μ' := volume.restrict (Set.Icc (-b) (-a))
  let ψ : ℝ → ℝ := fun u ↦ (deriv Φ (survivalInv F (-u)))⁻¹
  have hinv_cont : ContinuousOn (fun u ↦ survivalInv F (-u)) (Set.Icc (-b) (-a)) := by
    refine hF.continuousOn_survivalInv.comp continuous_neg.continuousOn fun u hu ↦ ?_
    exact ⟨ha.trans_le (by linarith [hu.2]), (by linarith [hu.1] : -u ≤ b).trans hb⟩
  have hderiv_comp_aem : AEMeasurable (fun u ↦ deriv Φ (survivalInv F (-u))) μ' :=
    (measurable_deriv Φ).comp_aemeasurable (hinv_cont.aemeasurable measurableSet_Icc)
  have hψ_aem : AEMeasurable ψ μ' := measurable_inv.comp_aemeasurable hderiv_comp_aem
  have hν_compl : ν (Set.Icc t_b t_a)ᶜ = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_; simp [μ]
  have hψ_pos : ∀ᵐ u ∂μ', 0 < deriv Φ (survivalInv F (-u)) := by
    let M : Set ℝ := {u ∈ Set.Icc (-b) (-a) | ¬(0 < deriv Φ (survivalInv F (-u)))}
    obtain ⟨g, hg_meas, hgd⟩ := hderiv_comp_aem
    let M₀ : Set ℝ := {u ∈ Set.Icc (-b) (-a) | ¬(0 < g u)}
    have hM₀_meas : MeasurableSet M₀ :=
      measurableSet_Icc.inter (measurableSet_lt measurable_const hg_meas).compl
    have hMM₀_null : μ' (symmDiff M M₀) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hgd] with u hu hsymm
      rcases hsymm with ⟨huM, huM₀⟩ | ⟨huM₀, huM⟩
      · exact huM₀ ⟨huM.1, hu ▸ huM.2⟩
      · exact huM ⟨huM₀.1, hu.symm ▸ huM₀.2⟩
    obtain ⟨E₀, hsymm_sub, hE₀_meas, hE₀_null⟩ := exists_measurable_superset_of_null hMM₀_null
    have hν_E₀ : ν (Φ ⁻¹' E₀) = 0 := by
      rwa [← Measure.map_apply_of_aemeasurable hΦν hE₀_meas, hmap]
    have hν_N : ν {t ∈ Set.Icc t_b t_a | ¬(0 < deriv Φ t)} = 0 :=
      withDensity_absolutelyContinuous _ _
        (measure_mono_null (fun _ ht ↦ ht.2) ((ae_iff.mp hΦ_pos)))
    have hpre_sub : Φ ⁻¹' M ⊆ {t ∈ Set.Icc t_b t_a | ¬(0 < deriv Φ t)} ∪ (Set.Icc t_b t_a)ᶜ := by
      intro t ht
      by_cases htI : t ∈ Set.Icc t_b t_a
      · have hinv_t : survivalInv F (-Φ t) = t := by
          simpa [Φ] using hF.survivalInv_comp (ht_b_nonneg.trans htI.1)
        exact Or.inl ⟨htI, by simpa [M, hinv_t] using ht.2⟩
      · exact Or.inr htI
    have hν_M : ν (Φ ⁻¹' M) = 0 :=
      measure_mono_null hpre_sub (measure_union_null hν_N hν_compl)
    have hν_M₀ : ν (Φ ⁻¹' M₀) = 0 :=
      measure_mono_null (fun t ht ↦ if htM : Φ t ∈ M then Or.inl htM else
        Or.inr (hsymm_sub (Or.inr ⟨ht, htM⟩))) (measure_union_null hν_M hν_E₀)
    have hμ'_M₀ : μ' M₀ = 0 := by
      dsimp only [μ']; rwa [← hmap, Measure.map_apply_of_aemeasurable hΦν hM₀_meas]
    have hμ'_M : μ' M = 0 :=
      measure_mono_null (fun u hu ↦ if hu0 : u ∈ M₀ then Or.inl hu0 else
        Or.inr (hsymm_sub (Or.inl ⟨hu, hu0⟩))) (measure_union_null hμ'_M₀ hE₀_null)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      measure_eq_zero_iff_ae_notMem.mp hμ'_M] with u huI huM
    by_contra hle
    exact huM ⟨huI, hle⟩
  have hlin_sub : ∀ y ∈ Set.Icc a b,
      ∫⁻ u in Set.Icc (-y) (-a), ENNReal.ofReal (ψ u) ∂volume =
        ENNReal.ofReal (t_a - survivalInv F y) := by
    intro y hy
    let t_y := survivalInv F y
    have hy_mem : y ∈ Set.Ioc 0 1 := ⟨ha.trans_le hy.1, hy.2.trans hb⟩
    have ht_y_nonneg : 0 ≤ t_y := (hF.survivalInv_apply_mem hy_mem).1
    have ht_y_ge : t_b ≤ t_y := hF.strictAntiOn_survivalInv.antitoneOn hy_mem hb_mem hy.2
    have hFt_y : F t_y = y := (hF.survivalInv_apply_mem hy_mem).2
    let E := Set.Icc (-y) (-a)
    have hE_sub : E ⊆ Set.Icc (-b) (-a) := Icc_subset_Icc (neg_le_neg hy.2) le_rfl
    have hEψ_aem : AEMeasurable (E.indicator (fun u ↦ ENNReal.ofReal (ψ u))) (Measure.map Φ ν) :=
      by rw [hmap]; exact hψ_aem.ennreal_ofReal.indicator measurableSet_Icc
    calc
      ∫⁻ u in E, ENNReal.ofReal (ψ u) ∂volume
          = ∫⁻ u in E, ENNReal.ofReal (ψ u) ∂μ' := by
            rw [Measure.restrict_restrict_of_subset hE_sub]
      _ = ∫⁻ u, E.indicator (fun u ↦ ENNReal.ofReal (ψ u)) u ∂(Measure.map Φ ν) := by
            rw [← lintegral_indicator measurableSet_Icc, hmap]
      _ = ∫⁻ t, E.indicator (fun u ↦ ENNReal.ofReal (ψ u)) (Φ t) ∂ν :=
            lintegral_map' hEψ_aem hΦν
      _ = ∫⁻ t, (Set.Icc t_y t_a).indicator
            (fun t ↦ ENNReal.ofReal ((deriv Φ t)⁻¹)) t ∂ν := by
            refine lintegral_congr_ae ?_
            filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν_compl] with t ht_not
            have htI : t ∈ Set.Icc t_b t_a := not_not.mp ht_not
            have ht_nonneg : 0 ≤ t := ht_b_nonneg.trans htI.1
            have hmem_iff : Φ t ∈ E ↔ t ∈ Set.Icc t_y t_a := by
              simp only [E, Φ, mem_Icc, neg_le_neg_iff]
              constructor
              · rintro ⟨hFy, haF⟩
                refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hlt ↦ ?_⟩
                · exact (hF.strictAntiOn ht_nonneg ht_y_nonneg (not_le.mp hlt)).not_ge
                    (hFt_y ▸ hFy)
                · exact (hF.strictAntiOn (ht_b_nonneg.trans ht_b_le_a) ht_nonneg
                    (not_le.mp hlt)).not_ge (hFt_a ▸ haF)
              · rintro ⟨hty, hta⟩
                exact ⟨hFt_y ▸ hF.strictAntiOn.antitoneOn ht_y_nonneg ht_nonneg hty,
                  hFt_a ▸ hF.strictAntiOn.antitoneOn ht_nonneg (ht_b_nonneg.trans ht_b_le_a) hta⟩
            have hinv_t : survivalInv F (-Φ t) = t := by
              simpa [Φ] using hF.survivalInv_comp ht_nonneg
            by_cases hmem : Φ t ∈ E
            · rw [indicator_of_mem hmem, indicator_of_mem (hmem_iff.mp hmem)]; simp [ψ, hinv_t]
            · rw [indicator_of_notMem hmem, indicator_of_notMem fun h ↦ hmem (hmem_iff.mpr h)]
      _ = ∫⁻ t, ENNReal.ofReal (deriv Φ t) * (Set.Icc t_y t_a).indicator
            (fun t ↦ ENNReal.ofReal ((deriv Φ t)⁻¹)) t ∂μ :=
            lintegral_withDensity_eq_lintegral_mul₀
              (measurable_deriv Φ).ennreal_ofReal.aemeasurable
              (((measurable_deriv Φ).inv.ennreal_ofReal).indicator measurableSet_Icc).aemeasurable
      _ = ∫⁻ t, (Set.Icc t_y t_a).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hΦ_pos] with t htpos
            by_cases ht_mem : t ∈ Set.Icc t_y t_a
            · rw [indicator_of_mem ht_mem, indicator_of_mem ht_mem,
                ← ENNReal.ofReal_mul htpos.le, mul_inv_cancel₀ htpos.ne', ENNReal.ofReal_one]
            · rw [indicator_of_notMem ht_mem, indicator_of_notMem ht_mem, mul_zero]
      _ = μ (Set.Icc t_y t_a) := by rw [lintegral_indicator measurableSet_Icc]; simp
      _ = ENNReal.ofReal (t_a - t_y) := by
            rw [Measure.restrict_apply measurableSet_Icc,
              inter_eq_self_of_subset_left (Icc_subset_Icc ht_y_ge le_rfl), Real.volume_Icc]
  have hψ_nonneg : 0 ≤ᵐ[μ'] ψ := hψ_pos.mono fun _ h ↦ (inv_pos.mpr h).le
  have hψ_int_icc : IntegrableOn ψ (Set.Icc (-b) (-a)) volume := by
    rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hψ_aem.aestronglyMeasurable
      hψ_nonneg, hlin_sub b (right_mem_Icc.mpr hab)]
    exact ENNReal.ofReal_ne_top
  have hψ_int_iv : IntervalIntegrable ψ volume (-b) (-a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hab)).mpr hψ_int_icc
  have hfun_eq : (fun v ↦ 1 / deriv F (survivalInv F v)) = fun v ↦ -ψ (-v) := by
    ext v
    dsimp only [ψ, Φ]
    rw [neg_neg, show deriv (fun s ↦ -F s) (survivalInv F v) = deriv (-F) (survivalInv F v)
      from rfl, deriv.neg, inv_neg, neg_neg, one_div]
  have hint_ab : IntervalIntegrable (fun v ↦ 1 / deriv F (survivalInv F v)) volume a b := by
    have h := (IntervalIntegrable.iff_comp_neg (a := -b) (b := -a)).mp hψ_int_iv
    rw [neg_neg, neg_neg] at h
    rw [hfun_eq]
    exact h.symm.neg
  have hae_neg_ab : ∀ᵐ y ∂(volume.restrict (Set.Icc a b)), deriv F (survivalInv F y) < 0 := by
    let B : Set ℝ := {y ∈ Set.Icc a b | ¬(deriv F (survivalInv F y) < 0)}
    let negB : Set ℝ := Neg.neg ⁻¹' B
    have hsub : negB ⊆ Set.Icc (-b) (-a) := fun u hu ↦ by
      change -u ∈ B at hu
      exact ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩
    have hμ'_negB : μ' negB = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hψ_pos] with u hu huB
      change -u ∈ B at huB
      rw [show deriv Φ (survivalInv F (-u)) = deriv (-F) (survivalInv F (-u)) from rfl,
        deriv.neg, neg_pos] at hu
      exact huB.2 hu
    have hvol_negB : volume negB = 0 := by
      rwa [← inter_eq_left.mpr hsub, ← Measure.restrict_apply' measurableSet_Icc]
    obtain ⟨C, hBC, hC_meas, hC_null⟩ := exists_measurable_superset_of_null hvol_negB
    let negC : Set ℝ := Neg.neg ⁻¹' C
    have hvol_negC : volume negC = 0 := by
      dsimp only [negC]
      rw [← Measure.map_apply measurable_neg hC_meas, Measure.map_neg_eq_self]
      exact hC_null
    have hvol_B : volume B = 0 :=
      measure_mono_null (fun y hy ↦ by
        change -y ∈ C
        exact hBC (show -y ∈ negB from by change -(-y) ∈ B; rw [neg_neg]; exact hy)) hvol_negC
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    simpa only [not_imp] using hvol_B
  refine ⟨hint_ab, fun y hy ↦ ?_, hae_neg_ab⟩
  have hE_sub : Set.Icc (-y) (-a) ⊆ Set.Icc (-b) (-a) := Icc_subset_Icc (neg_le_neg hy.2) le_rfl
  have hψ_int_y : IntegrableOn ψ (Set.Icc (-y) (-a)) volume := hψ_int_icc.mono_set hE_sub
  have hψ_nonneg_y : 0 ≤ᵐ[volume.restrict (Set.Icc (-y) (-a))] ψ :=
    ae_mono (Measure.restrict_mono hE_sub le_rfl) hψ_nonneg
  have hofReal : ENNReal.ofReal (∫ u in Set.Icc (-y) (-a), ψ u) =
      ENNReal.ofReal (t_a - survivalInv F y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hψ_int_y hψ_nonneg_y, hlin_sub y hy]
  have hint_pos : 0 ≤ ∫ u in Set.Icc (-y) (-a), ψ u := integral_nonneg_of_ae hψ_nonneg_y
  have hy_mem : y ∈ Set.Ioc 0 1 := ⟨ha.trans_le hy.1, hy.2.trans hb⟩
  have hdiff_nonneg : 0 ≤ t_a - survivalInv F y :=
    sub_nonneg.mpr (hF.strictAntiOn_survivalInv.antitoneOn ha_mem hy_mem hy.1)
  have hint_eq : ∫ u in Set.Icc (-y) (-a), ψ u = t_a - survivalInv F y :=
    (ENNReal.ofReal_eq_ofReal_iff hint_pos hdiff_nonneg).mp hofReal
  have hiv_eq : ∫ v in a..y, (1 / deriv F (survivalInv F v)) = survivalInv F y - t_a := by
    rw [hfun_eq, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
      intervalIntegral.integral_of_le (neg_le_neg hy.1), ← integral_Icc_eq_integral_Ioc, hint_eq]
    ring
  linarith

/-- **Inverse absolute continuity**: on every compact subinterval `[a, b] ⊆ (0, 1]`, the
inverse `survivalInv F` of a regular survival function is absolutely continuous. -/
theorem IsRegularSurvival.absolutelyContinuousOnInterval_survivalInv {F : ℝ → ℝ}
    (hF : IsRegularSurvival F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    AbsolutelyContinuousOnInterval (survivalInv F) a b := by
  obtain ⟨hint, hrep, _⟩ := survivalInv_integral_repr hF ha hab hb
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ survivalInv F a) a b :=
    (LipschitzWith.const (survivalInv F a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hI := hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  refine (hc.add hI).congr fun y hy ↦ ?_
  rw [uIcc_of_le hab] at hy
  exact (hrep y hy).symm

/-- Almost everywhere on `(0, 1]`, `deriv F (survivalInv F y) < 0`. -/
theorem IsRegularSurvival.ae_deriv_comp_survivalInv_neg {F : ℝ → ℝ}
    (hF : IsRegularSurvival F) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 1)), deriv F (survivalInv F y) < 0 := by
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Set.Icc (1 / ((n : ℝ) + 2)) 1 := fun y ⟨hy0, hy1⟩ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy0
    exact mem_iUnion.mpr ⟨n, (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le,
      hy1⟩
  have hnull : ∀ n : ℕ,
      volume {y ∈ Set.Icc (1 / ((n : ℝ) + 2)) 1 | ¬(deriv F (survivalInv F y) < 0)} = 0 := by
    intro n
    have ha : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have ha1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    obtain ⟨_, _, hae⟩ := survivalInv_integral_repr hF ha ha1 le_rfl
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae
    simpa only [not_imp] using hae
  have hU := measure_iUnion_null hnull
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hU
  simp only [mem_ofPred_eq, not_imp] at hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub hy.1)
  exact mem_iUnion.mpr ⟨n, hn, hy.2⟩

/-- **Almost-everywhere derivative of `survivalInv F`**: for almost every `y ∈ (0, 1]`,
`survivalInv F` is differentiable at `y` with derivative `1 / deriv F (survivalInv F y)`. -/
theorem IsRegularSurvival.ae_hasDerivAt_survivalInv {F : ℝ → ℝ} (hF : IsRegularSurvival F) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 1)),
      HasDerivAt (survivalInv F) (1 / deriv F (survivalInv F y)) y := by
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ (⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1) ∪ {1} := by
    rintro y ⟨hy0, hy1⟩
    rcases hy1.eq_or_lt with rfl | hlt
    · exact Or.inr rfl
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy0
      exact Or.inl (mem_iUnion.mpr
        ⟨n, (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn, hlt⟩)
  have hnull : ∀ n : ℕ, volume {y ∈ Set.Ioo (1 / ((n : ℝ) + 2)) 1 |
      ¬HasDerivAt (survivalInv F) (1 / deriv F (survivalInv F y)) y} = 0 := by
    intro n
    let a : ℝ := 1 / ((n : ℝ) + 2)
    have ha : 0 < a := by positivity
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    obtain ⟨hint, hrep, _⟩ := survivalInv_integral_repr hF ha ha1 le_rfl
    have hld := hint.ae_hasDerivAt_integral
    rw [ae_iff] at hld
    refine measure_mono_null (fun y hy ↦ ?_) hld
    simp only [mem_ofPred_eq, not_forall] at hy ⊢
    refine ⟨uIcc_of_le ha1 ▸ Ioo_subset_Icc_self hy.1, a, left_mem_uIcc, fun hd ↦ hy.2 ?_⟩
    refine (hd.const_add (survivalInv F a)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy.1] with z hz
    exact hrep z (Ioo_subset_Icc_self hz)
  have hU1 := measure_union_null (measure_iUnion_null hnull) (measure_singleton 1)
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hU1
  simp only [mem_ofPred_eq, not_imp] at hy
  rcases hsub hy.1 with hU | rfl
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hU
    exact Or.inl (mem_iUnion.mpr ⟨n, hn, hy.2⟩)
  · exact Or.inr rfl

/-- **Canonical implied clock**: `Θ_X^G(t) = G_X⁻¹(G(t))`. -/
def impliedClock (G G_X : ℝ → ℝ) (t : ℝ) : ℝ := survivalInv G_X (G t)

/-- Definitional unfolding of `impliedClock`. -/
theorem impliedClock_def (G G_X : ℝ → ℝ) (t : ℝ) :
    impliedClock G G_X t = survivalInv G_X (G t) := rfl

/-- Under `AssumptionA1`, `impliedClock G G_X` satisfies `IsImpliedClock G G_X`. -/
theorem impliedClock_isImpliedClock {G G_X : ℝ → ℝ} (hA1 : AssumptionA1 G G_X) :
    IsImpliedClock G G_X (impliedClock G G_X) := fun t ht ↦
  (hA1.2.survivalInv_apply_mem (hA1.1.1 t ht)).2

/-- Under `AssumptionA1`, any nonnegative time-change satisfying `IsImpliedClock G G_X Θ` agrees
with `impliedClock G G_X` on `[0, ∞)`. -/
theorem impliedClock_unique {G G_X Θ : ℝ → ℝ} (hA1 : AssumptionA1 G G_X)
    (hΘ_nonneg : ∀ t ≥ 0, 0 ≤ Θ t) (hΘ : IsImpliedClock G G_X Θ) :
    ∀ t ≥ 0, Θ t = impliedClock G G_X t := fun t ht ↦ by
  rw [impliedClock_def, ← hΘ t ht, hA1.2.survivalInv_comp (hΘ_nonneg t ht)]

/-- Under `AssumptionA1`, `impliedClock G G_X 0 = 0`. -/
theorem impliedClock_zero {G G_X : ℝ → ℝ} (hA1 : AssumptionA1 G G_X) :
    impliedClock G G_X 0 = 0 := by
  rw [impliedClock_def, hA1.1.2.1, hA1.2.survivalInv_one]

/-- Under `AssumptionA1`, `impliedClock G G_X` is almost everywhere differentiable on `(0, ∞)`
with derivative `(-deriv G t) / (-deriv G_X (impliedClock G G_X t))`. -/
theorem impliedClock_ae_hasDerivAt {G G_X : ℝ → ℝ} (hA1 : AssumptionA1 G G_X) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (impliedClock G G_X) ((-deriv G t) / (-deriv G_X (impliedClock G G_X t))) t := by
  have hG := hA1.1
  have hae_inv : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (survivalInv G_X) (1 / deriv G_X (survivalInv G_X (G t))) (G t) :=
    ae_comp_Ioi_of_antitoneOn measurableSet_Ioc hG.2.2.2.1 hG.strictAntiOn.antitoneOn
      hG.2.2.2.2 (fun t ht ↦ hG.1 t (le_of_lt ht)) hA1.2.ae_hasDerivAt_survivalInv
  filter_upwards [hG.ae_hasDerivAt, hae_inv] with t htG htinv
  have hcomp : HasDerivAt (fun s ↦ survivalInv G_X (G s))
      ((1 / deriv G_X (survivalInv G_X (G t))) * deriv G t) t := htinv.comp t htG
  rw [show (1 / deriv G_X (survivalInv G_X (G t))) * deriv G t =
    (-deriv G t) / (-deriv G_X (impliedClock G G_X t)) from by rw [impliedClock_def]; ring] at hcomp
  exact hcomp

/-- Under `AssumptionA1`, the derivative of `impliedClock G G_X` equals
`(-deriv G t) / (-deriv G_X (impliedClock G G_X t))` almost everywhere on `(0, ∞)`. -/
theorem impliedClock_ae_deriv_eq {G G_X : ℝ → ℝ} (hA1 : AssumptionA1 G G_X) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      deriv (impliedClock G G_X) t = (-deriv G t) / (-deriv G_X (impliedClock G G_X t)) :=
  (impliedClock_ae_hasDerivAt hA1).mono fun _ h ↦ h.deriv

/-- Under `AssumptionA1`, `impliedClock G G_X` is a deterministic clock (`IsClock`). -/
theorem impliedClock_isClock {G G_X : ℝ → ℝ} (hA1 : AssumptionA1 G G_X) :
    IsClock (impliedClock G G_X) := by
  have hG := hA1.1
  have hGX := hA1.2
  have hmono : StrictMonoOn (impliedClock G G_X) (Set.Ici 0) := fun s hs t ht hst ↦
    hGX.strictAntiOn_survivalInv (hG.1 t ht) (hG.1 s hs) (hG.strictAntiOn hs ht hst)
  have htop : Tendsto (impliedClock G G_X) atTop atTop :=
    hGX.tendsto_survivalInv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hG.2.2.1, (eventually_ge_atTop 0).mono fun _ ht ↦ hG.pos ht⟩)
  have hac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval (impliedClock G G_X) 0 T := fun T hT ↦ by
    have hinv_ac : AbsolutelyContinuousOnInterval (survivalInv G_X) (G T) 1 :=
      hGX.absolutelyContinuousOnInterval_survivalInv (hG.pos hT) (hG.le_one hT) le_rfl
    have hmap : MapsTo G (uIcc 0 T) (uIcc (G T) 1) := by
      rw [uIcc_of_le hT, uIcc_of_le (hG.le_one hT)]
      exact fun t ht ↦ ⟨hG.strictAntiOn.antitoneOn ht.1 hT ht.2, hG.le_one ht.1⟩
    exact hinv_ac.comp_antitoneOn (hG.2.2.2.1 T hT)
      (by rw [uIcc_of_le hT]; exact hG.strictAntiOn.antitoneOn.mono Icc_subset_Ici_self) hmap
  have hpos : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), 0 < deriv (impliedClock G G_X) t := by
    have hGX_neg : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        deriv G_X (impliedClock G G_X t) < 0 :=
      ae_comp_Ioi_of_antitoneOn measurableSet_Ioc hG.2.2.2.1 hG.strictAntiOn.antitoneOn
        hG.2.2.2.2 (fun t ht ↦ hG.1 t (le_of_lt ht)) hGX.ae_deriv_comp_survivalInv_neg
    filter_upwards [impliedClock_ae_deriv_eq hA1, hG.2.2.2.2, hGX_neg] with t ht hdG hdGX
    rw [ht]
    exact div_pos (neg_pos.mpr hdG) (neg_pos.mpr hdGX)
  exact isClock_iff_isClockWeak_and_ae_deriv_pos.mpr
    ⟨⟨impliedClock_zero hA1, hmono, htop, hac⟩, hpos⟩

/-- **Existence and uniqueness of the implied clock**: under `AssumptionA1`, `impliedClock G G_X`
is a deterministic clock solving `IsImpliedClock G G_X`, and every nonnegative clock solving
`IsImpliedClock G G_X` coincides with `impliedClock G G_X` on `[0, ∞)`. -/
theorem exists_unique_impliedClock_isClock {G G_X : ℝ → ℝ} (hA1 : AssumptionA1 G G_X) :
    IsClock (impliedClock G G_X) ∧ IsImpliedClock G G_X (impliedClock G G_X) ∧
      ∀ Θ : ℝ → ℝ, IsClock Θ → IsImpliedClock G G_X Θ →
        ∀ t ≥ 0, Θ t = impliedClock G G_X t :=
  ⟨impliedClock_isClock hA1, impliedClock_isImpliedClock hA1,
    fun _ hΘ hImp ↦ impliedClock_unique hA1 (fun _ ht ↦ hΘ.nonneg ht) hImp⟩

/-! #### Intended-domain exponential survival and linear clock witnesses -/

/-- Exponential survival curve `t ↦ exp (-r * t)` with positive hazard rate `r > 0` is a
regular survival function. -/
theorem isRegularSurvival_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    IsRegularSurvival (fun t ↦ Real.exp (-r * t)) := by
  refine ⟨fun t ht ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩, by simp, ?_, ?_, ?_⟩
  · exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  · intro T _
    exact (by fun_prop : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.exp (-r * t))
      (uIcc 0 T)).absolutelyContinuousOnInterval
  · refine ae_of_all _ fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
        simpa using (hasDerivAt_id t).const_mul (-r)
      simpa [mul_comm] using hlin.exp
    rw [hd.deriv]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (Real.exp_pos _)

/-- Linear clock `t ↦ c * t` with positive speed `c > 0` is a deterministic clock. -/
theorem isClock_mul {c : ℝ} (hc : 0 < c) : IsClock (fun t ↦ c * t) :=
  ⟨fun _ ↦ c, ⟨fun _ _ ↦ intervalIntegrable_const, ae_of_all _ fun _ ↦ hc,
    by simpa [mul_comm] using tendsto_id.const_mul_atTop hc⟩, fun t _ ↦ by simp [mul_comm]⟩

/-- Non-vacuity witness on the intended domain: distinct regular exponential survival curves
with a non-identity linear implied clock. -/
theorem exists_regularSurvival_and_impliedClock_witness :
    ∃ G G_X Θ : ℝ → ℝ, AssumptionA1 G G_X ∧ IsClock Θ ∧ IsImpliedClock G G_X Θ ∧
      G ≠ G_X ∧ Θ ≠ id ∧ ∀ t ≥ 0, Θ t = impliedClock G G_X t := by
  let G : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  let G_X : ℝ → ℝ := fun t ↦ Real.exp (-1 * t)
  let Θ : ℝ → ℝ := fun t ↦ 2 * t
  have hA1 : AssumptionA1 G G_X :=
    ⟨isRegularSurvival_exp_neg_mul two_pos, isRegularSurvival_exp_neg_mul one_pos⟩
  have hΘ : IsClock Θ := isClock_mul two_pos
  have hImp : IsImpliedClock G G_X Θ := fun t _ ↦ by simp only [G, G_X, Θ]; ring_nf
  have hGGX : G ≠ G_X := fun h ↦ by have h1 := congrFun h 1; simp [G, G_X] at h1
  have hΘid : Θ ≠ id := fun h ↦ by have h1 := congrFun h 1; simp [Θ] at h1
  exact ⟨G, G_X, Θ, hA1, hΘ, hImp, hGGX, hΘid,
    impliedClock_unique hA1 (fun t ht ↦ hΘ.nonneg ht) hImp⟩

end RegularSurvival

end Papers.arxiv_2609_12666
