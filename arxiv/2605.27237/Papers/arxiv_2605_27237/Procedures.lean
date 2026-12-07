module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, "Feasibility Determination for Subjective Probability Constraints",
arXiv:2605.27237 (v2), https://arxiv.org/abs/2605.27237. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_27237.Defs
public import Papers.arxiv_2605_27237.GamblerRuin

/-!
# First-Pass Sequential Feasibility Procedures and Multi-Pass Heuristics

This module formalizes the sequential monitoring statistics, feasibility decision events, threshold
coupling monotonicity, running envelope statistics, and multi-pass heuristic stopping procedures for
subjective probability constraints from Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim, and Yuwei
Zhou, *Feasibility Determination for Subjective Probability Constraints* (`arXiv:2605.27237v2`).

First, we define the cumulative difference monitoring walk `berfWalk`, the sample mean
`berfSampleMean`, and the dummy Bernoulli sample mean `berfDummyMean`, proving the equivalence
between the integer random-walk barrier criteria and the normalized sample-mean interval criteria
together with exact partition and stopped boundary characterizations for `berfStoppingTime`,
`berfDeclaredFeasible`, and `berfDeclaredInfeasible`.

Second, we establish common-random-number threshold coupling monotonicity: sharing the uniform
sequence `U` makes `berfWalk` antitone in `h`, `berfDeclaredFeasible` monotone in `h`, and
`berfDeclaredInfeasible` antitone in `h`.

Third, we formalize the recursive running envelope statistics `berfRunningLB`, `berfRunningUB`, and
`berfLastUpdate`, prove their closed-form running supremum and infimum formulas, stage monotonicity,
instantaneous sample-mean sandwich bounds, and exclusive single-bound update dichotomy whenever
`berfRunningUB` and `berfRunningLB` cross.

Fourth, we formalize the initial feasibility check `berfInitialHeuristicCheck` and the later-pass
continuation stopping times for the Bernoulli, normal, and combined multi-pass heuristics
(`berfPassBStoppingTime`, `berfPassBAlgStoppingTime`, `berfPassNStoppingTime`, and
`berfPassBNStoppingTime`), proving that the combined procedure stops at the exact minimum of the
Bernoulli and normal stopping times per threshold and dominates both at the system level
(`mpbSystemPassBNStoppingTime_le_min`).

## Main declarations

* `berfWalk`, `berfSampleMean`, `berfDummyMean`, `berfWalk_le_neg_iff_sampleMean`,
  `berfWalk_ge_iff_sampleMean`: cumulative difference walk, sample means, and equivalence between
  random-walk and sample-mean decision criteria.
* `berfStoppingTime`, `berfDeclaredFeasible`, `berfDeclaredInfeasible`,
  `berfDeclaredFeasible_union_berfDeclaredInfeasible`, `mem_berfDeclaredFeasible_iff_stopped_le`,
  `mem_berfDeclaredInfeasible_iff_stopped_ge`: first-pass stopping time, feasible and infeasible
  decision events, disjoint finite-exit partition, and stopped-value equivalences.
* `berfWalk_antitone_threshold`, `berfDeclaredFeasible_mono_threshold`,
  `berfDeclaredInfeasible_anti_threshold`: pathwise monotonicity across thresholds under shared
  uniform random numbers.
* `berfRunningLB`, `berfRunningUB`, `berfLastUpdate`, `berfRunningLB_eq_sup'`,
  `berfRunningUB_eq_inf'`, `berfLastUpdate_crossing_dichotomy`: running envelope statistics,
  closed-form extrema over `Finset.Icc 1 r`, and exclusive crossing-step update characterization.
* `berfInitialHeuristicCheck`, `berfPassBStoppingTime`, `berfPassBAlgStoppingTime`,
  `berfPassNStoppingTime`, `berfPassBNStoppingTime`, `berfPassBNStoppingTime_eq_min`,
  `mpbFirstPassSystemStoppingTime`, `mpbSystemPassBStoppingTime`, `mpbSystemPassNStoppingTime`,
  `mpbSystemPassBNStoppingTime`, `mpbSystemPassBNStoppingTime_le_min`: multi-pass heuristic
  checks and per-pass stopping-time dominance guarantees (see `MultiPass.lean` for later-pass
  decision events and sequential multi-pass state).

## Source correspondence

`BRFRecycleFeasibility_arXiv2.tex` (`arXiv:2605.27237v2`):
* Section 3.1 (Equations (4)–(5), Algorithm 1): `berfWalk`, `berfSampleMean`,
  `berfDummyMean`, `berfWalk_le_neg_iff_sampleMean`, `berfWalk_ge_iff_sampleMean`,
  `berfStoppingTime`, `berfDeclaredFeasible`, `berfDeclaredInfeasible`,
  `disjoint_berfDeclaredFeasible_berfDeclaredInfeasible`,
  `berfDeclaredFeasible_union_berfDeclaredInfeasible`, `mem_berfDeclaredFeasible_iff_stopped_le`,
  `mem_berfDeclaredInfeasible_iff_stopped_ge`, `measureReal_berfDeclaredFeasible`,
  `measureReal_berfDeclaredInfeasible`, `measureReal_berfDeclaredFeasible_of_eq_zero`,
  `measureReal_berfDeclaredInfeasible_of_eq_one`, `berfRunningLB`, `berfRunningUB`,
  `berfLastUpdate`, `berfRunningLB_eq_sup'`, `berfRunningUB_eq_inf'`,
  `mpbFirstPassSystemStoppingTime`, `ae_mpbFirstPassSystemStoppingTime_ne_top`.
* Section 4.1 (Equation (7)): `berfDummyMean_mono_threshold`,
  `berfWalk_antitone_threshold`, `berfDeclaredFeasible_mono_threshold`,
  `berfDeclaredInfeasible_anti_threshold`.
* Section 3.2 (Algorithms 2–4): `berfNotBothStrictUpdates_of_crossing`,
  `berfLastUpdate_crossing_dichotomy`, `berfInitialHeuristicCheck`,
  `berfInitialHeuristicCheck_isSome_iff`, `berfPassBStoppingTime`, `berfPassBAlgStoppingTime`,
  `berfPassNStoppingTime`, `berfPassBNStoppingTime`, `berfPassBStoppingTime_le_passBAlg`,
  `berfPassBNStoppingTime_eq_min`, `berfPassBNStoppingTime_le_passB`,
  `berfPassBNStoppingTime_le_passN`, `berfPassBNStoppingTime_le_passBAlg`,
  `mpbSystemPassBStoppingTime`, `mpbSystemPassBAlgStoppingTime`, `mpbSystemPassNStoppingTime`,
  `mpbSystemPassBNStoppingTime`, `mpbSystemPassBNStoppingTime_le_min`,
  `mpbSystemPassBNStoppingTime_le_passB`, `mpbSystemPassBNStoppingTime_le_passN`,
  `mpbSystemPassBNStoppingTime_le_passBAlg`.
-/

public section

namespace Papers.arxiv_2605_27237

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### 1. First-pass sequential monitoring walk, sample means, and decision events -/

section FirstPassMonitoring

/-- The **cumulative difference walk** `S(r) = ∑_{n < r} (Y_n - I_n)` comparing binary system
observations `Y : ℕ → Ω → ℤ` against dummy Bernoulli indicators generated from `U : ℕ → Ω → ℝ` at
threshold `h : ℝ`. -/
noncomputable def berfWalk {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ)
    (ω : Ω) : ℤ :=
  ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω)

/-- The **observation sample mean** `\bar{Y}(r) = (∑_{n < r} Y_n) / r` after `r` replications. -/
noncomputable def berfSampleMean {Ω : Type*} (Y : ℕ → Ω → ℤ) (r : ℕ) (ω : Ω) : ℝ :=
  (∑ n ∈ Finset.range r, (Y n ω : ℝ)) / (r : ℝ)

/-- The **dummy Bernoulli sample mean** `(∑_{n < r} I_n(h)) / r` after `r` replications. -/
noncomputable def berfDummyMean {Ω : Type*} (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) : ℝ :=
  (∑ n ∈ Finset.range r, (dummyBernoulli (U n) h ω : ℝ)) / (r : ℝ)

/-- Unfolding equation for `berfWalk`. -/
theorem berfWalk_def {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    berfWalk Y U h r ω = ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω) := by rfl

/-- Unfolding equation for `berfSampleMean`. -/
theorem berfSampleMean_def {Ω : Type*} (Y : ℕ → Ω → ℤ) (r : ℕ) (ω : Ω) :
    berfSampleMean Y r ω = (∑ n ∈ Finset.range r, (Y n ω : ℝ)) / (r : ℝ) := by rfl

/-- Unfolding equation for `berfDummyMean`. -/
theorem berfDummyMean_def {Ω : Type*} (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    berfDummyMean U h r ω =
      (∑ n ∈ Finset.range r, (dummyBernoulli (U n) h ω : ℝ)) / (r : ℝ) := by rfl

@[simp, grind =]
theorem berfWalk_zero {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    berfWalk Y U h 0 ω = 0 := by simp [berfWalk_def]

@[simp, grind =]
theorem berfWalk_succ {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    berfWalk Y U h (r + 1) ω = berfWalk Y U h r ω + (Y r ω - dummyBernoulli (U r) h ω) := by
  rw [berfWalk_def, Finset.sum_range_succ, ← berfWalk_def]

@[simp, grind =]
theorem berfSampleMean_zero {Ω : Type*} (Y : ℕ → Ω → ℤ) (ω : Ω) :
    berfSampleMean Y 0 ω = 0 := by simp [berfSampleMean_def]

@[simp, grind =]
theorem berfDummyMean_zero {Ω : Type*} (U : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    berfDummyMean U h 0 ω = 0 := by simp [berfDummyMean_def]

/-- Measurability of `berfWalk Y U h r` from coordinatewise measurability of `Y` and `U`. -/
@[fun_prop]
theorem measurable_berfWalk {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hU : ∀ n, Measurable (U n)) (h : ℝ) (r : ℕ) :
    Measurable (berfWalk Y U h r) :=
  Finset.measurable_sum (Finset.range r) fun n _ ↦
    (hY n).sub (measurable_dummyBernoulli (hU n) h)

/-- Measurability of `berfSampleMean Y r` from coordinatewise measurability of `Y`. -/
@[fun_prop]
theorem measurable_berfSampleMean {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℤ}
    (hY : ∀ n, Measurable (Y n)) (r : ℕ) : Measurable (berfSampleMean Y r) :=
  (Finset.measurable_sum (Finset.range r) fun n _ ↦
    (Measurable.of_discrete : Measurable (Int.cast : ℤ → ℝ)).comp (hY n)).div_const _

/-- Measurability of `berfDummyMean U h r` from coordinatewise measurability of `U`. -/
@[fun_prop]
theorem measurable_berfDummyMean {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → ℝ}
    (hU : ∀ n, Measurable (U n)) (h : ℝ) (r : ℕ) : Measurable (berfDummyMean U h r) :=
  (Finset.measurable_sum (Finset.range r) fun n _ ↦
    (Measurable.of_discrete : Measurable (Int.cast : ℤ → ℝ)).comp
      (measurable_dummyBernoulli (hU n) h)).div_const _

/-- For `0 < r`, the real cast of `berfWalk Y U h r ω` equals `r` times the difference of sample
means `berfSampleMean Y r ω - berfDummyMean U h r ω`. -/
theorem berfWalk_cast_eq_mul_sub {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) {r : ℕ}
    (hr : 0 < r) (ω : Ω) :
    (berfWalk Y U h r ω : ℝ) = (r : ℝ) * (berfSampleMean Y r ω - berfDummyMean U h r ω) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [berfWalk_def, berfSampleMean_def, berfDummyMean_def, Int.cast_sum]
  simp only [Int.cast_sub, Finset.sum_sub_distrib]
  field_simp [hr_ne]

/-- **Equivalence of lower random-walk exit and upper sample-mean boundary exit.** For `0 < r`,
`berfWalk Y U h r ω ≤ -H` holds if and only if
`berfSampleMean Y r ω + H / r ≤ berfDummyMean U h r ω`. -/
theorem berfWalk_le_neg_iff_sampleMean {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    {H r : ℕ} (hr : 0 < r) (ω : Ω) :
    berfWalk Y U h r ω ≤ -(H : ℤ) ↔
      berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [← Int.cast_le (R := ℝ), Int.cast_neg, Int.cast_natCast,
    berfWalk_cast_eq_mul_sub Y U h hr ω]
  constructor <;> intro hle
  · have hdiv := (le_div_iff₀' hr_pos).mpr hle
    rw [neg_div] at hdiv; linarith
  · refine (le_div_iff₀' hr_pos).mp ?_
    rw [neg_div]; linarith

/-- **Equivalence of upper random-walk exit and lower sample-mean boundary exit.** For `0 < r`,
`H ≤ berfWalk Y U h r ω` holds if and only if
`berfDummyMean U h r ω ≤ berfSampleMean Y r ω - H / r`. -/
theorem berfWalk_ge_iff_sampleMean {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    {H r : ℕ} (hr : 0 < r) (ω : Ω) :
    (H : ℤ) ≤ berfWalk Y U h r ω ↔
      berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [← Int.cast_le (R := ℝ), Int.cast_natCast, berfWalk_cast_eq_mul_sub Y U h hr ω]
  constructor <;> intro hle
  · have hdiv := (div_le_iff₀' hr_pos).mpr hle; linarith
  · exact (div_le_iff₀' hr_pos).mp (by linarith)

/-- The **first-pass stopping time** at which `berfWalk Y U h · ω` first exits `(-H, H)` into
`Set.Iic (-H) ∪ Set.Ici H`. -/
noncomputable def berfStoppingTime {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    (ω : Ω) : WithTop ℕ :=
  hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)) 0
    (fun r ↦ berfWalk Y U h r ω)

/-- The **first-pass feasible decision event**, on which `berfWalk Y U h` enters `Set.Iic (-H)`
strictly before `Set.Ici H`. -/
noncomputable def berfDeclaredFeasible {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) : Set Ω :=
  (fun ω r ↦ berfWalk Y U h r ω) ⁻¹' hitBeforeEvent (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ))

/-- The **first-pass infeasible decision event**, on which `berfWalk Y U h` enters `Set.Ici H`
strictly before `Set.Iic (-H)`. -/
noncomputable def berfDeclaredInfeasible {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) : Set Ω :=
  (fun ω r ↦ berfWalk Y U h r ω) ⁻¹' hitBeforeEvent (Set.Ici (H : ℤ)) (Set.Iic (-(H : ℤ)))

/-- Unfolding equation for `berfStoppingTime`. -/
theorem berfStoppingTime_def {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    (ω : Ω) :
    berfStoppingTime H Y U h ω =
      hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)) 0
        (fun r ↦ berfWalk Y U h r ω) := by rfl

/-- Unfolding equation for `berfDeclaredFeasible`. -/
theorem berfDeclaredFeasible_def {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    berfDeclaredFeasible H Y U h =
      (fun ω r ↦ berfWalk Y U h r ω) ⁻¹'
        hitBeforeEvent (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ)) := by rfl

/-- Unfolding equation for `berfDeclaredInfeasible`. -/
theorem berfDeclaredInfeasible_def {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    berfDeclaredInfeasible H Y U h =
      (fun ω r ↦ berfWalk Y U h r ω) ⁻¹'
        hitBeforeEvent (Set.Ici (H : ℤ)) (Set.Iic (-(H : ℤ))) := by rfl

@[simp, grind =]
theorem mem_berfDeclaredFeasible_iff {Ω : Type*} {H : ℕ} {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    {h : ℝ} {ω : Ω} :
    ω ∈ berfDeclaredFeasible H Y U h ↔
      hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h r ω) <
        hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h r ω) := by
  rw [berfDeclaredFeasible_def, Set.mem_preimage, mem_hitBeforeEvent_iff]

@[simp, grind =]
theorem mem_berfDeclaredInfeasible_iff {Ω : Type*} {H : ℕ} {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    {h : ℝ} {ω : Ω} :
    ω ∈ berfDeclaredInfeasible H Y U h ↔
      hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h r ω) <
        hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h r ω) := by
  rw [berfDeclaredInfeasible_def, Set.mem_preimage, mem_hitBeforeEvent_iff]

/-- `berfStoppingTime` equals the minimum of the lower-ray and upper-ray entrance times. -/
theorem berfStoppingTime_eq_min {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    (ω : Ω) :
    berfStoppingTime H Y U h ω =
      min (hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h r ω))
        (hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h r ω)) := by
  rw [berfStoppingTime_def]
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [min_le_iff]
  change hittingAfter _ _ 0 _ ≤ WithTop.some m ↔
    hittingAfter _ _ 0 _ ≤ WithTop.some m ∨ hittingAfter _ _ 0 _ ≤ WithTop.some m
  rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
  simp only [Set.mem_union, and_or_left, exists_or]

/-- Measurability of the stopping time `berfStoppingTime H Y U h`. -/
@[fun_prop]
theorem measurable_berfStoppingTime {Ω : Type*} [MeasurableSpace Ω] (H : ℕ) {Y : ℕ → Ω → ℤ}
    {U : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hU : ∀ n, Measurable (U n)) (h : ℝ) :
    Measurable (berfStoppingTime H Y U h) :=
  ((Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
    (MeasurableSet.of_discrete : MeasurableSet (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)))).measurable')
    |>.comp (measurable_pi_iff.mpr fun r ↦ measurable_berfWalk hY hU h r)

/-- Measurability of `berfDeclaredFeasible H Y U h`. -/
theorem measurableSet_berfDeclaredFeasible {Ω : Type*} [MeasurableSpace Ω] (H : ℕ)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hU : ∀ n, Measurable (U n))
    (h : ℝ) : MeasurableSet (berfDeclaredFeasible H Y U h) :=
  (measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete).preimage
    (measurable_pi_iff.mpr fun r ↦ measurable_berfWalk hY hU h r)

/-- Measurability of `berfDeclaredInfeasible H Y U h`. -/
theorem measurableSet_berfDeclaredInfeasible {Ω : Type*} [MeasurableSpace Ω] (H : ℕ)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hU : ∀ n, Measurable (U n))
    (h : ℝ) : MeasurableSet (berfDeclaredInfeasible H Y U h) :=
  (measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete).preimage
    (measurable_pi_iff.mpr fun r ↦ measurable_berfWalk hY hU h r)

/-- When `0 < H`, `berfStoppingTime H Y U h ω` is strictly positive because `berfWalk` starts at
`0 ∈ (-H, H)`. -/
theorem berfStoppingTime_pos {Ω : Type*} {H : ℕ} (hH : 0 < H) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) : (0 : WithTop ℕ) < berfStoppingTime H Y U h ω := by
  by_contra! hle
  have hle' : berfStoppingTime H Y U h ω ≤ WithTop.some 0 := hle
  rw [berfStoppingTime_def, hittingAfter_le_iff (i := 0)] at hle'
  obtain ⟨j, ⟨_, hj0⟩, hjmem⟩ := hle'
  have hj_eq : j = 0 := by omega
  dsimp only at hjmem
  rw [hj_eq, berfWalk_zero] at hjmem
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici] at hjmem
  omega

/-- The feasible and infeasible decision events are disjoint. -/
theorem disjoint_berfDeclaredFeasible_berfDeclaredInfeasible {Ω : Type*} (H : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    Disjoint (berfDeclaredFeasible H Y U h) (berfDeclaredInfeasible H Y U h) :=
  Set.disjoint_left.mpr fun _ hf hi ↦
    lt_asymm (mem_berfDeclaredFeasible_iff.mp hf) (mem_berfDeclaredInfeasible_iff.mp hi)

private lemma mem_set_of_hittingAfter_eq_coe {S : Type*} {A : Set S} {w : ℕ → S} {k : ℕ}
    (h : hittingAfter (fun r w ↦ w r) A 0 w = (k : WithTop ℕ)) : w k ∈ A := by
  have hm := hittingAfter_mem_set_of_ne_top (u := fun r (w : ℕ → S) ↦ w r)
    (s := A) (n := 0) (ω := w) (h ▸ WithTop.coe_ne_top)
  rwa [show (hittingAfter (fun r (w : ℕ → S) ↦ w r) A 0 w).untopA = k by rw [h]; rfl] at hm

/-- For `0 < H`, finite termination `{ω | berfStoppingTime H Y U h ω ≠ ⊤}` partitions into
`berfDeclaredFeasible H Y U h ∪ berfDeclaredInfeasible H Y U h`. -/
theorem berfDeclaredFeasible_union_berfDeclaredInfeasible {Ω : Type*} {H : ℕ} (hH : 0 < H)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    berfDeclaredFeasible H Y U h ∪ berfDeclaredInfeasible H Y U h =
      {ω | berfStoppingTime H Y U h ω ≠ ⊤} := by
  ext ω
  simp only [Set.mem_union, mem_berfDeclaredFeasible_iff, mem_berfDeclaredInfeasible_iff,
    Set.mem_ofPred_eq, berfStoppingTime_eq_min]
  set tL := hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h r ω)
  set tU := hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h r ω)
  refine ⟨fun hlt ↦ ?_, fun hne ↦ ?_⟩
  · rcases hlt with hlt | hlt
    · exact ((min_le_left tL tU).trans_lt (lt_of_lt_of_le hlt le_top)).ne
    · exact ((min_le_right tL tU).trans_lt (lt_of_lt_of_le hlt le_top)).ne
  · rcases lt_trichotomy tL tU with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      cases htL : tL with
      | top => rw [← heq, min_self, htL] at hne; exact hne rfl
      | coe k =>
        have hmL := mem_set_of_hittingAfter_eq_coe htL
        have hmU := mem_set_of_hittingAfter_eq_coe (heq ▸ htL)
        simp only [Set.mem_Iic, Set.mem_Ici] at hmL hmU
        omega
    · exact Or.inr hgt

/-- **Stopped-walk characterization of `berfDeclaredFeasible`.** When `0 < H` and
`berfStoppingTime H Y U h ω = (r : WithTop ℕ)`, `ω` belongs to `berfDeclaredFeasible H Y U h` if and
only if `berfWalk Y U h r ω ≤ -H`. -/
theorem mem_berfDeclaredFeasible_iff_stopped_le {Ω : Type*} {H r : ℕ} (hH : 0 < H)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfStoppingTime H Y U h ω = (r : WithTop ℕ)) :
    ω ∈ berfDeclaredFeasible H Y U h ↔ berfWalk Y U h r ω ≤ -(H : ℤ) := by
  rw [berfStoppingTime_eq_min] at hstop
  rw [mem_berfDeclaredFeasible_iff]
  set tL := hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h r ω)
  set tU := hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h r ω)
  have hr_le_L : (r : WithTop ℕ) ≤ tL := hstop ▸ min_le_left tL tU
  have hr_le_U : (r : WithTop ℕ) ≤ tU := hstop ▸ min_le_right tL tU
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have htL_eq : tL = (r : WithTop ℕ) := by rwa [min_eq_left hlt.le] at hstop
    exact Set.mem_Iic.mp (mem_set_of_hittingAfter_eq_coe htL_eq)
  · have htL_eq : tL = (r : WithTop ℕ) :=
      le_antisymm (hittingAfter_le_of_mem (Nat.zero_le r) hle) hr_le_L
    rw [htL_eq]
    refine lt_of_le_of_ne hr_le_U fun hU_eq ↦ ?_
    have hmU := Set.mem_Ici.mp (mem_set_of_hittingAfter_eq_coe hU_eq.symm)
    omega

/-- **Stopped-walk characterization of `berfDeclaredInfeasible`.** When `0 < H` and
`berfStoppingTime H Y U h ω = (r : WithTop ℕ)`, `ω` belongs to `berfDeclaredInfeasible H Y U h` if
and only if `H ≤ berfWalk Y U h r ω`. -/
theorem mem_berfDeclaredInfeasible_iff_stopped_ge {Ω : Type*} {H r : ℕ} (hH : 0 < H)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfStoppingTime H Y U h ω = (r : WithTop ℕ)) :
    ω ∈ berfDeclaredInfeasible H Y U h ↔ (H : ℤ) ≤ berfWalk Y U h r ω := by
  rw [berfStoppingTime_eq_min] at hstop
  rw [mem_berfDeclaredInfeasible_iff]
  set tL := hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h r ω)
  set tU := hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h r ω)
  have hr_le_L : (r : WithTop ℕ) ≤ tL := hstop ▸ min_le_left tL tU
  have hr_le_U : (r : WithTop ℕ) ≤ tU := hstop ▸ min_le_right tL tU
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have htU_eq : tU = (r : WithTop ℕ) := by rwa [min_eq_right hlt.le] at hstop
    exact Set.mem_Ici.mp (mem_set_of_hittingAfter_eq_coe htU_eq)
  · have htU_eq : tU = (r : WithTop ℕ) :=
      le_antisymm (hittingAfter_le_of_mem (Nat.zero_le r) hge) hr_le_U
    rw [htU_eq]
    refine lt_of_le_of_ne hr_le_L fun hL_eq ↦ ?_
    have hmL := Set.mem_Iic.mp (mem_set_of_hittingAfter_eq_coe hL_eq.symm)
    omega

/-- **Stopped sample-mean characterization of `berfDeclaredFeasible`.** When `0 < H` and
`berfStoppingTime H Y U h ω = (r : WithTop ℕ)`, `ω ∈ berfDeclaredFeasible H Y U h` holds iff
`berfSampleMean Y r ω + H / r ≤ berfDummyMean U h r ω`. -/
theorem mem_berfDeclaredFeasible_iff_stopped_sampleMean {Ω : Type*} {H r : ℕ} (hH : 0 < H)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfStoppingTime H Y U h ω = (r : WithTop ℕ)) :
    ω ∈ berfDeclaredFeasible H Y U h ↔
      berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω := by
  have hpos := berfStoppingTime_pos hH Y U h ω
  rw [hstop] at hpos
  exact (mem_berfDeclaredFeasible_iff_stopped_le hH hstop).trans
    (berfWalk_le_neg_iff_sampleMean Y U h (WithTop.coe_lt_coe.mp hpos) ω)

/-- **Stopped sample-mean characterization of `berfDeclaredInfeasible`.** When `0 < H` and
`berfStoppingTime H Y U h ω = (r : WithTop ℕ)`, `ω ∈ berfDeclaredInfeasible H Y U h` holds iff
`berfDummyMean U h r ω ≤ berfSampleMean Y r ω - H / r`. -/
theorem mem_berfDeclaredInfeasible_iff_stopped_sampleMean {Ω : Type*} {H r : ℕ} (hH : 0 < H)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfStoppingTime H Y U h ω = (r : WithTop ℕ)) :
    ω ∈ berfDeclaredInfeasible H Y U h ↔
      berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ) := by
  have hpos := berfStoppingTime_pos hH Y U h ω
  rw [hstop] at hpos
  exact (mem_berfDeclaredInfeasible_iff_stopped_ge hH hstop).trans
    (berfWalk_ge_iff_sampleMean Y U h (WithTop.coe_lt_coe.mp hpos) ω)

/-- Almost-sure finite termination of `berfStoppingTime` under independent Bernoulli observations
and `[0, 1]`-uniform random numbers across all `p : unitInterval`. -/
theorem ae_berfStoppingTime_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P {ω | berfStoppingTime H Y U h ω ≠ ⊤} = 1 :=
  ae_finite_exit_partialSums_sub_dummyBernoulli hh0 hh1 hH hY_meas hY_indep hY_law
    hU_meas hU_indep hU_unif hYU_indep

/-- Exact lower absorption probability of `berfDeclaredFeasible` for `0 < (p : ℝ) < 1`. -/
theorem measureReal_berfDeclaredFeasible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) {H : ℕ} (hH : 0 < H) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real (berfDeclaredFeasible H Y U h) = berfLowerAbsorptionFormula (p : ℝ) h H :=
  measureReal_lower_absorption_partialSums_sub_dummyBernoulli hp0 hp1 hh0 hh1 hH
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

/-- Exact upper absorption probability of `berfDeclaredInfeasible` for `0 < (p : ℝ) < 1`. -/
theorem measureReal_berfDeclaredInfeasible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) {H : ℕ} (hH : 0 < H) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real (berfDeclaredInfeasible H Y U h) = 1 - berfLowerAbsorptionFormula (p : ℝ) h H :=
  measureReal_upper_absorption_partialSums_sub_dummyBernoulli hp0 hp1 hh0 hh1 hH
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

/-- Boundary lower absorption probability `P.real (berfDeclaredFeasible H Y U h) = 1` at `p = 0`. -/
theorem measureReal_berfDeclaredFeasible_of_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp0 : (p : ℝ) = 0) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ}
    (hH : 0 < H) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real (berfDeclaredFeasible H Y U h) = 1 :=
  measureReal_lower_absorption_partialSums_sub_dummyBernoulli_of_eq_zero hp0 hh0 hh1 hH
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

/-- Boundary upper absorption probability `P.real (berfDeclaredInfeasible H Y U h) = 1` at `p = 1`.
-/
theorem measureReal_berfDeclaredInfeasible_of_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp1 : (p : ℝ) = 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ}
    (hH : 0 < H) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real (berfDeclaredInfeasible H Y U h) = 1 :=
  measureReal_upper_absorption_partialSums_sub_dummyBernoulli_of_eq_one hp1 hh0 hh1 hH
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

/-- Exact expected value of `berfStoppingTime` for `0 < (p : ℝ) < 1`. -/
theorem toReal_lintegral_berfStoppingTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) {H : ℕ} (hH : 0 < H) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    (∫⁻ ω, ENat.toENNReal (berfStoppingTime H Y U h ω) ∂P).toReal =
      berfExpectedStoppingFormula (p : ℝ) h H :=
  toReal_lintegral_hittingAfter_partialSums_sub_dummyBernoulli hp0 hp1 hh0 hh1 hH
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

end FirstPassMonitoring

/-! ### 2. Pathwise threshold coupling monotonicity -/

section ThresholdCoupling

/-- Driven by a shared uniform sequence `U`, `berfDummyMean U · r ω` is monotone in the threshold.
-/
theorem berfDummyMean_mono_threshold {Ω : Type*} (U : ℕ → Ω → ℝ) {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂)
    (r : ℕ) (ω : Ω) : berfDummyMean U h₁ r ω ≤ berfDummyMean U h₂ r ω := by
  rw [berfDummyMean_def, berfDummyMean_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun n _ ↦ Int.cast_le.mpr (dummyBernoulli_mono_threshold (U n) hle ω))
    (Nat.cast_nonneg r)

/-- **Pathwise antitone threshold coupling of `berfWalk`.** Sharing the uniform sequence `U`, if
`h₁ ≤ h₂` then `berfWalk Y U h₂ r ω ≤ berfWalk Y U h₁ r ω` at every replication count `r`. -/
theorem berfWalk_antitone_threshold {Ω : Type*} (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) {h₁ h₂ : ℝ}
    (hle : h₁ ≤ h₂) (r : ℕ) (ω : Ω) : berfWalk Y U h₂ r ω ≤ berfWalk Y U h₁ r ω := by
  rw [berfWalk_def, berfWalk_def]
  exact Finset.sum_le_sum fun n _ ↦
    sub_le_sub_left (dummyBernoulli_mono_threshold (U n) hle ω) (Y n ω)

/-- **Pathwise inclusion of feasible decision events across thresholds.** When `h₁ ≤ h₂` under a
shared uniform sequence `U`, `berfDeclaredFeasible H Y U h₁ ⊆ berfDeclaredFeasible H Y U h₂`. -/
theorem berfDeclaredFeasible_mono_threshold {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    berfDeclaredFeasible H Y U h₁ ⊆ berfDeclaredFeasible H Y U h₂ := by
  intro ω hω
  rw [mem_berfDeclaredFeasible_iff] at hω ⊢
  set tL₁ := hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h₁ r ω)
  set tU₁ := hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h₁ r ω)
  cases htL₁ : tL₁ with
  | top => rw [htL₁] at hω; exact absurd hω not_top_lt
  | coe r =>
    have hmL₁ := Set.mem_Iic.mp (mem_set_of_hittingAfter_eq_coe htL₁)
    have htL₂_le :
        hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h₂ r ω) ≤
          (r : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le r)
        (Set.mem_Iic.mpr ((berfWalk_antitone_threshold Y U hle r ω).trans hmL₁))
    have hnot_U₁ : ¬ tU₁ ≤ WithTop.some r := not_le_of_gt (htL₁ ▸ hω)
    rw [hittingAfter_le_iff (i := r)] at hnot_U₁; push Not at hnot_U₁
    have hlt_U₂ : (r : WithTop ℕ) <
        hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h₂ r ω) := by
      by_contra! hle_U₂
      have hle_U₂' :
          hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h₂ r ω) ≤
            WithTop.some r := hle_U₂
      rw [hittingAfter_le_iff (i := r)] at hle_U₂'
      obtain ⟨k, hk, hkH⟩ := hle_U₂'
      have hkH₁ : berfWalk Y U h₁ k ω < (H : ℤ) := lt_of_not_ge (hnot_U₁ k hk)
      have hk_anti := berfWalk_antitone_threshold Y U hle k ω
      dsimp only at hkH; rw [Set.mem_Ici] at hkH; omega
    exact lt_of_le_of_lt htL₂_le hlt_U₂

/-- **Pathwise antitone inclusion of infeasible decision events across thresholds.** When `h₁ ≤ h₂`
under a shared uniform sequence `U`,
`berfDeclaredInfeasible H Y U h₂ ⊆ berfDeclaredInfeasible H Y U h₁`. -/
theorem berfDeclaredInfeasible_anti_threshold {Ω : Type*} (H : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    berfDeclaredInfeasible H Y U h₂ ⊆ berfDeclaredInfeasible H Y U h₁ := by
  intro ω hω
  rw [mem_berfDeclaredInfeasible_iff] at hω ⊢
  set tU₂ := hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h₂ r ω)
  set tL₂ := hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h₂ r ω)
  cases htU₂ : tU₂ with
  | top => rw [htU₂] at hω; exact absurd hω not_top_lt
  | coe r =>
    have hmU₂ := Set.mem_Ici.mp (mem_set_of_hittingAfter_eq_coe htU₂)
    have htU₁_le :
        hittingAfter (fun r w ↦ w r) (Set.Ici (H : ℤ)) 0 (fun r ↦ berfWalk Y U h₁ r ω) ≤
          (r : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le r)
        (Set.mem_Ici.mpr (hmU₂.trans (berfWalk_antitone_threshold Y U hle r ω)))
    have hnot_L₂ : ¬ tL₂ ≤ WithTop.some r := not_le_of_gt (htU₂ ▸ hω)
    rw [hittingAfter_le_iff (i := r)] at hnot_L₂; push Not at hnot_L₂
    have hlt_L₁ : (r : WithTop ℕ) <
        hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun r ↦ berfWalk Y U h₁ r ω) := by
      by_contra! hle_L₁
      have hle_L₁' :
          hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ))) 0 (fun k ↦ berfWalk Y U h₁ k ω) ≤
            WithTop.some r := hle_L₁
      rw [hittingAfter_le_iff (i := r)] at hle_L₁'
      obtain ⟨k, hk, hkH⟩ := hle_L₁'
      have hkH₂ : -(H : ℤ) < berfWalk Y U h₂ k ω := lt_of_not_ge (hnot_L₂ k hk)
      have hk_anti := berfWalk_antitone_threshold Y U hle k ω
      dsimp only at hkH; rw [Set.mem_Iic] at hkH; omega
    exact lt_of_le_of_lt htU₁_le hlt_L₁

end ThresholdCoupling

/-! ### 3. Running envelope statistics `v^{LB}`, `v^{UB}`, and `LAST` tracker -/

section RunningEnvelope

/-- Joint recursive state `(v^{LB}, v^{UB}, LAST)` after `r` observations, initialized before
`r = 1` with `LAST = .none`, setting `(mean 1 - H, mean 1 + H, .ub)` at `r = 1` (since `v^{LB}`
updates from `-∞` and `v^{UB}` then updates from `+∞`), and at `r + 2` updating `v^{LB}` first and
`v^{UB}` second. -/
noncomputable def berfEnvelopeState {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) :
    ℕ → Ω → ℝ × ℝ × LastBoundUpdate
  | 0, _ => (0, 0, .none)
  | 1, ω =>
      (berfSampleMean Y 1 ω - (H : ℝ) / (1 : ℝ),
       berfSampleMean Y 1 ω + (H : ℝ) / (1 : ℝ),
       .ub)
  | r + 2, ω => by
      classical
      let prev := berfEnvelopeState Y H (r + 1) ω
      let candLB := berfSampleMean Y (r + 2) ω - (H : ℝ) / ((r + 2 : ℕ) : ℝ)
      let candUB := berfSampleMean Y (r + 2) ω + (H : ℝ) / ((r + 2 : ℕ) : ℝ)
      let last₁ := if prev.1 < candLB then LastBoundUpdate.lb else prev.2.2
      let last₂ := if candUB < prev.2.1 then LastBoundUpdate.ub else last₁
      exact (max prev.1 candLB, min prev.2.1 candUB, last₂)

/-- Running lower envelope statistic `v^{LB}(r) = max_{1 ≤ t ≤ r} (\bar{Y}(t) - H / t)`. -/
noncomputable def berfRunningLB {Ω : Type*} (Y : ℕ → Ω → ℤ) (H r : ℕ) (ω : Ω) : ℝ :=
  (berfEnvelopeState Y H r ω).1

/-- Running upper envelope statistic `v^{UB}(r) = min_{1 ≤ t ≤ r} (\bar{Y}(t) + H / t)`. -/
noncomputable def berfRunningUB {Ω : Type*} (Y : ℕ → Ω → ℤ) (H r : ℕ) (ω : Ω) : ℝ :=
  (berfEnvelopeState Y H r ω).2.1

/-- Tracker `LAST(r)` recording whether `v^{LB}` or `v^{UB}` updated most recently up to stage `r`.
-/
noncomputable def berfLastUpdate {Ω : Type*} (Y : ℕ → Ω → ℤ) (H r : ℕ) (ω : Ω) : LastBoundUpdate :=
  (berfEnvelopeState Y H r ω).2.2

/-- Unfolding equation for `berfRunningLB`. -/
theorem berfRunningLB_def {Ω : Type*} (Y : ℕ → Ω → ℤ) (H r : ℕ) (ω : Ω) :
    berfRunningLB Y H r ω = (berfEnvelopeState Y H r ω).1 := by rfl

/-- Unfolding equation for `berfRunningUB`. -/
theorem berfRunningUB_def {Ω : Type*} (Y : ℕ → Ω → ℤ) (H r : ℕ) (ω : Ω) :
    berfRunningUB Y H r ω = (berfEnvelopeState Y H r ω).2.1 := by rfl

/-- Unfolding equation for `berfLastUpdate`. -/
theorem berfLastUpdate_def {Ω : Type*} (Y : ℕ → Ω → ℤ) (H r : ℕ) (ω : Ω) :
    berfLastUpdate Y H r ω = (berfEnvelopeState Y H r ω).2.2 := by rfl

@[simp, grind =]
theorem berfRunningLB_zero {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) (ω : Ω) :
    berfRunningLB Y H 0 ω = 0 := by rfl

@[simp, grind =]
theorem berfRunningUB_zero {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) (ω : Ω) :
    berfRunningUB Y H 0 ω = 0 := by rfl

@[simp, grind =]
theorem berfRunningLB_one {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) (ω : Ω) :
    berfRunningLB Y H 1 ω = berfSampleMean Y 1 ω - (H : ℝ) := by
  simp [berfRunningLB_def, berfEnvelopeState]

@[simp, grind =]
theorem berfRunningUB_one {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) (ω : Ω) :
    berfRunningUB Y H 1 ω = berfSampleMean Y 1 ω + (H : ℝ) := by
  simp [berfRunningUB_def, berfEnvelopeState]

@[simp, grind =]
theorem berfLastUpdate_zero {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) (ω : Ω) :
    berfLastUpdate Y H 0 ω = .none := by rfl

@[simp, grind =]
theorem berfLastUpdate_one {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) (ω : Ω) :
    berfLastUpdate Y H 1 ω = .ub := by rfl

/-- One-step recurrence of `berfRunningLB` for `1 ≤ r`. -/
theorem berfRunningLB_succ_of_one_le {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (ω : Ω) :
    berfRunningLB Y H (r + 1) ω =
      max (berfRunningLB Y H r ω)
        (berfSampleMean Y (r + 1) ω - (H : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- One-step recurrence of `berfRunningUB` for `1 ≤ r`. -/
theorem berfRunningUB_succ_of_one_le {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (ω : Ω) :
    berfRunningUB Y H (r + 1) ω =
      min (berfRunningUB Y H r ω)
        (berfSampleMean Y (r + 1) ω + (H : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- One-step recurrence of `berfLastUpdate` for `1 ≤ r`. -/
theorem berfLastUpdate_succ_of_one_le {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (ω : Ω)
    [Decidable (berfSampleMean Y (r + 1) ω + (H : ℝ) / ((r + 1 : ℕ) : ℝ) <
      berfRunningUB Y H r ω)]
    [Decidable (berfRunningLB Y H r ω <
      berfSampleMean Y (r + 1) ω - (H : ℝ) / ((r + 1 : ℕ) : ℝ))] :
    berfLastUpdate Y H (r + 1) ω =
      if berfSampleMean Y (r + 1) ω + (H : ℝ) / ((r + 1 : ℕ) : ℝ) < berfRunningUB Y H r ω
      then .ub
      else if berfRunningLB Y H r ω <
        berfSampleMean Y (r + 1) ω - (H : ℝ) / ((r + 1 : ℕ) : ℝ)
      then .lb else berfLastUpdate Y H r ω := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  classical
  have hL : berfLastUpdate Y H (t + 1 + 1) ω =
      if berfSampleMean Y (t + 2) ω + (H : ℝ) / ((t + 2 : ℕ) : ℝ) <
          (berfEnvelopeState Y H (t + 1) ω).2.1 then .ub
      else if (berfEnvelopeState Y H (t + 1) ω).1 <
          berfSampleMean Y (t + 2) ω - (H : ℝ) / ((t + 2 : ℕ) : ℝ) then .lb
      else (berfEnvelopeState Y H (t + 1) ω).2.2 := rfl
  rw [hL]
  dsimp only [berfRunningUB, berfRunningLB, berfLastUpdate]
  simp only [show t + 1 + 1 = t + 2 from rfl]

/-- For every `1 ≤ r`, `berfLastUpdate Y H r ω` is either `.lb` or `.ub`. -/
theorem berfLastUpdate_eq_lb_or_ub {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (ω : Ω) : berfLastUpdate Y H r ω = .lb ∨ berfLastUpdate Y H r ω = .ub := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih =>
    classical
    let stepLast := if berfSampleMean Y (k + 2) ω + (H : ℝ) / ((k + 2 : ℕ) : ℝ) <
          berfRunningUB Y H (k + 1) ω then LastBoundUpdate.ub
        else if berfRunningLB Y H (k + 1) ω <
          berfSampleMean Y (k + 2) ω - (H : ℝ) / ((k + 2 : ℕ) : ℝ) then LastBoundUpdate.lb
        else berfLastUpdate Y H (k + 1) ω
    change stepLast = LastBoundUpdate.lb ∨ stepLast = LastBoundUpdate.ub
    dsimp only [stepLast]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact ih (by omega)

/-- **Closed-form running maximum formula for `berfRunningLB`.** For `1 ≤ r`,
`berfRunningLB Y H r ω = max_{t ∈ [1, r]} (\bar{Y}(t) - H / t)`. -/
theorem berfRunningLB_eq_sup' {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r) (ω : Ω) :
    berfRunningLB Y H r ω =
      (Finset.Icc 1 r).sup' (Finset.nonempty_Icc.mpr hr)
        (fun t ↦ berfSampleMean Y t ω - (H : ℝ) / (t : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hIcc : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [berfRunningLB_succ_of_one_le Y H hk1 ω, ih hk1]
    simp_rw [hIcc]
    rw [Finset.sup'_insert (Finset.nonempty_Icc.mpr hk1), max_comm]

/-- **Closed-form running minimum formula for `berfRunningUB`.** For `1 ≤ r`,
`berfRunningUB Y H r ω = min_{t ∈ [1, r]} (\bar{Y}(t) + H / t)`. -/
theorem berfRunningUB_eq_inf' {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r) (ω : Ω) :
    berfRunningUB Y H r ω =
      (Finset.Icc 1 r).inf' (Finset.nonempty_Icc.mpr hr)
        (fun t ↦ berfSampleMean Y t ω + (H : ℝ) / (t : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hIcc : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [berfRunningUB_succ_of_one_le Y H hk1 ω, ih hk1]
    simp_rw [hIcc]
    rw [Finset.inf'_insert (Finset.nonempty_Icc.mpr hk1), min_comm]

/-- `berfRunningLB` is nondecreasing across stages `1 ≤ r₁ ≤ r₂`. -/
theorem berfRunningLB_mono {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hle : r₁ ≤ r₂) (ω : Ω) : berfRunningLB Y H r₁ ω ≤ berfRunningLB Y H r₂ ω := by
  rw [berfRunningLB_eq_sup' Y H hr₁ ω, berfRunningLB_eq_sup' Y H (hr₁.trans hle) ω]
  exact Finset.sup'_mono _ (Finset.Icc_subset_Icc_right hle) (Finset.nonempty_Icc.mpr hr₁)

/-- `berfRunningUB` is nonincreasing across stages `1 ≤ r₁ ≤ r₂`. -/
theorem berfRunningUB_anti {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hle : r₁ ≤ r₂) (ω : Ω) : berfRunningUB Y H r₂ ω ≤ berfRunningUB Y H r₁ ω := by
  rw [berfRunningUB_eq_inf' Y H hr₁ ω, berfRunningUB_eq_inf' Y H (hr₁.trans hle) ω]
  exact Finset.inf'_mono _ (Finset.Icc_subset_Icc_right hle) (Finset.nonempty_Icc.mpr hr₁)

/-- **Instantaneous lower sandwich.** For `1 ≤ r`, `\bar{Y}(r) - H / r ≤ berfRunningLB Y H r ω`. -/
theorem sub_le_berfRunningLB {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r) (ω : Ω) :
    berfSampleMean Y r ω - (H : ℝ) / (r : ℝ) ≤ berfRunningLB Y H r ω := by
  rw [berfRunningLB_eq_sup' Y H hr ω]
  exact Finset.le_sup' (fun t : ℕ ↦ berfSampleMean Y t ω - (H : ℝ) / (t : ℝ))
    (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)

/-- **Instantaneous upper sandwich.** For `1 ≤ r`, `berfRunningUB Y H r ω ≤ \bar{Y}(r) + H / r`. -/
theorem berfRunningUB_le_add {Ω : Type*} (Y : ℕ → Ω → ℤ) (H : ℕ) {r : ℕ} (hr : 1 ≤ r) (ω : Ω) :
    berfRunningUB Y H r ω ≤ berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) := by
  rw [berfRunningUB_eq_inf' Y H hr ω]
  exact Finset.inf'_le (fun t : ℕ ↦ berfSampleMean Y t ω + (H : ℝ) / (t : ℝ))
    (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)

/-- **Mutual exclusion of simultaneous bound updates at an envelope crossing.** When `0 < H`,
`1 ≤ r`, `berfRunningLB Y H r ω < berfRunningUB Y H r ω`, and the bounds cross at stage `r + 1`
(`berfRunningUB Y H (r + 1) ω ≤ berfRunningLB Y H (r + 1) ω`), `v^{LB}` and `v^{UB}` cannot both
strictly update at stage `r + 1`. -/
theorem berfNotBothStrictUpdates_of_crossing {Ω : Type*} (Y : ℕ → Ω → ℤ) {H r : ℕ} (hH : 0 < H)
    (hr : 1 ≤ r) {ω : Ω}
    (hcrossed : berfRunningUB Y H (r + 1) ω ≤ berfRunningLB Y H (r + 1) ω) :
    ¬ (berfRunningLB Y H r ω < berfSampleMean Y (r + 1) ω - (H : ℝ) / ((r + 1 : ℕ) : ℝ) ∧
        berfSampleMean Y (r + 1) ω + (H : ℝ) / ((r + 1 : ℕ) : ℝ) < berfRunningUB Y H r ω) := by
  rintro ⟨hLB, hUB⟩
  have hpos : 0 < (H : ℝ) / ((r + 1 : ℕ) : ℝ) := by positivity
  rw [berfRunningLB_succ_of_one_le Y H hr ω, berfRunningUB_succ_of_one_le Y H hr ω,
    max_eq_right hLB.le, min_eq_right hUB.le] at hcrossed
  linarith

/-- **Exact `LAST` crossing dichotomy.** If `0 < H`, `1 ≤ r`, `berfRunningLB Y H r ω <
berfRunningUB Y H r ω`, and `berfRunningUB Y H (r + 1) ω ≤ berfRunningLB Y H (r + 1) ω`, then
either `berfLastUpdate Y H (r + 1) ω = .lb` with `berfRunningUB` unchanged (`v^{UB}(r + 1) =
v^{UB}(r)`), or `berfLastUpdate Y H (r + 1) ω = .ub` with `berfRunningLB` unchanged
(`v^{LB}(r + 1) = v^{LB}(r)`). -/
theorem berfLastUpdate_crossing_dichotomy {Ω : Type*} (Y : ℕ → Ω → ℤ) {H r : ℕ} (hH : 0 < H)
    (hr : 1 ≤ r) {ω : Ω} (huncrossed : berfRunningLB Y H r ω < berfRunningUB Y H r ω)
    (hcrossed : berfRunningUB Y H (r + 1) ω ≤ berfRunningLB Y H (r + 1) ω) :
    (berfLastUpdate Y H (r + 1) ω = .lb ∧
        berfRunningUB Y H (r + 1) ω = berfRunningUB Y H r ω) ∨
      (berfLastUpdate Y H (r + 1) ω = .ub ∧
        berfRunningLB Y H (r + 1) ω = berfRunningLB Y H r ω) := by
  have hnot_both := berfNotBothStrictUpdates_of_crossing Y hH hr hcrossed
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  set candLB := berfSampleMean Y (k + 2) ω - (H : ℝ) / ((k + 2 : ℕ) : ℝ)
  set candUB := berfSampleMean Y (k + 2) ω + (H : ℝ) / ((k + 2 : ℕ) : ℝ)
  have hlast_eq : berfLastUpdate Y H (k + 2) ω = by
      classical
      exact if candUB < berfRunningUB Y H (k + 1) ω then LastBoundUpdate.ub
        else if berfRunningLB Y H (k + 1) ω < candLB then LastBoundUpdate.lb
        else berfLastUpdate Y H (k + 1) ω := by rfl
  by_cases hUB : candUB < berfRunningUB Y H (k + 1) ω
  · have hLB_le : candLB ≤ berfRunningLB Y H (k + 1) ω :=
      le_of_not_gt fun hLB ↦ hnot_both ⟨hLB, hUB⟩
    refine Or.inr ⟨?_, ?_⟩
    · classical rw [hlast_eq, ite_eq_left hUB]
    · rw [berfRunningLB_succ_of_one_le Y H (by omega) ω, max_eq_left hLB_le]
  · have hUB_le : berfRunningUB Y H (k + 1) ω ≤ candUB := le_of_not_gt hUB
    have hUB_unchanged : berfRunningUB Y H (k + 2) ω = berfRunningUB Y H (k + 1) ω := by
      rw [berfRunningUB_succ_of_one_le Y H (by omega) ω, min_eq_left hUB_le]
    have hLB : berfRunningLB Y H (k + 1) ω < candLB := by
      by_contra hnot_LB
      have hLB_unchanged : berfRunningLB Y H (k + 2) ω = berfRunningLB Y H (k + 1) ω := by
        rw [berfRunningLB_succ_of_one_le Y H (by omega) ω, max_eq_left (le_of_not_gt hnot_LB)]
      linarith
    refine Or.inl ⟨?_, hUB_unchanged⟩
    classical rw [hlast_eq, ite_eq_right hUB, ite_eq_left hLB]

end RunningEnvelope

/-! ### 4. Later-pass heuristic procedures and stopping-time dominance -/

section MultiPassHeuristics

/-- Four-way **initial feasibility check** for later passes (`w ≥ 2`), comparing a target quantity
(`h` in `\mathcal{BRF}_N` or `\bar{I}(r₀)` in `\mathcal{BRF}_B`) against `(vLB, vUB, last)`:
returns `some true` for feasible, `some false` for infeasible, and `none` when additional
observations are required (`vLB < target < vUB`). -/
noncomputable def berfInitialHeuristicCheck (vLB vUB : ℝ) (last : LastBoundUpdate)
    (target : ℝ) : Option Bool := by
  classical
  exact if vUB ≤ target ∧ vLB < target then some true
    else if target ≤ vLB ∧ target < vUB then some false
    else if vUB ≤ target ∧ target ≤ vLB then
      match last with
      | .lb => some true
      | .ub => some false
      | .none => none
    else none

/-- Conditional `if`-expression unfolding for `berfInitialHeuristicCheck`. -/
theorem berfInitialHeuristicCheck_def (vLB vUB : ℝ) (last : LastBoundUpdate) (target : ℝ)
    [Decidable (vUB ≤ target ∧ vLB < target)] [Decidable (target ≤ vLB ∧ target < vUB)]
    [Decidable (vUB ≤ target ∧ target ≤ vLB)] :
    berfInitialHeuristicCheck vLB vUB last target =
      if vUB ≤ target ∧ vLB < target then some true
      else if target ≤ vLB ∧ target < vUB then some false
      else if vUB ≤ target ∧ target ≤ vLB then
        match last with
        | .lb => some true
        | .ub => some false
        | .none => none
      else none := by
  classical simp only [berfInitialHeuristicCheck]; split_ifs <;> rfl

@[simp, grind =]
theorem berfInitialHeuristicCheck_of_feasible {vLB vUB target : ℝ} (last : LastBoundUpdate)
    (hUB : vUB ≤ target) (hLB : vLB < target) :
    berfInitialHeuristicCheck vLB vUB last target = some true := by
  classical rw [berfInitialHeuristicCheck_def, ite_eq_left ⟨hUB, hLB⟩]

@[simp, grind =]
theorem berfInitialHeuristicCheck_of_infeasible {vLB vUB target : ℝ} (last : LastBoundUpdate)
    (hLB : target ≤ vLB) (hUB : target < vUB) :
    berfInitialHeuristicCheck vLB vUB last target = some false := by
  classical
  rw [berfInitialHeuristicCheck_def, ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith),
    ite_eq_left ⟨hLB, hUB⟩]

@[simp, grind =]
theorem berfInitialHeuristicCheck_of_crossed_lb {vLB vUB target : ℝ}
    (hUB : vUB ≤ target) (hLB : target ≤ vLB) :
    berfInitialHeuristicCheck vLB vUB .lb target = some true := by
  classical
  rw [berfInitialHeuristicCheck_def, ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith), ite_eq_left ⟨hUB, hLB⟩]

@[simp, grind =]
theorem berfInitialHeuristicCheck_of_crossed_ub {vLB vUB target : ℝ}
    (hUB : vUB ≤ target) (hLB : target ≤ vLB) :
    berfInitialHeuristicCheck vLB vUB .ub target = some false := by
  classical
  rw [berfInitialHeuristicCheck_def, ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith), ite_eq_left ⟨hUB, hLB⟩]

@[simp, grind =]
theorem berfInitialHeuristicCheck_of_between {vLB vUB target : ℝ} (last : LastBoundUpdate)
    (hLB : vLB < target) (hUB : target < vUB) :
    berfInitialHeuristicCheck vLB vUB last target = none := by
  classical
  rw [berfInitialHeuristicCheck_def, ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith), ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith)]

/-- Whenever `last = .lb ∨ last = .ub`, `berfInitialHeuristicCheck vLB vUB last target` reaches an
immediate feasibility decision (`isSome = true`) if and only if `vUB ≤ target ∨ target ≤ vLB`. -/
theorem berfInitialHeuristicCheck_isSome_iff {vLB vUB target : ℝ} {last : LastBoundUpdate}
    (hlast : last = .lb ∨ last = .ub) :
    (berfInitialHeuristicCheck vLB vUB last target).isSome = true ↔
      vUB ≤ target ∨ target ≤ vLB := by
  rcases le_or_gt vUB target with hUB | hUB
  · rcases lt_or_ge vLB target with hLB | hLB
    · simp [berfInitialHeuristicCheck_of_feasible last hUB hLB, hUB]
    · rcases hlast with rfl | rfl <;>
        simp [berfInitialHeuristicCheck_of_crossed_lb, berfInitialHeuristicCheck_of_crossed_ub,
          hUB, hLB]
  · rcases le_or_gt target vLB with hLB | hLB
    · simp [berfInitialHeuristicCheck_of_infeasible last hLB hUB, hLB]
    · simp [berfInitialHeuristicCheck_of_between last hLB hUB, not_le.mpr hUB, not_le.mpr hLB]

/-- Stage-`r` termination predicate of `\mathcal{BRF}_B^{(w)}` starting from `r₀`, comparing
dummy sample means against the running envelope at `r > r₀`. -/
def berfPassBStepPred {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ)
    (ω : Ω) : Prop :=
  if r = r₀ then
    (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
      (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)).isSome = true
  else
    berfRunningUB Y H r ω ≤ berfDummyMean U h r ω ∨
      berfDummyMean U h r ω ≤ berfRunningLB Y H r ω

/-- Stage-`r` termination predicate of `\mathcal{BRF}_B^{(w)}` under the instantaneous sample-mean
continuation branch (comparing `\bar{I}(r)` against `\bar{Y}(r) ± H / r` for `r > r₀`). -/
def berfPassBAlgStepPred {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ)
    (ω : Ω) : Prop :=
  if r = r₀ then
    (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
      (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)).isSome = true
  else
    berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω ∨
      berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ)

/-- Stage-`r` termination predicate of `\mathcal{BRF}_N^{(w)}` starting from `r₀`, comparing the
running bounds `v^{LB}, v^{UB}` directly against the constant threshold `h`. -/
def berfPassNStepPred {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (h : ℝ) (r : ℕ) (ω : Ω) : Prop :=
  if r = r₀ then
    (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
      (berfLastUpdate Y H r₀ ω) h).isSome = true
  else
    berfRunningUB Y H r ω ≤ h ∨ h ≤ berfRunningLB Y H r ω

/-- Stage-`r` termination predicate of `\mathcal{BRF}_{BN}^{(w)}` starting from `r₀`, combining the
`\mathcal{BRF}_N^{(w)}` check first and the `\mathcal{BRF}_B^{(w)}` check second at each stage. -/
def berfPassBNStepPred {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ)
    (ω : Ω) : Prop :=
  if r = r₀ then
    ((berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) h).or
      (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω))).isSome = true
  else
    (berfRunningUB Y H r ω ≤ h ∨ h ≤ berfRunningLB Y H r ω) ∨
      (berfRunningUB Y H r ω ≤ berfDummyMean U h r ω ∨
        berfDummyMean U h r ω ≤ berfRunningLB Y H r ω)

/-- Per-threshold stopping time of `\mathcal{BRF}_B^{(w)}` starting from observation count `r₀`. -/
noncomputable def berfPassBStoppingTime {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) : WithTop ℕ :=
  hittingAfter (berfPassBStepPred H r₀ Y U h) {True} r₀ ω

/-- Per-threshold stopping time of `\mathcal{BRF}_B^{(w)}` under instantaneous continuation checks.
-/
noncomputable def berfPassBAlgStoppingTime {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) : WithTop ℕ :=
  hittingAfter (berfPassBAlgStepPred H r₀ Y U h) {True} r₀ ω

/-- Per-threshold stopping time of `\mathcal{BRF}_N^{(w)}` starting from observation count `r₀`. -/
noncomputable def berfPassNStoppingTime {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (h : ℝ) (ω : Ω) :
    WithTop ℕ :=
  hittingAfter (berfPassNStepPred H r₀ Y h) {True} r₀ ω

/-- Per-threshold stopping time of `\mathcal{BRF}_{BN}^{(w)}` starting from observation count `r₀`.
-/
noncomputable def berfPassBNStoppingTime {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) : WithTop ℕ :=
  hittingAfter (berfPassBNStepPred H r₀ Y U h) {True} r₀ ω

/-- Unfolding equation for `berfPassBStoppingTime`. -/
theorem berfPassBStoppingTime_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    (ω : Ω) :
    berfPassBStoppingTime H r₀ Y U h ω =
      hittingAfter (berfPassBStepPred H r₀ Y U h) {True} r₀ ω := by rfl

/-- Unfolding equation for `berfPassBAlgStoppingTime`. -/
theorem berfPassBAlgStoppingTime_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    berfPassBAlgStoppingTime H r₀ Y U h ω =
      hittingAfter (berfPassBAlgStepPred H r₀ Y U h) {True} r₀ ω := by rfl

/-- Unfolding equation for `berfPassNStoppingTime`. -/
theorem berfPassNStoppingTime_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (h : ℝ) (ω : Ω) :
    berfPassNStoppingTime H r₀ Y h ω =
      hittingAfter (berfPassNStepPred H r₀ Y h) {True} r₀ ω := by rfl

/-- Unfolding equation for `berfPassBNStoppingTime`. -/
theorem berfPassBNStoppingTime_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    berfPassBNStoppingTime H r₀ Y U h ω =
      hittingAfter (berfPassBNStepPred H r₀ Y U h) {True} r₀ ω := by rfl

/-- Unfolding equation for `berfPassBStepPred`. -/
theorem berfPassBStepPred_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    (r : ℕ) (ω : Ω) :
    berfPassBStepPred H r₀ Y U h r ω = (if r = r₀ then
      (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)).isSome = true
    else berfRunningUB Y H r ω ≤ berfDummyMean U h r ω ∨
      berfDummyMean U h r ω ≤ berfRunningLB Y H r ω) := by rfl

/-- Unfolding equation for `berfPassBAlgStepPred`. -/
theorem berfPassBAlgStepPred_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω) :
    berfPassBAlgStepPred H r₀ Y U h r ω = (if r = r₀ then
      (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)).isSome = true
    else berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω ∨
      berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ)) := by rfl

/-- Unfolding equation for `berfPassNStepPred`. -/
theorem berfPassNStepPred_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (h : ℝ) (r : ℕ) (ω : Ω) :
    berfPassNStepPred H r₀ Y h r ω = (if r = r₀ then
      (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) h).isSome = true
    else berfRunningUB Y H r ω ≤ h ∨ h ≤ berfRunningLB Y H r ω) := by rfl

/-- Unfolding equation for `berfPassBNStepPred`. -/
theorem berfPassBNStepPred_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    (r : ℕ) (ω : Ω) :
    berfPassBNStepPred H r₀ Y U h r ω = (if r = r₀ then
      ((berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
          (berfLastUpdate Y H r₀ ω) h).or
        (berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
          (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω))).isSome = true
    else (berfRunningUB Y H r ω ≤ h ∨ h ≤ berfRunningLB Y H r ω) ∨
      (berfRunningUB Y H r ω ≤ berfDummyMean U h r ω ∨
        berfDummyMean U h r ω ≤ berfRunningLB Y H r ω)) := by rfl

/-- Every later-pass stopping time is bounded below by the initial observation count `r₀`. -/
theorem le_berfPassBNStoppingTime {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ)
    (ω : Ω) : (r₀ : WithTop ℕ) ≤ berfPassBNStoppingTime H r₀ Y U h ω :=
  le_hittingAfter ω

private lemma berfPassBNStepPred_iff {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω) :
    berfPassBNStepPred H r₀ Y U h r ω ↔
      berfPassNStepPred H r₀ Y h r ω ∨ berfPassBStepPred H r₀ Y U h r ω := by
  dsimp only [berfPassBNStepPred, berfPassNStepPred, berfPassBStepPred]
  split_ifs
  · cases berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) h <;>
      cases berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω) <;> simp
  · rfl

/-- For `1 ≤ r₀` and `r ≥ r₀`, `berfPassBStepPred` coincides uniformly with the running-envelope
comparison `berfRunningUB ≤ berfDummyMean ∨ berfDummyMean ≤ berfRunningLB`. -/
theorem berfPassBStepPred_iff_of_one_le {Ω : Type*} (H : ℕ) {r₀ r : ℕ} (hr₀ : 1 ≤ r₀)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    berfPassBStepPred H r₀ Y U h r ω ↔
      berfRunningUB Y H r ω ≤ berfDummyMean U h r ω ∨
        berfDummyMean U h r ω ≤ berfRunningLB Y H r ω := by
  dsimp only [berfPassBStepPred]
  split_ifs with heq
  · subst heq
    exact berfInitialHeuristicCheck_isSome_iff (berfLastUpdate_eq_lb_or_ub Y H hr₀ ω)
  · rfl

/-- For `1 ≤ r₀` and `r ≥ r₀`, `berfPassNStepPred` coincides uniformly with the running-envelope
comparison `berfRunningUB ≤ h ∨ h ≤ berfRunningLB`. -/
theorem berfPassNStepPred_iff_of_one_le {Ω : Type*} (H : ℕ) {r₀ r : ℕ} (hr₀ : 1 ≤ r₀)
    (Y : ℕ → Ω → ℤ) (h : ℝ) (ω : Ω) :
    berfPassNStepPred H r₀ Y h r ω ↔
      berfRunningUB Y H r ω ≤ h ∨ h ≤ berfRunningLB Y H r ω := by
  dsimp only [berfPassNStepPred]
  split_ifs with heq
  · subst heq
    exact berfInitialHeuristicCheck_isSome_iff (berfLastUpdate_eq_lb_or_ub Y H hr₀ ω)
  · rfl

/-- **Envelope vs. instantaneous stopping-time dominance for `\mathcal{BRF}_B^{(w)}`.** Whenever
`1 ≤ r₀`, comparing `\bar{I}(r)` against the running envelope `[v^{LB}(r), v^{UB}(r)]` stops no
later than comparing against the instantaneous interval `[\bar{Y}(r) - H / r, \bar{Y}(r) + H / r]`.
-/
theorem berfPassBStoppingTime_le_passBAlg {Ω : Type*} (H : ℕ) {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    berfPassBStoppingTime H r₀ Y U h ω ≤ berfPassBAlgStoppingTime H r₀ Y U h ω := by
  rw [berfPassBStoppingTime_def, berfPassBAlgStoppingTime_def]
  cases hm : hittingAfter (berfPassBAlgStepPred H r₀ Y U h) {True} r₀ ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    have hm_le : hittingAfter (berfPassBAlgStepPred H r₀ Y U h) {True} r₀ ω ≤ WithTop.some m :=
      hm.le
    rw [hittingAfter_le_iff (i := m)] at hm_le ⊢
    obtain ⟨j, hj, hjAlg⟩ := hm_le
    refine ⟨j, hj, ?_⟩
    rw [Set.mem_singleton_iff, eq_iff_iff, iff_true] at hjAlg ⊢
    dsimp only [berfPassBStepPred, berfPassBAlgStepPred] at hjAlg ⊢
    split_ifs at hjAlg ⊢ with hjr₀
    · exact hjAlg
    · have hj1 : 1 ≤ j := hr₀.trans hj.1
      rcases hjAlg with hUB | hLB
      · exact Or.inl ((berfRunningUB_le_add Y H hj1 ω).trans hUB)
      · exact Or.inr (hLB.trans (sub_le_berfRunningLB Y H hj1 ω))

/-- **Exact per-threshold stopping-time formula for `\mathcal{BRF}_{BN}^{(w)}`.** The combined
multi-pass heuristic `\mathcal{BRF}_{BN}^{(w)}` concludes a feasibility decision at the exact
minimum of the `\mathcal{BRF}_B^{(w)}` and `\mathcal{BRF}_N^{(w)}` stopping times. -/
theorem berfPassBNStoppingTime_eq_min {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    berfPassBNStoppingTime H r₀ Y U h ω =
      min (berfPassBStoppingTime H r₀ Y U h ω) (berfPassNStoppingTime H r₀ Y h ω) := by
  rw [berfPassBNStoppingTime_def, berfPassBStoppingTime_def, berfPassNStoppingTime_def]
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  simp only [min_le_iff, hittingAfter_le_iff, Set.mem_singleton_iff, eq_iff_iff, iff_true]
  refine ⟨fun ⟨j, hj, hBN⟩ ↦ ?_, fun hor ↦ ?_⟩
  · rcases (berfPassBNStepPred_iff H r₀ Y U h j ω).mp hBN with hN | hB
    · exact Or.inr ⟨j, hj, hN⟩
    · exact Or.inl ⟨j, hj, hB⟩
  · rcases hor with ⟨j, hj, hB⟩ | ⟨j, hj, hN⟩
    · exact ⟨j, hj, (berfPassBNStepPred_iff H r₀ Y U h j ω).mpr (Or.inr hB)⟩
    · exact ⟨j, hj, (berfPassBNStepPred_iff H r₀ Y U h j ω).mpr (Or.inl hN)⟩

/-- `\mathcal{BRF}_{BN}^{(w)}` never requires more observations than `\mathcal{BRF}_B^{(w)}`. -/
theorem berfPassBNStoppingTime_le_passB {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    berfPassBNStoppingTime H r₀ Y U h ω ≤ berfPassBStoppingTime H r₀ Y U h ω := by
  rw [berfPassBNStoppingTime_eq_min]; exact min_le_left _ _

/-- `\mathcal{BRF}_{BN}^{(w)}` never requires more observations than `\mathcal{BRF}_N^{(w)}`. -/
theorem berfPassBNStoppingTime_le_passN {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) :
    berfPassBNStoppingTime H r₀ Y U h ω ≤ berfPassNStoppingTime H r₀ Y h ω := by
  rw [berfPassBNStoppingTime_eq_min]; exact min_le_right _ _

/-- For `1 ≤ r₀`, `\mathcal{BRF}_{BN}^{(w)}` also dominates the instantaneous-continuation
`\mathcal{BRF}_B^{(w)}` stopping time `berfPassBAlgStoppingTime`. -/
theorem berfPassBNStoppingTime_le_passBAlg {Ω : Type*} (H : ℕ) {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    berfPassBNStoppingTime H r₀ Y U h ω ≤ berfPassBAlgStoppingTime H r₀ Y U h ω :=
  (berfPassBNStoppingTime_le_passB H r₀ Y U h ω).trans
    (berfPassBStoppingTime_le_passBAlg H hr₀ Y U h ω)

/-- **System-level first-pass stopping time** of `\mathcal{BRF}^{(1)}` across `s` constraints with
odds-ratio parameters `θ`, constraint error allocations `β`, barrier heights
`H ℓ = berfBarrierHeight (θ ℓ) (β ℓ)`, and thresholds `thresholds ℓ m`. -/
noncomputable def mpbFirstPassSystemStoppingTime {Ω : Type*} {s : ℕ} (d : Fin s → ℕ)
    (θ β : Fin s → ℝ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (ω : Ω) : WithTop ℕ :=
  Finset.univ.sup fun ℓ : Fin s ↦
    Finset.univ.sup fun m : Fin (d ℓ) ↦
      berfStoppingTime (berfBarrierHeight (θ ℓ) (β ℓ)) (Y ℓ) U (thresholds ℓ m) ω

/-- Unfolding equation for `mpbFirstPassSystemStoppingTime`. -/
theorem mpbFirstPassSystemStoppingTime_def {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (θ β : Fin s → ℝ)
    (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (ω : Ω) :
    mpbFirstPassSystemStoppingTime d θ β thresholds Y U ω =
      Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun m : Fin (d ℓ) ↦
          berfStoppingTime (berfBarrierHeight (θ ℓ) (β ℓ)) (Y ℓ) U (thresholds ℓ m) ω := by rfl

/-- **Almost-sure finite termination of `mpbFirstPassSystemStoppingTime`.** When all thresholds lie
strictly inside `(0, 1)` and each constraint observation sequence `Y ℓ` is i.i.d. Bernoulli
independent of the shared `[0, 1]`-uniform sequence `U`, the system-level first pass terminates in
finite time with probability `1`. -/
theorem ae_mpbFirstPassSystemStoppingTime_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (d : Fin s → ℕ) (p : Fin s → unitInterval) (θ β : Fin s → ℝ)
    {thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ}
    (hth : ∀ ℓ m, 0 < thresholds ℓ m ∧ thresholds ℓ m < 1)
    {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ ℓ n, Measurable (Y ℓ n)) (hY_indep : ∀ ℓ, iIndepFun (Y ℓ) P)
    (hY_law : ∀ ℓ n, HasLaw (Y ℓ n) (bernoulliMeasure 1 0 (p ℓ)) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ ℓ, IndepFun (fun ω n ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P) :
    P {ω | mpbFirstPassSystemStoppingTime d θ β thresholds Y U ω ≠ ⊤} = 1 := by
  have heq : {ω | mpbFirstPassSystemStoppingTime d θ β thresholds Y U ω ≠ ⊤} =
      ⋂ ℓ : Fin s, ⋂ m : Fin (d ℓ),
        {ω | berfStoppingTime (berfBarrierHeight (θ ℓ) (β ℓ)) (Y ℓ) U (thresholds ℓ m) ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mpbFirstPassSystemStoppingTime_def,
      ← WithTop.lt_top_iff_ne_top, Finset.sup_lt_iff (WithTop.coe_lt_top 0), Finset.mem_univ,
      forall_const]
  have hmeas_inter : MeasurableSet (⋂ ℓ : Fin s, ⋂ m : Fin (d ℓ),
      {ω | berfStoppingTime (berfBarrierHeight (θ ℓ) (β ℓ)) (Y ℓ) U (thresholds ℓ m) ω ≠ ⊤}) :=
    MeasurableSet.iInter fun ℓ ↦ MeasurableSet.iInter fun m ↦
      (measurableSet_singleton (⊤ : WithTop ℕ)).compl.preimage
        (measurable_berfStoppingTime _ (hY_meas ℓ) hU_meas (thresholds ℓ m))
  rw [heq, ← prob_compl_eq_zero_iff hmeas_inter]
  refine ae_iff.mp ?_
  have hae : ∀ ℓ : Fin s, ∀ m : Fin (d ℓ),
      ∀ᵐ ω ∂P, berfStoppingTime (berfBarrierHeight (θ ℓ) (β ℓ)) (Y ℓ) U (thresholds ℓ m) ω ≠ ⊤ :=
    fun ℓ m ↦ by
      have hm_meas : MeasurableSet
          {ω | berfStoppingTime (berfBarrierHeight (θ ℓ) (β ℓ)) (Y ℓ) U (thresholds ℓ m) ω ≠ ⊤} :=
        (measurableSet_singleton (⊤ : WithTop ℕ)).compl.preimage
          (measurable_berfStoppingTime _ (hY_meas ℓ) hU_meas (thresholds ℓ m))
      exact ae_iff.mpr ((prob_compl_eq_zero_iff hm_meas).mpr
        (ae_berfStoppingTime_ne_top (hth ℓ m).1 (hth ℓ m).2
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_berfBarrierHeight (θ ℓ) (β ℓ)))
          (hY_meas ℓ) (hY_indep ℓ) (hY_law ℓ) hU_meas hU_indep hU_unif (hYU_indep ℓ)))
  simp only [Set.mem_iInter, ae_all_iff]
  exact hae

/-- **System-level Pass-`w` stopping time** for `\mathcal{BRF}_B^{(w)}` starting from observation
count `r₀` across all active constraints `ℓ : Fin s` and thresholds `m : Fin (d ℓ)`. -/
noncomputable def mpbSystemPassBStoppingTime {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) : WithTop ℕ :=
  max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
    Finset.univ.sup fun m : Fin (d ℓ) ↦ berfPassBStoppingTime (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω)

/-- **System-level Pass-`w` stopping time** for `\mathcal{BRF}_B^{(w)}` under instantaneous
sample-mean continuation checks. -/
noncomputable def mpbSystemPassBAlgStoppingTime {Ω : Type*} {s : ℕ} (d : Fin s → ℕ)
    (H : Fin s → ℕ) (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (ω : Ω) : WithTop ℕ :=
  max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
    Finset.univ.sup fun m : Fin (d ℓ) ↦
      berfPassBAlgStoppingTime (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω)

/-- **System-level Pass-`w` stopping time** for `\mathcal{BRF}_N^{(w)}` starting from observation
count `r₀`. -/
noncomputable def mpbSystemPassNStoppingTime {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (ω : Ω) :
    WithTop ℕ :=
  max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
    Finset.univ.sup fun m : Fin (d ℓ) ↦ berfPassNStoppingTime (H ℓ) r₀ (Y ℓ) (thresholds ℓ m) ω)

/-- **System-level Pass-`w` stopping time** for `\mathcal{BRF}_{BN}^{(w)}` starting from observation
count `r₀`. -/
noncomputable def mpbSystemPassBNStoppingTime {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) : WithTop ℕ :=
  max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
    Finset.univ.sup fun m : Fin (d ℓ) ↦ berfPassBNStoppingTime (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω)

/-- Unfolding equation for `mpbSystemPassBStoppingTime`. -/
theorem mpbSystemPassBStoppingTime_def {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) :
    mpbSystemPassBStoppingTime d H r₀ thresholds Y U ω =
      max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun m : Fin (d ℓ) ↦
          berfPassBStoppingTime (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω) := by rfl

/-- Unfolding equation for `mpbSystemPassBAlgStoppingTime`. -/
theorem mpbSystemPassBAlgStoppingTime_def {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) :
    mpbSystemPassBAlgStoppingTime d H r₀ thresholds Y U ω =
      max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun m : Fin (d ℓ) ↦
          berfPassBAlgStoppingTime (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω) := by rfl

/-- Unfolding equation for `mpbSystemPassNStoppingTime`. -/
theorem mpbSystemPassNStoppingTime_def {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (ω : Ω) :
    mpbSystemPassNStoppingTime d H r₀ thresholds Y ω =
      max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun m : Fin (d ℓ) ↦
          berfPassNStoppingTime (H ℓ) r₀ (Y ℓ) (thresholds ℓ m) ω) := by rfl

/-- Unfolding equation for `mpbSystemPassBNStoppingTime`. -/
theorem mpbSystemPassBNStoppingTime_def {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) :
    mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω =
      max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun m : Fin (d ℓ) ↦
          berfPassBNStoppingTime (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω) := by rfl

/-- **System-level stopping-time dominance of `\mathcal{BRF}_{BN}^{(w)}` over
`\mathcal{BRF}_B^{(w)}`.** -/
theorem mpbSystemPassBNStoppingTime_le_passB {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) :
    mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω ≤
      mpbSystemPassBStoppingTime d H r₀ thresholds Y U ω := by
  rw [mpbSystemPassBNStoppingTime_def, mpbSystemPassBStoppingTime_def]
  exact max_le_max le_rfl (Finset.sup_mono_fun fun ℓ _ ↦ Finset.sup_mono_fun fun m _ ↦
    berfPassBNStoppingTime_le_passB (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω)

/-- **System-level stopping-time dominance of `\mathcal{BRF}_{BN}^{(w)}` over
`\mathcal{BRF}_N^{(w)}`.** -/
theorem mpbSystemPassBNStoppingTime_le_passN {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) :
    mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω ≤
      mpbSystemPassNStoppingTime d H r₀ thresholds Y ω := by
  rw [mpbSystemPassBNStoppingTime_def, mpbSystemPassNStoppingTime_def]
  exact max_le_max le_rfl (Finset.sup_mono_fun fun ℓ _ ↦ Finset.sup_mono_fun fun m _ ↦
    berfPassBNStoppingTime_le_passN (H ℓ) r₀ (Y ℓ) U (thresholds ℓ m) ω)

/-- **Combined system-level stopping-time dominance.** Across all constraints and thresholds on a
system, `\mathcal{BRF}_{BN}^{(w)}` stops no later than `min(\mathcal{BRF}_B^{(w)},
\mathcal{BRF}_N^{(w)})`. -/
theorem mpbSystemPassBNStoppingTime_le_min {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (H : Fin s → ℕ)
    (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (ω : Ω) :
    mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω ≤
      min (mpbSystemPassBStoppingTime d H r₀ thresholds Y U ω)
        (mpbSystemPassNStoppingTime d H r₀ thresholds Y ω) :=
  le_min (mpbSystemPassBNStoppingTime_le_passB d H r₀ thresholds Y U ω)
    (mpbSystemPassBNStoppingTime_le_passN d H r₀ thresholds Y U ω)

/-- For `1 ≤ r₀`, `\mathcal{BRF}_{BN}^{(w)}` also dominates the instantaneous-continuation
system-level stopping time `mpbSystemPassBAlgStoppingTime`. -/
theorem mpbSystemPassBNStoppingTime_le_passBAlg {Ω : Type*} {s : ℕ} (d : Fin s → ℕ)
    (H : Fin s → ℕ) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ)
    (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (ω : Ω) :
    mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω ≤
      mpbSystemPassBAlgStoppingTime d H r₀ thresholds Y U ω := by
  rw [mpbSystemPassBNStoppingTime_def, mpbSystemPassBAlgStoppingTime_def]
  exact max_le_max le_rfl (Finset.sup_mono_fun fun ℓ _ ↦ Finset.sup_mono_fun fun m _ ↦
    berfPassBNStoppingTime_le_passBAlg (H ℓ) hr₀ (Y ℓ) U (thresholds ℓ m) ω)

end MultiPassHeuristics

end Papers.arxiv_2605_27237

end
