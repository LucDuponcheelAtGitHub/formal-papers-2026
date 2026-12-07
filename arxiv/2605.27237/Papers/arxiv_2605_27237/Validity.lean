module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, "Feasibility Determination for Subjective Probability Constraints",
arXiv:2605.27237 (v2), https://arxiv.org/abs/2605.27237. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_27237.MultiPass

/-!
# Statistical Validity of Sequential Bernoulli Feasibility Procedures

This module formalizes the finite-sample statistical validity proofs for the single-pass and
first-pass Bernoulli feasibility procedures from Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, *Feasibility Determination for Subjective Probability Constraints*
(`arXiv:2605.27237v2`), together with sequential multi-pass `\widehat{PCD}` events and explicit
cross-correlated probability-space realizations verifying non-vacuity of both the
independent-systems and common-random-numbers (CRN) hypotheses.

## Main declarations

* `berfCorrectDecisionEvent`, `berfConstraintCDEvent`,
  `berfSystemCDEvent`, `berfPCD`,
  `mpbPassCorrectDecisionEvent`, `mpbPassConstraintCDEvent`,
  `mpbPassSystemCDEvent`, `mpbCumulativePCD`: threshold, constraint, system, and
  sequential multi-pass correct decision events and cumulative probability of correct decision.
* `berf_single_system_single_threshold_ge_ratio`,
  `berf_single_system_single_threshold`: single-threshold statistical validity.
* `berf_single_system_multiple_thresholds`: single-constraint multiple-threshold
  statistical validity (`1 - β` for `d = 1`, `1 - 2 β` for `d ≥ 2`).
* `berf_single_system_multiple_constraints_split`,
  `berf_single_system_multiple_constraints_effective`,
  `berf_single_pass_single_system_split`,
  `berf_single_pass_single_system_effective`: single-system multi-constraint
  validity under both error-allocation rules.
* `berf_multi_system_valid_indep_split`,
  `berf_multi_system_valid_indep_effective`,
  `berf_multi_system_valid_crn_split`,
  `berf_multi_system_valid_crn_effective`,
  `berf_single_pass_multi_system_indep_split`,
  `berf_single_pass_multi_system_indep_effective`,
  `berf_single_pass_multi_system_crn_split`,
  `berf_single_pass_multi_system_crn_effective`: multi-system statistical validity
  (`1 - α ≤ PCD`) under independent sampling and CRN.
* `berfJointModelIndepMeasure`, `berfJointModelCRNMeasure`,
  `berfJointModel_indep_valid`, `berfJointModel_crn_valid`,
  `berfJointModel_cross_constraint_correlated`,
  `berfJointModel_crn_cross_system_correlated`: explicit probability-space
  realizations verifying non-vacuity and genuine cross-constraint and CRN correlation.

## Source correspondence

`BRFRecycleFeasibility_arXiv2.tex` (`arXiv:2605.27237v2`):
* Section 2.2 (`PCD`) and Section 5.3 (`\widehat{PCD}`):
  `berfCorrectDecisionEvent`, `berfConstraintCDEvent`, `berfSystemCDEvent`, `berfPCD`,
  `mpbPassCorrectDecisionEvent`, `mpbPassConstraintCDEvent`, `mpbPassSystemCDEvent`,
  `mpbCumulativePCD`, `mpbCumulativePCD_one`, `mpbCumulativePCD_le_berfPCD`.
* Section 4.1 (Lemma 1, Lemma 2, Theorem 1, Corollary 1):
  `berf_single_system_single_threshold_ge_ratio`, `berf_single_system_single_threshold`,
  `berf_single_system_multiple_thresholds_monotone`, `berf_single_system_multiple_thresholds`,
  `berf_single_system_multiple_constraints_split`,
  `berf_single_system_multiple_constraints_effective`, `berf_single_pass_single_system_split`,
  `berf_single_pass_single_system_effective`.
* Section 4.2 (Theorem 2, Corollary 2): `berf_multi_system_valid_indep_split`,
  `berf_multi_system_valid_indep_effective`, `berf_multi_system_valid_crn_split`,
  `berf_multi_system_valid_crn_effective`, `berf_single_pass_multi_system_indep_split`,
  `berf_single_pass_multi_system_indep_effective`, `berf_single_pass_multi_system_crn_split`,
  `berf_single_pass_multi_system_crn_effective`.
-/

public section

namespace Papers.arxiv_2605_27237

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### 1. Correct decision events and PCD definitions -/

section CorrectDecisionEvents

/-- The **correct decision event** `CD_{i,ℓ}(h)` for a single system-constraint probability `p`
against threshold `h` with odds-ratio indifference-zone parameter `θ` and barrier height `H`:
requires `berfDeclaredFeasible H Y U h` when desirable, `berfDeclaredInfeasible H Y U h` when
unacceptable, and finite termination `berfDeclaredFeasible H Y U h ∪ berfDeclaredInfeasible H Y U h`
when acceptable. -/
noncomputable def berfCorrectDecisionEvent {Ω : Type*} (p θ : ℝ) (H : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω := by
  classical
  exact if IsOddsRatioDesirable p h θ then berfDeclaredFeasible H Y U h
    else if IsOddsRatioUnacceptable p h θ then berfDeclaredInfeasible H Y U h
    else berfDeclaredFeasible H Y U h ∪ berfDeclaredInfeasible H Y U h

/-- Constraint-level correct decision event `CD_{i,ℓ} = ⋂ m, CD_{i,ℓ}(h_m)` across `d`
thresholds. -/
noncomputable def berfConstraintCDEvent {Ω : Type*} {d : ℕ} (p θ : ℝ) (H : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : Fin d → ℝ) : Set Ω :=
  ⋂ m : Fin d, berfCorrectDecisionEvent p θ H Y U (h m)

/-- System-level correct decision event `⋂ ℓ, CD_{i,ℓ}` across `s` constraints. -/
noncomputable def berfSystemCDEvent {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (p θ : Fin s → ℝ)
    (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : (ℓ : Fin s) → Fin (d ℓ) → ℝ) : Set Ω :=
  ⋂ ℓ : Fin s, berfConstraintCDEvent (p ℓ) (θ ℓ) (H ℓ) (Y ℓ) U (h ℓ)

/-- Overall **probability of correct decision (`PCD`)** across `k` systems and `s` constraints. -/
noncomputable def berfPCD {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k s : ℕ}
    (d : Fin s → ℕ) (p : Fin k → Fin s → ℝ) (θ : Fin s → ℝ) (H : Fin s → ℕ)
    (Y : Fin k → Fin s → ℕ → Ω → ℤ) (U : Fin k → ℕ → Ω → ℝ)
    (h : (ℓ : Fin s) → Fin (d ℓ) → ℝ) : ℝ :=
  P.real (⋂ i : Fin k, berfSystemCDEvent d (p i) θ H (Y i) (U i) h)

/-- Pass-`u` correct decision event for system `(Y, U)`, constraint `ℓ`, and threshold `m` under
heuristic `mode`: pass `0` coincides with `\mathcal{BRF}^{(1)}`, while `u ≥ 1` evaluates the
sequential heuristic decision starting from the previous pass's system stopping count. -/
noncomputable def mpbPassCorrectDecisionEvent {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) : Set Ω := by
  classical
  exact if IsOddsRatioDesirable (p ℓ) (h u ℓ m) (θ ℓ) then
      mpbPassDeclaredFeasible mode d H h Y U u ℓ m
    else if IsOddsRatioUnacceptable (p ℓ) (h u ℓ m) (θ ℓ) then
      mpbPassDeclaredInfeasible mode d H h Y U u ℓ m
    else mpbPassDeclaredFeasible mode d H h Y U u ℓ m ∪
      mpbPassDeclaredInfeasible mode d H h Y U u ℓ m

/-- Pass-`u` constraint-level correct decision event across thresholds `m : Fin (d u ℓ)`. -/
noncomputable def mpbPassConstraintCDEvent {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) (ℓ : Fin s) : Set Ω :=
  ⋂ m : Fin (d u ℓ), mpbPassCorrectDecisionEvent mode d p θ H Y U h u ℓ m

/-- Pass-`u` system-level correct decision event across constraints `ℓ : Fin s`. -/
noncomputable def mpbPassSystemCDEvent {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) : Set Ω :=
  ⋂ ℓ : Fin s, mpbPassConstraintCDEvent mode d p θ H Y U h u ℓ

/-- Multi-pass **cumulative probability of correct decision** `\widehat{PCD}` across `w` passes
under heuristic `mode`, matching `berfPCD` at `w = 1` and evaluating the sequential heuristic
pass decisions `mpbPassSystemCDEvent` for `u ≥ 1`. -/
noncomputable def mpbCumulativePCD {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (mode : MPBHeuristicMode) {w k s : ℕ} (d : Fin w → Fin s → ℕ) (p : Fin k → Fin s → ℝ)
    (θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin k → Fin s → ℕ → Ω → ℤ)
    (U : Fin k → ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) : ℝ :=
  P.real (⋂ i : Fin k, ⋂ u : Fin w, mpbPassSystemCDEvent mode d (p i) θ H (Y i) (U i) h u)

/-- Unfolding equation for `berfCorrectDecisionEvent` under decidability. -/
theorem berfCorrectDecisionEvent_def {Ω : Type*} (p θ : ℝ) (H : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) [Decidable (IsOddsRatioDesirable p h θ)]
    [Decidable (IsOddsRatioUnacceptable p h θ)] :
    berfCorrectDecisionEvent p θ H Y U h =
      if IsOddsRatioDesirable p h θ then berfDeclaredFeasible H Y U h
      else if IsOddsRatioUnacceptable p h θ then berfDeclaredInfeasible H Y U h
      else berfDeclaredFeasible H Y U h ∪ berfDeclaredInfeasible H Y U h := by
  classical simp only [berfCorrectDecisionEvent]; split_ifs <;> rfl

/-- Unfolding equation for `berfConstraintCDEvent`. -/
theorem berfConstraintCDEvent_def {Ω : Type*} {d : ℕ} (p θ : ℝ) (H : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : Fin d → ℝ) :
    berfConstraintCDEvent p θ H Y U h = ⋂ m : Fin d, berfCorrectDecisionEvent p θ H Y U (h m) :=
  (rfl)

/-- Unfolding equation for `berfSystemCDEvent`. -/
theorem berfSystemCDEvent_def {Ω : Type*} {s : ℕ} (d : Fin s → ℕ) (p θ : Fin s → ℝ)
    (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : (ℓ : Fin s) → Fin (d ℓ) → ℝ) :
    berfSystemCDEvent d p θ H Y U h =
      ⋂ ℓ : Fin s, berfConstraintCDEvent (p ℓ) (θ ℓ) (H ℓ) (Y ℓ) U (h ℓ) := by rfl

/-- Unfolding equation for `berfPCD`. -/
theorem berfPCD_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k s : ℕ}
    (d : Fin s → ℕ) (p : Fin k → Fin s → ℝ) (θ : Fin s → ℝ) (H : Fin s → ℕ)
    (Y : Fin k → Fin s → ℕ → Ω → ℤ) (U : Fin k → ℕ → Ω → ℝ)
    (h : (ℓ : Fin s) → Fin (d ℓ) → ℝ) :
    berfPCD P d p θ H Y U h =
      P.real (⋂ i : Fin k, berfSystemCDEvent d (p i) θ H (Y i) (U i) h) := by rfl

/-- Unfolding equation for `mpbCumulativePCD`. -/
theorem mpbCumulativePCD_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (mode : MPBHeuristicMode) {w k s : ℕ} (d : Fin w → Fin s → ℕ) (p : Fin k → Fin s → ℝ)
    (θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin k → Fin s → ℕ → Ω → ℤ)
    (U : Fin k → ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) :
    mpbCumulativePCD P mode d p θ H Y U h =
      P.real (⋂ i : Fin k, ⋂ u : Fin w, mpbPassSystemCDEvent mode d (p i) θ H (Y i) (U i) h u) :=
  (rfl)

/-- Unfolding equation for `mpbPassCorrectDecisionEvent`. -/
theorem mpbPassCorrectDecisionEvent_def {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ))
    [Decidable (IsOddsRatioDesirable (p ℓ) (h u ℓ m) (θ ℓ))]
    [Decidable (IsOddsRatioUnacceptable (p ℓ) (h u ℓ m) (θ ℓ))] :
    mpbPassCorrectDecisionEvent mode d p θ H Y U h u ℓ m =
      if IsOddsRatioDesirable (p ℓ) (h u ℓ m) (θ ℓ) then
        mpbPassDeclaredFeasible mode d H h Y U u ℓ m
      else if IsOddsRatioUnacceptable (p ℓ) (h u ℓ m) (θ ℓ) then
        mpbPassDeclaredInfeasible mode d H h Y U u ℓ m
      else mpbPassDeclaredFeasible mode d H h Y U u ℓ m ∪
        mpbPassDeclaredInfeasible mode d H h Y U u ℓ m := by
  classical simp only [mpbPassCorrectDecisionEvent]; split_ifs <;> rfl

/-- Unfolding equation for `mpbPassConstraintCDEvent`. -/
theorem mpbPassConstraintCDEvent_def {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) (ℓ : Fin s) :
    mpbPassConstraintCDEvent mode d p θ H Y U h u ℓ =
      ⋂ m : Fin (d u ℓ), mpbPassCorrectDecisionEvent mode d p θ H Y U h u ℓ m := by rfl

/-- Unfolding equation for `mpbPassSystemCDEvent`. -/
theorem mpbPassSystemCDEvent_def {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) :
    mpbPassSystemCDEvent mode d p θ H Y U h u =
      ⋂ ℓ : Fin s, mpbPassConstraintCDEvent mode d p θ H Y U h u ℓ := by rfl

/-- On pass `0`, `mpbPassCorrectDecisionEvent` coincides with `berfCorrectDecisionEvent`. -/
@[simp]
theorem mpbPassCorrectDecisionEvent_zero {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (hw : 0 < w) (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ)
    (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (ℓ : Fin s) (m : Fin (d ⟨0, hw⟩ ℓ)) :
    mpbPassCorrectDecisionEvent mode d p θ H Y U h ⟨0, hw⟩ ℓ m =
      berfCorrectDecisionEvent (p ℓ) (θ ℓ) (H ℓ) (Y ℓ) U (h ⟨0, hw⟩ ℓ m) := by
  classical
  simp only [mpbPassCorrectDecisionEvent, berfCorrectDecisionEvent,
    mpbPassDeclaredFeasible_zero, mpbPassDeclaredInfeasible_zero]

/-- On pass `0`, `mpbPassSystemCDEvent` coincides with `berfSystemCDEvent`. -/
@[simp]
theorem mpbPassSystemCDEvent_zero {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode) (hw : 0 < w)
    (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) :
    mpbPassSystemCDEvent mode d p θ H Y U h ⟨0, hw⟩ =
      berfSystemCDEvent (d ⟨0, hw⟩) p θ H Y U (h ⟨0, hw⟩) := by
  simp only [mpbPassSystemCDEvent, mpbPassConstraintCDEvent, berfSystemCDEvent_def,
    berfConstraintCDEvent_def, mpbPassCorrectDecisionEvent_zero]

/-- Measurability of `mpbPassCorrectDecisionEvent`. -/
theorem measurableSet_mpbPassCorrectDecisionEvent {Ω : Type*} [MeasurableSpace Ω] {w s : ℕ}
    (mode : MPBHeuristicMode) (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ)
    {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ ℓ n, Measurable (Y ℓ n))
    (hU : ∀ n, Measurable (U n)) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) :
    MeasurableSet (mpbPassCorrectDecisionEvent mode d p θ H Y U h u ℓ m) := by
  classical
  dsimp only [mpbPassCorrectDecisionEvent]
  split_ifs
  · exact measurableSet_mpbPassDeclaredFeasible mode d H h hY hU u ℓ m
  · exact measurableSet_mpbPassDeclaredInfeasible mode d H h hY hU u ℓ m
  · exact (measurableSet_mpbPassDeclaredFeasible mode d H h hY hU u ℓ m).union
      (measurableSet_mpbPassDeclaredInfeasible mode d H h hY hU u ℓ m)

/-- Measurability of `mpbPassConstraintCDEvent`. -/
theorem measurableSet_mpbPassConstraintCDEvent {Ω : Type*} [MeasurableSpace Ω] {w s : ℕ}
    (mode : MPBHeuristicMode) (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ)
    {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ ℓ n, Measurable (Y ℓ n))
    (hU : ∀ n, Measurable (U n)) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) (ℓ : Fin s) :
    MeasurableSet (mpbPassConstraintCDEvent mode d p θ H Y U h u ℓ) :=
  MeasurableSet.iInter fun m ↦ measurableSet_mpbPassCorrectDecisionEvent mode d p θ H hY hU h u ℓ m

/-- Measurability of `mpbPassSystemCDEvent`. -/
theorem measurableSet_mpbPassSystemCDEvent {Ω : Type*} [MeasurableSpace Ω] {w s : ℕ}
    (mode : MPBHeuristicMode) (d : Fin w → Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ)
    {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ ℓ n, Measurable (Y ℓ n))
    (hU : ∀ n, Measurable (U n)) (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ)
    (u : Fin w) :
    MeasurableSet (mpbPassSystemCDEvent mode d p θ H Y U h u) :=
  MeasurableSet.iInter fun ℓ ↦ measurableSet_mpbPassConstraintCDEvent mode d p θ H hY hU h u ℓ

/-- In the desirable regime, `berfCorrectDecisionEvent` equals `berfDeclaredFeasible`. -/
theorem berfCorrectDecisionEvent_of_desirable {Ω : Type*} {p θ : ℝ} (H : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) {h : ℝ} (hd : IsOddsRatioDesirable p h θ) :
    berfCorrectDecisionEvent p θ H Y U h = berfDeclaredFeasible H Y U h := by
  classical rw [berfCorrectDecisionEvent_def, ite_eq_left hd]

/-- In the unacceptable regime, `berfCorrectDecisionEvent` equals `berfDeclaredInfeasible`. -/
theorem berfCorrectDecisionEvent_of_unacceptable {Ω : Type*} {p θ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) (H : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (hu : IsOddsRatioUnacceptable p h θ) :
    berfCorrectDecisionEvent p θ H Y U h = berfDeclaredInfeasible H Y U h := by
  have hnot_d : ¬ IsOddsRatioDesirable p h θ := fun hd ↦
    not_isOddsRatioDesirable_and_unacceptable hp0 hp1 hh0 hh1 hθ ⟨hd, hu⟩
  classical rw [berfCorrectDecisionEvent_def, ite_eq_right hnot_d, ite_eq_left hu]

/-- In the acceptable regime, `berfCorrectDecisionEvent` is the finite-decision union. -/
theorem berfCorrectDecisionEvent_of_acceptable {Ω : Type*} {p θ : ℝ} (H : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) {h : ℝ} (ha : IsOddsRatioAcceptable p h θ) :
    berfCorrectDecisionEvent p θ H Y U h =
      berfDeclaredFeasible H Y U h ∪ berfDeclaredInfeasible H Y U h := by
  rw [isOddsRatioAcceptable_iff] at ha
  classical rw [berfCorrectDecisionEvent_def, ite_eq_right ha.1, ite_eq_right ha.2]

/-- Measurability of `berfCorrectDecisionEvent p θ H Y U h`. -/
theorem measurableSet_berfCorrectDecisionEvent {Ω : Type*} [MeasurableSpace Ω] (p θ : ℝ)
    (H : ℕ) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hU : ∀ n, Measurable (U n)) (h : ℝ) :
    MeasurableSet (berfCorrectDecisionEvent p θ H Y U h) := by
  classical
  rw [berfCorrectDecisionEvent_def]
  split_ifs
  · exact measurableSet_berfDeclaredFeasible H hY hU h
  · exact measurableSet_berfDeclaredInfeasible H hY hU h
  · exact (measurableSet_berfDeclaredFeasible H hY hU h).union
      (measurableSet_berfDeclaredInfeasible H hY hU h)

/-- Measurability of `berfConstraintCDEvent p θ H Y U h`. -/
theorem measurableSet_berfConstraintCDEvent {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (p θ : ℝ)
    (H : ℕ) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hU : ∀ n, Measurable (U n)) (h : Fin d → ℝ) :
    MeasurableSet (berfConstraintCDEvent p θ H Y U h) :=
  MeasurableSet.iInter fun m ↦ measurableSet_berfCorrectDecisionEvent p θ H hY hU (h m)

/-- Measurability of `berfSystemCDEvent d p θ H Y U h`. -/
theorem measurableSet_berfSystemCDEvent {Ω : Type*} [MeasurableSpace Ω] {s : ℕ} (d : Fin s → ℕ)
    (p θ : Fin s → ℝ) (H : Fin s → ℕ) {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY : ∀ ℓ n, Measurable (Y ℓ n)) (hU : ∀ n, Measurable (U n))
    (h : (ℓ : Fin s) → Fin (d ℓ) → ℝ) :
    MeasurableSet (berfSystemCDEvent d p θ H Y U h) :=
  MeasurableSet.iInter fun ℓ ↦
    measurableSet_berfConstraintCDEvent (p ℓ) (θ ℓ) (H ℓ) (hY ℓ) hU (h ℓ)

/-- At `w = 1`, `mpbCumulativePCD` coincides identically with `berfPCD` for every heuristic
`mode`. -/
@[simp]
theorem mpbCumulativePCD_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (mode : MPBHeuristicMode) {k s : ℕ} (d : Fin 1 → Fin s → ℕ) (p : Fin k → Fin s → ℝ)
    (θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin k → Fin s → ℕ → Ω → ℤ)
    (U : Fin k → ℕ → Ω → ℝ) (h : (u : Fin 1) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) :
    mpbCumulativePCD P mode d p θ H Y U h = berfPCD P (d 0) p θ H Y U (h 0) := by
  rw [mpbCumulativePCD_def, berfPCD_def]
  congr 1
  refine Set.iInter_congr fun i ↦ ?_
  have heq : (⋂ u : Fin 1, mpbPassSystemCDEvent mode d (p i) θ H (Y i) (U i) h u) =
      mpbPassSystemCDEvent mode d (p i) θ H (Y i) (U i) h ⟨0, Nat.one_pos⟩ := by
    ext ω; simp [Fin.forall_fin_one]
  rw [heq, mpbPassSystemCDEvent_zero]
  rfl

/-- For `0 < w`, cumulative multi-pass `PCD` is bounded above by first-pass `berfPCD`. -/
theorem mpbCumulativePCD_le_berfPCD {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (mode : MPBHeuristicMode) {w k s : ℕ} (hw : 0 < w)
    (d : Fin w → Fin s → ℕ) (p : Fin k → Fin s → ℝ) (θ : Fin s → ℝ) (H : Fin s → ℕ)
    (Y : Fin k → Fin s → ℕ → Ω → ℤ) (U : Fin k → ℕ → Ω → ℝ)
    (h : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) :
    mpbCumulativePCD P mode d p θ H Y U h ≤ berfPCD P (d ⟨0, hw⟩) p θ H Y U (h ⟨0, hw⟩) := by
  rw [mpbCumulativePCD_def, berfPCD_def]
  refine measureReal_mono (fun ω hω ↦ ?_)
  simp only [Set.mem_iInter] at hω ⊢
  intro i
  simpa only [mpbPassSystemCDEvent_zero] using hω i ⟨0, hw⟩

end CorrectDecisionEvents

/-! ### 2. Single-system statistical validity (`Lemma 1`, `Lemma 2`, `Theorem 1`, `Corollary 1`) -/

section SingleSystemValidity

private lemma berf_single_system_single_threshold_ge_ratio_of_desirable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {h θ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P)
    (hd : IsOddsRatioDesirable (p : ℝ) h θ) :
    θ ^ H / (1 + θ ^ H) ≤ P.real (berfDeclaredFeasible H Y U h) := by
  have hθ0 : 0 < θ := by linarith
  have hbound : θ ^ H / (1 + θ ^ H) ≤ 1 := by
    have hden : 0 < 1 + θ ^ H := by positivity
    rw [div_le_one hden]; linarith
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · rw [measureReal_berfDeclaredFeasible_of_eq_zero hp0.symm hh0 hh1 hH
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
    exact hbound
  · rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
    · exact absurd hd (hp1 ▸ not_isOddsRatioDesirable_one hh1 hθ0)
    · rw [measureReal_berfDeclaredFeasible hp0 hp1 hh0 hh1 hH
        hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep,
        berfLowerAbsorptionFormula_def]
      exact monotoneOn_pow_div_one_add_pow H (Set.mem_Ici.mpr hθ0.le)
        (Set.mem_Ici.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr p.2.2) hh0.le)
          (mul_nonneg hp0.le (sub_nonneg.mpr hh1.le))))
        ((isOddsRatioDesirable_iff_ratio hp0 hh1).mp hd)

private lemma berf_single_system_single_threshold_ge_ratio_of_unacceptable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {h θ : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hθ : 1 < θ) {H : ℕ} (hH : 0 < H)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P)
    (hu : IsOddsRatioUnacceptable (p : ℝ) h θ) :
    θ ^ H / (1 + θ ^ H) ≤ P.real (berfDeclaredInfeasible H Y U h) := by
  have hθ0 : 0 < θ := by linarith
  have hbound : θ ^ H / (1 + θ ^ H) ≤ 1 := by
    have hden : 0 < 1 + θ ^ H := by positivity
    rw [div_le_one hden]; linarith
  rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
  · rw [measureReal_berfDeclaredInfeasible_of_eq_one hp1 hh0 hh1 hH
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
    exact hbound
  · rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
    · exact absurd hu (hp0 ▸ not_isOddsRatioUnacceptable_zero hh0 hθ0)
    · rw [measureReal_berfDeclaredInfeasible hp0 hp1 hh0 hh1 hH
        hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep,
        one_sub_berfLowerAbsorptionFormula hp0 hp1 hh0 hh1 H]
      exact monotoneOn_pow_div_one_add_pow H (Set.mem_Ici.mpr hθ0.le)
        (Set.mem_Ici.mpr (div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hh1.le))
          (mul_nonneg (sub_nonneg.mpr p.2.2) hh0.le)))
        ((isOddsRatioUnacceptable_iff_ratio hp1 hh0).mp hu)

/-- **Gambler's ruin lower bound for a single system, constraint, and threshold.** For any barrier
height `0 < H`, `θ ^ H / (1 + θ ^ H) ≤ P.real (berfCorrectDecisionEvent (p : ℝ) θ H Y U h)` across
all `p : unitInterval` (including `p = 0` and `p = 1`). -/
theorem berf_single_system_single_threshold_ge_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {h θ : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hθ : 1 < θ) {H : ℕ} (hH : 0 < H) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    θ ^ H / (1 + θ ^ H) ≤ P.real (berfCorrectDecisionEvent (p : ℝ) θ H Y U h) := by
  by_cases hd : IsOddsRatioDesirable (p : ℝ) h θ
  · rw [berfCorrectDecisionEvent_of_desirable H Y U hd]
    exact berf_single_system_single_threshold_ge_ratio_of_desirable hh0 hh1 hθ hH
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep hd
  · by_cases hu : IsOddsRatioUnacceptable (p : ℝ) h θ
    · rw [berfCorrectDecisionEvent_of_unacceptable p.2.1 p.2.2 hh0 hh1 hθ H Y U hu]
      exact berf_single_system_single_threshold_ge_ratio_of_unacceptable hh0 hh1 hθ hH
        hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep hu
    · have ha : IsOddsRatioAcceptable (p : ℝ) h θ := (isOddsRatioAcceptable_iff _ _ _).mpr ⟨hd, hu⟩
      rw [berfCorrectDecisionEvent_of_acceptable H Y U ha,
        berfDeclaredFeasible_union_berfDeclaredInfeasible hH Y U h, measureReal_def,
        ae_berfStoppingTime_ne_top hh0 hh1 hH hY_meas hY_indep hY_law hU_meas hU_indep hU_unif
          hYU_indep,
        ENNReal.toReal_one]
      have hθ0 : 0 < θ := by linarith
      have hden : 0 < 1 + θ ^ H := by positivity
      rw [div_le_one hden]; linarith

/-- **Single-system, single-constraint, single-threshold statistical validity.** Using the minimal
barrier height `berfBarrierHeight θ β`, `1 - β ≤ P.real (berfCorrectDecisionEvent ...)`. -/
theorem berf_single_system_single_threshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {h θ β : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hθ : 1 < θ) (hβ : 0 < β) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    1 - β ≤
      P.real (berfCorrectDecisionEvent (p : ℝ) θ (berfBarrierHeight θ β) Y U h) :=
  (one_sub_le_pow_berfBarrierHeight_div hθ hβ).trans
    (berf_single_system_single_threshold_ge_ratio hh0 hh1 hθ (berfBarrierHeight_pos hθ hβ)
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep)

private lemma measureReal_iInter_fin_eq_one {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ι → Set Ω} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_one : ∀ i, P (E i) = 1) : P.real (⋂ i : ι, E i) = 1 := by
  have hP1 : P (⋂ i : ι, E i) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iInter hE_meas), Set.compl_iInter]
    refine measure_iUnion_null fun i ↦ ?_
    exact (prob_compl_eq_zero_iff (hE_meas i)).mpr (hE_one i)
  rw [measureReal_def, hP1, ENNReal.toReal_one]

private lemma measureReal_inter_ge_add_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real A + P.real B - 1 ≤ P.real (A ∩ B) := by
  have hcompl : P.real (Aᶜ ∪ Bᶜ) ≤ P.real Aᶜ + P.real Bᶜ := measureReal_union_le Aᶜ Bᶜ
  rw [← Set.compl_inter, probReal_compl_eq_one_sub (hA.inter hB),
    probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hB] at hcompl
  linarith

private lemma measureReal_inter_eq_left_of_measure_right_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} (hB_meas : MeasurableSet B)
    (hB : P B = 1) : P.real (A ∩ B) = P.real A := by
  have hdiff : P (A \ B) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) ((prob_compl_eq_zero_iff hB_meas).mpr hB)
  have hPB : P (A ∩ B) = P A := by
    have hadd := measure_inter_add_sdiff (μ := P) A hB_meas
    rwa [hdiff, add_zero] at hadd
  rw [measureReal_def, measureReal_def, hPB]

/-- **Single-system, single-constraint, multiple-threshold statistical validity (monotone form).**
For `0 < d` monotone thresholds `h : Fin d → ℝ` in `(0, 1)`, the joint correct-decision event has
probability at least `1 - β` when `d = 1` and at least `1 - 2 * β` when `d ≥ 2`. -/
theorem berf_single_system_multiple_thresholds_monotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} {θ β : ℝ} (hθ : 1 < θ)
    (hβ : 0 < β) {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ} (hmono : Monotone h)
    (hh : ∀ m : Fin d, 0 < h m ∧ h m < 1) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    (if d = 1 then 1 - β else 1 - 2 * β) ≤
      P.real (berfConstraintCDEvent (p : ℝ) θ (berfBarrierHeight θ β) Y U h) := by
  let H : ℕ := berfBarrierHeight θ β
  have hH : 0 < H := berfBarrierHeight_pos hθ hβ
  by_cases hd1 : d = 1
  · subst hd1
    rw [ite_eq_left rfl, berfConstraintCDEvent_def]
    have hEq : (⋂ m : Fin 1, berfCorrectDecisionEvent (p : ℝ) θ H Y U (h m)) =
        berfCorrectDecisionEvent (p : ℝ) θ H Y U (h 0) := by
      ext ω; simp [Fin.forall_fin_one]
    rw [hEq]
    exact berf_single_system_single_threshold (hh 0).1 (hh 0).2 hθ hβ
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
  · rw [ite_eq_right hd1]
    by_cases hAllD : ∀ m : Fin d, IsOddsRatioDesirable (p : ℝ) (h m) θ
    · let m₀ : Fin d := ⟨0, hd⟩
      have hsub : berfCorrectDecisionEvent (p : ℝ) θ H Y U (h m₀) ⊆
          berfConstraintCDEvent (p : ℝ) θ H Y U h := by
        intro ω hω
        rw [berfConstraintCDEvent_def, Set.mem_iInter]
        intro m
        rw [berfCorrectDecisionEvent_of_desirable H Y U (hAllD m)]
        rw [berfCorrectDecisionEvent_of_desirable H Y U (hAllD m₀)] at hω
        exact berfDeclaredFeasible_mono_threshold H Y U (hmono (show m₀ ≤ m from Nat.zero_le m.1))
          hω
      have h1m : 1 - β ≤ P.real (berfCorrectDecisionEvent (p : ℝ) θ H Y U (h m₀)) :=
        berf_single_system_single_threshold (hh m₀).1 (hh m₀).2 hθ hβ
          hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
      have hmon : P.real (berfCorrectDecisionEvent (p : ℝ) θ H Y U (h m₀)) ≤
          P.real (berfConstraintCDEvent (p : ℝ) θ H Y U h) :=
        measureReal_mono hsub (measure_ne_top P _)
      linarith
    · by_cases hAllU : ∀ m : Fin d, IsOddsRatioUnacceptable (p : ℝ) (h m) θ
      · let mLast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
        have hsub : berfCorrectDecisionEvent (p : ℝ) θ H Y U (h mLast) ⊆
            berfConstraintCDEvent (p : ℝ) θ H Y U h := by
          intro ω hω
          rw [berfConstraintCDEvent_def, Set.mem_iInter]
          intro m
          rw [berfCorrectDecisionEvent_of_unacceptable p.2.1 p.2.2 (hh m).1 (hh m).2 hθ H Y U
            (hAllU m)]
          rw [berfCorrectDecisionEvent_of_unacceptable p.2.1 p.2.2 (hh mLast).1 (hh mLast).2 hθ H
            Y U (hAllU mLast)] at hω
          exact berfDeclaredInfeasible_anti_threshold H Y U
            (hmono (show m ≤ mLast by exact Nat.le_pred_of_lt m.isLt)) hω
        have h1m : 1 - β ≤ P.real (berfCorrectDecisionEvent (p : ℝ) θ H Y U (h mLast)) :=
          berf_single_system_single_threshold (hh mLast).1 (hh mLast).2 hθ hβ
            hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
        have hmon : P.real (berfCorrectDecisionEvent (p : ℝ) θ H Y U (h mLast)) ≤
            P.real (berfConstraintCDEvent (p : ℝ) θ H Y U h) :=
          measureReal_mono hsub (measure_ne_top P _)
        linarith
      · let Efin := ⋂ m : Fin d, {ω | berfStoppingTime H Y U (h m) ω ≠ ⊤}
        have hEfin_meas : MeasurableSet Efin := MeasurableSet.iInter fun m ↦
          (measurableSet_singleton (⊤ : WithTop ℕ)).compl.preimage
            (measurable_berfStoppingTime H hY_meas hU_meas (h m))
        have hE_fin : P Efin = 1 := by
          rw [← prob_compl_eq_zero_iff hEfin_meas, Set.compl_iInter]
          refine measure_iUnion_null fun m ↦ (prob_compl_eq_zero_iff
            ((measurableSet_singleton (⊤ : WithTop ℕ)).compl.preimage
              (measurable_berfStoppingTime H hY_meas hU_meas (h m)))).mpr
            (ae_berfStoppingTime_ne_top (hh m).1 (hh m).2 hH
              hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep)
        rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
        · exfalso; exact hAllD fun m ↦ by rw [← hp0]; exact isOddsRatioDesirable_zero (hh m).1.le θ
        · rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
          · exfalso
            exact hAllU fun m ↦ by rw [hp1]; exact isOddsRatioUnacceptable_one (hh m).2.le θ
          · let hL : ℝ := slippageLowerThreshold (p : ℝ) θ
            let hU : ℝ := slippageUpperThreshold (p : ℝ) θ
            have hhL0 : 0 < hL := slippageLowerThreshold_pos hp0 hp1 hθ
            have hhL1 : hL < 1 := (slippageLowerThreshold_lt_self hp0 hp1 hθ).trans hp1
            have hhU0 : 0 < hU := hp0.trans (lt_slippageUpperThreshold hp0 hp1 hθ)
            have hhU1 : hU < 1 := slippageUpperThreshold_lt_one hp0 hp1 hθ
            have hL_unacc : IsOddsRatioUnacceptable (p : ℝ) hL θ :=
              isOddsRatioUnacceptable_slippageLowerThreshold hp0 hp1 (by linarith)
            have hU_des : IsOddsRatioDesirable (p : ℝ) hU θ :=
              isOddsRatioDesirable_slippageUpperThreshold hp0 hp1 (by linarith)
            let EL := berfCorrectDecisionEvent (p : ℝ) θ H Y U hL
            let EU := berfCorrectDecisionEvent (p : ℝ) θ H Y U hU
            have hsub : EL ∩ EU ∩ Efin ⊆ berfConstraintCDEvent (p : ℝ) θ H Y U h := by
              intro ω ⟨⟨hωL, hωU⟩, hωfin⟩
              rw [berfConstraintCDEvent_def, Set.mem_iInter]
              intro m
              by_cases hd_m : IsOddsRatioDesirable (p : ℝ) (h m) θ
              · rw [berfCorrectDecisionEvent_of_desirable H Y U hd_m]
                rw [show EU = berfDeclaredFeasible H Y U hU from
                  berfCorrectDecisionEvent_of_desirable H Y U hU_des] at hωU
                exact berfDeclaredFeasible_mono_threshold H Y U
                  ((isOddsRatioDesirable_iff_slippageUpperThreshold_le hp0 hp1
                    (by linarith)).mp hd_m)
                  hωU
              · by_cases hu_m : IsOddsRatioUnacceptable (p : ℝ) (h m) θ
                · rw [berfCorrectDecisionEvent_of_unacceptable p.2.1 p.2.2 (hh m).1 (hh m).2 hθ H
                    Y U hu_m]
                  rw [show EL = berfDeclaredInfeasible H Y U hL from
                    berfCorrectDecisionEvent_of_unacceptable p.2.1 p.2.2 hhL0 hhL1 hθ H Y U
                      hL_unacc] at hωL
                  exact berfDeclaredInfeasible_anti_threshold H Y U
                    ((isOddsRatioUnacceptable_iff_le_slippageLowerThreshold hp0 hp1
                      (by linarith)).mp hu_m) hωL
                · have ha_m : IsOddsRatioAcceptable (p : ℝ) (h m) θ :=
                    (isOddsRatioAcceptable_iff _ _ _).mpr ⟨hd_m, hu_m⟩
                  rw [berfCorrectDecisionEvent_of_acceptable H Y U ha_m,
                    berfDeclaredFeasible_union_berfDeclaredInfeasible hH Y U (h m)]
                  exact Set.mem_iInter.mp hωfin m
            have hEL_meas : MeasurableSet EL :=
              measurableSet_berfCorrectDecisionEvent (p : ℝ) θ H hY_meas hU_meas hL
            have hEU_meas : MeasurableSet EU :=
              measurableSet_berfCorrectDecisionEvent (p : ℝ) θ H hY_meas hU_meas hU
            have hEL_ge : 1 - β ≤ P.real EL :=
              berf_single_system_single_threshold hhL0 hhL1 hθ hβ
                hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
            have hEU_ge : 1 - β ≤ P.real EU :=
              berf_single_system_single_threshold hhU0 hhU1 hθ hβ
                hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
            have hmon : P.real (EL ∩ EU ∩ Efin) ≤
                P.real (berfConstraintCDEvent (p : ℝ) θ H Y U h) :=
              measureReal_mono hsub (measure_ne_top P _)
            have hinter1 : P.real (EL ∩ EU ∩ Efin) = P.real (EL ∩ EU) :=
              measureReal_inter_eq_left_of_measure_right_eq_one hEfin_meas hE_fin
            have hbonf : P.real EL + P.real EU - 1 ≤ P.real (EL ∩ EU) :=
              measureReal_inter_ge_add_sub_one hEL_meas hEU_meas
            linarith

/-- **Single-system, single-constraint, multiple-threshold statistical validity (`StrictMono`
form).** For `0 < d` strictly increasing thresholds `h : Fin d → ℝ` in `(0, 1)`, the joint
correct-decision event has probability at least `1 - β` when `d = 1` and at least `1 - 2 * β` when
`d ≥ 2`. -/
theorem berf_single_system_multiple_thresholds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {θ β : ℝ} (hθ : 1 < θ) (hβ : 0 < β) {d : ℕ}
    (hd : 0 < d) {h : Fin d → ℝ} (hmono : StrictMono h) (hh : ∀ m : Fin d, 0 < h m ∧ h m < 1)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    (if d = 1 then 1 - β else 1 - 2 * β) ≤
      P.real (berfConstraintCDEvent (p : ℝ) θ (berfBarrierHeight θ β) Y U h) :=
  berf_single_system_multiple_thresholds_monotone hθ hβ hd hmono.monotone hh
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

private lemma measureReal_iInter_fin_bonferroni {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {E : Fin n → Set Ω} (hE : ∀ i, MeasurableSet (E i)) :
    1 - ∑ i : Fin n, (1 - P.real (E i)) ≤ P.real (⋂ i : Fin n, E i) := by
  have hcompl : P.real (⋃ i : Fin n, (E i)ᶜ) ≤ ∑ i : Fin n, P.real (E i)ᶜ :=
    measureReal_iUnion_fintype_le (fun i ↦ (E i)ᶜ)
  rw [← Set.compl_iInter, probReal_compl_eq_one_sub (MeasurableSet.iInter hE)] at hcompl
  simp_rw [fun i ↦ probReal_compl_eq_one_sub (μ := P) (hE i)] at hcompl
  linarith

private lemma iIndepFun_coord_of_vec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : ℕ}
    {Y : Fin s → ℕ → Ω → ℤ} (hY_indep : iIndepFun (fun n ω (ℓ : Fin s) ↦ Y ℓ n ω) P)
    (ℓ : Fin s) : iIndepFun (Y ℓ) P :=
  hY_indep.comp (fun _ v ↦ v ℓ) fun _ ↦ measurable_pi_apply ℓ

private lemma indepFun_coord_of_vec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : ℕ}
    {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hYU_indep : IndepFun (fun ω n (ℓ : Fin s) ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P) (ℓ : Fin s) :
    IndepFun (fun ω n ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P :=
  hYU_indep.comp
    (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply ℓ).comp (measurable_pi_apply n))
    measurable_id

private theorem berf_single_system_multiple_constraints_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ} (d : Fin s → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) (p : Fin s → unitInterval) (θ β_alloc : Fin s → ℝ)
    (hθ : ∀ ℓ, 1 < θ ℓ) (hβ_alloc : ∀ ℓ, 0 < β_alloc ℓ) {β : ℝ}
    (hsum_le : ∑ ℓ : Fin s, (if d ℓ = 1 then β_alloc ℓ else 2 * β_alloc ℓ) ≤ β)
    {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ ℓ n, Measurable (Y ℓ n))
    (hY_indep : iIndepFun (fun n ω (ℓ : Fin s) ↦ Y ℓ n ω) P)
    (hY_law : ∀ ℓ n, HasLaw (Y ℓ n) (bernoulliMeasure 1 0 (p ℓ)) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n (ℓ : Fin s) ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P) :
    1 - β ≤
      P.real (berfSystemCDEvent d (fun ℓ ↦ (p ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ) (β_alloc ℓ)) Y U h) := by
  rw [berfSystemCDEvent_def]
  have hbonf := measureReal_iInter_fin_bonferroni (P := P) fun ℓ : Fin s ↦
    measurableSet_berfConstraintCDEvent ((p ℓ : ℝ)) (θ ℓ) (berfBarrierHeight (θ ℓ) (β_alloc ℓ))
      (hY_meas ℓ) hU_meas (h ℓ)
  have hterm : ∀ ℓ : Fin s,
      1 - P.real (berfConstraintCDEvent ((p ℓ : ℝ)) (θ ℓ) (berfBarrierHeight (θ ℓ) (β_alloc ℓ))
        (Y ℓ) U (h ℓ)) ≤
        if d ℓ = 1 then β_alloc ℓ else 2 * β_alloc ℓ := fun ℓ ↦ by
    have hlem := berf_single_system_multiple_thresholds (hθ ℓ) (hβ_alloc ℓ) (hd ℓ) (hmono ℓ)
      (hh ℓ) (hY_meas ℓ) (iIndepFun_coord_of_vec hY_indep ℓ) (hY_law ℓ) hU_meas hU_indep
      hU_unif (indepFun_coord_of_vec hYU_indep ℓ)
    split_ifs at hlem ⊢ <;> linarith
  have hsum_terms : ∑ ℓ : Fin s, (1 - P.real (berfConstraintCDEvent ((p ℓ : ℝ)) (θ ℓ)
      (berfBarrierHeight (θ ℓ) (β_alloc ℓ)) (Y ℓ) U (h ℓ))) ≤ β :=
    (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans hsum_le
  linarith

/-- **Single-system multi-constraint validity under equal-constraint split allocation.** For `w > 0`
passes with per-pass counts `d : Fin w → Fin s → ℕ` (`d 0 ℓ > 0`) and rule `(i)` allocation
`β_ℓ = berfConstraintBetaSplit β s (∑ u, d u ℓ)`, the joint correct-decision event on pass `0` has
probability at least `1 - β`. -/
theorem berf_single_system_multiple_constraints_split {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w s : ℕ} (hw : 0 < w) (hs : 0 < s)
    (d : Fin w → Fin s → ℕ) (hd1 : ∀ ℓ, 0 < d ⟨0, hw⟩ ℓ) (p : Fin s → unitInterval)
    (θ : Fin s → ℝ) {β : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hβ : 0 < β)
    {h : (ℓ : Fin s) → Fin (d ⟨0, hw⟩ ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ ℓ n, Measurable (Y ℓ n))
    (hY_indep : iIndepFun (fun n ω (ℓ : Fin s) ↦ Y ℓ n ω) P)
    (hY_law : ∀ ℓ n, HasLaw (Y ℓ n) (bernoulliMeasure 1 0 (p ℓ)) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n (ℓ : Fin s) ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P) :
    1 - β ≤
      P.real (berfSystemCDEvent (d ⟨0, hw⟩) (fun ℓ ↦ (p ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ)
          (berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ))) Y U h) := by
  have htot_pos : ∀ ℓ : Fin s, 0 < ∑ u : Fin w, d u ℓ := fun ℓ ↦
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨0, hw⟩, Finset.mem_univ _, hd1 ℓ⟩
  have hβ_pos : ∀ ℓ : Fin s, 0 < berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ) := fun ℓ ↦
    berfConstraintBetaSplit_pos hβ hs (htot_pos ℓ)
  have hterm : ∀ ℓ : Fin s,
      (if d ⟨0, hw⟩ ℓ = 1 then berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ)
       else 2 * berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ)) ≤ β / (s : ℝ) := fun ℓ ↦ by
    have hd_le_sum : d ⟨0, hw⟩ ℓ ≤ ∑ u : Fin w, d u ℓ :=
      Finset.single_le_sum (f := fun u : Fin w ↦ d u ℓ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hw⟩ : Fin w))
    by_cases h1 : d ⟨0, hw⟩ ℓ = 1
    · rw [ite_eq_left h1]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (htot_pos ℓ)) with hsum1 | hsum_gt
      · rw [← hsum1, berfConstraintBetaSplit_one]
      · rw [berfConstraintBetaSplit_of_one_lt β s hsum_gt]
        exact div_le_div_of_nonneg_left hβ.le (Nat.cast_pos.mpr hs)
          (by linarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s])
    · rw [ite_eq_right h1]
      have hgt1 : 1 < ∑ u : Fin w, d u ℓ :=
        lt_of_lt_of_le (by have := hd1 ℓ; omega) hd_le_sum
      rw [berfConstraintBetaSplit_of_one_lt β s hgt1]
      have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
      apply le_of_eq; field_simp [hs_ne]
  have hsum_le : ∑ ℓ : Fin s,
      (if d ⟨0, hw⟩ ℓ = 1 then berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ)
       else 2 * berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ)) ≤ β := by
    calc ∑ ℓ : Fin s,
          (if d ⟨0, hw⟩ ℓ = 1 then berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ)
           else 2 * berfConstraintBetaSplit β s (∑ u : Fin w, d u ℓ))
        ≤ ∑ _ℓ : Fin s, β / (s : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
      _ = β := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ (Nat.cast_pos.mpr hs).ne']
  exact berf_single_system_multiple_constraints_of_bound (d ⟨0, hw⟩) hd1 p θ _ hθ hβ_pos
    hsum_le hmono hh hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

/-- **Single-system multi-constraint validity under effective-threshold allocation.** For `w > 0`
passes with per-pass counts `d : Fin w → Fin s → ℕ` (`d 0 ℓ > 0`) and rule `(ii)` allocation
`β_ℓ = berfConstraintBetaEffective β w s d`, the joint correct-decision event on pass `0` has
probability at least `1 - β`. -/
theorem berf_single_system_multiple_constraints_effective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w s : ℕ} (hw : 0 < w) (hs : 0 < s)
    (d : Fin w → Fin s → ℕ) (hd1 : ∀ ℓ, 0 < d ⟨0, hw⟩ ℓ) (p : Fin s → unitInterval)
    (θ : Fin s → ℝ) {β : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hβ : 0 < β)
    {h : (ℓ : Fin s) → Fin (d ⟨0, hw⟩ ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ ℓ n, Measurable (Y ℓ n))
    (hY_indep : iIndepFun (fun n ω (ℓ : Fin s) ↦ Y ℓ n ω) P)
    (hY_law : ∀ ℓ n, HasLaw (Y ℓ n) (bernoulliMeasure 1 0 (p ℓ)) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n (ℓ : Fin s) ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P) :
    1 - β ≤
      P.real (berfSystemCDEvent (d ⟨0, hw⟩) (fun ℓ ↦ (p ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ) (berfConstraintBetaEffective β w s d)) Y U h) := by
  let s₀ : Fin s := ⟨0, hs⟩
  have hD_pos : 0 < berfEffectiveThresholdTotal w s d :=
    berfEffectiveThresholdTotal_pos ⟨⟨0, hw⟩, s₀, hd1 s₀⟩
  have hβ_pos : 0 < berfConstraintBetaEffective β w s d :=
    berfConstraintBetaEffective_pos hβ ⟨⟨0, hw⟩, s₀, hd1 s₀⟩
  have hterm_le : ∀ ℓ : Fin s,
      (if d ⟨0, hw⟩ ℓ = 1 then 1 else 2) ≤ min (∑ u : Fin w, d u ℓ) 2 := fun ℓ ↦ by
    have hd_le_sum : d ⟨0, hw⟩ ℓ ≤ ∑ u : Fin w, d u ℓ :=
      Finset.single_le_sum (f := fun u : Fin w ↦ d u ℓ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hw⟩ : Fin w))
    by_cases h1 : d ⟨0, hw⟩ ℓ = 1
    · rw [ite_eq_left h1]
      exact le_min ((Nat.succ_le_of_lt (hd1 ℓ)).trans hd_le_sum) (by norm_num)
    · rw [ite_eq_right h1]
      have hgt1 : 2 ≤ d ⟨0, hw⟩ ℓ := by have := hd1 ℓ; omega
      exact le_min (hgt1.trans hd_le_sum) le_rfl
  have hsum_le : ∑ ℓ : Fin s,
      (if d ⟨0, hw⟩ ℓ = 1 then berfConstraintBetaEffective β w s d
       else 2 * berfConstraintBetaEffective β w s d) ≤ β := by
    have hrewrite : (∑ ℓ : Fin s,
        if d ⟨0, hw⟩ ℓ = 1 then berfConstraintBetaEffective β w s d
        else 2 * berfConstraintBetaEffective β w s d) =
        (∑ ℓ : Fin s, ((if d ⟨0, hw⟩ ℓ = 1 then (1 : ℝ) else 2))) *
          berfConstraintBetaEffective β w s d := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      split_ifs <;> ring
    have hsum_nat : (∑ ℓ : Fin s, if d ⟨0, hw⟩ ℓ = 1 then (1 : ℝ) else 2) ≤
        (berfEffectiveThresholdTotal w s d : ℝ) := by
      rw [berfEffectiveThresholdTotal_def, Nat.cast_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hle := Nat.cast_le (α := ℝ).mpr (hterm_le ℓ)
      split_ifs at hle ⊢ <;> simpa using hle
    rw [hrewrite, berfConstraintBetaEffective_def]
    calc (∑ ℓ : Fin s, if d ⟨0, hw⟩ ℓ = 1 then (1 : ℝ) else 2) *
          (β / (berfEffectiveThresholdTotal w s d : ℝ))
        ≤ (berfEffectiveThresholdTotal w s d : ℝ) *
            (β / (berfEffectiveThresholdTotal w s d : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_nat (div_nonneg hβ.le (Nat.cast_nonneg _))
      _ = β := mul_div_cancel₀ _ (Nat.cast_pos.mpr hD_pos).ne'
  exact berf_single_system_multiple_constraints_of_bound (d ⟨0, hw⟩) hd1 p θ
    (fun _ ↦ berfConstraintBetaEffective β w s d) hθ (fun _ ↦ hβ_pos) hsum_le hmono hh
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

/-- **Single-pass single-system validity (equal-constraint split allocation).** -/
theorem berf_single_pass_single_system_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) (d : Fin s → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (p : Fin s → unitInterval) (θ : Fin s → ℝ) {β : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hβ : 0 < β)
    {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ ℓ n, Measurable (Y ℓ n))
    (hY_indep : iIndepFun (fun n ω (ℓ : Fin s) ↦ Y ℓ n ω) P)
    (hY_law : ∀ ℓ n, HasLaw (Y ℓ n) (bernoulliMeasure 1 0 (p ℓ)) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n (ℓ : Fin s) ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P) :
    1 - β ≤
      P.real (berfSystemCDEvent d (fun ℓ ↦ (p ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ) (berfConstraintBetaSplit β s (d ℓ))) Y U h) := by
  have h1 := berf_single_system_multiple_constraints_split (w := 1) Nat.zero_lt_one hs
    (fun _ ↦ d) hd p θ hθ hβ hmono hh hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep
  simpa using h1

/-- **Single-pass single-system validity (effective-threshold allocation).** -/
theorem berf_single_pass_single_system_effective {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) (d : Fin s → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (p : Fin s → unitInterval) (θ : Fin s → ℝ) {β : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hβ : 0 < β)
    {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY_meas : ∀ ℓ n, Measurable (Y ℓ n))
    (hY_indep : iIndepFun (fun n ω (ℓ : Fin s) ↦ Y ℓ n ω) P)
    (hY_law : ∀ ℓ n, HasLaw (Y ℓ n) (bernoulliMeasure 1 0 (p ℓ)) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n (ℓ : Fin s) ↦ Y ℓ n ω) (fun ω n ↦ U n ω) P) :
    1 - β ≤
      P.real (berfSystemCDEvent d (fun ℓ ↦ (p ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ) (berfConstraintBetaEffective β 1 s (fun _ ↦ d)))
        Y U h) :=
  berf_single_system_multiple_constraints_effective (w := 1) Nat.zero_lt_one hs
    (fun _ ↦ d) hd p θ hθ hβ hmono hh hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep

end SingleSystemValidity

/-! ### 3. Multi-system statistical validity -/

section MultiSystemValidity

private lemma measurableSet_berfSystemCDEvent_of_stream {Ω : Type*}
    {s : ℕ} (d : Fin s → ℕ) (p θ : Fin s → ℝ) (H : Fin s → ℕ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : (ℓ : Fin s) → Fin (d ℓ) → ℝ) :
    MeasurableSet[MeasurableSpace.comap (fun ω ↦ (fun n (ℓ : Fin s) ↦ Y ℓ n ω, fun n ↦ U n ω))
        inferInstance]
      (berfSystemCDEvent d p θ H Y U h) := by
  classical
  let T : (ℓ : Fin s) → Fin (d ℓ) → Set (ℕ → ℤ) := fun ℓ m ↦
    if IsOddsRatioDesirable (p ℓ) (h ℓ m) (θ ℓ) then
      hitBeforeEvent (Set.Iic (-(H ℓ : ℤ))) (Set.Ici (H ℓ : ℤ))
    else if IsOddsRatioUnacceptable (p ℓ) (h ℓ m) (θ ℓ) then
      hitBeforeEvent (Set.Ici (H ℓ : ℤ)) (Set.Iic (-(H ℓ : ℤ)))
    else
      hitBeforeEvent (Set.Iic (-(H ℓ : ℤ))) (Set.Ici (H ℓ : ℤ)) ∪
        hitBeforeEvent (Set.Ici (H ℓ : ℤ)) (Set.Iic (-(H ℓ : ℤ)))
  have hT_meas : ∀ ℓ m, MeasurableSet (T ℓ m) := fun ℓ m ↦ by
    dsimp only [T]; split_ifs
    · exact measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete
    · exact measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete
    · exact (measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete).union
        (measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete)
  let evalWalk : Fin s → (ℓ : Fin s) → Fin (d ℓ) → ((ℕ → Fin s → ℤ) × (ℕ → ℝ)) → ℕ → ℤ :=
    fun _ ℓ m q r ↦
      ∑ n ∈ Finset.range r, (q.1 n ℓ - dummyBernoulli (fun w : ℕ → ℝ ↦ w n) (h ℓ m) q.2)
  let S₀ : Set ((ℕ → Fin s → ℤ) × (ℕ → ℝ)) :=
    ⋂ ℓ : Fin s, ⋂ m : Fin (d ℓ), (evalWalk ℓ ℓ m) ⁻¹' (T ℓ m)
  have hS₀_meas : MeasurableSet S₀ := by
    refine MeasurableSet.iInter fun ℓ ↦ MeasurableSet.iInter fun m ↦ ?_
    have hev : Measurable (evalWalk ℓ ℓ m) := measurable_pi_iff.mpr fun r ↦
      Finset.measurable_sum (Finset.range r) fun n _ ↦
        Measurable.sub
          ((measurable_pi_apply ℓ).comp ((measurable_pi_apply n).comp measurable_fst))
          ((measurable_dummyBernoulli (measurable_pi_apply n) (h ℓ m)).comp measurable_snd)
    exact (hT_meas ℓ m).preimage hev
  have hpre : berfSystemCDEvent d p θ H Y U h =
      (fun ω ↦ (fun n (ℓ : Fin s) ↦ Y ℓ n ω, fun n ↦ U n ω)) ⁻¹' S₀ := by
    ext ω
    simp only [berfSystemCDEvent_def, berfConstraintCDEvent_def, Set.mem_iInter,
      Set.mem_preimage, S₀]
    refine forall_congr' fun ℓ ↦ forall_congr' fun m ↦ ?_
    rw [berfCorrectDecisionEvent_def]
    have hwalk_eq : evalWalk ℓ ℓ m (fun n ℓ ↦ Y ℓ n ω, fun n ↦ U n ω) =
        fun r ↦ berfWalk (Y ℓ) U (h ℓ m) r ω := by
      ext r; simp only [evalWalk, berfWalk_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      classical simp [dummyBernoulli_ite]
    dsimp only [T]
    split_ifs <;> simp only [berfDeclaredFeasible_def, berfDeclaredInfeasible_def,
      Set.mem_union, Set.mem_preimage, hwalk_eq]
  rw [hpre]
  exact ⟨S₀, hS₀_meas, rfl⟩

private theorem berf_multi_system_indep_of_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k s : ℕ} (d : Fin s → ℕ) (p : Fin k → Fin s → unitInterval)
    (θ : Fin s → ℝ) (H : Fin s → ℕ) {α β : ℝ} (hβ1 : β ≤ 1) (hpow : (1 - β) ^ k = 1 - α)
    {Y : Fin k → Fin s → ℕ → Ω → ℤ} {U : Fin k → ℕ → Ω → ℝ}
    (hSys_indep : iIndepFun (fun i ω ↦ (fun n (ℓ : Fin s) ↦ Y i ℓ n ω, fun n ↦ U i n ω)) P)
    {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ}
    (hsingle : ∀ i : Fin k, 1 - β ≤ P.real (berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H
      (Y i) (U i) h)) :
    1 - α ≤ berfPCD P d (fun i ℓ ↦ (p i ℓ : ℝ)) θ H Y U h := by
  rw [berfPCD_def]
  have hprod_meas : P (⋂ i : Fin k, berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H
      (Y i) (U i) h) =
      ∏ i : Fin k, P (berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H (Y i) (U i) h) :=
    hSys_indep.meas_iInter fun i ↦ measurableSet_berfSystemCDEvent_of_stream d _ θ H (Y i) (U i) h
  have hprod_real : P.real (⋂ i : Fin k, berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H
      (Y i) (U i) h) =
      ∏ i : Fin k, P.real (berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H (Y i) (U i) h) := by
    rw [measureReal_def, hprod_meas, ENNReal.toReal_prod]; rfl
  rw [hprod_real]
  calc 1 - α = (1 - β) ^ k := hpow.symm
    _ = ∏ _i : Fin k, (1 - β) := by simp
    _ ≤ ∏ i : Fin k, P.real (berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H (Y i) (U i) h) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hβ1) fun i _ ↦ hsingle i

private theorem berf_multi_system_crn_of_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k s : ℕ} (d : Fin s → ℕ) (p : Fin k → Fin s → unitInterval)
    (θ : Fin s → ℝ) (H : Fin s → ℕ) {α β : ℝ} (hmul : (k : ℝ) * β = α)
    {Y : Fin k → Fin s → ℕ → Ω → ℤ} {U : Fin k → ℕ → Ω → ℝ}
    (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n)) (hU_meas : ∀ i n, Measurable (U i n))
    {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ}
    (hsingle : ∀ i : Fin k, 1 - β ≤ P.real (berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H
      (Y i) (U i) h)) :
    1 - α ≤ berfPCD P d (fun i ℓ ↦ (p i ℓ : ℝ)) θ H Y U h := by
  rw [berfPCD_def]
  have hbonf := measureReal_iInter_fin_bonferroni (P := P) fun i : Fin k ↦
    measurableSet_berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H (hY_meas i) (hU_meas i) h
  have hsum : ∑ i : Fin k,
      (1 - P.real (berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H (Y i) (U i) h)) ≤ α := by
    calc ∑ i : Fin k, (1 - P.real (berfSystemCDEvent d (fun ℓ ↦ (p i ℓ : ℝ)) θ H (Y i) (U i) h))
        ≤ ∑ _i : Fin k, β := Finset.sum_le_sum fun i _ ↦ by linarith [hsingle i]
      _ = (k : ℝ) * β := by simp
      _ = α := hmul
  linarith

/-- **Multi-system statistical validity under independent systems and equal-constraint split
allocation.** Across `k > 0` independent systems and `s > 0` constraints with per-system nominal
error `berfSystemBetaIndep α k`, `1 - α ≤ berfPCD`. -/
theorem berf_multi_system_valid_indep_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w k s : ℕ} (hw : 0 < w) (hk : 0 < k) (hs : 0 < s)
    (d : Fin w → Fin s → ℕ) (hd1 : ∀ ℓ, 0 < d ⟨0, hw⟩ ℓ) (p : Fin k → Fin s → unitInterval)
    (θ : Fin s → ℝ) {α : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α) (hα1 : α < 1)
    {h : (ℓ : Fin s) → Fin (d ⟨0, hw⟩ ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin k → Fin s → ℕ → Ω → ℤ}
    {U : Fin k → ℕ → Ω → ℝ} (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P)
    (hSys_indep : iIndepFun (fun i ω ↦ (fun n (ℓ : Fin s) ↦ Y i ℓ n ω, fun n ↦ U i n ω)) P) :
    1 - α ≤ berfPCD P (d ⟨0, hw⟩) (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaSplit (berfSystemBetaIndep α k) s (∑ u : Fin w, d u ℓ))) Y U h :=
  berf_multi_system_indep_of_single (d ⟨0, hw⟩) p θ _
    (berfSystemBetaIndep_lt_one hα1 k).le (one_sub_berfSystemBetaIndep_pow hα1.le hk)
    hSys_indep fun i ↦
      berf_single_system_multiple_constraints_split hw hs d hd1 (p i) θ hθ
        (berfSystemBetaIndep_pos hα0 hα1 hk) hmono hh (hY_meas i) (hY_indep i) (hY_law i)
        (hU_meas i) (hU_indep i) (hU_unif i) (hYU_indep i)

/-- **Multi-system statistical validity under independent systems and effective-threshold
allocation.** -/
theorem berf_multi_system_valid_indep_effective {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w k s : ℕ} (hw : 0 < w) (hk : 0 < k) (hs : 0 < s)
    (d : Fin w → Fin s → ℕ) (hd1 : ∀ ℓ, 0 < d ⟨0, hw⟩ ℓ) (p : Fin k → Fin s → unitInterval)
    (θ : Fin s → ℝ) {α : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α) (hα1 : α < 1)
    {h : (ℓ : Fin s) → Fin (d ⟨0, hw⟩ ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin k → Fin s → ℕ → Ω → ℤ}
    {U : Fin k → ℕ → Ω → ℝ} (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P)
    (hSys_indep : iIndepFun (fun i ω ↦ (fun n (ℓ : Fin s) ↦ Y i ℓ n ω, fun n ↦ U i n ω)) P) :
    1 - α ≤ berfPCD P (d ⟨0, hw⟩) (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaEffective (berfSystemBetaIndep α k) w s d)) Y U h :=
  berf_multi_system_indep_of_single (d ⟨0, hw⟩) p θ _
    (berfSystemBetaIndep_lt_one hα1 k).le (one_sub_berfSystemBetaIndep_pow hα1.le hk)
    hSys_indep fun i ↦
      berf_single_system_multiple_constraints_effective hw hs d hd1 (p i) θ hθ
        (berfSystemBetaIndep_pos hα0 hα1 hk) hmono hh (hY_meas i) (hY_indep i) (hY_law i)
        (hU_meas i) (hU_indep i) (hU_unif i) (hYU_indep i)

/-- **Multi-system statistical validity under CRN and equal-constraint split allocation.** Across
`k > 0` possibly cross-correlated systems under CRN with per-system nominal error
`berfSystemBetaCRN α k`, `1 - α ≤ berfPCD`. -/
theorem berf_multi_system_valid_crn_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w k s : ℕ} (hw : 0 < w) (hk : 0 < k) (hs : 0 < s)
    (d : Fin w → Fin s → ℕ) (hd1 : ∀ ℓ, 0 < d ⟨0, hw⟩ ℓ) (p : Fin k → Fin s → unitInterval)
    (θ : Fin s → ℝ) {α : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α)
    {h : (ℓ : Fin s) → Fin (d ⟨0, hw⟩ ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin k → Fin s → ℕ → Ω → ℤ}
    {U : Fin k → ℕ → Ω → ℝ} (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P) :
    1 - α ≤ berfPCD P (d ⟨0, hw⟩) (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaSplit (berfSystemBetaCRN α k) s (∑ u : Fin w, d u ℓ))) Y U h :=
  berf_multi_system_crn_of_single (d ⟨0, hw⟩) p θ _ (mul_berfSystemBetaCRN α hk)
    hY_meas hU_meas fun i ↦
      berf_single_system_multiple_constraints_split hw hs d hd1 (p i) θ hθ
        (berfSystemBetaCRN_pos hα0 hk) hmono hh (hY_meas i) (hY_indep i) (hY_law i)
        (hU_meas i) (hU_indep i) (hU_unif i) (hYU_indep i)

/-- **Multi-system statistical validity under CRN and effective-threshold allocation.** -/
theorem berf_multi_system_valid_crn_effective {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w k s : ℕ} (hw : 0 < w) (hk : 0 < k) (hs : 0 < s)
    (d : Fin w → Fin s → ℕ) (hd1 : ∀ ℓ, 0 < d ⟨0, hw⟩ ℓ) (p : Fin k → Fin s → unitInterval)
    (θ : Fin s → ℝ) {α : ℝ} (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α)
    {h : (ℓ : Fin s) → Fin (d ⟨0, hw⟩ ℓ) → ℝ} (hmono : ∀ ℓ, StrictMono (h ℓ))
    (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1) {Y : Fin k → Fin s → ℕ → Ω → ℤ}
    {U : Fin k → ℕ → Ω → ℝ} (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P) :
    1 - α ≤ berfPCD P (d ⟨0, hw⟩) (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaEffective (berfSystemBetaCRN α k) w s d)) Y U h :=
  berf_multi_system_crn_of_single (d ⟨0, hw⟩) p θ _ (mul_berfSystemBetaCRN α hk)
    hY_meas hU_meas fun i ↦
      berf_single_system_multiple_constraints_effective hw hs d hd1 (p i) θ hθ
        (berfSystemBetaCRN_pos hα0 hk) hmono hh (hY_meas i) (hY_indep i) (hY_law i)
        (hU_meas i) (hU_indep i) (hU_unif i) (hYU_indep i)

/-- **Single-pass multi-system statistical validity under independent systems and equal-constraint
split allocation.** -/
theorem berf_single_pass_multi_system_indep_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (d : Fin s → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) (p : Fin k → Fin s → unitInterval) (θ : Fin s → ℝ) {α : ℝ}
    (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α) (hα1 : α < 1) {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ}
    (hmono : ∀ ℓ, StrictMono (h ℓ)) (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1)
    {Y : Fin k → Fin s → ℕ → Ω → ℤ} {U : Fin k → ℕ → Ω → ℝ}
    (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P)
    (hSys_indep : iIndepFun (fun i ω ↦ (fun n (ℓ : Fin s) ↦ Y i ℓ n ω, fun n ↦ U i n ω)) P) :
    1 - α ≤ berfPCD P d (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaSplit (berfSystemBetaIndep α k) s (d ℓ))) Y U h := by
  have hres := berf_multi_system_valid_indep_split (w := 1) Nat.zero_lt_one hk hs
    (fun _ ↦ d) hd p θ hθ hα0 hα1 hmono hh hY_meas hY_indep hY_law hU_meas hU_indep hU_unif
    hYU_indep hSys_indep
  simpa using hres

/-- **Single-pass multi-system statistical validity under independent systems and
effective-threshold allocation.** -/
theorem berf_single_pass_multi_system_indep_effective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (d : Fin s → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) (p : Fin k → Fin s → unitInterval) (θ : Fin s → ℝ) {α : ℝ}
    (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α) (hα1 : α < 1) {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ}
    (hmono : ∀ ℓ, StrictMono (h ℓ)) (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1)
    {Y : Fin k → Fin s → ℕ → Ω → ℤ} {U : Fin k → ℕ → Ω → ℝ}
    (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P)
    (hSys_indep : iIndepFun (fun i ω ↦ (fun n (ℓ : Fin s) ↦ Y i ℓ n ω, fun n ↦ U i n ω)) P) :
    1 - α ≤ berfPCD P d (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaEffective (berfSystemBetaIndep α k) 1 s (fun _ ↦ d))) Y U h :=
  berf_multi_system_valid_indep_effective (w := 1) Nat.zero_lt_one hk hs
    (fun _ ↦ d) hd p θ hθ hα0 hα1 hmono hh hY_meas hY_indep hY_law hU_meas hU_indep hU_unif
    hYU_indep hSys_indep

/-- **Single-pass multi-system statistical validity under CRN and equal-constraint split
allocation.** -/
theorem berf_single_pass_multi_system_crn_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (d : Fin s → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) (p : Fin k → Fin s → unitInterval) (θ : Fin s → ℝ) {α : ℝ}
    (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α) {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ}
    (hmono : ∀ ℓ, StrictMono (h ℓ)) (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1)
    {Y : Fin k → Fin s → ℕ → Ω → ℤ} {U : Fin k → ℕ → Ω → ℝ}
    (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P) :
    1 - α ≤ berfPCD P d (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaSplit (berfSystemBetaCRN α k) s (d ℓ))) Y U h := by
  have hres := berf_multi_system_valid_crn_split (w := 1) Nat.zero_lt_one hk hs
    (fun _ ↦ d) hd p θ hθ hα0 hmono hh hY_meas hY_indep hY_law hU_meas hU_indep hU_unif
    hYU_indep
  simpa using hres

/-- **Single-pass multi-system statistical validity under CRN and effective-threshold
allocation.** -/
theorem berf_single_pass_multi_system_crn_effective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (d : Fin s → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) (p : Fin k → Fin s → unitInterval) (θ : Fin s → ℝ) {α : ℝ}
    (hθ : ∀ ℓ, 1 < θ ℓ) (hα0 : 0 < α) {h : (ℓ : Fin s) → Fin (d ℓ) → ℝ}
    (hmono : ∀ ℓ, StrictMono (h ℓ)) (hh : ∀ ℓ m, 0 < h ℓ m ∧ h ℓ m < 1)
    {Y : Fin k → Fin s → ℕ → Ω → ℤ} {U : Fin k → ℕ → Ω → ℝ}
    (hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n))
    (hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin s) ↦ Y i ℓ n ω) P)
    (hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (p i ℓ)) P)
    (hU_meas : ∀ i n, Measurable (U i n)) (hU_indep : ∀ i, iIndepFun (U i) P)
    (hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin s) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω) P) :
    1 - α ≤ berfPCD P d (fun i ℓ ↦ (p i ℓ : ℝ)) θ
      (fun ℓ ↦ berfBarrierHeight (θ ℓ)
        (berfConstraintBetaEffective (berfSystemBetaCRN α k) 1 s (fun _ ↦ d))) Y U h :=
  berf_multi_system_valid_crn_effective (w := 1) Nat.zero_lt_one hk hs
    (fun _ ↦ d) hd p θ hθ hα0 hmono hh hY_meas hY_indep hY_law hU_meas hU_indep hU_unif
    hYU_indep

end MultiSystemValidity

/-! ### 4. Concrete intended-domain joint non-vacuity models (independent systems & CRN) -/

section ConcreteModels

/-- Canonical uniform probability measure `(volume : Measure ℝ)[|Set.Icc 0 1]` on `ℝ`. -/
noncomputable def stdUnitUniformMeasure : Measure ℝ :=
  (volume : Measure ℝ)[|Set.Icc (0 : ℝ) 1]

instance instIsProbabilityMeasureStdUnitUniform : IsProbabilityMeasure stdUnitUniformMeasure :=
  cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact one_ne_zero)
    (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_ne_top)

/-- Sample space `ℕ × Fin 2 × Bool → ℝ` for the `k = 2` independent-systems model (`false` selects
the shared uniform driving `(Y_{i,0,n}, Y_{i,1,n})`, `true` selects the dummy uniform `U_{i,n}`). -/
noncomputable def berfJointModelIndepMeasure : Measure (ℕ × Fin 2 × Bool → ℝ) :=
  Measure.infinitePi fun _ ↦ stdUnitUniformMeasure

instance instIsProbabilityMeasureBerfJointModelIndep :
    IsProbabilityMeasure berfJointModelIndepMeasure := by
  rw [berfJointModelIndepMeasure]; infer_instance

/-- Sample space `ℕ × Bool → ℝ` for the `k = 2` CRN model (`false` drives all systems' observations
and `true` drives the common dummy uniforms). -/
noncomputable def berfJointModelCRNMeasure : Measure (ℕ × Bool → ℝ) :=
  Measure.infinitePi fun _ ↦ stdUnitUniformMeasure

instance instIsProbabilityMeasureBerfJointModelCRN :
    IsProbabilityMeasure berfJointModelCRNMeasure := by
  rw [berfJointModelCRNMeasure]; infer_instance

/-- `2 × 2` system-constraint probability matrix `p` spanning desirable, acceptable, and
unacceptable regions relative to thresholds `(0.1, 0.7)` and `(0.1, 0.3, 0.7)`. -/
noncomputable def berfModelProbs : Fin 2 → Fin 2 → unitInterval
  | 0, 0 => ⟨1 / 5, by norm_num, by norm_num⟩
  | 0, 1 => ⟨1 / 2, by norm_num, by norm_num⟩
  | 1, 0 => ⟨2 / 5, by norm_num, by norm_num⟩
  | 1, 1 => ⟨4 / 5, by norm_num, by norm_num⟩

/-- Threshold counts `d 0 = 2` and `d 1 = 3` for the concrete 2-system, 2-constraint model. -/
def berfModelCounts : Fin 2 → ℕ
  | 0 => 2
  | 1 => 3

/-- Strictly increasing thresholds in `(0, 1)` for constraints `0` and `1`. -/
noncomputable def berfModelThresholds : (ℓ : Fin 2) → Fin (berfModelCounts ℓ) → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1 / 10
  | ⟨0, _⟩, ⟨1, _⟩ => 7 / 10
  | ⟨1, _⟩, ⟨0, _⟩ => 1 / 10
  | ⟨1, _⟩, ⟨1, _⟩ => 3 / 10
  | ⟨1, _⟩, ⟨2, _⟩ => 7 / 10

private lemma berfModelThresholds_strictMono (ℓ : Fin 2) : StrictMono (berfModelThresholds ℓ) := by
  intro a b hab
  rcases ℓ with ⟨ℓ, hℓ⟩
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  have hab' : a < b := hab
  interval_cases ℓ <;> simp only [berfModelCounts] at ha hb <;> interval_cases a <;>
    interval_cases b <;> first | omega | norm_num [berfModelThresholds]

private lemma berfModelThresholds_mem_Ioo (ℓ : Fin 2) (m : Fin (berfModelCounts ℓ)) :
    0 < berfModelThresholds ℓ m ∧ berfModelThresholds ℓ m < 1 := by
  rcases ℓ with ⟨ℓ, hℓ⟩; rcases m with ⟨m, hm⟩
  interval_cases ℓ <;> simp only [berfModelCounts] at hm <;> interval_cases m <;>
    norm_num [berfModelThresholds]

private lemma isUniform_infinitePi_coord {ι : Type*} (j : ι) :
    MeasureTheory.pdf.IsUniform (fun ω : ι → ℝ ↦ ω j) (Set.Icc (0 : ℝ) 1)
      (Measure.infinitePi fun _ ↦ stdUnitUniformMeasure) :=
  ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

private lemma not_indepFun_dummyBernoulli_shared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → ℝ} (hV : Measurable V) (hV_unif : MeasureTheory.pdf.IsUniform V (Set.Icc (0 : ℝ) 1) P)
    {p₁ p₂ : unitInterval} (hp₁ : 0 < (p₁ : ℝ)) (hp₁₂ : (p₁ : ℝ) ≤ (p₂ : ℝ))
    (hp₂ : (p₂ : ℝ) < 1) :
    ¬ IndepFun (dummyBernoulli V (p₁ : ℝ)) (dummyBernoulli V (p₂ : ℝ)) P := by
  intro hind
  have hlaw₁ := hasLaw_dummyBernoulli hV_unif p₁
  have hlaw₂ := hasLaw_dummyBernoulli hV_unif p₂
  have h11 : P (dummyBernoulli V (p₁ : ℝ) ⁻¹' {1} ∩ dummyBernoulli V (p₂ : ℝ) ⁻¹' {1}) =
      P (dummyBernoulli V (p₁ : ℝ) ⁻¹' {1}) * P (dummyBernoulli V (p₂ : ℝ) ⁻¹' {1}) :=
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) {1} {1} (measurableSet_singleton _)
      (measurableSet_singleton _)
  have hinter_eq : dummyBernoulli V (p₁ : ℝ) ⁻¹' {1} ∩ dummyBernoulli V (p₂ : ℝ) ⁻¹' {1} =
      dummyBernoulli V (p₁ : ℝ) ⁻¹' {1} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
    have hle := dummyBernoulli_mono_threshold V hp₁₂ ω
    have hle1 := dummyBernoulli_le_one V (p₂ : ℝ) ω
    omega
  have hP1 : P (dummyBernoulli V (p₁ : ℝ) ⁻¹' {1}) = ENNReal.ofReal (p₁ : ℝ) := by
    rw [← Measure.map_apply (measurable_dummyBernoulli hV _) (measurableSet_singleton _),
      hlaw₁.map_eq, bernoulliMeasure_apply_of_mem_of_notMem p₁ (measurableSet_singleton _) rfl
        (by simp), ← ENNReal.ofReal_coe_nnreal]; rfl
  have hP2 : P (dummyBernoulli V (p₂ : ℝ) ⁻¹' {1}) = ENNReal.ofReal (p₂ : ℝ) := by
    rw [← Measure.map_apply (measurable_dummyBernoulli hV _) (measurableSet_singleton _),
      hlaw₂.map_eq, bernoulliMeasure_apply_of_mem_of_notMem p₂ (measurableSet_singleton _) rfl
        (by simp), ← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hinter_eq, hP1, hP2, ← ENNReal.ofReal_mul p₁.2.1] at h11
  have hreal := congrArg ENNReal.toReal h11
  rw [ENNReal.toReal_ofReal p₁.2.1, ENNReal.toReal_ofReal (mul_nonneg p₁.2.1 p₂.2.1)] at hreal
  nlinarith

private lemma iIndepFun_infinitePi_curry {ι κ X : Type*} [MeasurableSpace X]
    (μ : ι → κ → Measure X) [∀ i j, IsProbabilityMeasure (μ i j)] :
    iIndepFun (fun (i : ι) (ω : ι × κ → X) (j : κ) ↦ ω (i, j))
      (Measure.infinitePi fun p : ι × κ ↦ μ p.1 p.2) := by
  have hlaw : HasLaw (fun (ω : ι × κ → X) (i : ι) (j : κ) ↦ ω (i, j))
      (Measure.infinitePi fun i : ι ↦ Measure.infinitePi fun j : κ ↦ μ i j)
      (Measure.infinitePi fun p : ι × κ ↦ μ p.1 p.2) :=
    ⟨(MeasurableEquiv.curry ι κ X).measurable.aemeasurable, Measure.infinitePi_map_curry μ⟩
  exact (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply (i, j))).mpr (by
      rw [hlaw.map_eq]
      refine congrArg Measure.infinitePi (funext fun i ↦ ?_)
      have hm := (Measure.infinitePi_map_eval (fun i : ι ↦ Measure.infinitePi fun j : κ ↦ μ i j)
        i).symm
      change (Measure.infinitePi fun j ↦ μ i j) =
        Measure.map (fun f : ι → κ → X ↦ f i)
          (Measure.infinitePi fun i ↦ Measure.infinitePi fun j ↦ μ i j) at hm
      rw [← hlaw.map_eq, Measure.map_map (measurable_pi_apply i)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j))]
        at hm
      exact hm)

/-- **Independent-systems joint non-vacuity witness.** Explicitly instantiates
`berf_single_pass_multi_system_indep_split` and `berf_single_pass_multi_system_indep_effective` on
`berfJointModelIndepMeasure` with `k = 2`, `s = 2`, `θ = 3 / 2`, `α = 1 / 20`, and shared uniform
noise per system driving correlated constraints. -/
theorem berfJointModel_indep_valid :
    let Y : Fin 2 → Fin 2 → ℕ → (ℕ × Fin 2 × Bool → ℝ) → ℤ :=
      fun i ℓ n ω ↦ dummyBernoulli (fun w ↦ w (n, i, false)) (berfModelProbs i ℓ : ℝ) ω
    let U : Fin 2 → ℕ → (ℕ × Fin 2 × Bool → ℝ) → ℝ := fun i n ω ↦ ω (n, i, true)
    let θ : Fin 2 → ℝ := fun _ ↦ 3 / 2
    let α : ℝ := 1 / 20
    (1 - α ≤ berfPCD berfJointModelIndepMeasure berfModelCounts
        (fun i ℓ ↦ (berfModelProbs i ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ)
          (berfConstraintBetaSplit (berfSystemBetaIndep α 2) 2 (berfModelCounts ℓ)))
        Y U berfModelThresholds) ∧
      (1 - α ≤ berfPCD berfJointModelIndepMeasure berfModelCounts
        (fun i ℓ ↦ (berfModelProbs i ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ)
          (berfConstraintBetaEffective (berfSystemBetaIndep α 2) 1 2 (fun _ ↦ berfModelCounts)))
        Y U berfModelThresholds) := by
  intro Y U θ α
  have hpi := iIndepFun_infinitePi (P := fun _ : ℕ × Fin 2 × Bool ↦ stdUnitUniformMeasure)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n) := fun i ℓ n ↦
    measurable_dummyBernoulli (measurable_pi_apply (n, i, false)) _
  have hU_meas : ∀ i n, Measurable (U i n) := fun i n ↦ measurable_pi_apply (n, i, true)
  have hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin 2) ↦ Y i ℓ n ω)
      berfJointModelIndepMeasure := fun i ↦ by
    convert (hpi.precomp (g := fun n : ℕ ↦ (n, i, false))
      fun _ _ hab ↦ (Prod.mk.inj hab).1).comp
      (fun _ v ℓ ↦ dummyBernoulli id (berfModelProbs i ℓ : ℝ) v)
      fun _ ↦ measurable_pi_iff.mpr fun ℓ ↦ measurable_dummyBernoulli measurable_id _
      using 2 with n
    · ext ω ℓ; simp [Y, dummyBernoulli_def]; rfl
    · rfl
  have hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (berfModelProbs i ℓ))
      berfJointModelIndepMeasure := fun i ℓ n ↦
    hasLaw_dummyBernoulli (isUniform_infinitePi_coord (n, i, false)) (berfModelProbs i ℓ)
  have hU_indep : ∀ i, iIndepFun (U i) berfJointModelIndepMeasure := fun i ↦
    hpi.precomp fun a b hab ↦ by simpa using congrArg Prod.fst hab
  have hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1)
      berfJointModelIndepMeasure := fun i n ↦ isUniform_infinitePi_coord (n, i, true)
  have hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin 2) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω)
      berfJointModelIndepMeasure := fun i ↦ by
    let S : Set (ℕ × Fin 2 × Bool) := {p | p.2 = (i, false)}
    let T : Set (ℕ × Fin 2 × Bool) := {p | p.2 = (i, true)}
    have hST : Disjoint S T := Set.disjoint_left.mpr fun p hpS hpT ↦ by
      simp only [S, T, Set.mem_ofPred_eq] at hpS hpT
      rw [hpS] at hpT; simp at hpT
    convert (hpi.indepFun_set S T hST fun _ ↦ measurable_pi_apply _).comp
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun ℓ ↦
        measurable_dummyBernoulli (measurable_pi_apply ⟨(n, i, false), rfl⟩)
          (berfModelProbs i ℓ : ℝ))
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply ⟨(n, i, true), rfl⟩)
      using 1
    · ext ω n ℓ; simp [Y, dummyBernoulli_def]; rfl
    · rfl
    · rfl
  have hSys_indep : iIndepFun (fun i ω ↦ (fun n (ℓ : Fin 2) ↦ Y i ℓ n ω, fun n ↦ U i n ω))
      berfJointModelIndepMeasure := by
    let e : Fin 2 × (ℕ × Bool) ≃ ℕ × Fin 2 × Bool :=
      { toFun := fun p ↦ (p.2.1, p.1, p.2.2)
        invFun := fun q ↦ (q.2.1, q.1, q.2.2)
        left_inv := fun ⟨i, n, b⟩ ↦ rfl
        right_inv := fun ⟨n, i, b⟩ ↦ rfl }
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
        (Measure.infinitePi fun _ : Fin 2 × (ℕ × Bool) ↦ stdUnitUniformMeasure)
        berfJointModelIndepMeasure :=
      ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).measurable,
        Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin 2 × Bool ↦ stdUnitUniformMeasure) e⟩
    have hcurry : iIndepFun (fun (i : Fin 2) (ω : ℕ × Fin 2 × Bool → ℝ) (p : ℕ × Bool) ↦
        ω (p.1, i, p.2)) berfJointModelIndepMeasure := by
      have hcur0 := iIndepFun_infinitePi_curry (ι := Fin 2) (κ := ℕ × Bool) (X := ℝ)
        (fun _ _ ↦ stdUnitUniformMeasure)
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map
          (fun i ↦ measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1, i, p.2)),
        ← hmp.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
      have heq : ((fun (ω : ℕ × Fin 2 × Bool → ℝ) (i : Fin 2) (p : ℕ × Bool) ↦ ω (p.1, i, p.2)) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)) =
          fun (ω : Fin 2 × (ℕ × Bool) → ℝ) (i : Fin 2) (p : ℕ × Bool) ↦ ω (i, p) := by
        ext ω i p; rfl
      rw [heq, (iIndepFun_iff_map_fun_eq_infinitePi_map
        (fun i ↦ measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (i, p))).mp hcur0]
      refine congrArg Measure.infinitePi (funext fun i ↦ ?_)
      symm
      rw [Measure.map_map
        (measurable_pi_iff.mpr fun p : ℕ × Bool ↦ measurable_pi_apply (p.1, i, p.2))
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).measurable]
      rfl
    convert hcurry.comp (fun i (v : ℕ × Bool → ℝ) ↦
        (fun n ℓ ↦ dummyBernoulli (fun w : ℕ × Bool → ℝ ↦ w (n, false))
          (berfModelProbs i ℓ : ℝ) v,
         fun n ↦ v (n, true)))
      fun i ↦ (measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun ℓ ↦
        measurable_dummyBernoulli (measurable_pi_apply (n, false))
          (berfModelProbs i ℓ : ℝ)).prodMk
        (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n, true))
      using 2 with i
    funext ω
    exact Prod.ext (funext fun n ↦ funext fun ℓ ↦ by simp [Y, dummyBernoulli_def]; rfl) rfl
  exact ⟨berf_single_pass_multi_system_indep_split Nat.zero_lt_two Nat.zero_lt_two berfModelCounts
      (fun ℓ ↦ by fin_cases ℓ <;> norm_num [berfModelCounts]) berfModelProbs θ
      (fun _ ↦ by norm_num [θ]) (by norm_num [α]) (by norm_num [α])
      berfModelThresholds_strictMono berfModelThresholds_mem_Ioo
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep hSys_indep,
    berf_single_pass_multi_system_indep_effective Nat.zero_lt_two Nat.zero_lt_two berfModelCounts
      (fun ℓ ↦ by fin_cases ℓ <;> norm_num [berfModelCounts]) berfModelProbs θ
      (fun _ ↦ by norm_num [θ]) (by norm_num [α]) (by norm_num [α])
      berfModelThresholds_strictMono berfModelThresholds_mem_Ioo
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep hSys_indep⟩

/-- **Strict cross-constraint correlation witness** in `berfJointModel_indep_valid`: within system
`0`, the constraint-`0` and constraint-`1` observations at replication `0` are not independent. -/
theorem berfJointModel_cross_constraint_correlated :
    ¬ IndepFun
      (fun ω : ℕ × Fin 2 × Bool → ℝ ↦
        dummyBernoulli (fun w ↦ w (0, 0, false)) (berfModelProbs 0 0 : ℝ) ω)
      (fun ω : ℕ × Fin 2 × Bool → ℝ ↦
        dummyBernoulli (fun w ↦ w (0, 0, false)) (berfModelProbs 0 1 : ℝ) ω)
      berfJointModelIndepMeasure :=
  not_indepFun_dummyBernoulli_shared (measurable_pi_apply (0, 0, false))
    (isUniform_infinitePi_coord (0, 0, false)) (by norm_num [berfModelProbs])
    (by norm_num [berfModelProbs]) (by norm_num [berfModelProbs])

/-- **Common-random-numbers (CRN) joint non-vacuity witness.** Explicitly instantiates
`berf_single_pass_multi_system_crn_split` and `berf_single_pass_multi_system_crn_effective` on
`berfJointModelCRNMeasure`, where both systems share the same underlying observation and dummy
uniform streams. -/
theorem berfJointModel_crn_valid :
    let Y : Fin 2 → Fin 2 → ℕ → (ℕ × Bool → ℝ) → ℤ :=
      fun i ℓ n ω ↦ dummyBernoulli (fun w ↦ w (n, false)) (berfModelProbs i ℓ : ℝ) ω
    let U : Fin 2 → ℕ → (ℕ × Bool → ℝ) → ℝ := fun _ n ω ↦ ω (n, true)
    let θ : Fin 2 → ℝ := fun _ ↦ 3 / 2
    let α : ℝ := 1 / 20
    (1 - α ≤ berfPCD berfJointModelCRNMeasure berfModelCounts
        (fun i ℓ ↦ (berfModelProbs i ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ)
          (berfConstraintBetaSplit (berfSystemBetaCRN α 2) 2 (berfModelCounts ℓ)))
        Y U berfModelThresholds) ∧
      (1 - α ≤ berfPCD berfJointModelCRNMeasure berfModelCounts
        (fun i ℓ ↦ (berfModelProbs i ℓ : ℝ)) θ
        (fun ℓ ↦ berfBarrierHeight (θ ℓ)
          (berfConstraintBetaEffective (berfSystemBetaCRN α 2) 1 2 (fun _ ↦ berfModelCounts)))
        Y U berfModelThresholds) := by
  intro Y U θ α
  have hpi := iIndepFun_infinitePi (P := fun _ : ℕ × Bool ↦ stdUnitUniformMeasure)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hY_meas : ∀ i ℓ n, Measurable (Y i ℓ n) := fun i ℓ n ↦
    measurable_dummyBernoulli (measurable_pi_apply (n, false)) _
  have hU_meas : ∀ i n, Measurable (U i n) := fun _ n ↦ measurable_pi_apply (n, true)
  have hY_indep : ∀ i, iIndepFun (fun n ω (ℓ : Fin 2) ↦ Y i ℓ n ω)
      berfJointModelCRNMeasure := fun i ↦ by
    convert (hpi.precomp (g := fun n : ℕ ↦ (n, false))
      fun _ _ hab ↦ (Prod.mk.inj hab).1).comp
      (fun _ v ℓ ↦ dummyBernoulli id (berfModelProbs i ℓ : ℝ) v)
      fun _ ↦ measurable_pi_iff.mpr fun ℓ ↦ measurable_dummyBernoulli measurable_id _
      using 2 with n <;> first | rfl | (ext ω ℓ; simp [Y, dummyBernoulli_def]; rfl)
  have hY_law : ∀ i ℓ n, HasLaw (Y i ℓ n) (bernoulliMeasure 1 0 (berfModelProbs i ℓ))
      berfJointModelCRNMeasure := fun i ℓ n ↦
    hasLaw_dummyBernoulli (isUniform_infinitePi_coord (n, false)) (berfModelProbs i ℓ)
  have hU_indep : ∀ i, iIndepFun (U i) berfJointModelCRNMeasure := fun _ ↦
    hpi.precomp fun a b hab ↦ by simpa using congrArg Prod.fst hab
  have hU_unif : ∀ i n, MeasureTheory.pdf.IsUniform (U i n) (Set.Icc (0 : ℝ) 1)
      berfJointModelCRNMeasure := fun _ n ↦ isUniform_infinitePi_coord (n, true)
  have hYU_indep : ∀ i, IndepFun (fun ω n (ℓ : Fin 2) ↦ Y i ℓ n ω) (fun ω n ↦ U i n ω)
      berfJointModelCRNMeasure := fun i ↦ by
    let S : Set (ℕ × Bool) := {p | p.2 = false}
    let T : Set (ℕ × Bool) := {p | p.2 = true}
    have hST : Disjoint S T := Set.disjoint_left.mpr fun p hpS hpT ↦ by
      simp only [S, T, Set.mem_ofPred_eq] at hpS hpT
      rw [hpS] at hpT; simp at hpT
    convert (hpi.indepFun_set S T hST fun _ ↦ measurable_pi_apply _).comp
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun ℓ ↦
        measurable_dummyBernoulli (measurable_pi_apply ⟨(n, false), rfl⟩)
          (berfModelProbs i ℓ : ℝ))
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply ⟨(n, true), rfl⟩)
      using 1 <;> first | rfl | (ext ω n ℓ; simp [Y, dummyBernoulli_def]; rfl)
  exact ⟨berf_single_pass_multi_system_crn_split Nat.zero_lt_two Nat.zero_lt_two berfModelCounts
      (fun ℓ ↦ by fin_cases ℓ <;> norm_num [berfModelCounts]) berfModelProbs θ
      (fun _ ↦ by norm_num [θ]) (by norm_num [α])
      berfModelThresholds_strictMono berfModelThresholds_mem_Ioo
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep,
    berf_single_pass_multi_system_crn_effective Nat.zero_lt_two Nat.zero_lt_two berfModelCounts
      (fun ℓ ↦ by fin_cases ℓ <;> norm_num [berfModelCounts]) berfModelProbs θ
      (fun _ ↦ by norm_num [θ]) (by norm_num [α])
      berfModelThresholds_strictMono berfModelThresholds_mem_Ioo
      hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep⟩

/-- **Strict cross-system CRN correlation witness** in `berfJointModel_crn_valid`: systems `0` and
`1` share CRN noise, so their constraint-`0` observations at replication `0` are dependent. -/
theorem berfJointModel_crn_cross_system_correlated :
    ¬ IndepFun
      (fun ω : ℕ × Bool → ℝ ↦
        dummyBernoulli (fun w ↦ w (0, false)) (berfModelProbs 0 0 : ℝ) ω)
      (fun ω : ℕ × Bool → ℝ ↦
        dummyBernoulli (fun w ↦ w (0, false)) (berfModelProbs 1 0 : ℝ) ω)
      berfJointModelCRNMeasure :=
  not_indepFun_dummyBernoulli_shared (measurable_pi_apply (0, false))
    (isUniform_infinitePi_coord (0, false)) (by norm_num [berfModelProbs])
    (by norm_num [berfModelProbs]) (by norm_num [berfModelProbs])

end ConcreteModels

end Papers.arxiv_2605_27237

end
