module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, "Feasibility Determination for Subjective Probability Constraints",
arXiv:2605.27237 (v2), https://arxiv.org/abs/2605.27237. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_27237.Procedures

/-!
# Multi-Pass Heuristic Decision Events, Measurability, and Sequential State

This module defines the stagewise continuation decision functions (`berfPassBStepDecision`,
`berfPassBAlgStepDecision`, `berfPassNStepDecision`, `berfPassBNStepDecision`,
`berfPassStepDecision`) and later-pass feasible/infeasible decision events
(`berfPassDeclaredFeasible`, `berfPassDeclaredInfeasible`) for Algorithms 2–4, proves their
stopped-stage characterizations (both at `r = r₀` and `r > r₀`), disjointness, finite-exit
partitions, and measurability, and formalizes the sequential pass-by-pass execution state
(`mpbPassSystemStoppingTime`, `mpbPassDeclaredFeasible`, `mpbPassDeclaredInfeasible`) across
`w ≥ 1` passes for `\mathcal{MPB}_B`, `\mathcal{MPB}_N`, and `\mathcal{MPB}_{BN}`.

## Main declarations

* `berfPassStepDecision`, `berfPassStoppingTime`, `berfPassDeclaredFeasible`,
  `berfPassDeclaredInfeasible`: mode-indexed stagewise decision functions, stopping times,
  and feasible/infeasible decision events for later-pass heuristics.
* `berfPassStepDecision_isSome_iff`, `disjoint_berfPassDeclaredFeasible_infeasible`,
  `berfPassDeclaredFeasible_union_infeasible`, `mem_berfPassDeclaredFeasible_iff_stopped`,
  `mem_berfPassDeclaredInfeasible_iff_stopped`: general stopped decision-event properties.
* `mem_berfPassBDeclaredFeasible_of_eq_r₀`, `mem_berfPassBDeclaredFeasible_of_gt`,
  `mem_berfPassBAlgDeclaredFeasible_and_infeasible_of_gt`,
  `not_berfPassN_both_bounds_at_stoppingTime`,
  `mem_berfPassNDeclaredFeasible_and_infeasible_of_gt`: initial and continuation-stage
  decision-event characterizations for Algorithms 2–4.
* `measurable_berfRunningLB`, `measurable_berfRunningUB`, `measurableSet_berfPassStepDecision_eq`,
  `measurable_berfPassStoppingTime`, `measurableSet_berfPassDeclaredFeasible`,
  `measurableSet_berfPassDeclaredInfeasible`: measurability of running envelopes and later-pass
  decisions.
* `mpbPassSystemStoppingTime`, `mpbPassDeclaredFeasible`, `mpbPassDeclaredInfeasible`,
  `disjoint_mpbPassDeclaredFeasible_infeasible`, `measurable_mpbPassSystemStoppingTime`,
  `measurableSet_mpbPassDeclaredFeasible`, `measurableSet_mpbPassDeclaredInfeasible`: sequential
  multi-pass stopping times and pass-`u` decision events (`u = 0` matching `\mathcal{BRF}^{(1)}`,
  `u ≥ 1` starting from the previous pass's system stopping count `r₀`).
-/

public section

namespace Papers.arxiv_2605_27237

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Later-pass decision functions and decision-event characterizations -/

section PassDecisionEvents

/-- Stage-`r` feasibility decision (`some true` = feasible, `some false` = infeasible, `none` =
continue) for `\mathcal{BRF}_B^{(w)}` starting from `r₀` under running-envelope continuation. -/
noncomputable def berfPassBStepDecision {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω) : Option Bool := by
  classical
  exact if r = r₀ then
    berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
      (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)
  else if berfRunningUB Y H r ω ≤ berfDummyMean U h r ω then some true
  else if berfDummyMean U h r ω ≤ berfRunningLB Y H r ω then some false
  else none

/-- Stage-`r` feasibility decision for `\mathcal{BRF}_B^{(w)}` under Algorithm 2's instantaneous
sample-mean continuation branch at `r > r₀`. -/
noncomputable def berfPassBAlgStepDecision {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω) : Option Bool := by
  classical
  exact if r = r₀ then
    berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
      (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)
  else if berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω then some true
  else if berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ) then some false
  else none

/-- Stage-`r` feasibility decision for `\mathcal{BRF}_N^{(w)}` (Algorithm 3) starting from `r₀`. -/
noncomputable def berfPassNStepDecision {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (h : ℝ) (r : ℕ)
    (ω : Ω) : Option Bool := by
  classical
  exact if r = r₀ then
    berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
      (berfLastUpdate Y H r₀ ω) h
  else if berfRunningUB Y H r ω ≤ h then some true
  else if h ≤ berfRunningLB Y H r ω then some false
  else none

/-- Stage-`r` feasibility decision for `\mathcal{BRF}_{BN}^{(w)}` (Algorithm 4), trying
`\mathcal{BRF}_N^{(w)}` first and `\mathcal{BRF}_B^{(w)}` second at every stage `r ≥ r₀`. -/
noncomputable def berfPassBNStepDecision {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω) : Option Bool :=
  (berfPassNStepDecision H r₀ Y h r ω).or (berfPassBStepDecision H r₀ Y U h r ω)

/-- Mode-indexed stage-`r` feasibility decision for later-pass heuristics. -/
noncomputable def berfPassStepDecision {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) : Option Bool :=
  match mode with
  | .passB => berfPassBStepDecision H r₀ Y U h r ω
  | .passBAlg => berfPassBAlgStepDecision H r₀ Y U h r ω
  | .passN => berfPassNStepDecision H r₀ Y h r ω
  | .passBN => berfPassBNStepDecision H r₀ Y U h r ω

/-- Mode-indexed per-threshold stopping time for later-pass heuristics from `r₀`. -/
noncomputable def berfPassStoppingTime {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) : WithTop ℕ :=
  match mode with
  | .passB => berfPassBStoppingTime H r₀ Y U h ω
  | .passBAlg => berfPassBAlgStoppingTime H r₀ Y U h ω
  | .passN => berfPassNStoppingTime H r₀ Y h ω
  | .passBN => berfPassBNStoppingTime H r₀ Y U h ω

/-- Later-pass feasible decision event (`Z = 1` at the stopping time `r ≥ r₀`) under `mode`. -/
noncomputable def berfPassDeclaredFeasible {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω :=
  {ω | ∃ r : ℕ, berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ) ∧
    berfPassStepDecision mode H r₀ Y U h r ω = some true}

/-- Later-pass infeasible decision event (`Z = 0` at the stopping time `r ≥ r₀`) under `mode`. -/
noncomputable def berfPassDeclaredInfeasible {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω :=
  {ω | ∃ r : ℕ, berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ) ∧
    berfPassStepDecision mode H r₀ Y U h r ω = some false}

/-- Feasible decision event for `\mathcal{BRF}_B^{(w)}` starting from `r₀`. -/
noncomputable abbrev berfPassBDeclaredFeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω := berfPassDeclaredFeasible .passB H r₀ Y U h

/-- Infeasible decision event for `\mathcal{BRF}_B^{(w)}` starting from `r₀`. -/
noncomputable abbrev berfPassBDeclaredInfeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω := berfPassDeclaredInfeasible .passB H r₀ Y U h

/-- Feasible decision event for instantaneous-continuation `\mathcal{BRF}_B^{(w)}` from `r₀`. -/
noncomputable abbrev berfPassBAlgDeclaredFeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω := berfPassDeclaredFeasible .passBAlg H r₀ Y U h

/-- Infeasible decision event for instantaneous-continuation `\mathcal{BRF}_B^{(w)}` from `r₀`.
-/
noncomputable abbrev berfPassBAlgDeclaredInfeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω := berfPassDeclaredInfeasible .passBAlg H r₀ Y U h

/-- Feasible decision event for `\mathcal{BRF}_N^{(w)}` starting from `r₀`. -/
noncomputable abbrev berfPassNDeclaredFeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (h : ℝ) : Set Ω := berfPassDeclaredFeasible .passN H r₀ Y (fun _ _ ↦ 0) h

/-- Infeasible decision event for `\mathcal{BRF}_N^{(w)}` starting from `r₀`. -/
noncomputable abbrev berfPassNDeclaredInfeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (h : ℝ) : Set Ω := berfPassDeclaredInfeasible .passN H r₀ Y (fun _ _ ↦ 0) h

/-- Feasible decision event for `\mathcal{BRF}_{BN}^{(w)}` starting from `r₀`. -/
noncomputable abbrev berfPassBNDeclaredFeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω := berfPassDeclaredFeasible .passBN H r₀ Y U h

/-- Infeasible decision event for `\mathcal{BRF}_{BN}^{(w)}` starting from `r₀`. -/
noncomputable abbrev berfPassBNDeclaredInfeasible {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) : Set Ω := berfPassDeclaredInfeasible .passBN H r₀ Y U h

/-- Mode-indexed system-level Pass-`w` stopping time starting from observation count `r₀`. -/
noncomputable def mpbSystemPassStoppingTimeByMode {Ω : Type*} {s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin s → ℕ) (H : Fin s → ℕ) (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ)
    (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (ω : Ω) : WithTop ℕ :=
  match mode with
  | .passB => mpbSystemPassBStoppingTime d H r₀ thresholds Y U ω
  | .passBAlg => mpbSystemPassBAlgStoppingTime d H r₀ thresholds Y U ω
  | .passN => mpbSystemPassNStoppingTime d H r₀ thresholds Y ω
  | .passBN => mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω

/-- Unfolding equation for `berfPassBStepDecision`. -/
theorem berfPassBStepDecision_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω)
    [Decidable (berfRunningUB Y H r ω ≤ berfDummyMean U h r ω)]
    [Decidable (berfDummyMean U h r ω ≤ berfRunningLB Y H r ω)] :
    berfPassBStepDecision H r₀ Y U h r ω =
      if r = r₀ then
        berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
          (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)
      else if berfRunningUB Y H r ω ≤ berfDummyMean U h r ω then some true
      else if berfDummyMean U h r ω ≤ berfRunningLB Y H r ω then some false
      else none := by
  classical dsimp only [berfPassBStepDecision]; split_ifs <;> rfl

/-- Unfolding equation for `berfPassBAlgStepDecision`. -/
theorem berfPassBAlgStepDecision_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω)
    [Decidable (berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω)]
    [Decidable (berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ))] :
    berfPassBAlgStepDecision H r₀ Y U h r ω =
      if r = r₀ then
        berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
          (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω)
      else if berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω then some true
      else if berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ) then some false
      else none := by
  classical dsimp only [berfPassBAlgStepDecision]; split_ifs <;> rfl

/-- Unfolding equation for `berfPassNStepDecision`. -/
theorem berfPassNStepDecision_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (h : ℝ) (r : ℕ)
    (ω : Ω) [Decidable (berfRunningUB Y H r ω ≤ h)] [Decidable (h ≤ berfRunningLB Y H r ω)] :
    berfPassNStepDecision H r₀ Y h r ω =
      if r = r₀ then
        berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
          (berfLastUpdate Y H r₀ ω) h
      else if berfRunningUB Y H r ω ≤ h then some true
      else if h ≤ berfRunningLB Y H r ω then some false
      else none := by
  classical dsimp only [berfPassNStepDecision]; split_ifs <;> rfl

/-- Unfolding equation for `berfPassBNStepDecision`. -/
theorem berfPassBNStepDecision_def {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω) :
    berfPassBNStepDecision H r₀ Y U h r ω =
      (berfPassNStepDecision H r₀ Y h r ω).or (berfPassBStepDecision H r₀ Y U h r ω) := by rfl

/-- Unfolding equation for `berfPassStepDecision`. -/
theorem berfPassStepDecision_def {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    berfPassStepDecision mode H r₀ Y U h r ω =
      match mode with
      | .passB => berfPassBStepDecision H r₀ Y U h r ω
      | .passBAlg => berfPassBAlgStepDecision H r₀ Y U h r ω
      | .passN => berfPassNStepDecision H r₀ Y h r ω
      | .passBN => berfPassBNStepDecision H r₀ Y U h r ω := by rfl

/-- Unfolding equation for `berfPassStoppingTime`. -/
theorem berfPassStoppingTime_def {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (ω : Ω) :
    berfPassStoppingTime mode H r₀ Y U h ω =
      match mode with
      | .passB => berfPassBStoppingTime H r₀ Y U h ω
      | .passBAlg => berfPassBAlgStoppingTime H r₀ Y U h ω
      | .passN => berfPassNStoppingTime H r₀ Y h ω
      | .passBN => berfPassBNStoppingTime H r₀ Y U h ω := by rfl

/-- Unfolding equation for `berfPassDeclaredFeasible`. -/
theorem berfPassDeclaredFeasible_def {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    berfPassDeclaredFeasible mode H r₀ Y U h =
      {ω | ∃ r : ℕ, berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ) ∧
        berfPassStepDecision mode H r₀ Y U h r ω = some true} := by rfl

/-- Unfolding equation for `berfPassDeclaredInfeasible`. -/
theorem berfPassDeclaredInfeasible_def {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    berfPassDeclaredInfeasible mode H r₀ Y U h =
      {ω | ∃ r : ℕ, berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ) ∧
        berfPassStepDecision mode H r₀ Y U h r ω = some false} := by rfl

/-- Unfolding equation for `mpbSystemPassStoppingTimeByMode`. -/
theorem mpbSystemPassStoppingTimeByMode_def {Ω : Type*} {s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin s → ℕ) (H : Fin s → ℕ) (r₀ : ℕ) (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ)
    (Y : Fin s → ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (ω : Ω) :
    mpbSystemPassStoppingTimeByMode mode d H r₀ thresholds Y U ω =
      match mode with
      | .passB => mpbSystemPassBStoppingTime d H r₀ thresholds Y U ω
      | .passBAlg => mpbSystemPassBAlgStoppingTime d H r₀ thresholds Y U ω
      | .passN => mpbSystemPassNStoppingTime d H r₀ thresholds Y ω
      | .passBN => mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω := by rfl

private lemma berfPassBStepDecision_isSome_iff {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    (berfPassBStepDecision H r₀ Y U h r ω).isSome = true ↔
      berfPassBStepPred H r₀ Y U h r ω := by
  classical
  dsimp only [berfPassBStepDecision]
  rw [berfPassBStepPred_def]
  split_ifs <;> simp_all

private lemma berfPassBAlgStepDecision_isSome_iff {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    (berfPassBAlgStepDecision H r₀ Y U h r ω).isSome = true ↔
      berfPassBAlgStepPred H r₀ Y U h r ω := by
  classical
  dsimp only [berfPassBAlgStepDecision]
  rw [berfPassBAlgStepPred_def]
  split_ifs <;> simp_all

private lemma berfPassNStepDecision_isSome_iff {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (h : ℝ) (r : ℕ) (ω : Ω) :
    (berfPassNStepDecision H r₀ Y h r ω).isSome = true ↔
      berfPassNStepPred H r₀ Y h r ω := by
  classical
  dsimp only [berfPassNStepDecision]
  rw [berfPassNStepPred_def]
  split_ifs <;> simp_all

private lemma berfPassBNStepPred_iff {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ)
    (h : ℝ) (r : ℕ) (ω : Ω) :
    berfPassBNStepPred H r₀ Y U h r ω ↔
      berfPassNStepPred H r₀ Y h r ω ∨ berfPassBStepPred H r₀ Y U h r ω := by
  rw [berfPassBNStepPred_def, berfPassNStepPred_def, berfPassBStepPred_def]
  split_ifs
  · cases berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) h <;>
      cases berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω) <;> simp
  · tauto

private lemma berfPassBNStepDecision_isSome_iff {Ω : Type*} (H r₀ : ℕ) (Y : ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    (berfPassBNStepDecision H r₀ Y U h r ω).isSome = true ↔
      berfPassBNStepPred H r₀ Y U h r ω := by
  rw [berfPassBNStepDecision, berfPassBNStepPred_iff, Option.isSome_or, Bool.or_eq_true,
    berfPassNStepDecision_isSome_iff, berfPassBStepDecision_isSome_iff]

/-- Equivalence `(berfPassStepDecision mode ... r ω).isSome = true` with the corresponding
stage-`r` termination predicate. -/
theorem berfPassStepDecision_isSome_iff {Ω : Type*} (mode : MPBHeuristicMode) (H r₀ : ℕ)
    (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) (r : ℕ) (ω : Ω) :
    (berfPassStepDecision mode H r₀ Y U h r ω).isSome = true ↔
      match mode with
      | .passB => berfPassBStepPred H r₀ Y U h r ω
      | .passBAlg => berfPassBAlgStepPred H r₀ Y U h r ω
      | .passN => berfPassNStepPred H r₀ Y h r ω
      | .passBN => berfPassBNStepPred H r₀ Y U h r ω := by
  cases mode
  · exact berfPassBStepDecision_isSome_iff H r₀ Y U h r ω
  · exact berfPassBAlgStepDecision_isSome_iff H r₀ Y U h r ω
  · exact berfPassNStepDecision_isSome_iff H r₀ Y h r ω
  · exact berfPassBNStepDecision_isSome_iff H r₀ Y U h r ω

/-- The later-pass feasible and infeasible decision events are disjoint for every mode. -/
theorem disjoint_berfPassDeclaredFeasible_infeasible {Ω : Type*} (mode : MPBHeuristicMode)
    (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    Disjoint (berfPassDeclaredFeasible mode H r₀ Y U h)
      (berfPassDeclaredInfeasible mode H r₀ Y U h) := by
  refine Set.disjoint_left.mpr fun ω ⟨r₁, h₁, hd₁⟩ ⟨r₂, h₂, hd₂⟩ ↦ ?_
  have hr : r₁ = r₂ := WithTop.coe_injective (h₁.symm.trans h₂)
  rw [hr, hd₂] at hd₁
  cases hd₁

/-- Finite termination `{ω | berfPassStoppingTime mode H r₀ Y U h ω ≠ ⊤}` partitions into
`berfPassDeclaredFeasible ∪ berfPassDeclaredInfeasible`. -/
theorem berfPassDeclaredFeasible_union_infeasible {Ω : Type*} (mode : MPBHeuristicMode)
    (H r₀ : ℕ) (Y : ℕ → Ω → ℤ) (U : ℕ → Ω → ℝ) (h : ℝ) :
    berfPassDeclaredFeasible mode H r₀ Y U h ∪
        berfPassDeclaredInfeasible mode H r₀ Y U h =
      {ω | berfPassStoppingTime mode H r₀ Y U h ω ≠ ⊤} := by
  ext ω
  simp only [Set.mem_union, berfPassDeclaredFeasible, berfPassDeclaredInfeasible,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨r, hr, _⟩ | ⟨r, hr, _⟩) <;> simp [hr]
  · intro hne
    cases hst : berfPassStoppingTime mode H r₀ Y U h ω with
    | top => exact absurd hst hne
    | coe r =>
      have hpred : (berfPassStepDecision mode H r₀ Y U h r ω).isSome = true := by
        cases mode with
        | passB =>
          dsimp only [berfPassStoppingTime] at hst
          rw [berfPassBStoppingTime_def] at hst
          have hm := hittingAfter_mem_set_of_ne_top (u := berfPassBStepPred H r₀ Y U h)
            (s := {True}) (n := r₀) (ω := ω) (by rw [hst]; exact WithTop.coe_ne_top)
          rw [hst, Set.mem_singleton_iff, eq_iff_iff, iff_true] at hm
          exact (berfPassBStepDecision_isSome_iff H r₀ Y U h r ω).mpr hm
        | passBAlg =>
          dsimp only [berfPassStoppingTime] at hst
          rw [berfPassBAlgStoppingTime_def] at hst
          have hm := hittingAfter_mem_set_of_ne_top (u := berfPassBAlgStepPred H r₀ Y U h)
            (s := {True}) (n := r₀) (ω := ω) (by rw [hst]; exact WithTop.coe_ne_top)
          rw [hst, Set.mem_singleton_iff, eq_iff_iff, iff_true] at hm
          exact (berfPassBAlgStepDecision_isSome_iff H r₀ Y U h r ω).mpr hm
        | passN =>
          dsimp only [berfPassStoppingTime] at hst
          rw [berfPassNStoppingTime_def] at hst
          have hm := hittingAfter_mem_set_of_ne_top (u := berfPassNStepPred H r₀ Y h)
            (s := {True}) (n := r₀) (ω := ω) (by rw [hst]; exact WithTop.coe_ne_top)
          rw [hst, Set.mem_singleton_iff, eq_iff_iff, iff_true] at hm
          exact (berfPassNStepDecision_isSome_iff H r₀ Y h r ω).mpr hm
        | passBN =>
          dsimp only [berfPassStoppingTime] at hst
          rw [berfPassBNStoppingTime_def] at hst
          have hm := hittingAfter_mem_set_of_ne_top (u := berfPassBNStepPred H r₀ Y U h)
            (s := {True}) (n := r₀) (ω := ω) (by rw [hst]; exact WithTop.coe_ne_top)
          rw [hst, Set.mem_singleton_iff, eq_iff_iff, iff_true] at hm
          exact (berfPassBNStepDecision_isSome_iff H r₀ Y U h r ω).mpr hm
      cases hd : berfPassStepDecision mode H r₀ Y U h r ω with
      | none => simp [hd] at hpred
      | some b => cases b with
        | false => exact Or.inr ⟨r, rfl, hd⟩
        | true => exact Or.inl ⟨r, rfl, hd⟩

/-- Stopped characterization of `berfPassDeclaredFeasible`. -/
theorem mem_berfPassDeclaredFeasible_iff_stopped {Ω : Type*} {mode : MPBHeuristicMode}
    {H r₀ r : ℕ} {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ)) :
    ω ∈ berfPassDeclaredFeasible mode H r₀ Y U h ↔
      berfPassStepDecision mode H r₀ Y U h r ω = some true := by
  dsimp only [berfPassDeclaredFeasible]
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨r', hr', hd⟩ ↦ by
      have hrr' : r' = r := WithTop.coe_injective (hr'.symm.trans hstop)
      exact hrr' ▸ hd,
   fun hd ↦ ⟨r, hstop, hd⟩⟩

/-- Stopped characterization of `berfPassDeclaredInfeasible`. -/
theorem mem_berfPassDeclaredInfeasible_iff_stopped {Ω : Type*} {mode : MPBHeuristicMode}
    {H r₀ r : ℕ} {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ)) :
    ω ∈ berfPassDeclaredInfeasible mode H r₀ Y U h ↔
      berfPassStepDecision mode H r₀ Y U h r ω = some false := by
  dsimp only [berfPassDeclaredInfeasible]
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨r', hr', hd⟩ ↦ by
      have hrr' : r' = r := WithTop.coe_injective (hr'.symm.trans hstop)
      exact hrr' ▸ hd,
   fun hd ↦ ⟨r, hstop, hd⟩⟩

/-- At `r = r₀`, `\mathcal{BRF}_B^{(w)}` decides feasibility via `berfInitialHeuristicCheck`. -/
theorem mem_berfPassBDeclaredFeasible_of_eq_r₀ {Ω : Type*} {H r₀ : ℕ}
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfPassBStoppingTime H r₀ Y U h ω = (r₀ : WithTop ℕ)) :
    ω ∈ berfPassBDeclaredFeasible H r₀ Y U h ↔
      berfInitialHeuristicCheck (berfRunningLB Y H r₀ ω) (berfRunningUB Y H r₀ ω)
        (berfLastUpdate Y H r₀ ω) (berfDummyMean U h r₀ ω) = some true := by
  have hst : berfPassStoppingTime .passB H r₀ Y U h ω = (r₀ : WithTop ℕ) := hstop
  change ω ∈ berfPassDeclaredFeasible .passB H r₀ Y U h ↔ _
  rw [mem_berfPassDeclaredFeasible_iff_stopped hst]
  classical
  dsimp only [berfPassStepDecision, berfPassBStepDecision]
  rw [ite_eq_left rfl]

/-- At `r > r₀`, `\mathcal{BRF}_B^{(w)}` (envelope continuation) decides feasibility iff
`berfRunningUB Y H r ω ≤ berfDummyMean U h r ω`. -/
theorem mem_berfPassBDeclaredFeasible_of_gt {Ω : Type*} {H r₀ r : ℕ} (hgt : r₀ < r)
    {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfPassBStoppingTime H r₀ Y U h ω = (r : WithTop ℕ)) :
    ω ∈ berfPassBDeclaredFeasible H r₀ Y U h ↔
      berfRunningUB Y H r ω ≤ berfDummyMean U h r ω := by
  have hst : berfPassStoppingTime .passB H r₀ Y U h ω = (r : WithTop ℕ) := hstop
  change ω ∈ berfPassDeclaredFeasible .passB H r₀ Y U h ↔ _
  rw [mem_berfPassDeclaredFeasible_iff_stopped hst]
  classical
  dsimp only [berfPassStepDecision, berfPassBStepDecision]
  rw [ite_eq_right hgt.ne']
  split_ifs <;> simp_all

/-- At `r > r₀`, Algorithm 2's instantaneous continuation branch of `\mathcal{BRF}_B^{(w)}` decides
feasibility iff `\bar{Y}(r) + H / r ≤ \bar{I}(r)` and infeasibility iff
`\bar{I}(r) ≤ \bar{Y}(r) - H / r` (mutually exclusive when `0 < H`). -/
theorem mem_berfPassBAlgDeclaredFeasible_and_infeasible_of_gt {Ω : Type*} {H r₀ r : ℕ}
    (hH : 0 < H) (hgt : r₀ < r) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} {h : ℝ} {ω : Ω}
    (hstop : berfPassBAlgStoppingTime H r₀ Y U h ω = (r : WithTop ℕ)) :
    (ω ∈ berfPassBAlgDeclaredFeasible H r₀ Y U h ↔
        berfSampleMean Y r ω + (H : ℝ) / (r : ℝ) ≤ berfDummyMean U h r ω) ∧
      (ω ∈ berfPassBAlgDeclaredInfeasible H r₀ Y U h ↔
        berfDummyMean U h r ω ≤ berfSampleMean Y r ω - (H : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le r₀) hgt)
  have hgap : (0 : ℝ) < (H : ℝ) / (r : ℝ) := div_pos (Nat.cast_pos.mpr hH) hr_pos
  have hst : berfPassStoppingTime .passBAlg H r₀ Y U h ω = (r : WithTop ℕ) := hstop
  change (ω ∈ berfPassDeclaredFeasible .passBAlg H r₀ Y U h ↔ _) ∧
    (ω ∈ berfPassDeclaredInfeasible .passBAlg H r₀ Y U h ↔ _)
  rw [mem_berfPassDeclaredFeasible_iff_stopped hst, mem_berfPassDeclaredInfeasible_iff_stopped hst]
  classical
  dsimp only [berfPassStepDecision, berfPassBAlgStepDecision]
  rw [ite_eq_right hgt.ne']
  split_ifs with h1 h2
  · refine ⟨⟨fun _ ↦ h1, fun _ ↦ rfl⟩, ⟨fun hc ↦ ?_, fun hle ↦ ?_⟩⟩
    · simp at hc
    · linarith
  · refine ⟨⟨fun hc ↦ ?_, fun hle ↦ absurd hle h1⟩, ⟨fun _ ↦ h2, fun _ ↦ rfl⟩⟩
    simp at hc
  · refine ⟨⟨fun hc ↦ ?_, fun hle ↦ absurd hle h1⟩, ⟨fun hc ↦ ?_, fun hle ↦ absurd hle h2⟩⟩
    · simp at hc
    · simp at hc

/-- Mutual exclusion of the `\mathcal{BRF}_N^{(w)}` continuation bounds at a stopping stage `r > r₀`
when `0 < H` and `1 ≤ r₀`. -/
theorem not_berfPassN_both_bounds_at_stoppingTime {Ω : Type*} {H r₀ r : ℕ} (hH : 0 < H)
    (hr₀ : 1 ≤ r₀) (hgt : r₀ < r) {Y : ℕ → Ω → ℤ} {h : ℝ} {ω : Ω}
    (hstop : berfPassNStoppingTime H r₀ Y h ω = (r : WithTop ℕ)) :
    ¬ (berfRunningUB Y H r ω ≤ h ∧ h ≤ berfRunningLB Y H r ω) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hk_ge : r₀ ≤ k := by rw [hk] at hgt; exact Nat.lt_succ_iff.mp hgt
  have hnot_prev : ¬ hittingAfter (berfPassNStepPred H r₀ Y h) {True} r₀ ω ≤ WithTop.some k := by
    rw [← berfPassNStoppingTime_def, hstop]
    exact not_le_of_gt (WithTop.coe_lt_coe.mpr (hk ▸ Nat.lt_succ_self k))
  rw [hittingAfter_le_iff (i := k)] at hnot_prev
  push Not at hnot_prev
  have hprev := hnot_prev k ⟨hk_ge, le_rfl⟩
  rw [Set.mem_singleton_iff, eq_iff_iff, iff_true,
    berfPassNStepPred_iff_of_one_le H hr₀ Y h] at hprev
  push Not at hprev
  have hk1 : 1 ≤ k := hr₀.trans hk_ge
  have hgap : (0 : ℝ) < (H : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  rw [hk, Nat.succ_eq_add_one, berfRunningUB_succ_of_one_le Y H hk1 ω,
    berfRunningLB_succ_of_one_le Y H hk1 ω]
  rintro ⟨hUB, hLB⟩
  rcases min_le_iff.mp hUB with hUB' | hUB'
  · exact absurd hUB' (not_le_of_gt hprev.1)
  · rcases le_max_iff.mp hLB with hLB' | hLB'
    · exact absurd hLB' (not_le_of_gt hprev.2)
    · linarith

/-- At `r > r₀` (with `0 < H`, `1 ≤ r₀`), `\mathcal{BRF}_N^{(w)}` decides feasibility iff
`berfRunningUB Y H r ω ≤ h` and infeasibility iff `h ≤ berfRunningLB Y H r ω`. -/
theorem mem_berfPassNDeclaredFeasible_and_infeasible_of_gt {Ω : Type*} {H r₀ r : ℕ}
    (hH : 0 < H) (hr₀ : 1 ≤ r₀) (hgt : r₀ < r) {Y : ℕ → Ω → ℤ} {h : ℝ} {ω : Ω}
    (hstop : berfPassNStoppingTime H r₀ Y h ω = (r : WithTop ℕ)) :
    (ω ∈ berfPassNDeclaredFeasible H r₀ Y h ↔ berfRunningUB Y H r ω ≤ h) ∧
      (ω ∈ berfPassNDeclaredInfeasible H r₀ Y h ↔ h ≤ berfRunningLB Y H r ω) := by
  have hnot := not_berfPassN_both_bounds_at_stoppingTime hH hr₀ hgt hstop
  have hst : berfPassStoppingTime .passN H r₀ Y (fun _ _ ↦ 0) h ω = (r : WithTop ℕ) := hstop
  change (ω ∈ berfPassDeclaredFeasible .passN H r₀ Y (fun _ _ ↦ 0) h ↔ _) ∧
    (ω ∈ berfPassDeclaredInfeasible .passN H r₀ Y (fun _ _ ↦ 0) h ↔ _)
  rw [mem_berfPassDeclaredFeasible_iff_stopped hst, mem_berfPassDeclaredInfeasible_iff_stopped hst]
  classical
  dsimp only [berfPassStepDecision, berfPassNStepDecision]
  rw [ite_eq_right hgt.ne']
  split_ifs with h1 h2
  · refine ⟨⟨fun _ ↦ h1, fun _ ↦ rfl⟩, ⟨fun hc ↦ ?_, fun hle ↦ absurd ⟨h1, hle⟩ hnot⟩⟩
    simp at hc
  · refine ⟨⟨fun hc ↦ ?_, fun hle ↦ absurd hle h1⟩, ⟨fun _ ↦ h2, fun _ ↦ rfl⟩⟩
    simp at hc
  · refine ⟨⟨fun hc ↦ ?_, fun hle ↦ absurd hle h1⟩, ⟨fun hc ↦ ?_, fun hle ↦ absurd hle h2⟩⟩
    · simp at hc
    · simp at hc

end PassDecisionEvents

/-! ### 2. Measurability of running envelopes and later-pass decision events -/

section PassMeasurability

/-- Measurability of `berfRunningLB Y H r`. -/
@[fun_prop]
theorem measurable_berfRunningLB {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℤ}
    (hY : ∀ n, Measurable (Y n)) (H r : ℕ) : Measurable (berfRunningLB Y H r) := by
  induction r with
  | zero =>
    have h0 : berfRunningLB Y H 0 = fun _ ↦ 0 := by ext ω; exact berfRunningLB_zero Y H ω
    exact h0 ▸ measurable_const
  | succ r ih =>
    rcases r with _ | k
    · have h1 : berfRunningLB Y H 1 = fun ω ↦ berfSampleMean Y 1 ω - (H : ℝ) := by
        ext ω; exact berfRunningLB_one Y H ω
      exact h1 ▸ (measurable_berfSampleMean hY 1).sub measurable_const
    · have hs : berfRunningLB Y H (k + 2) = fun ω ↦
          max (berfRunningLB Y H (k + 1) ω)
            (berfSampleMean Y (k + 2) ω - (H : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
        ext ω; exact berfRunningLB_succ_of_one_le Y H (by omega) ω
      exact hs ▸ ih.max ((measurable_berfSampleMean hY (k + 2)).sub measurable_const)

/-- Measurability of `berfRunningUB Y H r`. -/
@[fun_prop]
theorem measurable_berfRunningUB {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℤ}
    (hY : ∀ n, Measurable (Y n)) (H r : ℕ) : Measurable (berfRunningUB Y H r) := by
  induction r with
  | zero =>
    have h0 : berfRunningUB Y H 0 = fun _ ↦ 0 := by ext ω; exact berfRunningUB_zero Y H ω
    exact h0 ▸ measurable_const
  | succ r ih =>
    rcases r with _ | k
    · have h1 : berfRunningUB Y H 1 = fun ω ↦ berfSampleMean Y 1 ω + (H : ℝ) := by
        ext ω; exact berfRunningUB_one Y H ω
      exact h1 ▸ (measurable_berfSampleMean hY 1).add measurable_const
    · have hs : berfRunningUB Y H (k + 2) = fun ω ↦
          min (berfRunningUB Y H (k + 1) ω)
            (berfSampleMean Y (k + 2) ω + (H : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
        ext ω; exact berfRunningUB_succ_of_one_le Y H (by omega) ω
      exact hs ▸ ih.min ((measurable_berfSampleMean hY (k + 2)).add measurable_const)

private lemma measurableSet_berfLastUpdate_eq {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℤ}
    (hY : ∀ n, Measurable (Y n)) (H r : ℕ) (val : LastBoundUpdate) :
    MeasurableSet {ω | berfLastUpdate Y H r ω = val} := by
  induction r generalizing val with
  | zero =>
    have h0 : ∀ ω, berfLastUpdate Y H 0 ω = .none := berfLastUpdate_zero Y H
    simp_rw [h0]; exact MeasurableSet.const _
  | succ r ih =>
    rcases r with _ | k
    · have h1 : ∀ ω, berfLastUpdate Y H 1 ω = .ub := berfLastUpdate_one Y H
      simp_rw [h1]; exact MeasurableSet.const _
    · classical
      let candLB : Ω → ℝ := fun ω ↦
        berfSampleMean Y (k + 2) ω - (H : ℝ) / ((k + 2 : ℕ) : ℝ)
      let candUB : Ω → ℝ := fun ω ↦
        berfSampleMean Y (k + 2) ω + (H : ℝ) / ((k + 2 : ℕ) : ℝ)
      have hLB_m : Measurable candLB := (measurable_berfSampleMean hY (k + 2)).sub measurable_const
      have hUB_m : Measurable candUB := (measurable_berfSampleMean hY (k + 2)).add measurable_const
      have hm1 : MeasurableSet {ω | berfRunningLB Y H (k + 1) ω < candLB ω} :=
        measurableSet_lt (measurable_berfRunningLB hY H (k + 1)) hLB_m
      have hm2 : MeasurableSet {ω | candUB ω < berfRunningUB Y H (k + 1) ω} :=
        measurableSet_lt hUB_m (measurable_berfRunningUB hY H (k + 1))
      have hlast_eq : ∀ ω, berfLastUpdate Y H (k + 2) ω =
          if candUB ω < berfRunningUB Y H (k + 1) ω then .ub
          else if berfRunningLB Y H (k + 1) ω < candLB ω then .lb
          else berfLastUpdate Y H (k + 1) ω :=
        fun ω ↦ berfLastUpdate_succ_of_one_le Y H (by omega) ω
      simp_rw [hlast_eq]
      cases val with
      | none =>
        have hset : {ω | (if candUB ω < berfRunningUB Y H (k + 1) ω then LastBoundUpdate.ub
            else if berfRunningLB Y H (k + 1) ω < candLB ω then .lb
            else berfLastUpdate Y H (k + 1) ω) = .none} =
            ({ω | candUB ω < berfRunningUB Y H (k + 1) ω}ᶜ ∩
              {ω | berfRunningLB Y H (k + 1) ω < candLB ω}ᶜ) ∩
              {ω | berfLastUpdate Y H (k + 1) ω = .none} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
          split_ifs <;> simp_all
        exact hset ▸ ((hm2.compl.inter hm1.compl).inter (ih .none))
      | lb =>
        have hset : {ω | (if candUB ω < berfRunningUB Y H (k + 1) ω then LastBoundUpdate.ub
            else if berfRunningLB Y H (k + 1) ω < candLB ω then .lb
            else berfLastUpdate Y H (k + 1) ω) = .lb} =
            {ω | candUB ω < berfRunningUB Y H (k + 1) ω}ᶜ ∩
              ({ω | berfRunningLB Y H (k + 1) ω < candLB ω} ∪
                {ω | berfLastUpdate Y H (k + 1) ω = .lb}) := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
          split_ifs <;> simp_all
        exact hset ▸ (hm2.compl.inter (hm1.union (ih .lb)))
      | ub =>
        have hset : {ω | (if candUB ω < berfRunningUB Y H (k + 1) ω then LastBoundUpdate.ub
            else if berfRunningLB Y H (k + 1) ω < candLB ω then .lb
            else berfLastUpdate Y H (k + 1) ω) = .ub} =
            {ω | candUB ω < berfRunningUB Y H (k + 1) ω} ∪
              ({ω | berfRunningLB Y H (k + 1) ω < candLB ω}ᶜ ∩
                {ω | berfLastUpdate Y H (k + 1) ω = .ub}) := by
          ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
          split_ifs <;> simp_all
        exact hset ▸ (hm2.union (hm1.compl.inter (ih .ub)))

private lemma measurableSet_berfInitialHeuristicCheck_eq {Ω : Type*} [MeasurableSpace Ω]
    {vLB vUB target : Ω → ℝ} {last : Ω → LastBoundUpdate}
    (hvLB : Measurable vLB) (hvUB : Measurable vUB) (ht : Measurable target)
    (hlast : ∀ v, MeasurableSet {ω | last ω = v}) (res : Option Bool) :
    MeasurableSet {ω | berfInitialHeuristicCheck (vLB ω) (vUB ω) (last ω) (target ω) = res} := by
  classical
  have h1 : MeasurableSet {ω | vUB ω ≤ target ω ∧ vLB ω < target ω} :=
    (measurableSet_le hvUB ht).inter (measurableSet_lt hvLB ht)
  have h2 : MeasurableSet {ω | target ω ≤ vLB ω ∧ target ω < vUB ω} :=
    (measurableSet_le ht hvLB).inter (measurableSet_lt ht hvUB)
  have h3 : MeasurableSet {ω | vUB ω ≤ target ω ∧ target ω ≤ vLB ω} :=
    (measurableSet_le hvUB ht).inter (measurableSet_le ht hvLB)
  let bmatch : Ω → Option Bool := fun ω ↦
    match last ω with | .lb => some true | .ub => some false | .none => none
  have hm_match : MeasurableSet {ω | bmatch ω = res} := by
    cases res with
    | none =>
      have hs : {ω | bmatch ω = none} = {ω | last ω = .none} := by
        ext ω; simp only [Set.mem_ofPred_eq, bmatch]; cases last ω <;> simp
      exact hs ▸ hlast .none
    | some b => cases b with
      | false =>
        have hs : {ω | bmatch ω = some false} = {ω | last ω = .ub} := by
          ext ω; simp only [Set.mem_ofPred_eq, bmatch]; cases last ω <;> simp
        exact hs ▸ hlast .ub
      | true =>
        have hs : {ω | bmatch ω = some true} = {ω | last ω = .lb} := by
          ext ω; simp only [Set.mem_ofPred_eq, bmatch]; cases last ω <;> simp
        exact hs ▸ hlast .lb
  have hset : {ω | berfInitialHeuristicCheck (vLB ω) (vUB ω) (last ω) (target ω) = res} =
      ({ω | vUB ω ≤ target ω ∧ vLB ω < target ω} ∩ {ω | some true = res}) ∪
        ({ω | vUB ω ≤ target ω ∧ vLB ω < target ω}ᶜ ∩
          (({ω | target ω ≤ vLB ω ∧ target ω < vUB ω} ∩ {ω | some false = res}) ∪
            ({ω | target ω ≤ vLB ω ∧ target ω < vUB ω}ᶜ ∩
              (({ω | vUB ω ≤ target ω ∧ target ω ≤ vLB ω} ∩ {ω | bmatch ω = res}) ∪
                ({ω | vUB ω ≤ target ω ∧ target ω ≤ vLB ω}ᶜ ∩
                  {ω | (none : Option Bool) = res}))))) := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [berfInitialHeuristicCheck_def]
    by_cases c1 : vUB ω ≤ target ω ∧ vLB ω < target ω
    · simp [c1, eq_comm]
    · by_cases c2 : target ω ≤ vLB ω ∧ target ω < vUB ω
      · simp [c1, c2, eq_comm]
      · by_cases c3 : vUB ω ≤ target ω ∧ target ω ≤ vLB ω
        · have hnotLB : ¬ vLB ω < target ω := not_lt.mpr c3.2
          have hnotUB : ¬ target ω < vUB ω := not_lt.mpr c3.1
          simp only [c3, hnotLB, hnotUB, ↓reduceIte, bmatch, eq_comm,
            true_and, false_and, false_or]
          tauto
        · simp [c1, c2, c3, eq_comm]
  exact hset ▸ ((h1.inter (MeasurableSet.const _)).union
    (h1.compl.inter ((h2.inter (MeasurableSet.const _)).union
      (h2.compl.inter ((h3.inter hm_match).union (h3.compl.inter (MeasurableSet.const _)))))))

private lemma measurableSet_twoWayCheck_eq {Ω : Type*} [MeasurableSpace Ω]
    {A B : Ω → Prop} (hA : MeasurableSet {ω | A ω}) (hB : MeasurableSet {ω | B ω})
    (res : Option Bool) [∀ ω, Decidable (A ω)] [∀ ω, Decidable (B ω)] :
    MeasurableSet {ω | (if A ω then some true else if B ω then some false else none) = res} := by
  have hset : {ω | (if A ω then some true else if B ω then some false else none) = res} =
      ({ω | A ω} ∩ {ω | some true = res}) ∪
        ({ω | A ω}ᶜ ∩ (({ω | B ω} ∩ {ω | some false = res}) ∪
          ({ω | B ω}ᶜ ∩ {ω | (none : Option Bool) = res}))) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases ha : A ω
    · simp [ha, eq_comm]
    · by_cases hb : B ω
      · simp [ha, hb, eq_comm]
      · simp [ha, hb, eq_comm]
  exact hset ▸ ((hA.inter (MeasurableSet.const _)).union
    (hA.compl.inter ((hB.inter (MeasurableSet.const _)).union
      (hB.compl.inter (MeasurableSet.const _)))))

/-- Measurability of the stage-`r` decision preimage `{ω | berfPassStepDecision ... r ω = res}`.
-/
theorem measurableSet_berfPassStepDecision_eq {Ω : Type*} [MeasurableSpace Ω]
    (mode : MPBHeuristicMode) (H r₀ : ℕ) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hU : ∀ n, Measurable (U n)) (h : ℝ) (r : ℕ)
    (res : Option Bool) :
    MeasurableSet {ω | berfPassStepDecision mode H r₀ Y U h r ω = res} := by
  classical
  have hLB : ∀ t, Measurable (berfRunningLB Y H t) := fun t ↦ measurable_berfRunningLB hY H t
  have hUB : ∀ t, Measurable (berfRunningUB Y H t) := fun t ↦ measurable_berfRunningUB hY H t
  have hI : ∀ t, Measurable (berfDummyMean U h t) := fun t ↦ measurable_berfDummyMean hU h t
  have hL : ∀ v, MeasurableSet {ω | berfLastUpdate Y H r₀ ω = v} :=
    measurableSet_berfLastUpdate_eq hY H r₀
  have hmB : ∀ res',
      MeasurableSet {ω | berfPassBStepDecision H r₀ Y U h r ω = res'} := fun res' ↦ by
    dsimp only [berfPassBStepDecision]
    by_cases heq : r = r₀
    · simp only [heq, ↓reduceIte]
      exact measurableSet_berfInitialHeuristicCheck_eq (hLB r₀) (hUB r₀) (hI r₀) hL res'
    · simp only [heq, ↓reduceIte]
      exact measurableSet_twoWayCheck_eq (measurableSet_le (hUB r) (hI r))
        (measurableSet_le (hI r) (hLB r)) res'
  have hmN : ∀ res', MeasurableSet {ω | berfPassNStepDecision H r₀ Y h r ω = res'} := fun res' ↦ by
    dsimp only [berfPassNStepDecision]
    by_cases heq : r = r₀
    · simp only [heq, ↓reduceIte]
      exact measurableSet_berfInitialHeuristicCheck_eq (hLB r₀) (hUB r₀) measurable_const hL res'
    · simp only [heq, ↓reduceIte]
      exact measurableSet_twoWayCheck_eq (measurableSet_le (hUB r) measurable_const)
        (measurableSet_le measurable_const (hLB r)) res'
  cases mode with
  | passB =>
    dsimp only [berfPassStepDecision]
    exact hmB res
  | passN =>
    dsimp only [berfPassStepDecision]
    exact hmN res
  | passBAlg =>
    dsimp only [berfPassStepDecision, berfPassBAlgStepDecision]
    by_cases heq : r = r₀
    · simp only [heq, ↓reduceIte]
      exact measurableSet_berfInitialHeuristicCheck_eq (hLB r₀) (hUB r₀) (hI r₀) hL res
    · simp only [heq, ↓reduceIte]
      exact measurableSet_twoWayCheck_eq
        (measurableSet_le ((measurable_berfSampleMean hY r).add measurable_const) (hI r))
        (measurableSet_le (hI r) ((measurable_berfSampleMean hY r).sub measurable_const)) res
  | passBN =>
    dsimp only [berfPassStepDecision, berfPassBNStepDecision]
    cases res with
    | none =>
      have hs : {ω | ((berfPassNStepDecision H r₀ Y h r ω).or
          (berfPassBStepDecision H r₀ Y U h r ω)) = none} =
          {ω | berfPassNStepDecision H r₀ Y h r ω = none} ∩
            {ω | berfPassBStepDecision H r₀ Y U h r ω = none} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        cases berfPassNStepDecision H r₀ Y h r ω <;>
          cases berfPassBStepDecision H r₀ Y U h r ω <;> simp
      exact hs ▸ ((hmN none).inter (hmB none))
    | some b =>
      have hs : {ω | ((berfPassNStepDecision H r₀ Y h r ω).or
          (berfPassBStepDecision H r₀ Y U h r ω)) = some b} =
          {ω | berfPassNStepDecision H r₀ Y h r ω = some b} ∪
            ({ω | berfPassNStepDecision H r₀ Y h r ω = none} ∩
              {ω | berfPassBStepDecision H r₀ Y U h r ω = some b}) := by
        ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        cases berfPassNStepDecision H r₀ Y h r ω <;>
          cases berfPassBStepDecision H r₀ Y U h r ω <;> simp [eq_comm]
      exact hs ▸ ((hmN (some b)).union ((hmN none).inter (hmB (some b))))

private lemma measurable_hittingAfter_of_pred {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → Prop}
    (hP : ∀ r, MeasurableSet {ω | P r ω}) (r₀ : ℕ) :
    Measurable (hittingAfter P {True} r₀) := by
  have hcoe : ∀ r : ℕ,
      MeasurableSet {ω | hittingAfter P {True} r₀ ω = (r : WithTop ℕ)} := fun r ↦ by
    have hs : {ω | hittingAfter P {True} r₀ ω = (r : WithTop ℕ)} =
        if r₀ ≤ r then {ω | P r ω} ∩ ⋂ j ∈ Finset.Ico r₀ r, {ω | P j ω}ᶜ else ∅ := by
      ext ω
      by_cases hle : r₀ ≤ r
      · rw [ite_eq_left hle]
        simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico, Set.mem_compl_iff,
          Set.mem_ofPred_eq]
        constructor
        · intro hhit
          have hm := hittingAfter_mem_set_of_ne_top (u := P) (s := {True}) (n := r₀) (ω := ω)
            (by rw [hhit]; exact WithTop.coe_ne_top)
          rw [hhit, Set.mem_singleton_iff, eq_iff_iff, iff_true] at hm
          refine ⟨hm, fun j hj hP_j ↦ ?_⟩
          have hle_j : hittingAfter P {True} r₀ ω ≤ WithTop.some j :=
            hittingAfter_le_of_mem hj.1 (by simpa)
          rw [hhit] at hle_j
          exact absurd (WithTop.coe_le_coe.mp hle_j) (not_le_of_gt hj.2)
        · rintro ⟨hPr, hnot⟩
          refine le_antisymm (hittingAfter_le_of_mem hle (by simpa)) ?_
          by_contra! hlt
          cases hhit : hittingAfter P {True} r₀ ω with
          | top => rw [hhit] at hlt; exact not_top_lt hlt
          | coe j =>
            have hle_j : r₀ ≤ j := WithTop.coe_le_coe.mp (hhit ▸ le_hittingAfter ω)
            have hj_lt : j < r := WithTop.coe_lt_coe.mp (hhit ▸ hlt)
            have hm := hittingAfter_mem_set_of_ne_top (u := P) (s := {True}) (n := r₀) (ω := ω)
              (by rw [hhit]; exact WithTop.coe_ne_top)
            rw [hhit, Set.mem_singleton_iff, eq_iff_iff, iff_true] at hm
            exact hnot j ⟨hle_j, hj_lt⟩ hm
      · rw [ite_eq_right hle]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hhit
        have hge :=
          WithTop.coe_le_coe.mp (hhit ▸ le_hittingAfter (u := P) (s := {True}) (n := r₀) ω)
        exact hle hge
    change MeasurableSet {ω | hittingAfter P {True} r₀ ω = (r : WithTop ℕ)}
    rw [hs]; split_ifs
    · exact (hP r).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hP j).compl)
    · exact MeasurableSet.empty
  intro s _
  have hs : hittingAfter P {True} r₀ ⁻¹' s =
      ⋃ x ∈ s, hittingAfter P {True} r₀ ⁻¹' {x} := by
    ext ω; simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ ?_
  cases x with
  | coe r => simpa [Set.preimage] using hcoe r
  | top =>
    have htop : (hittingAfter P {True} r₀) ⁻¹' {⊤} =
        (⋃ r : ℕ, {ω | hittingAfter P {True} r₀ ω = (r : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      constructor
      · intro h r hr; rw [h] at hr; exact WithTop.coe_ne_top hr.symm
      · intro h
        cases hval : hittingAfter P {True} r₀ ω with
        | top => rfl
        | coe r => exact absurd hval (h r)
    exact htop ▸ (MeasurableSet.iUnion hcoe).compl

/-- Measurability of `berfPassStoppingTime mode H r₀ Y U h`. -/
@[fun_prop]
theorem measurable_berfPassStoppingTime {Ω : Type*} [MeasurableSpace Ω] (mode : MPBHeuristicMode)
    (H r₀ : ℕ) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hU : ∀ n, Measurable (U n)) (h : ℝ) :
    Measurable (berfPassStoppingTime mode H r₀ Y U h) := by
  have hpred : ∀ (m : MPBHeuristicMode) (r : ℕ), MeasurableSet
      {ω | (berfPassStepDecision m H r₀ Y U h r ω).isSome = true} := fun m r ↦ by
    have heq : {ω | (berfPassStepDecision m H r₀ Y U h r ω).isSome = true} =
        {ω | berfPassStepDecision m H r₀ Y U h r ω = none}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      cases berfPassStepDecision m H r₀ Y U h r ω <;> simp
    exact heq ▸ (measurableSet_berfPassStepDecision_eq m H r₀ hY hU h r none).compl
  cases mode with
  | passB =>
    change Measurable (fun ω ↦ berfPassBStoppingTime H r₀ Y U h ω)
    simp_rw [berfPassBStoppingTime_def]
    refine measurable_hittingAfter_of_pred (fun r ↦ ?_) r₀
    have hs : {ω | berfPassBStepPred H r₀ Y U h r ω} =
        {ω | (berfPassStepDecision .passB H r₀ Y U h r ω).isSome = true} := by
      ext ω; exact (berfPassBStepDecision_isSome_iff H r₀ Y U h r ω).symm
    exact hs ▸ hpred .passB r
  | passBAlg =>
    change Measurable (fun ω ↦ berfPassBAlgStoppingTime H r₀ Y U h ω)
    simp_rw [berfPassBAlgStoppingTime_def]
    refine measurable_hittingAfter_of_pred (fun r ↦ ?_) r₀
    have hs : {ω | berfPassBAlgStepPred H r₀ Y U h r ω} =
        {ω | (berfPassStepDecision .passBAlg H r₀ Y U h r ω).isSome = true} := by
      ext ω; exact (berfPassBAlgStepDecision_isSome_iff H r₀ Y U h r ω).symm
    exact hs ▸ hpred .passBAlg r
  | passN =>
    change Measurable (fun ω ↦ berfPassNStoppingTime H r₀ Y h ω)
    simp_rw [berfPassNStoppingTime_def]
    refine measurable_hittingAfter_of_pred (fun r ↦ ?_) r₀
    have hs : {ω | berfPassNStepPred H r₀ Y h r ω} =
        {ω | (berfPassStepDecision .passN H r₀ Y U h r ω).isSome = true} := by
      ext ω; exact (berfPassNStepDecision_isSome_iff H r₀ Y h r ω).symm
    exact hs ▸ hpred .passN r
  | passBN =>
    change Measurable (fun ω ↦ berfPassBNStoppingTime H r₀ Y U h ω)
    simp_rw [berfPassBNStoppingTime_def]
    refine measurable_hittingAfter_of_pred (fun r ↦ ?_) r₀
    have hs : {ω | berfPassBNStepPred H r₀ Y U h r ω} =
        {ω | (berfPassStepDecision .passBN H r₀ Y U h r ω).isSome = true} := by
      ext ω; exact (berfPassBNStepDecision_isSome_iff H r₀ Y U h r ω).symm
    exact hs ▸ hpred .passBN r

/-- Measurability of `berfPassDeclaredFeasible mode H r₀ Y U h`. -/
theorem measurableSet_berfPassDeclaredFeasible {Ω : Type*} [MeasurableSpace Ω]
    (mode : MPBHeuristicMode) (H r₀ : ℕ) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hU : ∀ n, Measurable (U n)) (h : ℝ) :
    MeasurableSet (berfPassDeclaredFeasible mode H r₀ Y U h) := by
  have heq : berfPassDeclaredFeasible mode H r₀ Y U h =
      ⋃ r : ℕ, {ω | berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ)} ∩
        {ω | berfPassStepDecision mode H r₀ Y U h r ω = some true} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      berfPassDeclaredFeasible]
  exact heq ▸ MeasurableSet.iUnion fun r ↦
    ((measurableSet_singleton (r : WithTop ℕ)).preimage
      (measurable_berfPassStoppingTime mode H r₀ hY hU h)).inter
      (measurableSet_berfPassStepDecision_eq mode H r₀ hY hU h r (some true))

/-- Measurability of `berfPassDeclaredInfeasible mode H r₀ Y U h`. -/
theorem measurableSet_berfPassDeclaredInfeasible {Ω : Type*} [MeasurableSpace Ω]
    (mode : MPBHeuristicMode) (H r₀ : ℕ) {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hU : ∀ n, Measurable (U n)) (h : ℝ) :
    MeasurableSet (berfPassDeclaredInfeasible mode H r₀ Y U h) := by
  have heq : berfPassDeclaredInfeasible mode H r₀ Y U h =
      ⋃ r : ℕ, {ω | berfPassStoppingTime mode H r₀ Y U h ω = (r : WithTop ℕ)} ∩
        {ω | berfPassStepDecision mode H r₀ Y U h r ω = some false} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      berfPassDeclaredInfeasible]
  exact heq ▸ MeasurableSet.iUnion fun r ↦
    ((measurableSet_singleton (r : WithTop ℕ)).preimage
      (measurable_berfPassStoppingTime mode H r₀ hY hU h)).inter
      (measurableSet_berfPassStepDecision_eq mode H r₀ hY hU h r (some false))

end PassMeasurability

/-! ### 3. Sequential multi-pass stopping times and pass-`u` decision events -/

section MultiPassSequential

private lemma measurable_finset_sup {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → WithTop ℕ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s _ ih =>
    have h1 : (fun ω ↦ (insert a s).sup (fun i ↦ f i ω)) =
        fun ω ↦ max (f a ω) (s.sup (fun i ↦ f i ω)) := by
      ext ω; exact Finset.sup_insert
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Recursive helper defining the system-level stopping time at pass `n` (`0`-indexed) under
heuristic `mode`: pass `0` executes `\mathcal{BRF}^{(1)}` from `r = 1`, and pass `n + 1` starts at
the observation count `r₀` returned by pass `n`. -/
noncomputable def mpbPassSystemStoppingTimeAux {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) : (n : ℕ) → n < w → Ω → WithTop ℕ
  | 0, hw, ω =>
      max (1 : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun m : Fin (d ⟨0, hw⟩ ℓ) ↦
          berfStoppingTime (H ℓ) (Y ℓ) U (thresholds ⟨0, hw⟩ ℓ m) ω)
  | n + 1, hn, ω =>
      match mpbPassSystemStoppingTimeAux mode d H thresholds Y U n (Nat.lt_of_succ_lt hn) ω with
      | ⊤ => ⊤
      | (r₀ : ℕ) =>
          mpbSystemPassStoppingTimeByMode mode (d ⟨n + 1, hn⟩) H r₀
            (thresholds ⟨n + 1, hn⟩) Y U ω

/-- System-level stopping time at the completion of pass `u : Fin w` under heuristic `mode`. -/
noncomputable def mpbPassSystemStoppingTime {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (u : Fin w) (ω : Ω) : WithTop ℕ :=
  mpbPassSystemStoppingTimeAux mode d H thresholds Y U u.1 u.2 ω

/-- Pass-`u` feasible decision event (`Z^{(u+1)} = 1`) for system `(Y, U)`, constraint `ℓ`, and
threshold `m`: pass `0` uses `berfDeclaredFeasible` (`\mathcal{BRF}^{(1)}`), while pass `k + 1`
starts heuristic `mode` from the system observation count `r₀` produced at pass `k`. -/
noncomputable def mpbPassDeclaredFeasible {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) : Set Ω :=
  if u.1 = 0 then berfDeclaredFeasible (H ℓ) (Y ℓ) U (thresholds u ℓ m)
  else
    {ω | ∃ r₀ : ℕ,
      mpbPassSystemStoppingTime mode d H thresholds Y U
          ⟨u.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.2⟩ ω = (r₀ : WithTop ℕ) ∧
        ω ∈ berfPassDeclaredFeasible mode (H ℓ) r₀ (Y ℓ) U (thresholds u ℓ m)}

/-- Pass-`u` infeasible decision event (`Z^{(u+1)} = 0`) for system `(Y, U)`, constraint `ℓ`, and
threshold `m`. -/
noncomputable def mpbPassDeclaredInfeasible {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) : Set Ω :=
  if u.1 = 0 then berfDeclaredInfeasible (H ℓ) (Y ℓ) U (thresholds u ℓ m)
  else
    {ω | ∃ r₀ : ℕ,
      mpbPassSystemStoppingTime mode d H thresholds Y U
          ⟨u.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.2⟩ ω = (r₀ : WithTop ℕ) ∧
        ω ∈ berfPassDeclaredInfeasible mode (H ℓ) r₀ (Y ℓ) U (thresholds u ℓ m)}

/-- Base equation (`n = 0`) for `mpbPassSystemStoppingTimeAux`. -/
theorem mpbPassSystemStoppingTimeAux_def_zero {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (hw : 0 < w) (ω : Ω) :
    mpbPassSystemStoppingTimeAux mode d H thresholds Y U 0 hw ω =
      max (1 : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun m : Fin (d ⟨0, hw⟩ ℓ) ↦
          berfStoppingTime (H ℓ) (Y ℓ) U (thresholds ⟨0, hw⟩ ℓ m) ω) := by rfl

/-- Step equation (`n + 1`) for `mpbPassSystemStoppingTimeAux`. -/
theorem mpbPassSystemStoppingTimeAux_def_succ {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (n : ℕ) (hn : n + 1 < w) (ω : Ω) :
    mpbPassSystemStoppingTimeAux mode d H thresholds Y U (n + 1) hn ω =
      match mpbPassSystemStoppingTimeAux mode d H thresholds Y U n (Nat.lt_of_succ_lt hn) ω with
      | ⊤ => ⊤
      | (r₀ : ℕ) =>
          mpbSystemPassStoppingTimeByMode mode (d ⟨n + 1, hn⟩) H r₀
            (thresholds ⟨n + 1, hn⟩) Y U ω := by rfl

/-- Unfolding equation for `mpbPassSystemStoppingTime`. -/
theorem mpbPassSystemStoppingTime_def {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (u : Fin w) (ω : Ω) :
    mpbPassSystemStoppingTime mode d H thresholds Y U u ω =
      mpbPassSystemStoppingTimeAux mode d H thresholds Y U u.1 u.2 ω := by rfl

/-- Unfolding equation for `mpbPassDeclaredFeasible`. -/
theorem mpbPassDeclaredFeasible_def {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) :
    mpbPassDeclaredFeasible mode d H thresholds Y U u ℓ m =
      if u.1 = 0 then berfDeclaredFeasible (H ℓ) (Y ℓ) U (thresholds u ℓ m)
      else
        {ω | ∃ r₀ : ℕ,
          mpbPassSystemStoppingTime mode d H thresholds Y U
              ⟨u.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.2⟩ ω = (r₀ : WithTop ℕ) ∧
            ω ∈ berfPassDeclaredFeasible mode (H ℓ) r₀ (Y ℓ) U (thresholds u ℓ m)} := by rfl

/-- Unfolding equation for `mpbPassDeclaredInfeasible`. -/
theorem mpbPassDeclaredInfeasible_def {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) :
    mpbPassDeclaredInfeasible mode d H thresholds Y U u ℓ m =
      if u.1 = 0 then berfDeclaredInfeasible (H ℓ) (Y ℓ) U (thresholds u ℓ m)
      else
        {ω | ∃ r₀ : ℕ,
          mpbPassSystemStoppingTime mode d H thresholds Y U
              ⟨u.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.2⟩ ω = (r₀ : WithTop ℕ) ∧
            ω ∈ berfPassDeclaredInfeasible mode (H ℓ) r₀ (Y ℓ) U (thresholds u ℓ m)} := by rfl

@[simp]
theorem mpbPassDeclaredFeasible_zero {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode) (hw : 0 < w)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (ℓ : Fin s) (m : Fin (d ⟨0, hw⟩ ℓ)) :
    mpbPassDeclaredFeasible mode d H thresholds Y U ⟨0, hw⟩ ℓ m =
      berfDeclaredFeasible (H ℓ) (Y ℓ) U (thresholds ⟨0, hw⟩ ℓ m) := ite_eq_left rfl

@[simp]
theorem mpbPassDeclaredInfeasible_zero {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode) (hw : 0 < w)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (ℓ : Fin s) (m : Fin (d ⟨0, hw⟩ ℓ)) :
    mpbPassDeclaredInfeasible mode d H thresholds Y U ⟨0, hw⟩ ℓ m =
      berfDeclaredInfeasible (H ℓ) (Y ℓ) U (thresholds ⟨0, hw⟩ ℓ m) := ite_eq_left rfl

/-- For every pass `u : Fin w`, constraint `ℓ`, and threshold `m`, `mpbPassDeclaredFeasible` and
`mpbPassDeclaredInfeasible` are disjoint. -/
theorem disjoint_mpbPassDeclaredFeasible_infeasible {Ω : Type*} {w s : ℕ} (mode : MPBHeuristicMode)
    (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) (Y : Fin s → ℕ → Ω → ℤ)
    (U : ℕ → Ω → ℝ) (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) :
    Disjoint (mpbPassDeclaredFeasible mode d H thresholds Y U u ℓ m)
      (mpbPassDeclaredInfeasible mode d H thresholds Y U u ℓ m) := by
  by_cases h0 : u.1 = 0
  · simp only [mpbPassDeclaredFeasible, mpbPassDeclaredInfeasible, ite_eq_left h0]
    exact disjoint_berfDeclaredFeasible_berfDeclaredInfeasible (H ℓ) (Y ℓ) U (thresholds u ℓ m)
  · simp only [mpbPassDeclaredFeasible, mpbPassDeclaredInfeasible, ite_eq_right h0]
    refine Set.disjoint_left.mpr fun ω ⟨r₁, hr₁, hf⟩ ⟨r₂, hr₂, hi⟩ ↦ ?_
    have hr : r₁ = r₂ := WithTop.coe_injective (hr₁.symm.trans hr₂)
    exact (Set.disjoint_left.mp
      (disjoint_berfPassDeclaredFeasible_infeasible mode (H ℓ) r₁ (Y ℓ) U (thresholds u ℓ m)))
      hf (hr ▸ hi)

private lemma measurable_mpbSystemPassStoppingTimeByMode {Ω : Type*} [MeasurableSpace Ω]
    {s : ℕ} (mode : MPBHeuristicMode) (d : Fin s → ℕ) (H : Fin s → ℕ) (r₀ : ℕ)
    (thresholds : (ℓ : Fin s) → Fin (d ℓ) → ℝ) {Y : Fin s → ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}
    (hY : ∀ ℓ n, Measurable (Y ℓ n)) (hU : ∀ n, Measurable (U n)) :
    Measurable (mpbSystemPassStoppingTimeByMode mode d H r₀ thresholds Y U) := by
  have hm : ∀ (m : MPBHeuristicMode), Measurable (fun ω ↦
      max (r₀ : WithTop ℕ) (Finset.univ.sup fun ℓ : Fin s ↦
        Finset.univ.sup fun i : Fin (d ℓ) ↦
          berfPassStoppingTime m (H ℓ) r₀ (Y ℓ) U (thresholds ℓ i) ω)) := fun m ↦
    measurable_const.max (measurable_finset_sup Finset.univ fun ℓ _ ↦
      measurable_finset_sup Finset.univ fun i _ ↦
        measurable_berfPassStoppingTime m (H ℓ) r₀ (hY ℓ) hU (thresholds ℓ i))
  cases mode
  · change Measurable (fun ω ↦ mpbSystemPassBStoppingTime d H r₀ thresholds Y U ω)
    simp_rw [mpbSystemPassBStoppingTime_def]
    exact hm .passB
  · change Measurable (fun ω ↦ mpbSystemPassBAlgStoppingTime d H r₀ thresholds Y U ω)
    simp_rw [mpbSystemPassBAlgStoppingTime_def]
    exact hm .passBAlg
  · change Measurable (fun ω ↦ mpbSystemPassNStoppingTime d H r₀ thresholds Y ω)
    simp_rw [mpbSystemPassNStoppingTime_def]
    exact hm .passN
  · change Measurable (fun ω ↦ mpbSystemPassBNStoppingTime d H r₀ thresholds Y U ω)
    simp_rw [mpbSystemPassBNStoppingTime_def]
    exact hm .passBN

/-- Measurability of `mpbPassSystemStoppingTime mode d H thresholds Y U u`. -/
theorem measurable_mpbPassSystemStoppingTime {Ω : Type*} [MeasurableSpace Ω] {w s : ℕ}
    (mode : MPBHeuristicMode) (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) {Y : Fin s → ℕ → Ω → ℤ}
    {U : ℕ → Ω → ℝ} (hY : ∀ ℓ n, Measurable (Y ℓ n)) (hU : ∀ n, Measurable (U n))
    (u : Fin w) :
    Measurable (mpbPassSystemStoppingTime mode d H thresholds Y U u) := by
  rcases u with ⟨n, hn⟩
  induction n with
  | zero =>
    exact measurable_const.max (measurable_finset_sup Finset.univ fun ℓ _ ↦
      measurable_finset_sup Finset.univ fun m _ ↦
        measurable_berfStoppingTime (H ℓ) (hY ℓ) hU (thresholds ⟨0, hn⟩ ℓ m))
  | succ n ih =>
    have hprev := ih (Nat.lt_of_succ_lt hn)
    intro s_set _
    have hs_union : mpbPassSystemStoppingTime mode d H thresholds Y U ⟨n + 1, hn⟩ ⁻¹' s_set =
        ⋃ x ∈ s_set, mpbPassSystemStoppingTime mode d H thresholds Y U ⟨n + 1, hn⟩ ⁻¹' {x} := by
      ext ω; simp
    rw [hs_union]
    refine MeasurableSet.biUnion (Set.to_countable s_set) fun x _ ↦ ?_
    have heq : mpbPassSystemStoppingTime mode d H thresholds Y U ⟨n + 1, hn⟩ ⁻¹' {x} =
        ((mpbPassSystemStoppingTimeAux mode d H thresholds Y U n (Nat.lt_of_succ_lt hn) ⁻¹' {⊤}) ∩
          (if x = ⊤ then Set.univ else ∅)) ∪
        ⋃ r₀ : ℕ,
          {ω | mpbPassSystemStoppingTimeAux mode d H thresholds Y U n (Nat.lt_of_succ_lt hn) ω =
            (r₀ : WithTop ℕ)} ∩
          {ω | mpbSystemPassStoppingTimeByMode mode (d ⟨n + 1, hn⟩) H r₀
            (thresholds ⟨n + 1, hn⟩) Y U ω = x} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq, mpbPassSystemStoppingTime,
        mpbPassSystemStoppingTimeAux]
      cases hst :
          mpbPassSystemStoppingTimeAux mode d H thresholds Y U n (Nat.lt_of_succ_lt hn) ω with
      | top => by_cases hx : x = ⊤ <;> simp [hx, eq_comm]
      | coe r₀ =>
        simp only [WithTop.coe_ne_top, false_and, false_or]
        exact ⟨fun h ↦ ⟨r₀, rfl, h⟩, fun ⟨i, hi, h⟩ ↦ WithTop.coe_injective hi ▸ h⟩
    rw [heq]
    refine (((measurableSet_singleton ⊤).preimage hprev).inter
        (by split_ifs <;> simp)).union
      (MeasurableSet.iUnion fun r₀ ↦
        ((measurableSet_singleton (r₀ : WithTop ℕ)).preimage hprev).inter
          ((measurableSet_singleton x).preimage
            (measurable_mpbSystemPassStoppingTimeByMode mode (d ⟨n + 1, hn⟩) H r₀
              (thresholds ⟨n + 1, hn⟩) hY hU)))

/-- Measurability of `mpbPassDeclaredFeasible mode d H thresholds Y U u ℓ m`. -/
theorem measurableSet_mpbPassDeclaredFeasible {Ω : Type*} [MeasurableSpace Ω] {w s : ℕ}
    (mode : MPBHeuristicMode) (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) {Y : Fin s → ℕ → Ω → ℤ}
    {U : ℕ → Ω → ℝ} (hY : ∀ ℓ n, Measurable (Y ℓ n)) (hU : ∀ n, Measurable (U n))
    (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) :
    MeasurableSet (mpbPassDeclaredFeasible mode d H thresholds Y U u ℓ m) := by
  by_cases h0 : u.1 = 0
  · simp only [mpbPassDeclaredFeasible, ite_eq_left h0]
    exact measurableSet_berfDeclaredFeasible (H ℓ) (hY ℓ) hU (thresholds u ℓ m)
  · have hk : u.1 - 1 < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.2
    have heq : mpbPassDeclaredFeasible mode d H thresholds Y U u ℓ m =
        ⋃ r₀ : ℕ, {ω | mpbPassSystemStoppingTime mode d H thresholds Y U ⟨u.1 - 1, hk⟩ ω =
            (r₀ : WithTop ℕ)} ∩
          berfPassDeclaredFeasible mode (H ℓ) r₀ (Y ℓ) U (thresholds u ℓ m) := by
      ext ω; simp [mpbPassDeclaredFeasible, h0]
    exact heq ▸ MeasurableSet.iUnion fun r₀ ↦
      ((measurableSet_singleton (r₀ : WithTop ℕ)).preimage
        (measurable_mpbPassSystemStoppingTime mode d H thresholds hY hU ⟨u.1 - 1, hk⟩)).inter
        (measurableSet_berfPassDeclaredFeasible mode (H ℓ) r₀ (hY ℓ) hU _)

/-- Measurability of `mpbPassDeclaredInfeasible mode d H thresholds Y U u ℓ m`. -/
theorem measurableSet_mpbPassDeclaredInfeasible {Ω : Type*} [MeasurableSpace Ω] {w s : ℕ}
    (mode : MPBHeuristicMode) (d : Fin w → Fin s → ℕ) (H : Fin s → ℕ)
    (thresholds : (u : Fin w) → (ℓ : Fin s) → Fin (d u ℓ) → ℝ) {Y : Fin s → ℕ → Ω → ℤ}
    {U : ℕ → Ω → ℝ} (hY : ∀ ℓ n, Measurable (Y ℓ n)) (hU : ∀ n, Measurable (U n))
    (u : Fin w) (ℓ : Fin s) (m : Fin (d u ℓ)) :
    MeasurableSet (mpbPassDeclaredInfeasible mode d H thresholds Y U u ℓ m) := by
  by_cases h0 : u.1 = 0
  · simp only [mpbPassDeclaredInfeasible, ite_eq_left h0]
    exact measurableSet_berfDeclaredInfeasible (H ℓ) (hY ℓ) hU (thresholds u ℓ m)
  · have hk : u.1 - 1 < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.2
    have heq : mpbPassDeclaredInfeasible mode d H thresholds Y U u ℓ m =
        ⋃ r₀ : ℕ, {ω | mpbPassSystemStoppingTime mode d H thresholds Y U ⟨u.1 - 1, hk⟩ ω =
            (r₀ : WithTop ℕ)} ∩
          berfPassDeclaredInfeasible mode (H ℓ) r₀ (Y ℓ) U (thresholds u ℓ m) := by
      ext ω; simp [mpbPassDeclaredInfeasible, h0]
    exact heq ▸ MeasurableSet.iUnion fun r₀ ↦
      ((measurableSet_singleton (r₀ : WithTop ℕ)).preimage
        (measurable_mpbPassSystemStoppingTime mode d H thresholds hY hU ⟨u.1 - 1, hk⟩)).inter
        (measurableSet_berfPassDeclaredInfeasible mode (H ℓ) r₀ (hY ℓ) hU _)

end MultiPassSequential

end Papers.arxiv_2605_27237

end
