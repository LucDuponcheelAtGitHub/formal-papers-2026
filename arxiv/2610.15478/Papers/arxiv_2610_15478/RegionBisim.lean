module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.PartialRun
public import Papers.arxiv_2610_15478.RegionGraph
public import Papers.arxiv_2610_15478.SlotInvariance
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Region-Graph Characterizations of Weak ET-Opacity

This module combines unit-slot invariance (`SlotInvariance.lean`) with soundness and completeness
of the region-graph simulation (`PartialRun.lean`) to obtain finite decision characterizations
for both uncontrolled and controlled weak ET-opacity of a well-formed `ConcreteTA`:

1. **General strategy bisimulation (`weaklyETOpaqueUnder_iff_region`)**: weak ET-opacity under a
   sequential strategy `σ` holds iff every integer-time set `stratPostSet A hw σ n` and every
   open-interval run `runOpenList` satisfies weak opacity.
2. **Uncontrolled `coNEXP` counterexample bound (`not_weaklyETOpaque_iff_regionCounterexample`)**:
   the uncontrolled one-unit-time region operator `unitStep` is linear over Boolean vectors and
   represented by the `stateCount A × stateCount A` Boolean matrix `unitMatrix A hL`. Non-opacity
   is equivalent to the existence of `n < 2 ^ stateCount A` whose unit-step vector fails
   `slotOpaque`.
3. **Controlled `EXPSPACE` Büchi-lasso characterization (`existsWeakStrategy_iff_beliefLasso`)**:
   a weakly ET-opaque sequential strategy exists iff the finite `BeliefState A` graph
   (cardinality `≤ 2 ^ (4 + stateCount A)`) has a phase-0 state `b` reachable from `initBelief`
   in `≤ 2 ^ (4 + stateCount A)` steps that can reach itself in `1 ≤ k ≤ 2 ^ (4 + stateCount A)`
   steps.
-/

open scoped NNReal

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: Region-graph bisimulation for `WeaklyETOpaqueUnder` -/

private lemma hasPrivFinal_stratPostSet_iff {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    hasPrivFinal A (numLocs_pos_of_wellFormed hw) (stratPostSet A hw σ n) = true ↔
      (n : ℝ≥0) ∈ privDurationsUnder (A.toTA hw) σ := by
  have hL := numLocs_pos_of_wellFormed hw
  constructor
  · intro h
    simp only [hasPrivFinal_def, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨u, _, ⟨huS, husp⟩, hfin⟩ := h
    obtain ⟨ρ, htm, hcomp, hloc, _, hsp⟩ := (stratSets_sound hw σ n).2.1 u huS
    have hfin' : ρ.curConfig.loc ∈ (A.toTA hw).final := by
      rw [hloc]; simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin
    refine ⟨ρ.toRun hfin', ?_, (ρ.toRun_isPrivate hfin').mpr (hsp.mp husp),
      by rw [ρ.toRun_duration hfin']; exact htm⟩
    exact PartialRun.toRun_isCompatible hcomp hfin'
  · rintro ⟨ρ, hcomp, hpriv, hdur⟩
    obtain ⟨u, huS, hloc, hsp⟩ := (stratSets_complete hw σ ρ hcomp).1 n hdur
    simp only [hasPrivFinal_def, List.any_eq_true, Bool.and_eq_true]
    refine ⟨u, mem_allStates hL u, ⟨huS, hsp.mpr hpriv⟩, ?_⟩
    rw [hloc]
    have hfin := ρ.final_last
    simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin

private lemma hasPubFinal_stratPostSet_iff {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    hasPubFinal A (numLocs_pos_of_wellFormed hw) (stratPostSet A hw σ n) = true ↔
      (n : ℝ≥0) ∈ pubDurationsUnder (A.toTA hw) σ := by
  have hL := numLocs_pos_of_wellFormed hw
  constructor
  · intro h
    simp only [hasPubFinal_def, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨u, _, ⟨huS, husp⟩, hfin⟩ := h
    obtain ⟨ρ, htm, hcomp, hloc, _, hsp⟩ := (stratSets_sound hw σ n).2.1 u huS
    have hfin' : ρ.curConfig.loc ∈ (A.toTA hw).final := by
      rw [hloc]; simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin
    refine ⟨ρ.toRun hfin', PartialRun.toRun_isCompatible hcomp hfin', ?_,
      by rw [ρ.toRun_duration hfin']; exact htm⟩
    intro hpriv
    have := hsp.mpr ((ρ.toRun_isPrivate hfin').mp hpriv)
    rw [husp] at this; cases this
  · rintro ⟨ρ, hcomp, hpub, hdur⟩
    obtain ⟨u, huS, hloc, hsp⟩ := (stratSets_complete hw σ ρ hcomp).1 n hdur
    simp only [hasPubFinal_def, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨u, mem_allStates hL u, ⟨huS, ?_⟩, ?_⟩
    · cases hspu : u.sp with
      | false => rfl
      | true => exact (hpub (hsp.mp hspu)).elim
    · rw [hloc]
      have hfin := ρ.final_last
      simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin

private lemma hasPrivFinal_stratOpenStage_iff {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    (∃ j < (σ.atOpen n).length,
      hasPrivFinal A (numLocs_pos_of_wellFormed hw) (stratOpenStage A hw σ n j) = true) ↔
    (∃ t : ℝ≥0, (n : ℝ≥0) < t ∧ t < ((n + 1 : ℕ) : ℝ≥0) ∧
      t ∈ privDurationsUnder (A.toTA hw) σ) := by
  have hL := numLocs_pos_of_wellFormed hw
  constructor
  · rintro ⟨j, hj, h⟩
    simp only [hasPrivFinal_def, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨u, _, ⟨huS, husp⟩, hfin⟩ := h
    obtain ⟨ρ, hlo, hhi, hcomp, hloc, _, hsp⟩ := (stratSets_sound hw σ n).2.2 j hj u huS
    have hfin' : ρ.curConfig.loc ∈ (A.toTA hw).final := by
      rw [hloc]; simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin
    refine ⟨ρ.curTime, hlo, hhi, ρ.toRun hfin', PartialRun.toRun_isCompatible hcomp hfin',
      (ρ.toRun_isPrivate hfin').mpr (hsp.mp husp), ρ.toRun_duration hfin'⟩
  · rintro ⟨t, hlo, hhi, ρ, hcomp, hpriv, hdur⟩
    obtain ⟨j, hj, u, huS, hloc, hsp⟩ :=
      (stratSets_complete hw σ ρ hcomp).2 n (hdur.symm ▸ hlo) (hdur.symm ▸ hhi)
    refine ⟨j, hj, ?_⟩
    simp only [hasPrivFinal_def, List.any_eq_true, Bool.and_eq_true]
    refine ⟨u, mem_allStates hL u, ⟨huS, hsp.mpr hpriv⟩, ?_⟩
    rw [hloc]
    have hfin := ρ.final_last
    simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin

private lemma hasPubFinal_stratOpenStage_iff {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) (n : ℕ) :
    (∃ j < (σ.atOpen n).length,
      hasPubFinal A (numLocs_pos_of_wellFormed hw) (stratOpenStage A hw σ n j) = true) ↔
    (∃ t : ℝ≥0, (n : ℝ≥0) < t ∧ t < ((n + 1 : ℕ) : ℝ≥0) ∧
      t ∈ pubDurationsUnder (A.toTA hw) σ) := by
  have hL := numLocs_pos_of_wellFormed hw
  constructor
  · rintro ⟨j, hj, h⟩
    simp only [hasPubFinal_def, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨u, _, ⟨huS, husp⟩, hfin⟩ := h
    obtain ⟨ρ, hlo, hhi, hcomp, hloc, _, hsp⟩ := (stratSets_sound hw σ n).2.2 j hj u huS
    have hfin' : ρ.curConfig.loc ∈ (A.toTA hw).final := by
      rw [hloc]; simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin
    refine ⟨ρ.curTime, hlo, hhi, ρ.toRun hfin', PartialRun.toRun_isCompatible hcomp hfin',
      ?_, ρ.toRun_duration hfin'⟩
    intro hpriv
    have := hsp.mpr ((ρ.toRun_isPrivate hfin').mp hpriv)
    rw [husp] at this; cases this
  · rintro ⟨t, hlo, hhi, ρ, hcomp, hpub, hdur⟩
    obtain ⟨j, hj, u, huS, hloc, hsp⟩ :=
      (stratSets_complete hw σ ρ hcomp).2 n (hdur.symm ▸ hlo) (hdur.symm ▸ hhi)
    refine ⟨j, hj, ?_⟩
    simp only [hasPubFinal_def, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨u, mem_allStates hL u, ⟨huS, ?_⟩, ?_⟩
    · cases hspu : u.sp with
      | false => rfl
      | true => exact (hpub (hsp.mp hspu)).elim
    · rw [hloc]
      have hfin := ρ.final_last
      simpa [ConcreteTA.toTA_def, List.contains_eq_mem] using hfin

/-- **Region-graph characterization of weak ET-opacity under any sequential strategy `σ`**:
`A.toTA hw` is weakly ET-opaque under `σ` iff for every integer `n`, both the integer-time set
`stratPostSet A hw σ n` and the open-interval execution `runOpenList` are weakly opaque. -/
theorem weaklyETOpaqueUnder_iff_region {A : ConcreteTA} (hw : A.WellFormed)
    (σ : SequentialStrategy (Fin A.numActions)) :
    WeaklyETOpaqueUnder (A.toTA hw) σ ↔
      ∀ n : ℕ,
        isOpaqueSet A (numLocs_pos_of_wellFormed hw) (stratPostSet A hw σ n) = true ∧
        let res := runOpenList A (numLocs_pos_of_wellFormed hw)
          (enterOpen A (numLocs_pos_of_wellFormed hw) (stratPostSet A hw σ n))
          ((σ.atOpen n).map actSetToPred)
        (res.2.1 = true → res.2.2 = true) := by
  rw [weaklyETOpaqueUnder_iff_slots]
  refine forall_congr' fun n ↦ ?_
  have hspec := runOpenList_stratOpenStage_spec hw σ n
  have hpriv_nat := hasPrivFinal_stratPostSet_iff hw σ n
  have hpub_nat := hasPubFinal_stratPostSet_iff hw σ n
  have hpriv_open := hasPrivFinal_stratOpenStage_iff hw σ n
  have hpub_open := hasPubFinal_stratOpenStage_iff hw σ n
  constructor
  · rintro ⟨hnat, hopen⟩
    refine ⟨?_, fun hp ↦ hspec.2.2.mpr (hpub_open.mpr (hopen (hpriv_open.mp (hspec.2.1.mp hp))))⟩
    simp only [isOpaqueSet_def, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hp : hasPrivFinal A (numLocs_pos_of_wellFormed hw) (stratPostSet A hw σ n) = true
    · exact Or.inr (hpub_nat.mpr (hnat (hpriv_nat.mp hp)))
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  · rintro ⟨hnat, hopen⟩
    refine ⟨fun hp ↦ ?_, fun hp ↦
      hpub_open.mp (hspec.2.2.mp (hopen (hspec.2.1.mpr (hpriv_open.mpr hp))))⟩
    have hp' := hpriv_nat.mpr hp
    simp only [isOpaqueSet_def, Bool.or_eq_true, Bool.not_eq_true'] at hnat
    rcases hnat with hfalse | hpub
    · rw [hp'] at hfalse; cases hfalse
    · exact hpub_nat.mp hpub

/-! ### Part 2: Uncontrolled Boolean-matrix characterization (`coNEXP` bound) -/

/-- Action predicate permitting all actions (for uncontrolled automata). -/
@[expose] def allAct : ℕ → Bool := fun _ ↦ true

/-- Uncontrolled post-discrete set at integer time `n` from pre-set `S`. -/
@[expose] def uncontrolledPost (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) : RegionState A → Bool :=
  closeDiscrete A hL allAct S

/-- Uncontrolled open-interval set during `(n, n + 1)` from pre-set `S`. -/
@[expose] def uncontrolledOpen (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) : RegionState A → Bool :=
  closeOpen A hL allAct (enterOpen A hL (uncontrolledPost A hL S))

/-- Uncontrolled one-unit-time region-set transition from integer time `n` to `n + 1`. -/
@[expose] def unitStep (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) : RegionState A → Bool :=
  leaveOpen A hL (uncontrolledOpen A hL S)

/-- Weak opacity of both `{n}` and `(n, n + 1)` starting from uncontrolled integer pre-set `S`. -/
@[expose] def slotOpaque (A : ConcreteTA) (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) : Bool :=
  isOpaqueSet A hL (uncontrolledPost A hL S) && isOpaqueSet A hL (uncontrolledOpen A hL S)

/-- Singleton set `{u}` on `RegionState A`. -/
@[expose] def singletonState {A : ConcreteTA} (u : RegionState A) : RegionState A → Bool :=
  fun x ↦ decide (x = u)

/-- Boolean transition matrix for one uncontrolled unit-time step (`u ↦ v`). -/
@[expose] def unitMatrix (A : ConcreteTA) (hL : 0 < A.numLocs)
    (u v : RegionState A) : Bool :=
  unitStep A hL (singletonState u) v

/-- Boolean matrix multiplication on `RegionState A`. -/
@[expose] def boolMatMul (A : ConcreteTA) (hL : 0 < A.numLocs)
    (M₁ M₂ : RegionState A → RegionState A → Bool) (u w : RegionState A) : Bool :=
  (allStates A hL).any fun v ↦ M₁ u v && M₂ v w

/-- Identity Boolean matrix on `RegionState A`. -/
@[expose] def boolMatId {A : ConcreteTA} (u v : RegionState A) : Bool :=
  decide (u = v)

/-- `n`-th Boolean matrix power of `M` on `RegionState A`. -/
@[expose] def boolMatPow (A : ConcreteTA) (hL : 0 < A.numLocs)
    (M : RegionState A → RegionState A → Bool) : ℕ → RegionState A → RegionState A → Bool
  | 0 => boolMatId
  | n + 1 => boolMatMul A hL (boolMatPow A hL M n) M

private lemma discreteEdge_actSetToPred_univ {A : ConcreteTA} (hw : A.WellFormed) :
    discreteEdge A (actSetToPred (Set.univ : Set (Fin A.numActions))) = discreteEdge A allAct := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp only [discreteEdge_def, Bool.and_eq_true, List.any_eq_true]
  refine and_congr_right fun _ ↦ exists_congr fun ce ↦ and_congr_right fun hce ↦ ?_
  have hact : actionAllowed (actSetToPred (Set.univ : Set (Fin A.numActions))) ce.action =
      actionAllowed allAct ce.action := by
    cases ha : ce.action with
    | none => rfl
    | some a =>
      have hlt : a < A.numActions := by
        have hwf := hw
        simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
          List.all_eq_true] at hwf
        have hce' := hwf.1.2 ce hce
        simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, ha, Option.all_some,
          decide_eq_true_eq] at hce'
        exact hce'.1.2
      simp [actionAllowed_def, actSetToPred_def, allAct, hlt]
  rw [hact]

private lemma closeDiscrete_actSetToPred_univ {A : ConcreteTA} (hw : A.WellFormed) :
    closeDiscrete A (numLocs_pos_of_wellFormed hw)
      (actSetToPred (Set.univ : Set (Fin A.numActions))) =
    closeDiscrete A (numLocs_pos_of_wellFormed hw) allAct := by
  have heq : discreteStep A (numLocs_pos_of_wellFormed hw)
      (actSetToPred (Set.univ : Set (Fin A.numActions))) =
      discreteStep A (numLocs_pos_of_wellFormed hw) allAct := by
    funext S v; simp only [discreteStep_def, discreteEdge_actSetToPred_univ hw]
  funext S; simp only [closeDiscrete_def, heq]

private lemma closeOpen_actSetToPred_univ {A : ConcreteTA} (hw : A.WellFormed) :
    closeOpen A (numLocs_pos_of_wellFormed hw)
      (actSetToPred (Set.univ : Set (Fin A.numActions))) =
    closeOpen A (numLocs_pos_of_wellFormed hw) allAct := by
  have heq : openStep A (numLocs_pos_of_wellFormed hw)
      (actSetToPred (Set.univ : Set (Fin A.numActions))) =
      openStep A (numLocs_pos_of_wellFormed hw) allAct := by
    funext S v; simp only [openStep_def, discreteEdge_actSetToPred_univ hw]
  funext S; simp only [closeOpen_def, heq]

private lemma closeDiscrete_linear {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (v : RegionState A) :
    closeDiscrete A hL B S v = true ↔
      ∃ u : RegionState A, S u = true ∧ closeDiscrete A hL B (singletonState u) v = true := by
  constructor
  · intro hv
    refine closeDiscrete_ind hL B S
      (fun x ↦ ∃ u, S u = true ∧ closeDiscrete A hL B (singletonState u) x = true)
      (fun u hu ↦ ⟨u, hu, closeDiscrete_refl hL B _ (by simp [singletonState])⟩)
      (fun x y ⟨u, hu, hux⟩ he ↦ ⟨u, hu, closeDiscrete_step hL B _ hux he⟩) v hv
  · rintro ⟨u, hu, huv⟩
    refine closeDiscrete_ind hL B (singletonState u) (fun x ↦ closeDiscrete A hL B S x = true)
      (fun x hx ↦ by
        simp only [singletonState, decide_eq_true_eq] at hx
        subst hx; exact closeDiscrete_refl hL B S hu)
      (fun x y hx he ↦ closeDiscrete_step hL B S hx he) v huv

private lemma closeOpen_linear {A : ConcreteTA} (hL : 0 < A.numLocs) (B : ℕ → Bool)
    (S : RegionState A → Bool) (v : RegionState A) :
    closeOpen A hL B S v = true ↔
      ∃ u : RegionState A, S u = true ∧ closeOpen A hL B (singletonState u) v = true := by
  constructor
  · intro hv
    refine closeOpen_ind hL B S
      (fun x ↦ ∃ u, S u = true ∧ closeOpen A hL B (singletonState u) x = true)
      (fun u hu ↦ ⟨u, hu, closeOpen_refl hL B _ (by simp [singletonState])⟩)
      (fun x y ⟨u, hu, hux⟩ he ↦ ⟨u, hu, closeOpen_step_discrete hL B _ hux he⟩)
      (fun x y ⟨u, hu, hux⟩ he ↦ ⟨u, hu, closeOpen_step_delay hL B _ hux he⟩) v hv
  · rintro ⟨u, hu, huv⟩
    refine closeOpen_ind hL B (singletonState u) (fun x ↦ closeOpen A hL B S x = true)
      (fun x hx ↦ by
        simp only [singletonState, decide_eq_true_eq] at hx
        subst hx; exact closeOpen_refl hL B S hu)
      (fun x y hx he ↦ closeOpen_step_discrete hL B S hx he)
      (fun x y hx he ↦ closeOpen_step_delay hL B S hx he) v huv

private lemma enterOpen_linear {A : ConcreteTA} (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) (v : RegionState A) :
    enterOpen A hL S v = true ↔
      ∃ u : RegionState A, S u = true ∧ enterOpen A hL (singletonState u) v = true := by
  simp only [enterOpen_def, List.any_eq_true, Bool.and_eq_true, singletonState, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hSu, he⟩
    exact ⟨u, hSu, u, hu, rfl, he⟩
  · rintro ⟨u, hSu, x, hx, rfl, he⟩
    exact ⟨x, hx, hSu, he⟩

private lemma leaveOpen_linear {A : ConcreteTA} (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) (v : RegionState A) :
    leaveOpen A hL S v = true ↔
      ∃ u : RegionState A, S u = true ∧ leaveOpen A hL (singletonState u) v = true := by
  simp only [leaveOpen_def, List.any_eq_true, Bool.and_eq_true, singletonState, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hSu, he⟩
    exact ⟨u, hSu, u, hu, rfl, he⟩
  · rintro ⟨u, hSu, x, hx, rfl, he⟩
    exact ⟨x, hx, hSu, he⟩

/-- `unitStep` is exact Boolean matrix-vector multiplication by `unitMatrix`. -/
theorem unitStep_iff_unitMatrix {A : ConcreteTA} (hL : 0 < A.numLocs)
    (S : RegionState A → Bool) (v : RegionState A) :
    unitStep A hL S v = true ↔ ∃ u : RegionState A, S u = true ∧ unitMatrix A hL u v = true := by
  simp only [unitStep, uncontrolledOpen, uncontrolledPost, unitMatrix]
  rw [leaveOpen_linear hL]
  constructor
  · rintro ⟨x3, hx3, h3v⟩
    rw [closeOpen_linear hL] at hx3
    obtain ⟨x2, hx2, h23⟩ := hx3
    rw [enterOpen_linear hL] at hx2
    obtain ⟨x1, hx1, h12⟩ := hx2
    rw [closeDiscrete_linear hL] at hx1
    obtain ⟨u, hSu, hu1⟩ := hx1
    refine ⟨u, hSu, ?_⟩
    rw [leaveOpen_linear hL]
    refine ⟨x3, ?_, h3v⟩
    rw [closeOpen_linear hL]
    refine ⟨x2, ?_, h23⟩
    rw [enterOpen_linear hL]
    exact ⟨x1, hu1, h12⟩
  · rintro ⟨u, hSu, huv⟩
    rw [leaveOpen_linear hL] at huv
    obtain ⟨x3, hx3, h3v⟩ := huv
    rw [closeOpen_linear hL] at hx3
    obtain ⟨x2, hx2, h23⟩ := hx3
    rw [enterOpen_linear hL] at hx2
    obtain ⟨x1, hx1, h12⟩ := hx2
    refine ⟨x3, ?_, h3v⟩
    rw [closeOpen_linear hL]
    refine ⟨x2, ?_, h23⟩
    rw [enterOpen_linear hL]
    refine ⟨x1, ?_, h12⟩
    rw [closeDiscrete_linear hL]
    exact ⟨u, hSu, hx1⟩

/-- Iterating `unitStep` `n` times from `{u₀}` equals the `u₀`-row of
`boolMatPow (unitMatrix) n`. -/
theorem unitStep_iterate_initSet {A : ConcreteTA} (hw : A.WellFormed) (n : ℕ) :
    (unitStep A (numLocs_pos_of_wellFormed hw))^[n] (initSet A hw) =
      boolMatPow A (numLocs_pos_of_wellFormed hw)
        (unitMatrix A (numLocs_pos_of_wellFormed hw)) n (initRegionState A hw) := by
  have hL := numLocs_pos_of_wellFormed hw
  induction n with
  | zero =>
    funext v
    simp only [Function.iterate_zero_apply, initSet_def, boolMatPow, boolMatId, eq_comm]
  | succ n ih =>
    funext v
    rw [Function.iterate_succ_apply', ih]
    apply Bool.eq_iff_iff.mpr
    rw [unitStep_iff_unitMatrix hL]
    simp only [boolMatPow, boolMatMul, List.any_eq_true, Bool.and_eq_true]
    exact ⟨fun ⟨u, hu, hv⟩ ↦ ⟨u, mem_allStates hL u, hu, hv⟩, fun ⟨u, _, hu, hv⟩ ↦ ⟨u, hu, hv⟩⟩

/-- **Uncontrolled finite counterexample characterization**: a well-formed `ConcreteTA` fails weak
ET-opacity iff there exists `n < 2 ^ stateCount A` such that the `n`-th power of `unitMatrix`
applied to `initRegionState A hw` violates `slotOpaque`. -/
theorem not_weaklyETOpaque_iff_regionCounterexample {A : ConcreteTA} (hw : A.WellFormed) :
    ¬ WeaklyETOpaque (A.toTA hw) ↔
      ∃ n < 2 ^ stateCount A,
        slotOpaque A (numLocs_pos_of_wellFormed hw)
          (boolMatPow A (numLocs_pos_of_wellFormed hw)
            (unitMatrix A (numLocs_pos_of_wellFormed hw)) n (initRegionState A hw)) = false := by
  have hL := numLocs_pos_of_wellFormed hw
  let σ : SequentialStrategy (Fin A.numActions) :=
    { atNat := fun _ ↦ Set.univ
      atOpen := fun _ ↦ [Set.univ]
      atOpen_nonempty := fun _ ↦ by simp }
  have hcomp : ∀ ρ : Run (A.toTA hw), ρ.IsCompatible σ := by
    intro ρ
    rw [Run.isCompatible_iff_exists_monotone]
    exact ⟨fun _ _ _ _ _ ↦ Set.mem_univ _, fun _ ↦ ⟨fun _ ↦ ⟨0, by simp [σ]⟩,
      fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ Set.mem_univ _⟩⟩
  have hweak : WeaklyETOpaque (A.toTA hw) ↔ WeaklyETOpaqueUnder (A.toTA hw) σ := by
    have h1 : privDurationsUnder (A.toTA hw) σ = privDurations (A.toTA hw) := by
      ext d; simp [privDurationsUnder_def, privDurations_def, hcomp]
    have h2 : pubDurationsUnder (A.toTA hw) σ = pubDurations (A.toTA hw) := by
      ext d; simp [pubDurationsUnder_def, pubDurations_def, hcomp]
    simp [WeaklyETOpaque_def, WeaklyETOpaqueUnder_def, h1, h2]
  have hpre_eq : ∀ n : ℕ,
      stratPreSet A hw σ n = (unitStep A hL)^[n] (initSet A hw) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      simp only [stratPreSet_succ, σ, List.map_cons, List.map_nil, runOpenList_cons,
        List.foldl_nil, unitStep, uncontrolledOpen, uncontrolledPost,
        closeDiscrete_actSetToPred_univ hw, closeOpen_actSetToPred_univ hw]
  have hslot_iff : ∀ n : ℕ,
      (isOpaqueSet A hL (stratPostSet A hw σ n) = true ∧
        let res := runOpenList A hL (enterOpen A hL (stratPostSet A hw σ n))
          ((σ.atOpen n).map actSetToPred)
        (res.2.1 = true → res.2.2 = true)) ↔
      slotOpaque A hL ((unitStep A hL)^[n] (initSet A hw)) = true := by
    intro n
    have hpost : stratPostSet A hw σ n =
        uncontrolledPost A hL ((unitStep A hL)^[n] (initSet A hw)) := by
      simp only [stratPostSet_def, σ, hpre_eq n, uncontrolledPost,
        closeDiscrete_actSetToPred_univ hw]
    have hopen : runOpenList A hL (enterOpen A hL (stratPostSet A hw σ n))
        ((σ.atOpen n).map actSetToPred) =
        (uncontrolledOpen A hL ((unitStep A hL)^[n] (initSet A hw)),
         hasPrivFinal A hL (uncontrolledOpen A hL ((unitStep A hL)^[n] (initSet A hw))),
         hasPubFinal A hL (uncontrolledOpen A hL ((unitStep A hL)^[n] (initSet A hw)))) := by
      simp only [σ, List.map_cons, List.map_nil, runOpenList_cons, List.foldl_nil,
        hpost, uncontrolledOpen, closeOpen_actSetToPred_univ hw]
    rw [hopen, hpost]
    simp only [slotOpaque, Bool.and_eq_true, isOpaqueSet_def, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases hp :
          hasPrivFinal A hL (uncontrolledOpen A hL ((unitStep A hL)^[n] (initSet A hw))) = true
      · exact Or.inr (h2 hp)
      · exact Or.inl (Bool.eq_false_iff.mpr hp)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hp ↦ ?_⟩
      rcases h2 with hfalse | hpub
      · rw [hp] at hfalse; cases hfalse
      · exact hpub
  rw [hweak, weaklyETOpaqueUnder_iff_region hw σ]
  simp_rw [hslot_iff, unitStep_iterate_initSet hw]
  push Not
  constructor
  · rintro ⟨n, hn⟩
    -- Pigeonhole on the `n`th iterate: find minimal counterexample `< 2 ^ stateCount A`.
    classical
    let P : ℕ → Prop := fun m ↦
      slotOpaque A hL (boolMatPow A hL (unitMatrix A hL) m (initRegionState A hw)) = false
    have hex : ∃ m, P m := ⟨n, Bool.eq_false_iff.mpr hn⟩
    let m₀ := Nat.find hex
    have hm₀ : P m₀ := Nat.find_spec hex
    refine ⟨m₀, ?_, hm₀⟩
    by_contra hge
    push Not at hge
    let _ : Fintype (RegionState A) := fintypeRegionState A hL
    have hcard_fn : Fintype.card (RegionState A → Bool) = 2 ^ stateCount A := by
      rw [Fintype.card_fun, Fintype.card_bool, card_regionState A hL]
    let f : Fin (2 ^ stateCount A + 1) → (RegionState A → Bool) := fun i ↦
      (unitStep A hL)^[i.val] (initSet A hw)
    have hlt_card : Fintype.card (RegionState A → Bool) <
        Fintype.card (Fin (2 ^ stateCount A + 1)) := by
      rw [hcard_fn, Fintype.card_fin]; omega
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
    -- Since `i < j ≤ 2 ^ stateCount A ≤ m₀` and `f i = f j`, `m₀ - (j - i) < m₀` is also bad.
    have hj_le : j.val ≤ m₀ := le_trans (Nat.lt_succ_iff.mp j.isLt) hge
    let d := j.val - i.val
    have hd_pos : 0 < d := by omega
    have hm_lt : m₀ - d < m₀ := by omega
    have heq_step :
        (unitStep A hL)^[m₀] (initSet A hw) = (unitStep A hL)^[m₀ - d] (initSet A hw) := by
      have hsplit1 : m₀ = (m₀ - j.val) + j.val := by omega
      have hsplit2 : m₀ - d = (m₀ - j.val) + i.val := by omega
      calc (unitStep A hL)^[m₀] (initSet A hw)
          = (unitStep A hL)^[(m₀ - j.val) + j.val] (initSet A hw) := by rw [← hsplit1]
        _ = (unitStep A hL)^[m₀ - j.val] ((unitStep A hL)^[j.val] (initSet A hw)) :=
            Function.iterate_add_apply ..
        _ = (unitStep A hL)^[m₀ - j.val] ((unitStep A hL)^[i.val] (initSet A hw)) :=
            congrArg _ hij.symm
        _ = (unitStep A hL)^[(m₀ - j.val) + i.val] (initSet A hw) :=
            (Function.iterate_add_apply ..).symm
        _ = (unitStep A hL)^[m₀ - d] (initSet A hw) := by rw [← hsplit2]
    have hPm' : P (m₀ - d) := by
      dsimp only [P] at hm₀ ⊢
      rw [← unitStep_iterate_initSet hw] at hm₀ ⊢
      rwa [← heq_step]
    exact Nat.find_min hex hm_lt hPm'
  · rintro ⟨n, _, hn⟩
    exact ⟨n, by simp [hn]⟩

/-! ### Part 3: Controlled `BeliefState` graph and Büchi-lasso characterization -/

/-- Macro-state of the region-graph controller belief automaton:
- `phase = 0`: at integer time `n`, holding `stratPreSet n` (before `σ.atNat n`);
- `phase = 1`: after `σ.atNat n` and `enterOpen`, before `(σ.atOpen n)[0]`;
- `phase = 2`: inside `(n, n + 1)` after stage `j` of `σ.atOpen n`, tracking `(seenPriv, seenPub)`.
-/
structure BeliefState (A : ConcreteTA) where
  /-- Current phase in the unit-interval cycle (`0`, `1`, or `2`). -/
  phase : Fin 3
  /-- Whether a private final state has been seen in the current open interval (phase `2`). -/
  seenPriv : Bool
  /-- Whether a public final state has been seen in the current open interval (phase `2`). -/
  seenPub : Bool
  /-- Current set of reachable region states. -/
  active : RegionState A → Bool

theorem BeliefState.ext {A : ConcreteTA} {b₁ b₂ : BeliefState A}
    (h1 : b₁.phase = b₂.phase) (h2 : b₁.seenPriv = b₂.seenPriv)
    (h3 : b₁.seenPub = b₂.seenPub) (h4 : b₁.active = b₂.active) : b₁ = b₂ := by
  cases b₁; cases b₂; simp_all

/-- Convert a Boolean action-enable predicate on `Fin A.numActions` to `ℕ → Bool`. -/
@[expose] def finActToPred {A : ConcreteTA} (B : Fin A.numActions → Bool) : ℕ → Bool :=
  fun a ↦ if h : a < A.numActions then B ⟨a, h⟩ else false

/-- Initial belief state at integer time `0` before `σ.atNat 0`. -/
@[expose] def initBelief (A : ConcreteTA) (hw : A.WellFormed) : BeliefState A :=
  ⟨0, false, false, initSet A hw⟩

/-- Directed edge in the `BeliefState A` graph:
- `0 → 1`: choose an action subset `B` for `σ.atNat n`, check `isOpaqueSet (closeDiscrete B S)`,
  and advance via `enterOpen`;
- `1 → 2`: choose the first open action subset `B₀`, apply `closeOpen B₀`, record final flags;
- `2 → 2`: choose the next open action subset `B'`, apply `closeOpen B' ∘ advancePos`, accumulate
  final flags;
- `2 → 0`: if `seenPriv → seenPub`, close the open interval via `leaveOpen`. -/
@[expose] def beliefEdge (A : ConcreteTA) (hL : 0 < A.numLocs)
    (b₁ b₂ : BeliefState A) : Prop :=
  (b₁.phase = 0 ∧ b₂.phase = 1 ∧ b₂.seenPriv = false ∧ b₂.seenPub = false ∧
    ∃ B : Fin A.numActions → Bool,
      let Spost := closeDiscrete A hL (finActToPred B) b₁.active
      isOpaqueSet A hL Spost = true ∧ b₂.active = enterOpen A hL Spost) ∨
  (b₁.phase = 1 ∧ b₂.phase = 2 ∧
    ∃ B : Fin A.numActions → Bool,
      let S0 := closeOpen A hL (finActToPred B) b₁.active
      b₂.active = S0 ∧
      b₂.seenPriv = hasPrivFinal A hL S0 ∧
      b₂.seenPub = hasPubFinal A hL S0) ∨
  (b₁.phase = 2 ∧ b₂.phase = 2 ∧
    ∃ B : Fin A.numActions → Bool,
      let S' := closeOpen A hL (finActToPred B) (advancePos A hL b₁.active)
      b₂.active = S' ∧
      b₂.seenPriv = (b₁.seenPriv || hasPrivFinal A hL S') ∧
      b₂.seenPub = (b₁.seenPub || hasPubFinal A hL S')) ∨
  (b₁.phase = 2 ∧ b₂.phase = 0 ∧
    (b₁.seenPriv = true → b₁.seenPub = true) ∧
    b₂.seenPriv = false ∧ b₂.seenPub = false ∧
    b₂.active = leaveOpen A hL b₁.active)

/-- Exact-length `k`-step reachability in a directed graph `R`. -/
inductive PathOfLen {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | zero (x : α) : PathOfLen R 0 x x
  | succ {k : ℕ} {x y z : α} : R x y → PathOfLen R k y z → PathOfLen R (k + 1) x z

private lemma pathOfLen_trans {α : Type*} {R : α → α → Prop} {k₁ k₂ : ℕ} {x y z : α}
    (p : PathOfLen R k₁ x y) (q : PathOfLen R k₂ y z) : PathOfLen R (k₁ + k₂) x z := by
  induction p with
  | zero _ => simpa using q
  | succ h _ ih => rw [Nat.succ_add]; exact PathOfLen.succ h (ih q)

/-- Explicit finite equivalence for `BeliefState A`, showing
`|BeliefState A| ≤ 2 ^ (4 + stateCount A)`. -/
@[implicit_reducible] noncomputable def fintypeBeliefState (A : ConcreteTA) (hL : 0 < A.numLocs) :
    Fintype (BeliefState A) :=
  let _ : Fintype (RegionState A) := fintypeRegionState A hL
  Fintype.ofEquiv (Fin 3 × Bool × Bool × (RegionState A → Bool))
    { toFun := fun ⟨p, sp, sq, S⟩ ↦ ⟨p, sp, sq, S⟩
      invFun := fun b ↦ ⟨b.phase, b.seenPriv, b.seenPub, b.active⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

theorem card_beliefState_le (A : ConcreteTA) (hL : 0 < A.numLocs) :
    @Fintype.card (BeliefState A) (fintypeBeliefState A hL) ≤ 2 ^ (4 + stateCount A) := by
  let _ : Fintype (RegionState A) := fintypeRegionState A hL
  let _ : Fintype (BeliefState A) := fintypeBeliefState A hL
  have hcard : Fintype.card (BeliefState A) = 12 * 2 ^ stateCount A := by
    have h1 := Fintype.card_congr
      { toFun := fun b : BeliefState A ↦ (b.phase, b.seenPriv, b.seenPub, b.active)
        invFun := fun ⟨p, sp, sq, S⟩ ↦ ⟨p, sp, sq, S⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    rw [h1, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, card_regionState A hL]
    ring
  rw [hcard, pow_add]
  have h12 : 12 ≤ 2 ^ 4 := by norm_num
  exact Nat.mul_le_mul_right _ h12

/-- Shortest-path bounding: if `PathOfLen R k x y` holds in a finite graph with `N` vertices, then
`PathOfLen R k' x y` holds for some `k' < N` (and if `k > 0`, for some `1 ≤ k' ≤ N`). -/
private lemma pathOfLen_shorten {α : Type*} [Fintype α] {R : α → α → Prop} {k : ℕ} {x y : α}
    (hp : PathOfLen R k x y) :
    (∃ k' < Fintype.card α, PathOfLen R k' x y) ∧
    (0 < k → ∃ k', 1 ≤ k' ∧ k' ≤ Fintype.card α ∧ PathOfLen R k' x y) := by
  classical
  have hsub : ∀ {m : ℕ} {u v : α} (p : PathOfLen R m u v),
      ∀ i ≤ m, ∃ w : α, PathOfLen R i u w ∧ PathOfLen R (m - i) w v := by
    intro m u v p
    induction p with
    | zero x =>
      intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0; exact ⟨x, PathOfLen.zero x, PathOfLen.zero x⟩
    | @succ m' u w v hstep p' ih =>
      intro i hi
      cases i with
      | zero => exact ⟨u, PathOfLen.zero u, PathOfLen.succ hstep p'⟩
      | succ i' =>
        obtain ⟨z, p1, p2⟩ := ih i' (Nat.le_of_succ_le_succ hi)
        exact ⟨z, PathOfLen.succ hstep p1, by simpa [Nat.succ_sub_succ] using p2⟩
  -- Minimize `k` over all paths `x →* y` (for part 1) and over all `k ≥ 1` (for part 2).
  constructor
  · have hex : ∃ m, PathOfLen R m x y := ⟨k, hp⟩
    let m₀ := Nat.find hex
    have hm₀ : PathOfLen R m₀ x y := Nat.find_spec hex
    refine ⟨m₀, ?_, hm₀⟩
    by_contra hge; push Not at hge
    let vert : Fin (Fintype.card α + 1) → α := fun i ↦
      (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hge)).choose
    have hlt_card : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt vert hlt_card
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
    have hp1 : PathOfLen R i.val x (vert i) :=
      (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hge)).choose_spec.1
    have hp2 : PathOfLen R (m₀ - j.val) (vert j) y :=
      (hsub hm₀ j.val (le_trans (Nat.lt_succ_iff.mp j.isLt) hge)).choose_spec.2
    have hp2' : PathOfLen R (m₀ - j.val) (vert i) y := by rw [hij]; exact hp2
    have hshort : PathOfLen R (i.val + (m₀ - j.val)) x y := pathOfLen_trans hp1 hp2'
    have hmlt : i.val + (m₀ - j.val) < m₀ := by
      have hj_le : j.val ≤ m₀ := le_trans (Nat.lt_succ_iff.mp j.isLt) hge
      omega
    exact Nat.find_min hex hmlt hshort
  · intro hkpos
    have hex : ∃ m, 1 ≤ m ∧ PathOfLen R m x y := ⟨k, hkpos, hp⟩
    let m₀ := Nat.find hex
    obtain ⟨hm₀_pos, hm₀⟩ := Nat.find_spec hex
    refine ⟨m₀, hm₀_pos, ?_, hm₀⟩
    by_contra hgt; push Not at hgt
    let vert : Fin (Fintype.card α + 1) → α := fun i ↦
      (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hgt.le)).choose
    have hlt_card : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt vert hlt_card
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
    have hp1 : PathOfLen R i.val x (vert i) :=
      (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hgt.le)).choose_spec.1
    have hp2 : PathOfLen R (m₀ - j.val) (vert j) y :=
      (hsub hm₀ j.val (le_trans (Nat.lt_succ_iff.mp j.isLt) hgt.le)).choose_spec.2
    have hp2' : PathOfLen R (m₀ - j.val) (vert i) y := by rw [hij]; exact hp2
    have hshort : PathOfLen R (i.val + (m₀ - j.val)) x y := pathOfLen_trans hp1 hp2'
    have hj_lt : j.val < m₀ := lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hgt
    have hmlt : i.val + (m₀ - j.val) < m₀ := by omega
    have hmpos : 1 ≤ i.val + (m₀ - j.val) := by omega
    exact Nat.find_min hex hmlt ⟨hmpos, hshort⟩

/-- Helper: convert `actSetToPred S` to `finActToPred B` for `B := fun a ↦ decide (a ∈ S)`. -/
private lemma actSetToPred_eq_finActToPred {A : ConcreteTA} (S : Set (Fin A.numActions)) :
    ∃ B : Fin A.numActions → Bool, actSetToPred S = finActToPred B := by
  classical
  refine ⟨fun a ↦ decide (a ∈ S), ?_⟩
  funext a
  simp only [actSetToPred_def, finActToPred]

/-- Helper: convert `finActToPred B` back to `actSetToPred {a | B a = true}`. -/
private lemma finActToPred_eq_actSetToPred {A : ConcreteTA} (B : Fin A.numActions → Bool) :
    finActToPred B = actSetToPred { a : Fin A.numActions | B a = true } := by
  classical
  funext a
  simp only [finActToPred, actSetToPred_def, Set.mem_ofPred_eq]
  split_ifs with h
  · simp
  · rfl

/-- Given a positive-length path between two phase-0 belief states with no intermediate phase-0
states, extract `(B_nat, bs_open)` with `bs_open ≠ []` realizing that unit-interval step. -/
private lemma extract_unit_step {A : ConcreteTA} (hL : 0 < A.numLocs) :
    ∀ {k : ℕ} {b₁ b₂ : BeliefState A},
      PathOfLen (beliefEdge A hL) (k + 1) b₁ b₂ →
      b₁.phase = 0 → b₂.phase = 0 →
      (∀ (i : ℕ) (w : BeliefState A), 0 < i → i < k + 1 →
        PathOfLen (beliefEdge A hL) i b₁ w → PathOfLen (beliefEdge A hL) (k + 1 - i) w b₂ →
        w.phase ≠ 0) →
      ∃ (Bnat : Set (Fin A.numActions)) (bs : List (Set (Fin A.numActions))),
        bs ≠ [] ∧
        isOpaqueSet A hL (closeDiscrete A hL (actSetToPred Bnat) b₁.active) = true ∧
        let Spost := closeDiscrete A hL (actSetToPred Bnat) b₁.active
        let res := runOpenList A hL (enterOpen A hL Spost) (bs.map actSetToPred)
        (res.2.1 = true → res.2.2 = true) ∧
        b₂.active = leaveOpen A hL res.1 := by
  -- Phase-2 tail: from a phase-2 state `c` with `(c.seenPriv, c.seenPub)` to phase-0 `b₂`.
  have htail : ∀ (m : ℕ) (c b₂ : BeliefState A),
      PathOfLen (beliefEdge A hL) (m + 1) c b₂ →
      c.phase = 2 → b₂.phase = 0 →
      (∀ (i : ℕ) (w : BeliefState A), 0 < i → i < m + 1 →
        PathOfLen (beliefEdge A hL) i c w → PathOfLen (beliefEdge A hL) (m + 1 - i) w b₂ →
        w.phase ≠ 0) →
      ∃ rest : List (Set (Fin A.numActions)),
        let foldRes := (rest.map actSetToPred).foldl
          (fun acc Bk ↦
            let S' := closeOpen A hL Bk (advancePos A hL acc.1)
            (S', acc.2.1 || hasPrivFinal A hL S', acc.2.2 || hasPubFinal A hL S'))
          (c.active, c.seenPriv, c.seenPub)
        (foldRes.2.1 = true → foldRes.2.2 = true) ∧
        b₂.active = leaveOpen A hL foldRes.1 := by
    intro m
    induction m with
    | zero =>
      intro c b₂ hp hc hb₂ _
      cases hp with
      | succ hedge hp0 =>
        cases hp0 with
        | zero =>
          rcases hedge with h01 | h12 | h22 | h20
          · rw [hc] at h01; cases h01.1
          · rw [hc] at h12; cases h12.1
          · rw [hb₂] at h22; cases h22.2.1
          · refine ⟨[], h20.2.2.1, h20.2.2.2.2.2⟩
    | succ m ih =>
      intro c b₂ hp hc hb₂ hmid
      cases hp with
      | @succ _ _ c' _ hedge hp' =>
        rcases hedge with h01 | h12 | h22 | h20
        · rw [hc] at h01; cases h01.1
        · rw [hc] at h12; cases h12.1
        · obtain ⟨_, hc'2, B, hact, hsp, hsq⟩ := h22
          have hmid' : ∀ (i : ℕ) (w : BeliefState A), 0 < i → i < m + 1 →
              PathOfLen (beliefEdge A hL) i c' w →
              PathOfLen (beliefEdge A hL) (m + 1 - i) w b₂ → w.phase ≠ 0 := by
            intro i w hi1 hi2 p1 p2
            have heq : m + 1 + 1 - (i + 1) = m + 1 - i := by omega
            exact hmid (i + 1) w (Nat.succ_pos i) (Nat.succ_lt_succ hi2)
              (PathOfLen.succ (Or.inr (Or.inr (Or.inl ⟨hc, hc'2, B, hact, hsp, hsq⟩))) p1)
              (heq.symm ▸ p2)
          obtain ⟨rest, hok, hact_end⟩ := ih c' b₂ hp' hc'2 hb₂ hmid'
          refine ⟨{a | B a = true} :: rest, ?_⟩
          have hpred := finActToPred_eq_actSetToPred B
          simp only [List.map_cons, List.foldl_cons]
          rw [← hpred, ← hsp, ← hsq, ← hact]
          exact ⟨hok, hact_end⟩
        · exfalso
          exact hmid 1 c' Nat.zero_lt_one (by omega)
            (PathOfLen.succ (Or.inr (Or.inr (Or.inr h20))) (PathOfLen.zero c')) hp' h20.2.1
  intro k b₁ b₂ hp hb₁ hb₂ hmid
  cases hp with
  | @succ _ _ c1 _ h1 hp1 =>
    rcases h1 with h01 | h12 | h22 | h20
    · obtain ⟨_, hc1_ph, hc1_sp, hc1_sq, Bnat, hopaq, hc1_act⟩ := h01
      cases hp1 with
      | zero => rw [hb₂] at hc1_ph; cases hc1_ph
      | @succ k1 _ c2 _ h2 hp2 =>
        rcases h2 with h01' | h12' | h22' | h20'
        · rw [hc1_ph] at h01'; cases h01'.1
        · obtain ⟨_, hc2_ph, B0, hc2_act, hc2_sp, hc2_sq⟩ := h12'
          cases k1 with
          | zero =>
            cases hp2 with
            | zero => rw [hb₂] at hc2_ph; cases hc2_ph
          | succ m =>
            have hmid2 : ∀ (i : ℕ) (w : BeliefState A), 0 < i → i < m + 1 →
                PathOfLen (beliefEdge A hL) i c2 w →
                PathOfLen (beliefEdge A hL) (m + 1 - i) w b₂ → w.phase ≠ 0 := by
              intro i w hi1 hi2 p1 p2
              have heq : m + 1 + 1 + 1 - (i + 2) = m + 1 - i := by omega
              exact hmid (i + 2) w (by omega) (by omega)
                (PathOfLen.succ (Or.inl ⟨hb₁, hc1_ph, hc1_sp, hc1_sq, Bnat, hopaq, hc1_act⟩)
                  (PathOfLen.succ (Or.inr (Or.inl ⟨hc1_ph, hc2_ph, B0, hc2_act, hc2_sp, hc2_sq⟩))
                    p1))
                (heq.symm ▸ p2)
            obtain ⟨rest, hok, hact_end⟩ := htail m c2 b₂ hp2 hc2_ph hb₂ hmid2
            refine ⟨{a | Bnat a = true}, {a | B0 a = true} :: rest, by simp, ?_, ?_⟩
            · rw [← finActToPred_eq_actSetToPred Bnat]; exact hopaq
            · simp only [List.map_cons, runOpenList_cons]
              rw [← finActToPred_eq_actSetToPred Bnat, ← finActToPred_eq_actSetToPred B0,
                ← hc1_act, ← hc2_sp, ← hc2_sq, ← hc2_act]
              exact ⟨hok, hact_end⟩
        · rw [hc1_ph] at h22'; cases h22'.1
        · rw [hc1_ph] at h20'; cases h20'.1
    · rw [hb₁] at h12; cases h12.1
    · rw [hb₁] at h22; cases h22.1
    · rw [hb₁] at h20; cases h20.1

/-- Split any positive-length path between phase-0 states into a first minimal phase-0→phase-0
segment plus the remaining path (by strong induction on length). -/
private lemma split_first_phase0 {A : ConcreteTA} (hL : 0 < A.numLocs) :
    ∀ (k : ℕ) {b₁ b₂ : BeliefState A},
      PathOfLen (beliefEdge A hL) (k + 1) b₁ b₂ →
      b₁.phase = 0 → b₂.phase = 0 →
      ∃ (m : ℕ) (w : BeliefState A),
        PathOfLen (beliefEdge A hL) (m + 1) b₁ w ∧
        PathOfLen (beliefEdge A hL) (k - m) w b₂ ∧
        m ≤ k ∧ w.phase = 0 ∧
        (∀ (i : ℕ) (u : BeliefState A), 0 < i → i < m + 1 →
          PathOfLen (beliefEdge A hL) i b₁ u →
          PathOfLen (beliefEdge A hL) (m + 1 - i) u w → u.phase ≠ 0) := by
  classical
  intro k b₁ b₂ hp hb₁ hb₂
  let Q : ℕ → Prop := fun m ↦
    ∃ w : BeliefState A, w.phase = 0 ∧
      PathOfLen (beliefEdge A hL) (m + 1) b₁ w ∧
      PathOfLen (beliefEdge A hL) (k - m) w b₂
  have hex : ∃ m, Q m := ⟨k, b₂, hb₂, hp, by rw [Nat.sub_self]; exact PathOfLen.zero b₂⟩
  let m₀ := Nat.find hex
  obtain ⟨w, hw0, p1, p2⟩ := Nat.find_spec hex
  have hm₀_le : m₀ ≤ k :=
    Nat.find_min' hex ⟨b₂, hb₂, hp, by rw [Nat.sub_self]; exact PathOfLen.zero b₂⟩
  refine ⟨m₀, w, p1, p2, hm₀_le, hw0, ?_⟩
  intro i u hi1 hi2 q1 q2 hu0
  have hlt : i - 1 < m₀ := by omega
  have hi_eq : (i - 1) + 1 = i := by omega
  have hrem_eq : m₀ + 1 - i + (k - m₀) = k - (i - 1) := by omega
  have hQ : Q (i - 1) :=
    ⟨u, hu0, hi_eq.symm ▸ q1, hrem_eq ▸ pathOfLen_trans q2 p2⟩
  exact Nat.find_min hex hlt hQ

/-- **Controlled `EXPSPACE` Büchi-lasso characterization**: a well-formed `ConcreteTA` admits a
weakly ET-opaque sequential strategy iff there exists a phase-0 `BeliefState A` `b` reachable from
`initBelief A hw` in `< 2 ^ (4 + stateCount A)` steps that can reach itself in
`1 ≤ k ≤ 2 ^ (4 + stateCount A)` steps. -/
theorem existsWeakStrategy_iff_beliefLasso {A : ConcreteTA} (hw : A.WellFormed) :
    (∃ σ : SequentialStrategy (Fin A.numActions), WeaklyETOpaqueUnder (A.toTA hw) σ) ↔
      ∃ b : BeliefState A, b.phase = 0 ∧
        (∃ k₁ < 2 ^ (4 + stateCount A),
          PathOfLen (beliefEdge A (numLocs_pos_of_wellFormed hw)) k₁ (initBelief A hw) b) ∧
        (∃ k₂, 1 ≤ k₂ ∧ k₂ ≤ 2 ^ (4 + stateCount A) ∧
          PathOfLen (beliefEdge A (numLocs_pos_of_wellFormed hw)) k₂ b b) := by
  have hL := numLocs_pos_of_wellFormed hw
  let _ : Fintype (BeliefState A) := fintypeBeliefState A hL
  have hcard_le := card_beliefState_le A hL
  constructor
  · rintro ⟨σ, hσ⟩
    have hreg := (weaklyETOpaqueUnder_iff_region hw σ).mp hσ
    -- Sequence of phase-0 belief states `bseq n := ⟨0, false, false, stratPreSet n⟩`.
    let bseq : ℕ → BeliefState A := fun n ↦ ⟨0, false, false, stratPreSet A hw σ n⟩
    have hb0 : bseq 0 = initBelief A hw := rfl
    -- Each unit interval `n → n + 1` gives a positive-length path `bseq n →⁺ bseq (n + 1)`.
    have hstep_pos : ∀ n : ℕ, ∃ k ≥ 1, PathOfLen (beliefEdge A hL) k (bseq n) (bseq (n + 1)) := by
      intro n
      obtain ⟨hnat_op, hopen_op⟩ := hreg n
      obtain ⟨Bnat, hBnat⟩ := actSetToPred_eq_finActToPred (σ.atNat n)
      let Spost := stratPostSet A hw σ n
      let c1 : BeliefState A := ⟨1, false, false, enterOpen A hL Spost⟩
      have he01 : beliefEdge A hL (bseq n) c1 := by
        left
        refine ⟨rfl, rfl, rfl, rfl, Bnat, ?_, ?_⟩
        · simpa [bseq, stratPostSet_def, hBnat] using hnat_op
        · simp [c1, Spost, stratPostSet_def, bseq, hBnat]
      -- Build the path along `σ.atOpen n = B0 :: rest`.
      cases hopen_list : σ.atOpen n with
      | nil => exact (σ.atOpen_nonempty n hopen_list).elim
      | cons S0 rest =>
        obtain ⟨B0, hB0⟩ := actSetToPred_eq_finActToPred S0
        let X0 := closeOpen A hL (actSetToPred S0) (enterOpen A hL Spost)
        let c2 : BeliefState A := ⟨2, hasPrivFinal A hL X0, hasPubFinal A hL X0, X0⟩
        have he12 : beliefEdge A hL c1 c2 := by
          right; left
          refine ⟨rfl, rfl, B0, ?_, ?_, ?_⟩
          · simp [c1, c2, X0, hB0]
          · simp [c1, c2, X0, hB0]
          · simp [c1, c2, X0, hB0]
        -- Fold along `rest`:
        have hfold_path : ∀ (l : List (Set (Fin A.numActions))) (c : BeliefState A),
            c.phase = 2 →
            let res := (l.map actSetToPred).foldl
              (fun acc Bk ↦
                let S' := closeOpen A hL Bk (advancePos A hL acc.1)
                (S', acc.2.1 || hasPrivFinal A hL S', acc.2.2 || hasPubFinal A hL S'))
              (c.active, c.seenPriv, c.seenPub)
            ∃ c_end : BeliefState A, c_end = ⟨2, res.2.1, res.2.2, res.1⟩ ∧
              PathOfLen (beliefEdge A hL) l.length c c_end := by
          intro l
          induction l with
          | nil =>
            intro c hc
            refine ⟨c, BeliefState.ext hc rfl rfl rfl, PathOfLen.zero c⟩
          | cons S1 l' ihl =>
            intro c hc
            obtain ⟨B1, hB1⟩ := actSetToPred_eq_finActToPred S1
            let X1 := closeOpen A hL (actSetToPred S1) (advancePos A hL c.active)
            let c' : BeliefState A :=
              ⟨2, c.seenPriv || hasPrivFinal A hL X1, c.seenPub || hasPubFinal A hL X1, X1⟩
            have he22 : beliefEdge A hL c c' := by
              right; right; left
              exact ⟨hc, rfl, B1, by simp [c', X1, hB1], by simp [c', X1, hB1],
                by simp [c', X1, hB1]⟩
            obtain ⟨c_end, hc_end, hp'⟩ := ihl c' rfl
            refine ⟨c_end, ?_, PathOfLen.succ he22 hp'⟩
            simpa [List.map_cons, List.foldl_cons, c', X1] using hc_end
        obtain ⟨c_end, hc_end, hprest⟩ := hfold_path rest c2 rfl
        have hrun_eq : runOpenList A hL (enterOpen A hL Spost) ((σ.atOpen n).map actSetToPred) =
            (c_end.active, c_end.seenPriv, c_end.seenPub) := by
          rw [hopen_list, List.map_cons, runOpenList_cons]
          simp [hc_end, c2, X0]
        have he20 : beliefEdge A hL c_end (bseq (n + 1)) := by
          right; right; right
          refine ⟨by rw [hc_end], rfl, ?_, rfl, rfl, ?_⟩
          · intro hp
            have hopen_op' := hopen_op
            dsimp only at hopen_op'
            rw [show stratPostSet A hw σ n = Spost from rfl, hrun_eq] at hopen_op'
            exact hopen_op' hp
          · dsimp only [bseq, stratPreSet_zero, stratPreSet_succ]
            have h1 :
                closeDiscrete A hL (actSetToPred (σ.atNat n)) (stratPreSet A hw σ n) = Spost :=
              rfl
            rw [h1, hrun_eq]
        refine ⟨rest.length + 3, by omega, ?_⟩
        exact PathOfLen.succ he01 (PathOfLen.succ he12
          (pathOfLen_trans hprest (PathOfLen.succ he20 (PathOfLen.zero _))))
    -- Reachability between any `i ≤ j` along `bseq`:
    have hreach : ∀ i j, i ≤ j →
        ∃ k, (i < j → 1 ≤ k) ∧ PathOfLen (beliefEdge A hL) k (bseq i) (bseq j) := by
      intro i j hij
      induction j with
      | zero =>
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
        subst hi0; exact ⟨0, fun h ↦ (Nat.lt_irrefl 0 h).elim, PathOfLen.zero _⟩
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le hij with rfl | hlt
        · exact ⟨0, fun h ↦ (Nat.lt_irrefl _ h).elim, PathOfLen.zero _⟩
        · obtain ⟨k1, _, p1⟩ := ih (Nat.lt_succ_iff.mp hlt)
          obtain ⟨k2, hk2, p2⟩ := hstep_pos j
          exact ⟨k1 + k2, fun _ ↦ by omega, pathOfLen_trans p1 p2⟩
    -- Pigeonhole on `bseq 0, ..., bseq (Fintype.card (BeliefState A))`:
    let f : Fin (Fintype.card (BeliefState A) + 1) → BeliefState A := fun i ↦ bseq i.val
    have hlt_card : Fintype.card (BeliefState A) <
        Fintype.card (Fin (Fintype.card (BeliefState A) + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
    obtain ⟨k1, _, p1⟩ := hreach 0 i.val (Nat.zero_le _)
    obtain ⟨k2, hk2_pos, p2⟩ := hreach i.val j.val hlt.le
    rw [hb0] at p1
    have p2' : PathOfLen (beliefEdge A hL) k2 (bseq i.val) (bseq i.val) := by
      have : bseq j.val = bseq i.val := hij.symm
      rwa [this] at p2
    obtain ⟨k1', hk1'_lt, p1'⟩ := (pathOfLen_shorten p1).1
    obtain ⟨k2', hk2'_ge, hk2'_le, p2''⟩ := (pathOfLen_shorten p2').2 (hk2_pos hlt)
    exact ⟨bseq i.val, rfl, ⟨k1', lt_of_lt_of_le hk1'_lt hcard_le, p1'⟩,
      ⟨k2', hk2'_ge, le_trans hk2'_le hcard_le, p2''⟩⟩
  · -- Converse: extract a weakly ET-opaque `SequentialStrategy` from a phase-0 lasso!
    rintro ⟨b, hb0, ⟨k1, _, p1⟩, ⟨k2, hk2_pos, _, p2⟩⟩
    have hnext : ∀ c : BeliefState A, c.phase = 0 →
        (∃ k, PathOfLen (beliefEdge A hL) k c b) →
        ∃ (c' : BeliefState A) (Bnat : Set (Fin A.numActions)) (bs : List (Set (Fin A.numActions))),
          c'.phase = 0 ∧ (∃ k', PathOfLen (beliefEdge A hL) k' c' b) ∧
          bs ≠ [] ∧
          isOpaqueSet A hL (closeDiscrete A hL (actSetToPred Bnat) c.active) = true ∧
          let Spost := closeDiscrete A hL (actSetToPred Bnat) c.active
          let res := runOpenList A hL (enterOpen A hL Spost) (bs.map actSetToPred)
          (res.2.1 = true → res.2.2 = true) ∧
          c'.active = leaveOpen A hL res.1 := by
      intro c hc ⟨kc, pc⟩
      have htot : PathOfLen (beliefEdge A hL) (kc + k2) c b := pathOfLen_trans pc p2
      have hpos : 0 < kc + k2 := by omega
      have hsub : (kc + k2 - 1) + 1 = kc + k2 := by omega
      obtain ⟨m, w, q1, q2, _, hw0, hmid⟩ :=
        split_first_phase0 hL (kc + k2 - 1) (hsub.symm ▸ htot) hc hb0
      obtain ⟨Bnat, bs, hne, hopaq, hopen_op, hact⟩ := extract_unit_step hL q1 hc hw0 hmid
      exact ⟨w, Bnat, bs, hw0, ⟨kc + k2 - 1 - m, q2⟩, hne, hopaq, hopen_op, hact⟩
    classical
    let Good := { c : BeliefState A // c.phase = 0 ∧ ∃ k, PathOfLen (beliefEdge A hL) k c b }
    let nextG : Good → Good := fun g ↦
      ⟨(hnext g.1 g.2.1 g.2.2).choose,
        (hnext g.1 g.2.1 g.2.2).choose_spec.choose_spec.choose_spec.1,
        (hnext g.1 g.2.1 g.2.2).choose_spec.choose_spec.choose_spec.2.1⟩
    let nextBnat : Good → Set (Fin A.numActions) := fun g ↦
      (hnext g.1 g.2.1 g.2.2).choose_spec.choose
    let nextBs : Good → List (Set (Fin A.numActions)) := fun g ↦
      (hnext g.1 g.2.1 g.2.2).choose_spec.choose_spec.choose
    let g0 : Good := ⟨initBelief A hw, rfl, ⟨k1, p1⟩⟩
    let seq : ℕ → Good := fun n ↦ nextG^[n] g0
    let σ : SequentialStrategy (Fin A.numActions) :=
      { atNat := fun n ↦ nextBnat (seq n)
        atOpen := fun n ↦ nextBs (seq n)
        atOpen_nonempty := fun n ↦
          (hnext (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.choose_spec.choose_spec.2.2.1 }
    have hact_eq : ∀ n, (seq n).1.active = stratPreSet A hw σ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hspec := (hnext (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.choose_spec.choose_spec
        have hstep : seq (n + 1) = nextG (seq n) := Function.iterate_succ_apply' nextG n g0
        rw [hstep]
        change (hnext (seq n).1 (seq n).2.1 (seq n).2.2).choose.active = stratPreSet A hw σ (n + 1)
        rw [hspec.2.2.2.2.2]
        dsimp only [stratPreSet_zero, stratPreSet_succ, σ, nextBnat, nextBs]
        rw [← ih]
    refine ⟨σ, (weaklyETOpaqueUnder_iff_region hw σ).mpr fun n ↦ ?_⟩
    have hspec := (hnext (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.choose_spec.choose_spec
    have hpost_eq : stratPostSet A hw σ n =
        closeDiscrete A hL (actSetToPred (nextBnat (seq n))) (seq n).1.active :=
      congrArg (closeDiscrete A hL (actSetToPred (nextBnat (seq n)))) (hact_eq n).symm
    refine ⟨?_, ?_⟩
    · rw [hpost_eq]; exact hspec.2.2.2.1
    · dsimp only [σ, nextBs]
      rw [hpost_eq]
      exact hspec.2.2.2.2.1

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem allAct_def : allAct = fun _ ↦ true := rfl

theorem uncontrolledPost_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool) :
    uncontrolledPost A hL S = closeDiscrete A hL allAct S := rfl

theorem uncontrolledOpen_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool) :
    uncontrolledOpen A hL S = closeOpen A hL allAct (enterOpen A hL (uncontrolledPost A hL S)) :=
  rfl

theorem slotOpaque_def (A : ConcreteTA) (hL : 0 < A.numLocs) (S : RegionState A → Bool) :
    slotOpaque A hL S =
      (isOpaqueSet A hL (uncontrolledPost A hL S) && isOpaqueSet A hL (uncontrolledOpen A hL S)) :=
  rfl

theorem singletonState_def {A : ConcreteTA} (u : RegionState A) :
    singletonState u = fun x ↦ decide (x = u) := rfl

theorem unitMatrix_def (A : ConcreteTA) (hL : 0 < A.numLocs) (u v : RegionState A) :
    unitMatrix A hL u v = unitStep A hL (singletonState u) v := rfl

theorem boolMatMul_def (A : ConcreteTA) (hL : 0 < A.numLocs)
    (M₁ M₂ : RegionState A → RegionState A → Bool) (u w : RegionState A) :
    boolMatMul A hL M₁ M₂ u w = (allStates A hL).any fun v ↦ M₁ u v && M₂ v w := rfl

theorem boolMatId_def {A : ConcreteTA} (u v : RegionState A) :
    boolMatId u v = decide (u = v) := rfl

theorem boolMatPow_zero (A : ConcreteTA) (hL : 0 < A.numLocs)
    (M : RegionState A → RegionState A → Bool) : boolMatPow A hL M 0 = boolMatId := rfl

theorem boolMatPow_succ (A : ConcreteTA) (hL : 0 < A.numLocs)
    (M : RegionState A → RegionState A → Bool) (n : ℕ) :
    boolMatPow A hL M (n + 1) = boolMatMul A hL (boolMatPow A hL M n) M := rfl

theorem finActToPred_def {A : ConcreteTA} (B : Fin A.numActions → Bool) (a : ℕ) :
    finActToPred B a = if h : a < A.numActions then B ⟨a, h⟩ else false := rfl

theorem initBelief_def (A : ConcreteTA) (hw : A.WellFormed) :
    initBelief A hw = ⟨0, false, false, initSet A hw⟩ := rfl

theorem beliefEdge_def (A : ConcreteTA) (hL : 0 < A.numLocs) (b₁ b₂ : BeliefState A) :
    beliefEdge A hL b₁ b₂ =
      ((b₁.phase = 0 ∧ b₂.phase = 1 ∧ b₂.seenPriv = false ∧ b₂.seenPub = false ∧
        ∃ B : Fin A.numActions → Bool,
          let Spost := closeDiscrete A hL (finActToPred B) b₁.active
          isOpaqueSet A hL Spost = true ∧ b₂.active = enterOpen A hL Spost) ∨
      (b₁.phase = 1 ∧ b₂.phase = 2 ∧
        ∃ B : Fin A.numActions → Bool,
          let S0 := closeOpen A hL (finActToPred B) b₁.active
          b₂.active = S0 ∧ b₂.seenPriv = hasPrivFinal A hL S0 ∧
          b₂.seenPub = hasPubFinal A hL S0) ∨
      (b₁.phase = 2 ∧ b₂.phase = 2 ∧
        ∃ B : Fin A.numActions → Bool,
          let S' := closeOpen A hL (finActToPred B) (advancePos A hL b₁.active)
          b₂.active = S' ∧ b₂.seenPriv = (b₁.seenPriv || hasPrivFinal A hL S') ∧
          b₂.seenPub = (b₁.seenPub || hasPubFinal A hL S')) ∨
      (b₁.phase = 2 ∧ b₂.phase = 0 ∧ (b₁.seenPriv = true → b₁.seenPub = true) ∧
        b₂.seenPriv = false ∧ b₂.seenPub = false ∧ b₂.active = leaveOpen A hL b₁.active)) := rfl

end Papers.arxiv_2610_15478
