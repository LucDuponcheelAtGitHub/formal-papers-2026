module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Stephen Fiske, "Dynamic Level
   Sets", arXiv:2602.22530 (v2), https://arxiv.org/abs/2602.22530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22530.MinskyCircuit

/-!
# Self-Modifiable AEM System for Minsky UTM $\eta_3$ (Sections 2, 6 & 8)

This module instantiates Section 2's `SelfModifiableDiscreteSystem` on the 15-bit Minsky Active
Element Machine (`minskyEta3SelfModifiableSystem`), formalizing Sections 6 and 8 item 4 of Michael
Stephen Fiske, *Dynamic Level Sets* (`arXiv:2602.22530v2`):

- **Canonical rule selection and system definition**: `AEMRule`, `minRuleOp`, `activeAEMRule`, and
  `minskyEta3SelfModifiableSystem`.
- **Trajectory and `.replace` meta-command evolution**:
  `minskyEta3SelfModifiableSystem_trajectory_eq`, `minskyEta3SelfModifiableSystem_trajectory_snd`,
  `minskyEta3SelfModifiableSystem_metaCommand_at`, and
  `minskyEta3SelfModifiableSystem_inducedStepMap`.
- **Non-autonomous orbit and dynamic level set bridge**:
  `minskyEta3SelfModifiableSystem_trajectory_fst_eq_nonautonomousOrbit`,
  `minskyEta3SelfModifiableSystem_realizes_dynamicLevelSet`,
  `minskyEta3SelfModifiableSystem_depends_on_event`, and
  `not_computable_minskyEta3SelfModifiableSystem_trajectory`.

## Source correspondence

- `ms.tex`:
  Section 2 (, lines 240–268),
  Section 6 (`ms.tex`, lines 401–425),
  Section 8 item 4 (`ms.tex`, lines 482–485).
-/

public section

namespace Papers.arxiv_2602_22530

section MinskySelfModifiableSection

/-- Active rule type `(s, v)` storing the current UTM instruction `s` and differential random
reconfiguration vector `v : Fin 15 → Bool` in `minskyEta3SelfModifiableSystem`. -/
abbrev AEMRule : Type := UTMInstructionDomain × (Fin 15 → Bool)

/-- Deterministic comparison binary operation on `Option AEMRule` selecting the rule with smaller
`Encodable.encode` index. -/
def minRuleOp : Option AEMRule → Option AEMRule → Option AEMRule
  | none, y => y
  | x, none => x
  | some a, some b => if Encodable.encode a ≤ Encodable.encode b then some a else some b

private lemma minRuleOp_comm (a b : Option AEMRule) : minRuleOp a b = minRuleOp b a := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      dsimp only [minRuleOp]
      by_cases hxy : Encodable.encode x ≤ Encodable.encode y <;>
        by_cases hyx : Encodable.encode y ≤ Encodable.encode x
      · have hEq : x = y := Encodable.encode_injective (le_antisymm hxy hyx)
        subst hEq
        simp
      · simp [hxy, hyx]
      · simp [hxy, hyx]
      · omega

private lemma minRuleOp_assoc (a b c : Option AEMRule) :
    minRuleOp (minRuleOp a b) c = minRuleOp a (minRuleOp b c) := by
  cases a with
  | none => cases b <;> cases c <;> rfl
  | some x =>
    cases b with
    | none => cases c <;> rfl
    | some y =>
      cases c with
      | none =>
        dsimp only [minRuleOp]
        by_cases hxy : Encodable.encode x ≤ Encodable.encode y <;> simp [hxy]
      | some z =>
        dsimp only [minRuleOp]
        by_cases hxy : Encodable.encode x ≤ Encodable.encode y <;>
          by_cases hyz : Encodable.encode y ≤ Encodable.encode z <;>
          by_cases hxz : Encodable.encode x ≤ Encodable.encode z <;>
          simp only [hxy, hyz, hxz, ↓reduceIte]
        all_goals omega

local instance instCommutativeMinRuleOp : Std.Commutative minRuleOp where
  comm := minRuleOp_comm

local instance instAssociativeMinRuleOp : Std.Associative minRuleOp where
  assoc := minRuleOp_assoc

/-- Canonical selection of an active rule `(s, v) ∈ rs` using the injective `Encodable` order. -/
def activeAEMRule (rs : Finset AEMRule) : Option AEMRule :=
  rs.fold minRuleOp none some

@[simp]
lemma activeAEMRule_singleton (r : AEMRule) : activeAEMRule {r} = some r := by
  exact Finset.fold_singleton

/-- Concrete `SelfModifiableDiscreteSystem` instantiation for the 15-bit Minsky AEM (Sections 6
& 8 item 4): at step `j`, `metaCommand` consumes `(rs, x, ξ j)` to replace `(s, v)` with
`(nextUTMInstruction s, fun i ↦ xor (ξ j i) (x i))`, and `applyRules` applies
`minskyAEMBooleanEquiv s'` to `(fun i ↦ xor (v' i) (x i))`. -/
def minskyEta3SelfModifiableSystem :
    SelfModifiableDiscreteSystem (Fin 15 → Bool) AEMRule (Fin 15 → Bool) where
  applyRules rs x :=
    match activeAEMRule rs with
    | some (s, v) => minskyAEMBooleanEquiv s (fun i ↦ xor (v i) (x i))
    | none => x
  metaCommand rs x e :=
    match activeAEMRule rs with
    | some (s, v) =>
      MetaCommand.replace (s, v) (nextUTMInstruction s, fun i ↦ xor (e i) (x i))
    | none => MetaCommand.keep

@[simp]
lemma minskyEta3SelfModifiableSystem_applyRules (rs : Finset AEMRule) (x : Fin 15 → Bool) :
    minskyEta3SelfModifiableSystem.applyRules rs x =
      match activeAEMRule rs with
      | some (s, v) => minskyAEMBooleanEquiv s (fun i ↦ xor (v i) (x i))
      | none => x := by
  rfl

@[simp]
lemma minskyEta3SelfModifiableSystem_metaCommand (rs : Finset AEMRule) (x e : Fin 15 → Bool) :
    minskyEta3SelfModifiableSystem.metaCommand rs x e =
      match activeAEMRule rs with
      | some (s, v) =>
        MetaCommand.replace (s, v) (nextUTMInstruction s, fun i ↦ xor (e i) (x i))
      | none => MetaCommand.keep := by
  rfl

private lemma xor_xor_cancel_right_vec (a b : Fin 15 → Bool) :
    (fun i : Fin 15 ↦ xor (xor (a i) (b i)) (b i)) = a := by
  funext i
  cases a i <;> cases b i <;> rfl

/-- Along any event stream `ξ : ℕ → (Fin 15 → Bool)` starting from `{r₀}` (`r₀ = (s₀, v₀)`),
the active rule set at `j + 1` is `{(utmStepTrace s₀ (j + 1), xor (ξ j) x_j)}` and the state is
`minskyAEMBooleanEquiv (utmStepTrace s₀ (j + 1)) (ξ j)`. -/
theorem minskyEta3SelfModifiableSystem_trajectory_eq
    (ξ : ℕ → (Fin 15 → Bool)) (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain)
    (v₀ : Fin 15 → Bool) :
    ∀ j : ℕ,
      (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} (j + 1)).1 =
        minskyAEMBooleanEquiv (utmStepTrace s₀ (j + 1)) (ξ j) ∧
      (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} (j + 1)).2 =
        {(utmStepTrace s₀ (j + 1), fun i ↦
          xor (ξ j i)
            ((minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1 i))} := by
  have hrec : ∀ j : ℕ, ∃ v : Fin 15 → Bool,
      (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).2 =
        {(utmStepTrace s₀ j, v)} := by
    intro j
    induction j with
    | zero =>
      refine ⟨v₀, ?_⟩
      rw [SelfModifiableDiscreteSystem.trajectory_zero, utmStepTrace_zero]
    | succ j ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨fun i ↦ xor (ξ j i)
        ((minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1 i), ?_⟩
      rw [SelfModifiableDiscreteSystem.trajectory_succ, SelfModifiableDiscreteSystem.stepConfig_def]
      dsimp only
      rw [hv, minskyEta3SelfModifiableSystem_metaCommand, activeAEMRule_singleton]
      dsimp only
      rw [MetaCommand.apply_replace]
      simp only [Finset.mem_singleton_self, ↓reduceIte, Finset.erase_singleton,
        nextUTMInstruction_utmStepTrace]
      rfl
  intro j
  obtain ⟨v, hv⟩ := hrec j
  have hrs_step : (minskyEta3SelfModifiableSystem.metaCommand
      (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).2
      (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1 (ξ j)).apply
      (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).2 =
      {(utmStepTrace s₀ (j + 1), fun i ↦
        xor (ξ j i)
          ((minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1 i))} := by
    rw [hv, minskyEta3SelfModifiableSystem_metaCommand, activeAEMRule_singleton]
    dsimp only
    rw [MetaCommand.apply_replace]
    simp only [Finset.mem_singleton_self, ↓reduceIte, Finset.erase_singleton,
      nextUTMInstruction_utmStepTrace]
    rfl
  have hrs : (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} (j + 1)).2 =
      {(utmStepTrace s₀ (j + 1), fun i ↦
        xor (ξ j i)
          ((minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1 i))} := by
    rw [SelfModifiableDiscreteSystem.trajectory_succ, SelfModifiableDiscreteSystem.stepConfig_def]
    exact hrs_step
  refine ⟨?_, hrs⟩
  rw [SelfModifiableDiscreteSystem.trajectory_succ, SelfModifiableDiscreteSystem.stepConfig_def]
  dsimp only
  rw [hrs_step, minskyEta3SelfModifiableSystem_applyRules, activeAEMRule_singleton]
  dsimp only
  rw [xor_xor_cancel_right_vec]

/-- Projection of `minskyEta3SelfModifiableSystem_trajectory_eq` to the active rule set `cfg.2`
at step `j + 1`. -/
theorem minskyEta3SelfModifiableSystem_trajectory_snd
    (ξ : ℕ → (Fin 15 → Bool)) (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain)
    (v₀ : Fin 15 → Bool) (j : ℕ) :
    (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} (j + 1)).2 =
      {(utmStepTrace s₀ (j + 1), fun i ↦
        xor (ξ j i) ((minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1 i))} :=
  (minskyEta3SelfModifiableSystem_trajectory_eq ξ x₀ s₀ v₀ j).2

/-- At every step `j : ℕ`, `minskyEta3SelfModifiableSystem` issues a genuine `.replace`
meta-command consuming `(cfg.2, cfg.1, ξ j)` between distinct `AEMRule`s. -/
theorem minskyEta3SelfModifiableSystem_metaCommand_at
    (ξ : ℕ → (Fin 15 → Bool)) (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain)
    (v₀ : Fin 15 → Bool) (j : ℕ) :
    let cfg := minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j
    ∃ v_prev : Fin 15 → Bool,
      cfg.2 = {(utmStepTrace s₀ j, v_prev)} ∧
      minskyEta3SelfModifiableSystem.metaCommand cfg.2 cfg.1 (ξ j) =
        MetaCommand.replace (utmStepTrace s₀ j, v_prev)
          (utmStepTrace s₀ (j + 1), fun i ↦ xor (ξ j i) (cfg.1 i)) ∧
      (utmStepTrace s₀ j, v_prev) ≠
        (utmStepTrace s₀ (j + 1), fun i ↦ xor (ξ j i) (cfg.1 i)) := by
  dsimp only
  cases j with
  | zero =>
    refine ⟨v₀, ?_, ?_, ?_⟩
    · rw [SelfModifiableDiscreteSystem.trajectory_zero, utmStepTrace_zero]
    · rw [SelfModifiableDiscreteSystem.trajectory_zero, utmStepTrace_zero,
        minskyEta3SelfModifiableSystem_metaCommand, activeAEMRule_singleton]
      dsimp only
      have hnext : nextUTMInstruction s₀ = utmStepTrace s₀ 1 := by
        simpa [utmStepTrace_zero] using nextUTMInstruction_utmStepTrace s₀ 0
      rw [hnext]
    · intro hEq
      exact utmStepTrace_ne_succ s₀ 0 (congrArg Prod.fst hEq)
  | succ j =>
    let v_prev : Fin 15 → Bool := fun i ↦
      xor (ξ j i) ((minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1 i)
    refine ⟨v_prev, minskyEta3SelfModifiableSystem_trajectory_snd ξ x₀ s₀ v₀ j, ?_, ?_⟩
    · rw [minskyEta3SelfModifiableSystem_trajectory_snd,
        minskyEta3SelfModifiableSystem_metaCommand, activeAEMRule_singleton]
      dsimp only
      rw [nextUTMInstruction_utmStepTrace]
    · intro hEq
      exact utmStepTrace_ne_succ s₀ (j + 1) (congrArg Prod.fst hEq)

/-- Induced step map of `minskyEta3SelfModifiableSystem` at step `k : ℕ`: applies the
quantum-random-reconfigured rule at step `k + 1` to any candidate `x`. -/
theorem minskyEta3SelfModifiableSystem_inducedStepMap
    (ξ : ℕ → (Fin 15 → Bool)) (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain)
    (v₀ : Fin 15 → Bool) (k : ℕ) (x : Fin 15 → Bool) :
    minskyEta3SelfModifiableSystem.inducedStepMap ξ x₀ {(s₀, v₀)} k x =
      minskyAEMBooleanEquiv (utmStepTrace s₀ (k + 1))
        (fun i ↦ xor (xor (ξ k i)
          ((minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} k).1 i)) (x i)) := by
  rw [SelfModifiableDiscreteSystem.inducedStepMap_def,
    minskyEta3SelfModifiableSystem_trajectory_snd,
    minskyEta3SelfModifiableSystem_applyRules, activeAEMRule_singleton]

/-- Non-autonomous orbit representation of `minskyEta3SelfModifiableSystem` via Section 2's
`SelfModifiableDiscreteSystem.trajectory_fst_eq_nonautonomousOrbit` reduction. -/
theorem minskyEta3SelfModifiableSystem_trajectory_fst_eq_nonautonomousOrbit
    (ξ : ℕ → (Fin 15 → Bool)) (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain)
    (v₀ : Fin 15 → Bool) :
    (fun j ↦ (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1) =
      Dynamics.nonautonomousOrbit
        (minskyEta3SelfModifiableSystem.inducedStepMap ξ x₀ {(s₀, v₀)}) 0 x₀ :=
  SelfModifiableDiscreteSystem.trajectory_fst_eq_nonautonomousOrbit
    minskyEta3SelfModifiableSystem ξ x₀ {(s₀, v₀)}

/-- Exact Section 4 & 6 realization bridge: driven by `minskyEta3DynamicLevelSet.ω` from
`minskyInstructionTrace 31`, `minskyEta3SelfModifiableSystem`'s state trajectory at `j + 1` equals
`minskyEta3DynamicLevelSet.realization j`, and `minskyEta3PhysicalCircuit` computes `minskyEta3`. -/
theorem minskyEta3SelfModifiableSystem_realizes_dynamicLevelSet
    (x₀ : Fin 15 → Bool) (v₀ : Fin 15 → Bool) (j : ℕ) (x : UTMInstructionDomain) :
    (minskyEta3SelfModifiableSystem.trajectory minskyEta3DynamicLevelSet.ω x₀
        {(minskyInstructionTrace 31, v₀)} (j + 1)).1 =
      minskyEta3DynamicLevelSet.realization j ∧
    minskyEta3PhysicalCircuit (minskyEta3DynamicLevelSet.h j)
      (minskyEta3SelfModifiableSystem.trajectory minskyEta3DynamicLevelSet.ω x₀
        {(minskyInstructionTrace 31, v₀)} (j + 1)).1 x = minskyEta3 x := by
  have h1 := (minskyEta3SelfModifiableSystem_trajectory_eq minskyEta3DynamicLevelSet.ω
    x₀ (minskyInstructionTrace 31) v₀ j).1
  rw [utmStepTrace_thirtyOne_succ] at h1
  refine ⟨?_, ?_⟩
  · rw [DynamicLevelSetDecomposition.realization_apply, minskyEta3DynamicLevelSet_B,
      minskyEta3DynamicLevelSet_h]
    exact h1
  · exact minskyEta3PhysicalCircuit_eq _ _ x

/-- Genuine dependence on the external event sequence `ξ`: altering `ξ j` alters the physical
firing state `cfg_{j+1}.1`. -/
theorem minskyEta3SelfModifiableSystem_depends_on_event
    (ξ₁ ξ₂ : ℕ → (Fin 15 → Bool)) (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain)
    (v₀ : Fin 15 → Bool) {j : ℕ} (hξ : ξ₁ j ≠ ξ₂ j) :
    (minskyEta3SelfModifiableSystem.trajectory ξ₁ x₀ {(s₀, v₀)} (j + 1)).1 ≠
      (minskyEta3SelfModifiableSystem.trajectory ξ₂ x₀ {(s₀, v₀)} (j + 1)).1 := by
  rw [(minskyEta3SelfModifiableSystem_trajectory_eq ξ₁ x₀ s₀ v₀ j).1,
    (minskyEta3SelfModifiableSystem_trajectory_eq ξ₂ x₀ s₀ v₀ j).1]
  intro hEq
  exact hξ ((minskyAEMBooleanEquiv (utmStepTrace s₀ (j + 1))).injective hEq)

/-- Whenever the external event stream `ξ : ℕ → (Fin 15 → Bool)` is Turing incomputable (in
particular for quantum randomness `ξ = minskyEta3DynamicLevelSet.ω`), the state trajectory of
`minskyEta3SelfModifiableSystem` is Turing incomputable (Sections 2, 6, 7 & 8 item 4). -/
theorem not_computable_minskyEta3SelfModifiableSystem_trajectory
    {ξ : ℕ → (Fin 15 → Bool)} (hξ : ¬ Computable ξ)
    (x₀ : Fin 15 → Bool) (s₀ : UTMInstructionDomain) (v₀ : Fin 15 → Bool) :
    ¬ Computable (fun j ↦ (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} j).1) := by
  intro hcomp
  have hshift : Computable (fun j ↦
      (minskyEta3SelfModifiableSystem.trajectory ξ x₀ {(s₀, v₀)} (j + 1)).1) :=
    hcomp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1))
  have hblk : Computable (applyBlockTransform minskyAEMBooleanEquiv
      (fun j ↦ utmStepTrace s₀ (j + 1)) ξ) :=
    hshift.of_eq fun j ↦ by
      rw [applyBlockTransform_apply]
      exact (minskyEta3SelfModifiableSystem_trajectory_eq ξ x₀ s₀ v₀ j).1
  let D : DynamicLevelSetDecomposition UTMInstructionDomain UTMInstructionDomain 15 :=
    { f := minskyEta3
      B := minskyAEMBooleanEquiv
      ω := ξ
      not_computable_ω := hξ
      h := fun j ↦ utmStepTrace s₀ (j + 1)
      computable_h := (computable_utmStepTrace s₀).comp
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)) }
  have hnot := D.not_computable_realization
  rw [DynamicLevelSetDecomposition.realization_def] at hnot
  exact hnot hblk

end MinskySelfModifiableSection

end Papers.arxiv_2602_22530
