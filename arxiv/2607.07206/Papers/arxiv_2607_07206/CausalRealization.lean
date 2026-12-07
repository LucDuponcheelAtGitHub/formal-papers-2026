module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2607_07206.Defs

/-!
# Canonical Causal Realizations and Incidence-Algebra Completeness

This module formalizes the minimal causal state representation and incidence-algebra completeness
from Section 4 and Appendix A.1--A.2 of Zavier Li, *Causal Optimizer Interaction Calculus: Hidden
Geometric Relaxation and Identifiable Interventions* (`arXiv:2607.07206v2`).

## Main declarations
* `Papers.arxiv_2607_07206.protocolStepLaw`, `CausalStepLaw.historyRealization`
* `Papers.arxiv_2607_07206.PathwiseRealization.SufficientFor`,
  `PathwiseRealization.reachableSubrealization`, `PathwiseRealization.predictiveSetoid`
* `Papers.arxiv_2607_07206.CausalStepLaw.predictiveQuotient`,
  `CausalStepLaw.existsUnique_surjective_hom_predictiveQuotient`,
  `CausalStepLaw.realizationEquivPredictiveQuotient`,
  `CausalStepLaw.nonempty_realizationEquiv_predictiveQuotient`
* `Papers.arxiv_2607_07206.reconstructResponse_eq_iff`, `existsUnique_reconstructResponse_eq`,
  `scalarObservable_interventionalEffect`, `interventionalEffect_finset_eq_booleanEffect`,
  `mu_finset_eq`, `mu_fin_chain`, `mu_prod_eq_mul`, `mu_prod_fin_chains`
* `Papers.arxiv_2607_07206.modThreeStep`, `not_exists_strictLyapunov_modThreeStep`

## Source correspondence
* `sections/03_causal_language.tex`, `sections/04_universal_representation.tex`
  (`\label{thm:universal-interventional-calculus}` (i)--(ii), non-dissipative cycle paragraph),
  `appendix/a_universal_proof.tex` (Sections A.1--A.2).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2607_07206
open MeasureTheory Finset

/-! ### 1. Measurable / standard-Borel extended histories and history realizations -/

/-- Equivalence between a single `HistoryStep` record and the corresponding four-tuple. -/
@[expose] def HistoryStep.equivProd (Inp Obs Inn Out : Type*) :
    HistoryStep Inp Obs Inn Out ≃ Inp × Obs × Inn × Out where
  toFun s := (s.input, s.observation, s.innovation, s.output)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

section MeasurableHistory
variable {H₀ Inp Obs Inn Out : Type*} [MeasurableSpace H₀] [MeasurableSpace Inp]
  [MeasurableSpace Obs] [MeasurableSpace Inn] [MeasurableSpace Out]

/-- Product measurable-space structure on `HistoryStep` pulled back from its four components. -/
instance instMeasurableSpaceHistoryStep : MeasurableSpace (HistoryStep Inp Obs Inn Out) :=
  MeasurableSpace.comap (HistoryStep.equivProd Inp Obs Inn Out) inferInstance

/-- Measurability of constructing a `HistoryStep` from measurable component maps. -/
theorem Measurable.historyStepMk {α : Type*} [MeasurableSpace α]
    {f₁ : α → Inp} {f₂ : α → Obs} {f₃ : α → Inn} {f₄ : α → Out}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) (h₄ : Measurable f₄) :
    Measurable fun x ↦ HistoryStep.mk (f₁ x) (f₂ x) (f₃ x) (f₄ x) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceHistoryStep, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]; exact h₁.prodMk (h₂.prodMk (h₃.prodMk h₄))

/-- Standard-Borel structure on `HistoryStep` when all four component spaces are standard Borel. -/
instance instStandardBorelSpaceHistoryStep [StandardBorelSpace Inp] [StandardBorelSpace Obs]
    [StandardBorelSpace Inn] [StandardBorelSpace Out] :
    StandardBorelSpace (HistoryStep Inp Obs Inn Out) := by
  let U := upgradeStandardBorel (Inp × Obs × Inn × Out)
  let τP : TopologicalSpace (Inp × Obs × Inn × Out) := U.toTopologicalSpace
  let e := HistoryStep.equivProd Inp Obs Inn Out
  let τH : TopologicalSpace (HistoryStep Inp Obs Inn Out) := TopologicalSpace.induced e τP
  refine ⟨τH, ⟨?_⟩, @Topology.IsClosedEmbedding.polishSpace _ _ τH τP U.toPolishSpace _
    (@Equiv.toHomeomorphOfIsInducing _ _ τH τP e ⟨rfl⟩).isClosedEmbedding⟩
  change MeasurableSpace.comap e inferInstance = @borel _ (TopologicalSpace.induced e τP)
  rw [@borel_comap _ _ _ τP, ← @BorelSpace.measurable_eq _ τP _ U.toBorelSpace]; rfl

/-- Extended histories over standard-Borel component spaces are standard Borel at every step. -/
theorem standardBorelSpace_extendedHistory [StandardBorelSpace H₀] [StandardBorelSpace Inp]
    [StandardBorelSpace Obs] [StandardBorelSpace Inn] [StandardBorelSpace Out] (k : ℕ) :
    StandardBorelSpace (ExtendedHistory H₀ Inp Obs Inn Out k) := inferInstance

private theorem measurable_finSnoc {α : Type*} {n : ℕ} {β : Fin (n + 1) → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)] {f : α → ∀ j : Fin n, β j.castSucc}
    {g : α → β (Fin.last n)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ Fin.snoc (f x) (g x) :=
  Measurable.of_eval fun i ↦ by
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hg
    | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hf

/-- Measurability of `L.extendHistory` when `L.observe k` and `L.respond k` are measurable. -/
theorem CausalStepLaw.measurable_extendHistory {N : ℕ} (L : CausalStepLaw H₀ Inp Obs Inn Out N)
    (k : Fin N) (hobs : Measurable fun p : ExtendedHistory H₀ Inp Obs Inn Out k.1 × Inp × Inn ↦
      L.observe k p.1 p.2.1 p.2.2)
    (hresp : Measurable fun p : ExtendedHistory H₀ Inp Obs Inn Out k.1 × Inp × Inn ↦
      L.respond k p.1 p.2.1 p.2.2) :
    Measurable fun p : ExtendedHistory H₀ Inp Obs Inn Out k.1 × Inp × Inn ↦
      L.extendHistory k p.1 p.2.1 p.2.2 := by
  rw [funext fun p : ExtendedHistory H₀ Inp Obs Inn Out k.1 × Inp × Inn ↦
    L.extendHistory_def k p.1 p.2.1 p.2.2]
  exact (measurable_fst.comp measurable_fst).prodMk (measurable_finSnoc
    (measurable_snd.comp measurable_fst) (Measurable.historyStepMk
      (measurable_fst.comp measurable_snd) hobs (measurable_snd.comp measurable_snd) hresp))

/-- Measurability of `L.rolloutHistory` when step observation and response rules are measurable. -/
theorem CausalStepLaw.measurable_rolloutHistory {N : ℕ} (L : CausalStepLaw H₀ Inp Obs Inn Out N)
    (hobs : ∀ k : Fin N, Measurable fun p : ExtendedHistory H₀ Inp Obs Inn Out k.1 × Inp × Inn ↦
      L.observe k p.1 p.2.1 p.2.2)
    (hresp : ∀ k : Fin N, Measurable fun p : ExtendedHistory H₀ Inp Obs Inn Out k.1 × Inp × Inn ↦
      L.respond k p.1 p.2.1 p.2.2) (k : ℕ) (hk : k ≤ N) :
    Measurable fun p : H₀ × (Fin k → Inp × Inn) ↦ L.rolloutHistory k hk p.1 p.2 := by
  induction k with
  | zero =>
    rw [funext fun p : H₀ × (Fin 0 → Inp × Inn) ↦ L.rolloutHistory_zero hk p.1 p.2]
    exact measurable_fst.prodMk (Measurable.of_eval fun i ↦ i.elim0)
  | succ k ih =>
    rw [funext fun p : H₀ × (Fin (k + 1) → Inp × Inn) ↦ L.rolloutHistory_succ k hk p.1 p.2]
    have hsub : Measurable fun p : H₀ × (Fin (k + 1) → Inp × Inn) ↦
        (p.1, fun j : Fin k ↦ p.2 j.castSucc) :=
      measurable_fst.prodMk (Measurable.of_eval fun j ↦
        (measurable_pi_apply j.castSucc).comp measurable_snd)
    exact (L.measurable_extendHistory ⟨k, hk⟩ (hobs ⟨k, hk⟩) (hresp ⟨k, hk⟩)).comp
      (((ih (Nat.le_of_succ_le hk)).comp hsub).prodMk
        ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
end MeasurableHistory

/-- Joint measurability of `causalTrajectory` in the initial state and innovation sequence. -/
theorem measurable_causalTrajectory {P X O Ξ : Type*} [MeasurableSpace X] [MeasurableSpace O]
    [MeasurableSpace Ξ] {N : ℕ} (obs : X → O) (hobs : Measurable obs)
    (Φ : P → Fin N → X → O → Ξ → X) (a : P)
    (hΦ : ∀ k : Fin N, Measurable fun p : X × O × Ξ ↦ Φ a k p.1 p.2.1 p.2.2) :
    Measurable fun p : X × (Fin N → Ξ) ↦ causalTrajectory p.1 obs Φ a p.2 := by
  induction N with
  | zero =>
    refine Measurable.of_eval fun i ↦ ?_
    rw [funext fun p : X × (Fin 0 → Ξ) ↦ causalTrajectory_zero_step p.1 obs Φ a p.2 i]
    exact measurable_fst
  | succ N ih =>
    have hsub : Measurable fun p : X × (Fin (N + 1) → Ξ) ↦ (p.1, fun k : Fin N ↦ p.2 k.castSucc) :=
      measurable_fst.prodMk (Measurable.of_eval fun k ↦
        (measurable_pi_apply k.castSucc).comp measurable_snd)
    have hprev := (ih (fun b k ↦ Φ b k.castSucc) (fun k ↦ hΦ k.castSucc)).comp hsub
    refine Measurable.of_eval fun i ↦ ?_
    cases i using Fin.lastCases with
    | last =>
      have hX := (measurable_pi_apply (Fin.last N)).comp hprev
      have hΞ : Measurable fun p : X × (Fin (N + 1) → Ξ) ↦ p.2 (Fin.last N) :=
        (measurable_pi_apply (Fin.last N)).comp measurable_snd
      rw [show (fun p : X × (Fin (N + 1) → Ξ) ↦
          causalTrajectory p.1 obs Φ a p.2 (Fin.last (N + 1))) = fun p ↦
            Φ a (Fin.last N) (causalTrajectory p.1 obs (fun b k ↦ Φ b k.castSucc) a
              (fun k ↦ p.2 k.castSucc) (Fin.last N))
              (obs (causalTrajectory p.1 obs (fun b k ↦ Φ b k.castSucc) a
                (fun k ↦ p.2 k.castSucc) (Fin.last N))) (p.2 (Fin.last N)) from funext fun p ↦ by
        rw [← Fin.succ_last, causalTrajectory_step, causalTrajectory_castSucc]]
      exact (hΦ (Fin.last N)).comp (hX.prodMk ((hobs.comp hX).prodMk hΞ))
    | cast j =>
      rw [funext fun p : X × (Fin (N + 1) → Ξ) ↦ causalTrajectory_castSucc p.1 obs Φ a p.2 j]
      exact (measurable_pi_apply j).comp hprev

private def protocolStateFromSteps {P X O Ξ Out : Type*} (obs : X → O) :
    ∀ {k : ℕ}, (Fin k → P → X → O → Ξ → X) → X → (Fin k → HistoryStep P O Ξ Out) → X
  | 0, _, x₀, _ => x₀
  | _ + 1, ψ, x₀, s =>
      let xPrev := protocolStateFromSteps obs (fun j ↦ ψ j.castSucc) x₀ (fun j ↦ s j.castSucc)
      ψ (Fin.last _) (s (Fin.last _)).input xPrev (obs xPrev) (s (Fin.last _)).innovation

/-- Causal step law over extended histories induced by state update `Φ`, oracle `obs`, and readout
`stepOut`. -/
def protocolStepLaw {P X O Ξ Out : Type*} {N : ℕ} (obs : X → O)
    (Φ : P → Fin N → X → O → Ξ → X) (stepOut : P → Fin N → X → O → Ξ → Out) :
    CausalStepLaw X P O Ξ Out N where
  observe k h _ _ :=
    obs (protocolStateFromSteps obs (fun j b ↦ Φ b ⟨j.1, Nat.lt_trans j.2 k.2⟩) h.1 h.2)
  respond k h u ξ :=
    let xk := protocolStateFromSteps obs (fun j b ↦ Φ b ⟨j.1, Nat.lt_trans j.2 k.2⟩) h.1 h.2
    stepOut u k xk (obs xk) ξ

private theorem protocolStateFromSteps_rollout {P X O Ξ : Type*} {N : ℕ} (obs : X → O)
    (Φ : P → Fin N → X → O → Ξ → X) : ∀ (k : ℕ) (hk : k ≤ N) (x₀ : X) (a : P) (ξ : Fin N → Ξ),
      let h := (protocolStepLaw obs Φ (fun b j x o e ↦ Φ b j x o e)).rolloutHistory k hk x₀
        (fun j ↦ (a, ξ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩))
      protocolStateFromSteps obs (fun j b ↦ Φ b ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) h.1 h.2 =
        causalTrajectory x₀ obs Φ a ξ ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, _, _, _ => by
      dsimp only; rw [CausalStepLaw.rolloutHistory_zero]; exact (causalTrajectory_init ..).symm
  | k + 1, hk, x₀, a, ξ => by
      have ih := protocolStateFromSteps_rollout obs Φ k (Nat.le_of_succ_le hk) x₀ a ξ
      dsimp only at ih ⊢; rw [CausalStepLaw.rolloutHistory_succ, CausalStepLaw.extendHistory_fst,
        CausalStepLaw.extendHistory_snd]
      simp only [protocolStateFromSteps, Fin.snoc_castSucc, Fin.snoc_last]
      exact (congrArg (fun x ↦ Φ a ⟨k, hk⟩ x (obs x) (ξ ⟨k, hk⟩)) ih).trans
        (causalTrajectory_step x₀ obs Φ a ξ ⟨k, hk⟩).symm

/-- Under constant input `a`, step responses of `protocolStepLaw` reproduce `causalTrajectory`. -/
theorem protocolStepLaw_respond_eq_causalTrajectory {P X O Ξ : Type*} {N : ℕ}
    (obs : X → O) (Φ : P → Fin N → X → O → Ξ → X) (x₀ : X) (a : P) (ξ : Fin N → Ξ) (k : Fin N) :
    let L := protocolStepLaw obs Φ (fun b j x o e ↦ Φ b j x o e)
    L.respond k (L.rolloutHistory k.1 (Nat.le_of_lt k.2) x₀
      (fun j ↦ (a, ξ ⟨j.1, Nat.lt_trans j.2 k.2⟩))) a (ξ k) =
      causalTrajectory x₀ obs Φ a ξ k.succ := by
  have hresp : ∀ h, (protocolStepLaw obs Φ (fun b j x o e ↦ Φ b j x o e)).respond k h a (ξ k) =
      let xk := protocolStateFromSteps obs (fun j b ↦ Φ b ⟨j.1, Nat.lt_trans j.2 k.2⟩) h.1 h.2
      Φ a k xk (obs xk) (ξ k) := fun _ ↦ rfl
  intro L; rw [hresp, protocolStateFromSteps_rollout obs Φ k.1 (Nat.le_of_lt k.2) x₀ a ξ]
  exact (causalTrajectory_step x₀ obs Φ a ξ k).symm

/-! ### 2. Predictive equivalence, minimal causal quotient, and universal property -/
section RealizationTheory
variable {H₀ Inp Obs Inn Out : Type*} {N : ℕ}
/-- Extensionality for homomorphisms of `PathwiseRealization`s. -/
@[ext] theorem RealizationHom.ext {R₁ R₂ : PathwiseRealization H₀ Inp Inn Out N}
    {φ ψ : RealizationHom R₁ R₂} (h : ∀ idx s, φ.map idx s = ψ.map idx s) : φ = ψ := by
  cases φ; cases ψ; congr; ext idx s; exact h idx s
/-- A `RealizationHom` intertwines `stateAt` along all finite prefixes. -/
theorem RealizationHom.map_stateAt {R₁ R₂ : PathwiseRealization H₀ Inp Inn Out N}
    (φ : RealizationHom R₁ R₂) (k : ℕ) (hk : k ≤ N) (h₀ : H₀) (w : Fin k → Inp × Inn) :
    φ.map ⟨k, Nat.lt_succ_of_le hk⟩ (R₁.stateAt k hk h₀ w) = R₂.stateAt k hk h₀ w := by
  induction k with
  | zero => rw [R₁.stateAt_zero, R₂.stateAt_zero]; exact φ.map_init h₀
  | succ k ih =>
    rw [R₁.stateAt_succ, R₂.stateAt_succ]
    have ih' : φ.map (⟨k, hk⟩ : Fin N).castSucc (R₁.stateAt k _ h₀ fun j ↦ w j.castSucc) =
        R₂.stateAt k _ h₀ fun j ↦ w j.castSucc := ih (Nat.le_of_succ_le hk) _
    exact (φ.map_step ⟨k, hk⟩ _ _ _).trans (by rw [ih'])
/-- A `RealizationHom` intertwines `rolloutFrom` along all future continuations. -/
theorem RealizationHom.map_rolloutFrom {R₁ R₂ : PathwiseRealization H₀ Inp Inn Out N}
    (φ : RealizationHom R₁ R₂) {k m : ℕ} (hkm : k + m ≤ N)
    (s : R₁.Carrier ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩)
    (fut : Fin m → Inp × Inn) :
    φ.map ⟨k + m, Nat.lt_succ_of_le hkm⟩ (R₁.rolloutFrom hkm s fut) =
      R₂.rolloutFrom hkm (φ.map _ s) fut := by
  induction m with
  | zero => rw [R₁.rolloutFrom_zero, R₂.rolloutFrom_zero]; rfl
  | succ m ih =>
    rw [R₁.rolloutFrom_succ, R₂.rolloutFrom_succ]
    have ih' : φ.map (⟨k + m, by omega⟩ : Fin N).castSucc
        (R₁.rolloutFrom (by omega) s fun j ↦ fut j.castSucc) =
      R₂.rolloutFrom (by omega) (φ.map _ s) fun j ↦ fut j.castSucc := ih (by omega) s _
    exact (φ.map_step ⟨k + m, by omega⟩ _ _ _).trans (by rw [ih'])
/-- A `RealizationHom` preserves all future output sequences `futureOutputs`. -/
theorem RealizationHom.futureOutputs_map {R₁ R₂ : PathwiseRealization H₀ Inp Inn Out N}
    (φ : RealizationHom R₁ R₂) {k : ℕ} (hk : k ≤ N) (s : R₁.Carrier ⟨k, Nat.lt_succ_of_le hk⟩)
    (fut : Fin (N - k) → Inp × Inn) :
    R₂.futureOutputs hk (φ.map _ s) fut = R₁.futureOutputs hk s fut := by
  ext j; simp only [PathwiseRealization.futureOutputs_apply]
  have hroll := φ.map_rolloutFrom (k := k) (m := j.1) (by omega) s (fun i ↦ fut ⟨i.1, by omega⟩)
  exact (congrArg (fun st ↦ R₂.response ⟨k + j.1, by omega⟩ st (fut j).1 (fut j).2)
    hroll.symm).trans (φ.map_response ⟨k + j.1, by omega⟩ _ _ _)

section PathwiseOps
variable (R : PathwiseRealization H₀ Inp Inn Out N)
/-- A `PathwiseRealization` is sufficient for `L` when its step responses match `L.respond`. -/
def PathwiseRealization.SufficientFor (L : CausalStepLaw H₀ Inp Obs Inn Out N) : Prop :=
  ∀ (k : Fin N) (h₀ : H₀) (w : Fin k.1 → Inp × Inn) (u : Inp) (ξ : Inn),
    R.response k (R.stateAt k.1 (Nat.le_of_lt k.2) h₀ w) u ξ =
      L.respond k (L.rolloutHistory k.1 (Nat.le_of_lt k.2) h₀ w) u ξ
/-- Characterization of `PathwiseRealization.SufficientFor`. -/
@[simp] theorem PathwiseRealization.sufficientFor_iff (L : CausalStepLaw H₀ Inp Obs Inn Out N) :
    R.SufficientFor L ↔ ∀ (k : Fin N) (h₀ : H₀) (w : Fin k.1 → Inp × Inn) (u : Inp) (ξ : Inn),
      R.response k (R.stateAt k.1 (Nat.le_of_lt k.2) h₀ w) u ξ =
        L.respond k (L.rolloutHistory k.1 (Nat.le_of_lt k.2) h₀ w) u ξ := by rfl
/-- Reachable states are closed under single-step transitions `R.step`. -/
theorem PathwiseRealization.isReachableState_step (k : Fin N) {s : R.Carrier k.castSucc}
    (hs : R.IsReachableState k.castSucc s) (u : Inp) (ξ : Inn) :
    R.IsReachableState k.succ (R.step k s u ξ) := by
  rw [PathwiseRealization.isReachableState_iff] at hs ⊢; rcases hs with ⟨h₀, w, rfl⟩
  exact ⟨h₀, Fin.snoc w (u, ξ), by simp only [PathwiseRealization.stateAt_succ, Fin.val_succ,
    Fin.val_castSucc, Fin.snoc_castSucc, Fin.snoc_last]⟩
/-- Restriction of any `PathwiseRealization` to its subtype of reachable states at each step. -/
@[expose] def PathwiseRealization.reachableSubrealization :
    PathwiseRealization H₀ Inp Inn Out N where
  Carrier idx := {s : R.Carrier idx // R.IsReachableState idx s}
  init h₀ := ⟨R.init h₀, (R.isReachableState_iff 0 _).mpr
    ⟨h₀, Fin.elim0, R.stateAt_zero (Nat.zero_le N) h₀ Fin.elim0⟩⟩
  step k s u ξ := ⟨R.step k s.1 u ξ, R.isReachableState_step k s.2 u ξ⟩
  response k s u ξ := R.response k s.1 u ξ
private def PathwiseRealization.subtypeHom : RealizationHom R.reachableSubrealization R :=
  ⟨fun _ s ↦ s.1, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
/-- Underlying state of `R.reachableSubrealization.stateAt` agrees with `R.stateAt`. -/
@[simp] theorem PathwiseRealization.reachableSubrealization_stateAt_val (k : ℕ) (hk : k ≤ N)
    (h₀ : H₀) (w : Fin k → Inp × Inn) :
    (R.reachableSubrealization.stateAt k hk h₀ w).1 = R.stateAt k hk h₀ w :=
  R.subtypeHom.map_stateAt k hk h₀ w
/-- Future outputs from a state of `R.reachableSubrealization` agree with those of `R`. -/
@[simp] theorem PathwiseRealization.reachableSubrealization_futureOutputs {k : ℕ} (hk : k ≤ N)
    (s : R.reachableSubrealization.Carrier ⟨k, Nat.lt_succ_of_le hk⟩)
    (fut : Fin (N - k) → Inp × Inn) :
    R.reachableSubrealization.futureOutputs hk s fut = R.futureOutputs hk s.1 fut :=
  (R.subtypeHom.futureOutputs_map hk s fut).symm
/-- Every state of `R.reachableSubrealization` is reachable. -/
theorem PathwiseRealization.isReachable_reachableSubrealization :
    R.reachableSubrealization.IsReachable := by
  rw [PathwiseRealization.isReachable_iff]; intro idx ⟨v, hv⟩
  obtain ⟨h₀, w, hvw⟩ := (R.isReachableState_iff idx v).mp hv
  exact (R.reachableSubrealization.isReachableState_iff idx ⟨v, hv⟩).mpr
    ⟨h₀, w, Subtype.ext ((R.reachableSubrealization_stateAt_val _ _ h₀ w).trans hvw)⟩
/-- Restricting to reachable states preserves sufficiency for `L`. -/
theorem PathwiseRealization.sufficientFor_reachableSubrealization_iff
    (L : CausalStepLaw H₀ Inp Obs Inn Out N) :
    R.reachableSubrealization.SufficientFor L ↔ R.SufficientFor L := by
  simp only [SufficientFor]; refine ⟨fun h k h₀ w u ξ ↦ ?_, fun h k h₀ w u ξ ↦ ?_⟩
  · have h' : R.response k (R.reachableSubrealization.stateAt k.1 (Nat.le_of_lt k.2) h₀ w).1 u ξ =
        L.respond k (L.rolloutHistory k.1 (Nat.le_of_lt k.2) h₀ w) u ξ := h k h₀ w u ξ
    rwa [R.reachableSubrealization_stateAt_val] at h'
  · change R.response k (R.reachableSubrealization.stateAt k.1 (Nat.le_of_lt k.2) h₀ w).1 u ξ = _
    rw [R.reachableSubrealization_stateAt_val]; exact h k h₀ w u ξ
private theorem step_heq_of_heq {i₁ i₂ : Fin N} {s₁ : R.Carrier i₁.castSucc}
    {s₂ : R.Carrier i₂.castSucc} {u₁ u₂ : Inp} {ξ₁ ξ₂ : Inn}
    (hi : i₁ = i₂) (hs : HEq s₁ s₂) (hu : u₁ = u₂) (hξ : ξ₁ = ξ₂) :
    HEq (R.step i₁ s₁ u₁ ξ₁) (R.step i₂ s₂ u₂ ξ₂) := by subst hi hu hξ; cases hs; rfl
private theorem response_eq_of_heq {i₁ i₂ : Fin N} {s₁ : R.Carrier i₁.castSucc}
    {s₂ : R.Carrier i₂.castSucc} {u₁ u₂ : Inp} {ξ₁ ξ₂ : Inn}
    (hi : i₁ = i₂) (hs : HEq s₁ s₂) (hu : u₁ = u₂) (hξ : ξ₁ = ξ₂) :
    R.response i₁ s₁ u₁ ξ₁ = R.response i₂ s₂ u₂ ξ₂ := by subst hi hu hξ; cases hs; rfl
private theorem rolloutFrom_step_heq {k m : ℕ} (hkm : (k + 1) + m ≤ N)
    (s : R.Carrier ⟨k, by omega⟩) (u : Inp) (ξ : Inn) (fut : Fin m → Inp × Inn) :
    HEq (R.rolloutFrom hkm (R.step ⟨k, by omega⟩ s u ξ) fut)
      (R.rolloutFrom (k := k) (m := m + 1) (by omega) s (Fin.cons (u, ξ) fut)) := by
  induction m with
  | zero =>
    simp only [PathwiseRealization.rolloutFrom_zero, PathwiseRealization.rolloutFrom_succ,
      Fin.last_zero, Fin.cons_zero]; exact heq_of_eq rfl
  | succ m ih =>
    rw [PathwiseRealization.rolloutFrom_succ, PathwiseRealization.rolloutFrom_succ]
    have hcons : (fun j : Fin (m + 1) ↦
        @Fin.cons (m + 1) (fun _ ↦ Inp × Inn) (u, ξ) fut j.castSucc) =
        @Fin.cons m (fun _ ↦ Inp × Inn) (u, ξ) (fun j : Fin m ↦ fut j.castSucc) := by
      funext j; cases j using Fin.cases with | zero => rfl | succ i => rw [Fin.castSucc_succ]; rfl
    rw [hcons]; refine step_heq_of_heq R (Fin.ext (by dsimp; omega))
      (ih (by omega) s fun j : Fin m ↦ fut j.castSucc) ?_ ?_ <;> rw [← Fin.succ_last, Fin.cons_succ]
/-- Pathwise predictive equivalence `StatesPredictivelyEquiv` is an equivalence relation. -/
theorem PathwiseRealization.equivalence_statesPredictivelyEquiv (idx : Fin (N + 1)) :
    Equivalence (R.StatesPredictivelyEquiv idx) where
  refl _ := (R.statesPredictivelyEquiv_iff idx _ _).mpr fun _ ↦ rfl
  symm h := (R.statesPredictivelyEquiv_iff idx _ _).mpr fun fut ↦
    (((R.statesPredictivelyEquiv_iff idx _ _).mp h) fut).symm
  trans h₁ h₂ := (R.statesPredictivelyEquiv_iff idx _ _).mpr fun fut ↦
    (((R.statesPredictivelyEquiv_iff idx _ _).mp h₁) fut).trans
      (((R.statesPredictivelyEquiv_iff idx _ _).mp h₂) fut)
/-- Setoid of pathwise predictively equivalent states at time `idx`. -/
@[expose] def PathwiseRealization.predictiveSetoid (idx : Fin (N + 1)) : Setoid (R.Carrier idx) :=
  ⟨R.StatesPredictivelyEquiv idx, R.equivalence_statesPredictivelyEquiv idx⟩
end PathwiseOps

/-- Two pathwise predictively equivalent states emit the same immediate step response. -/
theorem PathwiseRealization.response_eq_of_statesPredictivelyEquiv
    {R : PathwiseRealization H₀ Inp Inn Out N} {k : Fin N} {s s' : R.Carrier k.castSucc}
    (h : R.StatesPredictivelyEquiv k.castSucc s s') (u : Inp) (ξ : Inn) :
    R.response k s u ξ = R.response k s' u ξ := by
  rw [PathwiseRealization.statesPredictivelyEquiv_iff] at h; have hk : k.1 < N := k.2
  have heq := congrFun (h fun _ ↦ (u, ξ)) ⟨0, by dsimp; omega⟩
  simp only [PathwiseRealization.futureOutputs_apply, PathwiseRealization.rolloutFrom_zero,
    Nat.add_zero] at heq; exact heq
/-- Pathwise predictive equivalence is a right congruence under `R.step`. -/
theorem PathwiseRealization.statesPredictivelyEquiv_step
    {R : PathwiseRealization H₀ Inp Inn Out N} {k : Fin N} {s s' : R.Carrier k.castSucc}
    (h : R.StatesPredictivelyEquiv k.castSucc s s') (u : Inp) (ξ : Inn) :
    R.StatesPredictivelyEquiv k.succ (R.step k s u ξ) (R.step k s' u ξ) := by
  rw [PathwiseRealization.statesPredictivelyEquiv_iff] at h ⊢
  have hk : k.1 < N := k.2; intro fut; ext j
  have hj : j.1 < N - (k.1 + 1) := by simpa only [Fin.val_succ] using j.2
  let fut' : Fin (N - k.1) → Inp × Inn := fun i ↦
    if hi : i.1 = 0 then (u, ξ) else fut ⟨i.1 - 1, by simp only [Fin.val_succ]; have := i.2; omega⟩
  have hpref : (fun i : Fin (j.1 + 1) ↦ fut' ⟨i.1, by have := i.2; omega⟩) =
      Fin.cons (u, ξ) (fun i : Fin j.1 ↦
        fut ⟨i.1, by simp only [Fin.val_succ]; have := i.2; omega⟩) := by
    funext i; cases i using Fin.cases <;> simp [fut']
  have hshift : ∀ x : R.Carrier k.castSucc,
      R.futureOutputs (Nat.le_of_lt_succ k.succ.2) (R.step k x u ξ) fut j =
        R.futureOutputs (Nat.le_of_lt k.2) x fut' ⟨j.1 + 1, by omega⟩ := fun x ↦ by
    simp only [PathwiseRealization.futureOutputs_apply, Fin.val_succ, hpref]
    refine response_eq_of_heq R (Fin.ext (by dsimp; omega))
      (rolloutFrom_step_heq R (by omega) x u ξ
        (fun i ↦ fut ⟨i.1, by simp only [Fin.val_succ]; have := i.2; omega⟩)) ?_ ?_ <;> simp [fut']
  rw [hshift s, hshift s', h fut']

section StepLawQuotient
variable (L : CausalStepLaw H₀ Inp Obs Inn Out N)
/-- Canonical pathwise unifilar extended-history realization associated with any `CausalStepLaw`. -/
@[expose] def CausalStepLaw.historyRealization : PathwiseRealization H₀ Inp Inn Out N where
  Carrier idx := ExtendedHistory H₀ Inp Obs Inn Out idx.1
  init h₀ := (h₀, Fin.elim0)
  step k h u ξ := L.extendHistory k h u ξ
  response k h u ξ := L.respond k h u ξ
/-- At every step `k ≤ N`, `L.historyRealization.stateAt` coincides with `L.rolloutHistory`. -/
@[simp] theorem CausalStepLaw.historyRealization_stateAt (k : ℕ) (hk : k ≤ N) (h₀ : H₀)
    (w : Fin k → Inp × Inn) :
    L.historyRealization.stateAt k hk h₀ w = L.rolloutHistory k hk h₀ w := by
  induction k with
  | zero => rw [PathwiseRealization.stateAt_zero, CausalStepLaw.rolloutHistory_zero]; rfl
  | succ k ih => rw [PathwiseRealization.stateAt_succ, CausalStepLaw.rolloutHistory_succ, ← ih]; rfl
/-- The canonical extended-history realization `L.historyRealization` is sufficient for `L`. -/
theorem CausalStepLaw.sufficientFor_historyRealization : L.historyRealization.SufficientFor L := by
  intro k h₀ w u ξ; rw [L.historyRealization_stateAt]; rfl
/-- Canonical predictive quotient realization of `L` on reachable extended histories modulo
`StatesPredictivelyEquiv`. -/
@[expose] def CausalStepLaw.predictiveQuotient : PathwiseRealization H₀ Inp Inn Out N where
  Carrier idx := Quotient (L.historyRealization.reachableSubrealization.predictiveSetoid idx)
  init h₀ := Quotient.mk _ (L.historyRealization.reachableSubrealization.init h₀)
  step k q u ξ := Quotient.map' (fun s ↦ L.historyRealization.reachableSubrealization.step k s u ξ)
    (fun _ _ h ↦ L.historyRealization.reachableSubrealization.statesPredictivelyEquiv_step h u ξ) q
  response k q u ξ := Quotient.liftOn' q
    (fun s ↦ L.historyRealization.reachableSubrealization.response k s u ξ)
    (fun _ _ h ↦
      L.historyRealization.reachableSubrealization.response_eq_of_statesPredictivelyEquiv h u ξ)
/-- Canonical quotient homomorphism onto `L.predictiveQuotient`. -/
def CausalStepLaw.quotientHom :
    RealizationHom L.historyRealization.reachableSubrealization L.predictiveQuotient :=
  ⟨fun _ ↦ Quotient.mk _, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
/-- Every state of `L.predictiveQuotient` is reachable. -/
theorem CausalStepLaw.isReachable_predictiveQuotient : L.predictiveQuotient.IsReachable := by
  rw [PathwiseRealization.isReachable_iff]; intro idx q
  obtain ⟨s, rfl⟩ : ∃ s, L.quotientHom.map idx s = q := Quotient.inductionOn' q fun s ↦ ⟨s, rfl⟩
  have hR := (PathwiseRealization.isReachable_iff _).mp
    L.historyRealization.isReachable_reachableSubrealization idx s
  obtain ⟨h₀, w, rfl⟩ := (PathwiseRealization.isReachableState_iff _ idx s).mp hR
  exact (L.predictiveQuotient.isReachableState_iff idx _).mpr
    ⟨h₀, w, (L.quotientHom.map_stateAt idx.1 (Nat.le_of_lt_succ idx.2) h₀ w).symm⟩
/-- `L.predictiveQuotient` is sufficient for `L`. -/
theorem CausalStepLaw.sufficientFor_predictiveQuotient : L.predictiveQuotient.SufficientFor L := by
  intro k h₀ w u ξ
  have h1 : L.predictiveQuotient.stateAt k.1 (Nat.le_of_lt k.2) h₀ w =
      L.quotientHom.map k.castSucc
        (L.historyRealization.reachableSubrealization.stateAt k.1 (Nat.le_of_lt k.2) h₀ w) :=
    (L.quotientHom.map_stateAt k.1 (Nat.le_of_lt k.2) h₀ w).symm
  rw [h1, L.quotientHom.map_response]
  exact (L.historyRealization.sufficientFor_reachableSubrealization_iff L).mpr
    L.sufficientFor_historyRealization k h₀ w u ξ
/-- `L.predictiveQuotient` is behaviorally minimal. -/
theorem CausalStepLaw.isBehaviorallyMinimal_predictiveQuotient :
    L.predictiveQuotient.IsBehaviorallyMinimal := by
  rw [PathwiseRealization.isBehaviorallyMinimal_iff]; intro idx q₁ q₂ _ _ heq
  rw [PathwiseRealization.statesPredictivelyEquiv_iff] at heq
  obtain ⟨s₁, rfl⟩ : ∃ s, L.quotientHom.map idx s = q₁ := Quotient.inductionOn' q₁ fun s ↦ ⟨s, rfl⟩
  obtain ⟨s₂, rfl⟩ : ∃ s, L.quotientHom.map idx s = q₂ := Quotient.inductionOn' q₂ fun s ↦ ⟨s, rfl⟩
  refine Quotient.sound' ((PathwiseRealization.statesPredictivelyEquiv_iff _ idx s₁ s₂).mpr ?_)
  exact fun fut ↦ (L.quotientHom.futureOutputs_map (Nat.le_of_lt_succ idx.2) s₁ fut).symm.trans
    ((heq fut).trans (L.quotientHom.futureOutputs_map (Nat.le_of_lt_succ idx.2) s₂ fut))
private def historyInputsInnovations {k : ℕ} (h : ExtendedHistory H₀ Inp Obs Inn Out k) :
    Fin k → Inp × Inn := fun j ↦ ((h.2 j).input, (h.2 j).innovation)
private theorem rolloutHistory_fst_and_inputs : ∀ (k : ℕ) (hk : k ≤ N) (h₀ : H₀)
    (w : Fin k → Inp × Inn), (L.rolloutHistory k hk h₀ w).1 = h₀ ∧
      historyInputsInnovations (L.rolloutHistory k hk h₀ w) = w
  | 0, hk, h₀, w => by rw [L.rolloutHistory_zero hk h₀ w]; exact ⟨rfl, Subsingleton.elim _ w⟩
  | k + 1, hk, h₀, w => by
      obtain ⟨hfst, hw⟩ := rolloutHistory_fst_and_inputs k (Nat.le_of_succ_le hk) h₀
        (fun j ↦ w j.castSucc)
      rw [L.rolloutHistory_succ k hk h₀ w]
      refine ⟨(L.extendHistory_fst _ _ _ _).trans hfst, funext fun j ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => simp [historyInputsInnovations]
      | cast i => simpa only [historyInputsInnovations, L.extendHistory_snd, Fin.snoc_castSucc]
          using congrFun hw i
/-- Canonical homomorphism from reachable extended histories to any sufficient realization `R`. -/
def CausalStepLaw.historyToSufficientHom (R : PathwiseRealization H₀ Inp Inn Out N)
    (hSuff : R.SufficientFor L) :
    RealizationHom L.historyRealization.reachableSubrealization R where
  map idx s := R.stateAt idx.1 (Nat.le_of_lt_succ idx.2) s.1.1 (historyInputsInnovations s.1)
  map_init h₀ := R.stateAt_zero (Nat.zero_le N) h₀ _
  map_step k s u ξ := by
    let h : ExtendedHistory H₀ Inp Obs Inn Out k.1 := s.1
    have hw : (fun j : Fin k.1 ↦ historyInputsInnovations (L.extendHistory k h u ξ) j.castSucc) =
        historyInputsInnovations h := by funext j; simp [historyInputsInnovations]
    have hlast : historyInputsInnovations (L.extendHistory k h u ξ) (Fin.last k.1) = (u, ξ) := by
      simp [historyInputsInnovations]
    change R.stateAt (k.1 + 1) k.2 (L.extendHistory k h u ξ).1
        (historyInputsInnovations (L.extendHistory k h u ξ)) =
      R.step k (R.stateAt k.1 (Nat.le_of_lt k.2) h.1 (historyInputsInnovations h)) u ξ
    rw [R.stateAt_succ k.1 k.2, L.extendHistory_fst k h u ξ, hw, hlast]
  map_response k s u ξ := by
    rcases s with ⟨h, hs⟩
    obtain ⟨h₀, w, hEq⟩ := (L.historyRealization.isReachableState_iff k.castSucc h).mp hs
    let h' : ExtendedHistory H₀ Inp Obs Inn Out k.1 := h
    have hEq' : h' = L.rolloutHistory k.1 (Nat.le_of_lt k.2) h₀ w :=
      hEq.symm.trans (L.historyRealization_stateAt k.1 (Nat.le_of_lt k.2) h₀ w)
    change R.response k (R.stateAt k.1 (Nat.le_of_lt k.2) h'.1 (historyInputsInnovations h')) u ξ =
      L.respond k h' u ξ
    obtain ⟨hfst, hinp⟩ := rolloutHistory_fst_and_inputs L k.1 (Nat.le_of_lt k.2) h₀ w
    rw [hEq', hfst, hinp]; exact hSuff k h₀ w u ξ
/-- Universal quotient property of `L.predictiveQuotient`: every reachable sufficient realization
`R` of `L` admits a unique `RealizationHom` to `L.predictiveQuotient`, which is surjective. -/
theorem CausalStepLaw.existsUnique_surjective_hom_predictiveQuotient
    (R : PathwiseRealization H₀ Inp Inn Out N) (hReach : R.IsReachable)
    (hSuff : R.SufficientFor L) :
    ∃! π : RealizationHom R L.predictiveQuotient, ∀ idx, Function.Surjective (π.map idx) := by
  have hReach' := (PathwiseRealization.isReachable_iff R).mp hReach
  let φ := L.historyToSufficientHom R hSuff
  have hφ_surj : ∀ idx : Fin (N + 1), Function.Surjective (φ.map idx) := fun idx s ↦ by
    obtain ⟨h₀, w, rfl⟩ := (PathwiseRealization.isReachableState_iff R idx s).mp (hReach' idx s)
    refine ⟨L.historyRealization.reachableSubrealization.stateAt idx.1
      (Nat.le_of_lt_succ idx.2) h₀ w, ?_⟩
    change R.stateAt idx.1 _ _ _ = _
    rw [L.historyRealization.reachableSubrealization_stateAt_val, L.historyRealization_stateAt]
    obtain ⟨hfst, hinp⟩ := rolloutHistory_fst_and_inputs L idx.1 (Nat.le_of_lt_succ idx.2) h₀ w
    rw [hfst, hinp]
  have hquot_eq : ∀ (idx : Fin (N + 1)) (x₁ x₂),
      φ.map idx x₁ = φ.map idx x₂ → L.quotientHom.map idx x₁ = L.quotientHom.map idx x₂ :=
    fun idx x₁ x₂ hmap ↦ Quotient.sound'
      ((PathwiseRealization.statesPredictivelyEquiv_iff _ idx x₁ x₂).mpr fun fut ↦ by
        rw [← φ.futureOutputs_map (Nat.le_of_lt_succ idx.2) x₁ fut,
          ← φ.futureOutputs_map (Nat.le_of_lt_succ idx.2) x₂ fut, hmap])
  let πMap : ∀ idx : Fin (N + 1), R.Carrier idx → L.predictiveQuotient.Carrier idx :=
    fun idx s ↦ L.quotientHom.map idx (Classical.choose (hφ_surj idx s))
  have hπ_spec : ∀ idx x, πMap idx (φ.map idx x) = L.quotientHom.map idx x := fun idx x ↦
    hquot_eq idx _ x (Classical.choose_spec (hφ_surj idx (φ.map idx x)))
  let π : RealizationHom R L.predictiveQuotient :=
    { map := πMap
      map_init := fun h₀ ↦ by rw [← φ.map_init h₀, hπ_spec]; exact L.quotientHom.map_init h₀
      map_step := fun k s u ξ ↦ by
        obtain ⟨x, rfl⟩ := hφ_surj k.castSucc s
        rw [← φ.map_step, hπ_spec, hπ_spec]; exact L.quotientHom.map_step k x u ξ
      map_response := fun k s u ξ ↦ by
        obtain ⟨x, rfl⟩ := hφ_surj k.castSucc s
        rw [hπ_spec, L.quotientHom.map_response, ← φ.map_response] }
  refine ⟨π, fun idx q ↦ Quotient.inductionOn' q fun x ↦ ⟨φ.map idx x, hπ_spec idx x⟩,
    fun π' _ ↦ RealizationHom.ext fun idx s ↦ ?_⟩
  obtain ⟨h₀, w, rfl⟩ := (PathwiseRealization.isReachableState_iff R idx s).mp (hReach' idx s)
  rw [π'.map_stateAt, π.map_stateAt]

/-- Explicit transition--response isomorphism between any behaviorally minimal reachable sufficient
realization `R` of `L` and `L.predictiveQuotient`. -/
noncomputable def CausalStepLaw.realizationEquivPredictiveQuotient
    (R : PathwiseRealization H₀ Inp Inn Out N) (hReach : R.IsReachable)
    (hSuff : R.SufficientFor L) (hMin : R.IsBehaviorallyMinimal) :
    RealizationEquiv R L.predictiveQuotient := by
  have hReach' := (PathwiseRealization.isReachable_iff R).mp hReach
  have hMin' := (PathwiseRealization.isBehaviorallyMinimal_iff R).mp hMin
  let hEx := L.existsUnique_surjective_hom_predictiveQuotient R hReach hSuff
  let π : RealizationHom R L.predictiveQuotient := Classical.choose hEx.exists
  have hBij : ∀ idx : Fin (N + 1), Function.Bijective (π.map idx) := fun idx ↦
    ⟨fun s₁ s₂ hEq ↦ hMin' idx s₁ s₂ (hReach' idx s₁) (hReach' idx s₂)
      ((PathwiseRealization.statesPredictivelyEquiv_iff R idx s₁ s₂).mpr fun fut ↦ by
        rw [← π.futureOutputs_map (Nat.le_of_lt_succ idx.2) s₁ fut,
          ← π.futureOutputs_map (Nat.le_of_lt_succ idx.2) s₂ fut, hEq]),
      Classical.choose_spec hEx.exists idx⟩
  exact ⟨fun idx ↦ Equiv.ofBijective (π.map idx) (hBij idx), π.map_init, π.map_step, π.map_response⟩

/-- Every behaviorally minimal reachable sufficient realization of `L` is isomorphic to
`L.predictiveQuotient`. -/
theorem CausalStepLaw.nonempty_realizationEquiv_predictiveQuotient
    (R : PathwiseRealization H₀ Inp Inn Out N) (hReach : R.IsReachable)
    (hSuff : R.SufficientFor L) (hMin : R.IsBehaviorallyMinimal) :
    Nonempty (RealizationEquiv R L.predictiveQuotient) :=
  ⟨L.realizationEquivPredictiveQuotient R hReach hSuff hMin⟩
end StepLawQuotient
end RealizationTheory

/-! ### 3. Incidence-algebra completeness, scalar observables, and lattice specializations -/
section MobiusSection
variable {P H : Type*} [PartialOrder P] [LocallyFiniteOrderBot P] [AddCommGroup H]
/-- Reconstructing responses from the Möbius pure interventional effects of `F` recovers `F`. -/
@[simp] theorem reconstructResponse_interventionalEffect (F : P → H) :
    reconstructResponse (interventionalEffect F) = F := by
  rw [reconstructResponse_def, interventionalEffect_def]
  let _ : LocallyFiniteOrder P := PaperLib.Order.locallyFiniteOrderOfBot P
  let _ : DecidableEq P := Classical.decEq P; exact Order.zetaLowerTransform_moebiusLowerTransform F
/-- Applying `interventionalEffect` to `reconstructResponse ζ` recovers `ζ`. -/
@[simp] theorem interventionalEffect_reconstructResponse (ζ : P → H) :
    interventionalEffect (reconstructResponse ζ) = ζ := by
  rw [interventionalEffect_def, reconstructResponse_def]
  let _ : LocallyFiniteOrder P := PaperLib.Order.locallyFiniteOrderOfBot P
  let _ : DecidableEq P := Classical.decEq P
  exact Order.moebiusLowerTransform_zetaLowerTransform ζ
/-- Equivalence between `reconstructResponse ζ = F` and `ζ = interventionalEffect F`. -/
theorem reconstructResponse_eq_iff {ζ F : P → H} :
    reconstructResponse ζ = F ↔ ζ = interventionalEffect F :=
  ⟨by rintro rfl; exact (interventionalEffect_reconstructResponse ζ).symm,
   by rintro rfl; exact reconstructResponse_interventionalEffect F⟩
/-- Existence and uniqueness of the incidence-algebra effect expansion `F(a) = ∑_{t ≤ a} ζ_t`. -/
theorem existsUnique_reconstructResponse_eq (F : P → H) :
    ∃! ζ : P → H, reconstructResponse ζ = F :=
  ⟨interventionalEffect F, reconstructResponse_interventionalEffect F,
    fun _ h ↦ reconstructResponse_eq_iff.mp h⟩
end MobiusSection

/-- Continuous linear scalar observables commute with incidence reconstruction. -/
theorem scalarObservable_reconstructResponse {P H : Type*} [Preorder P] [LocallyFiniteOrderBot P]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] (φ : H →L[ℝ] ℝ) (ζ : P → H) :
    scalarObservable φ (reconstructResponse ζ) = reconstructResponse (scalarObservable φ ζ) := by
  ext a; simp [map_sum]
/-- Continuous linear scalar observables commute with Möbius pure interventional effects. -/
theorem scalarObservable_interventionalEffect {P H : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H →L[ℝ] ℝ) (F : P → H) :
    scalarObservable φ (interventionalEffect F) = interventionalEffect (scalarObservable φ F) := by
  rw [← reconstructResponse_eq_iff, ← scalarObservable_reconstructResponse,
    reconstructResponse_interventionalEffect]
private theorem sum_powerset_neg_one_pow {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx _ =>
    rw [Finset.sum_powerset_insert hx,
      ite_eq_right_iff.mpr fun h ↦ (Finset.insert_ne_empty x S h).elim]
    have hneg : ∑ D ∈ S.powerset, (-1 : ℤ) ^ (insert x D).card =
        -(∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun D hD ↦ ?_
      rw [Finset.card_insert_of_notMem (fun hxD ↦ hx (Finset.mem_powerset.mp hD hxD)), pow_succ]
      ring
    rw [hneg, add_neg_cancel]
/-- Explicit Möbius function on the Boolean lattice `Finset ι`:
$\mu(B, T) = (-1)^{|T| - |B|}$ for $B \subseteq T$ and $0$ otherwise. -/
theorem mu_finset_eq {ι : Type*} [DecidableEq ι] (B T : Finset ι) :
    IncidenceAlgebra.mu ℤ B T = if B ⊆ T then (-1 : ℤ) ^ (T.card - B.card) else 0 := by
  let g : IncidenceAlgebra ℤ (Finset ι) :=
    ⟨fun X Y ↦ if X ⊆ Y then (-1 : ℤ) ^ (Y.card - X.card) else 0,
     fun _ _ hXY ↦ ite_eq_right_iff.mpr fun h ↦ (hXY h).elim⟩
  suffices hg : g = IncidenceAlgebra.mu ℤ by
    simpa [g] using congrFun (congrFun (congrArg DFunLike.coe hg.symm) B) T
  refine left_inv_eq_right_inv ?_ IncidenceAlgebra.zeta_mul_mu
  ext X Z hXZ; rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  have hbij : ∑ Y ∈ Finset.Icc X Z, g X Y * IncidenceAlgebra.zeta ℤ Y Z =
      ∑ D ∈ (Z \ X).powerset, (-1 : ℤ) ^ D.card := by
    refine Finset.sum_bij (fun Y _ ↦ Y \ X) ?_ ?_ ?_ ?_
    · exact fun Y hY ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_Icc.mp hY).2 Subset.rfl)
    · exact fun Y₁ h₁ Y₂ h₂ hEq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_Icc.mp h₁).1, hEq,
          Finset.union_sdiff_of_subset (Finset.mem_Icc.mp h₂).1]
    · intro D hD; have hDsub := Finset.mem_powerset.mp hD
      have hDisj : Disjoint D X :=
        Finset.disjoint_left.mpr fun x hxD hxX ↦ (Finset.mem_sdiff.mp (hDsub hxD)).2 hxX
      refine ⟨X ∪ D, Finset.mem_Icc.mpr ⟨Finset.subset_union_left,
        Finset.union_subset hXZ (hDsub.trans Finset.sdiff_subset)⟩, ?_⟩
      rw [Finset.union_comm, Finset.union_sdiff_cancel_right hDisj]
    · intro Y hY; obtain ⟨hXY, hYZ⟩ := Finset.mem_Icc.mp hY
      simp only [g, IncidenceAlgebra.coe_mk, ite_eq_left_iff.mpr fun h ↦ (h hXY).elim,
        IncidenceAlgebra.zeta_of_le hYZ, mul_one, Finset.card_sdiff, Finset.inter_eq_left.mpr hXY]
  rw [hbij, sum_powerset_neg_one_pow]
  have hempty : Z \ X = ∅ ↔ X = Z :=
    Finset.sdiff_eq_empty_iff_subset.trans ⟨Subset.antisymm hXZ, fun h ↦ h ▸ Subset.rfl⟩
  by_cases h : X = Z <;> simp [hempty, h]
/-- On `Finset ι`, Möbius pure interventional effects coincide with `booleanEffect`. -/
theorem interventionalEffect_finset_eq_booleanEffect {ι H : Type*} [DecidableEq ι]
    [AddCommGroup H] (F : Finset ι → H) : interventionalEffect F = booleanEffect F := by
  ext T; rw [interventionalEffect_eq_sum_mu, booleanEffect_apply, Finset.Iic_eq_powerset]
  exact Finset.sum_congr rfl fun B hB ↦ by
    rw [mu_finset_eq, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_powerset.mp hB)).elim]
/-- Explicit Möbius function on the finite chain `Fin (m + 1)`. -/
theorem mu_fin_chain {m : ℕ} (a b : Fin (m + 1)) :
    IncidenceAlgebra.mu ℤ a b = if a = b then 1 else if b.1 = a.1 + 1 then -1 else 0 := by
  let g : IncidenceAlgebra ℤ (Fin (m + 1)) :=
    ⟨fun x y ↦ if x = y then 1 else if y.1 = x.1 + 1 then -1 else 0, fun x y hxy ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ (hxy h.le).elim,
        ite_eq_right_iff.mpr fun h ↦ (hxy (Fin.le_def.mpr (by omega))).elim]⟩
  suffices hg : g = IncidenceAlgebra.mu ℤ by
    simpa [g] using congrFun (congrFun (congrArg DFunLike.coe hg.symm) a) b
  refine left_inv_eq_right_inv ?_ IncidenceAlgebra.zeta_mul_mu
  ext x z hxz; obtain rfl | hne := eq_or_ne x z
  · simp [g, IncidenceAlgebra.mul_apply]
  · have hlt : x.1 + 1 ≤ z.1 := by
      have hle : x.1 ≤ z.1 := hxz; have hne' : x.1 ≠ z.1 := fun hv ↦ hne (Fin.ext hv); omega
    let x1 : Fin (m + 1) := ⟨x.1 + 1, by omega⟩
    have hx_mem : x ∈ Finset.Icc x z := Finset.mem_Icc.mpr ⟨le_rfl, hxz⟩
    have hx1_mem : x1 ∈ (Finset.Icc x z).erase x :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [x1]),
        Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by simp [x1]), Fin.le_def.mpr hlt⟩⟩
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
      ← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx1_mem]
    have hrest : ∑ w ∈ ((Finset.Icc x z).erase x).erase x1,
        g x w * IncidenceAlgebra.zeta ℤ w z = 0 := Finset.sum_eq_zero fun w hw ↦ by
      have hwx1 : w.1 ≠ x.1 + 1 := fun hv ↦ (Finset.mem_erase.mp hw).1 (Fin.ext hv)
      have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [show g x w = 0 by simp [g, hwx.symm, hwx1], zero_mul]
    have hgx1 : g x x1 = -1 := by
      have hxx1 : x ≠ x1 := Fin.ne_of_val_ne (by simp [x1]); simp [g, hxx1, x1]
    rw [hrest, show g x x = 1 by simp [g], IncidenceAlgebra.zeta_of_le hxz, hgx1,
      IncidenceAlgebra.zeta_of_le (Fin.le_def.mpr hlt)]; norm_num
/-- Product factorization of the integer Möbius function on a product of two posets. -/
theorem mu_prod_eq_mul {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    [DecidableLE α] [DecidableLE β] (x y : α × β) :
    IncidenceAlgebra.mu ℤ x y = IncidenceAlgebra.mu ℤ x.1 y.1 * IncidenceAlgebra.mu ℤ x.2 y.2 := by
  rw [← IncidenceAlgebra.mu_prod_mu, IncidenceAlgebra.prod_apply]
/-- Product-of-two-chains Möbius formula on `Fin (m₁ + 1) × Fin (m₂ + 1)`. -/
theorem mu_prod_fin_chains {m₁ m₂ : ℕ} (x y : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    IncidenceAlgebra.mu ℤ x y =
      (if x.1 = y.1 then 1 else if y.1.1 = x.1.1 + 1 then -1 else 0) *
        (if x.2 = y.2 then 1 else if y.2.1 = x.2.1 + 1 then -1 else 0) := by
  rw [mu_prod_eq_mul, mu_fin_chain, mu_fin_chain]

/-! ### 4. Causal cyclic dynamics with no strict scalar Lyapunov function -/
/-- Deterministic three-cycle step update $x \mapsto x + 1 \pmod 3$ on `ZMod 3`. -/
def modThreeStep (x : ZMod 3) : ZMod 3 := x + 1
/-- Unapplied unfolding of `modThreeStep`. -/
theorem modThreeStep_def : modThreeStep = fun x : ZMod 3 ↦ x + 1 := by rfl
/-- Pointwise evaluation of `modThreeStep`. -/
@[simp] theorem modThreeStep_apply (x : ZMod 3) : modThreeStep x = x + 1 := by rfl
/-- Unifilar causal pathwise realization of `modThreeStep` over any finite horizon `N`. -/
def modThreeRealization (N : ℕ) : PathwiseRealization (ZMod 3) Unit Unit (ZMod 3) N where
  Carrier _ := ZMod 3; init x := x; step _ x _ _ := modThreeStep x
  response _ x _ _ := modThreeStep x
/-- The causal cyclic update `modThreeStep` admits no strict scalar Lyapunov function. -/
theorem not_exists_strictLyapunov_modThreeStep :
    ¬ ∃ V : ZMod 3 → ℝ, ∀ x : ZMod 3, V (modThreeStep x) < V x := by
  rintro ⟨V, hV⟩; have h0 := hV 0; have h1 := hV 1; have h2 := hV 2
  rw [modThreeStep_apply, show (0 + 1 : ZMod 3) = 1 from rfl] at h0
  rw [modThreeStep_apply, show (1 + 1 : ZMod 3) = 2 from rfl] at h1
  rw [modThreeStep_apply, show (2 + 1 : ZMod 3) = 0 by decide] at h2; linarith
end Papers.arxiv_2607_07206
