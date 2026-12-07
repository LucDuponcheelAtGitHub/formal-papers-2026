module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henson, Fabrizio Montesi,
   "Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)",
   arXiv:2602.15078, https://arxiv.org/abs/2602.15078, DOI: https://doi.org/10.4204/EPTCS.449.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_2602_15078.Abstractions

/-!
# Behavioural Equivalences on Labelled Transition Systems (`arXiv:2602.15078v2`, Section 5.1.1)

This module formalizes the parametric theory of behavioural preorders and equivalences on labelled
transition systems (`LTS`) presented in Section 5.1.1 of Christopher Henson and Fabrizio Montesi,
*"Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)"*
(`arXiv:2602.15078v2`), under standard Lean axioms:

1. **Simulation, Similarity, and Simulation Equivalence**:
   - `LTS.IsSimulation`: half-game simulation predicate on state relations, closed under identity,
     composition, union, and multistep word transitions `LTS.MTr`.
   - `LTS.Similarity`: largest simulation preorder (`IsPreorder State lts.Similarity`), together
     with the formal counterexample `similarity_not_equivalence` witnessing that similarity is not
     an equivalence relation in general.
   - `LTS.SimulationEquiv`: mutual similarity equivalence (`IsEquiv State lts.SimulationEquiv`),
     coarser than strong bisimilarity (`LTS.Bisimilarity.simulationEquiv`).
2. **Union and Bounded Join-Semilattice of Bisimulations**:
   - `Bisimulation.union`: the union `r ⊔ s` of two strong bisimulations is a strong bisimulation.
   - `Bisimulation`: bundled type of strong bisimulations on an `LTS`, equipped with
     `PartialOrder`, `SemilatticeSup`, `OrderBot` (`⊥ = empty relation`), `OrderTop`
     (`⊤ = lts.Bisimilarity`), and `BoundedOrder` instances integrating with Mathlib's order API.
3. **Trace Equivalence and Strict Refinement by Bisimilarity**:
   - `LTS.traces` and `LTS.TraceEquiv`: set of finite execution traces from a state and trace
     equivalence (`IsEquiv State lts.TraceEquiv`).
   - Inclusion hierarchy `lts.Bisimilarity ≤ lts.SimulationEquiv ≤ lts.TraceEquiv`.
   - Milner's canonical branching witness `branchingLTS` ($a.(b + c)$ vs. $a.b + a.c$) and
     `bisimilarity_strictly_finer_than_traceEquiv`, showing that strong bisimilarity is strictly
     finer than trace equivalence.
4. **Weak Bisimilarity and Proof Methods (Bisimulation Up-To and SW-Bisimulation)**:
   - `LTS.TauStar`, `LTS.WeakTr`, `LTS.IsWeakBisimulation`, and `LTS.WeakBisimilarity`:
     observational weak transitions and weak bisimilarity
     (`IsEquiv State (lts.WeakBisimilarity τ)`).
   - `LTS.UpToBisim` and `LTS.IsBisimulationUpTo`: Sangiorgi's bisimulation up-to bisimilarity
     method and its soundness theorem `LTS.IsBisimulationUpTo.bisimilarity`.
   - `LTS.IsSWBisimulation`: Sangiorgi's single-step challenge weak bisimulation method, its
     equivalence with full weak bisimulation `LTS.isSWBisimulation_iff_isWeakBisimulation`, and its
     soundness theorem `LTS.IsSWBisimulation.weakBisimilarity`.

## Main declarations

- `Papers.arxiv_2602_15078.LTS.IsSimulation`: simulation relation predicate on an `LTS`.
- `Papers.arxiv_2602_15078.LTS.Similarity`: similarity preorder on an `LTS`.
- `Papers.arxiv_2602_15078.similarity_not_equivalence`: counterexample showing `Similarity` is
  not an equivalence relation.
- `Papers.arxiv_2602_15078.LTS.SimulationEquiv`: mutual simulation equivalence on an `LTS`.
- `Papers.arxiv_2602_15078.Bisimulation.union`: union `r ⊔ s` of two strong bisimulations is a
  strong bisimulation.
- `Papers.arxiv_2602_15078.Bisimulation`: bundled strong bisimulations forming a bounded
  join-semilattice (`SemilatticeSup`, `BoundedOrder`).
- `Papers.arxiv_2602_15078.LTS.traces` / `Papers.arxiv_2602_15078.LTS.TraceEquiv`: execution
  traces and trace equivalence on an `LTS`.
- `Papers.arxiv_2602_15078.bisimilarity_strictly_finer_than_traceEquiv`: strong bisimilarity is
  strictly finer than trace equivalence.
- `Papers.arxiv_2602_15078.LTS.WeakTr` / `Papers.arxiv_2602_15078.LTS.WeakBisimilarity`:
  weak transitions and weak bisimilarity on an `LTS`.
- `Papers.arxiv_2602_15078.LTS.IsBisimulationUpTo.bisimilarity`: soundness of the bisimulation
  up-to bisimilarity method.
- `Papers.arxiv_2602_15078.LTS.IsSWBisimulation.weakBisimilarity`: soundness of the
  SW-bisimulation method for weak bisimilarity.

## Source correspondence

- Section 5.1.1 (`example.tex:195–197`): `LTS.IsSimulation`, `LTS.Similarity` (`IsPreorder`),
  `similarity_not_equivalence`, `LTS.SimulationEquiv`, `LTS.TraceEquiv`, `LTS.WeakBisimilarity`,
  equivalence relation instances, and strict inclusion of bisimilarity in trace equivalence
  (`bisimilarity_strictly_finer_than_traceEquiv`).
- Section 5.1.1 (`example.tex:199`): `Bisimulation.union` and the bounded join-semilattice
  structure on `Bisimulation lts`.
- Section 5.1.1 (`example.tex:207–208`): soundness of the bisimulation up-to method
  (`LTS.IsBisimulationUpTo.bisimilarity`) and the SW-bisimulation method
  (`LTS.IsSWBisimulation.weakBisimilarity`).
-/

public section

namespace Papers.arxiv_2602_15078

open scoped Papers.arxiv_2602_15078

universe u v

namespace LTS

variable {State : Type u} {Label : Type v}

/-! ## Simulation, Similarity, and Simulation Equivalence -/

/-- A binary relation `r` on states is a simulation if whenever `r s₁ s₂` and `s₁` makes a
labelled transition `s₁ -μ→ s₁'`, state `s₂` can match it with a transition `s₂ -μ→ s₂'` such that
`r s₁' s₂'`. -/
@[expose] def IsSimulation (lts : LTS State Label) (r : State → State → Prop) : Prop :=
  ∀ s₁ s₂, r s₁ s₂ → ∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂'

theorem isSimulation_def (lts : LTS State Label) (r : State → State → Prop) :
    lts.IsSimulation r =
      ∀ s₁ s₂, r s₁ s₂ → ∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂' :=
  rfl

@[grind =]
theorem isSimulation_iff (lts : LTS State Label) (r : State → State → Prop) :
    lts.IsSimulation r ↔
      ∀ s₁ s₂, r s₁ s₂ → ∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂' :=
  Iff.rfl

theorem IsSimulation.step {lts : LTS State Label} {r : State → State → Prop}
    (hs : lts.IsSimulation r) {s₁ s₂ s₁' : State} {μ : Label}
    (hr : r s₁ s₂) (htr : lts.Tr s₁ μ s₁') :
    ∃ s₂', lts.Tr s₂ μ s₂' ∧ r s₁' s₂' :=
  hs s₁ s₂ hr μ s₁' htr

/-- The equality relation on states is a simulation. -/
theorem isSimulation_eq (lts : LTS State Label) :
    lts.IsSimulation (· = ·) := by
  intro s₁ s₂ h μ s₁' htr
  subst h
  exact ⟨s₁', htr, rfl⟩

/-- The empty relation `⊥` is a simulation. -/
theorem isSimulation_bot (lts : LTS State Label) :
    lts.IsSimulation ⊥ := by
  intro _ _ h
  exact False.elim h

/-- The relational composition of two simulations is a simulation. -/
theorem IsSimulation.comp {lts : LTS State Label} {r₁ r₂ : State → State → Prop}
    (hs₁ : lts.IsSimulation r₁) (hs₂ : lts.IsSimulation r₂) :
    lts.IsSimulation (fun s₁ s₃ ↦ ∃ s₂, r₁ s₁ s₂ ∧ r₂ s₂ s₃) := by
  rintro s₁ s₃ ⟨s₂, hr₁, hr₂⟩ μ s₁' htr₁
  rcases hs₁.step hr₁ htr₁ with ⟨s₂', htr₂, hr₁'⟩
  rcases hs₂.step hr₂ htr₂ with ⟨s₃', htr₃, hr₂'⟩
  exact ⟨s₃', htr₃, s₂', hr₁', hr₂'⟩

/-- The union `r ⊔ s` of two simulations is a simulation. -/
theorem IsSimulation.sup {lts : LTS State Label} {r s : State → State → Prop}
    (hr : lts.IsSimulation r) (hs : lts.IsSimulation s) :
    lts.IsSimulation (r ⊔ s) := by
  intro s₁ s₂ hrs μ s₁' htr
  rcases hrs with hr₁₂ | hs₁₂
  · rcases hr.step hr₁₂ htr with ⟨s₂', htr', hr'⟩
    exact ⟨s₂', htr', Or.inl hr'⟩
  · rcases hs.step hs₁₂ htr with ⟨s₂', htr', hs'⟩
    exact ⟨s₂', htr', Or.inr hs'⟩

/-- Alias for `IsSimulation.sup`: the union of two simulations is a simulation. -/
theorem IsSimulation.union {lts : LTS State Label} {r s : State → State → Prop}
    (hr : lts.IsSimulation r) (hs : lts.IsSimulation s) :
    lts.IsSimulation (r ⊔ s) :=
  hr.sup hs

/-- Any simulation lifts from single-step transitions `lts.Tr` to multistep word transitions
`lts.MTr`. -/
theorem IsSimulation.mtr {lts : LTS State Label} {r : State → State → Prop}
    (hs : lts.IsSimulation r) {s₁ s₂ s₁' : State} {w : List Label}
    (hr : r s₁ s₂) (hmtr : lts.MTr s₁ w s₁') :
    ∃ s₂', lts.MTr s₂ w s₂' ∧ r s₁' s₂' := by
  induction hmtr generalizing s₂ with
  | refl => exact ⟨s₂, MTr.refl s₂, hr⟩
  | step htr _ ih =>
    rcases hs.step hr htr with ⟨s₂', htr₂, hr'⟩
    rcases ih hr' with ⟨s₂'', hmtr₂, hr''⟩
    exact ⟨s₂'', MTr.step htr₂ hmtr₂, hr''⟩

/-- Every strong bisimulation is a simulation in the forward direction. -/
theorem IsBisimulation.isSimulation_left {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) : lts.IsSimulation r :=
  fun s₁ s₂ hr ↦ (hb s₁ s₂ hr).1

/-- The converse of every strong bisimulation is a simulation. -/
theorem IsBisimulation.isSimulation_right {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) : lts.IsSimulation (fun s₁ s₂ ↦ r s₂ s₁) :=
  hb.inv.isSimulation_left

/-- Strong bisimulations lift to multistep word transitions in the left-to-right direction. -/
theorem IsBisimulation.mtr_left {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) {s₁ s₂ s₁' : State} {w : List Label}
    (hr : r s₁ s₂) (hmtr : lts.MTr s₁ w s₁') :
    ∃ s₂', lts.MTr s₂ w s₂' ∧ r s₁' s₂' :=
  hb.isSimulation_left.mtr hr hmtr

/-- Strong bisimulations lift to multistep word transitions in the right-to-left direction. -/
theorem IsBisimulation.mtr_right {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) {s₁ s₂ s₂' : State} {w : List Label}
    (hr : r s₁ s₂) (hmtr : lts.MTr s₂ w s₂') :
    ∃ s₁', lts.MTr s₁ w s₁' ∧ r s₁' s₂' :=
  hb.isSimulation_right.mtr hr hmtr

/-- Similarity preorder on an `LTS`: state `s₂` simulates `s₁` if they are related by some
simulation relation. -/
@[expose] def Similarity (lts : LTS State Label) (s₁ s₂ : State) : Prop :=
  ∃ r, lts.IsSimulation r ∧ r s₁ s₂

theorem similarity_def (lts : LTS State Label) (s₁ s₂ : State) :
    lts.Similarity s₁ s₂ = ∃ r, lts.IsSimulation r ∧ r s₁ s₂ :=
  rfl

@[grind =]
theorem similarity_iff (lts : LTS State Label) (s₁ s₂ : State) :
    lts.Similarity s₁ s₂ ↔ ∃ r, lts.IsSimulation r ∧ r s₁ s₂ :=
  Iff.rfl

@[refl]
theorem Similarity.refl (lts : LTS State Label) (s : State) :
    lts.Similarity s s :=
  ⟨(· = ·), lts.isSimulation_eq, rfl⟩

theorem Similarity.trans {lts : LTS State Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.Similarity s₁ s₂) (h₂ : lts.Similarity s₂ s₃) :
    lts.Similarity s₁ s₃ := by
  rcases h₁ with ⟨r₁, hs₁, hr₁⟩
  rcases h₂ with ⟨r₂, hs₂, hr₂⟩
  exact ⟨fun a c ↦ ∃ b, r₁ a b ∧ r₂ b c, hs₁.comp hs₂, s₂, hr₁, hr₂⟩

scoped instance instIsPreorderSimilarity (lts : LTS State Label) :
    IsPreorder State lts.Similarity where
  refl := Similarity.refl lts
  trans _ _ _ := Similarity.trans

/-- Similarity is itself a simulation (the largest simulation on `lts`). -/
theorem isSimulation_similarity (lts : LTS State Label) :
    lts.IsSimulation lts.Similarity := by
  rintro s₁ s₂ ⟨r, hs, hr⟩ μ s₁' htr
  rcases hs.step hr htr with ⟨s₂', htr', hr'⟩
  exact ⟨s₂', htr', r, hs, hr'⟩

theorem Similarity.step {lts : LTS State Label} {s₁ s₂ s₁' : State} {μ : Label}
    (h : lts.Similarity s₁ s₂) (htr : lts.Tr s₁ μ s₁') :
    ∃ s₂', lts.Tr s₂ μ s₂' ∧ lts.Similarity s₁' s₂' :=
  lts.isSimulation_similarity.step h htr

theorem Similarity.mtr {lts : LTS State Label} {s₁ s₂ s₁' : State} {w : List Label}
    (h : lts.Similarity s₁ s₂) (hmtr : lts.MTr s₁ w s₁') :
    ∃ s₂', lts.MTr s₂ w s₂' ∧ lts.Similarity s₁' s₂' :=
  lts.isSimulation_similarity.mtr h hmtr

/-- Strong bisimilarity implies similarity. -/
theorem Bisimilarity.similarity {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.Bisimilarity s₁ s₂) : lts.Similarity s₁ s₂ := by
  rcases h with ⟨r, hb, hr⟩
  exact ⟨r, hb.isSimulation_left, hr⟩

/-- Simulation equivalence (mutual similarity) on an `LTS`: two states are simulation-equivalent
if each simulates the other. -/
@[expose] def SimulationEquiv (lts : LTS State Label) (s₁ s₂ : State) : Prop :=
  lts.Similarity s₁ s₂ ∧ lts.Similarity s₂ s₁

theorem simulationEquiv_def (lts : LTS State Label) (s₁ s₂ : State) :
    lts.SimulationEquiv s₁ s₂ = (lts.Similarity s₁ s₂ ∧ lts.Similarity s₂ s₁) :=
  rfl

@[simp, grind =]
theorem simulationEquiv_iff (lts : LTS State Label) (s₁ s₂ : State) :
    lts.SimulationEquiv s₁ s₂ ↔ lts.Similarity s₁ s₂ ∧ lts.Similarity s₂ s₁ :=
  Iff.rfl

@[refl]
theorem SimulationEquiv.refl (lts : LTS State Label) (s : State) :
    lts.SimulationEquiv s s :=
  ⟨Similarity.refl lts s, Similarity.refl lts s⟩

@[symm]
theorem SimulationEquiv.symm {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.SimulationEquiv s₁ s₂) : lts.SimulationEquiv s₂ s₁ :=
  ⟨h.2, h.1⟩

theorem SimulationEquiv.trans {lts : LTS State Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.SimulationEquiv s₁ s₂) (h₂ : lts.SimulationEquiv s₂ s₃) :
    lts.SimulationEquiv s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Simulation equivalence is an equivalence relation on states. -/
theorem equivalence_simulationEquiv (lts : LTS State Label) :
    Equivalence lts.SimulationEquiv :=
  ⟨SimulationEquiv.refl lts, SimulationEquiv.symm, SimulationEquiv.trans⟩

scoped instance instIsEquivSimulationEquiv (lts : LTS State Label) :
    IsEquiv State lts.SimulationEquiv where
  refl := SimulationEquiv.refl lts
  trans _ _ _ := SimulationEquiv.trans
  symm _ _ := SimulationEquiv.symm

/-- Strong bisimilarity implies simulation equivalence. -/
theorem Bisimilarity.simulationEquiv {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.Bisimilarity s₁ s₂) : lts.SimulationEquiv s₁ s₂ :=
  ⟨h.similarity, h.symm.similarity⟩

/-- Strong bisimilarity is finer than or equal to simulation equivalence. -/
theorem bisimilarity_le_simulationEquiv (lts : LTS State Label) :
    lts.Bisimilarity ≤ lts.SimulationEquiv :=
  fun _ _ h ↦ h.simulationEquiv

theorem Bisimilarity.mtr_left {lts : LTS State Label} {s₁ s₂ s₁' : State} {w : List Label}
    (h : lts.Bisimilarity s₁ s₂) (hmtr : lts.MTr s₁ w s₁') :
    ∃ s₂', lts.MTr s₂ w s₂' ∧ lts.Bisimilarity s₁' s₂' :=
  lts.isBisimulation_bisimilarity.mtr_left h hmtr

theorem Bisimilarity.mtr_right {lts : LTS State Label} {s₁ s₂ s₂' : State} {w : List Label}
    (h : lts.Bisimilarity s₁ s₂) (hmtr : lts.MTr s₂ w s₂') :
    ∃ s₁', lts.MTr s₁ w s₁' ∧ lts.Bisimilarity s₁' s₂' :=
  lts.isBisimulation_bisimilarity.mtr_right h hmtr

/-! ## Lattice Closure Properties of Strong Bisimulations -/

/-- The empty relation `⊥` is a strong bisimulation. -/
theorem isBisimulation_bot (lts : LTS State Label) :
    lts.IsBisimulation ⊥ := by
  intro _ _ h
  exact False.elim h

/-- The union `r ⊔ s` of two strong bisimulations is a strong bisimulation. -/
theorem IsBisimulation.sup {lts : LTS State Label} {r s : State → State → Prop}
    (hrb : lts.IsBisimulation r) (hsb : lts.IsBisimulation s) :
    lts.IsBisimulation (r ⊔ s) := by
  intro s₁ s₂ hrs
  rcases hrs with hr | hs
  · constructor
    · intro μ s₁' htr
      rcases hrb.step_left hr htr with ⟨s₂', htr', hr'⟩
      exact ⟨s₂', htr', Or.inl hr'⟩
    · intro μ s₂' htr
      rcases hrb.step_right hr htr with ⟨s₁', htr', hr'⟩
      exact ⟨s₁', htr', Or.inl hr'⟩
  · constructor
    · intro μ s₁' htr
      rcases hsb.step_left hs htr with ⟨s₂', htr', hs'⟩
      exact ⟨s₂', htr', Or.inr hs'⟩
    · intro μ s₂' htr
      rcases hsb.step_right hs htr with ⟨s₁', htr', hs'⟩
      exact ⟨s₁', htr', Or.inr hs'⟩

/-- Alias for `IsBisimulation.sup`: the union of two strong bisimulations is a strong
bisimulation. -/
theorem IsBisimulation.union {lts : LTS State Label} {r s : State → State → Prop}
    (hrb : lts.IsBisimulation r) (hsb : lts.IsBisimulation s) :
    lts.IsBisimulation (r ⊔ s) :=
  hrb.sup hsb

/-- The indexed supremum of any family of strong bisimulations is a strong bisimulation. -/
theorem isBisimulation_iSup {ι : Sort*} {lts : LTS State Label}
    {f : ι → State → State → Prop} (hf : ∀ i, lts.IsBisimulation (f i)) :
    lts.IsBisimulation (⨆ i, f i) := by
  intro s₁ s₂ h
  simp only [iSup_apply, iSup_Prop_eq] at h
  rcases h with ⟨i, hi⟩
  have hb := hf i
  constructor
  · intro μ s₁' htr
    rcases hb.step_left hi htr with ⟨s₂', htr', hi'⟩
    refine ⟨s₂', htr', ?_⟩
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨i, hi'⟩
  · intro μ s₂' htr
    rcases hb.step_right hi htr with ⟨s₁', htr', hi'⟩
    refine ⟨s₁', htr', ?_⟩
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨i, hi'⟩

/-- The supremum of any set of strong bisimulations is a strong bisimulation. -/
theorem isBisimulation_sSup {lts : LTS State Label} {S : Set (State → State → Prop)}
    (hS : ∀ r ∈ S, lts.IsBisimulation r) :
    lts.IsBisimulation (sSup S) := by
  rw [sSup_eq_iSup]
  exact isBisimulation_iSup fun r ↦ isBisimulation_iSup fun hr ↦ hS r hr

/-- Every strong bisimulation is contained in strong bisimilarity. -/
theorem IsBisimulation.le_bisimilarity {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) : r ≤ lts.Bisimilarity :=
  fun _ _ hr ↦ ⟨r, hb, hr⟩

end LTS

/-! ## Bundled Join-Semilattice of Bisimulations -/

/-- A bundled strong bisimulation on a labelled transition system `lts`, consisting of a binary
state relation `rel` together with a proof `isBisimulation` that `rel` is a strong bisimulation. -/
@[expose] def Bisimulation {State : Type u} {Label : Type v} (lts : LTS State Label) :
    Type u :=
  { r : State → State → Prop // lts.IsBisimulation r }

namespace Bisimulation

variable {State : Type u} {Label : Type v} {lts : LTS State Label}

/-- The underlying binary relation on states. -/
@[expose] def rel (b : Bisimulation lts) : State → State → Prop :=
  b.1

/-- Proof that `b.rel` is a strong bisimulation on `lts`. -/
theorem isBisimulation (b : Bisimulation lts) : lts.IsBisimulation b.rel :=
  b.2

/-- Extensionality for `Bisimulation lts`: two bisimulations with the same underlying relation
are equal. -/
@[ext]
theorem ext {b₁ b₂ : Bisimulation lts} (h : b₁.rel = b₂.rel) : b₁ = b₂ :=
  Subtype.ext h

/-- The union `r ⊔ s` of two strong bisimulations on `lts` is a strong bisimulation. -/
theorem union {r s : State → State → Prop}
    (hrb : lts.IsBisimulation r) (hsb : lts.IsBisimulation s) :
    lts.IsBisimulation (r ⊔ s) :=
  hrb.sup hsb

/-- Inclusion order on bundled strong bisimulations. -/
scoped instance instLE (lts : LTS State Label) : LE (Bisimulation lts) where
  le b₁ b₂ := b₁.rel ≤ b₂.rel

/-- Strict inclusion order on bundled strong bisimulations. -/
scoped instance instLT (lts : LTS State Label) : LT (Bisimulation lts) where
  lt b₁ b₂ := b₁.rel < b₂.rel

@[simp, grind =]
theorem le_iff (b₁ b₂ : Bisimulation lts) :
    b₁ ≤ b₂ ↔ b₁.rel ≤ b₂.rel :=
  Iff.rfl

@[simp, grind =]
theorem lt_iff (b₁ b₂ : Bisimulation lts) :
    b₁ < b₂ ↔ b₁.rel < b₂.rel :=
  Iff.rfl

/-- `PartialOrder` structure on bundled strong bisimulations by relation inclusion. -/
scoped instance instPartialOrder (lts : LTS State Label) : PartialOrder (Bisimulation lts) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ s₁ s₂ h := h₂₃ s₁ s₂ (h₁₂ s₁ s₂ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁₂ h₂₁ := Bisimulation.ext (le_antisymm h₁₂ h₂₁)

/-- Binary join (`max`) on bundled strong bisimulations given by relational union. -/
scoped instance instMax (lts : LTS State Label) : Max (Bisimulation lts) where
  max b₁ b₂ := ⟨b₁.rel ⊔ b₂.rel, union b₁.isBisimulation b₂.isBisimulation⟩

/-- Join-semilattice structure on bundled strong bisimulations under relational union. -/
scoped instance instSemilatticeSup (lts : LTS State Label) :
    SemilatticeSup (Bisimulation lts) where
  sup b₁ b₂ := ⟨b₁.rel ⊔ b₂.rel, union b₁.isBisimulation b₂.isBisimulation⟩
  le_sup_left _ _ _ _ := Or.inl
  le_sup_right _ _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ s₁ s₂ h := h.elim (h₁ s₁ s₂) (h₂ s₁ s₂)

@[simp, grind =]
theorem sup_rel (b₁ b₂ : Bisimulation lts) :
    (b₁ ⊔ b₂).rel = b₁.rel ⊔ b₂.rel :=
  rfl

/-- Bottom element of `Bisimulation lts` given by the empty relation `⊥`. -/
scoped instance instBot (lts : LTS State Label) : Bot (Bisimulation lts) where
  bot := ⟨⊥, lts.isBisimulation_bot⟩

/-- `OrderBot` structure on `Bisimulation lts` with the empty relation as `⊥`. -/
scoped instance instOrderBot (lts : LTS State Label) : OrderBot (Bisimulation lts) where
  bot := ⊥
  bot_le _ _ _ := False.elim

@[simp, grind =]
theorem bot_rel (lts : LTS State Label) :
    (⊥ : Bisimulation lts).rel = ⊥ :=
  rfl

/-- Top element of `Bisimulation lts` given by strong bisimilarity `lts.Bisimilarity`. -/
scoped instance instTop (lts : LTS State Label) : Top (Bisimulation lts) where
  top := ⟨lts.Bisimilarity, lts.isBisimulation_bisimilarity⟩

/-- `OrderTop` structure on `Bisimulation lts` with `lts.Bisimilarity` as `⊤`. -/
scoped instance instOrderTop (lts : LTS State Label) : OrderTop (Bisimulation lts) where
  top := ⊤
  le_top b := b.isBisimulation.le_bisimilarity

@[simp, grind =]
theorem top_rel (lts : LTS State Label) :
    (⊤ : Bisimulation lts).rel = lts.Bisimilarity :=
  rfl

/-- `BoundedOrder` structure on `Bisimulation lts` combining `⊥` and `⊤`. -/
scoped instance instBoundedOrder (lts : LTS State Label) : BoundedOrder (Bisimulation lts) where
  __ := instOrderBot lts
  __ := instOrderTop lts

end Bisimulation

namespace LTS

variable {State : Type u} {Label : Type v}

/-! ## Execution Traces and Trace Equivalence -/

/-- The set of finite label traces executable from state `s` in `lts`. -/
@[expose] def traces (lts : LTS State Label) (s : State) : Set (List Label) :=
  {w | ∃ s', lts.MTr s w s'}

theorem traces_def (lts : LTS State Label) (s : State) :
    lts.traces s = {w | ∃ s', lts.MTr s w s'} :=
  rfl

@[grind =]
theorem mem_traces_iff (lts : LTS State Label) (s : State) (w : List Label) :
    w ∈ lts.traces s ↔ ∃ s', lts.MTr s w s' :=
  Iff.rfl

/-- The empty trace `[]` is executable from every state. -/
theorem nil_mem_traces (lts : LTS State Label) (s : State) :
    [] ∈ lts.traces s :=
  ⟨s, MTr.refl s⟩

/-- Trace equivalence on an `LTS`: two states are trace-equivalent if they admit the same set of
finite execution traces. -/
@[expose] def TraceEquiv (lts : LTS State Label) (s₁ s₂ : State) : Prop :=
  lts.traces s₁ = lts.traces s₂

theorem traceEquiv_def (lts : LTS State Label) (s₁ s₂ : State) :
    lts.TraceEquiv s₁ s₂ = (lts.traces s₁ = lts.traces s₂) :=
  rfl

@[simp, grind =]
theorem traceEquiv_iff (lts : LTS State Label) (s₁ s₂ : State) :
    lts.TraceEquiv s₁ s₂ ↔ lts.traces s₁ = lts.traces s₂ :=
  Iff.rfl

@[refl]
theorem TraceEquiv.refl (lts : LTS State Label) (s : State) :
    lts.TraceEquiv s s :=
  rfl

@[symm]
theorem TraceEquiv.symm {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.TraceEquiv s₁ s₂) : lts.TraceEquiv s₂ s₁ :=
  Eq.symm h

theorem TraceEquiv.trans {lts : LTS State Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.TraceEquiv s₁ s₂) (h₂ : lts.TraceEquiv s₂ s₃) :
    lts.TraceEquiv s₁ s₃ :=
  Eq.trans h₁ h₂

/-- Trace equivalence is an equivalence relation on states. -/
theorem equivalence_traceEquiv (lts : LTS State Label) :
    Equivalence lts.TraceEquiv :=
  ⟨TraceEquiv.refl lts, TraceEquiv.symm, TraceEquiv.trans⟩

scoped instance instIsEquivTraceEquiv (lts : LTS State Label) :
    IsEquiv State lts.TraceEquiv where
  refl := TraceEquiv.refl lts
  trans _ _ _ := TraceEquiv.trans
  symm _ _ := TraceEquiv.symm

/-- If `s₂` simulates `s₁`, every trace of `s₁` is also a trace of `s₂`. -/
theorem Similarity.traces_subset {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.Similarity s₁ s₂) : lts.traces s₁ ⊆ lts.traces s₂ := by
  rintro w ⟨s₁', hmtr⟩
  rcases h.mtr hmtr with ⟨s₂', hmtr₂, _⟩
  exact ⟨s₂', hmtr₂⟩

/-- Simulation-equivalent states are trace-equivalent. -/
theorem SimulationEquiv.traceEquiv {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.SimulationEquiv s₁ s₂) : lts.TraceEquiv s₁ s₂ :=
  Set.Subset.antisymm h.1.traces_subset h.2.traces_subset

/-- Simulation equivalence is finer than or equal to trace equivalence. -/
theorem simulationEquiv_le_traceEquiv (lts : LTS State Label) :
    lts.SimulationEquiv ≤ lts.TraceEquiv :=
  fun _ _ h ↦ h.traceEquiv

/-- Strongly bisimilar states are trace-equivalent. -/
theorem Bisimilarity.traceEquiv {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.Bisimilarity s₁ s₂) : lts.TraceEquiv s₁ s₂ :=
  h.simulationEquiv.traceEquiv

/-- Strong bisimilarity is finer than or equal to trace equivalence on every `LTS`. -/
theorem bisimilarity_le_traceEquiv (lts : LTS State Label) :
    lts.Bisimilarity ≤ lts.TraceEquiv :=
  fun _ _ h ↦ h.traceEquiv

end LTS

/-! ## Strict Refinement: Bisimilarity is Strictly Finer than Trace Equivalence

We construct Milner's canonical branching witness comparing $p_0 = a.(b + c)$ and
$q_0 = a.b + a.c$. Both states have the exact trace set $\{[], [a], [a, b], [a, c]\}$, so they are
trace-equivalent, yet $q_0$ cannot simulate $p_0$ (and hence $p_0$ and $q_0$ are neither
simulation-equivalent nor bisimilar). -/

/-- States of Milner's branching counterexample LTS comparing $p_0 = a.(b + c)$ and
$q_0 = a.b + a.c$. -/
inductive BranchState : Type
  | p₀
  | p₁
  | q₀
  | q₁
  | q₂
  | dead
  deriving DecidableEq, Repr

/-- Action labels `{a, b, c}` for Milner's branching counterexample LTS. -/
inductive BranchLabel : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Transition relation for Milner's branching LTS:
- `p₀ -a→ p₁`, `p₁ -b→ dead`, `p₁ -c→ dead` (late choice $a.(b + c)$);
- `q₀ -a→ q₁`, `q₀ -a→ q₂`, `q₁ -b→ dead`, `q₂ -c→ dead` (early choice $a.b + a.c$). -/
inductive BranchTr : BranchState → BranchLabel → BranchState → Prop
  | p₀_a : BranchTr .p₀ .a .p₁
  | p₁_b : BranchTr .p₁ .b .dead
  | p₁_c : BranchTr .p₁ .c .dead
  | q₀_a₁ : BranchTr .q₀ .a .q₁
  | q₀_a₂ : BranchTr .q₀ .a .q₂
  | q₁_b : BranchTr .q₁ .b .dead
  | q₂_c : BranchTr .q₂ .c .dead

/-- Milner's canonical branching LTS witnessing that bisimilarity is strictly finer than trace
equivalence. -/
@[expose] def branchingLTS : LTS BranchState BranchLabel where
  trSet := {p | BranchTr p.1 p.2.1 p.2.2}

/-- Characterization of traces from `.dead` in `branchingLTS`. -/
theorem branchingLTS_mtr_dead_iff (w : List BranchLabel) (s' : BranchState) :
    branchingLTS.MTr .dead w s' ↔ w = [] ∧ s' = .dead := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨rfl, rfl⟩
    | step htr _ => cases htr
  · rintro ⟨rfl, rfl⟩
    exact LTS.MTr.refl BranchState.dead

/-- States `.p₀` and `.q₀` in `branchingLTS` have the exact same set of execution traces
`{[], [a], [a, b], [a, c]}`, so they are trace-equivalent. -/
theorem branchingLTS_traceEquiv :
    branchingLTS.TraceEquiv .p₀ .q₀ := by
  rw [LTS.traceEquiv_iff]
  ext w
  simp only [LTS.mem_traces_iff]
  constructor
  · rintro ⟨s', hmtr⟩
    cases hmtr with
    | refl => exact ⟨.q₀, LTS.MTr.refl BranchState.q₀⟩
    | step htr₁ hmtr₁ =>
      cases htr₁
      cases hmtr₁ with
      | refl => exact ⟨.q₁, LTS.MTr.single BranchTr.q₀_a₁⟩
      | step htr₂ hmtr₂ =>
        cases htr₂ with
        | p₁_b =>
          rw [branchingLTS_mtr_dead_iff] at hmtr₂
          rcases hmtr₂ with ⟨rfl, rfl⟩
          exact ⟨.dead, LTS.MTr.step BranchTr.q₀_a₁ (LTS.MTr.single BranchTr.q₁_b)⟩
        | p₁_c =>
          rw [branchingLTS_mtr_dead_iff] at hmtr₂
          rcases hmtr₂ with ⟨rfl, rfl⟩
          exact ⟨.dead, LTS.MTr.step BranchTr.q₀_a₂ (LTS.MTr.single BranchTr.q₂_c)⟩
  · rintro ⟨s', hmtr⟩
    cases hmtr with
    | refl => exact ⟨.p₀, LTS.MTr.refl BranchState.p₀⟩
    | step htr₁ hmtr₁ =>
      cases htr₁ with
      | q₀_a₁ =>
        cases hmtr₁ with
        | refl => exact ⟨.p₁, LTS.MTr.single BranchTr.p₀_a⟩
        | step htr₂ hmtr₂ =>
          cases htr₂
          rw [branchingLTS_mtr_dead_iff] at hmtr₂
          rcases hmtr₂ with ⟨rfl, rfl⟩
          exact ⟨.dead, LTS.MTr.step BranchTr.p₀_a (LTS.MTr.single BranchTr.p₁_b)⟩
      | q₀_a₂ =>
        cases hmtr₁ with
        | refl => exact ⟨.p₁, LTS.MTr.single BranchTr.p₀_a⟩
        | step htr₂ hmtr₂ =>
          cases htr₂
          rw [branchingLTS_mtr_dead_iff] at hmtr₂
          rcases hmtr₂ with ⟨rfl, rfl⟩
          exact ⟨.dead, LTS.MTr.step BranchTr.p₀_a (LTS.MTr.single BranchTr.p₁_c)⟩

/-- State `.q₀` does not simulate `.p₀` in `branchingLTS`, because after `.p₀ -a→ .p₁` any
matching `.a`-transition from `.q₀` must commit to either `.q₁` (missing `.c`) or `.q₂`
(missing `.b`). -/
theorem branchingLTS_not_similarity :
    ¬ branchingLTS.Similarity .p₀ .q₀ := by
  rintro ⟨r, hsim, hr₀⟩
  rcases hsim.step hr₀ BranchTr.p₀_a with ⟨s₂, htr₂, hr₁⟩
  cases htr₂ with
  | q₀_a₁ =>
    rcases hsim.step hr₁ BranchTr.p₁_c with ⟨s₃, htr₃, _⟩
    cases htr₃
  | q₀_a₂ =>
    rcases hsim.step hr₁ BranchTr.p₁_b with ⟨s₃, htr₃, _⟩
    cases htr₃

/-- In `branchingLTS`, state `.p₀` does simulate `.q₀`, witnessing asymmetry of `Similarity`. -/
theorem branchingLTS_similarity_rev :
    branchingLTS.Similarity .q₀ .p₀ := by
  refine ⟨fun s₁ s₂ ↦
      (s₁ = .q₀ ∧ s₂ = .p₀) ∨ (s₁ = .q₁ ∧ s₂ = .p₁) ∨
      (s₁ = .q₂ ∧ s₂ = .p₁) ∨ (s₁ = .dead ∧ s₂ = .dead),
    ?_, Or.inl ⟨rfl, rfl⟩⟩
  rintro s₁ s₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) μ s₁' htr
  · cases htr with
    | q₀_a₁ => exact ⟨.p₁, BranchTr.p₀_a, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | q₀_a₂ => exact ⟨.p₁, BranchTr.p₀_a, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · cases htr with
    | q₁_b => exact ⟨.dead, BranchTr.p₁_b, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · cases htr with
    | q₂_c => exact ⟨.dead, BranchTr.p₁_c, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · cases htr

/-- Similarity on `branchingLTS` is not symmetric: `.p₀` simulates `.q₀`, whereas `.q₀` does not
simulate `.p₀`. -/
theorem branchingLTS_similarity_not_symm :
    ¬ ∀ s₁ s₂, branchingLTS.Similarity s₁ s₂ → branchingLTS.Similarity s₂ s₁ :=
  fun h ↦ branchingLTS_not_similarity (h .q₀ .p₀ branchingLTS_similarity_rev)

/-- Counterexample to the informal prose claim in Section 5.1.1: `LTS.Similarity` is a preorder
(`IsPreorder`), not an `Equivalence` relation, as witnessed by `branchingLTS`. -/
theorem similarity_not_equivalence :
    ¬ Equivalence branchingLTS.Similarity :=
  fun heqv ↦ branchingLTS_not_similarity (heqv.symm branchingLTS_similarity_rev)

/-- Existential form of `similarity_not_equivalence`: there exists an `LTS` whose `Similarity`
relation fails to be an equivalence relation. -/
theorem exists_lts_similarity_not_equivalence :
    ∃ (State Label : Type) (lts : LTS State Label), ¬ Equivalence lts.Similarity :=
  ⟨BranchState, BranchLabel, branchingLTS, similarity_not_equivalence⟩

/-- States `.p₀` and `.q₀` in `branchingLTS` are not simulation-equivalent. -/
theorem branchingLTS_not_simulationEquiv :
    ¬ branchingLTS.SimulationEquiv .p₀ .q₀ :=
  fun h ↦ branchingLTS_not_similarity h.1

/-- States `.p₀` and `.q₀` in `branchingLTS` are not strongly bisimilar. -/
theorem branchingLTS_not_bisimilar :
    ¬ branchingLTS.Bisimilarity .p₀ .q₀ :=
  fun h ↦ branchingLTS_not_similarity h.similarity

/-- On `branchingLTS`, strong bisimilarity is strictly contained in trace equivalence. -/
theorem branchingLTS_bisimilarity_lt_traceEquiv :
    branchingLTS.Bisimilarity < branchingLTS.TraceEquiv := by
  refine lt_of_le_not_ge (branchingLTS.bisimilarity_le_traceEquiv) ?_
  intro hge
  exact branchingLTS_not_bisimilar (hge _ _ branchingLTS_traceEquiv)

/-- Strong bisimilarity is finer than or equal to trace equivalence on every `LTS`, and strictly
finer on Milner's branching LTS. -/
theorem bisimilarity_strictly_finer_than_traceEquiv :
    (∀ {State : Type u} {Label : Type v} (lts : LTS State Label),
      lts.Bisimilarity ≤ lts.TraceEquiv) ∧
    ∃ (State Label : Type) (lts : LTS State Label),
      lts.Bisimilarity < lts.TraceEquiv :=
  ⟨fun lts ↦ lts.bisimilarity_le_traceEquiv,
   BranchState, BranchLabel, branchingLTS, branchingLTS_bisimilarity_lt_traceEquiv⟩

namespace LTS

variable {State : Type u} {Label : Type v}

/-! ## Silent Steps, Weak Transitions, and Weak Bisimilarity -/

/-- Reflexive-transitive closure of silent `τ`-transitions `s -τ→* s'` in `lts`. -/
@[expose] def TauStar (lts : LTS State Label) (τ : Label) : State → State → Prop :=
  Relation.ReflTransGen (fun s s' ↦ lts.Tr s τ s')

theorem tauStar_def (lts : LTS State Label) (τ : Label) :
    lts.TauStar τ = Relation.ReflTransGen (fun s s' ↦ lts.Tr s τ s') :=
  rfl

@[simp, grind =]
theorem tauStar_iff (lts : LTS State Label) (τ : Label) (s s' : State) :
    lts.TauStar τ s s' ↔ Relation.ReflTransGen (fun a b ↦ lts.Tr a τ b) s s' :=
  Iff.rfl

@[refl]
theorem TauStar.refl (lts : LTS State Label) (τ : Label) (s : State) :
    lts.TauStar τ s s :=
  Relation.ReflTransGen.refl

theorem TauStar.single {lts : LTS State Label} {τ : Label} {s s' : State}
    (h : lts.Tr s τ s') : lts.TauStar τ s s' :=
  Relation.ReflTransGen.single h

theorem TauStar.head {lts : LTS State Label} {τ : Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.Tr s₁ τ s₂) (h₂ : lts.TauStar τ s₂ s₃) : lts.TauStar τ s₁ s₃ :=
  Relation.ReflTransGen.head h₁ h₂

theorem TauStar.tail {lts : LTS State Label} {τ : Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.TauStar τ s₁ s₂) (h₂ : lts.Tr s₂ τ s₃) : lts.TauStar τ s₁ s₃ :=
  Relation.ReflTransGen.tail h₁ h₂

theorem TauStar.trans {lts : LTS State Label} {τ : Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.TauStar τ s₁ s₂) (h₂ : lts.TauStar τ s₂ s₃) : lts.TauStar τ s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Weak transition relation `s =μ⇒ s'` with respect to silent action `τ`:
for an observable action `μ ≠ τ`, `s` performs zero or more `τ`-steps, one `μ`-step, and zero or
more `τ`-steps; for `μ = τ`, `s` performs zero or more `τ`-steps (allowing zero steps). -/
@[expose] def WeakTr (lts : LTS State Label) (τ : Label) (s : State) (μ : Label) (s' : State) :
    Prop :=
  ∃ s₁ s₂, lts.TauStar τ s s₁ ∧ (lts.Tr s₁ μ s₂ ∨ (μ = τ ∧ s₁ = s₂)) ∧ lts.TauStar τ s₂ s'

theorem weakTr_def (lts : LTS State Label) (τ : Label) (s : State) (μ : Label) (s' : State) :
    lts.WeakTr τ s μ s' =
      ∃ s₁ s₂, lts.TauStar τ s s₁ ∧ (lts.Tr s₁ μ s₂ ∨ (μ = τ ∧ s₁ = s₂)) ∧ lts.TauStar τ s₂ s' :=
  rfl

@[grind =]
theorem weakTr_iff (lts : LTS State Label) (τ : Label) (s : State) (μ : Label) (s' : State) :
    lts.WeakTr τ s μ s' ↔
      ∃ s₁ s₂, lts.TauStar τ s s₁ ∧ (lts.Tr s₁ μ s₂ ∨ (μ = τ ∧ s₁ = s₂)) ∧ lts.TauStar τ s₂ s' :=
  Iff.rfl

/-- Every single-step transition `s -μ→ s'` is a weak transition `s =μ⇒ s'`. -/
theorem WeakTr.of_tr {lts : LTS State Label} {τ : Label} {s s' : State} {μ : Label}
    (h : lts.Tr s μ s') : lts.WeakTr τ s μ s' :=
  ⟨s, s', TauStar.refl lts τ s, Or.inl h, TauStar.refl lts τ s'⟩

/-- Every silent multistep transition `s -τ→* s'` is a weak `τ`-transition `s =τ⇒ s'`. -/
theorem WeakTr.of_tauStar {lts : LTS State Label} {τ : Label} {s s' : State}
    (h : lts.TauStar τ s s') : lts.WeakTr τ s τ s' :=
  ⟨s, s, TauStar.refl lts τ s, Or.inr ⟨rfl, rfl⟩, h⟩

/-- The weak `τ`-transition relation is reflexive. -/
theorem WeakTr.refl_tau (lts : LTS State Label) (τ : Label) (s : State) :
    lts.WeakTr τ s τ s :=
  WeakTr.of_tauStar (TauStar.refl lts τ s)

/-- Pre-composing a weak transition with silent `τ`-steps yields a weak transition. -/
theorem WeakTr.tauStar_left {lts : LTS State Label} {τ : Label} {s₁ s₂ s₃ : State} {μ : Label}
    (h₁ : lts.TauStar τ s₁ s₂) (h₂ : lts.WeakTr τ s₂ μ s₃) :
    lts.WeakTr τ s₁ μ s₃ := by
  rcases h₂ with ⟨u₁, u₂, hu₁, hstep, hu₂⟩
  exact ⟨u₁, u₂, h₁.trans hu₁, hstep, hu₂⟩

/-- Post-composing a weak transition with silent `τ`-steps yields a weak transition. -/
theorem WeakTr.tauStar_right {lts : LTS State Label} {τ : Label} {s₁ s₂ s₃ : State} {μ : Label}
    (h₁ : lts.WeakTr τ s₁ μ s₂) (h₂ : lts.TauStar τ s₂ s₃) :
    lts.WeakTr τ s₁ μ s₃ := by
  rcases h₁ with ⟨u₁, u₂, hu₁, hstep, hu₂⟩
  exact ⟨u₁, u₂, hu₁, hstep, hu₂.trans h₂⟩

/-- Weak `τ`-transitions coincide exactly with `TauStar τ`. -/
@[grind =]
theorem weakTr_tau_iff (lts : LTS State Label) (τ : Label) (s s' : State) :
    lts.WeakTr τ s τ s' ↔ lts.TauStar τ s s' := by
  constructor
  · rintro ⟨s₁, s₂, h₁, hstep, h₂⟩
    rcases hstep with htr | ⟨_, rfl⟩
    · exact (h₁.tail htr).trans h₂
    · exact h₁.trans h₂
  · exact WeakTr.of_tauStar

/-- Weak `τ`-transitions are transitive. -/
theorem WeakTr.trans_tau {lts : LTS State Label} {τ : Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.WeakTr τ s₁ τ s₂) (h₂ : lts.WeakTr τ s₂ τ s₃) :
    lts.WeakTr τ s₁ τ s₃ := by
  rw [weakTr_tau_iff] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- For non-silent labels `μ ≠ τ`, a weak transition `s =μ⇒ s'` consists of `τ`-steps, a single
`μ`-step, and `τ`-steps. -/
theorem weakTr_of_ne {lts : LTS State Label} {τ μ : Label} (hμ : μ ≠ τ) (s s' : State) :
    lts.WeakTr τ s μ s' ↔
      ∃ s₁ s₂, lts.TauStar τ s s₁ ∧ lts.Tr s₁ μ s₂ ∧ lts.TauStar τ s₂ s' := by
  simp only [weakTr_iff]
  refine exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr_left fun _ ↦ ?_
  constructor
  · rintro (htr | ⟨hEq, _⟩)
    · exact htr
    · exact False.elim (hμ hEq)
  · exact Or.inl

/-- The derived `LTS` whose transitions are the weak transitions `lts.WeakTr τ`. -/
@[expose] def weakLTS (lts : LTS State Label) (τ : Label) : LTS State Label where
  trSet := {p | lts.WeakTr τ p.1 p.2.1 p.2.2}

@[simp, grind =]
theorem weakLTS_tr (lts : LTS State Label) (τ : Label) (s : State) (μ : Label) (s' : State) :
    (lts.weakLTS τ).Tr s μ s' ↔ lts.WeakTr τ s μ s' :=
  Iff.rfl

/-- A binary relation `r` on states is a weak bisimulation (with respect to silent label `τ`) if
related states can mutually match weak transitions `lts.WeakTr τ`. -/
@[expose] def IsWeakBisimulation (lts : LTS State Label) (τ : Label) (r : State → State → Prop) :
    Prop :=
  ∀ s₁ s₂, r s₁ s₂ →
    (∀ μ s₁', lts.WeakTr τ s₁ μ s₁' → ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂') ∧
    (∀ μ s₂', lts.WeakTr τ s₂ μ s₂' → ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂')

theorem isWeakBisimulation_def (lts : LTS State Label) (τ : Label) (r : State → State → Prop) :
    lts.IsWeakBisimulation τ r =
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.WeakTr τ s₁ μ s₁' → ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂') ∧
        (∀ μ s₂', lts.WeakTr τ s₂ μ s₂' → ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂') :=
  rfl

@[grind =]
theorem isWeakBisimulation_iff (lts : LTS State Label) (τ : Label) (r : State → State → Prop) :
    lts.IsWeakBisimulation τ r ↔
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.WeakTr τ s₁ μ s₁' → ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂') ∧
        (∀ μ s₂', lts.WeakTr τ s₂ μ s₂' → ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂') :=
  Iff.rfl

/-- A relation is a weak bisimulation on `lts` if and only if it is a strong bisimulation on
`lts.weakLTS τ`. -/
theorem isWeakBisimulation_iff_weakLTS (lts : LTS State Label) (τ : Label)
    (r : State → State → Prop) :
    lts.IsWeakBisimulation τ r ↔ (lts.weakLTS τ).IsBisimulation r :=
  Iff.rfl

theorem IsWeakBisimulation.step_left {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (hb : lts.IsWeakBisimulation τ r)
    {s₁ s₂ s₁' : State} {μ : Label} (hr : r s₁ s₂) (htr : lts.WeakTr τ s₁ μ s₁') :
    ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂' :=
  (hb s₁ s₂ hr).1 μ s₁' htr

theorem IsWeakBisimulation.step_right {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (hb : lts.IsWeakBisimulation τ r)
    {s₁ s₂ s₂' : State} {μ : Label} (hr : r s₁ s₂) (htr : lts.WeakTr τ s₂ μ s₂') :
    ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂' :=
  (hb s₁ s₂ hr).2 μ s₂' htr

/-- The equality relation is a weak bisimulation. -/
theorem isWeakBisimulation_eq (lts : LTS State Label) (τ : Label) :
    lts.IsWeakBisimulation τ (· = ·) :=
  (lts.weakLTS τ).isBisimulation_eq

/-- The converse of a weak bisimulation is a weak bisimulation. -/
theorem IsWeakBisimulation.inv {lts : LTS State Label} {τ : Label} {r : State → State → Prop}
    (hb : lts.IsWeakBisimulation τ r) :
    lts.IsWeakBisimulation τ (fun s₁ s₂ ↦ r s₂ s₁) :=
  IsBisimulation.inv (lts := lts.weakLTS τ) hb

/-- The relational composition of two weak bisimulations is a weak bisimulation. -/
theorem IsWeakBisimulation.comp {lts : LTS State Label} {τ : Label}
    {r₁ r₂ : State → State → Prop}
    (hb₁ : lts.IsWeakBisimulation τ r₁) (hb₂ : lts.IsWeakBisimulation τ r₂) :
    lts.IsWeakBisimulation τ (fun s₁ s₃ ↦ ∃ s₂, r₁ s₁ s₂ ∧ r₂ s₂ s₃) :=
  IsBisimulation.comp (lts := lts.weakLTS τ) hb₁ hb₂

/-- The union of two weak bisimulations is a weak bisimulation. -/
theorem IsWeakBisimulation.union {lts : LTS State Label} {τ : Label}
    {r s : State → State → Prop}
    (hr : lts.IsWeakBisimulation τ r) (hs : lts.IsWeakBisimulation τ s) :
    lts.IsWeakBisimulation τ (r ⊔ s) :=
  IsBisimulation.sup (lts := lts.weakLTS τ) hr hs

/-- Weak bisimilarity on an `LTS` with respect to silent label `τ`: two states are weakly
bisimilar if they are related by some weak bisimulation. -/
@[expose] def WeakBisimilarity (lts : LTS State Label) (τ : Label) (s₁ s₂ : State) : Prop :=
  ∃ r, lts.IsWeakBisimulation τ r ∧ r s₁ s₂

theorem weakBisimilarity_def (lts : LTS State Label) (τ : Label) (s₁ s₂ : State) :
    lts.WeakBisimilarity τ s₁ s₂ = ∃ r, lts.IsWeakBisimulation τ r ∧ r s₁ s₂ :=
  rfl

@[grind =]
theorem weakBisimilarity_iff (lts : LTS State Label) (τ : Label) (s₁ s₂ : State) :
    lts.WeakBisimilarity τ s₁ s₂ ↔ ∃ r, lts.IsWeakBisimulation τ r ∧ r s₁ s₂ :=
  Iff.rfl

/-- Weak bisimilarity on `lts` coincides with strong bisimilarity on `lts.weakLTS τ`. -/
theorem weakBisimilarity_eq_weakLTS_bisimilarity (lts : LTS State Label) (τ : Label) :
    lts.WeakBisimilarity τ = (lts.weakLTS τ).Bisimilarity :=
  rfl

@[refl]
theorem WeakBisimilarity.refl (lts : LTS State Label) (τ : Label) (s : State) :
    lts.WeakBisimilarity τ s s :=
  Bisimilarity.refl (lts.weakLTS τ) s

@[symm]
theorem WeakBisimilarity.symm {lts : LTS State Label} {τ : Label} {s₁ s₂ : State}
    (h : lts.WeakBisimilarity τ s₁ s₂) : lts.WeakBisimilarity τ s₂ s₁ :=
  Bisimilarity.symm (lts := lts.weakLTS τ) h

theorem WeakBisimilarity.trans {lts : LTS State Label} {τ : Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.WeakBisimilarity τ s₁ s₂) (h₂ : lts.WeakBisimilarity τ s₂ s₃) :
    lts.WeakBisimilarity τ s₁ s₃ :=
  Bisimilarity.trans (lts := lts.weakLTS τ) h₁ h₂

/-- Weak bisimilarity is an equivalence relation on states. -/
theorem equivalence_weakBisimilarity (lts : LTS State Label) (τ : Label) :
    Equivalence (lts.WeakBisimilarity τ) :=
  ⟨WeakBisimilarity.refl lts τ, WeakBisimilarity.symm, WeakBisimilarity.trans⟩

scoped instance instIsEquivWeakBisimilarity (lts : LTS State Label) (τ : Label) :
    IsEquiv State (lts.WeakBisimilarity τ) where
  refl := WeakBisimilarity.refl lts τ
  trans _ _ _ := WeakBisimilarity.trans
  symm _ _ := WeakBisimilarity.symm

/-- Weak bisimilarity is itself a weak bisimulation (the largest weak bisimulation on `lts`). -/
theorem isWeakBisimulation_weakBisimilarity (lts : LTS State Label) (τ : Label) :
    lts.IsWeakBisimulation τ (lts.WeakBisimilarity τ) :=
  (lts.weakLTS τ).isBisimulation_bisimilarity

/-! ## Helper Method 1: Bisimulation Up-To Bisimilarity (Sangiorgi 2011) -/

/-- The relational composition `∼ r ∼` of a relation `r` flanked on both sides by strong
bisimilarity `lts.Bisimilarity`. -/
@[expose] def UpToBisim (lts : LTS State Label) (r : State → State → Prop) (s₁ s₂ : State) :
    Prop :=
  ∃ u₁ u₂, lts.Bisimilarity s₁ u₁ ∧ r u₁ u₂ ∧ lts.Bisimilarity u₂ s₂

theorem upToBisim_def (lts : LTS State Label) (r : State → State → Prop) (s₁ s₂ : State) :
    lts.UpToBisim r s₁ s₂ =
      ∃ u₁ u₂, lts.Bisimilarity s₁ u₁ ∧ r u₁ u₂ ∧ lts.Bisimilarity u₂ s₂ :=
  rfl

@[grind =]
theorem upToBisim_iff (lts : LTS State Label) (r : State → State → Prop) (s₁ s₂ : State) :
    lts.UpToBisim r s₁ s₂ ↔
      ∃ u₁ u₂, lts.Bisimilarity s₁ u₁ ∧ r u₁ u₂ ∧ lts.Bisimilarity u₂ s₂ :=
  Iff.rfl

/-- Every relation `r` is contained in `lts.UpToBisim r` because `lts.Bisimilarity` is reflexive. -/
theorem UpToBisim.of_rel {lts : LTS State Label} {r : State → State → Prop}
    {s₁ s₂ : State} (hr : r s₁ s₂) : lts.UpToBisim r s₁ s₂ :=
  ⟨s₁, s₂, Bisimilarity.refl lts s₁, hr, Bisimilarity.refl lts s₂⟩

/-- `lts.UpToBisim r` is closed on the left under `lts.Bisimilarity`. -/
theorem UpToBisim.bisimilarity_left {lts : LTS State Label} {r : State → State → Prop}
    {s₁ s₁' s₂ : State} (hb : lts.Bisimilarity s₁ s₁') (h : lts.UpToBisim r s₁' s₂) :
    lts.UpToBisim r s₁ s₂ := by
  rcases h with ⟨u₁, u₂, h₁, hr, h₂⟩
  exact ⟨u₁, u₂, hb.trans h₁, hr, h₂⟩

/-- `lts.UpToBisim r` is closed on the right under `lts.Bisimilarity`. -/
theorem UpToBisim.bisimilarity_right {lts : LTS State Label} {r : State → State → Prop}
    {s₁ s₂ s₂' : State} (h : lts.UpToBisim r s₁ s₂) (hb : lts.Bisimilarity s₂ s₂') :
    lts.UpToBisim r s₁ s₂' := by
  rcases h with ⟨u₁, u₂, h₁, hr, h₂⟩
  exact ⟨u₁, u₂, h₁, hr, h₂.trans hb⟩

/-- A relation `r` is a *bisimulation up to bisimilarity* if matching transitions from `r`-related
states reach target states related by `lts.UpToBisim r` (`∼ r ∼`). -/
@[expose] def IsBisimulationUpTo (lts : LTS State Label) (r : State → State → Prop) : Prop :=
  ∀ s₁ s₂, r s₁ s₂ →
    (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ lts.UpToBisim r s₁' s₂') ∧
    (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.Tr s₁ μ s₁' ∧ lts.UpToBisim r s₁' s₂')

theorem isBisimulationUpTo_def (lts : LTS State Label) (r : State → State → Prop) :
    lts.IsBisimulationUpTo r =
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ lts.UpToBisim r s₁' s₂') ∧
        (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.Tr s₁ μ s₁' ∧ lts.UpToBisim r s₁' s₂') :=
  rfl

@[grind =]
theorem isBisimulationUpTo_iff (lts : LTS State Label) (r : State → State → Prop) :
    lts.IsBisimulationUpTo r ↔
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.Tr s₂ μ s₂' ∧ lts.UpToBisim r s₁' s₂') ∧
        (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.Tr s₁ μ s₁' ∧ lts.UpToBisim r s₁' s₂') :=
  Iff.rfl

theorem IsBisimulationUpTo.step_left {lts : LTS State Label} {r : State → State → Prop}
    (h : lts.IsBisimulationUpTo r) {s₁ s₂ s₁' : State} {μ : Label}
    (hr : r s₁ s₂) (htr : lts.Tr s₁ μ s₁') :
    ∃ s₂', lts.Tr s₂ μ s₂' ∧ lts.UpToBisim r s₁' s₂' :=
  (h s₁ s₂ hr).1 μ s₁' htr

theorem IsBisimulationUpTo.step_right {lts : LTS State Label} {r : State → State → Prop}
    (h : lts.IsBisimulationUpTo r) {s₁ s₂ s₂' : State} {μ : Label}
    (hr : r s₁ s₂) (htr : lts.Tr s₂ μ s₂') :
    ∃ s₁', lts.Tr s₁ μ s₁' ∧ lts.UpToBisim r s₁' s₂' :=
  (h s₁ s₂ hr).2 μ s₂' htr

/-- Every strong bisimulation is a bisimulation up to bisimilarity. -/
theorem IsBisimulation.isBisimulationUpTo {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) : lts.IsBisimulationUpTo r := by
  intro s₁ s₂ hr
  constructor
  · intro μ s₁' htr
    rcases hb.step_left hr htr with ⟨s₂', htr', hr'⟩
    exact ⟨s₂', htr', UpToBisim.of_rel hr'⟩
  · intro μ s₂' htr
    rcases hb.step_right hr htr with ⟨s₁', htr', hr'⟩
    exact ⟨s₁', htr', UpToBisim.of_rel hr'⟩

/-- Key lemma for the bisimulation up-to method: if `r` is a bisimulation up to bisimilarity, then
`lts.UpToBisim r` (`∼ r ∼`) is a full strong bisimulation. -/
theorem IsBisimulationUpTo.isBisimulation_upToBisim {lts : LTS State Label}
    {r : State → State → Prop} (h : lts.IsBisimulationUpTo r) :
    lts.IsBisimulation (lts.UpToBisim r) := by
  rintro s₁ s₂ ⟨u₁, u₂, hb₁, hr, hb₂⟩
  constructor
  · intro μ s₁' htr₁
    rcases hb₁.step_left htr₁ with ⟨u₁', htru₁, hb₁'⟩
    rcases h.step_left hr htru₁ with ⟨u₂', htru₂, hup⟩
    rcases hb₂.step_left htru₂ with ⟨s₂', htr₂, hb₂'⟩
    exact ⟨s₂', htr₂, (hup.bisimilarity_left hb₁').bisimilarity_right hb₂'⟩
  · intro μ s₂' htr₂
    rcases hb₂.step_right htr₂ with ⟨u₂', htru₂, hb₂'⟩
    rcases h.step_right hr htru₂ with ⟨u₁', htru₁, hup⟩
    rcases hb₁.step_right htru₁ with ⟨s₁', htr₁, hb₁'⟩
    exact ⟨s₁', htr₁, (hup.bisimilarity_left hb₁').bisimilarity_right hb₂'⟩

/-- Soundness of the bisimulation up-to bisimilarity method: any states related by a bisimulation
up to bisimilarity are strongly bisimilar. -/
theorem IsBisimulationUpTo.bisimilarity {lts : LTS State Label} {r : State → State → Prop}
    (h : lts.IsBisimulationUpTo r) {s₁ s₂ : State} (hr : r s₁ s₂) :
    lts.Bisimilarity s₁ s₂ :=
  ⟨lts.UpToBisim r, h.isBisimulation_upToBisim, UpToBisim.of_rel hr⟩

/-- Any bisimulation up to bisimilarity is contained in strong bisimilarity. -/
theorem IsBisimulationUpTo.le_bisimilarity {lts : LTS State Label} {r : State → State → Prop}
    (h : lts.IsBisimulationUpTo r) : r ≤ lts.Bisimilarity :=
  fun _ _ hr ↦ h.bisimilarity hr

/-! ## Helper Method 2: SW-Bisimulation Method for Weak Bisimilarity (Sangiorgi 2011) -/

/-- A binary relation `r` on states is an *SW-bisimulation* (with respect to silent label `τ`) if
every single-step transition `lts.Tr` from one state can be matched by a weak transition
`lts.WeakTr τ` from the other into `r`-related target states. -/
@[expose] def IsSWBisimulation (lts : LTS State Label) (τ : Label) (r : State → State → Prop) :
    Prop :=
  ∀ s₁ s₂, r s₁ s₂ →
    (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂') ∧
    (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂')

theorem isSWBisimulation_def (lts : LTS State Label) (τ : Label) (r : State → State → Prop) :
    lts.IsSWBisimulation τ r =
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂') ∧
        (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂') :=
  rfl

@[grind =]
theorem isSWBisimulation_iff (lts : LTS State Label) (τ : Label) (r : State → State → Prop) :
    lts.IsSWBisimulation τ r ↔
      ∀ s₁ s₂, r s₁ s₂ →
        (∀ μ s₁', lts.Tr s₁ μ s₁' → ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂') ∧
        (∀ μ s₂', lts.Tr s₂ μ s₂' → ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂') :=
  Iff.rfl

theorem IsSWBisimulation.step_left {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r)
    {s₁ s₂ s₁' : State} {μ : Label} (hr : r s₁ s₂) (htr : lts.Tr s₁ μ s₁') :
    ∃ s₂', lts.WeakTr τ s₂ μ s₂' ∧ r s₁' s₂' :=
  (h s₁ s₂ hr).1 μ s₁' htr

theorem IsSWBisimulation.step_right {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r)
    {s₁ s₂ s₂' : State} {μ : Label} (hr : r s₁ s₂) (htr : lts.Tr s₂ μ s₂') :
    ∃ s₁', lts.WeakTr τ s₁ μ s₁' ∧ r s₁' s₂' :=
  (h s₁ s₂ hr).2 μ s₂' htr

/-- The converse of an SW-bisimulation is an SW-bisimulation. -/
theorem IsSWBisimulation.inv {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r) :
    lts.IsSWBisimulation τ (fun s₁ s₂ ↦ r s₂ s₁) :=
  fun s₁ s₂ hr ↦ ⟨(h s₂ s₁ hr).2, (h s₂ s₁ hr).1⟩

/-- Every SW-bisimulation lifts across silent `τ`-chains `lts.TauStar τ` on the left. -/
theorem IsSWBisimulation.tauStar_left {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r)
    {s₁ s₂ s₁' : State} (hr : r s₁ s₂) (htau : lts.TauStar τ s₁ s₁') :
    ∃ s₂', lts.TauStar τ s₂ s₂' ∧ r s₁' s₂' := by
  induction htau using Relation.ReflTransGen.head_induction_on generalizing s₂ with
  | refl => exact ⟨s₂, TauStar.refl lts τ s₂, hr⟩
  | head htr _ ih =>
    rcases h.step_left hr htr with ⟨u₂, hweak, hru⟩
    rw [weakTr_tau_iff] at hweak
    rcases ih hru with ⟨s₂', htau₂, hr'⟩
    exact ⟨s₂', hweak.trans htau₂, hr'⟩

/-- Every SW-bisimulation lifts across silent `τ`-chains `lts.TauStar τ` on the right. -/
theorem IsSWBisimulation.tauStar_right {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r)
    {s₁ s₂ s₂' : State} (hr : r s₁ s₂) (htau : lts.TauStar τ s₂ s₂') :
    ∃ s₁', lts.TauStar τ s₁ s₁' ∧ r s₁' s₂' :=
  h.inv.tauStar_left hr htau

/-- Every SW-bisimulation is a full weak bisimulation. -/
theorem IsSWBisimulation.isWeakBisimulation {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r) :
    lts.IsWeakBisimulation τ r := by
  intro s₁ s₂ hr
  constructor
  · rintro μ s₁' ⟨u₁, u₂, htau₁, hstep, htau₂⟩
    rcases h.tauStar_left hr htau₁ with ⟨v₁, htauv₁, hrv₁⟩
    rcases hstep with htr | ⟨rfl, rfl⟩
    · rcases h.step_left hrv₁ htr with ⟨v₂, hweakv₂, hrv₂⟩
      rcases h.tauStar_left hrv₂ htau₂ with ⟨s₂', htauv₃, hr'⟩
      exact ⟨s₂', (hweakv₂.tauStar_left htauv₁).tauStar_right htauv₃, hr'⟩
    · rcases h.tauStar_left hrv₁ htau₂ with ⟨s₂', htauv₂, hr'⟩
      exact ⟨s₂', WeakTr.of_tauStar (htauv₁.trans htauv₂), hr'⟩
  · rintro μ s₂' ⟨u₁, u₂, htau₁, hstep, htau₂⟩
    rcases h.tauStar_right hr htau₁ with ⟨v₁, htauv₁, hrv₁⟩
    rcases hstep with htr | ⟨rfl, rfl⟩
    · rcases h.step_right hrv₁ htr with ⟨v₂, hweakv₂, hrv₂⟩
      rcases h.tauStar_right hrv₂ htau₂ with ⟨s₁', htauv₃, hr'⟩
      exact ⟨s₁', (hweakv₂.tauStar_left htauv₁).tauStar_right htauv₃, hr'⟩
    · rcases h.tauStar_right hrv₁ htau₂ with ⟨s₁', htauv₂, hr'⟩
      exact ⟨s₁', WeakTr.of_tauStar (htauv₁.trans htauv₂), hr'⟩

/-- Every weak bisimulation is an SW-bisimulation, since single transitions `lts.Tr` are weak
transitions `lts.WeakTr τ`. -/
theorem IsWeakBisimulation.isSWBisimulation {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsWeakBisimulation τ r) :
    lts.IsSWBisimulation τ r := by
  intro s₁ s₂ hr
  constructor
  · intro μ s₁' htr
    exact h.step_left hr (WeakTr.of_tr htr)
  · intro μ s₂' htr
    exact h.step_right hr (WeakTr.of_tr htr)

/-- A relation is an SW-bisimulation if and only if it is a weak bisimulation. -/
theorem isSWBisimulation_iff_isWeakBisimulation (lts : LTS State Label) (τ : Label)
    (r : State → State → Prop) :
    lts.IsSWBisimulation τ r ↔ lts.IsWeakBisimulation τ r :=
  ⟨IsSWBisimulation.isWeakBisimulation, IsWeakBisimulation.isSWBisimulation⟩

/-- Soundness of the SW-bisimulation method: any states related by an SW-bisimulation are weakly
bisimilar. -/
theorem IsSWBisimulation.weakBisimilarity {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r)
    {s₁ s₂ : State} (hr : r s₁ s₂) :
    lts.WeakBisimilarity τ s₁ s₂ :=
  ⟨r, h.isWeakBisimulation, hr⟩

/-- Any SW-bisimulation is contained in weak bisimilarity. -/
theorem IsSWBisimulation.le_weakBisimilarity {lts : LTS State Label} {τ : Label}
    {r : State → State → Prop} (h : lts.IsSWBisimulation τ r) :
    r ≤ lts.WeakBisimilarity τ :=
  fun _ _ hr ↦ h.weakBisimilarity hr

/-- Every strong bisimulation is an SW-bisimulation for any silent label `τ`. -/
theorem IsBisimulation.isSWBisimulation {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) (τ : Label) :
    lts.IsSWBisimulation τ r := by
  intro s₁ s₂ hr
  constructor
  · intro μ s₁' htr
    rcases hb.step_left hr htr with ⟨s₂', htr', hr'⟩
    exact ⟨s₂', WeakTr.of_tr htr', hr'⟩
  · intro μ s₂' htr
    rcases hb.step_right hr htr with ⟨s₁', htr', hr'⟩
    exact ⟨s₁', WeakTr.of_tr htr', hr'⟩

/-- Every strong bisimulation is a weak bisimulation for any silent label `τ`. -/
theorem IsBisimulation.isWeakBisimulation {lts : LTS State Label} {r : State → State → Prop}
    (hb : lts.IsBisimulation r) (τ : Label) :
    lts.IsWeakBisimulation τ r :=
  (hb.isSWBisimulation τ).isWeakBisimulation

/-- Strong bisimilarity implies weak bisimilarity for any silent label `τ`. -/
theorem Bisimilarity.weakBisimilarity {lts : LTS State Label} {s₁ s₂ : State}
    (h : lts.Bisimilarity s₁ s₂) (τ : Label) :
    lts.WeakBisimilarity τ s₁ s₂ := by
  rcases h with ⟨r, hb, hr⟩
  exact ⟨r, hb.isWeakBisimulation τ, hr⟩

/-- Strong bisimilarity is finer than or equal to weak bisimilarity for any silent label `τ`. -/
theorem bisimilarity_le_weakBisimilarity (lts : LTS State Label) (τ : Label) :
    lts.Bisimilarity ≤ lts.WeakBisimilarity τ :=
  fun _ _ h ↦ h.weakBisimilarity τ

end LTS

end Papers.arxiv_2602_15078
