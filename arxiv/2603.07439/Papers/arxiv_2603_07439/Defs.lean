module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeCover.Basic
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.Arboricity
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Core Definitions for 2-Switches, Realization Graphs, and Parameter Stability

This module formalizes the foundational definitions for `arXiv:2603.07439v3` (*2-switch:
transition and stability on forests and pseudoforests* by Victor N. Schvöllner, Adrián Pastine,
and Daniel A. Jaume) on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers under
standard Lean axioms.

## Main declarations

- **2-switches and sequences**: `TwoSwitch`, `TwoSwitch.inv`, `TwoSwitch.IsValid`,
  `TwoSwitch.IsBetween`, `TwoSwitch.apply`, `applySwitchSeq`, `IsSwitchSeq`,
  `IsConstrainedSwitchSeq`, `AdjByTwoSwitch`.
- **Degree realizations and realization subgraphs**: `HasDegreeSeq`, `DegreeRealization`,
  `realizationGraph`, `connectedRealizationGraph`, `forestRealizationGraph`,
  `unicyclicRealizationGraph`, `pseudoforestRealizationGraph`, `bipartiteRealizationGraph`,
  `nonBipartiteRealizationGraph`.
- **Constrained 2-switch classes**: `IsTSwitch`, `IsFSwitch`, `IsUSwitch`, `IsPSwitch`.
- **Leaves, cycle/forest decomposition, and cyclicity**: `trimmableLeaves`, `cycleVerts`,
  `cyclesSubgraph`, `cyclesSpanning`, `forestSubgraph`, `componentCount`, `cycleCount`,
  `HasCyclicityLe`, `cyclicity`.
- **Stability, interval property, edge-cover, and path-covering numbers**: `IsStableIn`,
  `IsStable`, `HasIntervalPropertyIn`, `HasIntervalProperty`, `edgeCoverNumber`,
  `IsLinearForest`, `IsPathCover`, `pathCoveringNumber`.

## Source correspondence

Corresponds to the compiled TeX source of `arXiv:2603.07439v3`:
- Section 1 (L145–196): 2-switch definition, degree sequence realization, $\mathcal{G}(d)$,
  $\mathcal{K}(d)$, $\mathcal{F}(d)$, $\mathcal{U}(d)$, $\mathcal{P}(d)$.
- Section 2 (`\label{sectiontswitch}`, L330–387): $\tau = \binom{a\ b}{c\ d}$, t-switch, f-switch.
- Section 3 (`\label{sectionFTT}`, L412): trimmable leaves $\Lambda(G, H)$.
- Section 4 (`\label{sec-u-switch}`, L548–555): $\mathrm{Cyc}(G)$, $\mathrm{For}(G)$, u-switch.
- Section 5 (`\label{sec-p-switch}`, L612, L640): p-switch, $\mathrm{cyc}(G)$, cyclicity $c(G)$.
- Section 6 (`\label{sec-pesudoforest}`, L702): component count $\kappa(G)$.
- Section 7 (`\label{sec_bipartite_nonbip}`, L789): bipartite and non-bipartite realization
  subgraphs.
- Section 8 (`\label{sectionIntervalproperty}`, L1128–1218, L1288, L1528): stability, interval
  property, edge-covering number $\epsilon(G)$, path-covering number $\pi(G)$.

## Formalization Notes

None in definitions; see companion proof modules and `README.md#formalization-notes` for statement
discrepancies.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. The 2-Switch Operation and Sequences -/

section TwoSwitchDefs

variable {V : Type*}

/-- A **2-switch specification** $\tau = \binom{a\ b}{c\ d}$ on vertex type `V`, recording the
ordered quadruple `(a, b, c, d)` where rows `ab, cd` represent edges to be deleted and columns
`ac, bd` represent edges to be added. -/
@[ext]
structure TwoSwitch (V : Type*) where
  /-- Top-left vertex of the action matrix. -/
  a : V
  /-- Top-right vertex of the action matrix. -/
  b : V
  /-- Bottom-left vertex of the action matrix. -/
  c : V
  /-- Bottom-right vertex of the action matrix. -/
  d : V
  deriving DecidableEq

/-- The transpose / inverse 2-switch $\tau^{-1} = \binom{a\ c}{b\ d}$, which undoes $\tau$. -/
def TwoSwitch.inv (τ : TwoSwitch V) : TwoSwitch V :=
  ⟨τ.a, τ.c, τ.b, τ.d⟩

lemma TwoSwitch.inv_def (τ : TwoSwitch V) : τ.inv = ⟨τ.a, τ.c, τ.b, τ.d⟩ := by rfl

@[simp] lemma TwoSwitch.inv_a (τ : TwoSwitch V) : τ.inv.a = τ.a := by rfl
@[simp] lemma TwoSwitch.inv_b (τ : TwoSwitch V) : τ.inv.b = τ.c := by rfl
@[simp] lemma TwoSwitch.inv_c (τ : TwoSwitch V) : τ.inv.c = τ.b := by rfl
@[simp] lemma TwoSwitch.inv_d (τ : TwoSwitch V) : τ.inv.d = τ.d := by rfl

@[simp]
lemma TwoSwitch.inv_inv (τ : TwoSwitch V) : τ.inv.inv = τ := by
  ext <;> simp

/-- The two unordered edges `{s(a, b), s(c, d)}` removed by `τ`. -/
def TwoSwitch.removedEdges (τ : TwoSwitch V) : Set (Sym2 V) :=
  {s(τ.a, τ.b), s(τ.c, τ.d)}

lemma TwoSwitch.removedEdges_def (τ : TwoSwitch V) :
    τ.removedEdges = {s(τ.a, τ.b), s(τ.c, τ.d)} := by rfl

@[simp]
lemma TwoSwitch.mem_removedEdges (τ : TwoSwitch V) (e : Sym2 V) :
    e ∈ τ.removedEdges ↔ e = s(τ.a, τ.b) ∨ e = s(τ.c, τ.d) := by
  simp [TwoSwitch.removedEdges]

/-- The two unordered edges `{s(a, c), s(b, d)}` added by `τ`. -/
def TwoSwitch.addedEdges (τ : TwoSwitch V) : Set (Sym2 V) :=
  {s(τ.a, τ.c), s(τ.b, τ.d)}

lemma TwoSwitch.addedEdges_def (τ : TwoSwitch V) :
    τ.addedEdges = {s(τ.a, τ.c), s(τ.b, τ.d)} := by rfl

@[simp]
lemma TwoSwitch.mem_addedEdges (τ : TwoSwitch V) (e : Sym2 V) :
    e ∈ τ.addedEdges ↔ e = s(τ.a, τ.c) ∨ e = s(τ.b, τ.d) := by
  simp [TwoSwitch.addedEdges]

/-- A 2-switch $\tau = \binom{a\ b}{c\ d}$ is **valid** on a simple graph `G` if `a, b, c, d` are
four distinct vertices of `G` with `G.Adj a b`, `G.Adj c d`, `¬ G.Adj a c`, and `¬ G.Adj b d`. -/
def TwoSwitch.IsValid (τ : TwoSwitch V) (G : SimpleGraph V) : Prop :=
  τ.a ≠ τ.b ∧ τ.a ≠ τ.c ∧ τ.a ≠ τ.d ∧ τ.b ≠ τ.c ∧ τ.b ≠ τ.d ∧ τ.c ≠ τ.d ∧
    G.Adj τ.a τ.b ∧ G.Adj τ.c τ.d ∧ ¬ G.Adj τ.a τ.c ∧ ¬ G.Adj τ.b τ.d

lemma TwoSwitch.isValid_def (τ : TwoSwitch V) (G : SimpleGraph V) :
    τ.IsValid G =
      (τ.a ≠ τ.b ∧ τ.a ≠ τ.c ∧ τ.a ≠ τ.d ∧ τ.b ≠ τ.c ∧ τ.b ≠ τ.d ∧ τ.c ≠ τ.d ∧
        G.Adj τ.a τ.b ∧ G.Adj τ.c τ.d ∧ ¬ G.Adj τ.a τ.c ∧ ¬ G.Adj τ.b τ.d) := by rfl

@[grind =]
lemma TwoSwitch.isValid_iff (τ : TwoSwitch V) (G : SimpleGraph V) :
    τ.IsValid G ↔
      τ.a ≠ τ.b ∧ τ.a ≠ τ.c ∧ τ.a ≠ τ.d ∧ τ.b ≠ τ.c ∧ τ.b ≠ τ.d ∧ τ.c ≠ τ.d ∧
        G.Adj τ.a τ.b ∧ G.Adj τ.c τ.d ∧ ¬ G.Adj τ.a τ.c ∧ ¬ G.Adj τ.b τ.d := by rfl

/-- `τ` is a valid 2-switch **between** the unordered edges `e₁` and `e₂` of `G` if `τ` is valid
on `G` and `{s(τ.a, τ.b), s(τ.c, τ.d)} = {e₁, e₂}`. -/
def TwoSwitch.IsBetween (τ : TwoSwitch V) (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  τ.IsValid G ∧ (s(τ.a, τ.b) = e₁ ∧ s(τ.c, τ.d) = e₂ ∨ s(τ.a, τ.b) = e₂ ∧ s(τ.c, τ.d) = e₁)

lemma TwoSwitch.isBetween_def (τ : TwoSwitch V) (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    τ.IsBetween G e₁ e₂ =
      (τ.IsValid G ∧
        (s(τ.a, τ.b) = e₁ ∧ s(τ.c, τ.d) = e₂ ∨ s(τ.a, τ.b) = e₂ ∧ s(τ.c, τ.d) = e₁)) := by
  rfl

@[grind =]
lemma TwoSwitch.isBetween_iff (τ : TwoSwitch V) (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    τ.IsBetween G e₁ e₂ ↔
      τ.IsValid G ∧
        (s(τ.a, τ.b) = e₁ ∧ s(τ.c, τ.d) = e₂ ∨ s(τ.a, τ.b) = e₂ ∧ s(τ.c, τ.d) = e₁) := by
  rfl

/-- Applying $\tau = \binom{a\ b}{c\ d}$ to `G`: if `τ` is valid on `G`, removes `ab, cd` and
adds `ac, bd`; otherwise leaves `G` unchanged. -/
noncomputable def TwoSwitch.apply (τ : TwoSwitch V) (G : SimpleGraph V) : SimpleGraph V := by
  classical
  exact if τ.IsValid G then
    G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} ⊔ SimpleGraph.edge τ.a τ.c ⊔ SimpleGraph.edge τ.b τ.d
  else G

lemma TwoSwitch.apply_of_isValid {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    τ.apply G =
      G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} ⊔
        SimpleGraph.edge τ.a τ.c ⊔ SimpleGraph.edge τ.b τ.d := by
  classical
  dsimp only [TwoSwitch.apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

lemma TwoSwitch.apply_of_not_isValid {τ : TwoSwitch V} {G : SimpleGraph V} (h : ¬ τ.IsValid G) :
    τ.apply G = G := by
  classical
  dsimp only [TwoSwitch.apply]
  exact ite_eq_right_iff.mpr fun hval ↦ absurd hval h

@[simp]
lemma TwoSwitch.adj_apply_of_isValid {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G)
    (u v : V) :
    (τ.apply G).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ≠ s(τ.a, τ.b) ∧ s(u, v) ≠ s(τ.c, τ.d)) ∨
        s(u, v) = s(τ.a, τ.c) ∨ s(u, v) = s(τ.b, τ.d) := by
  rw [τ.apply_of_isValid h]
  have hv := (τ.isValid_iff G).mp h
  rcases hv with ⟨_, hac, _, _, hbd, _, _, _, _, _⟩
  simp only [sup_adj, deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    edge_adj]
  have hac_iff : ((u = τ.a ∧ v = τ.c ∨ u = τ.c ∧ v = τ.a) ∧ u ≠ v) ↔ s(u, v) = s(τ.a, τ.c) := by
    rw [Sym2.eq_iff]
    refine ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, ?_⟩⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hac
    · exact hac.symm
  have hbd_iff : ((u = τ.b ∧ v = τ.d ∨ u = τ.d ∧ v = τ.b) ∧ u ≠ v) ↔ s(u, v) = s(τ.b, τ.d) := by
    rw [Sym2.eq_iff]
    refine ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, ?_⟩⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbd
    · exact hbd.symm
  rw [hac_iff, hbd_iff, or_assoc]

lemma TwoSwitch.edgeSet_apply_of_isValid {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    (τ.apply G).edgeSet =
      (G.edgeSet \ {s(τ.a, τ.b), s(τ.c, τ.d)}) ∪ {s(τ.a, τ.c), s(τ.b, τ.d)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, τ.adj_apply_of_isValid h, Set.mem_union, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- Left-to-right application of a sequence of 2-switches `θ = [τ₁, …, τᵣ]` to a graph `G`,
computing `τᵣ(…(τ₁(G)))`. -/
noncomputable def applySwitchSeq (G : SimpleGraph V) : List (TwoSwitch V) → SimpleGraph V
  | [] => G
  | τ :: θ => applySwitchSeq (τ.apply G) θ

@[simp]
lemma applySwitchSeq_nil (G : SimpleGraph V) : applySwitchSeq G [] = G := by rfl

@[simp]
lemma applySwitchSeq_cons (G : SimpleGraph V) (τ : TwoSwitch V) (θ : List (TwoSwitch V)) :
    applySwitchSeq G (τ :: θ) = applySwitchSeq (τ.apply G) θ := by rfl

@[simp]
lemma applySwitchSeq_append (G : SimpleGraph V) (θ₁ θ₂ : List (TwoSwitch V)) :
    applySwitchSeq G (θ₁ ++ θ₂) = applySwitchSeq (applySwitchSeq G θ₁) θ₂ := by
  induction θ₁ generalizing G with
  | nil => simp
  | cons τ θ₁ ih => simp [ih]

/-- `IsSwitchSeq G H θ` asserts that `θ` is a sequence of valid 2-switches transforming `G` into
`H` step by step. -/
def IsSwitchSeq (G H : SimpleGraph V) : List (TwoSwitch V) → Prop
  | [] => G = H
  | τ :: θ => τ.IsValid G ∧ IsSwitchSeq (τ.apply G) H θ

@[simp]
lemma isSwitchSeq_nil (G H : SimpleGraph V) : IsSwitchSeq G H [] ↔ G = H := by rfl

@[simp]
lemma isSwitchSeq_cons (G H : SimpleGraph V) (τ : TwoSwitch V) (θ : List (TwoSwitch V)) :
    IsSwitchSeq G H (τ :: θ) ↔ τ.IsValid G ∧ IsSwitchSeq (τ.apply G) H θ := by rfl

lemma IsSwitchSeq.applySwitchSeq_eq {G H : SimpleGraph V} {θ : List (TwoSwitch V)}
    (h : IsSwitchSeq G H θ) : applySwitchSeq G θ = H := by
  induction θ generalizing G with
  | nil => exact (isSwitchSeq_nil G H).mp h
  | cons τ θ ih => exact ih ((isSwitchSeq_cons G H τ θ).mp h).2

/-- `IsConstrainedSwitchSeq P G H θ` asserts that `θ` is a valid 2-switch sequence transforming
`G` into `H` such that `G`, `H`, and every intermediate graph satisfy `P`. -/
def IsConstrainedSwitchSeq (P : SimpleGraph V → Prop) (G H : SimpleGraph V) :
    List (TwoSwitch V) → Prop
  | [] => P G ∧ G = H
  | τ :: θ => P G ∧ τ.IsValid G ∧ IsConstrainedSwitchSeq P (τ.apply G) H θ

@[simp]
lemma isConstrainedSwitchSeq_nil (P : SimpleGraph V → Prop) (G H : SimpleGraph V) :
    IsConstrainedSwitchSeq P G H [] ↔ P G ∧ G = H := by rfl

@[simp]
lemma isConstrainedSwitchSeq_cons (P : SimpleGraph V → Prop) (G H : SimpleGraph V)
    (τ : TwoSwitch V) (θ : List (TwoSwitch V)) :
    IsConstrainedSwitchSeq P G H (τ :: θ) ↔
      P G ∧ τ.IsValid G ∧ IsConstrainedSwitchSeq P (τ.apply G) H θ := by rfl

lemma IsConstrainedSwitchSeq.isSwitchSeq {P : SimpleGraph V → Prop} {G H : SimpleGraph V}
    {θ : List (TwoSwitch V)} (h : IsConstrainedSwitchSeq P G H θ) : IsSwitchSeq G H θ := by
  induction θ generalizing G with
  | nil => exact ((isConstrainedSwitchSeq_nil P G H).mp h).2
  | cons τ θ ih =>
    have hc := (isConstrainedSwitchSeq_cons P G H τ θ).mp h
    exact (isSwitchSeq_cons G H τ θ).mpr ⟨hc.2.1, ih hc.2.2⟩

lemma IsConstrainedSwitchSeq.left {P : SimpleGraph V → Prop} {G H : SimpleGraph V}
    {θ : List (TwoSwitch V)} (h : IsConstrainedSwitchSeq P G H θ) : P G := by
  cases θ with
  | nil => exact ((isConstrainedSwitchSeq_nil P G H).mp h).1
  | cons τ θ => exact ((isConstrainedSwitchSeq_cons P G H τ θ).mp h).1

lemma IsConstrainedSwitchSeq.right {P : SimpleGraph V → Prop} {G H : SimpleGraph V}
    {θ : List (TwoSwitch V)} (h : IsConstrainedSwitchSeq P G H θ) : P H := by
  induction θ generalizing G with
  | nil =>
    have hc := (isConstrainedSwitchSeq_nil P G H).mp h
    exact hc.2 ▸ hc.1
  | cons τ θ ih => exact ih ((isConstrainedSwitchSeq_cons P G H τ θ).mp h).2.2

lemma IsConstrainedSwitchSeq.append {P : SimpleGraph V → Prop} {G K H : SimpleGraph V}
    {θ₁ θ₂ : List (TwoSwitch V)} (h₁ : IsConstrainedSwitchSeq P G K θ₁)
    (h₂ : IsConstrainedSwitchSeq P K H θ₂) :
    IsConstrainedSwitchSeq P G H (θ₁ ++ θ₂) := by
  induction θ₁ generalizing G with
  | nil =>
    have hc := (isConstrainedSwitchSeq_nil P G K).mp h₁
    simpa [hc.2] using h₂
  | cons τ θ₁ ih =>
    have hc := (isConstrainedSwitchSeq_cons P G K τ θ₁).mp h₁
    exact (isConstrainedSwitchSeq_cons P G H τ (θ₁ ++ θ₂)).mpr ⟨hc.1, hc.2.1, ih hc.2.2⟩

/-- Symmetric 2-switch adjacency between two graphs `G` and `H`: `H` is obtained from `G` by a
single valid 2-switch. -/
def AdjByTwoSwitch (G H : SimpleGraph V) : Prop :=
  ∃ τ : TwoSwitch V, τ.IsValid G ∧ τ.apply G = H

lemma adjByTwoSwitch_def (G H : SimpleGraph V) :
    AdjByTwoSwitch G H = ∃ τ : TwoSwitch V, τ.IsValid G ∧ τ.apply G = H := by rfl

@[simp, grind =]
lemma adjByTwoSwitch_iff (G H : SimpleGraph V) :
    AdjByTwoSwitch G H ↔ ∃ τ : TwoSwitch V, τ.IsValid G ∧ τ.apply G = H := by rfl

lemma TwoSwitch.isValid_inv {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    τ.inv.IsValid (τ.apply G) := by
  have hv := (τ.isValid_iff G).mp h
  rcases hv with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  have h1 : s(τ.a, τ.c) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, h'⟩ | ⟨h', _⟩) <;> [exact hbc.symm h'; exact hab h']
  have h2 : s(τ.a, τ.c) ≠ s(τ.c, τ.d) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h', _⟩ | ⟨h', _⟩) <;> [exact hac h'; exact had h']
  have h3 : s(τ.b, τ.d) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h', _⟩ | ⟨_, h'⟩) <;> [exact hab h'.symm; exact had.symm h']
  have h4 : s(τ.b, τ.d) ≠ s(τ.c, τ.d) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h', _⟩ | ⟨h', _⟩) <;> [exact hbc h'; exact hbd h']
  rw [TwoSwitch.isValid_iff]
  simp only [TwoSwitch.inv_a, TwoSwitch.inv_b, TwoSwitch.inv_c, TwoSwitch.inv_d]
  refine ⟨hac, hab, had, hbc.symm, hcd, hbd, ?_, ?_, ?_, ?_⟩
  · rw [τ.adj_apply_of_isValid h]; exact Or.inr (Or.inl rfl)
  · rw [τ.adj_apply_of_isValid h]; exact Or.inr (Or.inr rfl)
  · rw [τ.adj_apply_of_isValid h]
    rintro (⟨_, h', _⟩ | h' | h')
    · exact h' rfl
    · exact h1.symm h'
    · exact h3.symm h'
  · rw [τ.adj_apply_of_isValid h]
    rintro (⟨_, _, h'⟩ | h' | h')
    · exact h' rfl
    · exact h2.symm h'
    · exact h4.symm h'

@[simp]
lemma TwoSwitch.apply_inv_apply {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    τ.inv.apply (τ.apply G) = G := by
  have hinv := TwoSwitch.isValid_inv h
  ext u v
  rw [τ.inv.adj_apply_of_isValid hinv, τ.adj_apply_of_isValid h]
  have hv := (τ.isValid_iff G).mp h
  rcases hv with ⟨hab, hac, had, hbc, hbd, _, eab, ecd, nac, nbd⟩
  simp only [TwoSwitch.inv_a, TwoSwitch.inv_b, TwoSwitch.inv_c, TwoSwitch.inv_d]
  have h1 : s(τ.a, τ.c) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, h'⟩ | ⟨h', _⟩) <;> [exact hbc.symm h'; exact hab h']
  have h2 : s(τ.a, τ.c) ≠ s(τ.c, τ.d) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h', _⟩ | ⟨h', _⟩) <;> [exact hac h'; exact had h']
  have h3 : s(τ.b, τ.d) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h', _⟩ | ⟨_, h'⟩) <;> [exact hab h'.symm; exact had.symm h']
  have h4 : s(τ.b, τ.d) ≠ s(τ.c, τ.d) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h', _⟩ | ⟨h', _⟩) <;> [exact hbc h'; exact hbd h']
  have heab : s(u, v) = s(τ.a, τ.b) → G.Adj u v := by
    rw [Sym2.eq_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact eab; exact eab.symm]
  have hecd : s(u, v) = s(τ.c, τ.d) → G.Adj u v := by
    rw [Sym2.eq_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact ecd; exact ecd.symm]
  have hnac : s(u, v) = s(τ.a, τ.c) → ¬ G.Adj u v := by
    rw [Sym2.eq_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact nac
    · exact fun h' ↦ nac h'.symm
  have hnbd : s(u, v) = s(τ.b, τ.d) → ¬ G.Adj u v := by
    rw [Sym2.eq_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact nbd
    · exact fun h' ↦ nbd h'.symm
  by_cases h_ab : s(u, v) = s(τ.a, τ.b)
  · simp [h_ab, heab h_ab]
  by_cases h_cd : s(u, v) = s(τ.c, τ.d)
  · simp [h_cd, hecd h_cd]
  by_cases h_ac : s(u, v) = s(τ.a, τ.c)
  · simp [h_ac, hnac h_ac, h1, h2]
  by_cases h_bd : s(u, v) = s(τ.b, τ.d)
  · simp [h_bd, hnbd h_bd, h3, h4]
  simp [h_ab, h_cd, h_ac, h_bd]

lemma TwoSwitch.apply_ne_self {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    τ.apply G ≠ G := by
  intro heq
  have hadj : (τ.apply G).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid h]
  rw [heq] at hadj
  exact ((τ.isValid_iff G).mp h).2.2.2.2.2.2.2.2.1 hadj

lemma AdjByTwoSwitch.symm {G H : SimpleGraph V} (h : AdjByTwoSwitch G H) :
    AdjByTwoSwitch H G := by
  obtain ⟨τ, hval, rfl⟩ := (adjByTwoSwitch_iff G H).mp h
  exact (adjByTwoSwitch_iff _ _).mpr ⟨τ.inv, TwoSwitch.isValid_inv hval, τ.apply_inv_apply hval⟩

lemma AdjByTwoSwitch.ne {G H : SimpleGraph V} (h : AdjByTwoSwitch G H) : G ≠ H := by
  obtain ⟨τ, hval, rfl⟩ := (adjByTwoSwitch_iff G H).mp h
  exact (τ.apply_ne_self hval).symm

end TwoSwitchDefs

/-! ### 2. Degree Realizations and Realization Subgraphs -/

section RealizationGraphs

variable {V : Type*}

/-- A simple graph `G` has **degree sequence** `d : V → ℕ` if every vertex `v` has neighbor-set
cardinality `d v` in `G`. -/
def HasDegreeSeq (d : V → ℕ) (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.neighborSet v).ncard = d v

lemma hasDegreeSeq_def (d : V → ℕ) (G : SimpleGraph V) :
    HasDegreeSeq d G = ∀ v : V, (G.neighborSet v).ncard = d v := by rfl

@[simp, grind =]
lemma hasDegreeSeq_iff (d : V → ℕ) (G : SimpleGraph V) :
    HasDegreeSeq d G ↔ ∀ v : V, (G.neighborSet v).ncard = d v := by rfl

lemma hasDegreeSeq_iff_degree [Fintype V] (d : V → ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasDegreeSeq d G ↔ ∀ v : V, G.degree v = d v := by
  rw [hasDegreeSeq_iff]
  refine forall_congr' fun v ↦ ?_
  have heq : (G.neighborSet v).ncard = G.degree v :=
    (congrArg Set.ncard (G.coe_neighborFinset v).symm).trans
      ((Set.ncard_coe_finset (G.neighborFinset v)).trans (G.card_neighborFinset_eq_degree v))
  rw [heq]

lemma HasDegreeSeq.isGraphical {d : V → ℕ} {G : SimpleGraph V} (h : HasDegreeSeq d G) :
    IsGraphical d :=
  ⟨G, (hasDegreeSeq_iff d G).mp h⟩

private lemma sym2_ne_of_left_not_mem {α : Type*} {x y p q : α} (h : x ≠ p ∧ x ≠ q) :
    s(x, y) ≠ s(p, q) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · exact h.1 rfl
  · exact h.2 rfl

private lemma neighborSet_update_of_valid {G : SimpleGraph V} {τ : TwoSwitch V}
    (h : τ.IsValid G) :
    (τ.apply G).neighborSet τ.a = insert τ.c (G.neighborSet τ.a \ {τ.b}) ∧
    (τ.apply G).neighborSet τ.b = insert τ.d (G.neighborSet τ.b \ {τ.a}) ∧
    (τ.apply G).neighborSet τ.c = insert τ.a (G.neighborSet τ.c \ {τ.d}) ∧
    (τ.apply G).neighborSet τ.d = insert τ.b (G.neighborSet τ.d \ {τ.c}) ∧
    ∀ v, v ≠ τ.a → v ≠ τ.b → v ≠ τ.c → v ≠ τ.d →
      (τ.apply G).neighborSet v = G.neighborSet v := by
  have hv := (τ.isValid_iff G).mp h
  rcases hv with ⟨hab, hac, had, hbc, hbd, hcd, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext w
    simp only [mem_neighborSet, τ.adj_apply_of_isValid h, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨hw, h1, _⟩ | h1 | h1)
      · exact Or.inr ⟨hw, fun hwb ↦ h1 (hwb ▸ rfl)⟩
      · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h2, _⟩
        · exact Or.inl rfl
        · exact absurd h2 hac
      · exfalso; exact sym2_ne_of_left_not_mem ⟨hab, had⟩ h1
    · rintro (rfl | ⟨hw, hwb⟩)
      · exact Or.inr (Or.inl rfl)
      · refine Or.inl ⟨hw, ?_, sym2_ne_of_left_not_mem ⟨hac, had⟩⟩
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨_, rfl⟩ | ⟨h2, _⟩) <;> [exact hwb rfl; exact hab h2]
  · ext w
    simp only [mem_neighborSet, τ.adj_apply_of_isValid h, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨hw, h1, _⟩ | h1 | h1)
      · refine Or.inr ⟨hw, fun hwa ↦ h1 ?_⟩
        rw [hwa, Sym2.eq_swap]
      · exfalso; exact sym2_ne_of_left_not_mem ⟨hab.symm, hbc⟩ h1
      · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h2, _⟩
        · exact Or.inl rfl
        · exact absurd h2 hbd
    · rintro (rfl | ⟨hw, hwa⟩)
      · exact Or.inr (Or.inr rfl)
      · refine Or.inl ⟨hw, ?_, sym2_ne_of_left_not_mem ⟨hbc, hbd⟩⟩
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h2, _⟩ | ⟨_, rfl⟩) <;> [exact hab.symm h2; exact hwa rfl]
  · ext w
    simp only [mem_neighborSet, τ.adj_apply_of_isValid h, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨hw, _, h2⟩ | h1 | h1)
      · exact Or.inr ⟨hw, fun hwd ↦ h2 (hwd ▸ rfl)⟩
      · rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, rfl⟩
        · exact absurd h2 hac.symm
        · exact Or.inl rfl
      · exfalso; exact sym2_ne_of_left_not_mem ⟨hbc.symm, hcd⟩ h1
    · rintro (rfl | ⟨hw, hwd⟩)
      · exact Or.inr (Or.inl (Sym2.eq_swap))
      · refine Or.inl ⟨hw, sym2_ne_of_left_not_mem ⟨hac.symm, hbc.symm⟩, ?_⟩
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨_, rfl⟩ | ⟨h2, _⟩) <;> [exact hwd rfl; exact hcd h2]
  · ext w
    simp only [mem_neighborSet, τ.adj_apply_of_isValid h, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨hw, _, h2⟩ | h1 | h1)
      · refine Or.inr ⟨hw, fun hwc ↦ h2 ?_⟩
        rw [hwc, Sym2.eq_swap]
      · exfalso; exact sym2_ne_of_left_not_mem ⟨had.symm, hcd.symm⟩ h1
      · rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, rfl⟩
        · exact absurd h2 hbd.symm
        · exact Or.inl rfl
    · rintro (rfl | ⟨hw, hwc⟩)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · refine Or.inl ⟨hw, sym2_ne_of_left_not_mem ⟨had.symm, hbd.symm⟩, ?_⟩
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h2, _⟩ | ⟨_, rfl⟩) <;> [exact hcd.symm h2; exact hwc rfl]
  · intro v hva hvb hvc hvd
    ext w
    simp only [mem_neighborSet, τ.adj_apply_of_isValid h]
    constructor
    · rintro (⟨hw, _, _⟩ | h1 | h1)
      · exact hw
      · exfalso; exact sym2_ne_of_left_not_mem ⟨hva, hvc⟩ h1
      · exfalso; exact sym2_ne_of_left_not_mem ⟨hvb, hvd⟩ h1
    · intro hw
      exact Or.inl ⟨hw, sym2_ne_of_left_not_mem ⟨hva, hvb⟩, sym2_ne_of_left_not_mem ⟨hvc, hvd⟩⟩

lemma TwoSwitch.hasDegreeSeq_apply [Finite V] {d : V → ℕ} {τ : TwoSwitch V} {G : SimpleGraph V}
    (hd : HasDegreeSeq d G) : HasDegreeSeq d (τ.apply G) := by
  by_cases h : τ.IsValid G
  · obtain ⟨ha, hb, hc, hd_eq, hrest⟩ := neighborSet_update_of_valid h
    have hv := (τ.isValid_iff G).mp h
    rcases hv with ⟨_, _, _, _, _, _, eab, ecd, nac, nbd⟩
    rw [hasDegreeSeq_iff] at hd ⊢
    have ncard_swap : ∀ {u old new : V},
        (τ.apply G).neighborSet u = insert new (G.neighborSet u \ {old}) →
        G.Adj u old → ¬ G.Adj u new → ((τ.apply G).neighborSet u).ncard = (G.neighborSet u).ncard :=
      fun {u old new} heq hadj hnadj ↦ by
        have hnot : new ∉ G.neighborSet u \ {old} := fun hm ↦ hnadj hm.1
        have hmem : old ∈ G.neighborSet u := hadj
        rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
          Set.ncard_sdiff_singleton_of_mem hmem]
        have hpos : 1 ≤ (G.neighborSet u).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨old, hmem⟩
        omega
    intro v
    by_cases hva : v = τ.a
    · rw [hva, ncard_swap ha eab nac, hd τ.a]
    by_cases hvb : v = τ.b
    · rw [hvb, ncard_swap hb eab.symm nbd, hd τ.b]
    by_cases hvc : v = τ.c
    · rw [hvc, ncard_swap hc ecd (fun h' ↦ nac h'.symm), hd τ.c]
    by_cases hvd : v = τ.d
    · rw [hvd, ncard_swap hd_eq ecd.symm (fun h' ↦ nbd h'.symm), hd τ.d]
    rw [hrest v hva hvb hvc hvd, hd v]
  · rw [τ.apply_of_not_isValid h]; exact hd

/-- The vertex type $V(\mathcal{G}(d))$ of labeled graphs on `V` realizing degree sequence `d`. -/
abbrev DegreeRealization (d : V → ℕ) : Type _ :=
  {G : SimpleGraph V // HasDegreeSeq d G}

/-- The **realization graph** $\mathcal{G}(d)$ whose vertices are graphs with degree sequence `d`
and whose edges connect realizations related by a single 2-switch. -/
def realizationGraph (d : V → ℕ) : SimpleGraph (DegreeRealization d) where
  Adj G H := AdjByTwoSwitch G.1 H.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp, grind =]
lemma realizationGraph_adj (d : V → ℕ) (G H : DegreeRealization d) :
    (realizationGraph d).Adj G H ↔ AdjByTwoSwitch G.1 H.1 := by rfl

/-- Subtype of realizations of `d` satisfying an additional graph property `P`. -/
abbrev ConstrainedRealization (d : V → ℕ) (P : SimpleGraph V → Prop) : Type _ :=
  {G : DegreeRealization d // P G.1}

/-- Induced subgraph of $\mathcal{G}(d)$ on the realizations satisfying `P`. -/
def constrainedRealizationGraph (d : V → ℕ) (P : SimpleGraph V → Prop) :
    SimpleGraph (ConstrainedRealization d P) :=
  (realizationGraph d).induce {G : DegreeRealization d | P G.1}

@[simp, grind =]
lemma constrainedRealizationGraph_adj (d : V → ℕ) (P : SimpleGraph V → Prop)
    (G H : ConstrainedRealization d P) :
    (constrainedRealizationGraph d P).Adj G H ↔ AdjByTwoSwitch G.1.1 H.1.1 := by rfl

/-- $\mathcal{K}(d)$: subgraph of $\mathcal{G}(d)$ induced by connected graphs. -/
abbrev connectedRealizationGraph (d : V → ℕ) :=
  constrainedRealizationGraph d (fun G ↦ G.Connected)

/-- $\mathcal{F}(d)$: subgraph of $\mathcal{G}(d)$ induced by forests (`IsAcyclic`). -/
abbrev forestRealizationGraph (d : V → ℕ) :=
  constrainedRealizationGraph d (fun G ↦ G.IsAcyclic)

/-- $\mathcal{U}(d)$: subgraph of $\mathcal{G}(d)$ induced by unicyclic graphs. -/
noncomputable abbrev unicyclicRealizationGraph [Fintype V] (d : V → ℕ) :=
  constrainedRealizationGraph d (fun G ↦ by classical exact G.IsUnicyclic)

/-- $\mathcal{P}(d)$: subgraph of $\mathcal{G}(d)$ induced by pseudoforests. -/
abbrev pseudoforestRealizationGraph (d : V → ℕ) :=
  constrainedRealizationGraph d (fun G ↦ G.IsPseudoforest)

/-- Subgraph of $\mathcal{G}(d)$ induced by bipartite graphs. -/
abbrev bipartiteRealizationGraph (d : V → ℕ) :=
  constrainedRealizationGraph d (fun G ↦ G.IsBipartite)

/-- Subgraph of $\mathcal{G}(d)$ induced by non-bipartite graphs. -/
abbrev nonBipartiteRealizationGraph (d : V → ℕ) :=
  constrainedRealizationGraph d (fun G ↦ ¬ G.IsBipartite)

end RealizationGraphs

/-! ### 3. Constrained 2-Switches (t-switch, f-switch, u-switch, p-switch) -/

section ConstrainedSwitches

variable {V : Type*}

/-- A 2-switch `τ` on a tree `T` is a **t-switch** if `τ` is valid on `T`, `T` is a tree, and
`τ(T)` is also a tree. -/
def IsTSwitch (τ : TwoSwitch V) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ τ.IsValid T ∧ (τ.apply T).IsTree

@[simp, grind =]
lemma isTSwitch_iff (τ : TwoSwitch V) (T : SimpleGraph V) :
    IsTSwitch τ T ↔ T.IsTree ∧ τ.IsValid T ∧ (τ.apply T).IsTree := by rfl

/-- A 2-switch `τ` on a forest `F` is an **f-switch** if `τ` is valid on `F`, `F` is acyclic, and
`τ(F)` is also acyclic. -/
def IsFSwitch (τ : TwoSwitch V) (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ τ.IsValid F ∧ (τ.apply F).IsAcyclic

@[simp, grind =]
lemma isFSwitch_iff (τ : TwoSwitch V) (F : SimpleGraph V) :
    IsFSwitch τ F ↔ F.IsAcyclic ∧ τ.IsValid F ∧ (τ.apply F).IsAcyclic := by rfl

/-- A 2-switch `τ` on a unicyclic graph `U` is a **u-switch** if `τ` is valid on `U`, `U` is
unicyclic, and `τ(U)` is also unicyclic. -/
def IsUSwitch [Fintype V] (τ : TwoSwitch V) (U : SimpleGraph V) : Prop := by
  classical exact U.IsUnicyclic ∧ τ.IsValid U ∧ (τ.apply U).IsUnicyclic

lemma isUSwitch_iff [Fintype V] (τ : TwoSwitch V) (U : SimpleGraph V)
    [dU : DecidableRel U.Adj] [dU' : DecidableRel (τ.apply U).Adj] :
    IsUSwitch τ U ↔ U.IsUnicyclic ∧ τ.IsValid U ∧ (τ.apply U).IsUnicyclic := by
  dsimp only [IsUSwitch]
  have h1 : @IsUnicyclic V _ U (Classical.decRel U.Adj) ↔ @IsUnicyclic V _ U dU := by
    simp only [isUnicyclic_iff, ← Set.ncard_coe_finset, coe_edgeFinset]
  have h2 : @IsUnicyclic V _ (τ.apply U) (Classical.decRel (τ.apply U).Adj) ↔
      @IsUnicyclic V _ (τ.apply U) dU' := by
    simp only [isUnicyclic_iff, ← Set.ncard_coe_finset, coe_edgeFinset]
  rw [h1, h2]

/-- A 2-switch `τ` on a pseudoforest `G` is a **p-switch** if `τ` is valid on `G`, `G` is a
pseudoforest, and `τ(G)` is also a pseudoforest. -/
def IsPSwitch (τ : TwoSwitch V) (G : SimpleGraph V) : Prop :=
  G.IsPseudoforest ∧ τ.IsValid G ∧ (τ.apply G).IsPseudoforest

@[simp, grind =]
lemma isPSwitch_iff (τ : TwoSwitch V) (G : SimpleGraph V) :
    IsPSwitch τ G ↔ G.IsPseudoforest ∧ τ.IsValid G ∧ (τ.apply G).IsPseudoforest := by rfl

end ConstrainedSwitches

/-! ### 4. Trimmable Leaves, Cycle/Forest Decomposition, and Cyclicity -/

section StructuralDefs

variable {V : Type*}

/-- The set $\Lambda(G, H)$ of **trimmable leaves** shared by `G` and `H`: vertices `ℓ` of degree
`1` in both `G` and `H` that share a common neighbor `v` in `E(G) ∩ E(H)`. -/
def trimmableLeaves (G H : SimpleGraph V) : Set V :=
  {ℓ : V | (G.neighborSet ℓ).ncard = 1 ∧ (H.neighborSet ℓ).ncard = 1 ∧
    ∃ v : V, G.Adj ℓ v ∧ H.Adj ℓ v}

lemma trimmableLeaves_def (G H : SimpleGraph V) :
    trimmableLeaves G H =
      {ℓ : V | (G.neighborSet ℓ).ncard = 1 ∧ (H.neighborSet ℓ).ncard = 1 ∧
        ∃ v : V, G.Adj ℓ v ∧ H.Adj ℓ v} := by rfl

@[simp, grind =]
lemma mem_trimmableLeaves (G H : SimpleGraph V) (ℓ : V) :
    ℓ ∈ trimmableLeaves G H ↔
      (G.neighborSet ℓ).ncard = 1 ∧ (H.neighborSet ℓ).ncard = 1 ∧
        ∃ v : V, G.Adj ℓ v ∧ H.Adj ℓ v := by rfl

/-- The set of vertices of `G` that belong to at least one cycle of `G`. -/
def cycleVerts (G : SimpleGraph V) : Set V :=
  {v : V | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support}

lemma cycleVerts_def (G : SimpleGraph V) :
    cycleVerts G = {v : V | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support} := by rfl

@[simp, grind =]
lemma mem_cycleVerts (G : SimpleGraph V) (v : V) :
    v ∈ cycleVerts G ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support := by rfl

/-- $\mathrm{Cyc}(G)$ (Section 4, L548): the subgraph of `G` induced by all vertices belonging to
some cycle of `G`. -/
abbrev cyclesSubgraph (G : SimpleGraph V) : SimpleGraph (cycleVerts G) :=
  G.induce (cycleVerts G)

/-- Spanning representation of $\mathrm{Cyc}(G)$ on vertex set `V` (keeping all edges of
$\mathrm{Cyc}(G)$ and leaving `V \ V(\mathrm{Cyc}(G))` isolated), used for edge-set membership
$e \in E(\mathrm{Cyc}(G))$. -/
def cyclesSpanning (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ cycleVerts G ∧ v ∈ cycleVerts G
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp, grind =]
lemma cyclesSpanning_adj (G : SimpleGraph V) (u v : V) :
    (cyclesSpanning G).Adj u v ↔ G.Adj u v ∧ u ∈ cycleVerts G ∧ v ∈ cycleVerts G := by rfl

/-- $\mathrm{For}(G) = G - E(\mathrm{Cyc}(G))$ (Section 4, L549): the spanning subgraph of `G`
obtained by deleting all edges of $\mathrm{Cyc}(G)$. -/
def forestSubgraph (G : SimpleGraph V) : SimpleGraph V :=
  G.deleteEdges (cyclesSpanning G).edgeSet

lemma forestSubgraph_def (G : SimpleGraph V) :
    forestSubgraph G = G.deleteEdges (cyclesSpanning G).edgeSet := by rfl

@[simp, grind =]
lemma forestSubgraph_adj (G : SimpleGraph V) (u v : V) :
    (forestSubgraph G).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ cycleVerts G ∧ v ∈ cycleVerts G) := by
  rw [forestSubgraph_def, deleteEdges_adj, mem_edgeSet, cyclesSpanning_adj]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨h1, h3⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 h3.2⟩⟩

/-- Number of connected components $\kappa(G)$ of a graph `G`. -/
noncomputable def componentCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

lemma componentCount_def (G : SimpleGraph V) :
    componentCount G = Nat.card G.ConnectedComponent := by rfl

/-- $\mathrm{cyc}(G)$ (Section 5, L640): the number of unoriented simple cycles in a finite simple
graph `G`, defined directly via `SimpleGraph.allSimpleCycles`. -/
noncomputable def cycleCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.allSimpleCycles.card

lemma cycleCount_def [Fintype V] (G : SimpleGraph V) :
    cycleCount G = G.allSimpleCycles.card := by rfl

lemma cycleCount_eq_natCard [Fintype V] (G : SimpleGraph V) :
    cycleCount G = Nat.card (SimpleCycle G) := by
  classical
  rw [cycleCount_def]
  have hbij : Function.Bijective (fun x : G.allSimpleCycles ↦ x.1) :=
    ⟨fun _ _ h ↦ Subtype.ext h, fun γ ↦ ⟨⟨γ, SimpleGraph.mem_allSimpleCycles G γ⟩, rfl⟩⟩
  let e : G.allSimpleCycles ≃ SimpleCycle G := Equiv.ofBijective _ hbij
  let _ : Fintype (SimpleCycle G) := Fintype.ofEquiv G.allSimpleCycles e
  rw [← Fintype.card_coe, Fintype.card_congr e, Nat.card_eq_fintype_card]

/-- Section 5 (L640): a graph `G` has **cyclicity bounded by `k`** if every connected component
`H` of `G` has at most `k` simple cycles. -/
def HasCyclicityLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : G.ConnectedComponent, Nat.card (SimpleCycle (G.induce C.supp)) ≤ k

@[simp, grind =]
lemma hasCyclicityLe_iff (G : SimpleGraph V) (k : ℕ) :
    HasCyclicityLe G k ↔
      ∀ C : G.ConnectedComponent, Nat.card (SimpleCycle (G.induce C.supp)) ≤ k := by rfl

/-- Exact cyclicity $c(G) = \max_{H} \mathrm{cyc}(H)$ over the connected components of `G`. -/
noncomputable def cyclicity (G : SimpleGraph V) : ℕ :=
  sSup (Set.range fun C : G.ConnectedComponent ↦ Nat.card (SimpleCycle (G.induce C.supp)))

lemma cyclicity_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    cyclicity G ≤ k ↔ HasCyclicityLe G k := by
  dsimp only [cyclicity]
  rw [hasCyclicityLe_iff]
  let f : G.ConnectedComponent → ℕ := fun C ↦ Nat.card (SimpleCycle (G.induce C.supp))
  change sSup (Set.range f) ≤ k ↔ ∀ C : G.ConnectedComponent, f C ≤ k
  have hbdd : BddAbove (Set.range f) := by
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    exact Set.Finite.bddAbove (Set.finite_range f)
  rcases isEmpty_or_nonempty G.ConnectedComponent with hempty | hne
  · have hr : Set.range f = ∅ := Set.range_eq_empty f
    have hemp_sup : sSup (∅ : Set ℕ) = 0 := by simp
    rw [hr, hemp_sup]
    exact ⟨fun _ C ↦ isEmptyElim C, fun _ ↦ Nat.zero_le k⟩
  · rw [csSup_le_iff hbdd (Set.range_nonempty f)]
    refine ⟨fun h C ↦ h (f C) (Set.mem_range_self C), fun h b hb ↦ ?_⟩
    rcases hb with ⟨C, rfl⟩
    exact h C

end StructuralDefs

/-! ### 5. Stability, Interval Property, Edge Cover Number, and Path Covering Number -/

section StabilityDefs

variable {V : Type*}

/-- Section 8 (L1128–1132): an integer graph parameter `ξ : SimpleGraph V → ℤ` is **stable** on an
induced subgraph $\mathcal{X} = \mathcal{G}(d)[S]$ of $\mathcal{G}(d)$ if
$|\xi(\tau(G)) - \xi(G)| \le 1$ for every $G \in V(\mathcal{X})$ and every valid 2-switch `τ` on
`G` with $\tau(G) \in V(\mathcal{X})$. -/
def IsStableIn [Finite V] (d : V → ℕ) (S : Set (DegreeRealization d))
    (ξ : SimpleGraph V → ℤ) : Prop :=
  ∀ ⦃G : DegreeRealization d⦄, G ∈ S →
    ∀ ⦃τ : TwoSwitch V⦄, τ.IsValid G.1 →
      (⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩ : DegreeRealization d) ∈ S →
        |ξ (τ.apply G.1) - ξ G.1| ≤ 1

@[simp, grind =]
lemma isStableIn_iff [Finite V] (d : V → ℕ) (S : Set (DegreeRealization d))
    (ξ : SimpleGraph V → ℤ) :
    IsStableIn d S ξ ↔
      ∀ ⦃G : DegreeRealization d⦄, G ∈ S →
        ∀ ⦃τ : TwoSwitch V⦄, τ.IsValid G.1 →
          (⟨τ.apply G.1, τ.hasDegreeSeq_apply G.2⟩ : DegreeRealization d) ∈ S →
            |ξ (τ.apply G.1) - ξ G.1| ≤ 1 := by rfl

/-- Section 8 (L1132): `ξ` is **stable** (unqualified) if it is stable on $\mathcal{G}(d)$ for
every degree sequence `d` (equivalently, $|\xi(\tau(G)) - \xi(G)| \le 1$ for every graph `G` and
valid 2-switch `τ` on `G`). -/
def IsStable [Finite V] (ξ : SimpleGraph V → ℤ) : Prop :=
  ∀ d : V → ℕ, IsStableIn d Set.univ ξ

@[simp, grind =]
lemma isStable_iff [Finite V] (ξ : SimpleGraph V → ℤ) :
    IsStable ξ ↔ ∀ d : V → ℕ, IsStableIn d Set.univ ξ := by rfl

lemma isStable_iff_forall_twoSwitch [Finite V] (ξ : SimpleGraph V → ℤ) :
    IsStable ξ ↔ ∀ (G : SimpleGraph V) (τ : TwoSwitch V), τ.IsValid G →
      |ξ (τ.apply G) - ξ G| ≤ 1 := by
  simp only [isStable_iff, isStableIn_iff, Set.mem_univ, forall_const]
  refine ⟨fun h G τ hτ ↦ ?_, fun h d G τ hτ ↦ h G.1 τ hτ⟩
  exact h (fun v ↦ (G.neighborSet v).ncard)
    (G := ⟨G, (hasDegreeSeq_iff _ _).mpr fun _ ↦ rfl⟩) hτ

/-- Section 8 (L1144): `ξ` has the **interval property** on $\mathcal{X} = \mathcal{G}(d)[S]$ if
for every $G_1, G_2 \in V(\mathcal{X})$ and every integer `k` with $\xi(G_1) \le k \le \xi(G_2)$,
there exists $G \in V(\mathcal{X})$ with $\xi(G) = k$. -/
def HasIntervalPropertyIn (d : V → ℕ) (S : Set (DegreeRealization d))
    (ξ : SimpleGraph V → ℤ) : Prop :=
  ∀ ⦃G₁ G₂ : DegreeRealization d⦄, G₁ ∈ S → G₂ ∈ S →
    ∀ k : ℤ, ξ G₁.1 ≤ k → k ≤ ξ G₂.1 → ∃ G ∈ S, ξ G.1 = k

@[simp, grind =]
lemma hasIntervalPropertyIn_iff (d : V → ℕ) (S : Set (DegreeRealization d))
    (ξ : SimpleGraph V → ℤ) :
    HasIntervalPropertyIn d S ξ ↔
      ∀ ⦃G₁ G₂ : DegreeRealization d⦄, G₁ ∈ S → G₂ ∈ S →
        ∀ k : ℤ, ξ G₁.1 ≤ k → k ≤ ξ G₂.1 → ∃ G ∈ S, ξ G.1 = k := by rfl

/-- Section 8 (L1217): `ξ` has the **interval property** (unqualified) on `d` if `ξ` has the
interval property on every connected induced subgraph $\mathcal{X}$ of $\mathcal{G}(d)$. -/
def HasIntervalProperty (d : V → ℕ) (ξ : SimpleGraph V → ℤ) : Prop :=
  ∀ S : Set (DegreeRealization d), ((realizationGraph d).induce S).Connected →
    HasIntervalPropertyIn d S ξ

@[simp, grind =]
lemma hasIntervalProperty_iff (d : V → ℕ) (ξ : SimpleGraph V → ℤ) :
    HasIntervalProperty d ξ ↔
      ∀ S : Set (DegreeRealization d), ((realizationGraph d).induce S).Connected →
        HasIntervalPropertyIn d S ξ := by rfl

/-- A graph `P` is a **linear forest** (a spanning forest whose connected components are all
paths, i.e., acyclic with maximum degree at most `2`). -/
def IsLinearForest (P : SimpleGraph V) : Prop :=
  P.IsAcyclic ∧ ∀ v : V, (P.neighborSet v).ncard ≤ 2

@[simp, grind =]
lemma isLinearForest_iff (P : SimpleGraph V) :
    IsLinearForest P ↔ P.IsAcyclic ∧ ∀ v : V, (P.neighborSet v).ncard ≤ 2 := by rfl

/-- Section 8.5 (L1528): a **path-covering** $\Phi$ of `G` represented canonically as a spanning
linear forest $\Phi \le G$ whose connected components are vertex-disjoint paths partitioning
`V(G)`. -/
def IsPathCover (G Φ : SimpleGraph V) : Prop :=
  Φ ≤ G ∧ IsLinearForest Φ

@[simp, grind =]
lemma isPathCover_iff (G Φ : SimpleGraph V) :
    IsPathCover G Φ ↔ Φ ≤ G ∧ IsLinearForest Φ := by rfl

/-- Section 8.5 (L1528): the **path-covering number** $\pi(G)$ of a graph `G`, equal to the
minimum number of connected components $\kappa(\Phi)$ over all spanning path-coverings $\Phi$ of
`G`. -/
noncomputable def pathCoveringNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ Φ : SimpleGraph V, IsPathCover G Φ ∧ componentCount Φ = k}

lemma pathCoveringNumber_def (G : SimpleGraph V) :
    pathCoveringNumber G =
      sInf {k : ℕ | ∃ Φ : SimpleGraph V, IsPathCover G Φ ∧ componentCount Φ = k} := by rfl

end StabilityDefs

section FiniteGraphParameters

variable {V : Type*} [Fintype V]

/-- Alias for `PaperLib.SimpleGraph.edgeCoverFinsets` in `SimpleGraph`. -/
noncomputable abbrev _root_.SimpleGraph.edgeCoverFinsets {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  PaperLib.SimpleGraph.edgeCoverFinsets G

/-- Section 8.1 (L1288): the **edge-covering number** $\epsilon(G)$ of a finite graph `G`
(minimum cardinality of an edge cover in `G.edgeCoverFinsets`, meaningful when
`G.IsIsolateFree`). -/
noncomputable def edgeCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F ∈ G.edgeCoverFinsets, F.card = k}

lemma edgeCoverNumber_def (G : SimpleGraph V) :
    edgeCoverNumber G = sInf {k : ℕ | ∃ F ∈ G.edgeCoverFinsets, F.card = k} := by rfl

end FiniteGraphParameters

end Papers.arxiv_2603_07439
