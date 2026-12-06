module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Butbaia, Paul Orland, Coco Huang,
   Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper,
   Sergei Gukov, "Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
   Algebra", arXiv:2606.22922 (v1), https://arxiv.org/abs/2606.22922v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.RingTheory.GradedResolution.AlgebraicHirsch
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Powerset
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Core Definitions for Non-Hirsch Squarefree Monomial Ideals and Search Spaces

This module defines the basic combinatorial, algebraic, and binary-encoding objects used in the
formalization of *Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
Algebra* (`arXiv:2606.22922v1`):

1. **Non-Hirsch ideals, spines, and supporting spines**:
   `IsNonHirsch`, `IsSpine`, `IsSupportingSpine`, and diameter/connectedness consequences.
2. **State space, toggle action, and maximal generator graph**:
   `toggleAction`, exact state-action space cardinalities, `maxFamily`, `maxIdeal`, `maxGraph`,
   and the isomorphism `maxGraphIsoJohnson` with the Johnson graph.
3. **Level-$l$ edges, first syzygy module, reducibility, and obstruction heuristic**:
   `levelEdges`, `syzygyMap`, `syzygyMod`, `syzygyGen`, `IsReducibleEdge`, and `irredHeuristic`.
4. **Binary generator encoding**:
   `binaryEncodeFinset`, `finsetToBitVec`, and `bitVecToFinset` translating monomial `lcm`,
   `gcd`, and quotient exponents into `BitVec` bitwise operations.

## Main declarations

* `Papers.arxiv_2606_22922.IsNonHirsch`, `Papers.arxiv_2606_22922.IsSpine`,
  `Papers.arxiv_2606_22922.IsSupportingSpine`.
* `Papers.arxiv_2606_22922.toggleAction`, `Papers.arxiv_2606_22922.card_stateSpace`,
  `Papers.arxiv_2606_22922.card_actionSpace`, `Papers.arxiv_2606_22922.maxFamily`,
  `Papers.arxiv_2606_22922.maxIdeal`, `Papers.arxiv_2606_22922.maxGraph`,
  `Papers.arxiv_2606_22922.maxGraphIsoJohnson`.
* `Papers.arxiv_2606_22922.levelEdges`, `Papers.arxiv_2606_22922.syzygyMap`,
  `Papers.arxiv_2606_22922.syzygyMod`, `Papers.arxiv_2606_22922.syzygyGen`,
  `Papers.arxiv_2606_22922.IsReducibleEdge`, `Papers.arxiv_2606_22922.irredHeuristic`.
* `Papers.arxiv_2606_22922.binaryEncodeFinset`, `Papers.arxiv_2606_22922.finsetToBitVec`,
  `Papers.arxiv_2606_22922.bitVecToFinset`, `Papers.arxiv_2606_22922.finsetBitVecEquiv`.

## Source correspondence

Corresponds to `arXiv:2606.22922v1`:
- `src/setup.tex` (`\label{eq:algebraicHirsch}`, lines 5–9): `IsNonHirsch`.
- `src/HRL.tex` (`sec:spines`, lines 14–16; `sec:cco`, line 60): `IsSpine`, `IsSupportingSpine`.
- `src/search_algorithms.tex` (`\label{eq:stateActionScaling}`,
  lines 34–60): `toggleAction`, `card_stateSpace`, `card_actionSpace`, `maxFamily`, `maxIdeal`,
  `maxGraph`, `irredHeuristic`.
- `src/sconv.tex` (`\label{eq:binaryMap}`, lines 22–26) and `src/appendices/linear_ideals.tex`
  (`\label{eq:basis}`, lines 68–70, 123–137, 154–158): `levelEdges`,
  `syzygyMap`, `syzygyMod`, `syzygyGen`, `IsReducibleEdge`, `binaryEncodeFinset`,
  `finsetToBitVec`.

## Source notes

None for these definitions (discrepancies in downstream results are documented under
`## Formalization Notes` in `Papers/arxiv_2606_22922/README.md`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_22922

/-! ### 1. Non-Hirsch Ideals, Spines, and Supporting Spines -/

section IdealsAndSpines

universe u

/-- Any finite generator graph with positive diameter is connected. -/
theorem connected_of_pos_diam {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : 0 < (SimpleGraph.generatorGraph S).diam) :
    (SimpleGraph.generatorGraph S).Connected := by
  by_contra hnc
  have hd0 := SimpleGraph.diam_eq_zero_of_not_connected hnc
  omega

/-- Any family of `d`-subsets with `d < (generatorGraph S).diam` is nonempty and connected,
and has positive generator degree `0 < d`. -/
theorem pos_degree_of_lt_diam {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : d < (SimpleGraph.generatorGraph S).diam) :
    0 < d := by
  by_contra! hd0
  have hd : d = 0 := Nat.le_zero.mp hd0
  subst hd
  have hsub : Subsingleton S := ⟨fun a b ↦ Subtype.ext (Subtype.ext
    ((Finset.card_eq_zero.mp a.1.2).trans (Finset.card_eq_zero.mp b.1.2).symm))⟩
  have hdiam0 : (SimpleGraph.generatorGraph S).diam = 0 :=
    SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)
  omega

/-- An equigenerated squarefree monomial ideal of degree `d` given by `S` is **non-Hirsch** over
`k` if it is linearly presented of degree `d` and `(SimpleGraph.generatorGraph S).diam > d`. -/
def IsNonHirsch {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : Prop :=
  MvPolynomial.IsLinearlyPresented
    (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
      (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ∧
    d < (SimpleGraph.generatorGraph S).diam

/-- Definitional formula for `IsNonHirsch`. -/
theorem isNonHirsch_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    IsNonHirsch k S =
      (MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ∧
        d < (SimpleGraph.generatorGraph S).diam) := (rfl)

/-- Characterization of `IsNonHirsch`. -/
@[simp, grind =]
theorem isNonHirsch_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    IsNonHirsch k S ↔
      MvPolynomial.IsLinearlyPresented
        (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
          (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d ∧
        d < (SimpleGraph.generatorGraph S).diam := Iff.rfl

/-- Extract linear presentation from `IsNonHirsch`. -/
theorem IsNonHirsch.isLinearlyPresented {V : Type u} [DecidableEq V] {k : Type u} [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsNonHirsch k S) :
    MvPolynomial.IsLinearlyPresented
      (TauCeti.ofIdealObj V k (MvPolynomial.squarefreeMonomialIdeal k S)
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k S)) d := h.1

/-- Extract the large-diameter condition `d < diam` from `IsNonHirsch`. -/
theorem IsNonHirsch.lt_diam {V : Type u} [DecidableEq V] {k : Type u} [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsNonHirsch k S) :
    d < (SimpleGraph.generatorGraph S).diam := h.2

/-- A non-Hirsch ideal has connected generator graph. -/
theorem IsNonHirsch.connected {V : Type u} [DecidableEq V] {k : Type u} [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsNonHirsch k S) :
    (SimpleGraph.generatorGraph S).Connected :=
  connected_of_pos_diam (Nat.lt_of_le_of_lt (Nat.zero_le d) h.lt_diam)

/-- A non-Hirsch ideal has a nonempty generator family. -/
theorem IsNonHirsch.nonempty {V : Type u} [DecidableEq V] {k : Type u} [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsNonHirsch k S) : S.Nonempty := by
  obtain ⟨v⟩ := h.connected.nonempty
  exact ⟨v.1, v.2⟩

/-- A non-Hirsch ideal has positive generator degree. -/
theorem IsNonHirsch.pos_degree {V : Type u} [DecidableEq V] {k : Type u} [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsNonHirsch k S) : 0 < d :=
  pos_degree_of_lt_diam h.lt_diam

/-- A family `S` of `d`-subsets is a **spine** if its generator graph is isomorphic to a path
graph `SimpleGraph.pathGraph S.card` and satisfies `d < (SimpleGraph.generatorGraph S).diam`. -/
def IsSpine {V : Type*} [DecidableEq V] (d : ℕ)
    (S : Finset {s : Finset V // s.card = d}) : Prop :=
  Nonempty (SimpleGraph.generatorGraph S ≃g SimpleGraph.pathGraph S.card) ∧
    d < (SimpleGraph.generatorGraph S).diam

/-- Definitional formula for `IsSpine`. -/
theorem isSpine_def {V : Type*} [DecidableEq V] (d : ℕ)
    (S : Finset {s : Finset V // s.card = d}) :
    IsSpine d S =
      (Nonempty (SimpleGraph.generatorGraph S ≃g SimpleGraph.pathGraph S.card) ∧
        d < (SimpleGraph.generatorGraph S).diam) := (rfl)

/-- Characterization of `IsSpine`. -/
@[simp, grind =]
theorem isSpine_iff {V : Type*} [DecidableEq V] (d : ℕ)
    (S : Finset {s : Finset V // s.card = d}) :
    IsSpine d S ↔
      Nonempty (SimpleGraph.generatorGraph S ≃g SimpleGraph.pathGraph S.card) ∧
        d < (SimpleGraph.generatorGraph S).diam := Iff.rfl

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  classical
  have hed : G.ediam = H.ediam := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      have hle : H.edist (e u) (e v) ≤ H.ediam := @SimpleGraph.edist_le_ediam _ H (e u) (e v)
      rwa [e.edist_eq] at hle
    · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
      have hle : G.edist (e.symm x) (e.symm y) ≤ G.ediam :=
        @SimpleGraph.edist_le_ediam _ G (e.symm x) (e.symm y)
      rwa [e.symm.edist_eq] at hle
  simp only [SimpleGraph.diam, hed]

/-- A spine has connected generator graph. -/
theorem IsSpine.connected {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsSpine d S) :
    (SimpleGraph.generatorGraph S).Connected :=
  connected_of_pos_diam (Nat.lt_of_le_of_lt (Nat.zero_le d) h.2)

/-- A spine has nonempty generator family. -/
theorem IsSpine.nonempty {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsSpine d S) : S.Nonempty := by
  obtain ⟨v⟩ := h.connected.nonempty
  exact ⟨v.1, v.2⟩

/-- A spine has positive generator degree. -/
theorem IsSpine.pos_degree {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsSpine d S) : 0 < d :=
  pos_degree_of_lt_diam h.2

/-- The generator graph of a spine `S` has diameter `S.card - 1`. -/
theorem IsSpine.diam_eq {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsSpine d S) :
    (SimpleGraph.generatorGraph S).diam = S.card - 1 := by
  obtain ⟨e⟩ := h.1
  exact (iso_diam_eq e).trans (SimpleGraph.diam_pathGraph S.card)

/-- A spine has at least `d + 2` generators (and hence at least `2`). -/
theorem IsSpine.two_le_card {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} (h : IsSpine d S) : d + 2 ≤ S.card := by
  have hd := h.2
  rw [h.diam_eq] at hd
  omega

/-- A spine `s₀` is a **supporting spine** over `k` if there exists a non-Hirsch ideal `s_T` with
`s₀ ⊆ s_T` such that `s₀` is a diameter-realizing path of `s_T`: endpoints `u, v ∈ s₀` realizing
the diameter of `generatorGraph s₀` also realize the diameter of `generatorGraph s_T`, with
`(generatorGraph s₀).diam = (generatorGraph s_T).diam`. -/
def IsSupportingSpine {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (s₀ : Finset {s : Finset V // s.card = d}) : Prop :=
  IsSpine d s₀ ∧
    ∃ (s_T : Finset {s : Finset V // s.card = d}) (hsub : s₀ ⊆ s_T),
      IsNonHirsch k s_T ∧
        ∃ u v : s₀,
          (SimpleGraph.generatorGraph s₀).dist u v = (SimpleGraph.generatorGraph s₀).diam ∧
          (SimpleGraph.generatorGraph s_T).dist ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ =
            (SimpleGraph.generatorGraph s_T).diam ∧
          (SimpleGraph.generatorGraph s₀).diam = (SimpleGraph.generatorGraph s_T).diam

/-- Definitional formula for `IsSupportingSpine`. -/
theorem isSupportingSpine_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (s₀ : Finset {s : Finset V // s.card = d}) :
    IsSupportingSpine k s₀ =
      (IsSpine d s₀ ∧
        ∃ (s_T : Finset {s : Finset V // s.card = d}) (hsub : s₀ ⊆ s_T),
          IsNonHirsch k s_T ∧
            ∃ u v : s₀,
              (SimpleGraph.generatorGraph s₀).dist u v = (SimpleGraph.generatorGraph s₀).diam ∧
              (SimpleGraph.generatorGraph s_T).dist ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ =
                (SimpleGraph.generatorGraph s_T).diam ∧
              (SimpleGraph.generatorGraph s₀).diam =
                (SimpleGraph.generatorGraph s_T).diam) := (rfl)

/-- Characterization of `IsSupportingSpine`. -/
@[simp, grind =]
theorem isSupportingSpine_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (s₀ : Finset {s : Finset V // s.card = d}) :
    IsSupportingSpine k s₀ ↔
      IsSpine d s₀ ∧
        ∃ (s_T : Finset {s : Finset V // s.card = d}) (hsub : s₀ ⊆ s_T),
          IsNonHirsch k s_T ∧
            ∃ u v : s₀,
              (SimpleGraph.generatorGraph s₀).dist u v = (SimpleGraph.generatorGraph s₀).diam ∧
              (SimpleGraph.generatorGraph s_T).dist ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ =
                (SimpleGraph.generatorGraph s_T).diam ∧
              (SimpleGraph.generatorGraph s₀).diam = (SimpleGraph.generatorGraph s_T).diam :=
  Iff.rfl

/-- Every supporting spine is a spine. -/
theorem IsSupportingSpine.isSpine {V : Type u} [DecidableEq V] {k : Type u} [Field k] {d : ℕ}
    {s₀ : Finset {s : Finset V // s.card = d}} (h : IsSupportingSpine k s₀) : IsSpine d s₀ := h.1

end IdealsAndSpines

/-! ### 2. State Space, Toggle Action, and Maximal Generator Graph -/

section StateAndActionSpaces

section Toggle

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Action toggling inclusion of a `d`-subset generator `a` in a monomial-ideal state `S`. -/
def toggleAction (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d}) :
    Finset {s : Finset V // s.card = d} :=
  symmDiff S {a}

/-- Definitional formula for `toggleAction`. -/
theorem toggleAction_def (S : Finset {s : Finset V // s.card = d})
    (a : {s : Finset V // s.card = d}) :
    toggleAction S a = symmDiff S {a} := (rfl)

/-- Conditional insert/erase formula for `toggleAction`. -/
theorem toggleAction_eq_ite (S : Finset {s : Finset V // s.card = d})
    (a : {s : Finset V // s.card = d}) :
    toggleAction S a = if a ∈ S then S.erase a else insert a S := by
  classical
  ext x
  by_cases ha : a ∈ S
  · simp only [toggleAction_def, Finset.mem_symmDiff, Finset.mem_singleton, ha, ↓reduceIte,
      Finset.mem_erase, ne_eq]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [hxa]
  · simp only [toggleAction_def, Finset.mem_symmDiff, Finset.mem_singleton, ha, ↓reduceIte,
      Finset.mem_insert]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [hxa]

/-- Membership characterization for `toggleAction`. -/
@[simp, grind =]
theorem mem_toggleAction_iff (S : Finset {s : Finset V // s.card = d})
    (a x : {s : Finset V // s.card = d}) :
    x ∈ toggleAction S a ↔ (x ∈ S ↔ x ≠ a) := by
  classical
  simp only [toggleAction_def, Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

/-- Toggling the same generator twice is the identity. -/
@[simp]
theorem toggleAction_involutive (a : {s : Finset V // s.card = d}) :
    Function.Involutive (fun S ↦ toggleAction S a) := fun S ↦ by
  ext x
  simp only [mem_toggleAction_iff]
  by_cases hxa : x = a
  · subst hxa; simp
  · simp [hxa]

end Toggle

section StateCard

variable {V : Type*} [Fintype V]

/-- Cardinality of the action space `|\mathcal{A}| = \binom{n}{d}` (`eq:stateActionScaling`). -/
theorem card_actionSpace (d : ℕ) :
    Fintype.card {s : Finset V // s.card = d} = (Fintype.card V).choose d :=
  Fintype.card_finset_len d

/-- Cardinality of the state space `|\mathcal{S}| = 2^{\binom{n}{d}}` (`eq:stateActionScaling`). -/
theorem card_stateSpace (d : ℕ) :
    Fintype.card (Finset {s : Finset V // s.card = d}) = 2 ^ ((Fintype.card V).choose d) := by
  classical
  rw [Fintype.card_finset, Fintype.card_finset_len]

end StateCard

section MaxGraph

/-- The family of all squarefree monomials of degree `d` on a finite variable type `V`. -/
def maxFamily (V : Type*) [Fintype V] (d : ℕ) :
    Finset {s : Finset V // s.card = d} :=
  Finset.univ

/-- Definitional formula for `maxFamily`. -/
theorem maxFamily_def (V : Type*) [Fintype V] (d : ℕ) :
    maxFamily V d = Finset.univ := (rfl)

/-- Membership in `maxFamily` holds universally. -/
@[simp]
theorem mem_maxFamily {V : Type*} [Fintype V] (d : ℕ) (s : {s : Finset V // s.card = d}) :
    s ∈ maxFamily V d := Finset.mem_univ s

/-- The maximal equigenerated squarefree monomial ideal `I_{\max}(d, n)`. -/
noncomputable def maxIdeal (R : Type*) [CommSemiring R] (V : Type*) [Fintype V]
    (d : ℕ) : Ideal (MvPolynomial V R) :=
  MvPolynomial.squarefreeMonomialIdeal R (maxFamily V d)

/-- Definitional formula for `maxIdeal`. -/
theorem maxIdeal_def (R : Type*) [CommSemiring R] (V : Type*) [Fintype V]
    (d : ℕ) : maxIdeal R V d = MvPolynomial.squarefreeMonomialIdeal R (maxFamily V d) := (rfl)

/-- The maximal generator graph `G_{\max}(d, n)` on all `d`-subsets of `V`. -/
def maxGraph (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    SimpleGraph (maxFamily V d) :=
  SimpleGraph.generatorGraph (maxFamily V d)

/-- Definitional formula for `maxGraph`. -/
theorem maxGraph_def (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    maxGraph V d = SimpleGraph.generatorGraph (maxFamily V d) := (rfl)

/-- Canonical graph isomorphism `maxGraph V d ≃g SimpleGraph.johnsonGraph V d`. -/
def maxGraphIsoJohnson (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    maxGraph V d ≃g SimpleGraph.johnsonGraph V d where
  toEquiv :=
    { toFun := fun v ↦ v.1
      invFun := fun s ↦ ⟨s, mem_maxFamily d s⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {_ _} := by
    rw [maxGraph_def, SimpleGraph.generatorGraph_adj_iff_card_union,
      SimpleGraph.johnsonGraph_adj_iff_card_union]
    rfl

/-- Evaluation of `maxGraphIsoJohnson`. -/
@[simp, grind =]
theorem maxGraphIsoJohnson_apply {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (v : maxFamily V d) : maxGraphIsoJohnson V d v = v.1 := (rfl)

/-- Inverse evaluation of `maxGraphIsoJohnson`. -/
@[simp, grind =]
theorem maxGraphIsoJohnson_symm_apply {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (s : {s : Finset V // s.card = d}) :
    (maxGraphIsoJohnson V d).symm s = ⟨s, mem_maxFamily d s⟩ := (rfl)

end MaxGraph

end StateAndActionSpaces

/-! ### 3. Level-$l$ Edges, First Syzygy Module, and Reducibility -/

section SyzygiesAndReducibility

section LevelEdges

variable {V : Type*} [DecidableEq V]

/-- Symmetry of difference cardinality for equal-cardinality `d`-subsets. -/
theorem card_sdiff_comm_of_card_eq {d : ℕ} (u v : {s : Finset V // s.card = d}) :
    (u.1 \ v.1).card = (v.1 \ u.1).card := by
  have hu := Finset.card_sdiff_add_card_inter u.1 v.1
  have hv := Finset.card_sdiff_add_card_inter v.1 u.1
  rw [u.2] at hu
  rw [v.2, Finset.inter_comm] at hv
  omega

/-- The set `E_l(S)` of ordered pairs `(u, v)` of generators in `S` differing by `l` variables. -/
def levelEdges {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (l : ℕ) : Finset (S × S) :=
  Finset.univ.filter fun e : S × S ↦ (e.1.1.1 \ e.2.1.1).card = l

/-- Definitional formula for `levelEdges`. -/
theorem levelEdges_def {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (l : ℕ) :
    levelEdges S l = Finset.univ.filter fun e : S × S ↦ (e.1.1.1 \ e.2.1.1).card = l := (rfl)

/-- Membership characterization for `levelEdges`. -/
@[simp, grind =]
theorem mem_levelEdges_iff {d : ℕ} {S : Finset {s : Finset V // s.card = d}} {l : ℕ}
    {e : S × S} : e ∈ levelEdges S l ↔ (e.1.1.1 \ e.2.1.1).card = l := by
  simp [levelEdges_def]

/-- Level-`1` edges coincide with adjacency in `SimpleGraph.generatorGraph S`. -/
theorem mem_levelEdges_one_iff_adj {d : ℕ} {S : Finset {s : Finset V // s.card = d}}
    {e : S × S} : e ∈ levelEdges S 1 ↔ (SimpleGraph.generatorGraph S).Adj e.1 e.2 := by
  rw [mem_levelEdges_iff, SimpleGraph.generatorGraph_adj]
  have h := Finset.card_sdiff_add_card_inter e.1.1.1 e.2.1.1
  rw [e.1.1.2] at h
  omega

end LevelEdges

section SyzygyModule

variable {V : Type*}

/-- The presentation map `φ₀ : R^S →ₗ[R] R` sending the basis element `e_u` to
`squarefreeMonomial R u.1`. -/
noncomputable def syzygyMap (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    (S → MvPolynomial V R) →ₗ[MvPolynomial V R] MvPolynomial V R where
  toFun c := ∑ u : S, c u * MvPolynomial.squarefreeMonomial R u.1.1
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Definitional formula for `syzygyMap`. -/
theorem syzygyMap_def (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    ⇑(syzygyMap R S) = fun c ↦ ∑ u : S, c u * MvPolynomial.squarefreeMonomial R u.1.1 := (rfl)

/-- Evaluation of `syzygyMap`. -/
@[grind =]
theorem syzygyMap_apply (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (c : S → MvPolynomial V R) :
    syzygyMap R S c = ∑ u : S, c u * MvPolynomial.squarefreeMonomial R u.1.1 := (rfl)

/-- `syzygyMap` sends the standard basis vector `Pi.single u 1` to `squarefreeMonomial R u.1.1`. -/
@[simp]
theorem syzygyMap_single [DecidableEq V] (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u : S) :
    syzygyMap R S (Pi.single u 1) = MvPolynomial.squarefreeMonomial R u.1.1 := by
  classical
  rw [syzygyMap_apply, Finset.sum_eq_single u]
  · simp
  · intro w _ hwu
    simp [hwu]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- The first syzygy module `Syz₁(I_S) = ker(φ₀)` as a submodule of `R^S`. -/
noncomputable def syzygyMod (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    Submodule (MvPolynomial V R) (S → MvPolynomial V R) :=
  LinearMap.ker (syzygyMap R S)

/-- Definitional formula for `syzygyMod`. -/
theorem syzygyMod_def (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    syzygyMod R S = LinearMap.ker (syzygyMap R S) := (rfl)

/-- Membership in `syzygyMod`. -/
@[simp, grind =]
theorem mem_syzygyMod_iff (R : Type*) [CommRing R] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {c : S → MvPolynomial V R} :
    c ∈ syzygyMod R S ↔ ∑ u : S, c u * MvPolynomial.squarefreeMonomial R u.1.1 = 0 := Iff.rfl

end SyzygyModule

section ReducibleEdges

variable {V : Type*} [DecidableEq V]

/-- The Schreyer syzygy generator
`S_{uv} := m_{uv} ε_v - m_{vu} ε_u = x_{u \setminus v} ε_v - x_{v \setminus u} ε_u`. -/
noncomputable def syzygyGen (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) : S → MvPolynomial V R :=
  MvPolynomial.squarefreeMonomial R (u.1.1 \ v.1.1) • Pi.single v 1 -
    MvPolynomial.squarefreeMonomial R (v.1.1 \ u.1.1) • Pi.single u 1

/-- Definitional formula for `syzygyGen`. -/
theorem syzygyGen_def (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    syzygyGen R S u v =
      MvPolynomial.squarefreeMonomial R (u.1.1 \ v.1.1) • Pi.single v 1 -
        MvPolynomial.squarefreeMonomial R (v.1.1 \ u.1.1) • Pi.single u 1 := (rfl)

/-- Evaluation formula for `syzygyGen` at a basis index `w : S`. -/
theorem syzygyGen_apply (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v w : S) :
    syzygyGen R S u v w =
      (if w = v then MvPolynomial.squarefreeMonomial R (u.1.1 \ v.1.1) else 0) -
        (if w = u then MvPolynomial.squarefreeMonomial R (v.1.1 \ u.1.1) else 0) := by
  classical
  simp only [syzygyGen_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp

/-- Every Schreyer generator `syzygyGen R S u v` lies in `syzygyMod R S`. -/
theorem mem_syzygyMod_syzygyGen (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    syzygyGen R S u v ∈ syzygyMod R S := by
  rw [syzygyMod_def, LinearMap.mem_ker, syzygyGen_def, map_sub, map_smul, map_smul,
    syzygyMap_single, syzygyMap_single, smul_eq_mul, smul_eq_mul,
    MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def,
    MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def]
  have hdisj₁ : Disjoint (u.1.1 \ v.1.1) v.1.1 := disjoint_sdiff_self_left
  have hdisj₂ : Disjoint (v.1.1 \ u.1.1) u.1.1 := disjoint_sdiff_self_left
  rw [← Finset.prod_union hdisj₁, ← Finset.prod_union hdisj₂,
    Finset.sdiff_union_self_eq_union, Finset.sdiff_union_self_eq_union, Finset.union_comm, sub_self]

/-- Self-syzygy vanishes: `syzygyGen R S u u = 0`. -/
@[simp]
theorem syzygyGen_self (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u : S) : syzygyGen R S u u = 0 := by
  rw [syzygyGen_def, sub_self]

/-- Antisymmetry: `syzygyGen R S u v = - syzygyGen R S v u`. -/
theorem syzygyGen_antisymm (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    syzygyGen R S u v = - syzygyGen R S v u := by
  rw [syzygyGen_def, syzygyGen_def, neg_sub]

/-- An edge `(u, v)` is **reducible** (`eq:reduction`) if `syzygyGen R S u v` lies in the
`MvPolynomial V R`-span of the level-`1` syzygy generators `{syzygyGen R S e.1 e.2 | e ∈ E_1}`. -/
def IsReducibleEdge (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) : Prop :=
  syzygyGen R S u v ∈
    Submodule.span (MvPolynomial V R)
      ((fun e : S × S ↦ syzygyGen R S e.1 e.2) '' (levelEdges S 1 : Set (S × S)))

/-- Definitional formula for `IsReducibleEdge`. -/
theorem isReducibleEdge_def (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    IsReducibleEdge R S u v =
      (syzygyGen R S u v ∈
        Submodule.span (MvPolynomial V R)
          ((fun e : S × S ↦ syzygyGen R S e.1 e.2) '' (levelEdges S 1 : Set (S × S)))) := (rfl)

/-- Characterization of `IsReducibleEdge` via explicit polynomial coefficients on
`levelEdges S 1`. -/
theorem isReducibleEdge_iff_exists_coeff (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u v : S) :
    IsReducibleEdge R S u v ↔
      ∃ r : S × S → MvPolynomial V R,
        syzygyGen R S u v = ∑ e ∈ levelEdges S 1, r e • syzygyGen R S e.1 e.2 := by
  classical
  rw [isReducibleEdge_def, Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun e ↦ if he : e ∈ levelEdges S 1 then c ⟨e, he⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort (levelEdges S 1)]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    have he' : e ∈ levelEdges S 1 := Finset.mem_coe.mp he
    simp [he']
  · rintro ⟨r, hr⟩
    refine ⟨fun e ↦ r e.1, ?_⟩
    exact (Finset.sum_coe_sort (levelEdges S 1)
      fun e ↦ r e • syzygyGen R S e.1 e.2).trans hr.symm

/-- Edge reducibility is symmetric in the two endpoints `(u, v)`. -/
theorem isReducibleEdge_symm {R : Type*} [CommRing R] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} {u v : S} :
    IsReducibleEdge R S u v ↔ IsReducibleEdge R S v u := by
  have h : ∀ {a b : S}, IsReducibleEdge R S a b → IsReducibleEdge R S b a := fun {a b} hab ↦ by
    rw [isReducibleEdge_def, syzygyGen_antisymm R S b a]
    exact Submodule.neg_mem _ hab
  exact ⟨h, h⟩

/-- The irreducible-edge heuristic `h(I)` (`eq:heuristic`), counting ordered pairs
`e ∈ \bigcup_{l > 1} E_l(S)` that are not reducible. -/
noncomputable def irredHeuristic (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : ℕ :=
  Set.ncard {e : S × S | 1 < (e.1.1.1 \ e.2.1.1).card ∧ ¬ IsReducibleEdge R S e.1 e.2}

/-- Definitional formula for `irredHeuristic`. -/
theorem irredHeuristic_def (R : Type*) [CommRing R] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    irredHeuristic R S =
      Set.ncard {e : S × S | 1 < (e.1.1.1 \ e.2.1.1).card ∧ ¬ IsReducibleEdge R S e.1 e.2} :=
  (rfl)

/-- `irredHeuristic R S = 0` iff every edge of level `l > 1` is reducible. -/
theorem irredHeuristic_eq_zero_iff {R : Type*} [CommRing R] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} :
    irredHeuristic R S = 0 ↔
      ∀ e : S × S, 1 < (e.1.1.1 \ e.2.1.1).card → IsReducibleEdge R S e.1 e.2 := by
  rw [irredHeuristic_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, not_and, not_not]

end ReducibleEdges

end SyzygiesAndReducibility

/-! ### 4. Binary Generator Encoding -/

section BinaryEncoding

/-- Binary encoding map `\sum_{i \in s} 2^i` for a finite subset `s : Finset (Fin n)`
(`eq:binaryMap`, 0-indexed). -/
def binaryEncodeFinset {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ i ∈ s, 2 ^ (i : ℕ)

/-- Definitional formula for `binaryEncodeFinset`. -/
theorem binaryEncodeFinset_def {n : ℕ} (s : Finset (Fin n)) :
    binaryEncodeFinset s = ∑ i ∈ s, 2 ^ (i : ℕ) := (rfl)

/-- Binary `BitVec n` encoding of a subset `s : Finset (Fin n)`. -/
def finsetToBitVec {n : ℕ} (s : Finset (Fin n)) : BitVec n :=
  BitVec.ofNat n (binaryEncodeFinset s)

/-- Definitional formula for `finsetToBitVec`. -/
theorem finsetToBitVec_def {n : ℕ} (s : Finset (Fin n)) :
    finsetToBitVec s = BitVec.ofNat n (binaryEncodeFinset s) := (rfl)

/-- Recovering the subset `Finset (Fin n)` from a `BitVec n` mask. -/
def bitVecToFinset {n : ℕ} (b : BitVec n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ b.getLsbD i.1

/-- Definitional formula for `bitVecToFinset`. -/
theorem bitVecToFinset_def {n : ℕ} (b : BitVec n) :
    bitVecToFinset b = Finset.univ.filter fun i ↦ b.getLsbD i.1 := (rfl)

private lemma sum_pow_two_fin : ∀ n : ℕ, (∑ i : Fin n, 2 ^ (i : ℕ)) + 1 = 2 ^ n
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := sum_pow_two_fin m
    rw [pow_succ]
    omega

private lemma binaryEncodeFinset_lt_two_pow {n : ℕ} (s : Finset (Fin n)) :
    binaryEncodeFinset s < 2 ^ n := by
  have hle : binaryEncodeFinset s ≤ ∑ i : Fin n, 2 ^ (i : ℕ) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  have hsum := sum_pow_two_fin n
  omega

private lemma testBit_two_pow_add_of_false :
    ∀ (k x i : ℕ), x.testBit k = false →
      (2 ^ k + x).testBit i = (decide (k = i) || x.testBit i)
  | 0, x, 0, hx => by
    have h0 : x % 2 = 0 := by
      simpa [Nat.testBit_zero] using hx
    simp [Nat.testBit_zero, Nat.add_mod, h0]
  | 0, x, i + 1, hx => by
    have h0 : x % 2 = 0 := by
      simpa [Nat.testBit_zero] using hx
    have hdiv : (1 + x) / 2 = x / 2 := by omega
    simp [Nat.testBit_succ, hdiv]
  | k + 1, x, 0, _ => by
    have hmod : (2 ^ (k + 1) + x) % 2 = x % 2 := by
      rw [pow_succ']
      omega
    simp [Nat.testBit_zero, hmod]
  | k + 1, x, i + 1, hx => by
    have hx' : (x / 2).testBit k = false := by
      simpa [Nat.testBit_succ] using hx
    have hdiv : (2 ^ (k + 1) + x) / 2 = 2 ^ k + x / 2 := by
      rw [pow_succ']
      omega
    have ih := testBit_two_pow_add_of_false k (x / 2) i hx'
    simpa [Nat.testBit_succ, hdiv] using ih

private lemma testBit_binaryEncodeFinset {n : ℕ} (s : Finset (Fin n)) :
    ∀ i : ℕ, (binaryEncodeFinset s).testBit i = decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp [binaryEncodeFinset_def]
  | @insert a t hat ih =>
    intro i
    rw [binaryEncodeFinset_def, Finset.sum_insert hat, ← binaryEncodeFinset_def]
    have hfalse : (binaryEncodeFinset t).testBit a.1 = false := by
      rw [ih a.1]
      simp [a.2, hat]
    rw [testBit_two_pow_add_of_false a.1 (binaryEncodeFinset t) i hfalse, ih i]
    by_cases hi : i < n
    · simp only [hi, exists_true_left, Finset.mem_insert]
      by_cases hai : a.1 = i
      · have heq : (⟨i, hi⟩ : Fin n) = a := Fin.ext hai.symm
        simp [hai, heq]
      · have hne : (⟨i, hi⟩ : Fin n) ≠ a := fun h ↦ hai (congrArg Fin.val h).symm
        simp [hai, hne]
    · have ha_ne : a.1 ≠ i := fun h ↦ hi (h ▸ a.2)
      simp [hi, ha_ne]

/-- Numerical value `(finsetToBitVec s).toNat` equals `binaryEncodeFinset s` (`eq:binaryMap`). -/
theorem toNat_finsetToBitVec {n : ℕ} (s : Finset (Fin n)) :
    (finsetToBitVec s).toNat = binaryEncodeFinset s := by
  rw [finsetToBitVec_def, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (binaryEncodeFinset_lt_two_pow s)

/-- Bitwise membership characterization of `finsetToBitVec`. -/
@[simp, grind =]
theorem getLsbD_finsetToBitVec {n : ℕ} (s : Finset (Fin n)) (i : ℕ) :
    (finsetToBitVec s).getLsbD i = decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ s) := by
  rw [finsetToBitVec_def, BitVec.getLsbD_ofNat, testBit_binaryEncodeFinset]
  by_cases hi : i < n <;> simp [hi]

/-- Direct `Fin n` membership characterization for `finsetToBitVec`. -/
theorem getLsbD_finsetToBitVec_fin {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (finsetToBitVec s).getLsbD i.1 = decide (i ∈ s) := by
  rw [getLsbD_finsetToBitVec]
  simp [i.2]

/-- Membership characterization for `bitVecToFinset`. -/
@[simp, grind =]
theorem mem_bitVecToFinset {n : ℕ} (b : BitVec n) (i : Fin n) :
    i ∈ bitVecToFinset b ↔ b.getLsbD i.1 = true := by
  simp [bitVecToFinset_def]

/-- `finsetToBitVec` translates `∅` to `0`. -/
@[simp]
theorem finsetToBitVec_empty {n : ℕ} : finsetToBitVec (∅ : Finset (Fin n)) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- `finsetToBitVec` translates union (`lcm`) to bitwise OR (`|||`). -/
@[simp]
theorem finsetToBitVec_union {n : ℕ} (s t : Finset (Fin n)) :
    finsetToBitVec (s ∪ t) = finsetToBitVec s ||| finsetToBitVec t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, getLsbD_finsetToBitVec, hi, exists_true_left, Finset.mem_union,
    Bool.decide_or]

/-- `finsetToBitVec` translates intersection (`gcd`) to bitwise AND (`&&&`). -/
@[simp]
theorem finsetToBitVec_inter {n : ℕ} (s t : Finset (Fin n)) :
    finsetToBitVec (s ∩ t) = finsetToBitVec s &&& finsetToBitVec t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, getLsbD_finsetToBitVec, hi, exists_true_left, Finset.mem_inter,
    Bool.decide_and]

/-- `finsetToBitVec` translates set difference (`t \ s`) to `b(t) &&& ~~~b(s)`. -/
@[simp]
theorem finsetToBitVec_sdiff {n : ℕ} (t s : Finset (Fin n)) :
    finsetToBitVec (t \ s) = finsetToBitVec t &&& ~~~finsetToBitVec s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp only [getLsbD_finsetToBitVec, exists_true_left, Finset.mem_sdiff, Bool.decide_and,
    decide_not, hi, decide_true, Bool.true_and]

/-- Canonical equivalence between subsets of `Fin n` and `n`-bit vectors `BitVec n`. -/
def finsetBitVecEquiv (n : ℕ) : Finset (Fin n) ≃ BitVec n where
  toFun := finsetToBitVec
  invFun := bitVecToFinset
  left_inv s := by
    ext i
    rw [mem_bitVecToFinset, getLsbD_finsetToBitVec_fin, decide_eq_true_iff]
  right_inv b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_finsetToBitVec]
    simp only [hi, exists_true_left, mem_bitVecToFinset]
    cases b.getLsbD i <;> rfl

/-- Evaluation of `finsetBitVecEquiv`. -/
@[simp, grind =]
theorem finsetBitVecEquiv_apply {n : ℕ} (s : Finset (Fin n)) :
    finsetBitVecEquiv n s = finsetToBitVec s := (rfl)

/-- Inverse evaluation of `finsetBitVecEquiv`. -/
@[simp, grind =]
theorem finsetBitVecEquiv_symm_apply {n : ℕ} (b : BitVec n) :
    (finsetBitVecEquiv n).symm b = bitVecToFinset b := (rfl)

/-- Injectivity of `finsetToBitVec`. -/
@[simp]
theorem finsetToBitVec_inj {n : ℕ} {s t : Finset (Fin n)} :
    finsetToBitVec s = finsetToBitVec t ↔ s = t :=
  (finsetBitVecEquiv n).injective.eq_iff

/-- Subset inclusion in `Finset (Fin n)` corresponds to `a ||| b = b` (`a &&& b = a`). -/
theorem subset_iff_bitVec_or_eq {n : ℕ} (s t : Finset (Fin n)) :
    s ⊆ t ↔ (finsetToBitVec t ||| finsetToBitVec s) = finsetToBitVec t := by
  rw [← finsetToBitVec_union, finsetToBitVec_inj, Finset.union_eq_left]

end BinaryEncoding

end Papers.arxiv_2606_22922
