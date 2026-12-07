module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.Defs
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal Paths and Short-Ends Covers

This module formalizes the terminal-path definitions and the short-ends cover lemma for
properly arc-colored `d`-regular digraphs containing no rainbow path of length `(1 - ε) d`:

- Path suffixes (`pathSuffix`), raw-terminal, strong-terminal, weak-terminal, and valid
  rainbow paths (`IsRawTerminal`, `IsStrongTerminal`, `IsWeakTerminal`, `IsValidPath`),
  and covers (`IsPathCover`).
- Lower bound on valid children of non-terminal valid paths (`valid_children_card_gt`) and
  existence of strong-terminal extensions (`exists_strongTerminal_extension`).
- Uniform cover constants (`shortEndsK`, `shortEndsEps2`, `shortEndsMaxStep`, `shortEndsEps3`,
  `shortEndsD0`, `heavyK2`, `heavyEps4`) and the short-ends cover lemma
  (`claim_c2_fail`, `lemma_short_ends`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2609_06706

open Finset

public section

section BasicDefs

variable {V α : Type*}

/-- Extract the underlying directed path from `IsRainbowPath`. -/
theorem IsRainbowPath.isDirectedPath {G : Digraph V} {c : V → V → α} {P : List V}
    (h : IsRainbowPath G c P) : G.IsDirectedPath P :=
  (isRainbowPath_iff.mp h).1

/-- Extract distinctness of arc colors from `IsRainbowPath`. -/
theorem IsRainbowPath.colors_nodup {G : Digraph V} {c : V → V → α} {P : List V}
    (h : IsRainbowPath G c P) : (pathColors c P).Nodup :=
  (isRainbowPath_iff.mp h).2

/-- The suffix `P' - P` of `P'` starting at the last vertex of `P`. -/
def pathSuffix (P P' : List V) : List V :=
  P'.drop (P.length - 1)

/-- Definitional unfolding of `pathSuffix`. -/
lemma pathSuffix_def (P P' : List V) : pathSuffix P P' = P'.drop (P.length - 1) := by rfl

/-- The suffix of `P'` relative to a singleton prefix `[v₀]` is `P'` itself. -/
@[simp] theorem pathSuffix_singleton (v₀ : V) (P' : List V) :
    pathSuffix [v₀] P' = P' := by
  simp [pathSuffix_def]

/-- Every vertex of `pathSuffix P P'` belongs to `P'`. -/
theorem mem_of_mem_pathSuffix {P P' : List V} {x : V} (hx : x ∈ pathSuffix P P') :
    x ∈ P' :=
  List.mem_of_mem_drop hx

/-- Every vertex of `P'` belongs either to `P` or to `pathSuffix P P'` when `P <+: P'`. -/
theorem mem_or_mem_pathSuffix {P P' : List V} (hpre : P <+: P') {x : V} (hx : x ∈ P') :
    x ∈ P ∨ x ∈ pathSuffix P P' := by
  rcases hpre with ⟨t, rfl⟩
  rcases List.mem_append.mp hx with hxP | hxt
  · exact Or.inl hxP
  · right
    rw [pathSuffix_def, List.drop_append]
    simp only [Nat.sub_eq_zero_of_le (Nat.sub_le P.length 1), List.drop_zero]
    exact List.mem_append_right _ hxt

/-- The length of `pathSuffix P P'` is at most `P'.length`. -/
theorem length_pathSuffix_le (P P' : List V) : (pathSuffix P P').length ≤ P'.length := by
  rw [pathSuffix_def, List.length_drop]; exact Nat.sub_le _ _

/-- For `P` nonempty, `pathSuffix P P` is a singleton containing the last vertex of `P`. -/
theorem pathSuffix_self {P : List V} {w : V} (hlast : P.getLast? = some w) :
    pathSuffix P P = [w] := by
  have hne : P ≠ [] := fun h ↦ by simp [h] at hlast
  have hdrop : P = P.dropLast ++ [w] := by
    have h2 : P.getLast hne = w :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    rw [← h2]; exact (List.dropLast_append_getLast hne).symm
  rw [pathSuffix_def, ← List.length_dropLast]
  have hdrop' : P.drop P.dropLast.length = (P.dropLast ++ [w]).drop P.dropLast.length :=
    congrArg (List.drop P.dropLast.length) hdrop
  rw [hdrop', List.drop_left]

/-- A rainbow path `P` starting at `v₀` is **raw-terminal** if its endpoint sends at least
`ε₁ * d` arcs into `V(P)`, and no strict nonempty prefix of `P` has this property. -/
def IsRawTerminal (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) : Prop :=
  IsRainbowPath G c P ∧ P.head? = some v₀ ∧
    (∃ w : V, P.getLast? = some w ∧
      ε₁ * (d : ℝ) ≤ ((G.outNeighborSet w ∩ {x : V | x ∈ P}).ncard : ℝ)) ∧
    ∀ Q : List V, Q ≠ [] → Q <+: P → Q ≠ P →
      ∀ w : V, Q.getLast? = some w →
        ((G.outNeighborSet w ∩ {x : V | x ∈ Q}).ncard : ℝ) < ε₁ * (d : ℝ)

/-- Definitional unfolding of `IsRawTerminal`. -/
lemma isRawTerminal_def (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) :
    IsRawTerminal G c v₀ ε₁ d P =
      (IsRainbowPath G c P ∧ P.head? = some v₀ ∧
        (∃ w : V, P.getLast? = some w ∧
          ε₁ * (d : ℝ) ≤ ((G.outNeighborSet w ∩ {x : V | x ∈ P}).ncard : ℝ)) ∧
        ∀ Q : List V, Q ≠ [] → Q <+: P → Q ≠ P →
          ∀ w : V, Q.getLast? = some w →
            ((G.outNeighborSet w ∩ {x : V | x ∈ Q}).ncard : ℝ) < ε₁ * (d : ℝ)) := by rfl

/-- Characterization of `IsRawTerminal`. -/
@[simp] theorem isRawTerminal_iff {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} :
    IsRawTerminal G c v₀ ε₁ d P ↔
      IsRainbowPath G c P ∧ P.head? = some v₀ ∧
        (∃ w : V, P.getLast? = some w ∧
          ε₁ * (d : ℝ) ≤ ((G.outNeighborSet w ∩ {x : V | x ∈ P}).ncard : ℝ)) ∧
        ∀ Q : List V, Q ≠ [] → Q <+: P → Q ≠ P →
          ∀ w : V, Q.getLast? = some w →
            ((G.outNeighborSet w ∩ {x : V | x ∈ Q}).ncard : ℝ) < ε₁ * (d : ℝ) := by rfl

/-- A raw-terminal path `P` is **strong-terminal** if it has a parent (`2 ≤ P.length`) and
at least `ε₁ * d` children of its parent `P.dropLast` are raw-terminal. -/
def IsStrongTerminal [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) : Prop :=
  IsRawTerminal G c v₀ ε₁ d P ∧ 2 ≤ P.length ∧
    ε₁ * (d : ℝ) ≤
      (((by
        classical
        exact #(Finset.univ.filter fun u : V ↦
          IsRawTerminal G c v₀ ε₁ d (P.dropLast ++ [u])) : ℕ) : ℝ))

/-- Definitional unfolding of `IsStrongTerminal`. -/
lemma isStrongTerminal_def [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) :
    IsStrongTerminal G c v₀ ε₁ d P =
      (IsRawTerminal G c v₀ ε₁ d P ∧ 2 ≤ P.length ∧
        ε₁ * (d : ℝ) ≤
          (((by
            classical
            exact #(Finset.univ.filter fun u : V ↦
              IsRawTerminal G c v₀ ε₁ d (P.dropLast ++ [u])) : ℕ) : ℝ))) := by rfl

/-- Characterization of `IsStrongTerminal`. -/
@[simp] theorem isStrongTerminal_iff [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} :
    IsStrongTerminal G c v₀ ε₁ d P ↔
      IsRawTerminal G c v₀ ε₁ d P ∧ 2 ≤ P.length ∧
        ε₁ * (d : ℝ) ≤
          (({u : V | IsRawTerminal G c v₀ ε₁ d (P.dropLast ++ [u])}).ncard : ℝ) := by
  classical
  rw [isStrongTerminal_def]
  have hcard : #(Finset.univ.filter fun u : V ↦
      IsRawTerminal G c v₀ ε₁ d (P.dropLast ++ [u])) =
      ({u : V | IsRawTerminal G c v₀ ε₁ d (P.dropLast ++ [u])}).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext u; simp
  rw [Finset.filter_congr_decidable, hcard]

/-- A raw-terminal path is **weak-terminal** if it is not strong-terminal. -/
def IsWeakTerminal [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) : Prop :=
  IsRawTerminal G c v₀ ε₁ d P ∧ ¬ IsStrongTerminal G c v₀ ε₁ d P

/-- Definitional unfolding of `IsWeakTerminal`. -/
lemma isWeakTerminal_def [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) :
    IsWeakTerminal G c v₀ ε₁ d P =
      (IsRawTerminal G c v₀ ε₁ d P ∧ ¬ IsStrongTerminal G c v₀ ε₁ d P) := by rfl

/-- Characterization of `IsWeakTerminal`. -/
@[simp] theorem isWeakTerminal_iff [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} :
    IsWeakTerminal G c v₀ ε₁ d P ↔
      IsRawTerminal G c v₀ ε₁ d P ∧ ¬ IsStrongTerminal G c v₀ ε₁ d P := by rfl

/-- Extract raw-terminality from `IsWeakTerminal`. -/
theorem IsWeakTerminal.isRawTerminal [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} (h : IsWeakTerminal G c v₀ ε₁ d P) :
    IsRawTerminal G c v₀ ε₁ d P :=
  h.1

/-- Extract non-strong-terminality from `IsWeakTerminal`. -/
theorem IsWeakTerminal.not_isStrongTerminal [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} (h : IsWeakTerminal G c v₀ ε₁ d P) :
    ¬ IsStrongTerminal G c v₀ ε₁ d P :=
  h.2

/-- A **valid path** is a rainbow path starting at `v₀` that is not weak-terminal and does not
strictly extend any raw-terminal path. -/
def IsValidPath [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) : Prop :=
  IsRainbowPath G c P ∧ P.head? = some v₀ ∧
    ¬ IsWeakTerminal G c v₀ ε₁ d P ∧
    ∀ Q : List V, Q <+: P → Q ≠ P → ¬ IsRawTerminal G c v₀ ε₁ d Q

/-- Definitional unfolding of `IsValidPath`. -/
lemma isValidPath_def [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) :
    IsValidPath G c v₀ ε₁ d P =
      (IsRainbowPath G c P ∧ P.head? = some v₀ ∧
        ¬ IsWeakTerminal G c v₀ ε₁ d P ∧
        ∀ Q : List V, Q <+: P → Q ≠ P → ¬ IsRawTerminal G c v₀ ε₁ d Q) := by rfl

/-- Characterization of `IsValidPath`. -/
@[simp] theorem isValidPath_iff [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} :
    IsValidPath G c v₀ ε₁ d P ↔
      IsRainbowPath G c P ∧ P.head? = some v₀ ∧
        ¬ IsWeakTerminal G c v₀ ε₁ d P ∧
        ∀ Q : List V, Q <+: P → Q ≠ P → ¬ IsRawTerminal G c v₀ ε₁ d Q := by rfl

/-- Extract the rainbow-path property from `IsValidPath`. -/
theorem IsValidPath.isRainbowPath [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} (h : IsValidPath G c v₀ ε₁ d P) :
    IsRainbowPath G c P :=
  h.1

/-- Extract the starting-vertex property from `IsValidPath`. -/
theorem IsValidPath.head?_eq [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} (h : IsValidPath G c v₀ ε₁ d P) :
    P.head? = some v₀ :=
  h.2.1

/-- Extract non-weak-terminality from `IsValidPath`. -/
theorem IsValidPath.not_isWeakTerminal [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} (h : IsValidPath G c v₀ ε₁ d P) :
    ¬ IsWeakTerminal G c v₀ ε₁ d P :=
  h.2.2.1

/-- Extract absence of strict raw-terminal prefixes from `IsValidPath`. -/
theorem IsValidPath.not_isRawTerminal_of_prefix [Fintype V] {G : Digraph V} {c : V → V → α}
    {v₀ : V} {ε₁ : ℝ} {d : ℕ} {P : List V} (h : IsValidPath G c v₀ ε₁ d P) :
    ∀ Q : List V, Q <+: P → Q ≠ P → ¬ IsRawTerminal G c v₀ ε₁ d Q :=
  h.2.2.2

/-- A finite collection `C` of valid paths extending `P` is a **cover** of `P` if every
strong-terminal path extending `P` extends some path in `C`. -/
def IsPathCover [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) (C : Finset (List V)) : Prop :=
  (∀ Q ∈ C, IsValidPath G c v₀ ε₁ d Q ∧ P <+: Q) ∧
    (∀ T : List V, IsStrongTerminal G c v₀ ε₁ d T → P <+: T → ∃ Q ∈ C, Q <+: T)

/-- Definitional unfolding of `IsPathCover`. -/
lemma isPathCover_def [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d : ℕ) (P : List V) (C : Finset (List V)) :
    IsPathCover G c v₀ ε₁ d P C =
      ((∀ Q ∈ C, IsValidPath G c v₀ ε₁ d Q ∧ P <+: Q) ∧
        (∀ T : List V, IsStrongTerminal G c v₀ ε₁ d T → P <+: T → ∃ Q ∈ C, Q <+: T)) := by rfl

/-- Characterization of `IsPathCover`. -/
@[simp] theorem isPathCover_iff [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)} :
    IsPathCover G c v₀ ε₁ d P C ↔
      (∀ Q ∈ C, IsValidPath G c v₀ ε₁ d Q ∧ P <+: Q) ∧
        (∀ T : List V, IsStrongTerminal G c v₀ ε₁ d T → P <+: T → ∃ Q ∈ C, Q <+: T) := by rfl

/-- Every path in a cover `C` of `P` is a valid path extending `P`. -/
theorem IsPathCover.valid_and_prefix [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)}
    (h : IsPathCover G c v₀ ε₁ d P C) {Q : List V} (hQ : Q ∈ C) :
    IsValidPath G c v₀ ε₁ d Q ∧ P <+: Q :=
  h.1 Q hQ

/-- Every strong-terminal extension of `P` extends some path in `C`. -/
theorem IsPathCover.exists_prefix [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)}
    (h : IsPathCover G c v₀ ε₁ d P C) {T : List V}
    (hT : IsStrongTerminal G c v₀ ε₁ d T) (hPT : P <+: T) :
    ∃ Q ∈ C, Q <+: T :=
  h.2 T hT hPT

end BasicDefs

section PathProperties

variable {V α : Type*}

/-- The set of all duplicate-free lists over a finite type is finite. -/
theorem finite_nodup_lists [Finite V] : {L : List V | L.Nodup}.Finite := by
  have : Fintype V := Fintype.ofFinite V
  have hsub : {L : List V | L.Nodup} ⊆
      ⋃ k : Fin (Fintype.card V + 1), Set.range (List.ofFn : (Fin k.1 → V) → List V) := by
    intro L hL
    have hlen : L.length < Fintype.card V + 1 := Nat.lt_succ_of_le (List.Nodup.length_le_card hL)
    exact Set.mem_iUnion.mpr ⟨⟨L.length, hlen⟩, ⟨fun i ↦ L[i.1]'i.isLt, by simp⟩⟩
  exact (Set.finite_iUnion fun _ ↦ Set.finite_range _).subset hsub

/-- A list has `head? = some v₀` iff `[v₀]` is a prefix of it. -/
theorem singleton_prefix_iff_head? {v₀ : V} {P : List V} :
    [v₀] <+: P ↔ P.head? = some v₀ := by
  cases P with
  | nil => simp
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨s, hs⟩; simpa using (congrArg List.head? hs).symm
    · rintro rfl; exact ⟨t, rfl⟩

/-- Any nonempty prefix `Q` of `P` has the same `head?` as `P`. -/
theorem head?_of_prefix {Q P : List V} (hne : Q ≠ []) (hpre : Q <+: P) :
    Q.head? = P.head? := by
  rcases hpre with ⟨t, rfl⟩
  cases Q with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- Two prefixes of the same list are comparable under the prefix order. -/
theorem prefix_or_prefix_of_prefix {Q₁ Q₂ P : List V} (h₁ : Q₁ <+: P) (h₂ : Q₂ <+: P) :
    Q₁ <+: Q₂ ∨ Q₂ <+: Q₁ := by
  rcases h₁ with ⟨t₁, rfl⟩
  rcases h₂ with ⟨t₂, h₂⟩
  by_cases hlen : Q₁.length ≤ Q₂.length
  · left
    have h1 : (Q₁ ++ t₁).take Q₁.length = Q₁ := by simp
    rw [← h₂, List.take_append_of_le_length hlen] at h1
    rw [← h1]; exact List.take_prefix _ _
  · right
    have h1 : (Q₂ ++ t₂).take Q₂.length = Q₂ := by simp
    rw [h₂, List.take_append_of_le_length (le_of_not_ge hlen)] at h1
    rw [← h1]; exact List.take_prefix _ _

/-- A strict prefix `Q` of `P` is a prefix of `P.dropLast`. -/
theorem prefix_dropLast_of_strict_prefix {Q P : List V} (hpre : Q <+: P) (hne : Q ≠ P) :
    Q <+: P.dropLast := by
  rcases hpre with ⟨t, rfl⟩
  cases t with
  | nil => exact absurd (by simp) hne
  | cons a s =>
    rw [List.dropLast_append_of_ne_nil (by simp)]
    exact List.prefix_append Q (a :: s).dropLast

/-- In a loopless digraph with `0 < ε₁ * d`, the singleton `[v₀]` is not raw-terminal. -/
theorem not_isRawTerminal_singleton {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} (hloop : G.IsLoopless) (hpos : 0 < ε₁ * (d : ℝ)) :
    ¬ IsRawTerminal G c v₀ ε₁ d [v₀] := by
  intro h
  rcases h.2.2.1 with ⟨w, hw, hcard⟩
  simp only [List.getLast?_singleton, Option.some.injEq] at hw
  rw [← hw] at hcard
  have hempty : G.outNeighborSet v₀ ∩ {x : V | x ∈ ([v₀] : List V)} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_ofPred_eq,
      List.mem_singleton, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hadj rfl
    exact hloop.not_adj_self x hadj
  rw [hempty, Set.ncard_empty, Nat.cast_zero] at hcard
  linarith

/-- The singleton `[v₀]` is a valid path whenever `G` is loopless and `0 < ε₁ * d`. -/
theorem isValidPath_singleton [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} (hloop : G.IsLoopless) (hpos : 0 < ε₁ * (d : ℝ)) :
    IsValidPath G c v₀ ε₁ d [v₀] := by
  refine ⟨isRainbowPath_singleton G c v₀, rfl,
    fun hw ↦ not_isRawTerminal_singleton hloop hpos hw.1, ?_⟩
  intro Q hpre hne hraw
  cases Q with
  | nil => exact hraw.1.isDirectedPath.ne_nil rfl
  | cons a t =>
    have hlen : (a :: t).length ≤ 1 := hpre.length_le
    cases t with
    | nil =>
      have ha : a = v₀ := by simpa using hraw.2.1
      subst ha; exact hne rfl
    | cons _ _ => simp at hlen

/-- Every strong-terminal path is a valid path. -/
theorem IsStrongTerminal.isValidPath [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} (hP : IsStrongTerminal G c v₀ ε₁ d P) :
    IsValidPath G c v₀ ε₁ d P := by
  refine ⟨hP.1.1, hP.1.2.1, fun hw ↦ hw.2 hP, ?_⟩
  intro Q hpre hne hQ
  rcases hQ.2.2.1 with ⟨w, hw, hcard⟩
  linarith [hP.1.2.2.2 Q hQ.1.isDirectedPath.ne_nil hpre hne w hw]

/-- Any nonempty prefix of a valid path is a valid path. -/
theorem IsValidPath.prefix [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P Q : List V} (hP : IsValidPath G c v₀ ε₁ d P)
    (hQne : Q ≠ []) (hpre : Q <+: P) : IsValidPath G c v₀ ε₁ d Q := by
  by_cases hEq : Q = P
  · rwa [hEq]
  · have hQnotraw : ¬ IsRawTerminal G c v₀ ε₁ d Q := hP.2.2.2 Q hpre hEq
    have htake : P.take Q.length = Q := by rcases hpre with ⟨t, rfl⟩; simp
    have hrain : IsRainbowPath G c Q := by
      rw [← htake]
      exact hP.1.take (Nat.succ_le_of_lt (List.length_pos_iff.mpr hQne))
    refine ⟨hrain, (head?_of_prefix hQne hpre).trans hP.2.1, fun hw ↦ hQnotraw hw.1, ?_⟩
    intro R hRpre hRne
    have hRneP : R ≠ P := fun hRP ↦ hEq (List.IsPrefix.eq_of_length hpre
      (le_antisymm hpre.length_le (by rw [← hRP]; exact hRpre.length_le)))
    exact hP.2.2.2 R (hRpre.trans hpre) hRneP

/-- A non-raw-terminal valid path `P` has endpoint `w` with fewer than `ε₁ * d` out-neighbors
inside `V(P)`. -/
theorem IsValidPath.outNeighbor_inter_lt [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} {P : List V} (hP : IsValidPath G c v₀ ε₁ d P)
    (hnotraw : ¬ IsRawTerminal G c v₀ ε₁ d P) {w : V} (hw : P.getLast? = some w) :
    ((G.outNeighborSet w ∩ {x : V | x ∈ P}).ncard : ℝ) < ε₁ * (d : ℝ) := by
  by_contra hge
  push Not at hge
  apply hnotraw
  refine ⟨hP.1, hP.2.1, ⟨w, hw, hge⟩, ?_⟩
  intro Q hQne hpre hne u hu
  have hQvalid : IsValidPath G c v₀ ε₁ d Q := hP.prefix hQne hpre
  by_contra hQge
  push Not at hQge
  classical
  have hex : ∃ n : ℕ, ∃ R : List V, R.length = n ∧ R ≠ [] ∧ R <+: Q ∧
      ∃ z : V, R.getLast? = some z ∧
        ε₁ * (d : ℝ) ≤ ((G.outNeighborSet z ∩ {x : V | x ∈ R}).ncard : ℝ) :=
    ⟨Q.length, Q, rfl, hQne, List.prefix_refl Q, u, hu, hQge⟩
  obtain ⟨R, hRlen, hRne, hRpre, z, hz, hRcard⟩ := Nat.find_spec hex
  have hRraw : IsRawTerminal G c v₀ ε₁ d R := by
    have hRvalid : IsValidPath G c v₀ ε₁ d R := hQvalid.prefix hRne hRpre
    refine ⟨hRvalid.1, hRvalid.2.1, ⟨z, hz, hRcard⟩, ?_⟩
    intro R' hR'ne hR'pre hR'neR z' hz'
    by_contra hR'ge
    push Not at hR'ge
    have hlt : R'.length < Nat.find hex := by
      rw [← hRlen]
      exact lt_of_le_of_ne hR'pre.length_le fun heq ↦
        hR'neR (List.IsPrefix.eq_of_length hR'pre heq)
    exact Nat.find_min hex hlt ⟨R', rfl, hR'ne, hR'pre.trans hRpre, z', hz', hR'ge⟩
  have hRneP : R ≠ P := fun hRP ↦ hne (List.IsPrefix.eq_of_length hpre
    (le_antisymm hpre.length_le (by rw [← hRP]; exact hRpre.length_le)))
  exact hP.2.2.2 R (hRpre.trans hpre) hRneP hRraw

/-- A non-raw-terminal valid path `P` has strictly more than `d - pathLength P - 2 * ε₁ * d`
valid children `P ++ [u]` (when `0 < ε₁ * d`). -/
theorem valid_children_card_gt [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ : ℝ} {d : ℕ} (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hpos : 0 < ε₁ * (d : ℝ)) {P : List V} (hP : IsValidPath G c v₀ ε₁ d P)
    (hnotraw : ¬ IsRawTerminal G c v₀ ε₁ d P) :
    (d : ℝ) - (pathLength P : ℝ) - 2 * ε₁ * (d : ℝ) <
      (({u : V | IsValidPath G c v₀ ε₁ d (P ++ [u])}).ncard : ℝ) := by
  classical
  have hPne : P ≠ [] := hP.1.isDirectedPath.ne_nil
  obtain ⟨w, hw⟩ : ∃ w, P.getLast? = some w :=
    ⟨P.getLast hPne, List.getLast?_eq_some_getLast hPne⟩
  set Nout : Finset V := Finset.univ.filter fun u ↦ G.Adj w u
  set BadCol : Finset V := Nout.filter fun u ↦ c w u ∈ pathColors c P
  set BadVert : Finset V := Nout.filter fun u ↦ u ∈ P
  set BadWeak : Finset V := Nout.filter fun u ↦ IsWeakTerminal G c v₀ ε₁ d (P ++ [u])
  set Good : Finset V := Finset.univ.filter fun u ↦ IsValidPath G c v₀ ε₁ d (P ++ [u])
  have hNout_card : #Nout = d := by
    have h1 := hreg.outDegree_eq w
    rw [Digraph.outDegree_eq_ncard] at h1
    rw [← Set.ncard_coe_finset, ← h1]
    congr 1; ext u; simp [Nout, Digraph.mem_outNeighborSet_iff]
  have hBadCol : #BadCol ≤ pathLength P := by
    have himg : #(BadCol.image (c w)) = #BadCol :=
      Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ h ↦ by
        simp only [BadCol, Nout, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at hu₁ hu₂
        exact hc.out_inj hu₁.1 hu₂.1 h
    rw [← himg]
    have hsub : BadCol.image (c w) ⊆ (pathColors c P).toFinset := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
    exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (by simp))
  have hBadVert : (#BadVert : ℝ) < ε₁ * (d : ℝ) := by
    have heq : (BadVert : Set V) = G.outNeighborSet w ∩ {x : V | x ∈ P} := by
      ext u; simp [BadVert, Nout, Digraph.mem_outNeighborSet_iff]
    rw [← Set.ncard_coe_finset, heq]
    exact hP.outNeighbor_inter_lt hnotraw hw
  have hBadWeak : (#BadWeak : ℝ) < ε₁ * (d : ℝ) := by
    by_cases hempty : BadWeak = ∅
    · rw [hempty, Finset.card_empty, Nat.cast_zero]; exact hpos
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      simp only [BadWeak, Nout, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
      have hlen2 : 2 ≤ (P ++ [u₀]).length := by
        have := hP.1.isDirectedPath.length_pos; simp; omega
      have hlt : (({u : V | IsRawTerminal G c v₀ ε₁ d (P ++ [u])}).ncard : ℝ) < ε₁ * (d : ℝ) := by
        by_contra hge; push Not at hge
        exact hu₀.2.2 (isStrongTerminal_iff.mpr ⟨hu₀.2.1, hlen2, by simpa using hge⟩)
      have hsub : (BadWeak : Set V) ⊆ {u : V | IsRawTerminal G c v₀ ε₁ d (P ++ [u])} :=
        fun u hu ↦ (Finset.mem_filter.mp hu).2.1
      have hle : (#BadWeak : ℝ) ≤ (({u : V | IsRawTerminal G c v₀ ε₁ d (P ++ [u])}).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]
        exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      linarith
  have hsub : Nout \ (BadCol ∪ BadVert ∪ BadWeak) ⊆ Good := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_union, BadCol, BadVert, BadWeak, Finset.mem_filter,
      not_or, not_and] at hu
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hP.1.append_singleton hw (Finset.mem_filter.mp hu.1).2 (hu.2.1.2 hu.1) (hu.2.1.1 hu.1),
      ?_, hu.2.2 hu.1, ?_⟩
    · rw [← head?_of_prefix hPne (List.prefix_append P [u]), hP.2.1]
    · intro Q hpre hne
      have hQpreP : Q <+: P := by simpa using prefix_dropLast_of_strict_prefix hpre hne
      by_cases hQP : Q = P
      · rwa [hQP]
      · exact hP.2.2.2 Q hQpreP hQP
  have hcard_ge : #Nout ≤ #Good + #BadCol + #BadVert + #BadWeak := by
    have h1 := Finset.le_card_sdiff (BadCol ∪ BadVert ∪ BadWeak) Nout
    have h2 := Finset.card_le_card hsub
    have h3 : #(BadCol ∪ BadVert ∪ BadWeak) ≤ #BadCol + #BadVert + #BadWeak :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  have hGood_eq : ({u : V | IsValidPath G c v₀ ε₁ d (P ++ [u])}).ncard = #Good := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [Good]
  rw [hGood_eq]
  have hR : (d : ℝ) ≤ (#Good : ℝ) + (#BadCol : ℝ) + (#BadVert : ℝ) + (#BadWeak : ℝ) := by
    rw [← hNout_card]; exact_mod_cast hcard_ge
  have hBadColR : (#BadCol : ℝ) ≤ (pathLength P : ℝ) := Nat.cast_le.mpr hBadCol
  linarith

/-- If `G` has no rainbow path of length `≥ (1 - ε) d` and `2 * ε₁ ≤ ε`, then every valid
path extends to a strong-terminal path. -/
theorem exists_strongTerminal_extension [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε ε₁ : ℝ} {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hc : IsProperArcColoring G c) (hε : 0 < ε) (hε₁ : 0 < ε₁) (h2ε₁ : 2 * ε₁ ≤ ε)
    (hd : 0 < d)
    (hno : ∀ P : List V, IsRainbowPath G c P → (pathLength P : ℝ) < (1 - ε) * (d : ℝ))
    {P : List V} (hP : IsValidPath G c v₀ ε₁ d P) :
    ∃ T : List V, IsStrongTerminal G c v₀ ε₁ d T ∧ P <+: T := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpos : 0 < ε₁ * (d : ℝ) := mul_pos hε₁ hd_pos
  suffices h : ∀ k : ℕ, ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q →
      d - pathLength Q ≤ k → ∃ T : List V, IsStrongTerminal G c v₀ ε₁ d T ∧ Q <+: T from
    h (d - pathLength P) P hP le_rfl
  intro k
  induction k with
  | zero =>
    intro Q hQ hle
    have hlt : (pathLength Q : ℝ) < (d : ℝ) := by nlinarith [hno Q hQ.1]
    have hnat : pathLength Q < d := Nat.cast_lt.mp hlt
    omega
  | succ k ih =>
    intro Q hQ hle
    by_cases hraw : IsRawTerminal G c v₀ ε₁ d Q
    · exact ⟨Q, by_contra fun hns ↦ hQ.2.2.1 ⟨hraw, hns⟩, List.prefix_refl Q⟩
    · have hlt := hno Q hQ.1
      have hchild := valid_children_card_gt hreg hc hpos hQ hraw
      have hgt0 : (0 : ℝ) < (({u : V | IsValidPath G c v₀ ε₁ d (Q ++ [u])}).ncard : ℝ) := by
        have : (0 : ℝ) ≤ (ε - 2 * ε₁) * (d : ℝ) := mul_nonneg (by linarith) (le_of_lt hd_pos)
        linarith
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt (Nat.cast_pos.mp hgt0))
      have hlen : pathLength (Q ++ [u]) = pathLength Q + 1 :=
        pathLength_concat hQ.1.isDirectedPath.ne_nil u
      have hlt2 : pathLength Q < d :=
        Nat.cast_lt.mp (show (pathLength Q : ℝ) < (d : ℝ) by nlinarith)
      obtain ⟨T, hT, hpre⟩ := ih (Q ++ [u]) hu (by omega)
      exact ⟨T, hT, (List.prefix_append Q [u]).trans hpre⟩

end PathProperties

section ShortEndsConstants

/-- Constant `K = 8 / ε₁` in the short-ends cover lemma. -/
noncomputable def shortEndsK (ε₁ : ℝ) : ℝ := 8 / ε₁

/-- Definitional unfolding of `shortEndsK`. -/
lemma shortEndsK_def (ε₁ : ℝ) : shortEndsK ε₁ = 8 / ε₁ := by rfl

/-- `shortEndsK ε₁` is positive for `ε₁ > 0`. -/
theorem shortEndsK_pos {ε₁ : ℝ} (hε₁ : 0 < ε₁) : 0 < shortEndsK ε₁ := by
  rw [shortEndsK_def]; positivity

/-- Constant `ε₂ = ε₁ ^ 2 / 16` in the short-ends cover lemma. -/
noncomputable def shortEndsEps2 (ε₁ : ℝ) : ℝ := ε₁ ^ 2 / 16

/-- Definitional unfolding of `shortEndsEps2`. -/
lemma shortEndsEps2_def (ε₁ : ℝ) : shortEndsEps2 ε₁ = ε₁ ^ 2 / 16 := by rfl

/-- `shortEndsEps2 ε₁` is positive for `ε₁ > 0`. -/
theorem shortEndsEps2_pos {ε₁ : ℝ} (hε₁ : 0 < ε₁) : 0 < shortEndsEps2 ε₁ := by
  rw [shortEndsEps2_def]; positivity

/-- Maximum number of cover-refinement iterations `⌊2 / ε₁⌋ + 1`. -/
noncomputable def shortEndsMaxStep (ε₁ : ℝ) : ℕ := Nat.floor (2 / ε₁) + 1

/-- Definitional unfolding of `shortEndsMaxStep`. -/
lemma shortEndsMaxStep_def (ε₁ : ℝ) : shortEndsMaxStep ε₁ = Nat.floor (2 / ε₁) + 1 := by rfl

/-- Constant `ε₃ = ε₁ / 2 ^ (⌊2 / ε₁⌋ + 1)` in the short-ends cover lemma. -/
noncomputable def shortEndsEps3 (ε₁ : ℝ) : ℝ := ε₁ / (2 : ℝ) ^ (shortEndsMaxStep ε₁)

/-- Definitional unfolding of `shortEndsEps3`. -/
lemma shortEndsEps3_def (ε₁ : ℝ) :
    shortEndsEps3 ε₁ = ε₁ / (2 : ℝ) ^ (shortEndsMaxStep ε₁) := by rfl

/-- `shortEndsEps3 ε₁` is positive for `ε₁ > 0`. -/
theorem shortEndsEps3_pos {ε₁ : ℝ} (hε₁ : 0 < ε₁) : 0 < shortEndsEps3 ε₁ := by
  rw [shortEndsEps3_def]; positivity

/-- Minimum degree threshold `⌈8 / ε₁⌉ + 1` in the short-ends cover lemma. -/
noncomputable def shortEndsD0 (ε₁ : ℝ) : ℕ := Nat.ceil (8 / ε₁) + 1

/-- Definitional unfolding of `shortEndsD0`. -/
lemma shortEndsD0_def (ε₁ : ℝ) : shortEndsD0 ε₁ = Nat.ceil (8 / ε₁) + 1 := by rfl

/-- Constant `K₂ = 2 * K / (ε₂ * ε₃)` in the heavy intersector lemma. -/
noncomputable def heavyK2 (K ε₂ ε₃ : ℝ) : ℝ := 2 * K / (ε₂ * ε₃)

/-- Definitional unfolding of `heavyK2`. -/
lemma heavyK2_def (K ε₂ ε₃ : ℝ) : heavyK2 K ε₂ ε₃ = 2 * K / (ε₂ * ε₃) := by rfl

/-- `heavyK2` is positive for positive parameters. -/
theorem heavyK2_pos {K ε₂ ε₃ : ℝ} (hK : 0 < K) (h2 : 0 < ε₂) (h3 : 0 < ε₃) :
    0 < heavyK2 K ε₂ ε₃ := by
  rw [heavyK2_def]; positivity

/-- Constant `ε₄ = ε₂ * ε₃ / 2` in the heavy intersector lemma. -/
noncomputable def heavyEps4 (ε₂ ε₃ : ℝ) : ℝ := ε₂ * ε₃ / 2

/-- Definitional unfolding of `heavyEps4`. -/
lemma heavyEps4_def (ε₂ ε₃ : ℝ) : heavyEps4 ε₂ ε₃ = ε₂ * ε₃ / 2 := by rfl

/-- `heavyEps4` is positive for positive parameters. -/
theorem heavyEps4_pos {ε₂ ε₃ : ℝ} (h2 : 0 < ε₂) (h3 : 0 < ε₃) : 0 < heavyEps4 ε₂ ε₃ := by
  rw [heavyEps4_def]; positivity

end ShortEndsConstants

section ShortEndsLemma

variable {V α : Type*}

/-- The three properties **D1**, **D2**, **D3** of a short-ends cover triple `(P, C, U)`. -/
def IsShortEndsTriple [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ K ε₂ ε₃ : ℝ) (d : ℕ) (P : List V) (C : Finset (List V))
    (U : List V → Finset V) : Prop :=
  IsValidPath G c v₀ ε₁ d P ∧
    IsPathCover G c v₀ ε₁ d P C ∧
    (({u : V | ∃ P' ∈ C, u ∈ U P'}).ncard : ℝ) ≤ K * (d : ℝ) ∧
    (∀ P' ∈ C, ε₃ * (d : ℝ) ≤ (#(U P') : ℝ)) ∧
    (∀ P' ∈ C, ∀ u ∈ U P',
      ε₂ * (d : ℝ) ≤ ((G.outNeighborSet u ∩ {x : V | x ∈ pathSuffix P P'}).ncard : ℝ))

/-- Definitional unfolding of `IsShortEndsTriple`. -/
lemma isShortEndsTriple_def [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ K ε₂ ε₃ : ℝ) (d : ℕ) (P : List V) (C : Finset (List V))
    (U : List V → Finset V) :
    IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U =
      (IsValidPath G c v₀ ε₁ d P ∧
        IsPathCover G c v₀ ε₁ d P C ∧
        (({u : V | ∃ P' ∈ C, u ∈ U P'}).ncard : ℝ) ≤ K * (d : ℝ) ∧
        (∀ P' ∈ C, ε₃ * (d : ℝ) ≤ (#(U P') : ℝ)) ∧
        (∀ P' ∈ C, ∀ u ∈ U P',
          ε₂ * (d : ℝ) ≤
            ((G.outNeighborSet u ∩ {x : V | x ∈ pathSuffix P P'}).ncard : ℝ))) := by rfl

/-- Characterization of `IsShortEndsTriple`. -/
@[simp] theorem isShortEndsTriple_iff [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)}
    {U : List V → Finset V} :
    IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U ↔
      IsValidPath G c v₀ ε₁ d P ∧
        IsPathCover G c v₀ ε₁ d P C ∧
        (({u : V | ∃ P' ∈ C, u ∈ U P'}).ncard : ℝ) ≤ K * (d : ℝ) ∧
        (∀ P' ∈ C, ε₃ * (d : ℝ) ≤ (#(U P') : ℝ)) ∧
        (∀ P' ∈ C, ∀ u ∈ U P',
          ε₂ * (d : ℝ) ≤
            ((G.outNeighborSet u ∩ {x : V | x ∈ pathSuffix P P'}).ncard : ℝ)) := by rfl

/-- Extract validity of `P` from `IsShortEndsTriple`. -/
theorem IsShortEndsTriple.isValidPath [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)} {U : List V → Finset V}
    (h : IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U) :
    IsValidPath G c v₀ ε₁ d P :=
  h.1

/-- Extract the cover property from `IsShortEndsTriple`. -/
theorem IsShortEndsTriple.isPathCover [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)} {U : List V → Finset V}
    (h : IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U) :
    IsPathCover G c v₀ ε₁ d P C :=
  h.2.1

/-- Extract property **D1** from `IsShortEndsTriple`. -/
theorem IsShortEndsTriple.d1 [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)} {U : List V → Finset V}
    (h : IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U) :
    (({u : V | ∃ P' ∈ C, u ∈ U P'}).ncard : ℝ) ≤ K * (d : ℝ) :=
  h.2.2.1

/-- Extract property **D2** from `IsShortEndsTriple`. -/
theorem IsShortEndsTriple.d2 [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)} {U : List V → Finset V}
    (h : IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U) :
    ∀ P' ∈ C, ε₃ * (d : ℝ) ≤ (#(U P') : ℝ) :=
  h.2.2.2.1

/-- Extract property **D3** from `IsShortEndsTriple`. -/
theorem IsShortEndsTriple.d3 [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ K ε₂ ε₃ : ℝ} {d : ℕ} {P : List V} {C : Finset (List V)} {U : List V → Finset V}
    (h : IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U) :
    ∀ P' ∈ C, ∀ u ∈ U P',
      ε₂ * (d : ℝ) ≤ ((G.outNeighborSet u ∩ {x : V | x ∈ pathSuffix P P'}).ncard : ℝ) :=
  h.2.2.2.2

/-- If condition **C2** fails at step `i` for a non-heavy path `P` whose parent is heavy,
restricting `S_{i-1}` to extensions of `P` and keeping `i`-good vertices yields a triple
satisfying **D1**, **D2**, and **D3**. -/
theorem claim_c2_fail [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ K ε₂ ε₃ : ℝ} {d i : ℕ} {S : Finset (List V)} {Vf : List V → Finset V}
    {P : List V} (hi1 : 1 ≤ i)
    (hcov : IsPathCover G c v₀ ε₁ d [v₀] S)
    (hanti : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ <+: P₂ → P₁ = P₂)
    (hC2 : ∀ P' ∈ S, ε₁ * (d : ℝ) / (2 : ℝ) ^ (i - 1) ≤ (#(Vf P') : ℝ))
    (hC3 : ∀ P' ∈ S, ∀ u ∈ Vf P',
      ε₁ * (d : ℝ) - ((i - 1 : ℕ) : ℝ) * ε₂ * (d : ℝ) ≤
        ((G.outNeighborSet u ∩ {x : V | x ∈ P'}).ncard : ℝ))
    (hSmall : ∀ P' ∈ S, (#(Vf P') : ℝ) < K * (d : ℝ))
    (hPvalid : IsValidPath G c v₀ ε₁ d P)
    (hPnotheavy : (({u : V | ∃ P' ∈ S, P <+: P' ∧ u ∈ Vf P'}).ncard : ℝ) < K * (d : ℝ))
    (hParHeavy : K * (d : ℝ) ≤
      (({u : V | ∃ P' ∈ S, P.dropLast <+: P' ∧ u ∈ Vf P'}).ncard : ℝ))
    (hBadSmall : (({u : V | (∃ P' ∈ S, P <+: P' ∧ u ∈ Vf P') ∧
      ε₁ * (d : ℝ) - (i : ℝ) * ε₂ * (d : ℝ) ≤
        ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)}).ncard : ℝ) <
      ε₁ * (d : ℝ) / (2 : ℝ) ^ i)
    (hε₃ : ε₃ * (d : ℝ) ≤ ε₁ * (d : ℝ) / (2 : ℝ) ^ i) :
    ∃ (C : Finset (List V)) (U : List V → Finset V),
      IsShortEndsTriple G c v₀ ε₁ K ε₂ ε₃ d P C U := by
  classical
  set C : Finset (List V) := S.filter fun P' ↦ P <+: P'
  set U : List V → Finset V := fun P' ↦
    (Vf P').filter fun u ↦
      ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ) <
        ε₁ * (d : ℝ) - (i : ℝ) * ε₂ * (d : ℝ)
  refine ⟨C, U, hPvalid, ?_, ?_, ?_, ?_⟩
  · -- IsPathCover P C
    refine ⟨fun Q hQ ↦ ⟨(hcov.1 Q (Finset.mem_filter.mp hQ).1).1, (Finset.mem_filter.mp hQ).2⟩,
      fun T hT hPT ↦ ?_⟩
    obtain ⟨P', hP'S, hP'T⟩ := hcov.2 T hT (singleton_prefix_iff_head?.mpr hT.1.2.1)
    rcases prefix_or_prefix_of_prefix hPT hP'T with hPP' | hP'P
    · exact ⟨P', Finset.mem_filter.mpr ⟨hP'S, hPP'⟩, hP'T⟩
    · by_cases heq : P' = P
      · subst heq; exact ⟨P', Finset.mem_filter.mpr ⟨hP'S, List.prefix_refl P'⟩, hP'T⟩
      · exfalso
        have hP'par := prefix_dropLast_of_strict_prefix hP'P heq
        have hsub : {u : V | ∃ Q ∈ S, P.dropLast <+: Q ∧ u ∈ Vf Q} ⊆ (Vf P' : Set V) := by
          rintro u ⟨Q, hQS, hparQ, hu⟩
          rwa [hanti P' hP'S Q hQS (hP'par.trans hparQ)]
        have hle : (({u : V | ∃ Q ∈ S, P.dropLast <+: Q ∧ u ∈ Vf Q}).ncard : ℝ) ≤
            (#(Vf P') : ℝ) := by
          rw [← Set.ncard_coe_finset]
          exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
        linarith [hSmall P' hP'S]
  · -- D1
    have hsub : {u : V | ∃ P' ∈ C, u ∈ U P'} ⊆ {u : V | ∃ P' ∈ S, P <+: P' ∧ u ∈ Vf P'} := by
      rintro u ⟨P', hP'C, huU⟩
      exact ⟨P', (Finset.mem_filter.mp hP'C).1, (Finset.mem_filter.mp hP'C).2,
        (Finset.mem_filter.mp huU).1⟩
    have hle : (({u : V | ∃ P' ∈ C, u ∈ U P'}).ncard : ℝ) ≤
        (({u : V | ∃ P' ∈ S, P <+: P' ∧ u ∈ Vf P'}).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
    linarith
  · -- D2
    intro P' hP'C
    simp only [C, Finset.mem_filter] at hP'C
    set Bad := (Vf P').filter fun u ↦
      ε₁ * (d : ℝ) - (i : ℝ) * ε₂ * (d : ℝ) ≤
        ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)
    have hpart : #(Vf P') = #(U P') + #Bad := by
      have hdisj : Disjoint (U P') Bad := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hunion : Vf P' = U P' ∪ Bad := by
        ext u; simp only [U, Bad, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        by_cases h : ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ) <
            ε₁ * (d : ℝ) - (i : ℝ) * ε₂ * (d : ℝ)
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, not_lt.mp h⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hBad_sub : (Bad : Set V) ⊆ {u : V | (∃ Q ∈ S, P <+: Q ∧ u ∈ Vf Q) ∧
        ε₁ * (d : ℝ) - (i : ℝ) * ε₂ * (d : ℝ) ≤
          ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)} := fun u hu ↦
      ⟨⟨P', hP'C.1, hP'C.2, (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩
    have hBad_lt : (#Bad : ℝ) < ε₁ * (d : ℝ) / (2 : ℝ) ^ i := by
      have hle : (#Bad : ℝ) ≤ (({u : V | (∃ Q ∈ S, P <+: Q ∧ u ∈ Vf Q) ∧
          ε₁ * (d : ℝ) - (i : ℝ) * ε₂ * (d : ℝ) ≤
            ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)}).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]
        exact Nat.cast_le.mpr (Set.ncard_le_ncard hBad_sub (Set.toFinite _))
      linarith
    have hpow : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
    have hhalf : ε₁ * (d : ℝ) / (2 : ℝ) ^ (i - 1) - ε₁ * (d : ℝ) / (2 : ℝ) ^ i =
        ε₁ * (d : ℝ) / (2 : ℝ) ^ i := by
      rw [hpow]; have : (2 : ℝ) ^ (i - 1) ≠ 0 := by positivity
      field_simp; ring
    have hpartR : (#(Vf P') : ℝ) = (#(U P') : ℝ) + (#Bad : ℝ) := by exact_mod_cast hpart
    linarith [hC2 P' hP'C.1]
  · -- D3
    intro P' hP'C u huU
    simp only [C, Finset.mem_filter] at hP'C
    simp only [U, Finset.mem_filter] at huU
    have hsub : G.outNeighborSet u ∩ {x : V | x ∈ P'} ⊆
        (G.outNeighborSet u ∩ {x : V | x ∈ P}) ∪
          (G.outNeighborSet u ∩ {x : V | x ∈ pathSuffix P P'}) := fun x hx ↦
      (mem_or_mem_pathSuffix hP'C.2 hx.2).elim (fun h ↦ Or.inl ⟨hx.1, h⟩) (fun h ↦ Or.inr ⟨hx.1, h⟩)
    have hcardR : ((G.outNeighborSet u ∩ {x : V | x ∈ P'}).ncard : ℝ) ≤
        ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ) +
          ((G.outNeighborSet u ∩ {x : V | x ∈ pathSuffix P P'}).ncard : ℝ) := by
      exact_mod_cast le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (Set.ncard_union_le _ _)
    have hi_cast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
    have hstep : (i : ℝ) * ε₂ * (d : ℝ) =
        ((i - 1 : ℕ) : ℝ) * ε₂ * (d : ℝ) + ε₂ * (d : ℝ) := by
      rw [← hi_cast]; ring
    linarith [hC3 P' hP'C.1 u huU.1, huU.2]

/-- State maintained across the cover-refinement iterations in `lemma_short_ends`. -/
private structure CoverState [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ : ℝ) (d i : ℕ) where
  S : Finset (List V)
  Vf : List V → Finset V
  cover : IsPathCover G c v₀ ε₁ d [v₀] S
  anti : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ <+: P₂ → P₁ = P₂
  c1 : ∀ P ∈ S, (pathLength P : ℝ) ≤ (d : ℝ) - (i : ℝ) * ε₁ * (d : ℝ) / 2
  c2 : ∀ P ∈ S, ε₁ * (d : ℝ) / (2 : ℝ) ^ i ≤ (#(Vf P) : ℝ)
  c3 : ∀ P ∈ S, ∀ u ∈ Vf P,
    ε₁ * (d : ℝ) - (i : ℝ) * shortEndsEps2 ε₁ * (d : ℝ) ≤
      ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)
  small : ∀ P ∈ S, (#(Vf P) : ℝ) < shortEndsK ε₁ * (d : ℝ)

/-- Initial cover state `(S₀, V₀)` constructed from minimal parents of strong-terminal paths. -/
private lemma init_coverState [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε ε₁ : ℝ} {d : ℕ} (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d)
    (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1) (hd : 0 < d)
    (hno : ∀ P : List V, IsRainbowPath G c P → (pathLength P : ℝ) < (1 - ε) * (d : ℝ)) :
    Nonempty (CoverState G c v₀ ε₁ d 0) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hfin_parents : {P : List V | ∃ T : List V, IsStrongTerminal G c v₀ ε₁ d T ∧
      P = T.dropLast}.Finite := finite_nodup_lists.subset fun P ⟨T, hT, hEq⟩ ↦
    hEq ▸ hT.1.1.isDirectedPath.nodup.sublist (List.dropLast_sublist T)
  set S' : Finset (List V) := hfin_parents.toFinset
  set S₀ : Finset (List V) := S'.filter fun P ↦ ∀ P' ∈ S', P' <+: P → P' = P
  set Vf₀ : List V → Finset V := fun P ↦
    Finset.univ.filter fun u ↦ IsRawTerminal G c v₀ ε₁ d (P ++ [u])
  have hS'_mem : ∀ P : List V, P ∈ S' ↔
      ∃ T : List V, IsStrongTerminal G c v₀ ε₁ d T ∧ P = T.dropLast := fun _ ↦
    Set.Finite.mem_toFinset hfin_parents
  have hS'_valid : ∀ P ∈ S', IsValidPath G c v₀ ε₁ d P ∧ [v₀] <+: P := by
    intro P hP
    obtain ⟨T, hT, rfl⟩ := (hS'_mem P).mp hP
    have hne : T.dropLast ≠ [] := by
      have := hT.2.1; rw [← List.length_pos_iff, List.length_dropLast]; omega
    have hv := hT.isValidPath.prefix hne (List.dropLast_prefix T)
    exact ⟨hv, singleton_prefix_iff_head?.mpr hv.2.1⟩
  refine ⟨⟨S₀, Vf₀, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨fun Q hQ ↦ hS'_valid Q (Finset.mem_filter.mp hQ).1, fun T hT _ ↦ ?_⟩
    have hex : ∃ n : ℕ, ∃ P ∈ S', P.length = n ∧ P <+: T :=
      ⟨T.dropLast.length, T.dropLast, (hS'_mem _).mpr ⟨T, hT, rfl⟩, rfl, List.dropLast_prefix T⟩
    obtain ⟨P, hPS', hPlen, hPT⟩ := Nat.find_spec hex
    refine ⟨P, Finset.mem_filter.mpr ⟨hPS', fun P' hP'S' hP'P ↦ by_contra fun hne ↦ ?_⟩, hPT⟩
    have hlt : P'.length < Nat.find hex := by
      rw [← hPlen]
      exact lt_of_le_of_ne hP'P.length_le fun h ↦ hne (List.IsPrefix.eq_of_length hP'P h)
    exact Nat.find_min hex hlt ⟨P', hP'S', rfl, hP'P.trans hPT⟩
  · exact fun P₁ hP₁ P₂ hP₂ hpre ↦ (Finset.mem_filter.mp hP₂).2 P₁ (Finset.mem_filter.mp hP₁).1 hpre
  · intro P hP
    simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
    nlinarith [hno P (hS'_valid P (Finset.mem_filter.mp hP).1).1.1]
  · intro P hP
    obtain ⟨T, hT, rfl⟩ := (hS'_mem P).mp (Finset.mem_filter.mp hP).1
    simp only [pow_zero, div_one]
    have hcard : ({u : V | IsRawTerminal G c v₀ ε₁ d (T.dropLast ++ [u])}).ncard =
        #(Vf₀ T.dropLast) := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [Vf₀]
    rw [← hcard]; exact (isStrongTerminal_iff.mp hT).2.2
  · intro P _ u hu
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    rcases (Finset.mem_filter.mp hu).2.2.2.1 with ⟨w, hw, hcard⟩
    have hwu : w = u := by simpa using hw.symm
    rw [hwu] at hcard
    have heq : G.outNeighborSet u ∩ {x : V | x ∈ P ++ [u]} =
        G.outNeighborSet u ∩ {x : V | x ∈ P} := by
      ext x; simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_ofPred_eq,
        List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim id fun h ↦ absurd (h ▸ h1) (hloop.not_adj_self u)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩⟩
    rwa [← heq]
  · intro P hP
    have hvalid := (hS'_valid P (Finset.mem_filter.mp hP).1).1
    have hPne := hvalid.1.isDirectedPath.ne_nil
    obtain ⟨w, hw⟩ : ∃ w, P.getLast? = some w :=
      ⟨P.getLast hPne, List.getLast?_eq_some_getLast hPne⟩
    have hsub : (Vf₀ P : Set V) ⊆ G.outNeighborSet w := fun u hu ↦ by
      have hchain := (Finset.mem_filter.mp hu).2.1.isDirectedPath.isChain
      rw [List.isChain_append] at hchain
      exact hchain.2.2 w (by simp [hw]) u (by simp)
    have hle : #(Vf₀ P) ≤ d := by
      rw [← hreg.outDegree_eq w, Digraph.outDegree_eq_ncard, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hK : (1 : ℝ) < shortEndsK ε₁ := by rw [shortEndsK_def, one_lt_div hε₁]; linarith
    have hleR : (#(Vf₀ P) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle
    nlinarith

/-- One refinement step of the cover construction: either produces a short-ends triple or
advances from `CoverState (i - 1)` to `CoverState i`. -/
private lemma step_coverState [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε ε₁ : ℝ} {d i : ℕ} (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d)
    (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1)
    (hd : shortEndsD0 ε₁ ≤ d)
    (hno : ∀ P : List V, IsRainbowPath G c P → (pathLength P : ℝ) < (1 - ε) * (d : ℝ))
    (hi1 : 1 ≤ i) (hiM : i ≤ shortEndsMaxStep ε₁)
    (st : CoverState G c v₀ ε₁ d (i - 1)) :
    (∃ (P : List V) (C : Finset (List V)) (U : List V → Finset V),
      IsShortEndsTriple G c v₀ ε₁ (shortEndsK ε₁) (shortEndsEps2 ε₁)
        (shortEndsEps3 ε₁) d P C U) ∨
      Nonempty (CoverState G c v₀ ε₁ d i) := by
  classical
  have hd_ge : 8 / ε₁ ≤ (d : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
  have hpos : 0 < ε₁ * (d : ℝ) := mul_pos hε₁ hd_pos
  have h1_le : (1 : ℝ) ≤ ε₁ * (d : ℝ) / 8 := by
    have := mul_le_mul_of_nonneg_left hd_ge (le_of_lt hε₁)
    rw [mul_div_cancel₀ _ (ne_of_gt hε₁)] at this; linarith
  have hi_prev : ((i - 1 : ℕ) : ℝ) ≤ 2 / ε₁ := by
    have h1 : i - 1 ≤ Nat.floor (2 / ε₁) := by rw [shortEndsMaxStep_def] at hiM; omega
    exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by positivity))
  have hterm_eps2 : ((i - 1 : ℕ) : ℝ) * shortEndsEps2 ε₁ ≤ ε₁ / 8 := by
    rw [shortEndsEps2_def]
    calc ((i - 1 : ℕ) : ℝ) * (ε₁ ^ 2 / 16)
        ≤ (2 / ε₁) * (ε₁ ^ 2 / 16) := mul_le_mul_of_nonneg_right hi_prev (by positivity)
      _ = ε₁ / 8 := by field_simp; ring
  have hε₃_le : shortEndsEps3 ε₁ * (d : ℝ) ≤ ε₁ * (d : ℝ) / (2 : ℝ) ^ i := by
    rw [shortEndsEps3_def, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (le_of_lt hpos) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hiM)
  set A : List V → Finset V := fun P ↦ (st.S.filter fun P' ↦ P <+: P').biUnion st.Vf
  have hA_eq : ∀ P : List V, (A P : Set V) = {u : V | ∃ P' ∈ st.S, P <+: P' ∧ u ∈ st.Vf P'} := by
    intro P; ext u; simp [A, and_assoc]
  have hA_anti : ∀ {P₁ P₂ : List V}, P₁ <+: P₂ → A P₂ ⊆ A P₁ := by
    intro P₁ P₂ hpre u hu
    simp only [A, Finset.mem_biUnion, Finset.mem_filter] at hu ⊢
    rcases hu with ⟨P', ⟨hP'S, hP₂P'⟩, hu⟩
    exact ⟨P', ⟨hP'S, hpre.trans hP₂P'⟩, hu⟩
  have hS_not_heavy : ∀ P' ∈ st.S, (#(A P') : ℝ) < shortEndsK ε₁ * (d : ℝ) := by
    intro P' hP'S
    have hEq : A P' = st.Vf P' := by
      ext u; simp only [A, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨Q, ⟨hQS, hP'Q⟩, hu⟩ ↦ st.anti P' hP'S Q hQS hP'Q ▸ hu,
        fun hu ↦ ⟨P', ⟨hP'S, List.prefix_refl P'⟩, hu⟩⟩
    rw [hEq]; exact st.small P' hP'S
  by_cases hv0_heavy : shortEndsK ε₁ * (d : ℝ) ≤ (#(A [v₀]) : ℝ)
  · have hfin_valid : {P : List V | IsValidPath G c v₀ ε₁ d P}.Finite :=
      finite_nodup_lists.subset fun _ hP ↦ hP.1.isDirectedPath.nodup
    set S_new : Finset (List V) := hfin_valid.toFinset.filter fun P ↦
      2 ≤ P.length ∧ (#(A P) : ℝ) < shortEndsK ε₁ * (d : ℝ) ∧
        shortEndsK ε₁ * (d : ℝ) ≤ (#(A P.dropLast) : ℝ)
    set Vf_new : List V → Finset V := fun P ↦
      (A P).filter fun u ↦
        ε₁ * (d : ℝ) - (i : ℝ) * shortEndsEps2 ε₁ * (d : ℝ) ≤
          ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)
    have hSnew_mem : ∀ P : List V, P ∈ S_new ↔
        IsValidPath G c v₀ ε₁ d P ∧ 2 ≤ P.length ∧
          (#(A P) : ℝ) < shortEndsK ε₁ * (d : ℝ) ∧
          shortEndsK ε₁ * (d : ℝ) ≤ (#(A P.dropLast) : ℝ) := fun P ↦ by
      simp [S_new, Set.Finite.mem_toFinset]
    by_cases hC2_all : ∀ P ∈ S_new, ε₁ * (d : ℝ) / (2 : ℝ) ^ i ≤ (#(Vf_new P) : ℝ)
    · right
      refine ⟨⟨S_new, Vf_new, ?_, ?_, ?_, hC2_all, fun _ _ _ hu ↦ (Finset.mem_filter.mp hu).2, ?_⟩⟩
      · -- cover
        refine ⟨fun Q hQ ↦ ⟨((hSnew_mem Q).mp hQ).1,
          singleton_prefix_iff_head?.mpr ((hSnew_mem Q).mp hQ).1.2.1⟩, fun T hT _ ↦ ?_⟩
        obtain ⟨P', hP'S, hP'T⟩ := st.cover.2 T hT (singleton_prefix_iff_head?.mpr hT.1.2.1)
        have hP'valid := (st.cover.1 P' hP'S).1
        have hex : ∃ n : ℕ, ∃ Q : List V, Q.length = n ∧ Q ≠ [] ∧ Q <+: P' ∧
            (#(A Q) : ℝ) < shortEndsK ε₁ * (d : ℝ) :=
          ⟨P'.length, P', rfl, hP'valid.1.isDirectedPath.ne_nil, List.prefix_refl P',
            hS_not_heavy P' hP'S⟩
        obtain ⟨Q, hQlen, hQne, hQP', hQnh⟩ := Nat.find_spec hex
        have hQvalid := hP'valid.prefix hQne hQP'
        have hQlen2 : 2 ≤ Q.length := by
          cases Q with
          | nil => exact absurd rfl hQne
          | cons a t =>
            cases t with
            | nil => have ha : a = v₀ := by simpa using hQvalid.2.1
                     subst ha; linarith
            | cons _ _ => simp
        have hpar_heavy : shortEndsK ε₁ * (d : ℝ) ≤ (#(A Q.dropLast) : ℝ) := by
          by_contra hlt; push Not at hlt
          have hne : Q.dropLast ≠ [] := by rw [← List.length_pos_iff, List.length_dropLast]; omega
          have hlt_len : Q.dropLast.length < Nat.find hex := by
            rw [← hQlen, List.length_dropLast]; omega
          exact Nat.find_min hex hlt_len
            ⟨Q.dropLast, rfl, hne, (List.dropLast_prefix Q).trans hQP', hlt⟩
        exact ⟨Q, (hSnew_mem Q).mpr ⟨hQvalid, hQlen2, hQnh, hpar_heavy⟩, hQP'.trans hP'T⟩
      · -- anti
        intro P₁ hP₁ P₂ hP₂ hpre
        by_contra hne
        have hle : (#(A P₂.dropLast) : ℝ) ≤ (#(A P₁) : ℝ) :=
          Nat.cast_le.mpr
            (Finset.card_le_card (hA_anti (prefix_dropLast_of_strict_prefix hpre hne)))
        linarith [((hSnew_mem P₁).mp hP₁).2.2.1, ((hSnew_mem P₂).mp hP₂).2.2.2]
      · -- c1 (double-counting contradiction)
        intro P hP
        by_contra hgt; push Not at hgt
        have hPm := (hSnew_mem P).mp hP
        set R := P.dropLast
        have hRne : R ≠ [] := by rw [← List.length_pos_iff, List.length_dropLast]; omega
        have hRvalid := hPm.1.prefix hRne (List.dropLast_prefix P)
        have hRlen : pathLength R + 1 = pathLength P := by
          have := hPm.2.1; simp only [R, pathLength_def, List.length_dropLast]; omega
        have hRcard : #R.toFinset ≤ d := by
          have hnat : pathLength R < d :=
            Nat.cast_lt.mp (show (pathLength R : ℝ) < (d : ℝ) by nlinarith [hno R hRvalid.1])
          have hlenR : R.length = pathLength R + 1 := by
            have := hRvalid.1.isDirectedPath.length_pos; simp only [pathLength_def]; omega
          exact le_trans (List.toFinset_card_le R) (by omega)
        have hdeg_each : ∀ u ∈ A R,
            ε₁ * (d : ℝ) / 4 ≤ ((G.outNeighborSet u ∩ (R.toFinset : Set V)).ncard : ℝ) := by
          intro u hu
          simp only [A, Finset.mem_biUnion, Finset.mem_filter] at hu
          rcases hu with ⟨P', ⟨hP'S, hRP'⟩, huVf⟩
          have hP'valid := (st.cover.1 P' hP'S).1
          have hdiff_card : (({x : V | x ∈ P'} \ {x : V | x ∈ R}).ncard : ℝ) ≤
              (pathLength P' : ℝ) - (pathLength R : ℝ) := by
            have heq : {x : V | x ∈ P'} \ {x : V | x ∈ R} =
                ((P'.toFinset \ R.toFinset) : Set V) := by
              ext x; simp
            rw [heq, ← Finset.coe_sdiff, Set.ncard_coe_finset]
            have hsub : R.toFinset ⊆ P'.toFinset := fun x hx ↦
              List.mem_toFinset.mpr (hRP'.subset (List.mem_toFinset.mp hx))
            rw [Finset.card_sdiff_of_subset hsub,
              List.toFinset_card_of_nodup hP'valid.1.isDirectedPath.nodup,
              List.toFinset_card_of_nodup hRvalid.1.isDirectedPath.nodup]
            have h1 := hRvalid.1.isDirectedPath.length_pos
            have h2 := hRP'.length_le
            have h3 : P'.length - R.length = pathLength P' - pathLength R := by
              simp only [pathLength_def]; omega
            have h4 : pathLength R ≤ pathLength P' := by simp only [pathLength_def]; omega
            rw [h3, Nat.cast_sub h4]
          have hsub_out : G.outNeighborSet u ∩ {x : V | x ∈ P'} ⊆
              (G.outNeighborSet u ∩ (R.toFinset : Set V)) ∪
                ({x : V | x ∈ P'} \ {x : V | x ∈ R}) := fun x hx ↦ by
            by_cases hxR : x ∈ R
            · exact Or.inl ⟨hx.1, List.mem_toFinset.mpr hxR⟩
            · exact Or.inr ⟨hx.2, hxR⟩
          have hncard_le : ((G.outNeighborSet u ∩ {x : V | x ∈ P'}).ncard : ℝ) ≤
              ((G.outNeighborSet u ∩ (R.toFinset : Set V)).ncard : ℝ) +
                (({x : V | x ∈ P'} \ {x : V | x ∈ R}).ncard : ℝ) := by
            exact_mod_cast le_trans (Set.ncard_le_ncard hsub_out (Set.toFinite _))
              (Set.ncard_union_le _ _)
          have hi_cast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
          have hstep_d : (i : ℝ) * ε₁ * (d : ℝ) / 2 =
              ((i - 1 : ℕ) : ℝ) * ε₁ * (d : ℝ) / 2 + ε₁ * (d : ℝ) / 2 := by
            rw [← hi_cast]; ring
          have hRlenR : (pathLength R : ℝ) + 1 = (pathLength P : ℝ) := by exact_mod_cast hRlen
          have hmul_eps2 : ((i - 1 : ℕ) : ℝ) * shortEndsEps2 ε₁ * (d : ℝ) ≤ ε₁ / 8 * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hterm_eps2 (le_of_lt hd_pos)
          linarith [st.c1 P' hP'S, st.c3 P' hP'S u huVf]
        have hlow : (#(A R) : ℝ) * (ε₁ * (d : ℝ) / 4) ≤
            (G.arcCountBetween (A R) R.toFinset : ℝ) := by
          rw [G.arcCountBetween_eq_sum_outNeighbor, Nat.cast_sum]
          calc (#(A R) : ℝ) * (ε₁ * (d : ℝ) / 4) = ∑ _u ∈ A R, (ε₁ * (d : ℝ) / 4) := by simp
            _ ≤ ∑ u ∈ A R, ((G.outNeighborSet u ∩ (R.toFinset : Set V)).ncard : ℝ) :=
                Finset.sum_le_sum hdeg_each
        have hhigh : (G.arcCountBetween (A R) R.toFinset : ℝ) ≤ (d : ℝ) * (d : ℝ) := by
          have h1 := G.arcCountBetween_mono_left (Finset.subset_univ (A R)) R.toFinset
          rw [G.arcCountBetween_univ_left] at h1
          have h2 : ∑ v ∈ R.toFinset, G.inDegree v = #R.toFinset * d := by simp [hreg.inDegree_eq]
          rw [h2] at h1
          exact_mod_cast le_trans h1 (Nat.mul_le_mul_right d hRcard)
        have hK_prod : shortEndsK ε₁ * (d : ℝ) * (ε₁ * (d : ℝ) / 4) = 2 * ((d : ℝ) * (d : ℝ)) := by
          rw [shortEndsK_def]; field_simp; ring
        have hlow2 : 2 * ((d : ℝ) * (d : ℝ)) ≤ (G.arcCountBetween (A R) R.toFinset : ℝ) := by
          rw [← hK_prod]
          exact le_trans (mul_le_mul_of_nonneg_right hPm.2.2.2 (by positivity)) hlow
        nlinarith
      · -- small
        intro P hP
        have hle : (#(Vf_new P) : ℝ) ≤ (#(A P) : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        linarith [((hSnew_mem P).mp hP).2.2.1]
    · -- C2 fails for some P ∈ S_new
      left
      push Not at hC2_all
      obtain ⟨P, hPSnew, hC2fail⟩ := hC2_all
      have hPm := (hSnew_mem P).mp hPSnew
      have hnotheavy : (({u : V | ∃ P' ∈ st.S, P <+: P' ∧ u ∈ st.Vf P'}).ncard : ℝ) <
          shortEndsK ε₁ * (d : ℝ) := by
        rw [← hA_eq P, Set.ncard_coe_finset]; exact hPm.2.2.1
      have hparheavy : shortEndsK ε₁ * (d : ℝ) ≤
          (({u : V | ∃ P' ∈ st.S, P.dropLast <+: P' ∧ u ∈ st.Vf P'}).ncard : ℝ) := by
        rw [← hA_eq P.dropLast, Set.ncard_coe_finset]; exact hPm.2.2.2
      have hbad_eq : {u : V | (∃ P' ∈ st.S, P <+: P' ∧ u ∈ st.Vf P') ∧
          ε₁ * (d : ℝ) - (i : ℝ) * shortEndsEps2 ε₁ * (d : ℝ) ≤
            ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)} = (Vf_new P : Set V) := by
        ext u
        simp only [Vf_new, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
        rw [← Finset.mem_coe, hA_eq P]; rfl
      have hbad_lt : (({u : V | (∃ P' ∈ st.S, P <+: P' ∧ u ∈ st.Vf P') ∧
          ε₁ * (d : ℝ) - (i : ℝ) * shortEndsEps2 ε₁ * (d : ℝ) ≤
            ((G.outNeighborSet u ∩ {x : V | x ∈ P}).ncard : ℝ)}).ncard : ℝ) <
          ε₁ * (d : ℝ) / (2 : ℝ) ^ i := by
        rw [hbad_eq, Set.ncard_coe_finset]; exact hC2fail
      obtain ⟨C, U, htrip⟩ := claim_c2_fail hi1 st.cover st.anti st.c2 st.c3 st.small
        hPm.1 hnotheavy hparheavy hbad_lt hε₃_le
      exact ⟨P, C, U, htrip⟩
  · -- Case A: [v₀] is not heavy
    left
    push Not at hv0_heavy
    refine ⟨[v₀], st.S, st.Vf, isValidPath_singleton hloop hpos, st.cover, ?_, ?_, ?_⟩
    · have heq : {u : V | ∃ P' ∈ st.S, u ∈ st.Vf P'} = (A [v₀] : Set V) := by
        rw [hA_eq [v₀]]; ext u; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨P', hP'S, hu⟩ ↦ ⟨P', hP'S, (st.cover.1 P' hP'S).2, hu⟩,
          fun ⟨P', hP'S, _, hu⟩ ↦ ⟨P', hP'S, hu⟩⟩
      rw [heq, Set.ncard_coe_finset]; exact le_of_lt hv0_heavy
    · intro P' hP'S
      have hle : shortEndsEps3 ε₁ * (d : ℝ) ≤ ε₁ * (d : ℝ) / (2 : ℝ) ^ (i - 1) := by
        rw [shortEndsEps3_def, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (le_of_lt hpos) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (le_trans (Nat.sub_le _ _) hiM))
      exact le_trans hle (st.c2 P' hP'S)
    · intro P' hP'S u hu
      rw [pathSuffix_singleton]
      have hmul_eps2 : ((i - 1 : ℕ) : ℝ) * shortEndsEps2 ε₁ * (d : ℝ) ≤ ε₁ / 8 * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hterm_eps2 (le_of_lt hd_pos)
      have heps2_le : shortEndsEps2 ε₁ * (d : ℝ) ≤ ε₁ / 16 * (d : ℝ) := by
        rw [shortEndsEps2_def]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt hd_pos)
      linarith [st.c3 P' hP'S u hu]

/-- Short-ends cover lemma: if `G` is a loopless properly arc-colored `d`-regular digraph with
no rainbow path of length `≥ (1 - ε) d` and `d ≥ shortEndsD0 ε₁`, then there exist a valid path
`P`, a cover `C` of `P`, and vertex sets `{U_{P'}}_{P' ∈ C}` satisfying **D1**, **D2**, **D3**
with uniform constants `shortEndsK ε₁`, `shortEndsEps2 ε₁`, and `shortEndsEps3 ε₁`. -/
theorem lemma_short_ends [Fintype V] {G : Digraph V} {c : V → V → α} (v₀ : V)
    {ε ε₁ : ℝ} {d : ℕ} (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d)
    (hc : IsProperArcColoring G c) (hε : 0 < ε) (hε₁ : 0 < ε₁)
    (hε₁_le : ε₁ ≤ min (ε / 2) 1) (hd : shortEndsD0 ε₁ ≤ d)
    (hno : ∀ P : List V, IsRainbowPath G c P → (pathLength P : ℝ) < (1 - ε) * (d : ℝ)) :
    ∃ (P : List V) (C : Finset (List V)) (U : List V → Finset V),
      IsShortEndsTriple G c v₀ ε₁ (shortEndsK ε₁) (shortEndsEps2 ε₁)
        (shortEndsEps3 ε₁) d P C U := by
  have h2ε₁ : 2 * ε₁ ≤ ε := by linarith [le_trans hε₁_le (min_le_left _ _)]
  have hε₁_le1 : ε₁ ≤ 1 := le_trans hε₁_le (min_le_right _ _)
  have hd_pos_nat : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hpos : 0 < ε₁ * (d : ℝ) := mul_pos hε₁ hd_pos
  have hiter : ∀ k : ℕ, k ≤ shortEndsMaxStep ε₁ →
      (∃ (P : List V) (C : Finset (List V)) (U : List V → Finset V),
        IsShortEndsTriple G c v₀ ε₁ (shortEndsK ε₁) (shortEndsEps2 ε₁)
          (shortEndsEps3 ε₁) d P C U) ∨
        Nonempty (CoverState G c v₀ ε₁ d k) := by
    intro k
    induction k with
    | zero =>
      intro _; exact Or.inr (init_coverState hloop hreg hε hε₁ hε₁_le1 hd_pos_nat hno)
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with hdone | hst
      · exact Or.inl hdone
      · exact hst.elim fun st ↦
          step_coverState hloop hreg hε hε₁ hε₁_le1 hd hno (Nat.succ_pos k) hk st
  rcases hiter (shortEndsMaxStep ε₁) le_rfl with hdone | hstM
  · exact hdone
  · exfalso
    refine hstM.elim fun stM ↦ ?_
    obtain ⟨T, hT, _⟩ := exists_strongTerminal_extension hreg hc hε hε₁ h2ε₁ hd_pos_nat
      hno (isValidPath_singleton hloop hpos)
    obtain ⟨P, hPS, _⟩ := stM.cover.2 T hT (singleton_prefix_iff_head?.mpr hT.1.2.1)
    have hM_gt : 2 / ε₁ < (shortEndsMaxStep ε₁ : ℝ) := by
      rw [shortEndsMaxStep_def, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (2 / ε₁)
    have hprod : (1 : ℝ) < (shortEndsMaxStep ε₁ : ℝ) * ε₁ / 2 := by
      have h1 := mul_lt_mul_of_pos_right hM_gt hε₁
      rw [div_mul_cancel₀ _ (ne_of_gt hε₁)] at h1; linarith
    have hneg : (d : ℝ) - (shortEndsMaxStep ε₁ : ℝ) * ε₁ * (d : ℝ) / 2 < 0 := by
      have : (d : ℝ) - (shortEndsMaxStep ε₁ : ℝ) * ε₁ * (d : ℝ) / 2 =
          (d : ℝ) * (1 - (shortEndsMaxStep ε₁ : ℝ) * ε₁ / 2) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg hd_pos (by linarith)
    have hnonneg : (0 : ℝ) ≤ (pathLength P : ℝ) := Nat.cast_nonneg _
    linarith [stM.c1 P hPS]

end ShortEndsLemma

end

end Papers.arxiv_2609_06706
