module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Gong, Dekui Peng, "Cofinal types of
   topological groups", arXiv:2605.25445v2, https://arxiv.org/abs/2605.25445v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Order.Filter.Tukey.Additivity
public import PaperLib.Topology.Algebra.Group.FreeUniformTopological

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.UniformSpace.Basic

/-!
# Uniform Covering Trees and Local Bases in Free Uniform Topological Groups

This module formalizes Definition 3.5 and Theorem 3.6 (Nickolas–Tkachenko, Theorem 3.6,
`CofTypeTopG_revised.tex` lines 892–918) for the free uniform topological group $F(X, \mathcal{U})$:

1. **Uniform covers and uniform covering trees (Definition 3.5)**: `IsUniformCover`,
   `UniformCoveringTree` ($\mathrm{UT}(X, \mathcal{U})$), and the branching cover
   `UniformCoveringTree.children` ($C_T(t)$).
2. **Symmetric alternating word neighborhoods**: `signedWordSet`, `wordNeighborhood` ($W_s$),
   `UniformCoveringTree.wordSet` ($W_T$), and `seqProductNeighborhood` ($O_P$).
3. **Nickolas–Tkachenko Theorem 3.6 (`isLocalBase_one_freeUniformTopologicalGroup`)**: the family
   $\Sigma = \{O_P : P \in \mathrm{UT}(X, \mathcal{U})^\omega\}$ forms a neighborhood base at the
   identity $1 \in F(X, \mathcal{U})$.

## Main declarations

- `Papers.arxiv_2605_25445.IsUniformCover`, `Papers.arxiv_2605_25445.UniformCoveringTree`,
  `Papers.arxiv_2605_25445.UniformCoveringTree.children`
- `Papers.arxiv_2605_25445.wordNeighborhood`,
  `Papers.arxiv_2605_25445.UniformCoveringTree.wordSet`,
  `Papers.arxiv_2605_25445.seqProductNeighborhood`
- `Papers.arxiv_2605_25445.isLocalBase_one_freeUniformTopologicalGroup`

## Source correspondence

In `CofTypeTopG_revised.tex` (`arXiv:2605.25445v2`):

- Definition 3.5 (lines 892–901): `UniformCoveringTree`, `UniformCoveringTree.children`
- Equations (lines 903–914): `wordNeighborhood`, `UniformCoveringTree.wordSet`,
  `seqProductNeighborhood`
- Theorem 3.6 (Nickolas–Tkachenko, Theorem 3.6, lines 916–918):
  `isLocalBase_one_freeUniformTopologicalGroup`

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

open Filter Order PaperLib PaperLib.Order PaperLib.UniformSpace Set Topology UniformSpace Uniformity
open scoped Uniformity

namespace Papers.arxiv_2605_25445

universe u

/-! ### Uniform covers and uniform covering trees (Definition 3.5) -/

section UniformCoveringTrees

/-- A family `𝒞` of subsets of a uniform space `(X, 𝒰)` is a *uniform cover* if there exists an
entourage `U ∈ uniformity X` such that every `U`-ball `{y | (x, y) ∈ U}` is contained in some
member of `𝒞`. -/
@[expose]
def IsUniformCover (X : Type u) [UniformSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∃ U ∈ uniformity X, ∀ x : X, ∃ A ∈ 𝒞, {y : X | (x, y) ∈ U} ⊆ A

/-- Definitional unfolding of `IsUniformCover`. -/
lemma isUniformCover_def (X : Type u) [UniformSpace X] (𝒞 : Set (Set X)) :
    IsUniformCover X 𝒞 =
      (∃ U ∈ uniformity X, ∀ x : X, ∃ A ∈ 𝒞, {y : X | (x, y) ∈ U} ⊆ A) :=
  rfl

/-- A *uniform covering tree* on `(X, 𝒰)` is a prefix-closed tree `T` of finite sequences of
nonempty open subsets of `X` containing `[]` such that for every `s ∈ T`,
`{A | IsOpen A ∧ A.Nonempty ∧ s ++ [A] ∈ T}` is a uniform cover of `(X, 𝒰)`. -/
structure UniformCoveringTree (X : Type u) [UniformSpace X] where
  /-- The underlying set of finite sequences of nonempty open sets. -/
  carrier : Set (List (Set X))
  /-- The empty sequence belongs to the tree. -/
  nil_mem : [] ∈ carrier
  /-- Every entry of every sequence in the tree is open and nonempty. -/
  all_open_nonempty : ∀ s ∈ carrier, ∀ A ∈ s, IsOpen A ∧ A.Nonempty
  /-- Downward closure under initial segments (prefixes). -/
  prefix_closed : ∀ {s t : List (Set X)}, s <+: t → t ∈ carrier → s ∈ carrier
  /-- Branching condition: the one-step extensions at each node form a uniform cover. -/
  branching_uniformCover : ∀ s ∈ carrier,
    IsUniformCover X {A : Set X | (IsOpen A ∧ A.Nonempty) ∧ s ++ [A] ∈ carrier}

/-- The set of children $C_T(t) = \{A \in \mathcal{T} : t^\frown A \in T\}$ of a node `t` in a
uniform covering tree `T`. -/
@[expose]
def UniformCoveringTree.children {X : Type u} [UniformSpace X]
    (T : UniformCoveringTree X) (t : List (Set X)) : Set (Set X) :=
  {A : Set X | (IsOpen A ∧ A.Nonempty) ∧ t ++ [A] ∈ T.carrier}

/-- Definitional unfolding of `UniformCoveringTree.children`. -/
lemma UniformCoveringTree.children_def {X : Type u} [UniformSpace X]
    (T : UniformCoveringTree X) (t : List (Set X)) :
    T.children t = {A : Set X | (IsOpen A ∧ A.Nonempty) ∧ t ++ [A] ∈ T.carrier} :=
  rfl

/-- At every node `t ∈ T.carrier`, `T.children t` is a uniform cover of `(X, 𝒰)`. -/
lemma UniformCoveringTree.isUniformCover_children {X : Type u} [UniformSpace X]
    (T : UniformCoveringTree X) {t : List (Set X)} (ht : t ∈ T.carrier) :
    IsUniformCover X (T.children t) :=
  T.branching_uniformCover t ht

/-- Signed generator `of x` (for `true`) or `(of x)⁻¹` (for `false`) in
`FreeUniformTopologicalGroup X`. -/
@[expose]
def signedGen {X : Type u} [UniformSpace X] (e : Bool) (x : X) :
    FreeUniformTopologicalGroup X :=
  if e then FreeUniformTopologicalGroup.of x else (FreeUniformTopologicalGroup.of x)⁻¹

@[simp]
lemma signedGen_true {X : Type u} [UniformSpace X] (x : X) :
    signedGen true x = FreeUniformTopologicalGroup.of x := rfl

@[simp]
lemma signedGen_false {X : Type u} [UniformSpace X] (x : X) :
    signedGen false x = (FreeUniformTopologicalGroup.of x)⁻¹ := rfl

/-- Symmetric alternating product set
$s(0)^{-\varepsilon(0)} \cdots s(n-1)^{-\varepsilon(n-1)} s(n-1)^{\varepsilon(n-1)} \cdots
s(0)^{\varepsilon(0)}$ for a fixed sign vector `ε : List Bool`. -/
@[expose]
def signedWordSet {X : Type u} [UniformSpace X] :
    List (Set X) → List Bool → Set (FreeUniformTopologicalGroup X)
  | [], _ => {1}
  | _ :: _, [] => {1}
  | A :: s, e :: ε =>
      {g : FreeUniformTopologicalGroup X |
        ∃ a ∈ A, ∃ b ∈ A, ∃ w ∈ signedWordSet s ε,
          g = (signedGen e a)⁻¹ * w * signedGen e b}

/-- The symmetric alternating word set $W_s = \bigcup_{\varepsilon \in \{-1,1\}^n}
s(0)^{-\varepsilon(0)} \cdots s(n-1)^{-\varepsilon(n-1)} s(n-1)^{\varepsilon(n-1)} \cdots
s(0)^{\varepsilon(0)}$. -/
@[expose]
def wordNeighborhood {X : Type u} [UniformSpace X] (s : List (Set X)) :
    Set (FreeUniformTopologicalGroup X) :=
  ⋃ (ε : List Bool) (_ : ε.length = s.length), signedWordSet s ε

/-- The tree neighborhood $W_T = \bigcup_{s \in T} W_s$ associated to a uniform covering tree `T`.
-/
@[expose]
def UniformCoveringTree.wordSet {X : Type u} [UniformSpace X]
    (T : UniformCoveringTree X) : Set (FreeUniformTopologicalGroup X) :=
  ⋃ s ∈ T.carrier, wordNeighborhood s

/-- Pointwise set product of a finite list of subsets of a group `G`. -/
@[expose]
def setListProd {G : Type*} [Group G] : List (Set G) → Set G
  | [] => {1}
  | U :: L => {g : G | ∃ u ∈ U, ∃ v ∈ setListProd L, g = u * v}

/-- The sequence product neighborhood
$O_P = \bigcup_{n \in \omega \setminus \{0\}} \bigcup_{\pi \in \mathrm{Sym}(n)}
W_{P_{\pi(0)}} \cdots W_{P_{\pi(n-1)}}$ associated to a sequence of uniform covering trees. -/
@[expose]
def seqProductNeighborhood {X : Type u} [UniformSpace X]
    (P : ℕ → UniformCoveringTree X) : Set (FreeUniformTopologicalGroup X) :=
  ⋃ (n : ℕ) (_ : 0 < n) (π : Equiv.Perm (Fin n)),
    setListProd (List.ofFn fun i : Fin n ↦ (P (π i)).wordSet)

end UniformCoveringTrees

/-! ### Basic algebraic properties of `W_s`, `W_T`, `setListProd`, and `O_P` -/

section WordAlgebra

variable {X : Type u} [UniformSpace X]

private lemma one_mem_signedWordSet :
    ∀ (s : List (Set X)) (ε : List Bool),
      (∀ A ∈ s, A.Nonempty) → (1 : FreeUniformTopologicalGroup X) ∈ signedWordSet s ε
  | [], _, _ => Set.mem_singleton 1
  | _ :: _, [], _ => Set.mem_singleton 1
  | A :: s, e :: ε, hne => by
      rcases hne A List.mem_cons_self with ⟨a, ha⟩
      refine ⟨a, ha, a, ha, 1,
        one_mem_signedWordSet s ε (fun B hB ↦ hne B (List.mem_cons_of_mem A hB)), ?_⟩
      simp

private lemma inv_mem_signedWordSet :
    ∀ {s : List (Set X)} {ε : List Bool} {g : FreeUniformTopologicalGroup X},
      g ∈ signedWordSet s ε → g⁻¹ ∈ signedWordSet s ε
  | [], _, _, hg => by
      simp only [signedWordSet, Set.mem_singleton_iff] at hg ⊢
      simp [hg]
  | _ :: _, [], _, hg => by
      simp only [signedWordSet, Set.mem_singleton_iff] at hg ⊢
      simp [hg]
  | _ :: _, _ :: _, _, ⟨a, ha, b, hb, w, hw, rfl⟩ => by
      refine ⟨b, hb, a, ha, w⁻¹, inv_mem_signedWordSet hw, ?_⟩
      simp [mul_assoc]

private lemma signedWordSet_mono :
    ∀ {s t : List (Set X)} {ε : List Bool},
      List.Forall₂ (· ⊆ ·) s t → signedWordSet s ε ⊆ signedWordSet t ε
  | [], [], _, _, _, hg => hg
  | _ :: _, _ :: _, [], _, _, hg => hg
  | _ :: _, _ :: _, _ :: _, hst, _, hg => by
      rw [List.forall₂_cons] at hst
      rcases hg with ⟨a, ha, b, hb, w, hw, rfl⟩
      exact ⟨a, hst.1 ha, b, hst.1 hb, w, signedWordSet_mono hst.2 hw, rfl⟩

/-- Monotonicity of `wordNeighborhood`: if each coordinate of `s` is contained in the
corresponding coordinate of `t`, then `wordNeighborhood s ⊆ wordNeighborhood t`. -/
theorem wordNeighborhood_mono {s t : List (Set X)} (hst : List.Forall₂ (· ⊆ ·) s t) :
    wordNeighborhood s ⊆ wordNeighborhood t := by
  intro g hg
  rcases Set.mem_iUnion₂.mp hg with ⟨ε, hlen, hgε⟩
  refine Set.mem_iUnion₂.mpr ⟨ε, hlen.trans hst.length_eq, ?_⟩
  exact signedWordSet_mono hst hgε

private lemma one_mem_wordNeighborhood {s : List (Set X)} (hne : ∀ A ∈ s, A.Nonempty) :
    (1 : FreeUniformTopologicalGroup X) ∈ wordNeighborhood s :=
  Set.mem_iUnion₂.mpr ⟨List.replicate s.length true, List.length_replicate,
    one_mem_signedWordSet s _ hne⟩

private lemma inv_mem_wordNeighborhood {s : List (Set X)} {g : FreeUniformTopologicalGroup X}
    (hg : g ∈ wordNeighborhood s) : g⁻¹ ∈ wordNeighborhood s := by
  rcases Set.mem_iUnion₂.mp hg with ⟨ε, hlen, hgε⟩
  exact Set.mem_iUnion₂.mpr ⟨ε, hlen, inv_mem_signedWordSet hgε⟩

/-- `1 ∈ T.wordSet` for every uniform covering tree `T`. -/
theorem UniformCoveringTree.one_mem_wordSet (T : UniformCoveringTree X) :
    (1 : FreeUniformTopologicalGroup X) ∈ T.wordSet :=
  Set.mem_iUnion₂.mpr ⟨[], T.nil_mem, one_mem_wordNeighborhood fun _ h ↦ nomatch h⟩

/-- `T.wordSet` is symmetric (`g ∈ T.wordSet → g⁻¹ ∈ T.wordSet`). -/
theorem UniformCoveringTree.inv_mem_wordSet {T : UniformCoveringTree X}
    {g : FreeUniformTopologicalGroup X} (hg : g ∈ T.wordSet) : g⁻¹ ∈ T.wordSet := by
  rcases Set.mem_iUnion₂.mp hg with ⟨s, hs, hgs⟩
  exact Set.mem_iUnion₂.mpr ⟨s, hs, inv_mem_wordNeighborhood hgs⟩

private lemma one_mem_setListProd {G : Type*} [Group G] :
    ∀ {L : List (Set G)}, (∀ U ∈ L, (1 : G) ∈ U) → (1 : G) ∈ setListProd L
  | [], _ => Set.mem_singleton 1
  | _ :: _, h1 =>
      ⟨1, h1 _ List.mem_cons_self, 1,
        one_mem_setListProd fun V hV ↦ h1 V (List.mem_cons_of_mem _ hV), (mul_one 1).symm⟩

private lemma setListProd_append {G : Type*} [Group G] :
    ∀ {L₁ L₂ : List (Set G)} {g₁ g₂ : G},
      g₁ ∈ setListProd L₁ → g₂ ∈ setListProd L₂ → g₁ * g₂ ∈ setListProd (L₁ ++ L₂)
  | [], _, _, g₂, hg₁, hg₂ => by
      simp only [setListProd, Set.mem_singleton_iff] at hg₁
      simpa [hg₁] using hg₂
  | _ :: _, _, _, g₂, ⟨u, hu, v, hv, rfl⟩, hg₂ =>
      ⟨u, hu, v * g₂, setListProd_append hv hg₂, mul_assoc u v g₂⟩

private lemma setListProd_mono {G : Type*} [Group G] :
    ∀ {L₁ L₂ : List (Set G)}, List.Forall₂ (· ⊆ ·) L₁ L₂ → setListProd L₁ ⊆ setListProd L₂
  | [], [], _, _, hg => hg
  | _ :: _, _ :: _, hL, _, hg => by
      rw [List.forall₂_cons] at hL
      rcases hg with ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, hL.1 hu, v, setListProd_mono hL.2 hv, rfl⟩

private lemma setListProd_ofFn_mem {G : Type*} [Group G] :
    ∀ {n : ℕ} {F : Fin n → Set G} {g : G},
      g ∈ setListProd (List.ofFn F) → ∃ f : ∀ i : Fin n, F i, g = (List.ofFn fun i ↦ (f i).1).prod
  | 0, _, _, hg => by
      simp only [List.ofFn_zero, setListProd, Set.mem_singleton_iff] at hg
      exact ⟨fun i ↦ Fin.elim0 i, by simp [hg]⟩
  | n + 1, F, _, hg => by
      rw [List.ofFn_succ] at hg
      rcases hg with ⟨u, hu, v, hv, rfl⟩
      rcases setListProd_ofFn_mem hv with ⟨f, rfl⟩
      refine ⟨Fin.cons ⟨u, hu⟩ f, ?_⟩
      rw [List.ofFn_succ, List.prod_cons]
      simp

private lemma exists_perm_of_fin_inj {m n : ℕ} (f : Fin m → ℕ)
    (hf : Function.Injective f) (hbound : ∀ i : Fin m, f i < n) :
    ∃ (hm : m ≤ n) (π : Equiv.Perm (Fin n)),
      ∀ i : Fin m, (π ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 = f i := by
  classical
  let g : Fin m ↪ Fin n := ⟨fun i ↦ ⟨f i, hbound i⟩, fun i j h ↦ hf (Fin.mk.inj h)⟩
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding g
  refine ⟨hm, ?_⟩
  let p : Fin n → Prop := fun j ↦ j.1 < m
  let q : Fin n → Prop := fun j ↦ j ∈ Set.range g
  let e₀ : Fin m ≃ Subtype p :=
    ⟨fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, i.2⟩, fun j ↦ ⟨j.1.1, j.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : Subtype p ≃ Subtype q := e₀.symm.trans (Equiv.ofInjective g g.injective)
  refine ⟨e.extendSubtype, fun i ↦ ?_⟩
  have hi : p ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := i.2
  rw [Equiv.extendSubtype_apply_of_mem e ⟨i.1, lt_of_lt_of_le i.2 hm⟩ hi]
  rfl

private lemma setListProd_ofFn_subset_of_inj {G : Type*} [Group G]
    {F : ℕ → Set G} (h1 : ∀ m, (1 : G) ∈ F m) {m n : ℕ}
    (f : Fin m → ℕ) (hf : Function.Injective f) (hbound : ∀ i, f i < n) :
    ∃ π : Equiv.Perm (Fin n),
      setListProd (List.ofFn fun i : Fin m ↦ F (f i)) ⊆
        setListProd (List.ofFn fun j : Fin n ↦ F (π j)) := by
  rcases exists_perm_of_fin_inj f hf hbound with ⟨hm, π, hπ⟩
  refine ⟨π, ?_⟩
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      setListProd (List.ofFn fun i : Fin k ↦ F (π ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) ⊆
        setListProd (List.ofFn fun j : Fin n ↦ F (π j)) := by
    intro k hk
    have hsplit : (List.ofFn fun j : Fin n ↦ F (π j)) =
        (List.ofFn fun i : Fin k ↦ F (π ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) ++
        (List.ofFn fun i : Fin (n - k) ↦ F (π ⟨k + i.1, by omega⟩)) := by
      apply List.ext_getElem
      · simp [Nat.add_sub_of_le hk]
      · intro idx h1 h2
        by_cases hlt : idx < k
        · rw [List.getElem_append_left (by simpa using hlt)]
          simp
        · have hge : k ≤ idx := Nat.le_of_not_lt hlt
          rw [List.getElem_append_right (by simpa using hge)]
          simp [Nat.add_sub_of_le hge]
    rw [hsplit]
    intro x hx
    simpa using setListProd_append hx
      (one_mem_setListProd fun U hU ↦ by
        rcases List.mem_ofFn.mp hU with ⟨i, rfl⟩
        exact h1 _)
  have heq_fn : (List.ofFn fun i : Fin m ↦ F (f i)) =
      (List.ofFn fun i : Fin m ↦ F (π ⟨i.1, lt_of_lt_of_le i.2 hm⟩)) := by
    apply List.ext_getElem <;> simp only [List.length_ofFn, List.getElem_ofFn]
    intro idx hidx _
    rw [hπ ⟨idx, hidx⟩]
  rw [heq_fn]
  exact hprefix m hm

/-- `1 ∈ seqProductNeighborhood P` for every sequence `P : ℕ → UniformCoveringTree X`. -/
theorem one_mem_seqProductNeighborhood (P : ℕ → UniformCoveringTree X) :
    (1 : FreeUniformTopologicalGroup X) ∈ seqProductNeighborhood P := by
  refine Set.mem_iUnion₂.mpr ⟨1, Nat.one_pos, ?_⟩
  refine Set.mem_iUnion.mpr ⟨1, ?_⟩
  exact one_mem_setListProd fun U hU ↦ by
    rcases List.mem_ofFn.mp hU with ⟨i, rfl⟩
    exact (P _).one_mem_wordSet

end WordAlgebra

/-! ### Tree operations and group topology induced by `Σ` -/

section TreeOperations

variable {X : Type u} [UniformSpace X]

private def stepSubtree (T : UniformCoveringTree X) (A₀ : Set X)
    (hA₀ : A₀ ∈ T.children []) : UniformCoveringTree X where
  carrier := {s : List (Set X) | A₀ :: s ∈ T.carrier}
  nil_mem := by simpa using hA₀.2
  all_open_nonempty s hs B hB := T.all_open_nonempty (A₀ :: s) hs B (List.mem_cons_of_mem A₀ hB)
  prefix_closed hst ht := T.prefix_closed (List.cons_prefix_cons.mpr ⟨rfl, hst⟩) ht
  branching_uniformCover s hs := by
    simpa [List.cons_append] using T.branching_uniformCover (A₀ :: s) hs

private lemma conj_signedGen_mem_stepSubtree (T : UniformCoveringTree X) {x : X} {A₀ : Set X}
    (hA₀ : A₀ ∈ T.children []) (hx : x ∈ A₀) (e : Bool)
    {w : FreeUniformTopologicalGroup X} (hw : w ∈ (stepSubtree T A₀ hA₀).wordSet) :
    (signedGen e x)⁻¹ * w * signedGen e x ∈ T.wordSet := by
  rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
  rcases Set.mem_iUnion₂.mp hws with ⟨ε, hlen, hwε⟩
  refine Set.mem_iUnion₂.mpr ⟨A₀ :: s, hs, ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨e :: ε, by simp [hlen], ?_⟩
  exact ⟨x, hx, x, hx, w, hwε, rfl⟩

private lemma exists_conj_wordSet_subset :
    ∀ (g : FreeUniformTopologicalGroup X) (T : UniformCoveringTree X),
      ∃ T' : UniformCoveringTree X, ∀ w ∈ T'.wordSet, g⁻¹ * w * g ∈ T.wordSet := by
  intro g
  have hfg : ∀ (w₀ : FreeGroup X) (T : UniformCoveringTree X),
      ∃ T' : UniformCoveringTree X,
        ∀ w ∈ T'.wordSet,
          (FreeUniformTopologicalGroup.toFreeGroup.symm w₀)⁻¹ * w *
            FreeUniformTopologicalGroup.toFreeGroup.symm w₀ ∈ T.wordSet := by
    intro w₀
    induction w₀ using FreeGroup.induction_on with
    | one =>
        intro T
        exact ⟨T, fun w hw ↦ by simpa using hw⟩
    | of x =>
        intro T
        rcases T.isUniformCover_children T.nil_mem with ⟨U, hU, hcov⟩
        rcases hcov x with ⟨A₀, hA₀, hUA₀⟩
        have hxA₀ : x ∈ A₀ := hUA₀ (refl_mem_uniformity hU)
        refine ⟨stepSubtree T A₀ hA₀, fun w hw ↦ ?_⟩
        simpa [signedGen_true] using conj_signedGen_mem_stepSubtree T hA₀ hxA₀ true hw
    | inv_of x _ =>
        intro T
        rcases T.isUniformCover_children T.nil_mem with ⟨U, hU, hcov⟩
        rcases hcov x with ⟨A₀, hA₀, hUA₀⟩
        have hxA₀ : x ∈ A₀ := hUA₀ (refl_mem_uniformity hU)
        refine ⟨stepSubtree T A₀ hA₀, fun w hw ↦ ?_⟩
        simpa [signedGen_false, map_inv] using
          conj_signedGen_mem_stepSubtree T hA₀ hxA₀ false hw
    | mul g₁ g₂ ih₁ ih₂ =>
        intro T
        rcases ih₂ T with ⟨T₂, hT₂⟩
        rcases ih₁ T₂ with ⟨T₁, hT₁⟩
        refine ⟨T₁, fun w hw ↦ ?_⟩
        rw [map_mul]
        have h1 :
            (FreeUniformTopologicalGroup.toFreeGroup.symm g₁ *
              FreeUniformTopologicalGroup.toFreeGroup.symm g₂)⁻¹ * w *
              (FreeUniformTopologicalGroup.toFreeGroup.symm g₁ *
                FreeUniformTopologicalGroup.toFreeGroup.symm g₂) =
              (FreeUniformTopologicalGroup.toFreeGroup.symm g₂)⁻¹ *
                ((FreeUniformTopologicalGroup.toFreeGroup.symm g₁)⁻¹ * w *
                  FreeUniformTopologicalGroup.toFreeGroup.symm g₁) *
                FreeUniformTopologicalGroup.toFreeGroup.symm g₂ := by
          group
        rw [h1]
        exact hT₂ _ (hT₁ w hw)
  intro T
  simpa using hfg (FreeUniformTopologicalGroup.toFreeGroup g) T

private lemma forall₂_of_prefix_append {α β : Type*} {R : α → β → Prop} :
    ∀ {s r : List α} {t : List β},
      List.Forall₂ R (s ++ r) t → ∃ u : List β, u <+: t ∧ List.Forall₂ R s u
  | [], _, t, _ => ⟨[], List.nil_prefix, List.Forall₂.nil⟩
  | _ :: _, _, [], h => by simp at h
  | a :: s, r, b :: t, h => by
      rw [List.cons_append, List.forall₂_cons] at h
      rcases forall₂_of_prefix_append h.2 with ⟨u, hut, hsu⟩
      exact ⟨b :: u, List.cons_prefix_cons.mpr ⟨rfl, hut⟩, List.Forall₂.cons h.1 hsu⟩

private lemma forall₂_append_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {s₁ : List α} {t₁ : List β} {s₂ : List α} {t₂ : List β},
      List.Forall₂ R s₁ t₁ → List.Forall₂ R s₂ t₂ → List.Forall₂ R (s₁ ++ s₂) (t₁ ++ t₂)
  | [], _, _, _, h₁, h₂ => by
      cases h₁
      exact h₂
  | _ :: _, _, _, _, h₁, h₂ => by
      cases h₁ with
      | cons ha h₁' =>
          exact List.Forall₂.cons ha (forall₂_append_of_forall₂ h₁' h₂)

private def interTree (T₁ T₂ : UniformCoveringTree X) : UniformCoveringTree X where
  carrier := {s : List (Set X) |
    (∀ A ∈ s, IsOpen A ∧ A.Nonempty) ∧
    ∃ s₁ ∈ T₁.carrier, ∃ s₂ ∈ T₂.carrier,
      List.Forall₂ (· ⊆ ·) s s₁ ∧ List.Forall₂ (· ⊆ ·) s s₂}
  nil_mem :=
    ⟨by simp, ⟨[], T₁.nil_mem, [], T₂.nil_mem, List.Forall₂.nil, List.Forall₂.nil⟩⟩
  all_open_nonempty _ hs := hs.1
  prefix_closed {s t} hst ht := by
    rcases ht with ⟨ht_open, s₁, hs₁, s₂, hs₂, hts₁, hts₂⟩
    refine ⟨fun A hA ↦ ht_open A (hst.mem hA), ?_⟩
    rcases hst with ⟨r, rfl⟩
    rcases forall₂_of_prefix_append hts₁ with ⟨u₁, hu₁, hsu₁⟩
    rcases forall₂_of_prefix_append hts₂ with ⟨u₂, hu₂, hsu₂⟩
    exact ⟨u₁, T₁.prefix_closed hu₁ hs₁, u₂, T₂.prefix_closed hu₂ hs₂, hsu₁, hsu₂⟩
  branching_uniformCover s hs := by
    rcases hs with ⟨hs_open, s₁, hs₁, s₂, hs₂, hss₁, hss₂⟩
    rcases T₁.branching_uniformCover s₁ hs₁ with ⟨U₁, hU₁, hcov₁⟩
    rcases T₂.branching_uniformCover s₂ hs₂ with ⟨U₂, hU₂, hcov₂⟩
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun x ↦ ?_⟩
    rcases hcov₁ x with ⟨B₁, ⟨⟨hB₁o, _⟩, hB₁s⟩, hU₁B₁⟩
    rcases hcov₂ x with ⟨B₂, ⟨⟨hB₂o, _⟩, hB₂s⟩, hU₂B₂⟩
    have hxB : x ∈ B₁ ∩ B₂ :=
      ⟨hU₁B₁ (refl_mem_uniformity hU₁), hU₂B₂ (refl_mem_uniformity hU₂)⟩
    refine ⟨B₁ ∩ B₂, ⟨⟨hB₁o.inter hB₂o, ⟨x, hxB⟩⟩, ?_⟩, ?_⟩
    · refine ⟨fun A hA ↦ ?_, s₁ ++ [B₁], hB₁s, s₂ ++ [B₂], hB₂s, ?_, ?_⟩
      · rcases List.mem_append.mp hA with hAs | hAB
        · exact hs_open A hAs
        · rw [List.mem_singleton] at hAB
          subst hAB
          exact ⟨hB₁o.inter hB₂o, ⟨x, hxB⟩⟩
      · exact forall₂_append_of_forall₂ hss₁
          (List.Forall₂.cons Set.inter_subset_left List.Forall₂.nil)
      · exact forall₂_append_of_forall₂ hss₂
          (List.Forall₂.cons Set.inter_subset_right List.Forall₂.nil)
    · intro y hy
      exact ⟨hU₁B₁ hy.1, hU₂B₂ hy.2⟩

private lemma interTree_wordSet_subset (T₁ T₂ : UniformCoveringTree X) :
    (interTree T₁ T₂).wordSet ⊆ T₁.wordSet ∩ T₂.wordSet := by
  intro g hg
  rcases Set.mem_iUnion₂.mp hg with ⟨s, ⟨_, s₁, hs₁, s₂, hs₂, hss₁, hss₂⟩, hgs⟩
  exact ⟨Set.mem_iUnion₂.mpr ⟨s₁, hs₁, wordNeighborhood_mono hss₁ hgs⟩,
    Set.mem_iUnion₂.mpr ⟨s₂, hs₂, wordNeighborhood_mono hss₂ hgs⟩⟩

private lemma seqProductNeighborhood_even_odd_mul_subset
    (P : ℕ → UniformCoveringTree X) {g₁ g₂ : FreeUniformTopologicalGroup X}
    (hg₁ : g₁ ∈ seqProductNeighborhood (fun m ↦ P (2 * m)))
    (hg₂ : g₂ ∈ seqProductNeighborhood (fun m ↦ P (2 * m + 1))) :
    g₁ * g₂ ∈ seqProductNeighborhood P := by
  rcases Set.mem_iUnion₂.mp hg₁ with ⟨n₁, hn₁, hg₁'⟩
  rcases Set.mem_iUnion.mp hg₁' with ⟨π₁, hg₁π⟩
  rcases Set.mem_iUnion₂.mp hg₂ with ⟨n₂, hn₂, hg₂'⟩
  rcases Set.mem_iUnion.mp hg₂' with ⟨π₂, hg₂π⟩
  let f : Fin (n₁ + n₂) → ℕ := fun i ↦
    if h : i.1 < n₁ then 2 * (π₁ ⟨i.1, h⟩).1
    else 2 * (π₂ ⟨i.1 - n₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩).1 + 1
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    split_ifs at hab with ha hb hb
    · have h1 : π₁ ⟨a.1, ha⟩ = π₁ ⟨b.1, hb⟩ := Fin.ext (by omega)
      exact Fin.ext (Fin.mk.inj (π₁.injective h1))
    · omega
    · omega
    · have h1 : π₂ ⟨a.1 - n₁, _⟩ = π₂ ⟨b.1 - n₁, _⟩ := Fin.ext (by omega)
      have hsub : a.1 - n₁ = b.1 - n₁ := Fin.mk.inj (π₂.injective h1)
      have ha_ge : n₁ ≤ a.1 := Nat.le_of_not_lt ha
      have hb_ge : n₁ ≤ b.1 := Nat.le_of_not_lt hb
      exact Fin.ext (by omega)
  let N := (Finset.univ.image f).sup id + 1
  have hbound : ∀ i : Fin (n₁ + n₂), f i < N := fun i ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_image_of_mem f (Finset.mem_univ i)))
  rcases setListProd_ofFn_subset_of_inj (F := fun m ↦ (P m).wordSet)
    (fun m ↦ (P m).one_mem_wordSet) f hf_inj hbound with ⟨σ, hsub⟩
  refine Set.mem_iUnion₂.mpr ⟨N, Nat.succ_pos _, Set.mem_iUnion.mpr ⟨σ, hsub ?_⟩⟩
  have hsplit : (List.ofFn fun i : Fin (n₁ + n₂) ↦ (P (f i)).wordSet) =
      (List.ofFn fun i : Fin n₁ ↦ (P (2 * (π₁ i).1)).wordSet) ++
      (List.ofFn fun j : Fin n₂ ↦ (P (2 * (π₂ j).1 + 1)).wordSet) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      by_cases hlt : idx < n₁
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp [f, hlt]
      · have hge : n₁ ≤ idx := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (by simpa using hge)]
        simp [f, hlt]
  rw [hsplit]
  exact setListProd_append hg₁π hg₂π

private lemma seqProductNeighborhood_conj_subset
    (P : ℕ → UniformCoveringTree X) (g : FreeUniformTopologicalGroup X) :
    ∃ Q : ℕ → UniformCoveringTree X,
      ∀ w ∈ seqProductNeighborhood Q, g * w * g⁻¹ ∈ seqProductNeighborhood P := by
  have hex : ∀ r : ℕ, ∃ T' : UniformCoveringTree X,
      ∀ w ∈ T'.wordSet, g * w * g⁻¹ ∈ (P r).wordSet := by
    intro r
    rcases exists_conj_wordSet_subset g⁻¹ (P r) with ⟨T', hT'⟩
    exact ⟨T', fun w hw ↦ by simpa using hT' w hw⟩
  choose Q hQ using hex
  refine ⟨Q, fun w hw ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hw with ⟨n, hn, hw1⟩
  rcases Set.mem_iUnion.mp hw1 with ⟨π, hwπ⟩
  refine Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion.mpr ⟨π, ?_⟩⟩
  have hconj_list : ∀ (L : List (Set (FreeUniformTopologicalGroup X)))
      (x : FreeUniformTopologicalGroup X),
      x ∈ setListProd L →
      g * x * g⁻¹ ∈ setListProd (L.map fun U ↦ {y | ∃ u ∈ U, y = g * u * g⁻¹}) := by
    intro L
    induction L with
    | nil =>
        intro x hx
        simp only [List.map_nil, setListProd, Set.mem_singleton_iff] at hx ⊢
        simp [hx]
    | cons U L ih =>
        rintro x ⟨u, hu, v, hv, rfl⟩
        refine ⟨g * u * g⁻¹, ⟨u, hu, rfl⟩, g * v * g⁻¹, ih v hv, ?_⟩
        simp [mul_assoc]
  have hmem := hconj_list _ w hwπ
  refine setListProd_mono ?_ hmem
  rw [List.forall₂_iff_get]
  simp only [List.length_map, List.length_ofFn, true_and]
  intro i _ hi2
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  rintro _ ⟨u, hu, rfl⟩
  exact hQ (π ⟨i, hi2⟩).1 u hu

/-- For every sequence `P : ℕ → UniformCoveringTree X`, the set `seqProductNeighborhood P` is a
neighborhood of `1` in `FreeUniformTopologicalGroup X`. -/
theorem seqProductNeighborhood_mem_nhds_one (P : ℕ → UniformCoveringTree X) :
    seqProductNeighborhood P ∈ nhds (1 : FreeUniformTopologicalGroup X) := by
  classical
  let sets : Set (Set (FreeUniformTopologicalGroup X)) :=
    Set.range (seqProductNeighborhood (X := X))
  let B : GroupFilterBasis (FreeUniformTopologicalGroup X) :=
    { sets := sets
      nonempty := ⟨seqProductNeighborhood P, P, rfl⟩
      inter_sets := by
        rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
        let Q : ℕ → UniformCoveringTree X := fun m ↦ interTree (Q₁ m) (Q₂ m)
        refine ⟨seqProductNeighborhood Q, ⟨Q, rfl⟩, fun w hw ↦ ?_⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨n, hn, hw1⟩
        rcases Set.mem_iUnion.mp hw1 with ⟨π, hwπ⟩
        refine ⟨Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion.mpr ⟨π, ?_⟩⟩,
          Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion.mpr ⟨π, ?_⟩⟩⟩
        · refine setListProd_mono ?_ hwπ
          rw [List.forall₂_iff_get]
          simp only [List.length_ofFn, true_and]
          intro i _ _
          simp only [List.get_eq_getElem, List.getElem_ofFn]
          exact fun x hx ↦ (interTree_wordSet_subset _ _ hx).1
        · refine setListProd_mono ?_ hwπ
          rw [List.forall₂_iff_get]
          simp only [List.length_ofFn, true_and]
          intro i _ _
          simp only [List.get_eq_getElem, List.getElem_ofFn]
          exact fun x hx ↦ (interTree_wordSet_subset _ _ hx).2
      one' := by
        rintro _ ⟨Q, rfl⟩
        exact one_mem_seqProductNeighborhood Q
      mul' := by
        rintro _ ⟨Q, rfl⟩
        let R : ℕ → UniformCoveringTree X := fun m ↦ interTree (Q (2 * m)) (Q (2 * m + 1))
        refine ⟨seqProductNeighborhood R, ⟨R, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have ha' : a ∈ seqProductNeighborhood (fun m ↦ Q (2 * m)) := by
          rcases Set.mem_iUnion₂.mp ha with ⟨n, hn, ha1⟩
          rcases Set.mem_iUnion.mp ha1 with ⟨π, haπ⟩
          refine Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion.mpr ⟨π, setListProd_mono ?_ haπ⟩⟩
          rw [List.forall₂_iff_get]
          simp only [List.length_ofFn, true_and]
          intro i _ _
          simp only [List.get_eq_getElem, List.getElem_ofFn]
          exact fun x hx ↦ (interTree_wordSet_subset _ _ hx).1
        have hb' : b ∈ seqProductNeighborhood (fun m ↦ Q (2 * m + 1)) := by
          rcases Set.mem_iUnion₂.mp hb with ⟨n, hn, hb1⟩
          rcases Set.mem_iUnion.mp hb1 with ⟨π, hbπ⟩
          refine Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion.mpr ⟨π, setListProd_mono ?_ hbπ⟩⟩
          rw [List.forall₂_iff_get]
          simp only [List.length_ofFn, true_and]
          intro i _ _
          simp only [List.get_eq_getElem, List.getElem_ofFn]
          exact fun x hx ↦ (interTree_wordSet_subset _ _ hx).2
        exact seqProductNeighborhood_even_odd_mul_subset Q ha' hb'
      inv' := by
        rintro _ ⟨Q, rfl⟩
        refine ⟨seqProductNeighborhood Q, ⟨Q, rfl⟩, ?_⟩
        intro g hg
        rcases Set.mem_iUnion₂.mp hg with ⟨n, hn, hg1⟩
        rcases Set.mem_iUnion.mp hg1 with ⟨π, hgπ⟩
        let rev : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
            invFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
            left_inv := fun i ↦ Fin.ext (by dsimp; omega)
            right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
        refine Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion.mpr ⟨π * rev, ?_⟩⟩
        have hinv_list : ∀ {L : List (Set (FreeUniformTopologicalGroup X))}
            {x : FreeUniformTopologicalGroup X},
            (∀ U ∈ L, ∀ u ∈ U, u⁻¹ ∈ U) → x ∈ setListProd L → x⁻¹ ∈ setListProd L.reverse := by
          intro L
          induction L with
          | nil =>
              intro x _ hx
              simp only [List.reverse_nil, setListProd, Set.mem_singleton_iff] at hx ⊢
              simp [hx]
          | cons U L ih =>
              rintro x hsym ⟨u, hu, v, hv, rfl⟩
              rw [List.reverse_cons, mul_inv_rev]
              exact setListProd_append
                (ih (fun V hV ↦ hsym V (List.mem_cons_of_mem U hV)) hv)
                ⟨u⁻¹, hsym U List.mem_cons_self u hu, 1, Set.mem_singleton 1, (mul_one u⁻¹).symm⟩
        have hmem := hinv_list (fun U hU u hu ↦ by
          rcases List.mem_ofFn.mp hU with ⟨i, rfl⟩
          exact (Q (π i)).inv_mem_wordSet hu) hgπ
        have hrev_eq : (List.ofFn fun i : Fin n ↦ (Q (π i)).wordSet).reverse =
            (List.ofFn fun i : Fin n ↦ (Q ((π * rev) i)).wordSet) := by
          apply List.ext_getElem <;> simp [rev]
        rwa [← hrev_eq]
      conj' := by
        intro g
        rintro _ ⟨Q, rfl⟩
        rcases seqProductNeighborhood_conj_subset Q g with ⟨Q', hconj⟩
        exact ⟨seqProductNeighborhood Q', ⟨Q', rfl⟩, hconj⟩ }
  let tB : TopologicalSpace (FreeUniformTopologicalGroup X) := B.topology
  have htB : @IsTopologicalGroup (FreeUniformTopologicalGroup X) tB _ := B.isTopologicalGroup
  have hof_uc : @UniformContinuous X (FreeUniformTopologicalGroup X) _
      (@IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X) _ tB htB)
      FreeUniformTopologicalGroup.of := by
    refine Filter.tendsto_def.mpr fun s hs ↦ ?_
    rcases (@IsTopologicalGroup.mem_uniformity_twoSided_iff
      (FreeUniformTopologicalGroup X) _ tB htB s).mp hs with ⟨U, hU, hUs⟩
    have hU' : U ∈ B.toFilterBasis.filter := by
      have hnhds : @nhds (FreeUniformTopologicalGroup X) tB 1 = B.toFilterBasis.filter :=
        B.nhds_one_eq
      exact hnhds ▸ hU
    rw [FilterBasis.mem_filter_iff] at hU'
    rcases hU' with ⟨_, ⟨Q, rfl⟩, hQU⟩
    rcases (Q 0).isUniformCover_children (Q 0).nil_mem with ⟨E, hE, hcov⟩
    rcases uniformity_hasBasis_open_symmetric.mem_iff.mp hE with ⟨E', ⟨hE'mem, _, _⟩, hE'E⟩
    refine Filter.mem_of_superset hE'mem fun ⟨x, y⟩ hxy ↦ hUs ?_
    have hmem_pair : ∀ (a b : X) (hab : (a, b) ∈ E) (e : Bool),
        (signedGen e a)⁻¹ * signedGen e b ∈ seqProductNeighborhood Q := by
      intro a b hab e
      rcases hcov a with ⟨A, hAQ₀, hEA⟩
      have haA : a ∈ A := hEA (refl_mem_uniformity hE)
      have hbA : b ∈ A := hEA hab
      refine Set.mem_iUnion₂.mpr ⟨1, Nat.one_pos, Set.mem_iUnion.mpr ⟨1, ?_⟩⟩
      refine ⟨(signedGen e a)⁻¹ * signedGen e b, ?_, 1, Set.mem_singleton 1, (mul_one _).symm⟩
      refine Set.mem_iUnion₂.mpr ⟨[A], hAQ₀.2, Set.mem_iUnion₂.mpr ⟨[e], rfl, ?_⟩⟩
      exact ⟨a, haA, b, hbA, 1, Set.mem_singleton 1, by simp⟩
    have hfalse :
        FreeUniformTopologicalGroup.of y * (FreeUniformTopologicalGroup.of x)⁻¹ ∈
          seqProductNeighborhood Q := by
      have h := hmem_pair y x (hE'E (SetRel.symm E' hxy)) false
      simp only [signedGen_false, inv_inv] at h
      exact h
    exact ⟨hQU (hmem_pair x y (hE'E hxy) true), hQU hfalse⟩
  have hle : FreeUniformTopologicalGroup.instTopologicalSpace ≤ tB :=
    FreeUniformTopologicalGroup.topologicalSpace_le tB htB hof_uc
  have hmem_tB : seqProductNeighborhood P ∈ @nhds (FreeUniformTopologicalGroup X) tB 1 := by
    have hnhds : @nhds (FreeUniformTopologicalGroup X) tB 1 = B.toFilterBasis.filter :=
      B.nhds_one_eq
    rw [hnhds]
    exact B.toFilterBasis.mem_filter_of_mem ⟨P, rfl⟩
  exact nhds_mono hle hmem_tB

end TreeOperations

/-! ### Backward direction of Nickolas–Tkachenko Theorem 3.6 -/

section LocalBaseBackward

variable {X : Type u} [UniformSpace X]

private lemma exists_dyadic_nhds_one (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : Set G) (hV : V ∈ nhds (1 : G)) :
    ∃ U : ℕ → Set G,
      (∀ n, IsOpen (U n) ∧ (1 : G) ∈ U n) ∧
      U 0 ⊆ V ∧
      ∀ n, ∀ a ∈ U (n + 1), ∀ b ∈ U (n + 1), ∀ c ∈ U (n + 1), a * b * c ∈ U n := by
  have hex0 : ∃ U₀ : Set G, (IsOpen U₀ ∧ (1 : G) ∈ U₀) ∧ U₀ ⊆ V := by
    rcases mem_nhds_iff.mp hV with ⟨U₀, hU₀V, hU₀o, h1U₀⟩
    exact ⟨U₀, ⟨hU₀o, h1U₀⟩, hU₀V⟩
  have hstep : ∀ W : Set G, (IsOpen W ∧ (1 : G) ∈ W) →
      ∃ W' : Set G, (IsOpen W' ∧ (1 : G) ∈ W') ∧
        ∀ a ∈ W', ∀ b ∈ W', ∀ c ∈ W', a * b * c ∈ W := by
    intro W ⟨hWo, h1W⟩
    have hcont3 : Continuous (fun p : (G × G) × G ↦ p.1.1 * p.1.2 * p.2) :=
      ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).mul
        continuous_snd
    have hpre : (fun p : (G × G) × G ↦ p.1.1 * p.1.2 * p.2) ⁻¹' W ∈
        nhds (((1 : G), (1 : G)), (1 : G)) := by
      refine hcont3.continuousAt.preimage_mem_nhds ?_
      simpa using hWo.mem_nhds h1W
    rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨A₁₂, hA₁₂, A₃, hA₃, hsub₃⟩
    rw [Filter.mem_prod_iff] at hA₁₂
    rcases hA₁₂ with ⟨A₁, hA₁, A₂, hA₂, hsub₁₂⟩
    have hinter : A₁ ∩ A₂ ∩ A₃ ∈ nhds (1 : G) :=
      Filter.inter_mem (Filter.inter_mem hA₁ hA₂) hA₃
    rcases mem_nhds_iff.mp hinter with ⟨W', hW'sub, hW'o, h1W'⟩
    refine ⟨W', ⟨hW'o, h1W'⟩, fun a ha b hb c hc ↦ ?_⟩
    have hab : (a, b) ∈ A₁₂ := hsub₁₂ (Set.mk_mem_prod (hW'sub ha).1.1 (hW'sub hb).1.2)
    exact hsub₃ (Set.mk_mem_prod hab (hW'sub hc).2)
  choose U₀ hU₀_open hU₀V using hex0
  choose step hstep_open hstep_mul using hstep
  let seq : ℕ → {W : Set G // IsOpen W ∧ (1 : G) ∈ W} :=
    Nat.rec ⟨U₀, hU₀_open⟩ fun _ p ↦ ⟨step p.1 p.2, hstep_open p.1 p.2⟩
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2, hU₀V, fun n a ha b hb c hc ↦ ?_⟩
  exact hstep_mul (seq n).1 (seq n).2 a ha b hb c hc

private lemma perm_fin_prod_mem_of_dyadic {G : Type u} [Group G] {U : ℕ → Set G}
    (h1 : ∀ n, (1 : G) ∈ U n)
    (hstep : ∀ n, ∀ a ∈ U (n + 1), ∀ b ∈ U (n + 1), ∀ c ∈ U (n + 1), a * b * c ∈ U n)
    {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Fin n → G) (hg : ∀ i : Fin n, g i ∈ U (i.1 + 1)) :
    (List.ofFn fun i : Fin n ↦ g (π i)).prod ∈ U 0 := by
  have hmono_succ : ∀ m, U (m + 1) ⊆ U m := fun m a ha ↦ by
    simpa using hstep m a ha 1 (h1 (m + 1)) 1 (h1 (m + 1))
  have hmono : ∀ a b, a ≤ b → U b ⊆ U a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (hmono_succ _) ih
  have hstrong : ∀ (m r : ℕ) (L : List (ℕ × G)), L.length ≤ m →
      (L.map Prod.fst).Nodup →
      (∀ p ∈ L, r ≤ p.1 ∧ p.2 ∈ U (p.1 + 1)) →
      (L.map Prod.snd).prod ∈ U r := by
    intro m
    induction m with
    | zero =>
        intro r L hlen _ _
        cases L with
        | nil => exact h1 r
        | cons _ _ => simp at hlen
    | succ m ih =>
        intro r L hlen hnodup hmem
        cases L with
        | nil => exact h1 r
        | cons head tail =>
            classical
            have hne : ((head :: tail).map Prod.fst).toFinset.Nonempty := ⟨head.1, by simp⟩
            let r₀ := ((head :: tail).map Prod.fst).toFinset.min' hne
            have hr₀_mem : r₀ ∈ (head :: tail).map Prod.fst :=
              List.mem_toFinset.mp (Finset.min'_mem _ hne)
            rcases List.mem_map.mp hr₀_mem with ⟨p, hpL, hp1⟩
            rcases List.append_of_mem hpL with ⟨L₁, L₂, hsplit⟩
            rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
              at hnodup
            have hL₁_gt : ∀ q ∈ L₁, r₀ + 1 ≤ q.1 := by
              intro q hq
              have hq_mem : q.1 ∈ (head :: tail).map Prod.fst := by
                rw [hsplit]
                exact List.mem_map_of_mem (List.mem_append_left _ hq)
              have hge : r₀ ≤ q.1 := Finset.min'_le _ _ (List.mem_toFinset.mpr hq_mem)
              have hne_r : q.1 ≠ r₀ := by
                intro heq
                exact hnodup.2.2 q.1 (List.mem_map_of_mem hq) p.1 List.mem_cons_self
                  (heq.trans hp1.symm)
              omega
            have hL₂_gt : ∀ q ∈ L₂, r₀ + 1 ≤ q.1 := by
              intro q hq
              have hq_mem : q.1 ∈ (head :: tail).map Prod.fst := by
                rw [hsplit]
                exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
              have hge : r₀ ≤ q.1 := Finset.min'_le _ _ (List.mem_toFinset.mpr hq_mem)
              have hne_r : q.1 ≠ r₀ := by
                intro heq
                exact hnodup.2.1.1 ((heq.trans hp1.symm) ▸ List.mem_map_of_mem hq)
              omega
            have hlen_split : (head :: tail).length = L₁.length + (L₂.length + 1) := by
              rw [hsplit]
              simp
            have hp₁_mem : (L₁.map Prod.snd).prod ∈ U (r₀ + 1) :=
              ih (r₀ + 1) L₁ (by omega) hnodup.1 fun q hq ↦
                ⟨hL₁_gt q hq, (hmem q (by rw [hsplit]; exact List.mem_append_left _ hq)).2⟩
            have hp₂_mem : (L₂.map Prod.snd).prod ∈ U (r₀ + 1) :=
              ih (r₀ + 1) L₂ (by omega) hnodup.2.1.2 fun q hq ↦
                ⟨hL₂_gt q hq,
                  (hmem q (by
                    rw [hsplit]
                    exact List.mem_append_right _ (List.mem_cons_of_mem _ hq))).2⟩
            have hpmid : p.2 ∈ U (r₀ + 1) := by
              rw [← hp1]
              exact (hmem p hpL).2
            have hprod_r₀ : ((head :: tail).map Prod.snd).prod ∈ U r₀ := by
              rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
                ← mul_assoc]
              exact hstep r₀ _ hp₁_mem _ hpmid _ hp₂_mem
            have hr_le : r ≤ r₀ := by
              have hp_le := (hmem p hpL).1
              omega
            exact hmono r r₀ hr_le hprod_r₀
  let L : List (ℕ × G) := List.ofFn fun i : Fin n ↦ ((π i).1, g (π i))
  have hmap1 : L.map Prod.fst = List.ofFn fun i : Fin n ↦ (π i).1 := by
    apply List.ext_getElem <;> simp [L]
  have hmap2 : L.map Prod.snd = List.ofFn fun i : Fin n ↦ g (π i) := by
    apply List.ext_getElem <;> simp [L]
  rw [← hmap2]
  refine hstrong n 0 L (by simp [L]) ?_ ?_
  · rw [hmap1, List.nodup_ofFn]
    exact Fin.val_injective.comp π.injective
  · intro p hp
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    exact ⟨Nat.zero_le _, hg (π i)⟩

/-- Inductive outside-in branch invariant ensuring `signedWordSet s ε ⊆ V` for all `ε`. -/
private def IsValidBranch :
    Set (FreeUniformTopologicalGroup X) → List (Set X) → Prop
  | V, [] => IsOpen V ∧ (1 : FreeUniformTopologicalGroup X) ∈ V
  | V, A :: s =>
      ∃ (V₁ V' : Set (FreeUniformTopologicalGroup X)) (x : X),
        (IsOpen V ∧ (1 : FreeUniformTopologicalGroup X) ∈ V) ∧
        (IsOpen V₁ ∧ (1 : FreeUniformTopologicalGroup X) ∈ V₁) ∧
        (IsOpen V' ∧ (1 : FreeUniformTopologicalGroup X) ∈ V') ∧
        (∀ p ∈ V₁, ∀ q ∈ V₁, ∀ r ∈ V₁, p * q * r ∈ V) ∧
        (IsOpen A ∧ x ∈ A) ∧
        (∀ a ∈ A, ∀ e : Bool,
          (signedGen e a)⁻¹ * signedGen e x ∈ V₁ ∧
          (signedGen e x)⁻¹ * signedGen e a ∈ V₁) ∧
        (∀ z ∈ V', ∀ e : Bool, (signedGen e x)⁻¹ * z * signedGen e x ∈ V₁) ∧
        IsValidBranch V' s

private lemma isValidBranch_nonempty :
    ∀ {V : Set (FreeUniformTopologicalGroup X)} {s : List (Set X)},
      IsValidBranch V s → ∀ A ∈ s, IsOpen A ∧ A.Nonempty
  | _, [], _, _, hmem => by simp at hmem
  | _, B :: s, hbr, A, hmem => by
      rcases hbr with ⟨_, _, x, _, _, _, _, ⟨hBo, hxB⟩, _, _, hbr'⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨hBo, ⟨x, hxB⟩⟩
      · exact isValidBranch_nonempty hbr' A hmem'

private lemma isValidBranch_prefix :
    ∀ {V : Set (FreeUniformTopologicalGroup X)} {s t : List (Set X)},
      s <+: t → IsValidBranch V t → IsValidBranch V s
  | _, [], _, _, hbr => by
      cases ‹List (Set X)› with
      | nil => exact hbr
      | cons _ _ =>
          rcases hbr with ⟨_, _, _, hV, _⟩
          exact hV
  | _, _ :: _, [], hp, _ => by simp at hp
  | _, A :: s, B :: t, hp, hbr => by
      rw [List.cons_prefix_cons] at hp
      rcases hp with ⟨rfl, hp'⟩
      rcases hbr with ⟨V₁, V', x, hV, hV₁, hV', hmul, hA, hgen, hconj, hbr'⟩
      exact ⟨V₁, V', x, hV, hV₁, hV', hmul, hA, hgen, hconj, isValidBranch_prefix hp' hbr'⟩

private lemma exists_uniformCover_validStep
    {V : Set (FreeUniformTopologicalGroup X)}
    (hV : IsOpen V ∧ (1 : FreeUniformTopologicalGroup X) ∈ V) :
    IsUniformCover X
      {A : Set X | (IsOpen A ∧ A.Nonempty) ∧ IsValidBranch V [A]} := by
  have hcont3 : Continuous
      (fun p : (FreeUniformTopologicalGroup X × FreeUniformTopologicalGroup X) ×
          FreeUniformTopologicalGroup X ↦ p.1.1 * p.1.2 * p.2) :=
    ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).mul
      continuous_snd
  have hpre3 : (fun p : (FreeUniformTopologicalGroup X × FreeUniformTopologicalGroup X) ×
      FreeUniformTopologicalGroup X ↦ p.1.1 * p.1.2 * p.2) ⁻¹' V ∈
      nhds (((1 : FreeUniformTopologicalGroup X), (1 : FreeUniformTopologicalGroup X)),
        (1 : FreeUniformTopologicalGroup X)) := by
    refine hcont3.continuousAt.preimage_mem_nhds ?_
    simpa using hV.1.mem_nhds hV.2
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hpre3
  rcases hpre3 with ⟨A₁₂, hA₁₂, A₃, hA₃, hsub₃⟩
  rw [Filter.mem_prod_iff] at hA₁₂
  rcases hA₁₂ with ⟨A₁, hA₁, A₂, hA₂, hsub₁₂⟩
  rcases mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hA₁ hA₂) hA₃) with
    ⟨V₁, hV₁sub, hV₁o, h1V₁⟩
  have hmul : ∀ p ∈ V₁, ∀ q ∈ V₁, ∀ r ∈ V₁, p * q * r ∈ V := fun p hp q hq r hr ↦
    hsub₃ (Set.mk_mem_prod (hsub₁₂ (Set.mk_mem_prod (hV₁sub hp).1.1 (hV₁sub hq).1.2))
      (hV₁sub hr).2)
  have htwo : {p : FreeUniformTopologicalGroup X × FreeUniformTopologicalGroup X |
      p.1⁻¹ * p.2 ∈ V₁ ∧ p.2 * p.1⁻¹ ∈ V₁} ∈
      @uniformity (FreeUniformTopologicalGroup X)
        (IsTopologicalGroup.twoSidedUniformSpace (FreeUniformTopologicalGroup X)) :=
    (IsTopologicalGroup.mem_uniformity_twoSided_iff _).mpr ⟨V₁, hV₁o.mem_nhds h1V₁, fun _ h ↦ h⟩
  have hE₀ : {p : X × X |
      (FreeUniformTopologicalGroup.of p.1)⁻¹ * FreeUniformTopologicalGroup.of p.2 ∈ V₁ ∧
      FreeUniformTopologicalGroup.of p.2 * (FreeUniformTopologicalGroup.of p.1)⁻¹ ∈ V₁} ∈
      uniformity X :=
    Filter.tendsto_def.mp FreeUniformTopologicalGroup.uniformContinuous_of _ htwo
  rcases uniformity_hasBasis_open_symmetric.mem_iff.mp hE₀ with ⟨W, ⟨hWmem, hWo, hWsym⟩, hWE⟩
  refine ⟨W, hWmem, fun x ↦ ?_⟩
  let A : Set X := {y : X | (x, y) ∈ W}
  have hAo : IsOpen A := hWo.preimage (continuous_const.prodMk continuous_id)
  have hxA : x ∈ A := refl_mem_uniformity hWmem
  have hconj_t : Continuous (fun z : FreeUniformTopologicalGroup X ↦
      (signedGen true x)⁻¹ * z * signedGen true x) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hconj_f : Continuous (fun z : FreeUniformTopologicalGroup X ↦
      (signedGen false x)⁻¹ * z * signedGen false x) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hVt : (fun z : FreeUniformTopologicalGroup X ↦
      (signedGen true x)⁻¹ * z * signedGen true x) ⁻¹' V₁ ∈
      nhds (1 : FreeUniformTopologicalGroup X) := by
    refine hconj_t.continuousAt.preimage_mem_nhds ?_
    simpa using hV₁o.mem_nhds h1V₁
  have hVf : (fun z : FreeUniformTopologicalGroup X ↦
      (signedGen false x)⁻¹ * z * signedGen false x) ⁻¹' V₁ ∈
      nhds (1 : FreeUniformTopologicalGroup X) := by
    refine hconj_f.continuousAt.preimage_mem_nhds ?_
    simpa using hV₁o.mem_nhds h1V₁
  rcases mem_nhds_iff.mp (Filter.inter_mem hVt hVf) with ⟨V', hV'sub, hV'o, h1V'⟩
  refine ⟨A, ⟨⟨hAo, ⟨x, hxA⟩⟩, V₁, V', x, hV, ⟨hV₁o, h1V₁⟩, ⟨hV'o, h1V'⟩, hmul,
    ⟨hAo, hxA⟩, ?_, ?_, ⟨hV'o, h1V'⟩⟩, Subset.rfl⟩
  · intro a ha e
    have hxa := hWE ha
    have hax := hWE (SetRel.symm W ha)
    cases e
    · simp only [signedGen_false, inv_inv]
      exact ⟨hxa.2, hax.2⟩
    · simp only [signedGen_true]
      exact ⟨hax.1, hxa.1⟩
  · intro z hz e
    cases e
    · exact (hV'sub hz).2
    · exact (hV'sub hz).1

private lemma isValidBranch_uniformCover :
    ∀ {V : Set (FreeUniformTopologicalGroup X)} {s : List (Set X)},
      IsValidBranch V s →
      IsUniformCover X {A : Set X | (IsOpen A ∧ A.Nonempty) ∧ IsValidBranch V (s ++ [A])}
  | _, [], hbr => exists_uniformCover_validStep hbr
  | _, B :: s, hbr => by
      rcases hbr with ⟨V₁, V', x, hV, hV₁, hV', hmul, hB, hgen, hconj, hbr'⟩
      rcases isValidBranch_uniformCover hbr' with ⟨E, hE, hcov⟩
      refine ⟨E, hE, fun y ↦ ?_⟩
      rcases hcov y with ⟨A, ⟨hAo, hbrA⟩, hEA⟩
      exact ⟨A, ⟨hAo, V₁, V', x, hV, hV₁, hV', hmul, hB, hgen, hconj, hbrA⟩, hEA⟩

private lemma isValidBranch_signedWordSet_subset :
    ∀ {V : Set (FreeUniformTopologicalGroup X)} {s : List (Set X)} {ε : List Bool},
      IsValidBranch V s → ε.length = s.length → signedWordSet s ε ⊆ V
  | _, [], _, hbr, _ => by
      rintro _ hx
      simp only [signedWordSet, Set.mem_singleton_iff] at hx
      exact hx ▸ hbr.2
  | _, _ :: _, [], _, hlen => by simp at hlen
  | _, A :: s, e :: ε, hbr, hlen => by
      rcases hbr with ⟨V₁, V', x, _, _, _, hmul, _, hgen, hconj, hbr'⟩
      rintro _ ⟨a, ha, b, hb, w, hw, rfl⟩
      have hwV' : w ∈ V' :=
        isValidBranch_signedWordSet_subset hbr' (Nat.succ.inj hlen) hw
      have h1 : (signedGen e a)⁻¹ * signedGen e x ∈ V₁ := (hgen a ha e).1
      have h2 : (signedGen e x)⁻¹ * w * signedGen e x ∈ V₁ := hconj w hwV' e
      have h3 : (signedGen e x)⁻¹ * signedGen e b ∈ V₁ := (hgen b hb e).2
      have hprod := hmul _ h1 _ h2 _ h3
      have halg : ((signedGen e a)⁻¹ * signedGen e x) *
          ((signedGen e x)⁻¹ * w * signedGen e x) *
          ((signedGen e x)⁻¹ * signedGen e b) =
          (signedGen e a)⁻¹ * w * signedGen e b := by
        group
      rwa [halg] at hprod

/-- Constructive uniform covering tree builder: given an open neighborhood `V` of `1` in
`FreeUniformTopologicalGroup X`, produces `T : UniformCoveringTree X` with `T.wordSet ⊆ V`. -/
private def buildCoveringTreeOfOpenNhds
    (V : Set (FreeUniformTopologicalGroup X))
    (hV : IsOpen V ∧ (1 : FreeUniformTopologicalGroup X) ∈ V) :
    UniformCoveringTree X where
  carrier := {s : List (Set X) | IsValidBranch V s}
  nil_mem := hV
  all_open_nonempty _ hs A hA := isValidBranch_nonempty hs A hA
  prefix_closed hpref hs := isValidBranch_prefix hpref hs
  branching_uniformCover _ hs := isValidBranch_uniformCover hs

private lemma buildCoveringTreeOfOpenNhds_wordSet_subset
    (V : Set (FreeUniformTopologicalGroup X))
    (hV : IsOpen V ∧ (1 : FreeUniformTopologicalGroup X) ∈ V) :
    (buildCoveringTreeOfOpenNhds V hV).wordSet ⊆ V := by
  rintro g hg
  rcases Set.mem_iUnion₂.mp hg with ⟨s, hs, hg1⟩
  rcases Set.mem_iUnion₂.mp hg1 with ⟨ε, hlen, hg2⟩
  exact isValidBranch_signedWordSet_subset hs hlen hg2

end LocalBaseBackward

/-- Nickolas–Tkachenko local neighborhood base theorem: the family
$\Sigma = \{O_P : P \in \mathrm{UT}(X, \mathcal{U})^\omega\}$ forms a neighborhood base at the
identity in `FreeUniformTopologicalGroup X`. -/
theorem isLocalBase_one_freeUniformTopologicalGroup (X : Type u) [UniformSpace X] :
    (∀ P : ℕ → UniformCoveringTree X,
      seqProductNeighborhood P ∈ nhds (1 : FreeUniformTopologicalGroup X)) ∧
    (∀ V ∈ nhds (1 : FreeUniformTopologicalGroup X),
      ∃ P : ℕ → UniformCoveringTree X, seqProductNeighborhood P ⊆ V) := by
  refine ⟨seqProductNeighborhood_mem_nhds_one, fun V hV ↦ ?_⟩
  rcases exists_dyadic_nhds_one (FreeUniformTopologicalGroup X) V hV with
    ⟨U, hU_open, hU₀V, hU_step⟩
  let P : ℕ → UniformCoveringTree X := fun m ↦
    buildCoveringTreeOfOpenNhds (U (m + 1)) (hU_open (m + 1))
  refine ⟨P, fun g hg ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hg with ⟨n, hn, hg1⟩
  rcases Set.mem_iUnion.mp hg1 with ⟨π, hgπ⟩
  rcases setListProd_ofFn_mem hgπ with ⟨f, rfl⟩
  have hprod := perm_fin_prod_mem_of_dyadic (fun m ↦ (hU_open m).2) hU_step π
    (fun i : Fin n ↦ (f (π.symm i)).1) fun i ↦ by
      have hmem : (f (π.symm i)).1 ∈ (P (π (π.symm i)).1).wordSet := (f (π.symm i)).2
      simp only [Equiv.apply_symm_apply] at hmem
      exact buildCoveringTreeOfOpenNhds_wordSet_subset (U (i.1 + 1)) (hU_open (i.1 + 1)) hmem
  have heq : (List.ofFn fun i : Fin n ↦ (f (π.symm (π i))).1) =
      (List.ofFn fun i : Fin n ↦ (f i).1) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.getElem_ofFn]
      have hi : π.symm (π ⟨idx, by simpa using h2⟩) = ⟨idx, by simpa using h2⟩ :=
        Equiv.symm_apply_apply π _
      exact congrArg (fun j : Fin n ↦ (f j).1) hi
  rw [heq] at hprod
  exact hU₀V hprod

end Papers.arxiv_2605_25445
