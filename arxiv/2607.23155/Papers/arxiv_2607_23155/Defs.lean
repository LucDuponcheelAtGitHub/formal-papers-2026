module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.ZMod.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Eternal Vertex Cover on Halin Graphs

This module defines the fundamental objects of Babu, Ghosal, and Simoes,
*Eternal Vertex Cover Problem on Halin Graphs* (`arXiv:2607.23155`, Sections 1–2):

* **Vertex cover number** `mvc G`: bridged directly to Mathlib's `SimpleGraph.IsVertexCover`
  and `SimpleGraph.vertexCoverNum`.
* **Eternal vertex cover** (all-guards-move, at most one guard per vertex): single-round
  defense `CanDefend`, eternal vertex cover classes `IsEternalVertexCoverClass`, eternal
  vertex cover configurations `IsEternalVertexCoverConfig`, infinite-round attacker–defender
  strategies `HasDefenseStrategy`, and the eternal vertex cover number `evc` / `evcNat`.
* **Asymptotic ratio parameter** `rho ℱ`: defined on unlabeled finite simple graphs
  `UnlabeledGraph` (`Σ n, SimpleGraph (Fin n)` modulo graph isomorphism).
* **Halin graphs and caterpillar Halin graphs**: `HalinGraph` pairs a finite tree `T` with no
  degree-2 vertices and at least one internal vertex, a combinatorial planar embedding
  `rot : SimpleGraph.PlanarRotation T`, and the outer cycle `C` connecting the leaves of `T` in
  the exact anticlockwise cyclic order induced by the unique face boundary `rot.facePerm`.
  `IsFanCenter` and `CaterpillarHalinGraph` formalize fans and caterpillar Halin graphs.
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-! ### 1. Vertex Cover Number (`mvc`) -/

section VertexCover

variable {V W : Type*}

/-- The vertex cover number `mvc(G)` of a finite simple graph, defined as the natural-number
value of Mathlib's `SimpleGraph.vertexCoverNum G`. -/
noncomputable def mvc (G : SimpleGraph V) : ℕ :=
  G.vertexCoverNum.toNat

/-- For a finite graph, casting `mvc G` back to `ℕ∞` recovers `G.vertexCoverNum`. -/
theorem coe_mvc [Finite V] (G : SimpleGraph V) : (mvc G : ℕ∞) = G.vertexCoverNum :=
  ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite

/-- `mvc G` is at most the cardinality of any vertex cover `c`. -/
theorem mvc_le_card [Finite V] {G : SimpleGraph V} {c : Finset V}
    (hc : G.IsVertexCover (c : Set V)) : mvc G ≤ c.card := by
  have h := hc.vertexCoverNum_le
  rw [← coe_mvc, Set.encard_coe_eq_coe_finsetCard] at h
  exact Nat.cast_le.mp h

/-- `mvc G` is at most the `encard` of any vertex cover `c`. -/
theorem coe_mvc_le_encard [Finite V] {G : SimpleGraph V} {c : Set V}
    (hc : G.IsVertexCover c) : (mvc G : ℕ∞) ≤ c.encard := by
  rw [coe_mvc]
  exact hc.vertexCoverNum_le

/-- Every finite graph has a minimum vertex cover achieving `mvc G`. -/
theorem exists_isVertexCover_card_eq_mvc [Finite V] (G : SimpleGraph V) :
    ∃ c : Finset V, G.IsVertexCover (c : Set V) ∧ c.card = mvc G := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
  refine ⟨s.toFinset, ?_, ?_⟩
  · simpa using hs_vc
  · have h1 : ((s.toFinset.card : ℕ) : ℕ∞) = (mvc G : ℕ∞) := by
      rw [coe_mvc, ← hs_card, ← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    exact Nat.cast_injective h1

/-- `mvc` is invariant under graph isomorphism. -/
theorem mvc_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    mvc G = mvc H := by
  simp [mvc, SimpleGraph.vertexCoverNum_congr e]

/-- `mvc` is monotone with respect to subgraph inclusion. -/
theorem mvc_mono [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') : mvc G ≤ mvc G' := by
  have h1 : (mvc G : ℕ∞) ≤ (mvc G' : ℕ∞) := by
    rw [coe_mvc, coe_mvc]
    exact SimpleGraph.vertexCoverNum_mono h
  exact Nat.cast_le.mp h1

/-- If `G` has at least one edge, then `1 ≤ mvc G`. -/
theorem one_le_mvc_of_adj [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    1 ≤ mvc G := by
  obtain ⟨c, hvc, hcard⟩ := exists_isVertexCover_card_eq_mvc G
  rw [← hcard]
  rcases hvc h with hu | hv
  · exact Finset.card_pos.mpr ⟨u, hu⟩
  · exact Finset.card_pos.mpr ⟨v, hv⟩

end VertexCover

/-! ### 2. Eternal Vertex Cover (`CanDefend`, `IsEternalVertexCoverClass`, `evc`) -/

section EternalVertexCover

variable {V W : Type*}

/-- A valid single-round guard reconfiguration from configuration `C₁` to `C₂` defending an
attack on edge `{u, v}` in the standard all-guards-move model (at most one guard per vertex):
there is an injection `f` on `C₁` with image `C₂` such that every guard either stays in place
or moves along an incident edge, and a guard traverses the attacked edge `u ↔ v`. -/
def CanDefend (G : SimpleGraph V) (C₁ C₂ : Set V) (u v : V) : Prop :=
  ∃ f : V → V,
    Set.InjOn f C₁ ∧
    f '' C₁ = C₂ ∧
    (∀ w ∈ C₁, f w = w ∨ G.Adj w (f w)) ∧
    ((u ∈ C₁ ∧ f u = v) ∨ (v ∈ C₁ ∧ f v = u))

/-- Characterization of `CanDefend`. -/
theorem canDefend_iff {G : SimpleGraph V} {C₁ C₂ : Set V} {u v : V} :
    CanDefend G C₁ C₂ u v ↔
      ∃ f : V → V,
        Set.InjOn f C₁ ∧
        f '' C₁ = C₂ ∧
        (∀ w ∈ C₁, f w = w ∨ G.Adj w (f w)) ∧
        ((u ∈ C₁ ∧ f u = v) ∨ (v ∈ C₁ ∧ f v = u)) := Iff.rfl

/-- Symmetry of `CanDefend` in the endpoints of the attacked edge. -/
theorem CanDefend.symm {G : SimpleGraph V} {C₁ C₂ : Set V} {u v : V}
    (h : CanDefend G C₁ C₂ u v) : CanDefend G C₁ C₂ v u := by
  rcases h with ⟨f, hinj, himg, hmove, hdef⟩
  exact ⟨f, hinj, himg, hmove, hdef.symm⟩

/-- Guard reconfiguration preserves configuration cardinality. -/
theorem CanDefend.encard_eq {G : SimpleGraph V} {C₁ C₂ : Set V} {u v : V}
    (h : CanDefend G C₁ C₂ u v) : C₁.encard = C₂.encard := by
  rcases h with ⟨f, hinj, rfl, _, _⟩
  exact (hinj.encard_image).symm

/-- If both endpoints of an edge `u v` are occupied in `C`, swapping the two guards defends
the attack while remaining in configuration `C`. -/
theorem canDefend_self_of_mem_both {G : SimpleGraph V} {C : Set V} {u v : V}
    (hadj : G.Adj u v) (hu : u ∈ C) (hv : v ∈ C) : CanDefend G C C u v := by
  classical
  refine ⟨Equiv.swap u v, (Equiv.swap u v).injective.injOn, ?_, ?_, Or.inl ⟨hu, by simp⟩⟩
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxu : x = u
      · subst hxu; simpa using hv
      · by_cases hxv : x = v
        · subst hxv; simpa using hu
        · simpa [Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx
    · intro hw
      refine ⟨Equiv.swap u v w, ?_, by simp⟩
      by_cases hwu : w = u
      · subst hwu; simpa using hv
      · by_cases hwv : w = v
        · subst hwv; simpa using hu
        · simpa [Equiv.swap_apply_of_ne_of_ne hwu hwv] using hw
  · intro w _
    by_cases hwu : w = u
    · subst hwu; exact Or.inr (by simpa using hadj)
    · by_cases hwv : w = v
      · subst hwv; exact Or.inr (by simpa using hadj.symm)
      · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hwu hwv)

/-- Transport of `CanDefend` along a graph isomorphism. -/
theorem canDefend_image_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {C₁ C₂ : Set V} {u v : V} (h : CanDefend G C₁ C₂ u v) :
    CanDefend H (e '' C₁) (e '' C₂) (e u) (e v) := by
  rcases h with ⟨f, hinj, himg, hmove, hdef⟩
  refine ⟨fun y ↦ e (f (e.symm y)), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    simp only [RelIso.symm_apply_apply] at hab
    exact congrArg e (hinj ha' hb' (e.injective hab))
  · rw [← himg]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [RelIso.symm_apply_apply]
    rcases hmove x hx with heq | hadj
    · exact Or.inl (congrArg e heq)
    · exact Or.inr (e.map_rel_iff.mpr hadj)
  · rcases hdef with ⟨hu, hfu⟩ | ⟨hv, hfv⟩
    · exact Or.inl ⟨⟨u, hu, rfl⟩, by simp [hfu]⟩
    · exact Or.inr ⟨⟨v, hv, rfl⟩, by simp [hfv]⟩

/-- An *eternal vertex cover class* of `G` is a nonempty family `𝒞` of equal-size vertex covers
closed under defending every edge attack. -/
def IsEternalVertexCoverClass (G : SimpleGraph V) (𝒞 : Set (Set V)) : Prop :=
  𝒞.Nonempty ∧
  (∀ C ∈ 𝒞, G.IsVertexCover C) ∧
  (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁.encard = C₂.encard) ∧
  (∀ C ∈ 𝒞, ∀ u v : V, G.Adj u v → ∃ C' ∈ 𝒞, CanDefend G C C' u v)

/-- Characterization of `IsEternalVertexCoverClass`. -/
theorem isEternalVertexCoverClass_iff {G : SimpleGraph V} {𝒞 : Set (Set V)} :
    IsEternalVertexCoverClass G 𝒞 ↔
      𝒞.Nonempty ∧
      (∀ C ∈ 𝒞, G.IsVertexCover C) ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁.encard = C₂.encard) ∧
      (∀ C ∈ 𝒞, ∀ u v : V, G.Adj u v → ∃ C' ∈ 𝒞, CanDefend G C C' u v) := Iff.rfl

/-- `𝒞` is an eternal vertex cover class of `G` of size `k`. -/
def IsEternalVertexCoverClassOfSize (G : SimpleGraph V) (k : ℕ∞) (𝒞 : Set (Set V)) : Prop :=
  IsEternalVertexCoverClass G 𝒞 ∧ ∀ C ∈ 𝒞, C.encard = k

/-- Characterization of `IsEternalVertexCoverClassOfSize`. -/
theorem isEternalVertexCoverClassOfSize_iff {G : SimpleGraph V} {k : ℕ∞} {𝒞 : Set (Set V)} :
    IsEternalVertexCoverClassOfSize G k 𝒞 ↔
      IsEternalVertexCoverClass G 𝒞 ∧ ∀ C ∈ 𝒞, C.encard = k := Iff.rfl

/-- A configuration `C` is an *eternal vertex cover configuration* of `G` if it belongs to
some eternal vertex cover class of `G`. -/
def IsEternalVertexCoverConfig (G : SimpleGraph V) (C : Set V) : Prop :=
  ∃ 𝒞 : Set (Set V), IsEternalVertexCoverClass G 𝒞 ∧ C ∈ 𝒞

/-- Characterization of `IsEternalVertexCoverConfig`. -/
theorem isEternalVertexCoverConfig_iff {G : SimpleGraph V} {C : Set V} :
    IsEternalVertexCoverConfig G C ↔
      ∃ 𝒞 : Set (Set V), IsEternalVertexCoverClass G 𝒞 ∧ C ∈ 𝒞 := Iff.rfl

/-- Every eternal vertex cover configuration is a vertex cover. -/
theorem IsEternalVertexCoverConfig.isVertexCover {G : SimpleGraph V} {C : Set V}
    (h : IsEternalVertexCoverConfig G C) : G.IsVertexCover C := by
  rcases h with ⟨𝒞, h𝒞, hmem⟩
  exact h𝒞.2.1 C hmem

/-- Every eternal vertex cover configuration can defend any edge attack into another eternal
vertex cover configuration. -/
theorem IsEternalVertexCoverConfig.canDefend {G : SimpleGraph V} {C : Set V}
    (h : IsEternalVertexCoverConfig G C) {u v : V} (hadj : G.Adj u v) :
    ∃ C', IsEternalVertexCoverConfig G C' ∧ CanDefend G C C' u v := by
  rcases h with ⟨𝒞, h𝒞, hmem⟩
  obtain ⟨C', hC'mem, hdef⟩ := h𝒞.2.2.2 C hmem u v hadj
  exact ⟨C', ⟨𝒞, h𝒞, hC'mem⟩, hdef⟩

/-- Explicit infinite-round attacker–defender game: `HasDefenseStrategy G k` holds if the
defender chooses an initial configuration `C₀` of size `k` and a history-dependent response
strategy `σ` that defends every finite prefix of edge attacks. -/
def HasDefenseStrategy (G : SimpleGraph V) (k : ℕ∞) : Prop :=
  ∃ σ : List (V × V) → Set V,
    (σ []).encard = k ∧
    (∀ hist : List (V × V), (∀ e ∈ hist, G.Adj e.1 e.2) → G.IsVertexCover (σ hist)) ∧
    (∀ hist : List (V × V), (∀ e ∈ hist, G.Adj e.1 e.2) →
      ∀ u v : V, G.Adj u v → CanDefend G (σ hist) (σ (hist ++ [(u, v)])) u v)

/-- Equivalence between the infinite-round game definition (`HasDefenseStrategy G k`) and the
existence of an eternal vertex cover class of size `k`. -/
theorem hasDefenseStrategy_iff_exists_class (G : SimpleGraph V) (k : ℕ∞) :
    HasDefenseStrategy G k ↔ ∃ 𝒞, IsEternalVertexCoverClassOfSize G k 𝒞 := by
  constructor
  · rintro ⟨σ, hcard0, hvc, hstep⟩
    let valid : List (V × V) → Prop := fun hist ↦ ∀ e ∈ hist, G.Adj e.1 e.2
    have hcard : ∀ hist, valid hist → (σ hist).encard = k := by
      intro hist
      induction hist using List.reverseRecOn with
      | nil => intro _; exact hcard0
      | append_singleton l e ih =>
        intro hv
        have hvl : valid l := fun x hx ↦ hv x (List.mem_append_left _ hx)
        have hve : G.Adj e.1 e.2 := hv e (by simp)
        rw [← (hstep l hvl e.1 e.2 hve).encard_eq]
        exact ih hvl
    refine ⟨{ C | ∃ hist, valid hist ∧ σ hist = C },
      ⟨⟨σ [], ⟨[], fun _ h ↦ by simp at h, rfl⟩⟩, ?_, ?_, ?_⟩, ?_⟩
    · rintro C ⟨hist, hv, rfl⟩
      exact hvc hist hv
    · rintro C₁ ⟨h₁, hv₁, rfl⟩ C₂ ⟨h₂, hv₂, rfl⟩
      rw [hcard h₁ hv₁, hcard h₂ hv₂]
    · rintro C ⟨hist, hv, rfl⟩ u v hadj
      refine ⟨σ (hist ++ [(u, v)]), ⟨hist ++ [(u, v)], ?_, rfl⟩, hstep hist hv u v hadj⟩
      intro e he
      rcases List.mem_append.mp he with hl | hr
      · exact hv e hl
      · simp only [List.mem_singleton] at hr
        subst hr; exact hadj
    · rintro C ⟨hist, hv, rfl⟩
      exact hcard hist hv
  · rintro ⟨𝒞, ⟨⟨C₀, hC₀⟩, hvc, _, hdef⟩, hcard⟩
    classical
    let step : Set V → V × V → Set V := fun C e ↦
      if h : C ∈ 𝒞 ∧ G.Adj e.1 e.2 then (hdef C h.1 e.1 e.2 h.2).choose else C
    let σ : List (V × V) → Set V := List.foldl step C₀
    have hσ_append : ∀ l e, σ (l ++ [e]) = step (σ l) e := fun l e ↦ by
      simp [σ]
    have hmem : ∀ hist, (∀ e ∈ hist, G.Adj e.1 e.2) → σ hist ∈ 𝒞 := by
      intro hist
      induction hist using List.reverseRecOn with
      | nil => intro _; exact hC₀
      | append_singleton l e ih =>
        intro hv
        have hvl : ∀ x ∈ l, G.Adj x.1 x.2 := fun x hx ↦ hv x (List.mem_append_left _ hx)
        have hve : G.Adj e.1 e.2 := hv e (by simp)
        have hl := ih hvl
        rw [hσ_append]
        simp only [step, hl, hve, and_self, ↓reduceDIte]
        exact (hdef (σ l) hl e.1 e.2 hve).choose_spec.1
    refine ⟨σ, hcard C₀ hC₀, fun hist hv ↦ hvc _ (hmem hist hv), fun hist hv u v hadj ↦ ?_⟩
    have hl := hmem hist hv
    rw [hσ_append]
    simp only [step, hl, hadj, and_self, ↓reduceDIte]
    exact (hdef (σ hist) hl u v hadj).choose_spec.2

/-- The singleton `{Set.univ}` is always an eternal vertex cover class. -/
theorem isEternalVertexCoverClass_univ (G : SimpleGraph V) :
    IsEternalVertexCoverClass G {Set.univ} := by
  refine ⟨⟨Set.univ, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ rfl; exact SimpleGraph.isVertexCover_univ
  · rintro _ rfl _ rfl; rfl
  · rintro _ rfl u v hadj
    exact ⟨Set.univ, rfl, canDefend_self_of_mem_both hadj (Set.mem_univ u) (Set.mem_univ v)⟩

/-- Helper lemma to verify that a two-configuration class `{C₁, C₂}` is an eternal vertex cover
class: it suffices to check vertex cover, equal cardinality, and defense of every edge with an
unoccupied endpoint from `C₁` and from `C₂`. -/
theorem isEternalVertexCoverClass_pair {G : SimpleGraph V} {C₁ C₂ : Set V}
    (hvc₁ : G.IsVertexCover C₁) (hvc₂ : G.IsVertexCover C₂)
    (hcard : C₁.encard = C₂.encard)
    (hdef₁ : ∀ u v, G.Adj u v → (u ∉ C₁ ∨ v ∉ C₁) → CanDefend G C₁ C₂ u v)
    (hdef₂ : ∀ u v, G.Adj u v → (u ∉ C₂ ∨ v ∉ C₂) → CanDefend G C₂ C₁ u v) :
    IsEternalVertexCoverClass G {C₁, C₂} := by
  refine ⟨⟨C₁, Set.mem_insert C₁ {C₂}⟩, ?_, ?_, ?_⟩
  · rintro C (hC | hC)
    · rw [hC]; exact hvc₁
    · rw [Set.mem_singleton_iff.mp hC]; exact hvc₂
  · rintro A (hA | hA) B (hB | hB)
    · rw [hA, hB]
    · rw [hA, Set.mem_singleton_iff.mp hB]; exact hcard
    · rw [Set.mem_singleton_iff.mp hA, hB]; exact hcard.symm
    · rw [Set.mem_singleton_iff.mp hA, Set.mem_singleton_iff.mp hB]
  · rintro C (hC | hC) u v hadj
    · rw [hC]
      by_cases hboth : u ∈ C₁ ∧ v ∈ C₁
      · exact ⟨C₁, Set.mem_insert C₁ {C₂}, canDefend_self_of_mem_both hadj hboth.1 hboth.2⟩
      · have hunocc : u ∉ C₁ ∨ v ∉ C₁ := by tauto
        exact ⟨C₂, Set.mem_insert_of_mem C₁ rfl, hdef₁ u v hadj hunocc⟩
    · rw [Set.mem_singleton_iff.mp hC]
      by_cases hboth : u ∈ C₂ ∧ v ∈ C₂
      · exact ⟨C₂, Set.mem_insert_of_mem C₁ rfl, canDefend_self_of_mem_both hadj hboth.1 hboth.2⟩
      · have hunocc : u ∉ C₂ ∨ v ∉ C₂ := by tauto
        exact ⟨C₁, Set.mem_insert C₁ {C₂}, hdef₂ u v hadj hunocc⟩

/-- The eternal vertex cover number `evc(G)` as an extended natural number. -/
noncomputable def evc (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ∞) (_ : ∃ 𝒞, IsEternalVertexCoverClassOfSize G k 𝒞), k

/-- Natural-number eternal vertex cover number `evc(G)` for finite graphs. -/
noncomputable def evcNat (G : SimpleGraph V) : ℕ :=
  (evc G).toNat

/-- Upper bound on `evc G` from any eternal vertex cover class of size `k`. -/
theorem evc_le_of_class {G : SimpleGraph V} {k : ℕ∞} {𝒞 : Set (Set V)}
    (h : IsEternalVertexCoverClassOfSize G k 𝒞) : evc G ≤ k :=
  iInf₂_le k ⟨𝒞, h⟩

/-- `evc G` is at most the total number of vertices. -/
theorem evc_le_card (G : SimpleGraph V) : evc G ≤ ENat.card V := by
  refine evc_le_of_class ⟨isEternalVertexCoverClass_univ G, ?_⟩
  rintro _ rfl
  exact Set.encard_univ V

/-- For a finite graph, `evc G ≠ ⊤`. -/
theorem evc_ne_top [Finite V] (G : SimpleGraph V) : evc G ≠ ⊤ := by
  have htop : ENat.card V ≠ ⊤ := by
    rw [ENat.card_eq_coe_natCard]
    exact ENat.natCast_ne_top _
  exact ne_top_of_le_ne_top htop (evc_le_card G)

/-- For a finite graph, casting `evcNat G` back to `ℕ∞` recovers `evc G`. -/
theorem coe_evcNat [Finite V] (G : SimpleGraph V) : (evcNat G : ℕ∞) = evc G :=
  ENat.natCast_toNat (evc_ne_top G)

/-- `G.vertexCoverNum ≤ evc G`. -/
theorem vertexCoverNum_le_evc (G : SimpleGraph V) : G.vertexCoverNum ≤ evc G := by
  refine le_iInf₂ fun k ⟨𝒞, h𝒞, hcard⟩ ↦ ?_
  obtain ⟨C, hC⟩ := h𝒞.1
  calc G.vertexCoverNum ≤ C.encard := (h𝒞.2.1 C hC).vertexCoverNum_le
    _ = k := hcard C hC

/-- For a finite graph, `mvc G ≤ evcNat G`. -/
theorem mvc_le_evcNat [Finite V] (G : SimpleGraph V) : mvc G ≤ evcNat G := by
  have h : (mvc G : ℕ∞) ≤ (evcNat G : ℕ∞) := by
    rw [coe_mvc, coe_evcNat]
    exact vertexCoverNum_le_evc G
  exact Nat.cast_le.mp h

/-- For a finite graph, there exists an eternal vertex cover class achieving `evcNat G`. -/
theorem exists_eternalVertexCoverClass_evcNat [Finite V] (G : SimpleGraph V) :
    ∃ 𝒞, IsEternalVertexCoverClassOfSize G (evcNat G) 𝒞 := by
  have hmem := Nat.sInf_mem (s := { n : ℕ | ∃ 𝒞, IsEternalVertexCoverClassOfSize G n 𝒞 })
    ⟨Nat.card V, {Set.univ}, isEternalVertexCoverClass_univ G, fun _ h ↦ by
      rw [Set.mem_singleton_iff.mp h, Set.encard_univ, ENat.card_eq_coe_natCard]⟩
  set m := sInf { n : ℕ | ∃ 𝒞, IsEternalVertexCoverClassOfSize G n 𝒞 }
  have hm_eq : m = evcNat G := by
    apply le_antisymm
    · have hle : (m : ℕ∞) ≤ evc G := by
        refine le_iInf₂ fun k ⟨𝒞, h𝒞⟩ ↦ ?_
        cases k with
        | top => exact le_top
        | coe n =>
          exact Nat.cast_le.mpr (Nat.sInf_le ⟨𝒞, h𝒞⟩)
      rw [← coe_evcNat] at hle
      exact Nat.cast_le.mp hle
    · have hle : evc G ≤ (m : ℕ∞) := by
        rcases hmem with ⟨𝒞, h𝒞⟩
        exact evc_le_of_class h𝒞
      rw [← coe_evcNat] at hle
      exact Nat.cast_le.mp hle
  rw [← hm_eq]
  exact hmem

/-- Every eternal vertex cover class of size `k` bounds `evcNat G ≤ k`. -/
theorem evcNat_le_of_class [Finite V] {G : SimpleGraph V} {k : ℕ} {𝒞 : Set (Set V)}
    (h : IsEternalVertexCoverClassOfSize G k 𝒞) : evcNat G ≤ k := by
  have hle : (evcNat G : ℕ∞) ≤ (k : ℕ∞) := by
    rw [coe_evcNat]
    exact evc_le_of_class h
  exact Nat.cast_le.mp hle

/-- Lower bound on `evcNat G`: if every eternal vertex cover configuration has `encard ≥ m`,
then `m ≤ evcNat G`. -/
theorem le_evcNat_of_forall_config [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : ∀ C : Set V, IsEternalVertexCoverConfig G C → (m : ℕ∞) ≤ C.encard) :
    m ≤ evcNat G := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_eternalVertexCoverClass_evcNat G
  obtain ⟨C, hC⟩ := h𝒞.1
  have h1 := h C ⟨𝒞, h𝒞, hC⟩
  rw [hcard C hC] at h1
  exact Nat.cast_le.mp h1

/-- Transport an eternal vertex cover class along a graph isomorphism. -/
theorem isEternalVertexCoverClass_image_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {𝒞 : Set (Set V)} (h𝒞 : IsEternalVertexCoverClass G 𝒞) :
    IsEternalVertexCoverClass H ((fun C ↦ e '' C) '' 𝒞) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h𝒞.1
    exact ⟨e '' C, C, hC, rfl⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact (SimpleGraph.isVertexCover_image_iso e).mpr (h𝒞.2.1 C hC)
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
    rw [e.injective.encard_image, e.injective.encard_image]
    exact h𝒞.2.2.1 C₁ hC₁ C₂ hC₂
  · rintro _ ⟨C, hC, rfl⟩ u v hadj
    have hadj' : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr hadj
    obtain ⟨C', hC', hdef⟩ := h𝒞.2.2.2 C hC (e.symm u) (e.symm v) hadj'
    refine ⟨e '' C', ⟨C', hC', rfl⟩, ?_⟩
    simpa using canDefend_image_iso e hdef

/-- `evc` is invariant under graph isomorphism. -/
theorem evc_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    evc G = evc H := by
  apply le_antisymm
  · refine le_iInf₂ fun k ⟨𝒞, h𝒞, hcard⟩ ↦ evc_le_of_class
      ⟨isEternalVertexCoverClass_image_iso e.symm h𝒞, ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    rw [e.symm.injective.encard_image]
    exact hcard C hC
  · refine le_iInf₂ fun k ⟨𝒞, h𝒞, hcard⟩ ↦ evc_le_of_class
      ⟨isEternalVertexCoverClass_image_iso e h𝒞, ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    rw [e.injective.encard_image]
    exact hcard C hC

/-- `evcNat` is invariant under graph isomorphism. -/
theorem evcNat_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    evcNat G = evcNat H := by
  simp [evcNat, evc_congr e]

end EternalVertexCover

/-! ### 3. Unlabeled Finite Simple Graphs and the Asymptotic Parameter `ρ(ℱ)` -/

section AsymptoticRatio

/-- A finite simple graph on canonical vertex set `Fin n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Graph isomorphism as an equivalence relation on `FinGraph`. -/
def finGraphIsoSetoid : Setoid FinGraph where
  r G H := Nonempty (G.2 ≃g H.2)
  iseqv :=
    ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Unlabeled finite simple graphs (`FinGraph` modulo graph isomorphism). -/
abbrev UnlabeledGraph : Type := Quotient finGraphIsoSetoid

/-- Canonical class of a finite simple graph in `UnlabeledGraph`. -/
noncomputable def toUnlabeled {V : Type*} [Fintype V] (G : SimpleGraph V) : UnlabeledGraph :=
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  Quotient.mk finGraphIsoSetoid ⟨Fintype.card V, G.map e.toEmbedding⟩

/-- Two isomorphic finite graphs have the same unlabeled class. -/
theorem toUnlabeled_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    toUnlabeled G = toUnlabeled H := by
  apply Quotient.sound
  let eV := Fintype.equivFin V
  let eW := Fintype.equivFin W
  have isoG : G ≃g G.map eV.toEmbedding := SimpleGraph.Iso.map eV G
  have isoH : H ≃g H.map eW.toEmbedding := SimpleGraph.Iso.map eW H
  exact ⟨isoG.symm.trans (e.trans isoH)⟩

/-- Order (number of vertices) of an unlabeled graph. -/
def UnlabeledGraph.order : UnlabeledGraph → ℕ :=
  Quotient.lift (fun G : FinGraph ↦ G.1) fun _ _ ⟨e⟩ ↦ by
    simpa using Fintype.card_congr e.toEquiv

/-- Vertex cover number of an unlabeled graph. -/
noncomputable def UnlabeledGraph.mvc : UnlabeledGraph → ℕ :=
  Quotient.lift (fun G : FinGraph ↦ Papers.arxiv_2607_23155.mvc G.2) fun _ _ ⟨e⟩ ↦
    mvc_congr e

/-- Eternal vertex cover number of an unlabeled graph. -/
noncomputable def UnlabeledGraph.evc : UnlabeledGraph → ℕ :=
  Quotient.lift (fun G : FinGraph ↦ evcNat G.2) fun _ _ ⟨e⟩ ↦
    evcNat_congr e

/-- `toUnlabeled G` has order `Fintype.card V`. -/
theorem UnlabeledGraph.order_toUnlabeled {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toUnlabeled G).order = Fintype.card V := by
  rfl

/-- `toUnlabeled G` has vertex cover number `mvc G`. -/
theorem UnlabeledGraph.mvc_toUnlabeled {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toUnlabeled G).mvc = Papers.arxiv_2607_23155.mvc G := by
  change Papers.arxiv_2607_23155.mvc (G.map (Fintype.equivFin V).toEmbedding) = _
  exact (mvc_congr (SimpleGraph.Iso.map (Fintype.equivFin V) G)).symm

/-- `toUnlabeled G` has eternal vertex cover number `evcNat G`. -/
theorem UnlabeledGraph.evc_toUnlabeled {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toUnlabeled G).evc = evcNat G := by
  change evcNat (G.map (Fintype.equivFin V).toEmbedding) = _
  exact (evcNat_congr (SimpleGraph.Iso.map (Fintype.equivFin V) G)).symm

/-- Order of a quotient representative `⟦G⟧`. -/
theorem UnlabeledGraph.order_mk (G : FinGraph) :
    UnlabeledGraph.order (Quotient.mk finGraphIsoSetoid G) = G.1 := by rfl

/-- Vertex cover number of a quotient representative `⟦G⟧`. -/
theorem UnlabeledGraph.mvc_mk (G : FinGraph) :
    UnlabeledGraph.mvc (Quotient.mk finGraphIsoSetoid G) =
      Papers.arxiv_2607_23155.mvc G.2 := by rfl

/-- Eternal vertex cover number of a quotient representative `⟦G⟧`. -/
theorem UnlabeledGraph.evc_mk (G : FinGraph) :
    UnlabeledGraph.evc (Quotient.mk finGraphIsoSetoid G) = evcNat G.2 := by rfl

/-- The asymptotic ratio parameter `ρ(ℱ)` for a family of unlabeled graphs (Section 1):
`ρ(ℱ) = sup { r ∈ ℝ | for infinitely many G ∈ ℱ, evc(G) / mvc(G) ≥ r }`.
The guard `0 < G.mvc` avoids division by zero on edgeless graphs. -/
noncomputable def rho (ℱ : Set UnlabeledGraph) : ℝ :=
  sSup { r : ℝ | Set.Infinite { G ∈ ℱ | 0 < G.mvc ∧ (G.evc : ℝ) / (G.mvc : ℝ) ≥ r } }

/-- Upper bound on `rho ℱ`: if every graph in `ℱ` with `0 < G.mvc` satisfies
`G.evc / G.mvc ≤ c` (`0 ≤ c`), then `rho ℱ ≤ c`. -/
theorem rho_le_of_forall_ratio_le {ℱ : Set UnlabeledGraph} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ G ∈ ℱ, 0 < G.mvc → (G.evc : ℝ) / (G.mvc : ℝ) ≤ c) : rho ℱ ≤ c := by
  apply Real.sSup_le _ hc
  intro r hr
  obtain ⟨G, hGmem, hpos, hge⟩ := hr.nonempty
  exact hge.trans (h G hGmem hpos)

/-- Lower bound on `rho ℱ`: if the ratio set is bounded above and for every `r < c` infinitely
many graphs in `ℱ` have `0 < G.mvc` and `r ≤ G.evc / G.mvc`, then `c ≤ rho ℱ`. -/
theorem le_rho_of_forall_lt {ℱ : Set UnlabeledGraph} {c B : ℝ}
    (hB : ∀ G ∈ ℱ, 0 < G.mvc → (G.evc : ℝ) / (G.mvc : ℝ) ≤ B)
    (h : ∀ r : ℝ, r < c → Set.Infinite { G ∈ ℱ | 0 < G.mvc ∧ (G.evc : ℝ) / (G.mvc : ℝ) ≥ r }) :
    c ≤ rho ℱ := by
  let S : Set ℝ := { r : ℝ | Set.Infinite { G ∈ ℱ | 0 < G.mvc ∧ (G.evc : ℝ) / (G.mvc : ℝ) ≥ r } }
  have hS_ne : S.Nonempty := ⟨c - 1, h (c - 1) (by linarith)⟩
  have hS_bdd : BddAbove S := by
    refine ⟨B, fun r hr ↦ ?_⟩
    obtain ⟨G, hGmem, hpos, hge⟩ := hr.nonempty
    exact hge.trans (hB G hGmem hpos)
  rw [rho, Real.le_sSup_iff hS_bdd hS_ne]
  intro ε hε
  refine ⟨c + ε / 2, h (c + ε / 2) (by linarith), by linarith⟩

end AsymptoticRatio

/-! ### 4. Halin Graphs, Fans, and Caterpillar Halin Graphs -/

section HalinGraphs

variable {V : Type*}

/-- A vertex `v` is a leaf of a graph `T` if it has a unique neighbor in `T`. -/
def IsTreeLeaf (T : SimpleGraph V) (v : V) : Prop :=
  ∃! w : V, T.Adj v w

/-- Characterization of `IsTreeLeaf`. -/
theorem isTreeLeaf_iff {T : SimpleGraph V} {v : V} :
    IsTreeLeaf T v ↔ ∃! w : V, T.Adj v w := Iff.rfl

/-- Uniqueness of the neighbor of a tree leaf. -/
theorem IsTreeLeaf.unique {T : SimpleGraph V} {v w₁ w₂ : V}
    (hl : IsTreeLeaf T v) (h1 : T.Adj v w₁) (h2 : T.Adj v w₂) : w₁ = w₂ :=
  ExistsUnique.unique hl h1 h2

/-- A vertex `v` is an internal vertex of `T` if it has at least two distinct neighbors in `T`. -/
def IsTreeInternal (T : SimpleGraph V) (v : V) : Prop :=
  ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ T.Adj v w₁ ∧ T.Adj v w₂

/-- Characterization of `IsTreeInternal`. -/
theorem isTreeInternal_iff {T : SimpleGraph V} {v : V} :
    IsTreeInternal T v ↔ ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ T.Adj v w₁ ∧ T.Adj v w₂ := Iff.rfl

/-- A vertex cannot be both a leaf and an internal vertex of `T`. -/
theorem not_isTreeInternal_of_isTreeLeaf {T : SimpleGraph V} {v : V}
    (hl : IsTreeLeaf T v) : ¬ IsTreeInternal T v := by
  rintro ⟨w₁, w₂, hne, h1, h2⟩
  exact hne (hl.unique h1 h2)

/-- Every vertex of a nontrivial connected graph is either a leaf or an internal vertex. -/
theorem isTreeLeaf_or_isTreeInternal_of_adj {T : SimpleGraph V} {v w : V}
    (hadj : T.Adj v w) : IsTreeLeaf T v ∨ IsTreeInternal T v := by
  by_cases h : ∀ u, T.Adj v u → u = w
  · exact Or.inl ⟨w, hadj, h⟩
  · push Not at h
    rcases h with ⟨u, hu, hne⟩
    exact Or.inr ⟨w, u, hne.symm, hadj, hu⟩

/-- The outer cycle graph on `V` defined by an embedding `cycle : ZMod l → V` (`l ≥ 3`):
`u` and `v` are adjacent iff they are consecutive in the cyclic ordering. -/
def cycleAdj {l : ℕ} (cycle : ZMod l → V) (u v : V) : Prop :=
  ∃ i : ZMod l, (u = cycle i ∧ v = cycle (i + 1)) ∨ (u = cycle (i + 1) ∧ v = cycle i)

/-- Characterization of `cycleAdj`. -/
theorem cycleAdj_iff {l : ℕ} {cycle : ZMod l → V} {u v : V} :
    cycleAdj cycle u v ↔
      ∃ i : ZMod l, (u = cycle i ∧ v = cycle (i + 1)) ∨ (u = cycle (i + 1) ∧ v = cycle i) :=
  Iff.rfl

/-- A Halin graph decomposition of a finite simple graph on `V` (Halin 1971; Section 2):
* `tree` is a tree on `V` with at least one internal vertex and no degree-2 vertices
  (every internal vertex has at least three distinct neighbors in `tree`);
* `rot : SimpleGraph.PlanarRotation tree` is a combinatorial planar embedding of `tree`;
* `cycle : ZMod cycleLen → V` (`3 ≤ cycleLen`) enumerates the leaves of `tree` bijectively in
  the exact anticlockwise cyclic order induced by the unique face boundary `rot.facePerm`
  (first-return map on leaf darts);
* `graph` is the edge union of `tree` and the outer cycle on `cycle`. -/
structure HalinGraph (V : Type*) where
  /-- The underlying tree `T`. -/
  tree : SimpleGraph V
  /-- `tree` is a tree. -/
  isTree : tree.IsTree
  /-- Every internal vertex of `tree` has degree at least `3` (no degree-`2` vertices). -/
  no_deg_two : ∀ v : V, IsTreeInternal tree v →
    ∃ w₁ w₂ w₃ : V, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      tree.Adj v w₁ ∧ tree.Adj v w₂ ∧ tree.Adj v w₃
  /-- `tree` has at least one internal vertex. -/
  exists_internal : ∃ v : V, IsTreeInternal tree v
  /-- A planar embedding (genus-zero rotation system) of `tree`. -/
  rot : SimpleGraph.PlanarRotation tree
  /-- Number of leaves `l = |V(C)| = |L(T)|`. -/
  cycleLen : ℕ
  /-- At least three leaves form the outer cycle. -/
  three_le_cycleLen : 3 ≤ cycleLen
  /-- Anticlockwise enumeration `c₀, c₁, …, c_{l-1}` of the outer cycle vertices. -/
  cycle : ZMod cycleLen → V
  /-- Distinct indices map to distinct leaves. -/
  cycle_injective : Function.Injective cycle
  /-- The range of `cycle` is precisely the set of leaves of `tree`. -/
  isTreeLeaf_iff_mem_range : ∀ v : V, IsTreeLeaf tree v ↔ v ∈ Set.range cycle
  /-- The cyclic order `cycle` matches the anticlockwise face-boundary traversal `rot.facePerm`:
  starting from the unique outgoing dart of `cycle i`, the first subsequent dart whose tail is a
  leaf of `tree` is the outgoing dart of `cycle (i + 1)`. -/
  cycle_respects_rot : ∀ (i : ZMod cycleLen) (d : tree.Dart), d.fst = cycle i →
    ∃ k : ℕ, 0 < k ∧
      ((rot.facePerm ^ k) d).fst = cycle (i + 1) ∧
      ∀ m : ℕ, 0 < m → m < k → ¬ IsTreeLeaf tree ((rot.facePerm ^ m) d).fst

/-- `H.cycleLen ≠ 0` derived from `3 ≤ H.cycleLen`. -/
theorem HalinGraph.cycleLen_ne_zero (H : HalinGraph V) : H.cycleLen ≠ 0 := by
  have := H.three_le_cycleLen; omega

/-- Helper: `(1 : ZMod H.cycleLen) ≠ 0` since `3 ≤ H.cycleLen`. -/
theorem HalinGraph.one_ne_zero_zmod (H : HalinGraph V) : (1 : ZMod H.cycleLen) ≠ 0 := by
  intro h0
  have hgt : Fact (1 < H.cycleLen) := ⟨by have := H.three_le_cycleLen; omega⟩
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_zero, ZMod.val_one] at hval
  exact Nat.one_ne_zero hval

/-- The simple graph `G = T ∪ C` of a Halin graph decomposition `H`. -/
def HalinGraph.graph (H : HalinGraph V) : SimpleGraph V where
  Adj u v := H.tree.Adj u v ∨ cycleAdj H.cycle u v
  symm := ⟨fun _ _ h ↦ by
    rcases h with ht | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ht.symm
    · exact Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ht | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact H.tree.loopless.irrefl v ht
    · have heq : i = i + 1 := H.cycle_injective (h1.symm.trans h2)
      have h0 : (1 : ZMod H.cycleLen) = 0 := by
        have := congrArg (fun x ↦ x - i) heq
        simpa using this.symm
      exact H.one_ne_zero_zmod h0
    · have heq : i + 1 = i := H.cycle_injective (h1.symm.trans h2)
      have h0 : (1 : ZMod H.cycleLen) = 0 := by
        have := congrArg (fun x ↦ x - i) heq
        simpa using this
      exact H.one_ne_zero_zmod h0⟩

/-- Adjacency characterization for `H.graph`. -/
theorem HalinGraph.graph_adj (H : HalinGraph V) {u v : V} :
    H.graph.Adj u v ↔ H.tree.Adj u v ∨ cycleAdj H.cycle u v := Iff.rfl

/-- Every edge of `H.tree` is an edge of `H.graph`. -/
theorem HalinGraph.graph_adj_of_tree (H : HalinGraph V) {u v : V} (h : H.tree.Adj u v) :
    H.graph.Adj u v :=
  H.graph_adj.mpr (Or.inl h)

/-- Every cycle edge is an edge of `H.graph`. -/
theorem HalinGraph.graph_adj_of_cycle (H : HalinGraph V) {u v : V} (h : cycleAdj H.cycle u v) :
    H.graph.Adj u v :=
  H.graph_adj.mpr (Or.inr h)

/-- A simple graph `G` is a *Halin graph* if it admits a Halin graph decomposition. -/
def IsHalin (G : SimpleGraph V) : Prop :=
  ∃ H : HalinGraph V, H.graph = G

/-- Characterization of `IsHalin`. -/
theorem isHalin_iff {G : SimpleGraph V} : IsHalin G ↔ ∃ H : HalinGraph V, H.graph = G := Iff.rfl

/-- Transport a `HalinGraph` decomposition along a vertex equivalence. -/
def HalinGraph.mapEquiv {W : Type*} (H : HalinGraph V) (e : V ≃ W) : HalinGraph W where
  tree := H.tree.map e.toEmbedding
  isTree := (SimpleGraph.Iso.map e H.tree).isTree_iff.mp H.isTree
  no_deg_two w hw := by
    have hv : IsTreeInternal H.tree (e.symm w) := by
      rcases hw with ⟨x₁, x₂, hne, h1, h2⟩
      refine ⟨e.symm x₁, e.symm x₂, fun h ↦ hne (e.symm.injective h), ?_, ?_⟩
      · simpa using (SimpleGraph.Iso.map e H.tree).symm.map_rel_iff.mpr h1
      · simpa using (SimpleGraph.Iso.map e H.tree).symm.map_rel_iff.mpr h2
    obtain ⟨w₁, w₂, w₃, h12, h13, h23, ha1, ha2, ha3⟩ := H.no_deg_two _ hv
    refine ⟨e w₁, e w₂, e w₃, e.injective.ne h12, e.injective.ne h13, e.injective.ne h23,
      ?_, ?_, ?_⟩
    · simpa using (SimpleGraph.Iso.map e H.tree).map_rel_iff.mpr ha1
    · simpa using (SimpleGraph.Iso.map e H.tree).map_rel_iff.mpr ha2
    · simpa using (SimpleGraph.Iso.map e H.tree).map_rel_iff.mpr ha3
  exists_internal := by
    obtain ⟨v, w₁, w₂, hne, h1, h2⟩ := H.exists_internal
    refine ⟨e v, e w₁, e w₂, e.injective.ne hne, ?_, ?_⟩
    · exact (SimpleGraph.Iso.map e H.tree).map_rel_iff.mpr h1
    · exact (SimpleGraph.Iso.map e H.tree).map_rel_iff.mpr h2
  rot := H.rot.ofIso (SimpleGraph.Iso.map e H.tree)
  cycleLen := H.cycleLen
  three_le_cycleLen := H.three_le_cycleLen
  cycle i := e (H.cycle i)
  cycle_injective := e.injective.comp H.cycle_injective
  isTreeLeaf_iff_mem_range w := by
    constructor
    · rintro ⟨u, hu, huniq⟩
      have hv : IsTreeLeaf H.tree (e.symm w) := by
        refine ⟨e.symm u, ?_, fun x hx ↦ ?_⟩
        · simpa using (SimpleGraph.Iso.map e H.tree).symm.map_rel_iff.mpr hu
        · have hx' : (H.tree.map e.toEmbedding).Adj w (e x) := by
            simpa using (SimpleGraph.Iso.map e H.tree).map_rel_iff.mpr hx
          exact e.injective (by simpa using huniq (e x) hx')
      obtain ⟨i, hi⟩ := (H.isTreeLeaf_iff_mem_range _).mp hv
      exact ⟨i, by simp [hi]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨u, hu, huniq⟩ := (H.isTreeLeaf_iff_mem_range (H.cycle i)).mpr ⟨i, rfl⟩
      refine ⟨e u, (SimpleGraph.Iso.map e H.tree).map_rel_iff.mpr hu, fun y hy ↦ ?_⟩
      have hy' : H.tree.Adj (H.cycle i) (e.symm y) := by
        simpa using (SimpleGraph.Iso.map e H.tree).symm.map_rel_iff.mpr hy
      exact (e.symm_apply_eq).mp (huniq (e.symm y) hy')
  cycle_respects_rot i d hd := by
    let iso := SimpleGraph.Iso.map e H.tree
    let ed : H.tree.Dart ≃ (H.tree.map e.toEmbedding).Dart := isoDartEquiv iso
    let d₀ : H.tree.Dart := ed.symm d
    have hd₀ : d₀.fst = H.cycle i := by
      have h1 : e d₀.fst = d.fst := by
        change (ed d₀).fst = d.fst
        simp [d₀]
      exact e.injective (h1.trans hd)
    obtain ⟨k, hk, hkfst, hmid⟩ := H.cycle_respects_rot i d₀ hd₀
    have hfp1 : (H.rot.ofIso iso).facePerm = ed.permCongr H.rot.facePerm := by
      refine Equiv.ext fun x ↦ ?_
      rw [PlanarRotation.facePerm_apply, Equiv.permCongr_apply, PlanarRotation.facePerm_apply]
      have hrot : (H.rot.ofIso iso).rot x = ed (H.rot.rot (ed.symm x)) := rfl
      rw [hrot]
      rfl
    have hfp : ∀ m : ℕ, ((H.rot.ofIso iso).facePerm ^ m) d =
        ed ((H.rot.facePerm ^ m) d₀) := by
      intro m
      rw [hfp1]
      have hpow : (ed.permCongr H.rot.facePerm) ^ m = ed.permCongr (H.rot.facePerm ^ m) := by
        simpa only [Equiv.permCongrHom_coe] using (map_pow ed.permCongrHom H.rot.facePerm m).symm
      rw [hpow, Equiv.permCongr_apply]
    refine ⟨k, hk, ?_, ?_⟩
    · rw [hfp k]
      change e ((H.rot.facePerm ^ k) d₀).fst = e (H.cycle (i + 1))
      exact congrArg e hkfst
    · intro m hm0 hmk hleaf
      apply hmid m hm0 hmk
      rw [hfp m] at hleaf
      rcases hleaf with ⟨u, hu, huniq⟩
      have hfst_eq : (ed ((H.rot.facePerm ^ m) d₀)).fst = iso ((H.rot.facePerm ^ m) d₀).fst := rfl
      rw [hfst_eq] at hu huniq
      refine ⟨iso.symm u, ?_, fun x hx ↦ ?_⟩
      · simpa using iso.symm.map_rel_iff.mpr hu
      · have hx' : (H.tree.map e.toEmbedding).Adj
            (iso ((H.rot.facePerm ^ m) d₀).fst) (iso x) :=
          iso.map_rel_iff.mpr hx
        exact iso.injective (by simpa using huniq (iso x) hx')

/-- `mapEquiv` induces the mapped simple graph. -/
theorem HalinGraph.graph_mapEquiv {W : Type*} (H : HalinGraph V) (e : V ≃ W) :
    (H.mapEquiv e).graph = H.graph.map e.toEmbedding := by
  ext x y
  rw [HalinGraph.graph_adj, SimpleGraph.map_adj]
  dsimp only [HalinGraph.mapEquiv]
  constructor
  · rintro (ht | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rw [SimpleGraph.map_adj] at ht
      rcases ht with ⟨a, b, hab, rfl, rfl⟩
      exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · exact ⟨H.cycle i, H.cycle (i + 1), Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩
    · exact ⟨H.cycle (i + 1), H.cycle i, Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩, rfl, rfl⟩
  · rintro ⟨a, b, hab | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl, rfl⟩
    · exact Or.inl ((SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)
    · exact Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩

/-- `IsHalin` is invariant under graph isomorphism. -/
theorem isHalin_of_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (hG : IsHalin G) : IsHalin G' := by
  rcases hG with ⟨H, rfl⟩
  refine ⟨H.mapEquiv e.toEquiv, ?_⟩
  rw [HalinGraph.graph_mapEquiv]
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact e.map_rel_iff.mpr hab
  · intro hxy
    exact ⟨e.symm x, e.symm y, e.symm.map_rel_iff.mpr hxy, by simp, by simp⟩

/-- The family `ℋ` of all unlabeled Halin graphs. -/
def HalinFamily : Set UnlabeledGraph :=
  { q : UnlabeledGraph | Quotient.lift (s := finGraphIsoSetoid) (fun G : FinGraph ↦ IsHalin G.2)
    (fun _ _ ⟨e⟩ ↦ propext ⟨isHalin_of_iso e, isHalin_of_iso e.symm⟩) q }

/-- Membership in `HalinFamily` for a quotient representative. -/
theorem mem_halinFamily_mk (G : FinGraph) :
    Quotient.mk finGraphIsoSetoid G ∈ HalinFamily ↔ IsHalin G.2 := Iff.rfl

/-- A finite Halin graph's unlabeled class belongs to `HalinFamily`. -/
theorem toUnlabeled_mem_halinFamily [Fintype V] {G : SimpleGraph V} (h : IsHalin G) :
    toUnlabeled G ∈ HalinFamily :=
  isHalin_of_iso (SimpleGraph.Iso.map (Fintype.equivFin V) G) h

/-- An internal vertex `v` of a Halin graph is a *fan center* if it is adjacent in `tree` to at
most one other internal vertex (Section 2). -/
def HalinGraph.IsFanCenter (H : HalinGraph V) (v : V) : Prop :=
  IsTreeInternal H.tree v ∧
  ∀ u₁ u₂ : V, IsTreeInternal H.tree u₁ → H.tree.Adj v u₁ →
    IsTreeInternal H.tree u₂ → H.tree.Adj v u₂ → u₁ = u₂

/-- Characterization of `HalinGraph.IsFanCenter`. -/
theorem HalinGraph.isFanCenter_iff (H : HalinGraph V) {v : V} :
    H.IsFanCenter v ↔
      IsTreeInternal H.tree v ∧
      ∀ u₁ u₂ : V, IsTreeInternal H.tree u₁ → H.tree.Adj v u₁ →
        IsTreeInternal H.tree u₂ → H.tree.Adj v u₂ → u₁ = u₂ := Iff.rfl

/-- Every fan center is an internal vertex of `H.tree`. -/
theorem HalinGraph.IsFanCenter.isTreeInternal {H : HalinGraph V} {v : V}
    (hv : H.IsFanCenter v) : IsTreeInternal H.tree v := hv.1

/-- Any two internal tree neighbors of a fan center coincide. -/
theorem HalinGraph.IsFanCenter.eq_of_adj_internal {H : HalinGraph V} {v u₁ u₂ : V}
    (hv : H.IsFanCenter v) (hu₁ : IsTreeInternal H.tree u₁) (ha₁ : H.tree.Adj v u₁)
    (hu₂ : IsTreeInternal H.tree u₂) (ha₂ : H.tree.Adj v u₂) : u₁ = u₂ :=
  hv.2 u₁ u₂ hu₁ ha₁ hu₂ ha₂

/-- The vertex set of the fan centered at `v`: `v` together with its leaf neighbors in `tree`. -/
def HalinGraph.fanVertices (H : HalinGraph V) (v : V) : Set V :=
  insert v { u : V | H.tree.Adj v u ∧ IsTreeLeaf H.tree u }

/-- A tree `T` is a *caterpillar* if it admits a dominating path (every vertex lies on the path
or is adjacent to a vertex of the path). -/
def IsCaterpillarTree (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧
    ∀ v : V, v ∈ p.support ∨ ∃ u ∈ p.support, T.Adj v u

/-- Characterization of `IsCaterpillarTree`. -/
theorem isCaterpillarTree_iff {T : SimpleGraph V} :
    IsCaterpillarTree T ↔
      T.IsTree ∧ ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧
        ∀ v : V, v ∈ p.support ∨ ∃ u ∈ p.support, T.Adj v u := Iff.rfl

/-- A Halin graph is a *caterpillar Halin graph* if its underlying tree is a caterpillar
(Section 5). -/
def IsCaterpillarHalin (G : SimpleGraph V) : Prop :=
  ∃ H : HalinGraph V, H.graph = G ∧ IsCaterpillarTree H.tree

/-- Characterization of `IsCaterpillarHalin`. -/
theorem isCaterpillarHalin_iff {G : SimpleGraph V} :
    IsCaterpillarHalin G ↔ ∃ H : HalinGraph V, H.graph = G ∧ IsCaterpillarTree H.tree := Iff.rfl

/-- `IsCaterpillarTree` is invariant under graph isomorphism. -/
theorem isCaterpillarTree_of_iso {W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    (e : T ≃g T') (h : IsCaterpillarTree T) : IsCaterpillarTree T' := by
  rcases h with ⟨hT, a, b, p, hp, hdom⟩
  refine ⟨e.isTree_iff.mp hT, e a, e b, p.map e.toHom,
    hp.map e.injective, fun v ↦ ?_⟩
  rcases hdom (e.symm v) with hmem | ⟨u, hu, hadj⟩
  · left
    have : e (e.symm v) ∈ (p.map e.toHom).support := by
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem hmem
    simpa using this
  · right
    refine ⟨e u, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem hu
    · simpa using e.map_rel_iff.mpr hadj

/-- `IsCaterpillarHalin` is invariant under graph isomorphism. -/
theorem isCaterpillarHalin_of_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (h : IsCaterpillarHalin G) : IsCaterpillarHalin G' := by
  rcases h with ⟨H, rfl, hcat⟩
  refine ⟨H.mapEquiv e.toEquiv, ?_,
    isCaterpillarTree_of_iso (SimpleGraph.Iso.map e.toEquiv H.tree) hcat⟩
  rw [HalinGraph.graph_mapEquiv]
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact e.map_rel_iff.mpr hab
  · intro hxy
    exact ⟨e.symm x, e.symm y, e.symm.map_rel_iff.mpr hxy, by simp, by simp⟩

/-- The family of all unlabeled caterpillar Halin graphs. -/
def CaterpillarHalinFamily : Set UnlabeledGraph :=
  { q : UnlabeledGraph | Quotient.lift (s := finGraphIsoSetoid)
    (fun G : FinGraph ↦ IsCaterpillarHalin G.2)
    (fun _ _ ⟨e⟩ ↦ propext ⟨isCaterpillarHalin_of_iso e, isCaterpillarHalin_of_iso e.symm⟩) q }

/-- Membership in `CaterpillarHalinFamily` for a quotient representative. -/
theorem mem_caterpillarHalinFamily_mk (G : FinGraph) :
    Quotient.mk finGraphIsoSetoid G ∈ CaterpillarHalinFamily ↔ IsCaterpillarHalin G.2 := Iff.rfl

/-- A finite caterpillar Halin graph's unlabeled class belongs to `CaterpillarHalinFamily`. -/
theorem toUnlabeled_mem_caterpillarHalinFamily [Fintype V] {G : SimpleGraph V}
    (h : IsCaterpillarHalin G) : toUnlabeled G ∈ CaterpillarHalinFamily :=
  isCaterpillarHalin_of_iso (SimpleGraph.Iso.map (Fintype.equivFin V) G) h

/-- Every caterpillar Halin graph is a Halin graph. -/
theorem caterpillarHalinFamily_subset_halinFamily :
    CaterpillarHalinFamily ⊆ HalinFamily := by
  intro q hq
  induction q using Quotient.ind with
  | _ G =>
    rcases hq with ⟨H, hG, _⟩
    exact ⟨H, hG⟩

end HalinGraphs

end Papers.arxiv_2607_23155
