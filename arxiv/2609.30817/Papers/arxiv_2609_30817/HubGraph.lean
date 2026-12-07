module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.HubAssembly
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Linarith

/-!
# Support Graph Condensation and Cycle-Hub Decomposition (`arXiv:2609.30817v2`)

Connects the graph-theoretic cycle-hub condition (`CycleHubProperty`) on the support graph of
a nonnegative matrix system `B` to topological SCC decomposition (`topological_components`,
`ordered_hubs_of_graph`), establishes equivalence between acyclic complements `AcyclicOutside`
and `IsHubRank` height assignments (`rank_of_acyclic`, `acyclic_of_rank`), and proves the
quadratic mortality bounds `graph_mortality_quadratic` and `finite_monoid_graph_quadratic`.

## Main declarations

* `Papers.arxiv_2609_30817.Hub.AvoidEdge`,
  `Papers.arxiv_2609_30817.Hub.AvoidEdge_def`,
  `Papers.arxiv_2609_30817.Hub.AcyclicOutside`,
  `Papers.arxiv_2609_30817.Hub.AcyclicOutside_def`
* `Papers.arxiv_2609_30817.Hub.rank_of_acyclic`,
  `Papers.arxiv_2609_30817.Hub.acyclic_of_rank`
* `Papers.arxiv_2609_30817.Hub.Reach`,
  `Papers.arxiv_2609_30817.Hub.Reach_def`,
  `Papers.arxiv_2609_30817.Hub.reach_refl`,
  `Papers.arxiv_2609_30817.Hub.reach_trans`
* `Papers.arxiv_2609_30817.Hub.SameComponent`,
  `Papers.arxiv_2609_30817.Hub.SameComponent_def`,
  `Papers.arxiv_2609_30817.Hub.ComponentAvoidEdge`,
  `Papers.arxiv_2609_30817.Hub.ComponentAvoidEdge_def`,
  `Papers.arxiv_2609_30817.Hub.CycleHubProperty`,
  `Papers.arxiv_2609_30817.Hub.CycleHubProperty_def`,
  `Papers.arxiv_2609_30817.Hub.hub_property_of_connected_rank`,
  `Papers.arxiv_2609_30817.Hub.topological_components`,
  `Papers.arxiv_2609_30817.Hub.ordered_hubs_of_graph`,
  `Papers.arxiv_2609_30817.Hub.graph_mortality_quadratic`,
  `Papers.arxiv_2609_30817.Hub.finite_monoid_graph_quadratic`

## Source correspondence

* `code-bounds-proof.tex` (Section 4, support graph
  condensation and cycle-hub theorem ).
* `anc/proof/Proof/HubGraph.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Hub

open PrefixExtraction

section GraphDefinitions

/-- Positive support-graph transition avoiding a hub vertex `q`. -/
def AvoidEdge {α Q : Type*} (B : α → Matrix Q Q ℕ) (q : Q) (p s : Q) : Prop :=
  p ≠ q ∧ s ≠ q ∧ ∃ a, 0 < B a p s

/-- Definitional unfolding of `AvoidEdge`. -/
theorem AvoidEdge_def {α Q : Type*} (B : α → Matrix Q Q ℕ) (q p s : Q) :
    AvoidEdge B q p s = (p ≠ q ∧ s ≠ q ∧ ∃ a, 0 < B a p s) := rfl

/-- Deletion of `q` from the support graph leaves an acyclic directed graph. -/
def AcyclicOutside {α Q : Type*} (B : α → Matrix Q Q ℕ) (q : Q) : Prop :=
  ∀ u, ¬ Relation.TransGen (AvoidEdge B q) u u

/-- Definitional unfolding of `AcyclicOutside`. -/
theorem AcyclicOutside_def {α Q : Type*} (B : α → Matrix Q Q ℕ) (q : Q) :
    AcyclicOutside B q = ∀ u, ¬ Relation.TransGen (AvoidEdge B q) u u := rfl

end GraphDefinitions

section AcyclicRank

variable {α Q : Type*} [Fintype Q]

/-- Counting ancestors in the acyclic subgraph `AvoidEdge B q` yields an `IsHubRank` height
certificate. -/
theorem rank_of_acyclic (B : α → Matrix Q Q ℕ) (q : Q) (ha : AcyclicOutside B q) :
    ∃ height : Q → ℕ, IsHubRank B q height := by
  classical
  let pred (p : Q) : Finset Q := Finset.univ.filter
    (fun s ↦ s ≠ q ∧ Relation.ReflTransGen (AvoidEdge B q) s p)
  have hself (p : Q) (hp : p ≠ q) : p ∈ pred p := by
    simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp, Relation.ReflTransGen.refl⟩
  have hpos (p : Q) (hp : p ≠ q) : 0 < (pred p).card :=
    Finset.card_pos.mpr ⟨p, hself p hp⟩
  have hcard (p : Q) : (pred p).card < Fintype.card Q := by
    have hq : q ∉ pred p := by simp [pred]
    have hstrict : pred p ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun he ↦ by simp [he] at hq⟩
    simpa using Finset.card_lt_card hstrict
  refine ⟨fun p ↦ (pred p).card - 1, { bound := ?_, increases := ?_ }⟩
  · intro p hp
    have := hpos p hp
    have := hcard p
    omega
  · intro a p s hp hs hedge
    have he : AvoidEdge B q p s := ⟨hp, hs, a, hedge⟩
    have hsub : pred p ⊆ pred s := by
      intro t ht
      obtain ⟨_, htq, htp⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htq,
        htp.trans (Relation.ReflTransGen.single he)⟩
    have hnot : s ∉ pred p := by
      intro h
      exact ha s (Relation.TransGen.tail' (Finset.mem_filter.mp h).2.2 he)
    have hstrict : pred p ⊂ pred s :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnot (h ▸ hself s hs)⟩
    have hc := Finset.card_lt_card hstrict
    have hh := hpos p hp
    omega

/-- Every `IsHubRank` height certificate implies acyclicity outside `q`. -/
theorem acyclic_of_rank (B : α → Matrix Q Q ℕ) (q : Q) (height : Q → ℕ)
    (hR : IsHubRank B q height) : AcyclicOutside B q := by
  have hlt : ∀ u v, Relation.TransGen (AvoidEdge B q) u v → height u < height v := by
    intro u v huv
    induction huv with
    | single h =>
      obtain ⟨hu, hv, a, ha⟩ := h
      exact hR.increases a _ _ hu hv ha
    | tail _ h ih =>
      obtain ⟨hw, hv, a, ha⟩ := h
      exact ih.trans (hR.increases a _ _ hw hv ha)
  intro u hu
  exact Nat.lt_irrefl (height u) (hlt u u hu)

end AcyclicRank

section ComponentGraph

/-- Reachability from `p` to `q` in the support graph via some nonnegative word product. -/
def Reach {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) (p q : Q) : Prop :=
  ∃ w : List α, 0 < wordMatrix B w p q

/-- Definitional unfolding of `Reach`. -/
theorem Reach_def {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : α → Matrix Q Q ℕ) (p q : Q) :
    Reach B p q = ∃ w : List α, 0 < wordMatrix B w p q := rfl

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Support-graph reachability is reflexive (witnessed by the empty word). -/
theorem reach_refl (B : α → Matrix Q Q ℕ) (p : Q) : Reach B p p :=
  ⟨[], by simp [wordMatrix_nil]⟩

/-- Support-graph reachability is transitive (witnessed by word concatenation). -/
theorem reach_trans {B : α → Matrix Q Q ℕ} {p s q : Q}
    (hps : Reach B p s) (hsq : Reach B s q) : Reach B p q := by
  obtain ⟨u, hu⟩ := hps
  obtain ⟨v, hv⟩ := hsq
  refine ⟨u ++ v, ?_⟩
  rw [word_append]
  exact (Nat.mul_pos hu hv).trans_le (mul_entry_lower _ _ p q s)

/-- Mutual reachability equivalence relation defining strongly connected components. -/
def SameComponent (B : α → Matrix Q Q ℕ) (p q : Q) : Prop :=
  Reach B p q ∧ Reach B q p

/-- Definitional unfolding of `SameComponent`. -/
theorem SameComponent_def (B : α → Matrix Q Q ℕ) (p q : Q) :
    SameComponent B p q = (Reach B p q ∧ Reach B q p) := rfl

/-- Positive transition inside the component of `p` avoiding a hub `q`. -/
def ComponentAvoidEdge (B : α → Matrix Q Q ℕ) (p hub u v : Q) : Prop :=
  SameComponent B p u ∧ SameComponent B p v ∧ AvoidEdge B hub u v

/-- Definitional unfolding of `ComponentAvoidEdge`. -/
theorem ComponentAvoidEdge_def (B : α → Matrix Q Q ℕ) (p hub u v : Q) :
    ComponentAvoidEdge B p hub u v =
      (SameComponent B p u ∧ SameComponent B p v ∧ AvoidEdge B hub u v) := rfl

/-- Cycle-hub property: every strongly connected component contains a vertex whose deletion leaves
the induced subgraph acyclic. -/
def CycleHubProperty (B : α → Matrix Q Q ℕ) : Prop :=
  ∀ p, ∃ q, SameComponent B p q ∧ ∀ u, ¬ Relation.TransGen (ComponentAvoidEdge B p q) u u

/-- Definitional unfolding of `CycleHubProperty`. -/
theorem CycleHubProperty_def (B : α → Matrix Q Q ℕ) :
    CycleHubProperty B =
      ∀ p, ∃ q, SameComponent B p q ∧
        ∀ u, ¬ Relation.TransGen (ComponentAvoidEdge B p q) u u := rfl

/-- A strongly connected system with an `IsHubRank` certificate satisfies `CycleHubProperty`. -/
theorem hub_property_of_connected_rank (B : α → Matrix Q Q ℕ) (q : Q)
    (hconn : StronglyConnected B) (height : Q → ℕ) (hR : IsHubRank B q height) :
    CycleHubProperty B := by
  intro p
  refine ⟨q, ⟨hconn p q, hconn q p⟩, ?_⟩
  intro u hu
  exact acyclic_of_rank B q height hR u
    (Relation.TransGen.mono (fun _ _ h ↦ h.2.2) u u hu)

/-- Topological condensation of the support graph into a finite linear order of SCCs. -/
theorem topological_components (B : α → Matrix Q Q ℕ) :
    ∃ s, ∃ c : Q → Fin s, Function.Surjective c ∧
      Forward B (fun p ↦ (c p).val) ∧
      ∀ p q, c p = c q ↔ SameComponent B p q := by
  classical
  let _ : Preorder Q := {
    le := Reach B
    le_refl := reach_refl B
    le_trans := fun _ _ _ ↦ reach_trans }
  let S := Antisymmetrization Q (· ≤ ·)
  let _ : Finite S := Finite.of_surjective (toAntisymmetrization (α := Q) (· ≤ ·))
    (fun t ↦ ⟨ofAntisymmetrization (· ≤ ·) t,
      toAntisymmetrization_ofAntisymmetrization (· ≤ ·) t⟩)
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (LinearExtension S) := inferInstanceAs (Fintype S)
  let e : LinearExtension S ≃o Fin (Fintype.card (LinearExtension S)) :=
    (monoEquivOfFin (LinearExtension S) rfl).symm
  let c : Q → Fin (Fintype.card (LinearExtension S)) :=
    fun p ↦ e (toAntisymmetrization (· ≤ ·) p)
  refine ⟨Fintype.card (LinearExtension S), c, ?_, ?_, ?_⟩
  · intro i
    let t : S := e.symm i
    refine ⟨ofAntisymmetrization (· ≤ ·) t, ?_⟩
    change e (toAntisymmetrization (· ≤ ·) (ofAntisymmetrization (· ≤ ·) t)) = i
    rw [toAntisymmetrization_ofAntisymmetrization]
    exact e.apply_symm_apply i
  · intro a p q ha
    have hr : p ≤ q := ⟨[a], by simpa [wordMatrix_cons, wordMatrix_nil] using ha⟩
    have he : (toAntisymmetrization (α := Q) (· ≤ ·) p : S) ≤
        toAntisymmetrization (α := Q) (· ≤ ·) q := hr
    exact e.monotone ((toLinearExtension (α := S)).monotone he)
  · intro p q
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)

/-- Topological SCC decomposition with cycle hubs (`ordered_hubs_of_graph`): builds an
`OrderedHubDecomp Q` together with an `IsOrderedHubs B D` validity proof from `CycleHubProperty`.
-/
theorem ordered_hubs_of_graph (B : α → Matrix Q Q ℕ) (hg : CycleHubProperty B) :
    ∃ D : OrderedHubDecomp Q, IsOrderedHubs B D := by
  classical
  obtain ⟨s, c, hs, hforward, hsame⟩ := topological_components B
  choose representative hrep using hs
  have hhub : ∀ i : Fin s, ∃ q, c q = i ∧
      ∀ u, ¬ Relation.TransGen (ComponentAvoidEdge B (representative i) q) u u := by
    intro i
    obtain ⟨q, hq, hacyc⟩ := hg (representative i)
    exact ⟨q, ((hsame _ _).mpr hq).symm.trans (hrep i), hacyc⟩
  choose hub hhubmem hacyc using hhub
  have hrank : ∀ i : Fin s, ∃ height : {q // c q = i} → ℕ,
      let _ : Fintype {q // c q = i} := Fintype.ofFinite _
      IsHubRank (restrict B c i) (⟨hub i, hhubmem i⟩ : {q // c q = i}) height := by
    intro i
    let _ : Fintype {q // c q = i} := Fintype.ofFinite _
    apply rank_of_acyclic
    intro u hu
    apply hacyc i u.val
    apply Relation.TransGen.lift Subtype.val (fun p q he ↦ ?_) u u hu
    refine ⟨(hsame _ _).mp ((hrep i).trans p.property.symm),
      (hsame _ _).mp ((hrep i).trans q.property.symm), ?_, ?_, he.2.2⟩
    · intro h
      exact he.1 (Subtype.ext h)
    · intro h
      exact he.2.1 (Subtype.ext h)
  choose height hrank_spec using hrank
  refine ⟨⟨s, c, fun i ↦ ⟨hub i, hhubmem i⟩, height⟩, ⟨hforward, ?_, hrank_spec⟩⟩
  intro i
  dsimp only
  intro p q
  obtain ⟨w, hw⟩ := ((hsame p.val q.val).mp (p.property.trans q.property.symm)).1
  have h : @wordMatrix _ {q // c q = i} (Fintype.ofFinite _) (Classical.decEq _)
      (restrict B c i) w p q = wordMatrix B w p.val q.val := by
    convert restricted_word B c hforward i w p q
  exact ⟨w, by rw [h]; exact hw⟩

/-- Quadratic mortality bound from `CycleHubProperty` and local diagonal binary unambiguity. -/
theorem graph_mortality_quadratic [Finite α] [Nonempty α] (B : α → Matrix Q Q ℕ)
    (hg : CycleHubProperty B) (hdiag : ∀ w p, wordMatrix B w p p ≤ 1)
    (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ 4 * (Fintype.card Q) ^ 2 - 3 * Fintype.card Q ∧
      wordMatrix B w = 0 := by
  obtain ⟨D, hD⟩ := ordered_hubs_of_graph B hg
  exact quadratic_of_ordered_hubs B D hD hdiag hmortal

/-- Quadratic mortality bound from `CycleHubProperty` and finiteness of the generated matrix
monoid. -/
theorem finite_monoid_graph_quadratic [Finite α] [Nonempty α] (B : α → Matrix Q Q ℕ)
    (hg : CycleHubProperty B) (hfinite : (Set.range (wordMatrix B)).Finite)
    (hmortal : ∃ z, wordMatrix B z = 0) :
    ∃ w, w.length ≤ 4 * (Fintype.card Q) ^ 2 - 3 * Fintype.card Q ∧
      wordMatrix B w = 0 := by
  obtain ⟨D, hD⟩ := ordered_hubs_of_graph B hg
  exact finite_monoid_quadratic B D hD hfinite hmortal

end ComponentGraph

end Papers.arxiv_2609_30817.Hub
