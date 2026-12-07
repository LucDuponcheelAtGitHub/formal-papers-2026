module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.TreeMessage
public import Papers.arxiv_2610_25391.TreeMessageReroot
public import Papers.arxiv_2610_25391.TreeOrUnicyclic
public import Papers.arxiv_2610_25391.TreePaths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracted Tree on Tree-or-Unicyclic Neighborhoods and Decomposed Messages

Construction of the cycle-contracted tree `T(J)` (`contractedTree`) from an induced
tree-or-unicyclic subgraph `J`, boundary marking `contractBoundary`, good/bad marking
`contractIsBadInit` / `contractIsGood`, good-ball tree and high-degree avoidance guarantees, and the
decomposed message bounds (`prop_decomposed_message_property`) for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.cycleVerts`, `Papers.arxiv_2610_25391.adj_cycleVerts_unique`.
* `Papers.arxiv_2610_25391.ContractedNode`, `Papers.arxiv_2610_25391.contractNode`,
  `Papers.arxiv_2610_25391.isCycleNode`, `Papers.arxiv_2610_25391.contractedTree`,
  `Papers.arxiv_2610_25391.isTree_contractedTree`,
  `Papers.arxiv_2610_25391.dist_contractedTree_le`.
* `Papers.arxiv_2610_25391.contractBoundary`, `Papers.arxiv_2610_25391.contractIsBadInit`,
  `Papers.arxiv_2610_25391.contractIsGood`,
  `Papers.arxiv_2610_25391.isTree_closedBall_of_contractIsGood`,
  `Papers.arxiv_2610_25391.disjoint_closedBall_badVerts_of_contractIsGood`.
* `Papers.arxiv_2610_25391.contractCost`, `Papers.arxiv_2610_25391.contractCostY`,
  `Papers.arxiv_2610_25391.contractCostZ`,
  `Papers.arxiv_2610_25391.prop_decomposed_message_property`.

## Source correspondence

`section/coupling-independence.tex` (`arXiv:2610.25391v2`),
Section 3.3 (`\label{lem:CI-by-local-message}` and `\label{prop:decomposed-message-property}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Finset SimpleGraph

/-! ### Unique Cycle Vertices in Tree-or-Unicyclic Induced Subgraphs -/

section CycleVertices

variable {V : Type*}

private lemma isUnicyclic_congr_decidable {W : Type*} [Fintype W] {H : SimpleGraph W}
    (d₁ d₂ : DecidableRel H.Adj) :
    @SimpleGraph.IsUnicyclic W _ H d₁ ↔ @SimpleGraph.IsUnicyclic W _ H d₂ := by
  rw [@SimpleGraph.isUnicyclic_iff W _ H d₁, @SimpleGraph.isUnicyclic_iff W _ H d₂]
  have hcard : (@SimpleGraph.edgeFinset W H (@SimpleGraph.fintypeEdgeSet W H _ d₁)).card =
      (@SimpleGraph.edgeFinset W H (@SimpleGraph.fintypeEdgeSet W H _ d₂)).card := by
    rw [@SimpleGraph.edgeFinset_card W H (@SimpleGraph.fintypeEdgeSet W H _ d₁),
      @SimpleGraph.edgeFinset_card W H (@SimpleGraph.fintypeEdgeSet W H _ d₂)]
    exact @Fintype.card_congr _ _ (@SimpleGraph.fintypeEdgeSet W H _ d₁)
      (@SimpleGraph.fintypeEdgeSet W H _ d₂) (Equiv.refl _)
  rw [hcard]

/-- The vertices of `J` lying on its unique simple cycle when `G[J]` is unicyclic, or `∅` when
`G[J]` is a tree. -/
noncomputable def cycleVerts (G : SimpleGraph V) (J : Finset V) : Finset J := by
  classical
  exact if hU : (G.induce (J : Set V)).IsUnicyclic then
    let γ := hU.existsUnique_simpleCycle.choose
    Finset.univ.filter fun x : J ↦ ∃ e ∈ γ.edges, x ∈ e
  else ∅

theorem cycleVerts_eq_empty_of_isTree (G : SimpleGraph V) (J : Finset V)
    (hT : (G.induce (J : Set V)).IsTree) : cycleVerts G J = ∅ := by
  classical
  let d := Classical.decRel (G.induce (J : Set V)).Adj
  let _ := d
  have hnot : ¬ (G.induce (J : Set V)).IsUnicyclic := by
    intro hU
    have h1 := hT.card_edgeFinset
    have h2 := hU.2
    omega
  change (if hU : (G.induce (J : Set V)).IsUnicyclic then _ else ∅) = ∅
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)

theorem mem_cycleVerts_iff_of_isUnicyclic (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (hU : (G.induce (J : Set V)).IsUnicyclic) (γ : SimpleCycle (G.induce (J : Set V))) (x : J) :
    x ∈ cycleVerts G J ↔ ∃ e ∈ γ.edges, x ∈ e := by
  classical
  let d₀ : DecidableRel (G.induce (J : Set V)).Adj := inferInstance
  let d₁ := Classical.decRel (G.induce (J : Set V)).Adj
  have hU₁ : @SimpleGraph.IsUnicyclic _ _ (G.induce (J : Set V)) d₁ :=
    (isUnicyclic_congr_decidable d₀ d₁).mp hU
  have hγ : γ =
      (@SimpleGraph.IsUnicyclic.existsUnique_simpleCycle _ _ _ d₁ hU₁).choose := by
    have huniq := @SimpleGraph.IsUnicyclic.existsUnique_simpleCycle _ _ _ d₁ hU₁
    exact huniq.unique trivial (huniq.choose_spec.1)
  change x ∈ (if h : @SimpleGraph.IsUnicyclic _ _ (G.induce (J : Set V)) d₁ then
    Finset.univ.filter fun y : J ↦
      ∃ e ∈ (@SimpleGraph.IsUnicyclic.existsUnique_simpleCycle _ _ _ d₁ h).choose.edges, y ∈ e
    else ∅) ↔ _
  rw [dite_eq_left_of_eq_true (eq_true hU₁), Finset.mem_filter, hγ]
  exact and_iff_right (Finset.mem_univ x)

private lemma mem_edges_of_mem_support_of_not_nil {W : Type*} {H : SimpleGraph W}
    {a b : W} (w : H.Walk a b) (hw : ¬ w.Nil) {x : W} (hx : x ∈ w.support) :
    ∃ e ∈ w.edges, x ∈ e := by
  induction w with
  | nil => exact False.elim (hw Walk.Nil.nil)
  | @cons a m b hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hq
    · exact ⟨s(x, m), by simp, Sym2.mem_mk_left x m⟩
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hq
        exact ⟨s(a, m), by simp, hq ▸ Sym2.mem_mk_right a m⟩
      | @cons _ n _ hadj' q' =>
        obtain ⟨e, he, hxe⟩ := ih Walk.not_nil_cons hq
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

private lemma mem_support_of_mem_edges {W : Type*} {H : SimpleGraph W}
    {a b : W} (w : H.Walk a b) {e : Sym2 W} (he : e ∈ w.edges) {x : W} (hx : x ∈ e) :
    x ∈ w.support := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact w.fst_mem_support_of_mem_edges he
    · exact w.snd_mem_support_of_mem_edges he

private lemma mem_cycleVerts_iff_mem_support {G : SimpleGraph V} [DecidableRel G.Adj]
    {J : Finset V} (hU : (G.induce (J : Set V)).IsUnicyclic)
    {u : J} {c : (G.induce (J : Set V)).Walk u u} (hc : c.IsCycle) (x : J) :
    x ∈ cycleVerts G J ↔ x ∈ c.support.tail := by
  rw [mem_cycleVerts_iff_of_isUnicyclic G J hU (SimpleCycle.ofWalk c hc)]
  constructor
  · rintro ⟨e, he, hxe⟩
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he
    have hsupp := mem_support_of_mem_edges c he hxe
    cases c with
    | nil => exact False.elim (hc.ne_nil rfl)
    | @cons _ m _ hadj q =>
      rw [Walk.support_cons, List.mem_cons] at hsupp
      rcases hsupp with rfl | hq
      · simp only [Walk.support_cons, List.tail_cons]; exact q.end_mem_support
      · simp only [Walk.support_cons, List.tail_cons]; exact hq
  · intro hx
    obtain ⟨e, he, hxe⟩ := mem_edges_of_mem_support_of_not_nil c hc.not_nil
      (List.mem_of_mem_tail hx)
    exact ⟨e, (SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he, hxe⟩

theorem card_edges_eq_card_cycleVerts (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (hU : (G.induce (J : Set V)).IsUnicyclic) (γ : SimpleCycle (G.induce (J : Set V))) :
    γ.edges.card = (cycleVerts G J).card := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hfin : c.support.tail.toFinset = cycleVerts G J := by
    ext x; rw [List.mem_toFinset, mem_cycleVerts_iff_mem_support hU hc x]
  rw [← SimpleCycle.length_def, SimpleCycle.length_ofWalk, ← hfin,
    List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support,
    Nat.add_sub_cancel]

theorem three_le_card_cycleVerts (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (hU : (G.induce (J : Set V)).IsUnicyclic) : 3 ≤ (cycleVerts G J).card := by
  obtain ⟨γ, _, _⟩ := hU.existsUnique_simpleCycle
  rw [← card_edges_eq_card_cycleVerts G J hU γ]
  exact γ.three_le_length

private noncomputable def walkToDeleteEdges {W : Type*} {H : SimpleGraph W} {S : Set (Sym2 W)} :
    ∀ {a b : W} (p : H.Walk a b), (∀ e ∈ p.edges, e ∉ S) → (H.deleteEdges S).Walk a b
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := m) hadj q, h =>
    .cons (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hm ↦ h s(a, m) (by simp) hm⟩)
      (walkToDeleteEdges q fun e he ↦ h e (List.mem_cons_of_mem _ he))

private lemma support_walkToDeleteEdges {W : Type*} {H : SimpleGraph W} {S : Set (Sym2 W)} :
    ∀ {a b : W} (p : H.Walk a b) (hp : ∀ e ∈ p.edges, e ∉ S),
      (walkToDeleteEdges p hp).support = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, h => by
    dsimp [walkToDeleteEdges]
    congr 1
    exact support_walkToDeleteEdges q _

private lemma isPath_walkToDeleteEdges {W : Type*} {H : SimpleGraph W} {S : Set (Sym2 W)}
    {a b : W} {p : H.Walk a b} (hp : p.IsPath) (hS : ∀ e ∈ p.edges, e ∉ S) :
    (walkToDeleteEdges p hS).IsPath := by
  rw [Walk.isPath_def, support_walkToDeleteEdges]; exact hp.support_nodup

theorem adj_cycleVerts_unique (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (hJ : IsTreeOrUnicyclic (G.induce (J : Set V))) {v u₁ u₂ : J}
    (hv : v ∉ cycleVerts G J) (hu₁ : u₁ ∈ cycleVerts G J) (hu₂ : u₂ ∈ cycleVerts G J)
    (h₁ : (G.induce (J : Set V)).Adj v u₁) (h₂ : (G.induce (J : Set V)).Adj v u₂) :
    u₁ = u₂ := by
  classical
  by_contra hne
  have hU : (G.induce (J : Set V)).IsUnicyclic := by
    by_contra hnot
    have hT : (G.induce (J : Set V)).IsTree :=
      (isTreeOrUnicyclic_iff_isTree_or_isUnicyclic _).mp hJ |>.resolve_right hnot
    rw [cycleVerts_eq_empty_of_isTree G J hT] at hu₁
    exact Finset.notMem_empty _ hu₁
  let γ := hU.existsUnique_simpleCycle.choose
  obtain ⟨u₀, c₀, hc₀, hγ⟩ := γ.exists_ofWalk_eq
  have hu₁_supp : u₁ ∈ c₀.support := by
    obtain ⟨e, he, hxe⟩ := (mem_cycleVerts_iff_of_isUnicyclic G J hU γ u₁).mp hu₁
    rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff] at he
    exact mem_support_of_mem_edges c₀ he hxe
  have hc : (c₀.rotate u₁ hu₁_supp).IsCycle := hc₀.rotate hu₁_supp
  have hγc : SimpleCycle.ofWalk (c₀.rotate u₁ hu₁_supp) hc = γ := by
    rw [← hγ]; exact SimpleCycle.ofWalk_rotate c₀ hc₀ hu₁_supp
  generalize c₀.rotate u₁ hu₁_supp = c at hc hγc
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ w _ hadj₀ q₀ =>
    rcases (Walk.cons_isCycle_iff q₀ hadj₀).mp hc with ⟨hq₀, hnot_e₀⟩
    let e₀ : Sym2 J := s(u₁, w)
    have he₀ : e₀ ∈ γ.edges := by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]; exact List.mem_cons_self
    have hT : ((G.induce (J : Set V)).deleteEdges ({e₀} : Set (Sym2 J))).IsTree :=
      hU.deleteEdge_isTree_of_mem he₀
    have hv_ne₁ : v ≠ u₁ := fun h ↦ hv (h ▸ hu₁)
    have hv_ne₂ : v ≠ u₂ := fun h ↦ hv (h ▸ hu₂)
    have hw_cyc : w ∈ cycleVerts G J :=
      (mem_cycleVerts_iff_of_isUnicyclic G J hU γ w).mpr ⟨e₀, he₀, Sym2.mem_mk_right u₁ w⟩
    have hv_new : v ≠ w := fun h ↦ hv (h ▸ hw_cyc)
    have hTe₁ : ((G.induce (J : Set V)).deleteEdges ({e₀} : Set (Sym2 J))).Adj v u₁ := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨h₁, fun h ↦ ?_⟩
      rw [Set.mem_singleton_iff] at h
      rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left v u₁) with hvu | hvw
      · exact hv_ne₁ hvu
      · exact hv_new hvw
    have hTe₂ : ((G.induce (J : Set V)).deleteEdges ({e₀} : Set (Sym2 J))).Adj v u₂ := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨h₂, fun h ↦ ?_⟩
      rw [Set.mem_singleton_iff] at h
      rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left v u₂) with hvu | hvw
      · exact hv_ne₁ hvu
      · exact hv_new hvw
    have hq₀_edges : ∀ e ∈ q₀.edges, e ∉ ({e₀} : Set (Sym2 J)) := by
      intro e he hm
      rw [Set.mem_singleton_iff] at hm
      dsimp only [e₀] at hm
      exact hnot_e₀ (hm ▸ he)
    let q₀' := walkToDeleteEdges q₀ hq₀_edges
    have hq₀'_path : q₀'.IsPath := isPath_walkToDeleteEdges hq₀ hq₀_edges
    have hu₂_q₀ : u₂ ∈ q₀.support := by
      simpa [Walk.support_cons] using (mem_cycleVerts_iff_mem_support hU hc u₂).mp hu₂
    have hu₂_q₀' : u₂ ∈ q₀'.support := (support_walkToDeleteEdges q₀ hq₀_edges).symm ▸ hu₂_q₀
    let q₂ := q₀'.dropUntil u₂ hu₂_q₀'
    have hq₂_path : q₂.IsPath := hq₀'_path.dropUntil hu₂_q₀'
    have hv_not_q₀ : v ∉ q₀.support := fun hvq ↦
      hv ((mem_cycleVerts_iff_mem_support hU hc v).mpr
        (by simpa [Walk.support_cons] using hvq))
    have hv_not_q₂ : v ∉ q₂.support := fun h ↦
      hv_not_q₀ (support_walkToDeleteEdges q₀ hq₀_edges ▸
        q₀'.support_dropUntil_subset_support hu₂_q₀' h)
    let p₂ := Walk.cons hTe₁.symm (Walk.cons hTe₂ Walk.nil)
    have hp₂_path : p₂.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil]
      simp [hne, hv_ne₁.symm, hv_ne₂]
    have heq_path : p₂ = q₂.reverse :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u₁ u₂).elim
        ⟨p₂, hp₂_path⟩ ⟨q₂.reverse, hq₂_path.reverse⟩)
    have hv_p₂ : v ∈ p₂.support := by simp [p₂]
    rw [heq_path, Walk.support_reverse, List.mem_reverse] at hv_p₂
    exact hv_not_q₂ hv_p₂

end CycleVertices

/-! ### Contracted Tree Construction and Properties -/

section ContractedTreeDef

variable {V : Type*}

/-- Equivalence relation on `J` collapsing all vertices of `cycleVerts G J` into one node. -/
def contractSetoid (G : SimpleGraph V) (J : Finset V) : Setoid J where
  r x y := x = y ∨ (x ∈ cycleVerts G J ∧ y ∈ cycleVerts G J)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {_ _} h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩
      trans := fun {_ _ _} h₁ h₂ ↦ match h₁, h₂ with
        | Or.inl rfl, h => h
        | h, Or.inl rfl => h
        | Or.inr ⟨hx, _⟩, Or.inr ⟨_, hz⟩ => Or.inr ⟨hx, hz⟩ }

/-- Vertex type of the contracted tree `T(J)`. -/
@[expose] def ContractedNode (G : SimpleGraph V) (J : Finset V) : Type _ :=
  Quotient (contractSetoid G J)

/-- Classical `Fintype` instance on `ContractedNode G J` (opt-in local instance). -/
@[instance_reducible]
noncomputable def fintypeContractedNode (G : SimpleGraph V) (J : Finset V) :
    Fintype (ContractedNode G J) := by
  classical exact Quotient.fintype (contractSetoid G J)

/-- Classical `DecidableEq` instance on `ContractedNode G J` (opt-in local instance). -/
@[instance_reducible]
noncomputable def decidableEqContractedNode (G : SimpleGraph V) (J : Finset V) :
    DecidableEq (ContractedNode G J) := by
  classical exact inferInstanceAs (DecidableEq (Quotient (contractSetoid G J)))

attribute [local instance] fintypeContractedNode decidableEqContractedNode

instance instNonemptyContractedNode (G : SimpleGraph V) (J : Finset V) [Nonempty J] :
    Nonempty (ContractedNode G J) :=
  ⟨Quotient.mk (contractSetoid G J) (Classical.arbitrary J)⟩

/-- Canonical projection `node : J → T(J)`. -/
def contractNode (G : SimpleGraph V) (J : Finset V) : J → ContractedNode G J :=
  Quotient.mk (contractSetoid G J)

theorem contractNode_def (G : SimpleGraph V) (J : Finset V) (x : J) :
    contractNode G J x = Quotient.mk (contractSetoid G J) x := by rfl

theorem contractNode_surjective (G : SimpleGraph V) (J : Finset V) :
    Function.Surjective (contractNode G J) :=
  Quotient.exists_rep

theorem contractNode_eq_iff (G : SimpleGraph V) (J : Finset V) (x y : J) :
    contractNode G J x = contractNode G J y ↔
      x = y ∨ (x ∈ cycleVerts G J ∧ y ∈ cycleVerts G J) :=
  Quotient.eq (r := contractSetoid G J)

theorem contractNode_injOn_notMem {G : SimpleGraph V} {J : Finset V} {x y : J}
    (hxy : contractNode G J x = contractNode G J y) (hx : x ∉ cycleVerts G J) : x = y := by
  rcases (contractNode_eq_iff G J x y).mp hxy with rfl | ⟨hx', _⟩
  · rfl
  · exact False.elim (hx hx')

/-- Boolean indicator testing whether `ω ∈ T(J)` is the contracted cycle node. -/
noncomputable def isCycleNode (G : SimpleGraph V) (J : Finset V) (ω : ContractedNode G J) :
    Bool := by
  classical exact decide (∃ x ∈ cycleVerts G J, contractNode G J x = ω)

theorem isCycleNode_eq_true_iff (G : SimpleGraph V) (J : Finset V) (ω : ContractedNode G J) :
    isCycleNode G J ω = true ↔ ∃ x ∈ cycleVerts G J, contractNode G J x = ω := by
  classical simp [isCycleNode]

theorem isCycleNode_eq_false_iff (G : SimpleGraph V) (J : Finset V) (ω : ContractedNode G J) :
    isCycleNode G J ω = false ↔ ∀ x, contractNode G J x = ω → x ∉ cycleVerts G J := by
  classical
  simp only [isCycleNode, decide_eq_false_iff_not, not_exists, not_and]
  exact ⟨fun h x hx hmem ↦ h x hmem hx, fun h x hmem hx ↦ h x hx hmem⟩

@[simp]
theorem isCycleNode_contractNode (G : SimpleGraph V) (J : Finset V) (x : J) :
    isCycleNode G J (contractNode G J x) = true ↔ x ∈ cycleVerts G J := by
  rw [isCycleNode_eq_true_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rcases (contractNode_eq_iff G J y x).mp hyx with rfl | ⟨_, hx⟩
  · exact hy
  · exact hx

theorem existsUnique_contractNode_of_isCycleNode_false {G : SimpleGraph V} {J : Finset V}
    {ω : ContractedNode G J} (hω : isCycleNode G J ω = false) :
    ∃! x : J, contractNode G J x = ω := by
  obtain ⟨x, hx⟩ := contractNode_surjective G J ω
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hx_not : x ∉ cycleVerts G J := (isCycleNode_eq_false_iff G J ω).mp hω x hx
  exact contractNode_injOn_notMem (hy.trans hx.symm)
    fun h ↦ hx_not ((isCycleNode_contractNode G J x).mp
      (hx ▸ hy ▸ (isCycleNode_contractNode G J y).mpr h))

theorem fiber_contractNode_eq_cycleVerts_of_isCycleNode {G : SimpleGraph V} {J : Finset V}
    {ω : ContractedNode G J} (hω : isCycleNode G J ω = true) :
    Finset.univ.filter (fun x : J ↦ contractNode G J x = ω) = cycleVerts G J := by
  obtain ⟨y, hy, rfl⟩ := (isCycleNode_eq_true_iff G J ω).mp hω
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, contractNode_eq_iff]
  exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hy) (fun h' ↦ h'.1), fun hx ↦ Or.inr ⟨hx, hy⟩⟩

theorem fiber_contractNode_eq_singleton_of_isCycleNode_false {G : SimpleGraph V} {J : Finset V}
    {ω : ContractedNode G J} (hω : isCycleNode G J ω = false) {x : J}
    (hx : contractNode G J x = ω) :
    Finset.univ.filter (fun y : J ↦ contractNode G J y = ω) = {x} := by
  classical
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_contractNode_of_isCycleNode_false hω
  have hxx₀ : x = x₀ := huniq x hx
  subst hxx₀
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hx₀⟩

/-- The contracted tree `T(J)` on `ContractedNode G J`. -/
def contractedTree (G : SimpleGraph V) (J : Finset V) : SimpleGraph (ContractedNode G J) where
  Adj ω₁ ω₂ := ω₁ ≠ ω₂ ∧ ∃ u v : J, contractNode G J u = ω₁ ∧ contractNode G J v = ω₂ ∧
    (G.induce (J : Set V)).Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem contractedTree_adj_iff (G : SimpleGraph V) (J : Finset V)
    (ω₁ ω₂ : ContractedNode G J) :
    (contractedTree G J).Adj ω₁ ω₂ ↔ ω₁ ≠ ω₂ ∧ ∃ u v : J,
      contractNode G J u = ω₁ ∧ contractNode G J v = ω₂ ∧ (G.induce (J : Set V)).Adj u v :=
  Iff.rfl

theorem contractedTree_adj_of_not_isCycleNode {G : SimpleGraph V} {J : Finset V} {u₁ u₂ : J}
    (h₁ : isCycleNode G J (contractNode G J u₁) = false)
    (h₂ : isCycleNode G J (contractNode G J u₂) = false) :
    (contractedTree G J).Adj (contractNode G J u₁) (contractNode G J u₂) ↔
      (G.induce (J : Set V)).Adj u₁ u₂ := by
  rw [contractedTree_adj_iff]
  constructor
  · rintro ⟨_, a, b, ha, hb, hab⟩
    have ha₁ : a = u₁ := contractNode_injOn_notMem ha ((isCycleNode_eq_false_iff G J _).mp h₁ a ha)
    have hb₂ : b = u₂ := contractNode_injOn_notMem hb ((isCycleNode_eq_false_iff G J _).mp h₂ b hb)
    exact ha₁ ▸ hb₂ ▸ hab
  · intro hadj
    refine ⟨fun heq ↦ hadj.ne ?_, u₁, u₂, rfl, rfl, hadj⟩
    exact contractNode_injOn_notMem heq ((isCycleNode_eq_false_iff G J _).mp h₁ u₁ rfl)

theorem adj_cycleVerts_unique_of_contractedTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (hJ : IsTreeOrUnicyclic (G.induce (J : Set V)))
    {ω₁ ω₂ : ContractedNode G J} (h₁ : isCycleNode G J ω₁ = false)
    (h₂ : isCycleNode G J ω₂ = true) (hadj : (contractedTree G J).Adj ω₁ ω₂)
    {u₁ : J} (hu₁ : contractNode G J u₁ = ω₁) :
    ∃! u₂ : J, contractNode G J u₂ = ω₂ ∧ (G.induce (J : Set V)).Adj u₁ u₂ := by
  obtain ⟨_, a, b, ha, hb, hab⟩ := (contractedTree_adj_iff G J ω₁ ω₂).mp hadj
  have ha₁ : a = u₁ :=
    contractNode_injOn_notMem (ha.trans hu₁.symm)
      ((isCycleNode_eq_false_iff G J ω₁).mp h₁ a ha)
  subst ha₁
  refine ⟨b, ⟨hb, hab⟩, fun c ⟨hc, hac⟩ ↦ ?_⟩
  have hu₁_not : a ∉ cycleVerts G J := (isCycleNode_eq_false_iff G J ω₁).mp h₁ a ha
  have hb_cyc : b ∈ cycleVerts G J := (isCycleNode_contractNode G J b).mp (hb ▸ h₂)
  have hc_cyc : c ∈ cycleVerts G J := (isCycleNode_contractNode G J c).mp (hc ▸ h₂)
  exact adj_cycleVerts_unique G J hJ hu₁_not hc_cyc hb_cyc hac hab

private lemma walk_contractedTree_of_walk {G : SimpleGraph V} {J : Finset V} {u v : J}
    (p : (G.induce (J : Set V)).Walk u v) :
    ∃ q : (contractedTree G J).Walk (contractNode G J u) (contractNode G J v),
      q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c hadj p ih =>
    obtain ⟨q, hlen⟩ := ih
    by_cases heq : contractNode G J a = contractNode G J b
    · exact ⟨q.copy heq.symm rfl, by rw [Walk.length_copy, Walk.length_cons]; omega⟩
    · refine ⟨.cons ((contractedTree_adj_iff G J _ _).mpr ⟨heq, a, b, rfl, rfl, hadj⟩) q, ?_⟩
      rw [Walk.length_cons, Walk.length_cons]; omega

theorem dist_contractedTree_le (G : SimpleGraph V) (J : Finset V)
    (hconn : (G.induce (J : Set V)).Connected) (u v : J) :
    (contractedTree G J).dist (contractNode G J u) (contractNode G J v) ≤
      (G.induce (J : Set V)).dist u v := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hlen⟩ := walk_contractedTree_of_walk p
  exact (SimpleGraph.dist_le q).trans (hlen.trans hp.le)

theorem connected_contractedTree (G : SimpleGraph V) (J : Finset V)
    (hconn : (G.induce (J : Set V)).Connected) : (contractedTree G J).Connected := by
  have : Nonempty J := hconn.nonempty
  refine Connected.mk (nonempty := inferInstance) fun ω₁ ω₂ ↦ ?_
  obtain ⟨u, rfl⟩ := contractNode_surjective G J ω₁
  obtain ⟨v, rfl⟩ := contractNode_surjective G J ω₂
  obtain ⟨p⟩ := hconn u v
  exact ⟨(walk_contractedTree_of_walk p).choose⟩

private lemma card_contractedNode_add_cycleVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (hU : (G.induce (J : Set V)).IsUnicyclic) :
    Fintype.card (ContractedNode G J) + (cycleVerts G J).card = J.card + 1 := by
  classical
  have hcyc_pos : 0 < (cycleVerts G J).card := by
    have := three_le_card_cycleVerts G J hU; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hcyc_pos
  let S : Finset J := insert x₀ (Finset.univ \ cycleVerts G J)
  have hx₀_not : x₀ ∉ Finset.univ \ cycleVerts G J := fun h ↦ (Finset.mem_sdiff.mp h).2 hx₀
  have hS_card : S.card = (Finset.univ \ cycleVerts G J).card + 1 :=
    Finset.card_insert_of_notMem hx₀_not
  have hsdiff_card : (Finset.univ \ cycleVerts G J).card + (cycleVerts G J).card = J.card := by
    simpa [Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cycleVerts G J))
  have hbij : Fintype.card (ContractedNode G J) = S.card := by
    rw [← Finset.card_univ]
    refine Eq.symm (Finset.card_bij (s := S) (t := (Finset.univ : Finset (ContractedNode G J)))
      (fun x _ ↦ contractNode G J x) (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ ?_)
      (fun ω _ ↦ ?_))
    · rcases (contractNode_eq_iff G J a b).mp hab with rfl | ⟨ha_cyc, hb_cyc⟩
      · rfl
      · have ha' := (Finset.mem_insert.mp ha).resolve_right
          fun h ↦ (Finset.mem_sdiff.mp h).2 ha_cyc
        have hb' := (Finset.mem_insert.mp hb).resolve_right
          fun h ↦ (Finset.mem_sdiff.mp h).2 hb_cyc
        exact ha'.trans hb'.symm
    · obtain ⟨x, rfl⟩ := contractNode_surjective G J ω
      by_cases hx : x ∈ cycleVerts G J
      · exact ⟨x₀, Finset.mem_insert_self _ _,
          (contractNode_eq_iff G J x₀ x).mpr (Or.inr ⟨hx₀, hx⟩)⟩
      · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩
  omega

theorem isTree_contractedTree (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (hJ : IsTreeOrUnicyclic (G.induce (J : Set V))) : (contractedTree G J).IsTree := by
  classical
  have hconn := connected_contractedTree G J hJ.1
  have hcard_lb : Fintype.card (ContractedNode G J) ≤
      (contractedTree G J).edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  have hcard_ub : (contractedTree G J).edgeFinset.card + 1 ≤
      Fintype.card (ContractedNode G J) := by
    rcases (isTreeOrUnicyclic_iff_isTree_or_isUnicyclic _).mp hJ with hT | hU
    · have hcyc : cycleVerts G J = ∅ := cycleVerts_eq_empty_of_isTree G J hT
      have hinj : Function.Injective (contractNode G J) := fun a b hab ↦
        contractNode_injOn_notMem hab (by simp [hcyc])
      let e : G.induce (J : Set V) ≃g contractedTree G J :=
        { toEquiv := Equiv.ofBijective (contractNode G J) ⟨hinj, contractNode_surjective G J⟩
          map_rel_iff' := fun {a b} ↦
            ⟨fun ⟨_, u, v, hu, hv, huv⟩ ↦ by rwa [← hinj hu, ← hinj hv],
             fun hadj ↦ ⟨fun heq ↦ hadj.ne (hinj heq), a, b, rfl, rfl, hadj⟩⟩ }
      have hT' : (contractedTree G J).IsTree := e.symm.isTree_iff.mpr hT
      have hcard := hT'.card_edgeFinset
      omega
    · let γ := hU.existsUnique_simpleCycle.choose
      let G_J := G.induce (J : Set V)
      have hsub : (contractedTree G J).edgeFinset ⊆
          (G_J.edgeFinset \ γ.edges).image (Sym2.map (contractNode G J)) := by
        intro e' he'
        rw [mem_edgeFinset] at he'
        induction e' using Sym2.ind with
        | _ ω₁ ω₂ =>
          rw [mem_edgeSet, contractedTree_adj_iff] at he'
          obtain ⟨hne, u, v, rfl, rfl, huv⟩ := he'
          refine Finset.mem_image.mpr ⟨s(u, v), Finset.mem_sdiff.mpr
            ⟨mem_edgeFinset.mpr huv, fun hmem ↦ hne ?_⟩, rfl⟩
          have hu_cyc : u ∈ cycleVerts G J :=
            (mem_cycleVerts_iff_of_isUnicyclic G J hU γ u).mpr
              ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩
          have hv_cyc : v ∈ cycleVerts G J :=
            (mem_cycleVerts_iff_of_isUnicyclic G J hU γ v).mpr
              ⟨s(u, v), hmem, Sym2.mem_mk_right u v⟩
          exact (contractNode_eq_iff G J u v).mpr (Or.inr ⟨hu_cyc, hv_cyc⟩)
      have hle_diff : (contractedTree G J).edgeFinset.card ≤ (G_J.edgeFinset \ γ.edges).card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      have hγ_sub : γ.edges ⊆ G_J.edgeFinset := fun e he ↦
        mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
      have hdiff_eq := Finset.card_sdiff_add_card_eq_card hγ_sub
      have hγ_card := card_edges_eq_card_cycleVerts G J hU γ
      have hGJ_card : G_J.edgeFinset.card = J.card := by simpa [G_J] using hU.2
      have hnode_card := card_contractedNode_add_cycleVerts G J hU
      omega
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  exact ⟨hconn, le_antisymm hcard_ub hcard_lb⟩

end ContractedTreeDef

/-! ### Boundary, Good/Bad Marking, Good Balls, and Decomposed Costs -/

section BoundaryAndCosts

attribute [local instance] fintypeContractedNode decidableEqContractedNode

variable {V : Type*}

/-- The boundary `Σ ⊆ J` of vertices within `G`-distance `r + R + 3` of `V \ J`. -/
noncomputable def contractBoundary (G : SimpleGraph V) (J : Finset V) (r R : ℕ) : Finset J := by
  classical
  exact Finset.univ.filter fun u : J ↦
    ∃ x : V, x ∉ J ∧ G.Reachable u.1 x ∧ G.dist u.1 x ≤ r + R + 3

@[simp]
theorem mem_contractBoundary {G : SimpleGraph V} {J : Finset V} {r R : ℕ} {u : J} :
    u ∈ contractBoundary G J r R ↔
      ∃ x : V, x ∉ J ∧ G.Reachable u.1 x ∧ G.dist u.1 x ≤ r + R + 3 := by
  classical simp [contractBoundary]

theorem mem_J_of_notMem_contractBoundary_of_dist_le [Fintype V] (G : SimpleGraph V) (J : Finset V)
    {r R k : ℕ} {u : J} (hu : u ∉ contractBoundary G J r R) (hk : k ≤ r + R + 3) {x : V}
    (hx : x ∈ closedBall G u.1 k) : x ∈ J := by
  by_contra hxJ
  obtain ⟨hreach, hdist⟩ := mem_closedBall.mp hx
  exact hu (mem_contractBoundary.mpr ⟨x, hxJ, hreach, hdist.trans hk⟩)

theorem mem_J_of_notMem_contractBoundary_adj (G : SimpleGraph V) (J : Finset V)
    {r R : ℕ} {u : J} (hu : u ∉ contractBoundary G J r R) {y : V} (hadj : G.Adj u.1 y) :
    y ∈ J := by
  by_contra hyJ
  exact hu (mem_contractBoundary.mpr
    ⟨y, hyJ, hadj.reachable, (dist_eq_one_iff_adj.mpr hadj).le.trans (by omega)⟩)

theorem induce_dist_le_dist_of_notMem_contractBoundary [Fintype V] (G : SimpleGraph V)
    (J : Finset V) {r R k : ℕ} {u : J} (hu : u ∉ contractBoundary G J r R) (hk : k ≤ r + R + 3)
    {x : V} (hx : x ∈ closedBall G u.1 k) :
    ∃ hxJ : x ∈ J, (G.induce (J : Set V)).dist u ⟨x, hxJ⟩ ≤ G.dist u.1 x := by
  classical
  have hxJ := mem_J_of_notMem_contractBoundary_of_dist_le G J hu hk hx
  refine ⟨hxJ, ?_⟩
  obtain ⟨hreach, hdist⟩ := mem_closedBall.mp hx
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hsub : ∀ z ∈ p.support, z ∈ (J : Set V) := fun z hz ↦ by
    refine mem_J_of_notMem_contractBoundary_of_dist_le G J hu hk (mem_closedBall.mpr
      ⟨⟨p.takeUntil z hz⟩, ?_⟩)
    exact (SimpleGraph.dist_le (p.takeUntil z hz)).trans
      ((Walk.length_takeUntil_le_length p hz).trans (hp ▸ hdist))
  let pJ := p.induce (J : Set V) hsub
  have hlen : pJ.length = G.dist u.1 x := by
    have hm := Walk.length_map (Embedding.induce (J : Set V)).toHom pJ
    rw [Walk.map_induce] at hm; exact hm.symm.trans hp
  exact hlen ▸ SimpleGraph.dist_le pJ

/-- Initial bad marking on `T(J)`: cycle nodes and nodes containing a vertex of `badVerts`. -/
noncomputable def contractIsBadInit (G : SimpleGraph V) (J badVerts : Finset V)
    (ω : ContractedNode G J) : Bool := by
  classical
  exact isCycleNode G J ω || decide (∃ x : J, contractNode G J x = ω ∧ x.1 ∈ badVerts)

theorem contractIsBadInit_eq_true_iff (G : SimpleGraph V) (J badVerts : Finset V)
    (ω : ContractedNode G J) :
    contractIsBadInit G J badVerts ω = true ↔
      isCycleNode G J ω = true ∨ ∃ x : J, contractNode G J x = ω ∧ x.1 ∈ badVerts := by
  classical simp [contractIsBadInit]

/-- Good/bad marking on `T(J)`: `ω` is good iff no node within `T(J)`-distance `r` of `ω` is
initially bad. -/
noncomputable def contractIsGood (G : SimpleGraph V) (J badVerts : Finset V) (r : ℕ)
    (ω : ContractedNode G J) : Bool := by
  classical
  exact !decide (∃ ω' : ContractedNode G J,
    contractIsBadInit G J badVerts ω' = true ∧ (contractedTree G J).dist ω ω' ≤ r)

theorem contractIsGood_eq_true_iff (G : SimpleGraph V) (J badVerts : Finset V) (r : ℕ)
    (ω : ContractedNode G J) :
    contractIsGood G J badVerts r ω = true ↔
      ∀ ω' : ContractedNode G J, contractIsBadInit G J badVerts ω' = true →
        r < (contractedTree G J).dist ω ω' := by
  classical simp [contractIsGood]

theorem contractIsGood_eq_false_iff (G : SimpleGraph V) (J badVerts : Finset V) (r : ℕ)
    (ω : ContractedNode G J) :
    contractIsGood G J badVerts r ω = false ↔
      ∃ ω' : ContractedNode G J, contractIsBadInit G J badVerts ω' = true ∧
        (contractedTree G J).dist ω ω' ≤ r := by
  classical simp [contractIsGood]

theorem isCycleNode_eq_false_of_contractIsGood {G : SimpleGraph V} {J badVerts : Finset V}
    {r : ℕ} {ω : ContractedNode G J} (hgood : contractIsGood G J badVerts r ω = true) :
    isCycleNode G J ω = false := by
  rw [contractIsGood_eq_true_iff] at hgood
  cases h : isCycleNode G J ω
  · rfl
  · have hlt := hgood ω ((contractIsBadInit_eq_true_iff G J badVerts ω).mpr (Or.inl h))
    simp at hlt

theorem closedBall_good_verts_properties [Fintype V] (G : SimpleGraph V) (J badVerts : Finset V)
    (hconn : (G.induce (J : Set V)).Connected) {r R : ℕ} {v : J}
    (hvBnd : v ∉ contractBoundary G J r R)
    (hgood : contractIsGood G J badVerts r (contractNode G J v) = true)
    {x : V} (hx : x ∈ closedBall G v.1 r) :
    ∃ hxJ : x ∈ J,
      isCycleNode G J (contractNode G J ⟨x, hxJ⟩) = false ∧ x ∉ badVerts := by
  obtain ⟨hxJ, hdJ⟩ := induce_dist_le_dist_of_notMem_contractBoundary G J hvBnd (by omega) hx
  have hdr : (contractedTree G J).dist (contractNode G J v) (contractNode G J ⟨x, hxJ⟩) ≤ r :=
    (dist_contractedTree_le G J hconn v ⟨x, hxJ⟩).trans (hdJ.trans (mem_closedBall.mp hx).2)
  have hnot_bad : contractIsBadInit G J badVerts (contractNode G J ⟨x, hxJ⟩) = false := by
    rw [contractIsGood_eq_true_iff] at hgood
    cases h : contractIsBadInit G J badVerts (contractNode G J ⟨x, hxJ⟩)
    · rfl
    · have := hgood _ h; omega
  refine ⟨hxJ, ?_, ?_⟩
  · cases h : isCycleNode G J (contractNode G J ⟨x, hxJ⟩)
    · rfl
    · have hbad : contractIsBadInit G J badVerts (contractNode G J ⟨x, hxJ⟩) = true :=
        (contractIsBadInit_eq_true_iff G J badVerts _).mpr (Or.inl h)
      rw [hbad] at hnot_bad; simp at hnot_bad
  · intro hx_bad
    have hbad : contractIsBadInit G J badVerts (contractNode G J ⟨x, hxJ⟩) = true :=
      (contractIsBadInit_eq_true_iff G J badVerts _).mpr (Or.inr ⟨⟨x, hxJ⟩, rfl, hx_bad⟩)
    rw [hbad] at hnot_bad; simp at hnot_bad

theorem disjoint_closedBall_badVerts_of_contractIsGood [Fintype V] (G : SimpleGraph V)
    (J badVerts : Finset V) (hconn : (G.induce (J : Set V)).Connected) {r R : ℕ} {v : J}
    (hvBnd : v ∉ contractBoundary G J r R)
    (hgood : contractIsGood G J badVerts r (contractNode G J v) = true) :
    Disjoint (closedBall G v.1 r) badVerts :=
  Finset.disjoint_left.mpr fun _ hx ↦
    (closedBall_good_verts_properties G J badVerts hconn hvBnd hgood hx).2.2

theorem isTree_closedBall_of_contractIsGood [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (hJ : IsTreeOrUnicyclic (G.induce (J : Set V))) (badVerts : Finset V)
    {r R : ℕ} {v : J} (hvBnd : v ∉ contractBoundary G J r R)
    (hgood : contractIsGood G J badVerts r (contractNode G J v) = true) :
    (G.induce (closedBall G v.1 r : Set V)).IsTree := by
  classical
  have : Nonempty (closedBall G v.1 r : Set V) := ⟨⟨v.1, mem_closedBall_self G v.1 r⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have hreach : ∀ c : (closedBall G v.1 r : Set V),
        (G.induce (closedBall G v.1 r : Set V)).Reachable
          ⟨v.1, mem_closedBall_self G v.1 r⟩ c := fun c ↦ by
      rcases c with ⟨c, hc⟩
      obtain ⟨hcr, hcd⟩ := mem_closedBall.mp hc
      obtain ⟨p, hp⟩ := hcr.exists_walk_length_eq_dist
      refine ⟨p.induce (closedBall G v.1 r : Set V) fun z hz ↦ mem_closedBall.mpr
        ⟨⟨p.takeUntil z hz⟩, (SimpleGraph.dist_le _).trans
          ((Walk.length_takeUntil_le_length p hz).trans (hp ▸ hcd))⟩⟩
    exact (hreach a).symm.trans (hreach b)
  · have hmemJ : ∀ x : (closedBall G v.1 r : Set V), x.1 ∈ J := fun x ↦
      (closedBall_good_verts_properties G J badVerts hJ.1 hvBnd hgood x.2).1
    let f : G.induce (closedBall G v.1 r : Set V) →g contractedTree G J :=
      { toFun := fun x ↦ contractNode G J ⟨x.1, hmemJ x⟩
        map_rel' := by
          intro a b hab
          have ha_not :=
            (closedBall_good_verts_properties G J badVerts hJ.1 hvBnd hgood a.2).2.1
          have hb_not :=
            (closedBall_good_verts_properties G J badVerts hJ.1 hvBnd hgood b.2).2.1
          exact (contractedTree_adj_of_not_isCycleNode ha_not hb_not).mpr hab }
    have hinj : Function.Injective f := fun a b hab ↦ by
      have ha_not : (⟨a.1, hmemJ a⟩ : J) ∉ cycleVerts G J := by
        rw [← isCycleNode_contractNode G J]
        simp [(closedBall_good_verts_properties G J badVerts hJ.1 hvBnd hgood a.2).2.1]
      have hval : (a.1 : V) = b.1 :=
        congrArg (Subtype.val : J → V)
          (contractNode_injOn_notMem (G := G) (J := J) hab ha_not)
      exact Subtype.ext hval
    exact (isTree_contractedTree G J hJ).isAcyclic.comap f hinj

/-- Vertex cost function on `T(J)` for `lem:CI-by-local-message`. -/
noncomputable def contractCost (G : SimpleGraph V) (J : Finset V) (r R : ℕ) (A W : ℝ)
    (ω : ContractedNode G J) : ℝ := by
  classical
  exact if isCycleNode G J ω then
    A * ((cycleVerts G J).filter (fun x ↦ x ∉ contractBoundary G J r R)).card +
      W * ((cycleVerts G J).filter (fun x ↦ x ∈ contractBoundary G J r R)).card
  else if ∃ x : J, contractNode G J x = ω ∧ x ∈ contractBoundary G J r R then W else A

/-- Majorant cost `cost_Y` on `T(J)` (`prop:decomposed-message-property`). -/
noncomputable def contractCostY (G : SimpleGraph V) (J : Finset V) (A : ℝ)
    (ω : ContractedNode G J) : ℝ :=
  if isCycleNode G J ω then A * (cycleVerts G J).card else A

/-- Boundary indicator cost `cost_Z` on `T(J)` (`prop:decomposed-message-property`). -/
noncomputable def contractCostZ (G : SimpleGraph V) (J : Finset V) (r R : ℕ)
    (ω : ContractedNode G J) : ℝ := by
  classical
  exact if isCycleNode G J ω then
    ((cycleVerts G J).filter (fun x ↦ x ∈ contractBoundary G J r R)).card
  else if ∃ x : J, contractNode G J x = ω ∧ x ∈ contractBoundary G J r R then 1 else 0

theorem contractCost_of_isCycleNode [DecidableEq V] {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {A W : ℝ} {ω : ContractedNode G J} (hω : isCycleNode G J ω = true) :
    contractCost G J r R A W ω =
      A * ((cycleVerts G J).filter (fun x ↦ x ∉ contractBoundary G J r R)).card +
        W * ((cycleVerts G J).filter (fun x ↦ x ∈ contractBoundary G J r R)).card := by
  classical
  dsimp only [contractCost]
  rw [hω]
  simp only [↓reduceIte]
  convert rfl

theorem contractCost_of_not_isCycleNode_mem_boundary {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {A W : ℝ} {x : J} (hx_cyc : isCycleNode G J (contractNode G J x) = false)
    (hxBnd : x ∈ contractBoundary G J r R) :
    contractCost G J r R A W (contractNode G J x) = W := by
  classical
  have hex : ∃ y : J, contractNode G J y = contractNode G J x ∧
      y ∈ contractBoundary G J r R := ⟨x, rfl, hxBnd⟩
  dsimp only [contractCost]
  rw [hx_cyc]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left_iff.mpr fun h ↦ absurd hex h]

theorem contractCost_of_not_isCycleNode_notMem_boundary {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {A W : ℝ} {x : J} (hx_cyc : isCycleNode G J (contractNode G J x) = false)
    (hxBnd : x ∉ contractBoundary G J r R) :
    contractCost G J r R A W (contractNode G J x) = A := by
  classical
  have hnot : ¬ ∃ y : J, contractNode G J y = contractNode G J x ∧
      y ∈ contractBoundary G J r R := by
    rintro ⟨y, hyx, hyBnd⟩
    have hy_eq : y = x :=
      contractNode_injOn_notMem hyx ((isCycleNode_eq_false_iff G J _).mp hx_cyc y hyx)
    exact hxBnd (hy_eq ▸ hyBnd)
  dsimp only [contractCost]
  rw [hx_cyc]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

theorem contractCostZ_of_not_isCycleNode_mem_boundary {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {x : J} (hx_cyc : isCycleNode G J (contractNode G J x) = false)
    (hxBnd : x ∈ contractBoundary G J r R) :
    contractCostZ G J r R (contractNode G J x) = 1 := by
  classical
  have hex : ∃ y : J, contractNode G J y = contractNode G J x ∧
      y ∈ contractBoundary G J r R := ⟨x, rfl, hxBnd⟩
  dsimp only [contractCostZ]
  rw [hx_cyc]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left_iff.mpr fun h ↦ absurd hex h]

theorem contractCostZ_of_isCycleNode [DecidableEq V] {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {ω : ContractedNode G J} (hω : isCycleNode G J ω = true) :
    contractCostZ G J r R ω =
      ((cycleVerts G J).filter (fun x ↦ x ∈ contractBoundary G J r R)).card := by
  classical
  dsimp only [contractCostZ]
  rw [hω]
  simp only [↓reduceIte]
  convert rfl

theorem contractCostZ_of_not_isCycleNode_notMem_boundary {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {x : J} (hx_cyc : isCycleNode G J (contractNode G J x) = false)
    (hxBnd : x ∉ contractBoundary G J r R) :
    contractCostZ G J r R (contractNode G J x) = 0 := by
  classical
  have hnot : ¬ ∃ y : J, contractNode G J y = contractNode G J x ∧
      y ∈ contractBoundary G J r R := by
    rintro ⟨y, hyx, hyBnd⟩
    have hy_eq : y = x :=
      contractNode_injOn_notMem hyx ((isCycleNode_eq_false_iff G J _).mp hx_cyc y hyx)
    exact hxBnd (hy_eq ▸ hyBnd)
  dsimp only [contractCostZ]
  rw [hx_cyc]
  simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

theorem contractCostZ_def (G : SimpleGraph V) (J : Finset V) (r R : ℕ)
    (ω : ContractedNode G J) :
    contractCostZ G J r R ω =
      if isCycleNode G J ω then
        ((@Finset.filter J (fun x ↦ x ∈ contractBoundary G J r R)
          (Classical.decPred _) (cycleVerts G J)).card : ℝ)
      else
        @ite ℝ (∃ x : J, contractNode G J x = ω ∧ x ∈ contractBoundary G J r R)
          (Classical.propDecidable _) 1 0 := by
  classical
  dsimp only [contractCostZ]
  split_ifs <;> simp_all

theorem contractCostY_def (G : SimpleGraph V) (J : Finset V) (A : ℝ)
    (ω : ContractedNode G J) :
    contractCostY G J A ω = if isCycleNode G J ω then A * (cycleVerts G J).card else A := by
  rfl

theorem contractCostY_of_isCycleNode {G : SimpleGraph V} {J : Finset V} {A : ℝ}
    {ω : ContractedNode G J} (hω : isCycleNode G J ω = true) :
    contractCostY G J A ω = A * (cycleVerts G J).card := by
  rw [contractCostY_def, hω]; simp

theorem contractCostY_of_not_isCycleNode {G : SimpleGraph V} {J : Finset V} {A : ℝ}
    {ω : ContractedNode G J} (hω : isCycleNode G J ω = false) :
    contractCostY G J A ω = A := by
  rw [contractCostY_def, hω]; simp

theorem contractCost_nonneg {G : SimpleGraph V} {J : Finset V} {r R : ℕ} {A W : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (ω : ContractedNode G J) : 0 ≤ contractCost G J r R A W ω := by
  classical dsimp only [contractCost]; split_ifs <;> positivity

theorem contractCostY_nonneg {G : SimpleGraph V} {J : Finset V} {A : ℝ}
    (hA : 0 ≤ A) (ω : ContractedNode G J) : 0 ≤ contractCostY G J A ω := by
  dsimp only [contractCostY]; split_ifs <;> positivity

theorem contractCostZ_nonneg (G : SimpleGraph V) (J : Finset V) (r R : ℕ)
    (ω : ContractedNode G J) : 0 ≤ contractCostZ G J r R ω := by
  classical dsimp only [contractCostZ]; split_ifs <;> positivity

theorem contractCost_le_add_mul {G : SimpleGraph V} {J : Finset V} {r R : ℕ} {A W : ℝ}
    (hA : 0 ≤ A) (ω : ContractedNode G J) :
    contractCost G J r R A W ω ≤ contractCostY G J A ω + W * contractCostZ G J r R ω := by
  classical
  dsimp only [contractCost, contractCostY, contractCostZ]
  split_ifs
  · have hle : (((cycleVerts G J).filter
        (fun x ↦ x ∉ contractBoundary G J r R)).card : ℝ) ≤ (cycleVerts G J).card := by
      exact_mod_cast Finset.card_filter_le _ _
    nlinarith
  · linarith
  · linarith

theorem contractCostZ_le_div {G : SimpleGraph V} {J : Finset V} {r R : ℕ} {A : ℝ}
    (hA : 0 < A) (ω : ContractedNode G J) :
    contractCostZ G J r R ω ≤ contractCostY G J A ω / A := by
  classical
  dsimp only [contractCostY, contractCostZ]
  split_ifs
  · have hle : (((cycleVerts G J).filter
        (fun x ↦ x ∈ contractBoundary G J r R)).card : ℝ) ≤ (cycleVerts G J).card := by
      exact_mod_cast Finset.card_filter_le _ _
    calc (((cycleVerts G J).filter (fun x ↦ x ∈ contractBoundary G J r R)).card : ℝ)
        ≤ (cycleVerts G J).card := hle
      _ = A * (cycleVerts G J).card / A := by field_simp [hA.ne']
  · simp [div_self hA.ne']
  · simp [div_self hA.ne']

theorem le_contractCost_of_mem_contractBoundary {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) {x : J}
    (hxBnd : x ∈ contractBoundary G J r R) :
    W ≤ contractCost G J r R A W (contractNode G J x) := by
  classical
  cases hc : isCycleNode G J (contractNode G J x)
  · rw [contractCost_of_not_isCycleNode_mem_boundary hc hxBnd]
  · rw [contractCost_of_isCycleNode hc]
    have hx_cyc : x ∈ cycleVerts G J := (isCycleNode_contractNode G J x).mp hc
    have hpos : (1 : ℝ) ≤
        ((cycleVerts G J).filter (fun y ↦ y ∈ contractBoundary G J r R)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_cyc, hxBnd⟩⟩
    nlinarith [show (0 : ℝ) ≤
      A * ((cycleVerts G J).filter (fun y ↦ y ∉ contractBoundary G J r R)).card from by
        positivity]

theorem contractCost_eq_mul_fiber_of_notMem_boundary {G : SimpleGraph V} {J : Finset V}
    {r R : ℕ} {A W : ℝ} {ω : ContractedNode G J}
    (hω : ∀ x : J, contractNode G J x = ω → x ∉ contractBoundary G J r R) :
    contractCost G J r R A W ω =
      A * ((Finset.univ.filter fun x : J ↦ contractNode G J x = ω).card : ℝ) := by
  classical
  cases hc : isCycleNode G J ω
  · obtain ⟨x, hx⟩ := contractNode_surjective G J ω
    rw [fiber_contractNode_eq_singleton_of_isCycleNode_false hc hx]
    rw [← hx, contractCost_of_not_isCycleNode_notMem_boundary (hx ▸ hc) (hω x hx)]
    simp
  · rw [contractCost_of_isCycleNode hc, fiber_contractNode_eq_cycleVerts_of_isCycleNode hc]
    have hfib := fiber_contractNode_eq_cycleVerts_of_isCycleNode hc
    have hfilt₁ : (cycleVerts G J).filter (fun x ↦ x ∉ contractBoundary G J r R) =
        cycleVerts G J := Finset.filter_true_of_mem fun x hx ↦ by
      rw [← hfib] at hx
      exact hω x (Finset.mem_filter.mp hx).2
    have hfilt₂ : (cycleVerts G J).filter (fun x ↦ x ∈ contractBoundary G J r R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hm
      rw [← hfib] at hx
      exact hω x (Finset.mem_filter.mp hx).2 hm
    rw [hfilt₁, hfilt₂]
    simp

/-- Decomposed message property (`prop:decomposed-message-property`) on the contracted tree
`T(J)`. -/
theorem prop_decomposed_message_property (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (hJ : IsTreeOrUnicyclic (G.induce (J : Set V))) (badVerts : Finset V) (r R : ℕ) {A W : ℝ}
    (hA : 0 < A) (hW : 0 ≤ W) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα : α₀ ≤ α₁)
    (ρ : ContractedNode G J) {ℓ : ℕ}
    (hgood : ∀ u : ContractedNode G J, 0 < contractCostZ G J r R u →
      ℓ ≤ (((treePathVertices (isTree_contractedTree G J hJ) ρ u).erase u).filter
        (fun x ↦ contractIsGood G J badVerts r x = true)).card) :
    treeMessage (isTree_contractedTree G J hJ) (contractIsGood G J badVerts r)
        (contractCost G J r R A W) α₀ ρ ≤
      treeMessage (isTree_contractedTree G J hJ) (contractIsGood G J badVerts r)
        (contractCostY G J A) α₀ ρ +
      W * treeMessage (isTree_contractedTree G J hJ) (contractIsGood G J badVerts r)
        (contractCostZ G J r R) α₀ ρ ∧
    treeMessage (isTree_contractedTree G J hJ) (contractIsGood G J badVerts r)
        (contractCostZ G J r R) α₀ ρ ≤
      treeMessage (isTree_contractedTree G J hJ) (contractIsGood G J badVerts r)
        (contractCostY G J A) α₀ ρ / A ∧
    treeMessage (isTree_contractedTree G J hJ) (contractIsGood G J badVerts r)
        (contractCostZ G J r R) α₀ ρ ≤
      (α₀ / α₁) ^ ℓ *
        treeMessage (isTree_contractedTree G J hJ) (contractIsGood G J badVerts r)
          (contractCostZ G J r R) α₁ ρ := by
  let hT := isTree_contractedTree G J hJ
  let g := contractIsGood G J badVerts r
  refine ⟨treeMessage_le_add_mul hT g _ _ _ hα₀.le hW
      (contractCost_le_add_mul hA.le) ρ,
    treeMessage_le_div hT g _ _ hα₀.le hA (contractCostZ_le_div hA) ρ,
    treeMessage_alpha_ratio_le hT g _ hα₀ hα (contractCostZ_nonneg G J r R) hgood⟩

end BoundaryAndCosts

end Papers.arxiv_2610_25391
