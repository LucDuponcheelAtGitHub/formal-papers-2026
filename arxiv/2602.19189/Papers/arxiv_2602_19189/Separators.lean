module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.CliqueMinimalSeparator
public import PaperLib.Combinatorics.SimpleGraph.MinimalSeparator

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Neighborhoods, Internal Path Vertices, Clique Minimal Separators, and Atoms

This module formalizes the foundational graph-theoretic definitions from Section 2
of Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive decomposition algorithm for undirected
graphs* (`arXiv:2602.19189v1`), built directly on canonical `SimpleGraph` carriers
(`SimpleGraph.closedNeighborSet`, `SimpleGraph.externalNeighborSet`,
`SimpleGraph.setClosedNeighborSet`, `SimpleGraph.IsVertexSep`, `SimpleGraph.IsMinVertexSep`,
`SimpleGraph.IsMinimalSeparator`, `SimpleGraph.IsFullComponentOf`, and
`PaperLib.Combinatorics.SimpleGraph.CliqueMinimalSeparator`):

1. **Neighborhoods and internal path vertices**:
   - Connectedness of `G.induce (G.closedNeighborSet v)` and paper-form identities for
     `G.closedNeighborSet v`, `G.externalNeighborSet A`, and `G.setClosedNeighborSet A`.
   - Internal vertices `walkInternalVerts p` ($V^o(l_{uv})$) of a walk `p : G.Walk u v`, and
     agreement with `{w : V | w ∈ p.support.tail.dropLast}` on simple paths.
2. **Induced connected components, clique minimal separators, decompositions, and atoms**:
   - 1-to-1 paper-namespace recall of `SimpleGraph.IsConnectedComponentOf`,
     `SimpleGraph.connectedComponentOf`, `SimpleGraph.IsCliqueMinimalSeparator`,
     `SimpleGraph.IsCliqueSepDecomp`, `SimpleGraph.HasCliqueMinimalSeparatorIn`,
     `SimpleGraph.IsPrimeSubgraph`, and `SimpleGraph.IsAtom` together with their full-component,
     decomposition, finiteness, and induced-subgraph characterization theorems.

## Main declarations

- `Papers.arxiv_2602_19189.connected_induce_closedNeighborSet`,
  `Papers.arxiv_2602_19189.closedNeighborSet_eq_neighborSet_union_singleton`,
  `Papers.arxiv_2602_19189.setClosedNeighborSet_eq_externalNeighborSet_union`,
  `Papers.arxiv_2602_19189.subset_setClosedNeighborSet`,
  `Papers.arxiv_2602_19189.externalNeighborSet_subset_setClosedNeighborSet`,
  `Papers.arxiv_2602_19189.walkInternalVerts`,
  `Papers.arxiv_2602_19189.IsConnectedComponentOf`,
  `Papers.arxiv_2602_19189.walk_mem_of_isAntiCompleteBetween`,
  `Papers.arxiv_2602_19189.walk_support_mem_of_isAntiCompleteBetween`,
  `Papers.arxiv_2602_19189.connectedComponentOf`
- `Papers.arxiv_2602_19189.isFullComponentOf_externalNeighborSet_eq`,
  `Papers.arxiv_2602_19189.isMinVertexSep_iff_exists_isConnectedComponentOf_externalNeighborSet_eq`,
  `Papers.arxiv_2602_19189.IsCliqueMinimalSeparator`,
  `Papers.arxiv_2602_19189.IsCliqueSepDecomp`,
  `Papers.arxiv_2602_19189.HasCliqueMinimalSeparatorIn`,
  `Papers.arxiv_2602_19189.IsPrimeSubgraph`,
  `Papers.arxiv_2602_19189.IsAtom`

## Source correspondence

- `main.tex`, Section 2 (lines 177–196).
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

/-! ### 1. Neighborhoods and Internal Path Vertices -/

section NeighborhoodsAndPaths

variable {V : Type*} {G : SimpleGraph V}

/-- The subgraph induced by the closed vertex neighborhood `G.closedNeighborSet v` is connected. -/
theorem connected_induce_closedNeighborSet (G : SimpleGraph V) (v : V) :
    (G.induce (G.closedNeighborSet v)).Connected := by
  have hv : v ∈ G.closedNeighborSet v := G.self_mem_closedNeighborSet v
  rw [connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨⟨v, hv⟩⟩⟩
  have hreach (z : G.closedNeighborSet v) :
      (G.induce (G.closedNeighborSet v)).Reachable ⟨v, hv⟩ z := by
    rcases z.2 with hzv | hadj
    · exact (Subtype.ext hzv : z = ⟨v, hv⟩) ▸ Reachable.refl _
    · exact Adj.reachable hadj
  exact (hreach x).symm.trans (hreach y)

/-- The closed vertex neighborhood $N_G[v]$ of $v \in V$ equals $N_G(v) \cup \{v\}$. -/
theorem closedNeighborSet_eq_neighborSet_union_singleton (G : SimpleGraph V) (v : V) :
    G.closedNeighborSet v = G.neighborSet v ∪ {v} :=
  SimpleGraph.closedNeighborSet_eq_neighborSet_union_singleton G v

/-- The external neighborhood $N_G(A)$ of a subset $A \subseteq V$ equals
$(\bigcup_{w \in A} N_G(w)) \setminus A$. -/
theorem externalNeighborSet_eq_biUnion_sdiff (G : SimpleGraph V) (A : Set V) :
    G.externalNeighborSet A = (⋃ w ∈ A, G.neighborSet w) \ A := by ext v; simp [and_comm]

/-- The closed set neighborhood $N_G[A]$ of $A \subseteq V$ equals $N_G(A) \cup A$. -/
theorem setClosedNeighborSet_eq_externalNeighborSet_union (G : SimpleGraph V) (A : Set V) :
    G.setClosedNeighborSet A = G.externalNeighborSet A ∪ A := by
  rw [G.setClosedNeighborSet_eq_union_externalNeighborSet A, Set.union_comm]

theorem subset_setClosedNeighborSet (G : SimpleGraph V) (A : Set V) :
    A ⊆ G.setClosedNeighborSet A := by
  rw [setClosedNeighborSet_eq_externalNeighborSet_union]; exact Set.subset_union_right

theorem externalNeighborSet_subset_setClosedNeighborSet (G : SimpleGraph V) (A : Set V) :
    G.externalNeighborSet A ⊆ G.setClosedNeighborSet A := by
  rw [setClosedNeighborSet_eq_externalNeighborSet_union]; exact Set.subset_union_left

/-- The internal vertices $V^o(p)$ of a walk `p : G.Walk u v`, consisting of all support vertices
distinct from the endpoints `u` and `v`. -/
@[nolint defsWithUnderscore]
def walkInternalVerts {u v : V} (p : G.Walk u v) : Set V :=
  {w : V | w ∈ p.support ∧ w ≠ u ∧ w ≠ v}

lemma walkInternalVerts_def {u v : V} (p : G.Walk u v) :
    walkInternalVerts p = {w : V | w ∈ p.support ∧ w ≠ u ∧ w ≠ v} := by rfl

@[simp, grind =]
theorem mem_walkInternalVerts_iff {u v w : V} {p : G.Walk u v} :
    w ∈ walkInternalVerts p ↔ w ∈ p.support ∧ w ≠ u ∧ w ≠ v := Iff.rfl

theorem not_start_mem_walkInternalVerts {u v : V} (p : G.Walk u v) :
    u ∉ walkInternalVerts p := fun h ↦ h.2.1 rfl

theorem not_end_mem_walkInternalVerts {u v : V} (p : G.Walk u v) :
    v ∉ walkInternalVerts p := fun h ↦ h.2.2 rfl

@[simp]
theorem walkInternalVerts_nil (u : V) :
    walkInternalVerts (Walk.nil : G.Walk u u) = ∅ := by ext w; simp

@[simp]
theorem walkInternalVerts_toWalk {u v : V} (h : G.Adj u v) :
    walkInternalVerts h.toWalk = ∅ := by
  ext w
  simp only [mem_walkInternalVerts_iff, Adj.support_toWalk, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_empty_iff_false, iff_false, not_and]
  rintro (rfl | rfl) hne
  · exact (hne rfl).elim
  · exact fun h ↦ h rfl

@[simp]
theorem walkInternalVerts_reverse {u v : V} (p : G.Walk u v) :
    walkInternalVerts p.reverse = walkInternalVerts p := by
  ext w
  simp only [mem_walkInternalVerts_iff, Walk.support_reverse, List.mem_reverse]
  tauto

/-- For a simple path `p : G.Walk u v`, a vertex belongs to `walkInternalVerts p` if and only if it
belongs to `p.support.tail.dropLast`. -/
theorem mem_walkInternalVerts_iff_mem_tail_dropLast {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) :
    w ∈ walkInternalVerts p ↔ w ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp
  | @cons _ x _ hadj q =>
    have hnodup : (u :: q.support).Nodup := by simpa using hp.support_nodup
    obtain ⟨hu_notMem, hq_nodup⟩ := List.nodup_cons.mp hnodup
    have hq_split : q.support.dropLast ++ [v] = q.support := by
      have h1 := List.dropLast_append_getLast (Walk.support_ne_nil q)
      rwa [Walk.getLast_support q] at h1
    have hv_notMem : v ∉ q.support.dropLast := by
      rw [← hq_split, List.nodup_append] at hq_nodup
      exact fun hv ↦ hq_nodup.2.2 v hv v (List.mem_singleton_self v) rfl
    simp only [mem_walkInternalVerts_iff, Walk.support_cons, List.tail_cons, List.mem_cons]
    refine ⟨?_, fun hw ↦ ⟨Or.inr (List.mem_of_mem_dropLast hw),
      fun h ↦ hu_notMem (h ▸ List.mem_of_mem_dropLast hw),
      fun h ↦ hv_notMem (h ▸ hw)⟩⟩
    rintro ⟨rfl | hw, hwu, hwv⟩
    · exact (hwu rfl).elim
    · rw [← hq_split, List.mem_append, List.mem_singleton] at hw
      exact hw.resolve_right hwv

/-- For a simple path `p : G.Walk u v`, `walkInternalVerts p` agrees with the set of vertices in
`p.support.tail.dropLast`. -/
theorem walkInternalVerts_eq_tail_dropLast_of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    walkInternalVerts p = {w : V | w ∈ p.support.tail.dropLast} := by
  ext w; exact mem_walkInternalVerts_iff_mem_tail_dropLast hp

end NeighborhoodsAndPaths

/-! ### 2. Induced Components, Clique Minimal Separators, Decompositions, and Atoms -/

section CliqueMinimalSeparatorsAndAtoms

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subset `C ⊆ V` is a connected component of the induced subgraph `G_U` (`G.induce U`) if
`C ⊆ U`, `G.induce C` is connected, and `C` is anti-complete to `U \ C`. -/
@[nolint defsWithUnderscore]
abbrev IsConnectedComponentOf {V : Type*} (G : SimpleGraph V) (U C : Set V) : Prop :=
  SimpleGraph.IsConnectedComponentOf G U C

lemma isConnectedComponentOf_def (G : SimpleGraph V) (U C : Set V) :
    IsConnectedComponentOf G U C =
      (C ⊆ U ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (U \ C)) :=
  SimpleGraph.isConnectedComponentOf_def G U C

@[grind =]
theorem isConnectedComponentOf_iff {U C : Set V} :
    IsConnectedComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (U \ C) :=
  SimpleGraph.isConnectedComponentOf_iff

theorem IsConnectedComponentOf.subset {U C : Set V} (h : IsConnectedComponentOf G U C) :
    C ⊆ U := SimpleGraph.IsConnectedComponentOf.subset h
theorem IsConnectedComponentOf.connected {U C : Set V} (h : IsConnectedComponentOf G U C) :
    (G.induce C).Connected := SimpleGraph.IsConnectedComponentOf.connected h
theorem IsConnectedComponentOf.isAntiCompleteBetween {U C : Set V}
    (h : IsConnectedComponentOf G U C) : G.IsAntiCompleteBetween C (U \ C) :=
  SimpleGraph.IsConnectedComponentOf.isAntiCompleteBetween h
theorem IsConnectedComponentOf.nonempty {U C : Set V} (h : IsConnectedComponentOf G U C) :
    C.Nonempty := SimpleGraph.IsConnectedComponentOf.nonempty h

/-- Any walk inside `U` starting in a subset `C` anti-complete to `U \ C` stays in `C`. -/
theorem walk_mem_of_isAntiCompleteBetween {U C : Set V}
    (hanti : G.IsAntiCompleteBetween C (U \ C)) {x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∈ U) : y ∈ C :=
  SimpleGraph.walk_mem_of_isAntiCompleteBetween hanti p hx hp

/-- Every support vertex of a walk inside `U` starting in `C` stays in `C` when `C` is
anti-complete to `U \ C`. -/
theorem walk_support_mem_of_isAntiCompleteBetween {U C : Set V}
    (hanti : G.IsAntiCompleteBetween C (U \ C)) {x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∈ U) : ∀ z ∈ p.support, z ∈ C :=
  SimpleGraph.walk_support_mem_of_isAntiCompleteBetween hanti p hx hp

/-- Any connected subset `D ⊆ U` meeting a connected component `C` of `U` is contained in `C`. -/
theorem IsConnectedComponentOf.subset_of_connected {U C D : Set V}
    (hC : IsConnectedComponentOf G U C) (hD : (G.induce D).Connected)
    (hDU : D ⊆ U) (hinter : (C ∩ D).Nonempty) : D ⊆ C :=
  SimpleGraph.IsConnectedComponentOf.subset_of_connected hC hD hDU hinter

/-- Any two connected components of `G_U` are either equal or disjoint. -/
theorem IsConnectedComponentOf.eq_or_disjoint {U C₁ C₂ : Set V}
    (h₁ : IsConnectedComponentOf G U C₁) (h₂ : IsConnectedComponentOf G U C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ :=
  SimpleGraph.IsConnectedComponentOf.eq_or_disjoint h₁ h₂

theorem IsConnectedComponentOf.eq_of_mem {U C₁ C₂ : Set V} {x : V}
    (h₁ : IsConnectedComponentOf G U C₁) (h₂ : IsConnectedComponentOf G U C₂)
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ :=
  SimpleGraph.IsConnectedComponentOf.eq_of_mem h₁ h₂ hx₁ hx₂

/-- Maximal-connected characterization of induced connected components: `C` is a connected component
of `G_U` if and only if `C ⊆ U`, `G_C` is connected, and no strictly larger subset `H ⊆ U` induces a
connected subgraph. -/
theorem isConnectedComponentOf_iff_maximal_connected {U C : Set V} :
    IsConnectedComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧
        ∀ H : Set V, C ⊆ H → H ⊆ U → (G.induce H).Connected → H = C :=
  SimpleGraph.isConnectedComponentOf_iff_maximal_connected

/-- Every external neighbor of a connected component `C` of `G_U` lies in `Uᶜ`. -/
theorem IsConnectedComponentOf.externalNeighborSet_subset_compl {U C : Set V}
    (hC : IsConnectedComponentOf G U C) : G.externalNeighborSet C ⊆ Uᶜ :=
  SimpleGraph.IsConnectedComponentOf.externalNeighborSet_subset_compl hC

/-- Every external neighbor of a connected component `M` of `G_{Aᶜ}` lies in `A`. -/
theorem IsConnectedComponentOf.externalNeighborSet_subset {A M : Set V}
    (hM : IsConnectedComponentOf G Aᶜ M) : G.externalNeighborSet M ⊆ A :=
  SimpleGraph.IsConnectedComponentOf.externalNeighborSet_subset hM

/-- The connected component of `G_U` containing `x ∈ U`. -/
@[nolint defsWithUnderscore]
abbrev connectedComponentOf {V : Type*} (G : SimpleGraph V) (U : Set V) (x : V)
    (hx : x ∈ U) : Set V :=
  SimpleGraph.connectedComponentOf G U x hx

lemma connectedComponentOf_def (G : SimpleGraph V) (U : Set V) (x : V) (hx : x ∈ U) :
    connectedComponentOf G U x hx =
      {y : V | ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩} :=
  SimpleGraph.connectedComponentOf_def G U x hx

@[grind =]
theorem mem_connectedComponentOf_iff {U : Set V} {x y : V} (hx : x ∈ U) :
    y ∈ connectedComponentOf G U x hx ↔
      ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  SimpleGraph.mem_connectedComponentOf_iff hx

theorem self_mem_connectedComponentOf (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    x ∈ connectedComponentOf G U x hx := SimpleGraph.self_mem_connectedComponentOf G U hx
theorem connectedComponentOf_subset (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    connectedComponentOf G U x hx ⊆ U := SimpleGraph.connectedComponentOf_subset G U hx

/-- For any `x ∈ U`, `connectedComponentOf G U x hx` is a connected component of `G_U`. -/
theorem isConnectedComponentOf_connectedComponentOf (G : SimpleGraph V) (U : Set V) {x : V}
    (hx : x ∈ U) : IsConnectedComponentOf G U (connectedComponentOf G U x hx) :=
  SimpleGraph.isConnectedComponentOf_connectedComponentOf G U hx

theorem exists_isConnectedComponentOf_mem (G : SimpleGraph V) {U : Set V} {x : V} (hx : x ∈ U) :
    ∃ C : Set V, IsConnectedComponentOf G U C ∧ x ∈ C :=
  SimpleGraph.exists_isConnectedComponentOf_mem G hx

theorem IsConnectedComponentOf.eq_connectedComponentOf {U C : Set V}
    (hC : IsConnectedComponentOf G U C) {x : V} (hx : x ∈ C) :
    C = connectedComponentOf G U x (hC.subset hx) :=
  SimpleGraph.IsConnectedComponentOf.eq_connectedComponentOf hC hx

/-- If `G.induce U` is connected, then `U` is the unique connected component of `G_U`. -/
theorem isConnectedComponentOf_iff_eq_self_of_connected {U M : Set V}
    (hU : (G.induce U).Connected) :
    IsConnectedComponentOf G U M ↔ M = U :=
  SimpleGraph.isConnectedComponentOf_iff_eq_self_of_connected hU

/-- A vertex `x ∈ U` isolated in `G.induce U` forms a singleton connected component of `G_U`. -/
theorem isConnectedComponentOf_singleton {U : Set V} {x : V} (hx : x ∈ U)
    (hanti : ∀ y ∈ U, y ≠ x → ¬ G.Adj x y) :
    IsConnectedComponentOf G U ({x} : Set V) :=
  SimpleGraph.isConnectedComponentOf_singleton hx hanti

/-- A subset `X ⊆ V` is an `S`-full component of `G` if and only if `X` is a connected component of
`G_{Sᶜ}` whose external neighborhood in `G` equals `S`. -/
theorem isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq {S X : Set V} :
    G.IsFullComponentOf S X ↔ IsConnectedComponentOf G Sᶜ X ∧ G.externalNeighborSet X = S :=
  SimpleGraph.isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq

theorem isFullComponentOf_isConnectedComponentOf {S X : Set V} (h : G.IsFullComponentOf S X) :
    IsConnectedComponentOf G Sᶜ X :=
  SimpleGraph.isFullComponentOf_isConnectedComponentOf h
theorem isFullComponentOf_externalNeighborSet_eq {S X : Set V} (h : G.IsFullComponentOf S X) :
    G.externalNeighborSet X = S :=
  SimpleGraph.isFullComponentOf_externalNeighborSet_eq h

/-- Leimer's characterization of minimal `u`–`v` separators: `S` is a minimal `u`–`v` separator in
`G` if and only if there exist two disjoint connected components `X, Y` of `G_{Sᶜ}` containing `u`
and `v` respectively with `N_G(X) = S = N_G(Y)`. -/
theorem isMinVertexSep_iff_exists_isConnectedComponentOf_externalNeighborSet_eq
    {u v : V} {S : Set V} :
    G.IsMinVertexSep u v S ↔
      ∃ X Y : Set V,
        IsConnectedComponentOf G Sᶜ X ∧ IsConnectedComponentOf G Sᶜ Y ∧
          G.externalNeighborSet X = S ∧ G.externalNeighborSet Y = S ∧
          Disjoint X Y ∧ u ∈ X ∧ v ∈ Y :=
  SimpleGraph.isMinVertexSep_iff_exists_isConnectedComponentOf_externalNeighborSet_eq

/-- A subset `S ⊆ V` is a minimal separator of `G` if and only if there exist two disjoint connected
components `X, Y` of `G_{Sᶜ}` with `N_G(X) = S = N_G(Y)`. -/
theorem isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq {S : Set V} :
    G.IsMinimalSeparator S ↔
      ∃ X Y : Set V,
        IsConnectedComponentOf G Sᶜ X ∧ IsConnectedComponentOf G Sᶜ Y ∧
          G.externalNeighborSet X = S ∧ G.externalNeighborSet Y = S ∧ Disjoint X Y :=
  SimpleGraph.isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq

/-- A subset `S ⊆ V` is a **clique minimal separator** of `G` if `S` is a minimal separator of `G`
and `S` is a clique in `G`. -/
@[nolint defsWithUnderscore]
abbrev IsCliqueMinimalSeparator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  SimpleGraph.IsCliqueMinimalSeparator G S

lemma isCliqueMinimalSeparator_def (G : SimpleGraph V) (S : Set V) :
    IsCliqueMinimalSeparator G S = (G.IsMinimalSeparator S ∧ G.IsClique S) :=
  SimpleGraph.isCliqueMinimalSeparator_def G S

@[grind =]
theorem isCliqueMinimalSeparator_iff {S : Set V} :
    IsCliqueMinimalSeparator G S ↔ G.IsMinimalSeparator S ∧ G.IsClique S :=
  SimpleGraph.isCliqueMinimalSeparator_iff

theorem IsCliqueMinimalSeparator.isMinimalSeparator {S : Set V}
    (h : IsCliqueMinimalSeparator G S) : G.IsMinimalSeparator S :=
  SimpleGraph.IsCliqueMinimalSeparator.isMinimalSeparator h
theorem IsCliqueMinimalSeparator.isClique {S : Set V}
    (h : IsCliqueMinimalSeparator G S) : G.IsClique S :=
  SimpleGraph.IsCliqueMinimalSeparator.isClique h

/-- Clique minimal separators are preserved and reflected under graph isomorphism. -/
theorem isCliqueMinimalSeparator_image_iff (e : G ≃g H) {S : Set V} :
    IsCliqueMinimalSeparator H (e '' S) ↔ IsCliqueMinimalSeparator G S :=
  SimpleGraph.Iso.isCliqueMinimalSeparator_iff e

/-- A triple `(A, B, S)` is a **clique minimal separator decomposition** `(A, B, S)_G` of `G` if
`S` is a clique minimal separator of `G`, `A` is an `S`-full component of `G`, and
`B = V \ (A ∪ S)`. -/
@[nolint defsWithUnderscore]
abbrev IsCliqueSepDecomp {V : Type*} (G : SimpleGraph V) (A B S : Set V) : Prop :=
  SimpleGraph.IsCliqueSepDecomp G A B S

lemma isCliqueSepDecomp_def (G : SimpleGraph V) (A B S : Set V) :
    IsCliqueSepDecomp G A B S =
      (IsCliqueMinimalSeparator G S ∧ G.IsFullComponentOf S A ∧ B = (A ∪ S)ᶜ) :=
  SimpleGraph.isCliqueSepDecomp_def G A B S

@[grind =]
theorem isCliqueSepDecomp_iff {A B S : Set V} :
    IsCliqueSepDecomp G A B S ↔
      IsCliqueMinimalSeparator G S ∧ G.IsFullComponentOf S A ∧ B = (A ∪ S)ᶜ :=
  SimpleGraph.isCliqueSepDecomp_iff

theorem IsCliqueSepDecomp.isCliqueMinimalSeparator {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : IsCliqueMinimalSeparator G S :=
  SimpleGraph.IsCliqueSepDecomp.isCliqueMinimalSeparator h
theorem IsCliqueSepDecomp.isMinimalSeparator {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsMinimalSeparator S :=
  SimpleGraph.IsCliqueSepDecomp.isMinimalSeparator h
theorem IsCliqueSepDecomp.isClique {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsClique S :=
  SimpleGraph.IsCliqueSepDecomp.isClique h
theorem IsCliqueSepDecomp.isFullComponentOf {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsFullComponentOf S A :=
  SimpleGraph.IsCliqueSepDecomp.isFullComponentOf h
theorem IsCliqueSepDecomp.eq_compl_union {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : B = (A ∪ S)ᶜ :=
  SimpleGraph.IsCliqueSepDecomp.eq_compl_union h
theorem IsCliqueSepDecomp.eq_compl_sdiff {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : B = Sᶜ \ A :=
  SimpleGraph.IsCliqueSepDecomp.eq_compl_sdiff h
theorem IsCliqueSepDecomp.disjoint_left_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : Disjoint A S :=
  SimpleGraph.IsCliqueSepDecomp.disjoint_left_sep h
theorem IsCliqueSepDecomp.disjoint_right_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : Disjoint B S :=
  SimpleGraph.IsCliqueSepDecomp.disjoint_right_sep h
theorem IsCliqueSepDecomp.disjoint_left_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : Disjoint A B :=
  SimpleGraph.IsCliqueSepDecomp.disjoint_left_right h
theorem IsCliqueSepDecomp.union_eq_univ {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : A ∪ B ∪ S = Set.univ :=
  SimpleGraph.IsCliqueSepDecomp.union_eq_univ h
theorem IsCliqueSepDecomp.union_sep_union_sep_eq_univ {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : (A ∪ S) ∪ (B ∪ S) = Set.univ :=
  SimpleGraph.IsCliqueSepDecomp.union_sep_union_sep_eq_univ h
theorem IsCliqueSepDecomp.inter_sep_eq {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : (A ∪ S) ∩ (B ∪ S) = S :=
  SimpleGraph.IsCliqueSepDecomp.inter_sep_eq h
theorem IsCliqueSepDecomp.nonempty_left {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : A.Nonempty :=
  SimpleGraph.IsCliqueSepDecomp.nonempty_left h

/-- In a clique separator decomposition `(A, B, S)_G`, `B` contains an `S`-full component `A'`. -/
theorem IsCliqueSepDecomp.exists_fullComponent_subset_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) :
    ∃ A' : Set V, G.IsFullComponentOf S A' ∧ A' ⊆ B :=
  SimpleGraph.IsCliqueSepDecomp.exists_fullComponent_subset_right h

theorem IsCliqueSepDecomp.nonempty_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : B.Nonempty :=
  SimpleGraph.IsCliqueSepDecomp.nonempty_right h
theorem IsCliqueSepDecomp.isAntiCompleteBetween {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsAntiCompleteBetween A B :=
  SimpleGraph.IsCliqueSepDecomp.isAntiCompleteBetween h
theorem IsCliqueSepDecomp.externalNeighborSet_left {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.externalNeighborSet A = S :=
  SimpleGraph.IsCliqueSepDecomp.externalNeighborSet_left h
theorem IsCliqueSepDecomp.externalNeighborSet_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.externalNeighborSet B = S :=
  SimpleGraph.IsCliqueSepDecomp.externalNeighborSet_right h

/-- Every vertex `a ∈ A` and `b ∈ B` in a clique separator decomposition `(A, B, S)_G` are
separated by `S` in `G`. -/
theorem IsCliqueSepDecomp.isVertexSep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    G.IsVertexSep a b S :=
  SimpleGraph.IsCliqueSepDecomp.isVertexSep h ha hb

/-- Every clique minimal separator `S` of `G` induces a clique minimal separator decomposition
`(A, B, S)_G`. -/
theorem IsCliqueMinimalSeparator.exists_isCliqueSepDecomp {S : Set V}
    (hS : IsCliqueMinimalSeparator G S) :
    ∃ A B : Set V, IsCliqueSepDecomp G A B S :=
  SimpleGraph.IsCliqueMinimalSeparator.exists_isCliqueSepDecomp hS

/-- The induced subgraph `G_H` (`G.induce H`) contains a clique minimal separator. -/
@[nolint defsWithUnderscore]
abbrev HasCliqueMinimalSeparatorIn {V : Type*} (G : SimpleGraph V) (H : Set V) : Prop :=
  SimpleGraph.HasCliqueMinimalSeparatorIn G H

lemma hasCliqueMinimalSeparatorIn_def (G : SimpleGraph V) (H : Set V) :
    HasCliqueMinimalSeparatorIn G H =
      ∃ S : Set H, IsCliqueMinimalSeparator (G.induce H) S :=
  SimpleGraph.hasCliqueMinimalSeparatorIn_def G H

@[grind =]
theorem hasCliqueMinimalSeparatorIn_iff {H : Set V} :
    HasCliqueMinimalSeparatorIn G H ↔
      ∃ S : Set H, IsCliqueMinimalSeparator (G.induce H) S :=
  SimpleGraph.hasCliqueMinimalSeparatorIn_iff

/-- An induced subgraph `G_H` is **prime** (a connected subgraph containing no clique minimal
separator) if `G.induce H` is connected and contains no clique minimal separator. -/
@[nolint defsWithUnderscore]
abbrev IsPrimeSubgraph {V : Type*} (G : SimpleGraph V) (H : Set V) : Prop :=
  SimpleGraph.IsPrimeSubgraph G H

lemma isPrimeSubgraph_def (G : SimpleGraph V) (H : Set V) :
    IsPrimeSubgraph G H =
      ((G.induce H).Connected ∧ ¬ HasCliqueMinimalSeparatorIn G H) :=
  SimpleGraph.isPrimeSubgraph_def G H

@[grind =]
theorem isPrimeSubgraph_iff {H : Set V} :
    IsPrimeSubgraph G H ↔
      (G.induce H).Connected ∧ ¬ HasCliqueMinimalSeparatorIn G H :=
  SimpleGraph.isPrimeSubgraph_iff

theorem IsPrimeSubgraph.connected {H : Set V} (h : IsPrimeSubgraph G H) :
    (G.induce H).Connected := SimpleGraph.IsPrimeSubgraph.connected h
theorem IsPrimeSubgraph.not_hasCliqueMinimalSeparatorIn {H : Set V}
    (h : IsPrimeSubgraph G H) : ¬ HasCliqueMinimalSeparatorIn G H :=
  SimpleGraph.IsPrimeSubgraph.not_hasCliqueMinimalSeparatorIn h
theorem IsPrimeSubgraph.nonempty {H : Set V} (h : IsPrimeSubgraph G H) :
    H.Nonempty := SimpleGraph.IsPrimeSubgraph.nonempty h

/-- Every nonempty clique `H` of `G` induces a prime subgraph of `G`. -/
theorem isPrimeSubgraph_of_isClique {H : Set V} (hH : G.IsClique H) (hne : H.Nonempty) :
    IsPrimeSubgraph G H :=
  SimpleGraph.isPrimeSubgraph_of_isClique hH hne

/-- A subset `H ⊆ V` is an **atom** of `G` if `G_H` is an inclusion-maximal connected induced
subgraph of `G` containing no clique minimal separator. -/
@[nolint defsWithUnderscore]
abbrev IsAtom {V : Type*} (G : SimpleGraph V) (H : Set V) : Prop :=
  SimpleGraph.IsAtom G H

lemma isAtom_def (G : SimpleGraph V) (H : Set V) :
    IsAtom G H =
      (IsPrimeSubgraph G H ∧ ∀ H' : Set V, IsPrimeSubgraph G H' → H ⊆ H' → H' = H) :=
  SimpleGraph.isAtom_def G H

@[grind =]
theorem isAtom_iff {H : Set V} :
    IsAtom G H ↔
      IsPrimeSubgraph G H ∧ ∀ H' : Set V, IsPrimeSubgraph G H' → H ⊆ H' → H' = H :=
  SimpleGraph.isAtom_iff

theorem IsAtom.isPrimeSubgraph {H : Set V} (h : IsAtom G H) : IsPrimeSubgraph G H :=
  SimpleGraph.IsAtom.isPrimeSubgraph h
theorem IsAtom.connected {H : Set V} (h : IsAtom G H) : (G.induce H).Connected :=
  SimpleGraph.IsAtom.connected h
theorem IsAtom.not_hasCliqueMinimalSeparatorIn {H : Set V} (h : IsAtom G H) :
    ¬ HasCliqueMinimalSeparatorIn G H :=
  SimpleGraph.IsAtom.not_hasCliqueMinimalSeparatorIn h
theorem IsAtom.nonempty {H : Set V} (h : IsAtom G H) : H.Nonempty :=
  SimpleGraph.IsAtom.nonempty h
theorem IsAtom.eq_of_isPrimeSubgraph_of_subset {H H' : Set V}
    (h : IsAtom G H) (hH' : IsPrimeSubgraph G H') (hsub : H ⊆ H') : H' = H :=
  SimpleGraph.IsAtom.eq_of_isPrimeSubgraph_of_subset h hH' hsub

/-- On a finite graph, every prime induced subgraph `H` is contained in an atom `M ⊇ H` of `G`. -/
theorem IsPrimeSubgraph.exists_subset_isAtom [Finite V] {H : Set V}
    (hH : IsPrimeSubgraph G H) :
    ∃ M : Set V, H ⊆ M ∧ IsAtom G M :=
  SimpleGraph.IsPrimeSubgraph.exists_subset_isAtom hH

/-- Intrinsicness of `HasCliqueMinimalSeparatorIn`: for `X ⊆ U`, `Subtype.val ⁻¹' X` has a clique
minimal separator in `G.induce U` if and only if `X` has a clique minimal separator in `G`. -/
theorem hasCliqueMinimalSeparatorIn_induce_preimage_iff {U X : Set V} (hXU : X ⊆ U) :
    HasCliqueMinimalSeparatorIn (G.induce U) (Subtype.val ⁻¹' X) ↔
      HasCliqueMinimalSeparatorIn G X :=
  SimpleGraph.hasCliqueMinimalSeparatorIn_induce_preimage_iff hXU

/-- Intrinsicness of prime subgraphs: for `X ⊆ U`, `Subtype.val ⁻¹' X` is a prime induced subgraph
of `G.induce U` if and only if `X` is a prime induced subgraph of `G`. -/
theorem isPrimeSubgraph_induce_preimage_iff {U X : Set V} (hXU : X ⊆ U) :
    IsPrimeSubgraph (G.induce U) (Subtype.val ⁻¹' X) ↔ IsPrimeSubgraph G X :=
  SimpleGraph.isPrimeSubgraph_induce_preimage_iff hXU

/-- Hereditary persistence of atoms: if `H ⊆ U` and `H` is an atom of `G`, then `Subtype.val ⁻¹' H`
is an atom of `G.induce U`. -/
theorem IsAtom.induce_preimage {U H : Set V} (hH : IsAtom G H) (hHU : H ⊆ U) :
    IsAtom (G.induce U) (Subtype.val ⁻¹' H) :=
  SimpleGraph.IsAtom.induce_preimage hH hHU

/-- Characterization of atoms in an induced subgraph `G.induce U`. -/
theorem isAtom_induce_preimage_iff {U B : Set V} (hBU : B ⊆ U) :
    IsAtom (G.induce U) (Subtype.val ⁻¹' B) ↔
      IsPrimeSubgraph G B ∧ ∀ B' ⊆ U, IsPrimeSubgraph G B' → B ⊆ B' → B' = B :=
  SimpleGraph.isAtom_induce_preimage_iff hBU

end CliqueMinimalSeparatorsAndAtoms

end Papers.arxiv_2602_19189
