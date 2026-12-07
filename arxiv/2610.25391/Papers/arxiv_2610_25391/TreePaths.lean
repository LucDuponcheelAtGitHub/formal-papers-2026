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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Rooted Tree Paths, Children, Descendants, and Subtree Decompositions

Unique paths in trees, rooted children, descendants, components after root deletion, boundary
children, and `subtreeVerts` decompositions (`arXiv:2610.25391v2`, `section/coupling-independence`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.treePath`, `Papers.arxiv_2610_25391.treePathVertices`,
  `Papers.arxiv_2610_25391.treeChildren`, `Papers.arxiv_2610_25391.treeDescendants`,
  `Papers.arxiv_2610_25391.treeCompAfterDelete`,
  `Papers.arxiv_2610_25391.treeBoundaryChildren`.
* `Papers.arxiv_2610_25391.isTree_induce_treeDescendants`,
  `Papers.arxiv_2610_25391.isTree_induce_treeCompAfterDelete`,
  `Papers.arxiv_2610_25391.subtreeVerts`, `Papers.arxiv_2610_25391.subtreeVerts_isTree`.

## Source correspondence

`section/coupling-independence.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open Finset SimpleGraph

/-! ### Unique paths and distances in trees -/

section TreePaths

variable {V : Type*} {T : SimpleGraph V}

/-- The unique path from `u` to `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma treePath_unique (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath hT u v := (hT.existsUnique_path u v).choose_spec.2 p hp

@[simp]
theorem length_treePath (hT : T.IsTree) (u v : V) : (treePath hT u v).length = T.dist u v := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
  rw [← treePath_unique hT hp, hlen]

@[simp]
theorem treePath_self (hT : T.IsTree) (u : V) : treePath hT u u = .nil :=
  (treePath_unique hT Walk.IsPath.nil).symm

@[simp]
theorem treePath_reverse (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  treePath_unique hT (treePath_isPath hT u v).reverse

lemma mem_treePath_iff_dist (hT : T.IsTree) (u v w : V) :
    v ∈ (treePath hT u w).support ↔ T.dist u w = T.dist u v + T.dist v w := by
  constructor
  · intro hv
    obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := (treePath_isPath hT u w).mem_support_iff_exists_append.mp hv
    have hlen := congrArg Walk.length happ
    rw [Walk.length_append, treePath_unique hT hp₁, treePath_unique hT hp₂,
      length_treePath hT, length_treePath hT, length_treePath hT] at hlen
    exact hlen
  · intro hdist
    let q : T.Walk u w := (treePath hT u v).append (treePath hT v w)
    rw [← treePath_unique hT (q.isPath_of_length_eq_dist (by simp [q, hdist]))]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (treePath hT u v).end_mem_support)

lemma mem_treePath_iff_notMem_path_of_adj (hT : T.IsTree) {ρ a b : V}
    (hadj : T.Adj a b) (hstep : T.dist ρ b = T.dist ρ a + 1) (u : V) :
    b ∈ (treePath hT ρ u).support ↔ a ∉ (treePath hT b u).support := by
  constructor
  · intro hb ha
    rw [mem_treePath_iff_dist hT] at hb ha
    have hba : T.dist b a = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have htri : T.dist ρ u ≤ T.dist ρ a + T.dist a u := hT.connected.dist_triangle
    omega
  · intro ha
    have hb_not : b ∉ (treePath hT ρ a).support := fun hb ↦ by
      rw [mem_treePath_iff_dist hT] at hb; omega
    have hdisj : List.Disjoint (treePath hT ρ a).support (treePath hT b u).support := by
      intro z hz₁ hz₂
      have hbz_not : b ∉ (treePath hT z a).support := fun hbz ↦ by
        obtain ⟨_, p₂, _, hp₂, happ⟩ :=
          (treePath_isPath hT ρ a).mem_support_iff_exists_append.mp hz₁
        rw [treePath_unique hT hp₂] at happ
        exact hb_not (happ ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inr hbz))
      have haz : a ∈ (treePath hT b z).support := by
        rw [← treePath_reverse hT z b, Walk.support_reverse, List.mem_reverse]
        exact hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (treePath_isPath hT z b) (treePath_isPath hT z a) hadj.symm hbz_not
      obtain ⟨q₁, _, hq₁, _, hqapp⟩ :=
        (treePath_isPath hT b u).mem_support_iff_exists_append.mp hz₂
      rw [treePath_unique hT hq₁] at hqapp
      exact ha (hqapp ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl haz))
    let w : T.Walk ρ u := (treePath hT ρ a).append (Walk.cons hadj (treePath hT b u))
    have hw_supp : w.support = (treePath hT ρ a).support ++ (treePath hT b u).support := by
      simp [w, Walk.support_append]
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, hw_supp, List.nodup_append]
      exact ⟨(treePath_isPath hT ρ a).support_nodup, (treePath_isPath hT b u).support_nodup,
        fun _ hx _ hy hxy ↦ hdisj hx (hxy ▸ hy)⟩
    rw [← treePath_unique hT hw_path, hw_supp]
    exact List.mem_append_right _ (treePath hT b u).start_mem_support

lemma isTree_induce_of_path_closed (hT : T.IsTree) {S : Set V} {v₀ : V}
    (hv₀ : v₀ ∈ S) (hclosed : ∀ u ∈ S, ∀ x ∈ (treePath hT v₀ u).support, x ∈ S) :
    (T.induce S).IsTree := by
  have : Nonempty S := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hT.isAcyclic.induce S⟩
  have hreach : ∀ c : S, (T.induce S).Reachable ⟨v₀, hv₀⟩ c := fun c ↦
    ⟨(treePath hT v₀ c.1).induce S (hclosed c.1 c.2)⟩
  exact (hreach a).symm.trans (hreach b)

lemma induce_treePath_map (hT : T.IsTree) {S : Set V} (hS : (T.induce S).IsTree)
    (a b : S) : (treePath hS a b).map (Embedding.induce S).toHom = treePath hT a.1 b.1 :=
  treePath_unique hT ((treePath_isPath hS a b).map Subtype.val_injective)

lemma induce_dist_eq (hT : T.IsTree) {S : Set V} (hS : (T.induce S).IsTree)
    (a b : S) : (T.induce S).dist a b = T.dist a.1 b.1 := by
  calc (T.induce S).dist a b
    _ = (treePath hS a b).length := (length_treePath hS a b).symm
    _ = ((treePath hS a b).map (Embedding.induce S).toHom).length := (Walk.length_map _ _).symm
    _ = (treePath hT a.1 b.1).length := congrArg Walk.length (induce_treePath_map hT hS a b)
    _ = T.dist a.1 b.1 := length_treePath hT a.1 b.1

lemma mem_of_mem_treePath_of_isTree_induce (hT : T.IsTree) {S : Set V}
    (hS : (T.induce S).IsTree) {a b : V} (ha : a ∈ S) (hb : b ∈ S) {x : V}
    (hx : x ∈ (treePath hT a b).support) : x ∈ S := by
  have hsupp : (treePath hT a b).support =
      (treePath hS ⟨a, ha⟩ ⟨b, hb⟩).support.map Subtype.val := by
    have hmap := congrArg Walk.support (induce_treePath_map hT hS ⟨a, ha⟩ ⟨b, hb⟩)
    rw [Walk.support_map] at hmap; exact hmap.symm
  rw [hsupp, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx; exact y.2

lemma dist_getVert_le (hT : T.IsTree) {u v : V} (p : T.Walk u v) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ p.length → T.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  intro i j hij hj
  induction j with
  | zero => have hi : i = 0 := by omega
            simp [hi]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hstep : T.dist (p.getVert j) (p.getVert (j + 1)) = 1 :=
        dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
      have htri : T.dist (p.getVert i) (p.getVert (j + 1)) ≤
          T.dist (p.getVert i) (p.getVert j) + T.dist (p.getVert j) (p.getVert (j + 1)) :=
        hT.connected.dist_triangle
      have hih := ih (by omega) (by omega)
      omega

lemma dist_treePath_getVert (hT : T.IsTree) (u v : V) {i : ℕ} (hi : i ≤ T.dist u v) :
    T.dist u ((treePath hT u v).getVert i) = i := by
  have hlen : (treePath hT u v).length = T.dist u v := length_treePath hT u v
  have h1 : T.dist ((treePath hT u v).getVert 0) ((treePath hT u v).getVert i) ≤ i := by
    simpa using dist_getVert_le hT (treePath hT u v) (Nat.zero_le i) (hlen ▸ hi)
  have h2 := dist_getVert_le hT (treePath hT u v) (hlen ▸ hi) le_rfl
  rw [Walk.getVert_zero] at h1; rw [Walk.getVert_length, hlen] at h2
  have htri : T.dist u v ≤
      T.dist u ((treePath hT u v).getVert i) + T.dist ((treePath hT u v).getVert i) v :=
    hT.connected.dist_triangle
  omega

lemma dist_treePath_getVert_getVert (hT : T.IsTree) (u v : V) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ T.dist u v) :
    T.dist ((treePath hT u v).getVert i) ((treePath hT u v).getVert j) = j - i := by
  have hle := dist_getVert_le hT (treePath hT u v) hij ((length_treePath hT u v) ▸ hj)
  have hdi := dist_treePath_getVert hT u v (hij.trans hj)
  have hdj := dist_treePath_getVert hT u v hj
  have htri : T.dist u ((treePath hT u v).getVert j) ≤
      T.dist u ((treePath hT u v).getVert i) +
      T.dist ((treePath hT u v).getVert i) ((treePath hT u v).getVert j) :=
    hT.connected.dist_triangle
  omega

/-- The finite set of vertices on the unique path from `u` to `v` in a tree `T`. -/
noncomputable def treePathVertices (hT : T.IsTree) [DecidableEq V] (u v : V) : Finset V :=
  (treePath hT u v).support.toFinset

@[simp]
theorem mem_treePathVertices (hT : T.IsTree) [DecidableEq V] (u v x : V) :
    x ∈ treePathVertices hT u v ↔ x ∈ (treePath hT u v).support :=
  List.mem_toFinset

end TreePaths

/-! ### Finite rooted tree structure -/

section FiniteRootedTree

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- The children of `v` in the tree `T` rooted at `ρ`: neighbors of `v` at distance
`T.dist ρ v + 1` from `ρ`. -/
noncomputable def treeChildren (_hT : T.IsTree) (ρ v : V) : Finset V := by
  classical
  exact (T.neighborFinset v).filter (fun w ↦ T.dist ρ w = T.dist ρ v + 1)

@[simp]
theorem mem_treeChildren (hT : T.IsTree) (ρ v w : V) :
    w ∈ treeChildren hT ρ v ↔ T.Adj v w ∧ T.dist ρ w = T.dist ρ v + 1 := by
  classical
  simp [treeChildren]

/-- The descendants of `v` in the tree `T` rooted at `ρ`: vertices `u` whose unique path from `ρ`
passes through `v`. -/
noncomputable def treeDescendants (_hT : T.IsTree) (ρ v : V) : Finset V :=
  Finset.univ.filter (fun u ↦ T.dist ρ u = T.dist ρ v + T.dist v u)

@[simp]
theorem mem_treeDescendants (hT : T.IsTree) (ρ v u : V) :
    u ∈ treeDescendants hT ρ v ↔ T.dist ρ u = T.dist ρ v + T.dist v u := by
  simp [treeDescendants]

/-- `u` is a descendant of `v` iff `v` lies on the unique path from `ρ` to `u`. -/
theorem mem_treeDescendants_iff_mem_path (hT : T.IsTree) (ρ v u : V) :
    u ∈ treeDescendants hT ρ v ↔ v ∈ (treePath hT ρ u).support := by
  rw [mem_treeDescendants, mem_treePath_iff_dist hT]

theorem self_mem_treeDescendants (hT : T.IsTree) (ρ v : V) : v ∈ treeDescendants hT ρ v := by simp

@[simp]
theorem treeDescendants_root (hT : T.IsTree) (ρ : V) : treeDescendants hT ρ ρ = Finset.univ := by
  ext u; simp

/-- The descendant relation in a rooted tree is transitive. -/
theorem treeDescendants_trans (hT : T.IsTree) {ρ w v u : V}
    (hu : u ∈ treeDescendants hT ρ v) (hv : v ∈ treeDescendants hT ρ w) :
    u ∈ treeDescendants hT ρ w := by
  rw [mem_treeDescendants] at hu hv ⊢
  have h1 : T.dist w u ≤ T.dist w v + T.dist v u := hT.connected.dist_triangle
  have h2 : T.dist ρ u ≤ T.dist ρ w + T.dist w u := hT.connected.dist_triangle
  omega

/-- Every child of `v` is a descendant of `v`. -/
theorem mem_treeDescendants_of_mem_children (hT : T.IsTree) {ρ v w : V}
    (hw : w ∈ treeChildren hT ρ v) : w ∈ treeDescendants hT ρ v := by
  rw [mem_treeChildren] at hw
  rw [mem_treeDescendants, dist_eq_one_iff_adj.mpr hw.1]
  exact hw.2

/-- Every descendant of a child `w` of `v` is a descendant of `v`. -/
theorem treeDescendants_subset_of_mem_children (hT : T.IsTree) {ρ v w : V}
    (hw : w ∈ treeChildren hT ρ v) : treeDescendants hT ρ w ⊆ treeDescendants hT ρ v :=
  fun _ hu ↦ treeDescendants_trans hT hu (mem_treeDescendants_of_mem_children hT hw)

/-- A vertex `v` is never a descendant of one of its children. -/
theorem notMem_treeDescendants_of_mem_children (hT : T.IsTree) {ρ v w : V}
    (hw : w ∈ treeChildren hT ρ v) : v ∉ treeDescendants hT ρ w := by
  rw [mem_treeChildren] at hw; rw [mem_treeDescendants]; omega

/-- Strict decrease of subtree cardinality when passing from a vertex to a child. -/
theorem card_treeDescendants_lt_of_mem_children (hT : T.IsTree) {ρ v w : V}
    (hw : w ∈ treeChildren hT ρ v) :
    (treeDescendants hT ρ w).card < (treeDescendants hT ρ v).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨treeDescendants_subset_of_mem_children hT hw, fun heq ↦
      notMem_treeDescendants_of_mem_children hT hw (heq ▸ self_mem_treeDescendants hT ρ v)⟩)

lemma tree_rooted_induction (hT : T.IsTree) (ρ : V) {P : V → Prop}
    (ih : ∀ v, (∀ w ∈ treeChildren hT ρ v, P w) → P v) (v : V) : P v := by
  suffices h : ∀ n v, (treeDescendants hT ρ v).card = n → P v from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n hrec =>
    intro v hv
    exact ih v (fun w hw ↦ hrec _ (hv ▸ card_treeDescendants_lt_of_mem_children hT hw) w rfl)

/-- The descendants of `v` induce a tree in `T`. -/
theorem isTree_induce_treeDescendants (hT : T.IsTree) (ρ v : V) :
    (T.induce (treeDescendants hT ρ v : Set V)).IsTree := by
  refine isTree_induce_of_path_closed hT (v₀ := v) (self_mem_treeDescendants hT ρ v) ?_
  intro u hu x hx
  simp only [Finset.mem_coe, mem_treeDescendants] at hu ⊢
  rw [mem_treePath_iff_dist hT] at hx
  have h1 : T.dist ρ x ≤ T.dist ρ v + T.dist v x := hT.connected.dist_triangle
  have h2 : T.dist ρ u ≤ T.dist ρ x + T.dist x u := hT.connected.dist_triangle
  omega

/-- Removing the descendant subtree of a proper descendant `b` of `a` from the descendant subtree
of `a` still induces a tree. -/
theorem isTree_induce_treeDescendants_sdiff (hT : T.IsTree) [DecidableEq V] (ρ a b : V)
    (hba : b ∈ treeDescendants hT ρ a) (hne : b ≠ a) :
    (T.induce ((treeDescendants hT ρ a \ treeDescendants hT ρ b : Finset V) : Set V)).IsTree := by
  have ha : a ∈ treeDescendants hT ρ a \ treeDescendants hT ρ b := by
    refine Finset.mem_sdiff.mpr ⟨self_mem_treeDescendants hT ρ a, fun hab ↦ hne ?_⟩
    rw [mem_treeDescendants] at hba hab
    have hpos : 0 < T.dist a b := hT.connected.pos_dist_of_ne hne.symm
    omega
  refine isTree_induce_of_path_closed hT (v₀ := a) ha ?_
  intro u hu x hx
  simp only [Finset.mem_coe, Finset.mem_sdiff] at hu ⊢
  have hx_desc : x ∈ treeDescendants hT ρ a :=
    mem_of_mem_treePath_of_isTree_induce hT (isTree_induce_treeDescendants hT ρ a)
      (self_mem_treeDescendants hT ρ a) hu.1 hx
  refine ⟨hx_desc, fun hxb ↦ hu.2 (treeDescendants_trans hT ?_ hxb)⟩
  have hu1 := hu.1
  rw [mem_treeDescendants] at hu1 hx_desc ⊢
  rw [mem_treePath_iff_dist hT] at hx
  omega

/-- The connected component of `T - {ρ}` containing `ω` (empty when `ω = ρ`). -/
noncomputable def treeCompAfterDelete (_hT : T.IsTree) (ρ ω : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦
    ∃ (hω : ω ≠ ρ) (hu : u ≠ ρ), (T.induce ({ρ}ᶜ : Set V)).Reachable ⟨ω, hω⟩ ⟨u, hu⟩

/-- Membership characterization of `treeCompAfterDelete`. -/
theorem mem_treeCompAfterDelete (hT : T.IsTree) (ρ ω u : V) :
    u ∈ treeCompAfterDelete hT ρ ω ↔
      ∃ (hω : ω ≠ ρ) (hu : u ≠ ρ), (T.induce ({ρ}ᶜ : Set V)).Reachable ⟨ω, hω⟩ ⟨u, hu⟩ := by
  classical
  simp [treeCompAfterDelete]

/-- A vertex `u` lies in `treeCompAfterDelete hT ρ ω` iff `ω ≠ ρ` and `ρ` is not on the unique
path between `ω` and `u`. -/
theorem mem_treeCompAfterDelete_iff_notMem_path (hT : T.IsTree) (ρ ω u : V) :
    u ∈ treeCompAfterDelete hT ρ ω ↔ ω ≠ ρ ∧ ρ ∉ (treePath hT ω u).support := by
  classical
  rw [mem_treeCompAfterDelete]
  constructor
  · rintro ⟨hω, hu, ⟨w⟩⟩
    refine ⟨hω, fun hρ ↦ ?_⟩
    let p := w.toPath
    have hmap : p.1.map (Embedding.induce ({ρ}ᶜ : Set V)).toHom = treePath hT ω u :=
      treePath_unique hT
        (p.2.map (f := (Embedding.induce ({ρ}ᶜ : Set V)).toHom) Subtype.val_injective)
    have hs : (treePath hT ω u).support = p.1.support.map Subtype.val := by
      have h1 := congrArg Walk.support hmap; rw [Walk.support_map] at h1; exact h1.symm
    rw [hs, List.mem_map] at hρ
    obtain ⟨y, _, hy⟩ := hρ; exact y.2 hy
  · rintro ⟨hω, hρ⟩
    exact ⟨hω, fun h ↦ hρ (h ▸ (treePath hT ω u).end_mem_support),
      ⟨(treePath hT ω u).induce ({ρ}ᶜ : Set V) (fun _ hx hxr ↦ hρ (hxr ▸ hx))⟩⟩

/-- When `ω ≠ ρ`, `ω` belongs to `treeCompAfterDelete hT ρ ω`. -/
theorem mem_treeCompAfterDelete_self (hT : T.IsTree) (ρ ω : V) (hω : ω ≠ ρ) :
    ω ∈ treeCompAfterDelete hT ρ ω := by
  rw [mem_treeCompAfterDelete_iff_notMem_path]; simp [hω, Ne.symm]

/-- For `ω ≠ ρ`, `treeCompAfterDelete hT ρ ω` induces a tree in `T`. -/
theorem isTree_induce_treeCompAfterDelete (hT : T.IsTree) (ρ ω : V) (hω : ω ≠ ρ) :
    (T.induce (treeCompAfterDelete hT ρ ω : Set V)).IsTree := by
  refine isTree_induce_of_path_closed hT (v₀ := ω) (mem_treeCompAfterDelete_self hT ρ ω hω) ?_
  intro u hu x hx
  simp only [Finset.mem_coe, mem_treeCompAfterDelete_iff_notMem_path] at hu ⊢
  refine ⟨hω, fun hρ ↦ hu.2 ?_⟩
  obtain ⟨p₁, _, hp₁, _, happ⟩ := (treePath_isPath hT ω u).mem_support_iff_exists_append.mp hx
  rw [treePath_unique hT hp₁] at happ
  exact happ ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl hρ)

/-- For `ω ≠ ρ`, `treeCompAfterDelete hT ρ ω` equals the descendant set of the first step from `ρ`
towards `ω`. -/
theorem treeCompAfterDelete_eq_descendants (hT : T.IsTree) (ρ ω : V) (hω : ω ≠ ρ) :
    treeCompAfterDelete hT ρ ω = treeDescendants hT ρ ((treePath hT ρ ω).getVert 1) := by
  have hpos : 0 < T.dist ρ ω := hT.connected.pos_dist_of_ne hω.symm
  let γ₁ := (treePath hT ρ ω).getVert 1
  have hadj : T.Adj ρ γ₁ := by
    have h0 : (treePath hT ρ ω).getVert 0 = ρ := Walk.getVert_zero _
    rw [← h0]; exact (treePath hT ρ ω).adj_getVert_succ (by rw [length_treePath]; omega)
  have hstep : T.dist ρ γ₁ = T.dist ρ ρ + 1 := by
    rw [dist_self, zero_add]; exact dist_treePath_getVert hT ρ ω hpos
  have hγ₁_ne : γ₁ ≠ ρ := hadj.ne'
  have hω_desc : ω ∈ treeDescendants hT ρ γ₁ := by
    rw [mem_treeDescendants, dist_treePath_getVert hT ρ ω hpos]
    have hdist : T.dist γ₁ ω = T.dist ρ ω - 1 := by
      have h1 := dist_treePath_getVert_getVert hT ρ ω hpos le_rfl
      have h2 : (treePath hT ρ ω).getVert (T.dist ρ ω) = ω := by
        rw [← length_treePath hT ρ ω, Walk.getVert_length]
      rwa [h2] at h1
    omega
  have hω_reach : (T.induce ({ρ}ᶜ : Set V)).Reachable ⟨ω, hω⟩ ⟨γ₁, hγ₁_ne⟩ := by
    have hnot : ρ ∉ (treePath hT γ₁ ω).support :=
      (mem_treePath_iff_notMem_path_of_adj hT hadj hstep ω).mp
        ((mem_treeDescendants_iff_mem_path hT ρ γ₁ ω).mp hω_desc)
    have hnot' : ρ ∉ (treePath hT ω γ₁).support := by
      rw [← treePath_reverse hT γ₁ ω, Walk.support_reverse, List.mem_reverse]; exact hnot
    exact ⟨(treePath hT ω γ₁).induce ({ρ}ᶜ : Set V) (fun _ hx hxr ↦ hnot' (hxr ▸ hx))⟩
  ext u
  rw [mem_treeDescendants_iff_mem_path hT, mem_treePath_iff_notMem_path_of_adj hT hadj hstep u]
  constructor
  · intro hu
    obtain ⟨_, hu_ne, hreach⟩ := (mem_treeCompAfterDelete hT ρ ω u).mp hu
    exact ((mem_treeCompAfterDelete_iff_notMem_path hT ρ γ₁ u).mp
      ((mem_treeCompAfterDelete hT ρ γ₁ u).mpr ⟨hγ₁_ne, hu_ne, hω_reach.symm.trans hreach⟩)).2
  · intro hnot
    obtain ⟨_, hu_ne, hreach⟩ := (mem_treeCompAfterDelete hT ρ γ₁ u).mp
      ((mem_treeCompAfterDelete_iff_notMem_path hT ρ γ₁ u).mpr ⟨hγ₁_ne, hnot⟩)
    exact (mem_treeCompAfterDelete hT ρ ω u).mpr ⟨hω, hu_ne, hω_reach.trans hreach⟩

/-- The children outside `B` of vertices in `B` (roots of subtrees hanging off `B`). -/
noncomputable def treeBoundaryChildren (hT : T.IsTree) [DecidableEq V] (ρ : V)
    (B : Finset V) : Finset V :=
  B.biUnion (fun x ↦ (treeChildren hT ρ x).filter (fun w ↦ w ∉ B))

@[simp]
theorem mem_treeBoundaryChildren (hT : T.IsTree) [DecidableEq V] (ρ : V) (B : Finset V)
    (w : V) :
    w ∈ treeBoundaryChildren hT ρ B ↔ ∃ x ∈ B, w ∈ treeChildren hT ρ x ∧ w ∉ B := by
  simp [treeBoundaryChildren]

end FiniteRootedTree

/-! ### Subtree branch decomposition (`subtreeVerts`) -/

section SubtreeVerts

variable {V : Type*} {T : SimpleGraph V}

/-- Extended distance along a tree equals the length of the unique path between vertices. -/
lemma edist_eq_length_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    T.edist u v = (p.length : ℕ∞) := by
  classical
  refine le_antisymm (edist_le p) (le_iInf fun q ↦ ?_)
  have hpath : q.toPath = ⟨p, hp⟩ := hT.isAcyclic.subsingleton_path u v |>.elim q.toPath ⟨p, hp⟩
  have hle : (q.toPath : T.Walk u v).length ≤ q.length := by
    rw [← Walk.length_darts, ← Walk.length_darts q]
    exact (Walk.darts_bypass_sublist_darts q).length_le
  rw [hpath] at hle
  exact Nat.cast_le.mpr hle

/-- The subtree of `(T, r)` rooted at `x` (away from `r`): vertices whose unique path from `r`
passes through `x`. -/
def subtreeVerts (T : SimpleGraph V) (r x : V) : Set V :=
  {u : V | ∃ p : T.Walk r u, p.IsPath ∧ x ∈ p.support}

lemma subtreeVerts_def (T : SimpleGraph V) (r x : V) :
    subtreeVerts T r x = {u : V | ∃ p : T.Walk r u, p.IsPath ∧ x ∈ p.support} := rfl

lemma mem_subtreeVerts_self (hT : T.IsTree) (r x : V) : x ∈ subtreeVerts T r x := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r x
  exact ⟨p, hp, p.end_mem_support⟩

lemma subtreeVerts_root_eq_univ (hT : T.IsTree) (r : V) :
    subtreeVerts T r r = Set.univ := by
  ext u
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r u
  exact ⟨p, hp, p.start_mem_support⟩

lemma not_mem_subtreeVerts_root_of_ne {r w : V} (hne : w ≠ r) :
    r ∉ subtreeVerts T r w := by
  rintro ⟨p, hp, hw⟩
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hne hw
  | cons hadj tail =>
    have hnd : (Walk.cons hadj tail).support.Nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 (Walk.end_mem_support tail)

lemma subtreeVerts_branch_disjoint {r w₁ w₂ : V} (hT : T.IsTree)
    (hadj₁ : T.Adj r w₁) (hadj₂ : T.Adj r w₂) (hne : w₁ ≠ w₂) {u : V}
    (hu₁ : u ∈ subtreeVerts T r w₁) (hu₂ : u ∈ subtreeVerts T r w₂) : False := by
  rcases hu₁ with ⟨p₁, hp₁, hw₁⟩
  rcases hu₂ with ⟨p₂, hp₂, hw₂⟩
  have hp : p₁ = p₂ := (hT.existsUnique_path r u).unique hp₁ hp₂
  subst hp
  have hsnd₁ : w₁ = p₁.snd := hT.isAcyclic.eq_snd_of_adj_start hp₁ hadj₁ hw₁
  have hsnd₂ : w₂ = p₁.snd := hT.isAcyclic.eq_snd_of_adj_start hp₁ hadj₂ hw₂
  exact hne (hsnd₁.trans hsnd₂.symm)

lemma exists_unique_branch_of_ne [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {r u : V} (hur : u ≠ r) :
    ∃! w ∈ T.neighborFinset r, u ∈ subtreeVerts T r w := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r u
  have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne hur.symm
  refine ⟨p.snd, ⟨(T.mem_neighborFinset r p.snd).mpr (p.adj_snd hnotnil),
    ⟨p, hp, List.mem_of_mem_tail (p.snd_mem_tail_support hnotnil)⟩⟩, fun w ⟨hw, huw⟩ ↦ ?_⟩
  rcases huw with ⟨q, hq, hqw⟩
  have hqp : q = p := (hT.existsUnique_path r u).unique hq hp
  subst hqp
  exact hT.isAcyclic.eq_snd_of_adj_start hp ((T.mem_neighborFinset r w).mp hw) hqw

lemma branch_closed_adj_ne_root (hT : T.IsTree) {r w : V} (hadj : T.Adj r w) {u v : V}
    (hu : u ∈ subtreeVerts T r w) (huv : T.Adj u v) (hvr : v ≠ r) :
    v ∈ subtreeVerts T r w := by
  classical
  rcases hu with ⟨p, hp, hw⟩
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path r v
  by_cases hvp : v ∈ p.support
  · have hqp : q = p.takeUntil v hvp :=
      (hT.existsUnique_path r v).unique hq (hp.takeUntil hvp)
    have hnotnil : ¬ q.Nil := Walk.not_nil_of_ne hvr.symm
    have hvsnd : q.snd = p.snd := by
      have hlen : ¬ (p.takeUntil v hvp).Nil := hqp ▸ hnotnil
      have h1 : T.Adj r (p.takeUntil v hvp).snd := (p.takeUntil v hvp).adj_snd hlen
      have h2 : (p.takeUntil v hvp).snd ∈ p.support :=
        (p.support_takeUntil_subset_support hvp)
          (List.mem_of_mem_tail ((p.takeUntil v hvp).snd_mem_tail_support hlen))
      exact hqp ▸ hT.isAcyclic.eq_snd_of_adj_start hp h1 h2
    have hwsnd : w = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp hadj hw
    refine ⟨q, hq, ?_⟩
    rw [hwsnd, ← hvsnd]
    exact List.mem_of_mem_tail (q.snd_mem_tail_support hnotnil)
  · have hqp : q = p.concat huv :=
      (hT.existsUnique_path r v).unique hq (hp.concat hvp huv)
    refine ⟨q, hq, ?_⟩
    rw [hqp]
    exact p.support_subset_support_concat _ hw

lemma adj_root_mem_branch_eq (hT : T.IsTree) {r w u : V} (hadj : T.Adj r w)
    (hu : u ∈ subtreeVerts T r w) (hru : T.Adj r u) : u = w := by
  rcases hu with ⟨p, hp, hw⟩
  have h1 : p = Walk.cons hru Walk.nil :=
    (hT.existsUnique_path r u).unique hp (Walk.IsPath.cons Walk.IsPath.nil (by simp [hru.ne]))
  subst h1
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hw
  rcases hw with rfl | hmem
  · exact False.elim (hadj.ne rfl)
  · rcases hmem with rfl | hmem'
    · rfl
    · exact False.elim (List.not_mem_nil hmem')

lemma subtreeVerts_isTree (hT : T.IsTree) {r x : V} :
    (T.induce (subtreeVerts T r x)).IsTree := by
  classical
  have hne : Nonempty (subtreeVerts T r x) := ⟨⟨x, mem_subtreeVerts_self hT r x⟩⟩
  refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hreach : ∀ a (ha : a ∈ subtreeVerts T r x),
      (T.induce (subtreeVerts T r x)).Reachable ⟨x, mem_subtreeVerts_self hT r x⟩ ⟨a, ha⟩ := by
    intro a ha
    rcases ha with ⟨p, hp, hx⟩
    have hsub : ∀ z ∈ (p.dropUntil x hx).support, z ∈ subtreeVerts T r x := by
      intro z hz
      have hspec : (p.takeUntil x hx).append (p.dropUntil x hx) = p := p.take_spec hx
      have hnd : ((p.takeUntil x hx).append (p.dropUntil x hx)).support.Nodup :=
        (hspec ▸ hp).support_nodup
      rw [Walk.support_append] at hnd
      have hsub_tail : ((p.dropUntil x hx).takeUntil z hz).support.tail ⊆
          (p.dropUntil x hx).support.tail := by
        have hpre := (p.dropUntil x hx).support_takeUntil_prefix_support hz
        cases h1 : ((p.dropUntil x hx).takeUntil z hz).support with
        | nil => simp
        | cons a1 l1 =>
          cases h2 : (p.dropUntil x hx).support with
          | nil => simp [h2] at hpre
          | cons a2 l2 =>
            rw [h1, h2] at hpre
            exact (List.cons_prefix_cons.mp hpre).2.subset
      have hnd_concat :
          ((p.takeUntil x hx).append ((p.dropUntil x hx).takeUntil z hz)).support.Nodup := by
        rw [Walk.support_append, List.nodup_append]
        refine ⟨(hp.takeUntil hx).support_nodup,
          ((hp.dropUntil hx).takeUntil hz).support_nodup.sublist (List.tail_sublist _), ?_⟩
        intro y₁ hy1 y₂ hy2 heq
        exact (List.nodup_append.mp hnd).2.2 y₁ hy1 y₂ (hsub_tail hy2) heq
      refine ⟨(p.takeUntil x hx).append ((p.dropUntil x hx).takeUntil z hz),
        (Walk.isPath_def _).mpr hnd_concat, ?_⟩
      rw [Walk.mem_support_append_iff]
      exact Or.inl (Walk.end_mem_support _)
    exact (Walk.induce _ (p.dropUntil x hx) hsub).reachable
  exact (hreach u hu).symm.trans (hreach v hv)

lemma subtreeVerts_branch_degree [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {r w : V} (hadj : T.Adj r w)
    [DecidablePred (· ∈ subtreeVerts T r w)] :
    (T.induce (subtreeVerts T r w)).degree ⟨w, mem_subtreeVerts_self hT r w⟩ + 1 =
      T.degree w := by
  classical
  let Tw := T.induce (subtreeVerts T r w)
  have hmap : (Tw.neighborFinset ⟨w, mem_subtreeVerts_self hT r w⟩).image Subtype.val =
      (T.neighborFinset w).erase r := by
    ext y
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists,
      SimpleGraph.induce_adj, Finset.mem_erase, ne_eq, Tw]
    constructor
    · rintro ⟨hy, hyb, hwy, rfl⟩
      refine ⟨fun hyr ↦ ?_, hwy⟩
      subst hyr
      exact not_mem_subtreeVerts_root_of_ne hadj.ne' hyb
    · rintro ⟨hyr, hwy⟩
      exact ⟨y, branch_closed_adj_ne_root hT hadj (mem_subtreeVerts_self hT r w) hwy hyr,
        hwy, rfl⟩
  have hcard : Tw.degree ⟨w, mem_subtreeVerts_self hT r w⟩ =
      ((T.neighborFinset w).erase r).card := by
    rw [SimpleGraph.degree, ← hmap, Finset.card_image_of_injective _ Subtype.coe_injective]
  rw [show (T.induce (subtreeVerts T r w)).degree ⟨w, mem_subtreeVerts_self hT r w⟩ =
      ((T.neighborFinset w).erase r).card from hcard,
    Finset.card_erase_of_mem ((T.mem_neighborFinset w r).mpr hadj.symm)]
  have hpos : 0 < (T.neighborFinset w).card :=
    Finset.card_pos.mpr ⟨r, (T.mem_neighborFinset w r).mpr hadj.symm⟩
  rw [SimpleGraph.degree]
  omega

lemma subtreeVerts_branch_degree_ne [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {r w : V} (hadj : T.Adj r w) {x : V} (hx : x ∈ subtreeVerts T r w)
    (hxw : x ≠ w) [DecidablePred (· ∈ subtreeVerts T r w)] :
    (T.induce (subtreeVerts T r w)).degree ⟨x, hx⟩ = T.degree x := by
  classical
  let Tw := T.induce (subtreeVerts T r w)
  have hmap : (Tw.neighborFinset ⟨x, hx⟩).image Subtype.val = T.neighborFinset x := by
    ext y
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists,
      SimpleGraph.induce_adj, Tw]
    constructor
    · rintro ⟨_, _, hxy, rfl⟩; exact hxy
    · intro hxy
      have hyr : y ≠ r := by
        intro hyr
        subst hyr
        exact hxw (adj_root_mem_branch_eq hT hadj hx hxy.symm)
      exact ⟨y, branch_closed_adj_ne_root hT hadj hx hxy hyr, hxy, rfl⟩
  rw [SimpleGraph.degree, SimpleGraph.degree, ← hmap,
    Finset.card_image_of_injective _ Subtype.coe_injective]

lemma subtreeVerts_branch_edist (hT : T.IsTree) {r w u : V}
    (hadj : T.Adj r w) (hu : u ∈ subtreeVerts T r w) :
    T.edist r u = 1 + (T.induce (subtreeVerts T r w)).edist ⟨w, mem_subtreeVerts_self hT r w⟩
      ⟨u, hu⟩ := by
  classical
  rcases hu with ⟨p, hp, hw⟩
  have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne (fun hru ↦ by
    subst hru; exact not_mem_subtreeVerts_root_of_ne hadj.ne' ⟨p, hp, hw⟩)
  have hsnd : w = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp hadj hw
  cases p with
  | nil => exact False.elim (hnotnil Walk.Nil.nil)
  | @cons _ y _ h_ry tail =>
    simp only [Walk.snd_cons] at hsnd
    have hyw : w = y := hsnd
    subst hyw
    have htail_path : tail.IsPath := hp.of_cons
    have hsub : ∀ z ∈ tail.support, z ∈ subtreeVerts T r w := by
      intro z hz
      refine ⟨Walk.cons h_ry (tail.takeUntil z hz), ?_, ?_⟩
      · exact (htail_path.takeUntil hz).cons fun hr ↦
          ((Walk.cons_isPath_iff h_ry tail).mp hp).2 (tail.support_takeUntil_subset_support hz hr)
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    let tail_ind := Walk.induce (subtreeVerts T r w) tail hsub
    have htail_ind_path : tail_ind.IsPath := by
      rw [Walk.isPath_def, Walk.support_induce]
      have hinj : Function.Injective (Subtype.val : subtreeVerts T r w → V) := Subtype.coe_injective
      exact (List.nodup_map_iff hinj).mp (by
        simpa [List.map_attachWith] using htail_path.support_nodup)
    have hed_sub := edist_eq_length_of_isPath (subtreeVerts_isTree hT (r := r) (x := w))
      htail_ind_path
    have hed_top := edist_eq_length_of_isPath hT hp
    have hlen : tail_ind.length = tail.length := by
      have hm := Walk.length_map (Embedding.induce (subtreeVerts T r w)).toHom tail_ind
      rw [Walk.map_induce] at hm
      exact hm.symm
    rw [hed_top, hed_sub, hlen]
    simp only [Walk.length_cons]
    exact congr_arg ((↑) : ℕ → ℕ∞) (Nat.add_comm tail.length 1)

end SubtreeVerts

end Papers.arxiv_2610_25391
