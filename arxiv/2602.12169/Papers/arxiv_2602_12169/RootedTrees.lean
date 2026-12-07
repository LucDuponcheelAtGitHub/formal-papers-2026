module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ton That Quoc Tan, "Independence
   Polynomials of graphs and degree of $h$-polynomials of edge ideals", arXiv:2602.12169v2,
   https://arxiv.org/abs/2602.12169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12169.Elimination
public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.TopologicalTree.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Section 4.2 (Trees & Whiskered Bipartite): Rooted Trees and Whiskered Bipartite Graphs

Formalizes the rooted-tree and whiskered-bipartite applications in Section 4.2 of
`arXiv:2602.12169v2`, built on canonical `SimpleGraph.IsTree.children`,
`SimpleGraph.IsRootedKaryTree`, `SimpleGraph.IsSupportVertex`, and `SimpleGraph.IsBipartiteWith`.

## Source correspondence

`h-polynomialV5.tex:997-1051`:
- Rooted trees `Definition`, `Corollary \ref{rootedtree}`, and $a$-invariant `Corollary`
  (`L999-1043`): canonical `SimpleGraph.IsTree.children` and `SimpleGraph.IsRootedKaryTree`,
  `natDegree_hPoly_rootedTree_eq_iff`, `natDegree_hPoly_rootedKaryTree_eq_iff`,
  `aInvariant_rootedTree_eq_zero_iff`, `aInvariant_rootedKaryTree_eq_zero_iff`.
- Whiskered bipartite `Corollary` (`L1045-1051`): `natDegree_hPoly_of_whiskered_bipartite`
  (using canonical `SimpleGraph.IsSupportVertex`).
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Rooted Trees -/

section RootedTrees

private lemma vertexLength_lt_card {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (o v : V) : T.vertexLength o v < Fintype.card V := by
  classical
  have hcard := hT.card_ancestorFinset o v
  have hle : (hT.ancestorFinset o v).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma exists_rootedLeaf_descendant {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    ∀ v : V, ∃ l : V, hT.IsAncestor o v l ∧ hT.children o l = ∅ := by
  let : Fintype V := Fintype.ofFinite V
  have haux : ∀ d : ℕ, ∀ v : V, Fintype.card V - T.vertexLength o v ≤ d →
      ∃ l : V, hT.IsAncestor o v l ∧ hT.children o l = ∅ := by
    intro d
    induction d with
    | zero => intro v hv; have := vertexLength_lt_card hT o v; omega
    | succ d ih =>
      intro v hv
      by_cases hch : hT.children o v = ∅
      · exact ⟨v, hT.isAncestor_refl o v, hch⟩
      · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hch
        have := hc.vertexLength_eq
        have := vertexLength_lt_card hT o v
        obtain ⟨l, hcl, hl⟩ := ih c (by omega)
        exact ⟨l, hT.isAncestor_trans hc.isAncestor hcl, hl⟩
  exact fun v ↦ haux (Fintype.card V) v (Nat.sub_le _ _)

private lemma vertexLength_le_of_forall_rootedLeaf_eq {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {o : V} {n : ℕ}
    (hleaves : ∀ v, hT.children o v = ∅ → T.vertexLength o v = n) (v : V) :
    T.vertexLength o v ≤ n := by
  obtain ⟨l, hvl, hl⟩ := exists_rootedLeaf_descendant hT o v
  exact (hT.vertexLength_le_of_isAncestor hvl).trans_eq (hleaves l hl)

private lemma children_nonempty_of_vertexLength_lt {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o : V} {n : ℕ} (hleaves : ∀ v, hT.children o v = ∅ → T.vertexLength o v = n)
    {v : V} (hv : T.vertexLength o v < n) : (hT.children o v).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp; have := hleaves v hemp; omega

private lemma children_eq_empty_of_vertexLength_eq {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {o : V} {n : ℕ}
    (hleaves : ∀ v, hT.children o v = ∅ → T.vertexLength o v = n)
    {v : V} (hv : T.vertexLength o v = n) : hT.children o v = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro c hc
  have := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves c
  have := hc.vertexLength_eq
  omega

private lemma isStarGraph_sector_at_pred {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {o : V} {n : ℕ}
    (hleaves : ∀ v, hT.children o v = ∅ → T.vertexLength o v = n)
    {c : V} (hc : T.vertexLength o c + 1 = n) :
    IsStarGraph (T.induce (hT.sector o c)) ∧ Nontrivial (hT.sector o c) := by
  obtain ⟨l₀, hl₀⟩ := children_nonempty_of_vertexLength_lt hT hleaves (v := c) (by omega)
  refine ⟨?_, ⟨⟨⟨c, hT.self_mem_sector o c⟩, ⟨l₀, hl₀.isAncestor⟩,
    fun h ↦ hl₀.ne (congrArg Subtype.val h)⟩⟩⟩
  have hcadj : ∀ x : hT.sector o c, x ≠ ⟨c, hT.self_mem_sector o c⟩ →
      (T.induce (hT.sector o c)).Adj ⟨c, hT.self_mem_sector o c⟩ x := by
    rintro ⟨x, hx⟩ hne
    have hx_ne : x ≠ c := fun h ↦ hne (Subtype.ext h)
    have hlt := hT.vertexLength_lt_of_isAncestor_ne hx hx_ne.symm
    have hle := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves x
    obtain ⟨c', ⟨hcc', hxc'⟩, _⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := c) (v := x)).mp ⟨hx, hx_ne⟩
    have hc'_len := hcc'.vertexLength_eq
    have hxe : x = c' := by
      by_contra hxc'_ne
      have := hT.vertexLength_lt_of_isAncestor_ne hxc' (Ne.symm hxc'_ne)
      omega
    subst hxe; exact hcc'.adj
  have hcinc : ∀ a b : hT.sector o c, (T.induce (hT.sector o c)).Adj a b →
      a = ⟨c, hT.self_mem_sector o c⟩ ∨ b = ⟨c, hT.self_mem_sector o c⟩ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    change T.Adj a b at hadj
    have := hT.vertexLength_le_of_isAncestor ha
    have := hT.vertexLength_le_of_isAncestor hb
    have := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves a
    have := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves b
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch
    · have := hch.vertexLength_eq
      left; apply Subtype.ext; by_contra hne
      have := hT.vertexLength_lt_of_isAncestor_ne ha (Ne.symm hne); omega
    · have := hch.vertexLength_eq
      right; apply Subtype.ext; by_contra hne
      have := hT.vertexLength_lt_of_isAncestor_ne hb (Ne.symm hne); omega
  rw [isStarGraph_iff]
  refine ⟨⟨c, hT.self_mem_sector o c⟩, ?_⟩
  ext a b
  rw [SimpleGraph.starGraph_adj]
  refine ⟨fun hadj ↦ ⟨hadj.ne, hcinc a b hadj⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
  rcases hor with rfl | rfl
  · exact hcadj b hne.symm
  · exact (hcadj a hne).symm

private lemma isTree_induce_vertexLength_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (o : V) (k : ℕ) : (T.induce {v : V | T.vertexLength o v ≤ k}).IsTree := by
  let S : Set V := {v : V | T.vertexLength o v ≤ k}
  have ho : o ∈ S := by simp [S]
  have hreach : ∀ v : S, (T.induce S).Reachable ⟨o, ho⟩ v := by
    intro ⟨v, hv⟩
    have hanc : ∀ m : ℕ, ∀ x : V, (hx : T.vertexLength o x = m) → (hmk : m ≤ k) →
        (T.induce S).Reachable ⟨o, ho⟩ ⟨x, by change T.vertexLength o x ≤ k; omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro x hx _
        obtain rfl : x = o := hT.vertexLength_eq_zero_iff.mp hx
        exact Reachable.refl _
      | succ m ih =>
        intro x hx hmk
        have hne : x ≠ o := fun h ↦ by subst h; simp at hx
        have hpar_len : T.vertexLength o (hT.treeParent o x) = m := by
          have := hT.vertexLength_treeParent_add_one hne; omega
        exact (ih (hT.treeParent o x) hpar_len (by omega)).trans
          (Adj.reachable (hT.adj_treeParent hne))
    exact hanc (T.vertexLength o v) v rfl hv
  have : Nonempty S := ⟨⟨o, ho⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v),
    fun u p hp ↦ ?_⟩
  exact hT.isAcyclic _
    (hp.map (f := (SimpleGraph.Embedding.induce (G := T) S).toHom)
      (SimpleGraph.Embedding.induce (G := T) S).injective)

private lemma vertexLength_induce_le_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (o : V) (k : ℕ) (v : {v : V | T.vertexLength o v ≤ k}) :
    (T.induce {v : V | T.vertexLength o v ≤ k}).vertexLength ⟨o, by simp⟩ v =
      T.vertexLength o v.1 := by
  let S : Set V := {v : V | T.vertexLength o v ≤ k}
  have ho : o ∈ S := by simp [S]
  let hT' : (T.induce S).IsTree := isTree_induce_vertexLength_le hT o k
  let emb := SimpleGraph.Embedding.induce (G := T) S
  have hp_path : ((hT'.uniquePath ⟨o, ho⟩ v).map emb.toHom).IsPath :=
    (hT'.uniquePath_isPath ⟨o, ho⟩ v).map emb.injective
  have heq : (hT'.uniquePath ⟨o, ho⟩ v).map emb.toHom = hT.uniquePath o v.1 :=
    hT.uniquePath_eq_of_isPath hp_path
  have h1 : (hT'.uniquePath ⟨o, ho⟩ v).length = (T.induce S).dist ⟨o, ho⟩ v :=
    hT'.uniquePath_length_eq_dist ⟨o, ho⟩ v
  have h2 : (hT.uniquePath o v.1).length = T.dist o v.1 :=
    hT.uniquePath_length_eq_dist o v.1
  calc (T.induce S).vertexLength ⟨o, ho⟩ v
      = (T.induce S).dist ⟨o, ho⟩ v := rfl
    _ = (hT'.uniquePath ⟨o, ho⟩ v).length := h1.symm
    _ = ((hT'.uniquePath ⟨o, ho⟩ v).map emb.toHom).length := (Walk.length_map _ _).symm
    _ = (hT.uniquePath o v.1).length := congrArg Walk.length heq
    _ = T.vertexLength o v.1 := h2

private lemma deleteLevel_eval_neg_one {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {o : V} {k : ℕ}
    (hleaves : ∀ v, hT.children o v = ∅ → T.vertexLength o v = k + 3) :
    ∀ A : Finset V, (∀ w ∈ A, T.vertexLength o w = k + 1) →
      T.independencePolynomial.eval (-1) =
        (deleteVertices T (A : Set V)).independencePolynomial.eval (-1) := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    let e : T ≃g deleteVertices T ((∅ : Finset V) : Set V) :=
      { toFun := fun v ↦ ⟨v, by simp⟩, invFun := fun v ↦ v.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp }
    exact iso_independencePolynomial_eval_neg_one e
  | @insert w₀ A hw₀ ih =>
    intro hA
    have hA' : ∀ w ∈ A, T.vertexLength o w = k + 1 :=
      fun w hw ↦ hA w (Finset.mem_insert_of_mem hw)
    rw [ih hA']
    have hw₀_len : T.vertexLength o w₀ = k + 1 := hA w₀ (Finset.mem_insert_self w₀ A)
    obtain ⟨c, hc⟩ := children_nonempty_of_vertexLength_lt hT hleaves (v := w₀) (by omega)
    have hc_len : T.vertexLength o c = k + 2 := by have := hc.vertexLength_eq; omega
    obtain ⟨l, hl⟩ := children_nonempty_of_vertexLength_lt hT hleaves (v := c) (by omega)
    have hl_len : T.vertexLength o l = k + 3 := by have := hl.vertexLength_eq; omega
    have hc_not_A : c ∉ A := fun h ↦ by have := hA' c h; omega
    have hl_not_A : l ∉ A := fun h ↦ by have := hA' l h; omega
    let H := deleteVertices T (A : Set V)
    let w' : {x : V // x ∉ A} := ⟨w₀, hw₀⟩
    have hl_not_cl : (⟨l, hl_not_A⟩ : {x : V // x ∉ A}) ∉ H.closedNeighborSet w' := by
      rw [SimpleGraph.mem_closedNeighborSet]
      rintro (heq | hadj)
      · have hlw : l = w₀ := congrArg Subtype.val heq
        rw [hlw] at hl_len; omega
      · rw [deleteVertices_adj] at hadj
        change T.Adj w₀ l at hadj
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with h1 | h1 <;>
          (have := h1.vertexLength_eq; omega)
    have hl_iso : (H.deleteClosedNeighborhood w').IsIsolated ⟨⟨l, hl_not_A⟩, hl_not_cl⟩ := by
      rintro ⟨⟨z, hzA⟩, hz_cl⟩ hadj
      rw [SimpleGraph.deleteClosedNeighborhood_adj, deleteVertices_adj] at hadj
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hpar
      · have hemp := children_eq_empty_of_vertexLength_eq hT hleaves hl_len
        have : z ∈ hT.children o l := hch
        rw [hemp] at this; exact this
      · have hzc : z = c := hpar.unique_parent hl
        have hc_cl : (⟨c, hc_not_A⟩ : {x : V // x ∉ A}) ∈ H.closedNeighborSet w' := by
          rw [SimpleGraph.mem_closedNeighborSet, deleteVertices_adj]; exact Or.inr hc.adj
        apply hz_cl; convert hc_cl using 1; exact Subtype.ext hzc
    have hdel := independencePolynomial_vertex_deletion H w'
    have hiso0 := independencePolynomial_eval_neg_one_of_isIsolated hl_iso
    have hev : H.independencePolynomial.eval (-1) =
        (H.deleteVertex w').independencePolynomial.eval (-1) := by
      rw [hdel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hiso0, mul_zero,
        add_zero]
    rw [hev]
    let eIns : H.deleteVertex w' ≃g deleteVertices T ((insert w₀ A : Finset V) : Set V) :=
      { toFun := fun y ↦ ⟨y.1.1, fun hmem ↦ by
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
          rcases hmem with h | hS
          · exact y.2 (Subtype.ext h)
          · exact y.1.2 hS⟩
        invFun := fun x ↦
          ⟨⟨x.1, fun hS ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hS))⟩,
            fun heq ↦ x.2 (Finset.mem_coe.mpr (by
              rw [congrArg Subtype.val heq]; exact Finset.mem_insert_self w₀ A))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := fun {a b} ↦ by simp [H] }
    exact iso_independencePolynomial_eval_neg_one eIns

private lemma rootedTree_eval_neg_one_ne_zero_iff :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (o : V),
      (∀ v, hT.children o v = ∅ → T.vertexLength o v = n) →
      (T.independencePolynomial.eval (-1) ≠ 0 ↔ n % 3 = 1 ∨ n % 3 = 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT o hleaves
    classical
    match n with
    | 0 =>
      have hall : ∀ v : V, v = o := fun v ↦ hT.vertexLength_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero (vertexLength_le_of_forall_rootedLeaf_eq hT hleaves v))
      let : Unique V := ⟨⟨o⟩, hall⟩
      rw [independencePolynomial_of_unique]; simp
    | 1 =>
      obtain ⟨c₀, hc₀⟩ := children_nonempty_of_vertexLength_lt hT hleaves (v := o) (by simp)
      have : Nontrivial V := ⟨⟨o, c₀, hc₀.ne⟩⟩
      have hoadj : ∀ v : V, v ≠ o → T.Adj o v := fun v hv ↦ by
        have := hT.vertexLength_pos_of_ne hv
        have := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves v
        have := hT.vertexLength_treeParent_add_one hv
        have hpar_o : hT.treeParent o v = o := hT.vertexLength_eq_zero_iff.mp (by omega)
        rw [← hpar_o]; exact hT.adj_treeParent hv
      have hoinc : ∀ u v : V, T.Adj u v → u = o ∨ v = o := fun u v hadj ↦ by
        have := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves u
        have := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves v
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch
        · have := hch.vertexLength_eq; left; exact hT.vertexLength_eq_zero_iff.mp (by omega)
        · have := hch.vertexLength_eq; right; exact hT.vertexLength_eq_zero_iff.mp (by omega)
      have hstar : IsStarGraph T := by
        rw [isStarGraph_iff]
        refine ⟨o, ?_⟩
        ext u v
        rw [SimpleGraph.starGraph_adj]
        refine ⟨fun hadj ↦ ⟨hadj.ne, hoinc u v hadj⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
        rcases hor with rfl | rfl
        · exact hoadj v hne.symm
        · exact (hoadj u hne).symm
      rw [independencePolynomial_eval_neg_one_of_isStarGraph hstar]; simp
    | 2 =>
      obtain ⟨c₀, hc₀⟩ := children_nonempty_of_vertexLength_lt hT hleaves (v := o) (by simp)
      have hc₀_len : T.vertexLength o c₀ = 1 := by simpa using hc₀.vertexLength_eq
      obtain ⟨l₀, hl₀⟩ := children_nonempty_of_vertexLength_lt hT hleaves (v := c₀) (by omega)
      have hl₀_len : T.vertexLength o l₀ = 2 := by have := hl₀.vertexLength_eq; omega
      have hl₀_not_cl : l₀ ∉ T.closedNeighborSet o := by
        rw [SimpleGraph.mem_closedNeighborSet]
        rintro (rfl | hadj)
        · simp at hl₀_len
        · have := dist_eq_one_iff_adj.mpr hadj; rw [SimpleGraph.vertexLength_def] at hl₀_len; omega
      have hl₀_iso : (T.deleteClosedNeighborhood o).IsIsolated ⟨l₀, hl₀_not_cl⟩ := by
        rintro ⟨z, hz⟩ hadj
        rw [SimpleGraph.deleteClosedNeighborhood_adj] at hadj
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hpar
        · have hemp := children_eq_empty_of_vertexLength_eq hT hleaves hl₀_len
          have : z ∈ hT.children o l₀ := hch
          rw [hemp] at this; exact this
        · have hzc : z = c₀ := hpar.unique_parent hl₀
          apply hz; rw [hzc, SimpleGraph.mem_closedNeighborSet]
          exact Or.inr hc₀.adj
      have hev : T.independencePolynomial.eval (-1) =
          (T.deleteVertex o).independencePolynomial.eval (-1) := by
        rw [independencePolynomial_vertex_deletion T o, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, independencePolynomial_eval_neg_one_of_isIsolated hl₀_iso, mul_zero,
          add_zero]
      let eIso : SimpleGraph.disjointUnion (fun c : hT.children o o ↦ T.induce (hT.sector o c.1))
          ≃g T.deleteVertex o :=
        { toEquiv := (hT.sigmaChildrenSectorEquiv o o).trans
            { toFun := fun v ↦ ⟨v.1, v.2.2⟩
              invFun := fun v ↦ ⟨v.1, hT.isAncestor_root o v.1, v.2⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          map_rel_iff' := by
            rintro ⟨⟨c₁, hc₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨c₂, hc₂⟩, ⟨x₂, hx₂⟩⟩
            change T.Adj x₁ x₂ ↔ _
            rw [SimpleGraph.disjointUnion_adj]
            constructor
            · intro hadj
              have hc_eq : c₁ = c₂ := by
                rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch
                · by_contra hne
                  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
                    (hT.isAncestor_trans hx₁ hch.isAncestor) hx₂
                · by_contra hne
                  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
                    hx₁ (hT.isAncestor_trans hx₂ hch.isAncestor)
              subst hc_eq; exact ⟨rfl, hadj⟩
            · rintro ⟨h, hadj⟩; obtain rfl : c₁ = c₂ := congrArg Subtype.val h; exact hadj }
      rw [hev, ← iso_independencePolynomial_eval_neg_one eIso,
        independencePolynomial_eval_neg_one_disjointUnion]
      have hprod : (∏ c : hT.children o o,
          (T.induce (hT.sector o c.1)).independencePolynomial.eval (-1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro c _
        have hc_len : T.vertexLength o c.1 + 1 = 2 := by
          have := c.2.vertexLength_eq; simp at this; omega
        obtain ⟨hstar, _⟩ := isStarGraph_sector_at_pred hT hleaves hc_len
        rw [independencePolynomial_eval_neg_one_of_isStarGraph hstar]; norm_num
      simp [hprod]
    | k + 3 =>
      let S : Finset V := Finset.univ.filter fun w ↦ T.vertexLength o w = k + 1
      have hev := deleteLevel_eval_neg_one hT hleaves S fun w hw ↦ (Finset.mem_filter.mp hw).2
      let TopSet : Set V := {v : V | T.vertexLength o v ≤ k}
      let L : Type _ := {c : V // T.vertexLength o c = k + 2}
      have hS_iff : ∀ v : V, v ∉ (S : Set V) ↔ T.vertexLength o v ≠ k + 1 := fun v ↦ by simp [S]
      let rep : ∀ v : V, k + 2 ≤ T.vertexLength o v → L := fun v hv ↦
        if hc : T.vertexLength o v = k + 2 then ⟨v, hc⟩
        else
          have hne : v ≠ o := fun h ↦ by subst h; simp at hv
          have hle := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves v
          have hpl := hT.vertexLength_treeParent_add_one hne
          ⟨hT.treeParent o v, by omega⟩
      have hrep_anc : ∀ (v : V) (hv : k + 2 ≤ T.vertexLength o v),
          v ∈ hT.sector o (rep v hv).1 := fun v hv ↦ by
        dsimp only [rep]
        split_ifs with hc
        · exact hT.self_mem_sector o v
        · exact hT.treeParent_isAncestor (fun h ↦ by subst h; simp at hv)
      have hrep_eq : ∀ (c : L) (v : V) (hv : v ∈ hT.sector o c.1),
          rep v (by have := hT.vertexLength_le_of_isAncestor hv; omega) = c := by
        intro c v hv
        have hge := hT.vertexLength_le_of_isAncestor hv
        have hle := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves v
        dsimp only [rep]
        split_ifs with hv2
        · apply Subtype.ext; by_contra hne
          have := hT.vertexLength_lt_of_isAncestor_ne hv (Ne.symm hne); omega
        · have hne_o : v ≠ o := fun h ↦ by
            rw [h, SimpleGraph.vertexLength_self, c.2] at hge; omega
          have hvc_ne : v ≠ c.1 := fun h ↦ by subst h; exact hv2 c.2
          obtain ⟨c', ⟨hcc', hvc'⟩, _⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := c.1) (v := v)).mp ⟨hv, hvc_ne⟩
          have := hcc'.vertexLength_eq
          have hveq : v = c' := by
            by_contra hne; have := hT.vertexLength_lt_of_isAncestor_ne hvc' (Ne.symm hne); omega
          subst hveq
          exact Subtype.ext ((hT.treeParent_eq_iff hne_o).mpr hcc')
      have hdecomp : deleteVertices T (S : Set V) ≃g
          T.induce TopSet ⊕g SimpleGraph.disjointUnion (fun c : L ↦ T.induce (hT.sector o c.1)) :=
        { toFun := fun ⟨v, hv⟩ ↦
            if htop : T.vertexLength o v ≤ k then Sum.inl ⟨v, htop⟩
            else
              have hv2 : k + 2 ≤ T.vertexLength o v := by have := (hS_iff v).mp hv; omega
              Sum.inr ⟨rep v hv2, ⟨v, hrep_anc v hv2⟩⟩
          invFun := fun
            | Sum.inl ⟨v, hv⟩ => ⟨v, (hS_iff v).mpr (by change T.vertexLength o v ≤ k at hv; omega)⟩
            | Sum.inr ⟨c, ⟨v, hv⟩⟩ => ⟨v, (hS_iff v).mpr (by
                have := hT.vertexLength_le_of_isAncestor hv; omega)⟩
          left_inv := fun ⟨v, hv⟩ ↦ by by_cases htop : T.vertexLength o v ≤ k <;> simp [htop]
          right_inv := fun
            | Sum.inl ⟨v, hv⟩ => by change T.vertexLength o v ≤ k at hv; simp [hv]
            | Sum.inr ⟨c, ⟨v, hv⟩⟩ => by
              have hge := hT.vertexLength_le_of_isAncestor hv
              have hnot : ¬ T.vertexLength o v ≤ k := by omega
              simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
              refine Sigma.ext (hrep_eq c v hv) ?_
              exact (Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hrep_eq c v hv]).mpr rfl
          map_rel_iff' := by
            rintro ⟨u, hu⟩ ⟨v, hv⟩
            have hu1 : T.vertexLength o u ≠ k + 1 := (hS_iff u).mp hu
            have hv1 : T.vertexLength o v ≠ k + 1 := (hS_iff v).mp hv
            have hno_cross : ∀ {a b : V}, T.vertexLength o a ≤ k → k + 2 ≤ T.vertexLength o b →
                ¬ T.Adj a b := fun ha hb hadj ↦ by
              rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch <;>
                (have := hch.vertexLength_eq; omega)
            rw [deleteVertices_adj]
            dsimp only [Equiv.coe_fn_mk]
            by_cases hut : T.vertexLength o u ≤ k <;> by_cases hvt : T.vertexLength o v ≤ k
            · simp [hut, hvt]
            · simp only [hut, hvt, ↓reduceDIte, SimpleGraph.sum_adj, false_iff]
              exact hno_cross hut (by omega)
            · simp only [hut, hvt, ↓reduceDIte, SimpleGraph.sum_adj, false_iff]
              exact fun hadj ↦ hno_cross hvt (by omega) hadj.symm
            · simp only [hut, hvt, ↓reduceDIte, SimpleGraph.sum_adj_inr,
                SimpleGraph.disjointUnion_adj]
              have hu2 : k + 2 ≤ T.vertexLength o u := by omega
              have hv2 : k + 2 ≤ T.vertexLength o v := by omega
              have hval : ∀ {c₁ c₂ : L} (hc : c₁ = c₂) (y : hT.sector o c₂.1),
                  (hc ▸ y : hT.sector o c₁.1).1 = y.1 := by rintro c _ rfl y; rfl
              constructor
              · rintro ⟨h, hadj⟩
                change T.Adj u ((h ▸ (⟨v, hrep_anc v hv2⟩ : hT.sector o (rep v hv2).1) :
                  hT.sector o (rep u hu2).1).1) at hadj
                rwa [hval h] at hadj
              · intro hadj
                have hu_le := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves u
                have hv_le := vertexLength_le_of_forall_rootedLeaf_eq hT hleaves v
                have hreq : rep u hu2 = rep v hv2 := by
                  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch
                  · have := hch.vertexLength_eq
                    have hu_eq : T.vertexLength o u = k + 2 := by omega
                    have h1 : rep u hu2 = ⟨u, hu_eq⟩ := by simp [rep, hu_eq]
                    rw [h1]
                    exact (hrep_eq ⟨u, hu_eq⟩ v hch.isAncestor).symm
                  · have := hch.vertexLength_eq
                    have hv_eq : T.vertexLength o v = k + 2 := by omega
                    have h1 : rep v hv2 = ⟨v, hv_eq⟩ := by simp [rep, hv_eq]
                    rw [h1]
                    exact hrep_eq ⟨v, hv_eq⟩ u hch.isAncestor
                refine ⟨hreq, ?_⟩
                change T.Adj u ((hreq ▸ (⟨v, hrep_anc v hv2⟩ : hT.sector o (rep v hv2).1) :
                  hT.sector o (rep u hu2).1).1)
                rwa [hval hreq] }
      rw [hev, iso_independencePolynomial_eval_neg_one hdecomp, independencePolynomial_disjointSum,
        Polynomial.eval_mul, independencePolynomial_eval_neg_one_disjointUnion, mul_ne_zero_iff]
      have hstars : (∏ c : L,
          (T.induce (hT.sector o c.1)).independencePolynomial.eval (-1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro c _
        obtain ⟨hstar, _⟩ := isStarGraph_sector_at_pred hT hleaves (c := c.1) (by omega)
        rw [independencePolynomial_eval_neg_one_of_isStarGraph hstar]; norm_num
      rw [and_iff_left hstars]
      let T' := T.induce TopSet
      have hT' : T'.IsTree := isTree_induce_vertexLength_le hT o k
      let o' : TopSet := ⟨o, by simp [TopSet]⟩
      have hleaves' : ∀ v : TopSet, hT'.children o' v = ∅ → T'.vertexLength o' v = k := by
        intro v hv
        have hlen := vertexLength_induce_le_eq hT o k v
        rw [hlen]
        have hv_le : T.vertexLength o v.1 ≤ k := v.2
        by_contra hne
        obtain ⟨c, hc⟩ := children_nonempty_of_vertexLength_lt hT hleaves (v := v.1) (by omega)
        have hc_top : c ∈ TopSet := by
          change T.vertexLength o c ≤ k; have := hc.vertexLength_eq; omega
        have hc_child : hT'.IsChild o' v ⟨c, hc_top⟩ := by
          rw [hT'.isChild_iff_adj_and_dist_eq]
          refine ⟨hc.adj, ?_⟩
          have h1 := vertexLength_induce_le_eq hT o k ⟨c, hc_top⟩
          rw [← SimpleGraph.vertexLength_def, ← SimpleGraph.vertexLength_def, h1, hlen]
          exact hc.vertexLength_eq
        have : (⟨c, hc_top⟩ : TopSet) ∈ hT'.children o' v := hc_child
        rw [hv] at this; exact this
      rw [ih k (by omega) hT' o' hleaves']; omega

/-- For any finite rooted tree `(T, o)` in which every rooted leaf has level `n`,
`deg h_{R/I(T)}(t) = α(T)` if and only if `n % 3 = 1 ∨ n % 3 = 2`. -/
theorem natDegree_hPoly_rootedTree_eq_iff {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) {n : ℕ}
    (hleaves : ∀ v, hT.children o v = ∅ → T.vertexLength o v = n) :
    (hPoly T).natDegree = T.indepNum ↔ n % 3 = 1 ∨ n % 3 = 2 := by
  let : Fintype V := Fintype.ofFinite V
  rw [natDegree_hPoly_eq_indepNum_iff]
  exact rootedTree_eval_neg_one_ne_zero_iff n hT o hleaves

/-- For any finite rooted `m`-ary tree `(T, o)` in which every rooted leaf has level `n`,
`deg h_{R/I(T)}(t) = α(T)` if and only if `n % 3 = 1 ∨ n % 3 = 2`. -/
theorem natDegree_hPoly_rootedKaryTree_eq_iff {V : Type*} [Finite V] {T : SimpleGraph V}
    {o : V} {m n : ℕ} (hKary : T.IsRootedKaryTree o m)
    (hleaves : ∀ v, hKary.isTree.children o v = ∅ → T.vertexLength o v = n) :
    (hPoly T).natDegree = T.indepNum ↔ n % 3 = 1 ∨ n % 3 = 2 :=
  natDegree_hPoly_rootedTree_eq_iff hKary.isTree o hleaves

/-- For any finite rooted tree `(T, o)` with all rooted leaves at level `n`,
`a(R/I(T)) = 0 ↔ n % 3 = 1 ∨ n % 3 = 2`. -/
theorem aInvariant_rootedTree_eq_zero_iff {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) {n : ℕ}
    (hleaves : ∀ v, hT.children o v = ∅ → T.vertexLength o v = n) :
    aInvariant T = 0 ↔ n % 3 = 1 ∨ n % 3 = 2 := by
  rw [aInvariant_def, sub_eq_zero, Nat.cast_inj]
  exact natDegree_hPoly_rootedTree_eq_iff hT o hleaves

/-- For any finite rooted `m`-ary tree `(T, o)` with all rooted leaves at level `n`,
`a(R/I(T)) = 0 ↔ n % 3 = 1 ∨ n % 3 = 2`. -/
theorem aInvariant_rootedKaryTree_eq_zero_iff {V : Type*} [Finite V] {T : SimpleGraph V}
    {o : V} {m n : ℕ} (hKary : T.IsRootedKaryTree o m)
    (hleaves : ∀ v, hKary.isTree.children o v = ∅ → T.vertexLength o v = n) :
    aInvariant T = 0 ↔ n % 3 = 1 ∨ n % 3 = 2 :=
  aInvariant_rootedTree_eq_zero_iff hKary.isTree o hleaves

end RootedTrees

/-! ### Whiskered Bipartite Graphs -/

section WhiskeredBipartite

private lemma edist_eq_two_of_path2_root {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c) (hnadj : ¬ G.Adj a c) :
    G.edist a c = 2 := by
  refine le_antisymm ?_ ?_
  · let w : G.Walk a c := Walk.cons hab (Walk.cons hbc Walk.nil)
    exact le_trans (G.edist_le w) (by simp [w])
  · rw [← one_add_one_eq_two, ENat.add_one_le_iff (by simp)]
    have h1 : G.edist a c ≠ 1 := by simp [hnadj]
    exact lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne)) (Ne.symm h1)

/-- If `G` is a finite connected bipartite graph with bipartition `(U, V)` (`V` nonempty) in which
every vertex of `V` is a support vertex (adjacent to at least one leaf), then
`deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_of_whiskered_bipartite {Verts : Type*} [Finite Verts]
    (G : SimpleGraph Verts) {U V : Set Verts} (hconn : G.Connected)
    (hbip : G.IsBipartiteWith U V) (hV : V.Nonempty) (hwh : ∀ v ∈ V, G.IsSupportVertex v) :
    (hPoly G).natDegree = G.indepNum := by
  classical
  let : Fintype Verts := Fintype.ofFinite Verts
  obtain ⟨v₀, hv₀⟩ := hV
  obtain ⟨l₀, hv₀l₀, _⟩ := SimpleGraph.isSupportVertex_iff.mp (hwh v₀ hv₀)
  have hnt : Nontrivial Verts := ⟨⟨l₀, v₀, hv₀l₀.ne.symm⟩⟩
  have hdeg_pos : ∀ x : Verts, ∃ y, G.Adj x y := fun x ↦ by
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨p, _⟩ := hconn.exists_isPath x y
    cases p with
    | nil => exact absurd rfl hy
    | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
  have hcov : ∀ x : Verts, x ∈ U ∨ x ∈ V := fun x ↦ by
    obtain ⟨z, hadj⟩ := hdeg_pos x
    rcases hbip.mem_of_adj hadj with ⟨hxU, _⟩ | ⟨hxV, _⟩
    · exact Or.inl hxU
    · exact Or.inr hxV
  let Unonleaf : Finset Verts := Finset.univ.filter fun u ↦ u ∈ U ∧ ¬ G.IsLeaf u
  have helim : ∀ u ∈ Unonleaf, IsElimVertex G u := by
    intro u hu
    obtain ⟨huU, hu_nl⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨v₁, huv₁⟩ := hdeg_pos u
    have hdeg_ge2 : ∃ a b, a ≠ b ∧ G.Adj u a ∧ G.Adj u b := by
      by_contra hno; push Not at hno; apply hu_nl; rw [SimpleGraph.isLeaf_def]
      exact ⟨v₁, huv₁, fun w hw ↦ by by_contra hne; exact hno w v₁ hne hw huv₁⟩
    have hno_leaf : ∀ v, G.IsLeaf v → ¬ G.Adj u v := fun v hv_leaf huv ↦ by
      obtain ⟨l, hvl, hl_leaf⟩ :=
        SimpleGraph.isSupportVertex_iff.mp (hwh v (hbip.mem_of_mem_adj huU huv))
      rw [SimpleGraph.isLeaf_def] at hv_leaf; obtain ⟨_, _, hz_uniq⟩ := hv_leaf
      exact (fun h : l = u ↦ hu_nl (h ▸ hl_leaf)) ((hz_uniq l hvl).trans (hz_uniq u huv.symm).symm)
    have hv₁V : v₁ ∈ V := hbip.mem_of_mem_adj huU huv₁
    obtain ⟨l₁, hv₁l₁, hl₁_leaf⟩ := SimpleGraph.isSupportVertex_iff.mp (hwh v₁ hv₁V)
    have hul₁_nadj : ¬ G.Adj u l₁ := fun hadj ↦
      Set.disjoint_left.mp hbip.disjoint (hbip.mem_of_mem_adj' hv₁V hv₁l₁.symm)
        (hbip.mem_of_mem_adj huU hadj)
    rw [isElimVertex_def]
    exact ⟨hdeg_ge2, hno_leaf, ⟨l₁, hl₁_leaf,
      edist_eq_two_of_path2_root huv₁ hv₁l₁ (fun h ↦ hu_nl (h ▸ hl₁_leaf)) hul₁_nadj⟩⟩
  rw [natDegree_hPoly_eq_indepNum_iff, eval_neg_one_deleteVertices_of_elim G Unonleaf helim]
  let starSet : V → Set Verts := fun v ↦ {x : Verts | x = v.1 ∨ (G.IsLeaf x ∧ G.Adj x v.1)}
  have hleaf_in_V : ∀ {x : Verts}, x ∉ (Unonleaf : Set Verts) → x ∉ V →
      G.IsLeaf x ∧ ∃ v : V, G.Adj x v.1 := fun {x} hx hxV ↦ by
    have hxU : x ∈ U := (hcov x).resolve_right hxV
    have hx_leaf : G.IsLeaf x := by
      by_contra hnl
      exact hx (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU, hnl⟩))
    obtain ⟨w, hxw, _⟩ := (SimpleGraph.isLeaf_def (G := G) (v := x)).mp hx_leaf
    exact ⟨hx_leaf, ⟨w, hbip.mem_of_mem_adj hxU hxw⟩, hxw⟩
  let rep : {x : Verts // x ∉ (Unonleaf : Set Verts)} → V := fun x ↦
    if hxV : x.1 ∈ V then ⟨x.1, hxV⟩ else Classical.choose (hleaf_in_V x.2 hxV).2
  have hrep_mem : ∀ x, x.1 ∈ starSet (rep x) := fun ⟨x, hx⟩ ↦ by
    dsimp only [rep]; split_ifs with hxV
    · exact Or.inl rfl
    · exact Or.inr ⟨(hleaf_in_V hx hxV).1, Classical.choose_spec (hleaf_in_V hx hxV).2⟩
  let eDecomp : deleteVertices G (Unonleaf : Set Verts) ≃g
      SimpleGraph.disjointUnion (fun v : V ↦ G.induce (starSet v)) :=
    { toFun := fun x ↦ ⟨rep x, ⟨x.1, hrep_mem x⟩⟩
      invFun := fun ⟨v, ⟨x, hx⟩⟩ ↦ ⟨x, fun hx_mem ↦ by
        obtain ⟨hxU, hx_nl⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx_mem)).2
        rcases hx with rfl | ⟨hx_leaf, _⟩
        · exact Set.disjoint_left.mp hbip.disjoint hxU v.2
        · exact hx_nl hx_leaf⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, ⟨x, hx⟩⟩ ↦ by
        have hx_not : x ∉ (Unonleaf : Set Verts) := fun hx_mem ↦ by
          obtain ⟨hxU, hx_nl⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx_mem)).2
          rcases hx with rfl | ⟨hx_leaf, _⟩
          · exact Set.disjoint_left.mp hbip.disjoint hxU v.2
          · exact hx_nl hx_leaf
        have hreq : rep ⟨x, hx_not⟩ = v := by
          dsimp only [rep]
          rcases hx with rfl | ⟨hx_leaf, hxv⟩
          · simp [v.2]
          · have hxV : x ∉ V := fun h ↦
              Set.disjoint_left.mp hbip.disjoint (hbip.mem_of_mem_adj' v.2 hxv) h
            simp only [hxV, ↓reduceDIte]
            rw [SimpleGraph.isLeaf_def] at hx_leaf; obtain ⟨_, _, hz_uniq⟩ := hx_leaf
            exact Subtype.ext ((hz_uniq _ (Classical.choose_spec (hleaf_in_V hx_not hxV).2)).trans
              (hz_uniq v.1 hxv).symm)
        exact Sigma.ext hreq ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hreq]).mpr rfl)
      map_rel_iff' := by
        rintro x y
        rw [deleteVertices_adj]; dsimp only [Equiv.coe_fn_mk]; rw [SimpleGraph.disjointUnion_adj]
        have hval : ∀ {v₁ v₂ : V} (hv : v₁ = v₂) (p : starSet v₂),
            (hv ▸ p : starSet v₁).1 = p.1 := by rintro v _ rfl p; rfl
        constructor
        · rintro ⟨h, hadj⟩; have h' : rep x = rep y := h
          change G.Adj x.1
            ((h' ▸ (⟨y.1, hrep_mem y⟩ : starSet (rep y)) : starSet (rep x)).1) at hadj
          rwa [hval h'] at hadj
        · intro hadj
          have hreq : rep x = rep y := by
            dsimp only [rep]
            by_cases hxV : x.1 ∈ V <;> by_cases hyV : y.1 ∈ V
            · exact absurd (hbip.mem_of_mem_adj' hyV hadj)
                (fun hU ↦ Set.disjoint_left.mp hbip.disjoint hU hxV)
            · simp only [hxV, hyV, ↓reduceDIte]
              obtain ⟨_, _, hz_uniq⟩ :=
                (SimpleGraph.isLeaf_def (G := G) (v := y.1)).mp (hleaf_in_V y.2 hyV).1
              exact Subtype.ext ((hz_uniq x.1 hadj.symm).trans
                (hz_uniq _ (Classical.choose_spec (hleaf_in_V y.2 hyV).2)).symm)
            · simp only [hxV, hyV, ↓reduceDIte]
              obtain ⟨_, _, hz_uniq⟩ :=
                (SimpleGraph.isLeaf_def (G := G) (v := x.1)).mp (hleaf_in_V x.2 hxV).1
              exact Subtype.ext ((hz_uniq _ (Classical.choose_spec (hleaf_in_V x.2 hxV).2)).trans
                (hz_uniq y.1 hadj).symm)
            · exact absurd (hbip.mem_of_mem_adj ((hcov x.1).resolve_right hxV) hadj)
                (fun hV' ↦ hyV hV')
          refine ⟨hreq, ?_⟩
          change G.Adj x.1 ((hreq ▸ ⟨y.1, hrep_mem y⟩ : starSet (rep x)).1)
          rwa [hval hreq] }
  rw [iso_independencePolynomial_eval_neg_one eDecomp,
    independencePolynomial_eval_neg_one_disjointUnion, Finset.prod_ne_zero_iff]
  intro v _
  obtain ⟨l, hvl, hl_leaf⟩ := SimpleGraph.isSupportVertex_iff.mp (hwh v.1 v.2)
  have hnt_v : Nontrivial (starSet v) :=
    ⟨⟨⟨v.1, Or.inl rfl⟩, ⟨l, Or.inr ⟨hl_leaf, hvl.symm⟩⟩, fun h ↦ hvl.ne (congrArg Subtype.val h)⟩⟩
  have hstar_v : IsStarGraph (G.induce (starSet v)) := by
    refine isStarGraph_iff.mpr ⟨⟨v.1, Or.inl rfl⟩, ?_⟩
    ext ⟨a, ha⟩ ⟨b, hb⟩; rw [SimpleGraph.starGraph_adj]
    rcases ha with rfl | ⟨_, hav⟩ <;> rcases hb with rfl | ⟨_, hbv⟩
    · simp
    · simp only [SimpleGraph.induce_adj, ne_eq, Subtype.mk.injEq, true_or, and_true]
      exact ⟨fun h ↦ h.ne, fun _ ↦ hbv.symm⟩
    · simp only [SimpleGraph.induce_adj, ne_eq, Subtype.mk.injEq, or_true, and_true]
      exact ⟨fun h ↦ h.ne, fun _ ↦ hav⟩
    · simp only [SimpleGraph.induce_adj, ne_eq, Subtype.mk.injEq]
      refine ⟨fun hadj ↦ absurd (hbip.mem_of_mem_adj (hbip.mem_of_mem_adj' v.2 hav) hadj)
          (Set.disjoint_left.mp hbip.disjoint (hbip.mem_of_mem_adj' v.2 hbv)),
        fun ⟨_, hor⟩ ↦ hor.elim (absurd · hav.ne) (absurd · hbv.ne)⟩
  rw [independencePolynomial_eval_neg_one_of_isStarGraph hstar_v]; norm_num

end WhiskeredBipartite

end Papers.arxiv_2602_12169
