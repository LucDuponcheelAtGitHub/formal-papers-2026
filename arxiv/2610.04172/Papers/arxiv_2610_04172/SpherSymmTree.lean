module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Unbounded
   log-concavity breaks in independence polynomials of spherically symmetric trees",
   arXiv:2610.04172 (v2), https://arxiv.org/abs/2610.04172. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04172.Defs
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree

/-!
# Spherically Symmetric Trees `T(2^m 1^n)`, Deletion Recurrence, Degree, and Reflection

This module establishes the structural and combinatorial properties of the spherically symmetric
trees `T(2^m 1^n)` in César Bautista-Ramos, "Unbounded log-concavity breaks in independence
polynomials of spherically symmetric trees" (`arXiv:2610.04172v2`):

1. **Spherical symmetry, degrees, and Figure 1**: `isSphericallySymmetricRooted_tree2m1n`,
   `degree_sphericallySymmetricTree2m1n`, `card_levelFinset_sphericallySymmetricTree2m1n`,
   `card_tree2m1nVertex`, and the concrete witness `sphericallySymmetricTree2m1n_fig1_witness` for
   `T(2^5 1^3)` (Figure 1, `159` vertices).
2. **Geometric construction of Definition 1**: `gluedBinaryPathTree m n` built directly from
   `SimpleGraph.perfectBinaryTree m` and `SimpleGraph.pathGraph n`, together with the explicit
   graph isomorphism `sphericallySymmetricTree2m1n_iso_gluedBinaryPathTree`.
3. **Initial conditions and recurrence `\label{eq:Aro}`**: `sphericallySymmetricTree2m1n_zero_iso`
   (`P_{n+1}`), `sphericallySymmetricTree2m1n_one_iso` (`P_{2n+3}`), root and closed-neighborhood
   deletion decompositions `sphericallySymmetricTree2m1n_deleteRoot_iso` and
   `sphericallySymmetricTree2m1n_deleteClosedRoot_iso`, and the nonlinear recurrence
   `treeIndepPoly_succ_succ` / `treeIndepPoly_rec`.
4. **Degree formula (Lemma `\label{l:1}`) and reflected recurrence (Theorem `\label{thm:rev}`)**:
   `natDegree_treeIndepPoly_odd_eq`, `natDegree_treeIndepPoly_odd`, exact parity-dependent degree
   gaps, and `reverse_treeIndepPoly_rec` (plus its `ℤ[X]` counterpart).

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2610_04172

/-! ### 1. Spherical Symmetry, Degrees, Levels, and Figure 1 -/

private lemma treeBranchingSeq_prod_range (m n d : ℕ) :
    ∏ i ∈ Finset.range d, treeBranchingSeq m n i =
      if d ≤ m then 2 ^ d else if d ≤ m + n then 2 ^ m else 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases hdm : d < m
    · have hle : d ≤ m := hdm.le
      have hsucc : d + 1 ≤ m := hdm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h), treeBranchingSeq_of_lt_left hdm, pow_succ]
    · have hmd : m ≤ d := Nat.le_of_not_lt hdm
      have hnot1 : ¬ d + 1 ≤ m := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
      by_cases hdmn : d < m + n
      · rw [treeBranchingSeq_of_ge_of_lt hmd hdmn]
        have hsucc : d + 1 ≤ m + n := hdmn
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h)]
        rcases eq_or_lt_of_le hmd with rfl | hlt
        · simp
        · have hnot0 : ¬ d ≤ m := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
            ite_eq_left_iff.mpr (fun h ↦ absurd hdmn.le h), mul_one]
      · have hmnd : m + n ≤ d := Nat.le_of_not_lt hdmn
        have hnot2 : ¬ d + 1 ≤ m + n := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), treeBranchingSeq_of_ge hmnd, mul_zero]

private lemma degree_sphericallySymmetricTree (deg : ℕ → ℕ)
    (v : SimpleGraph.SphericallySymmetricVertex deg) :
    (SimpleGraph.sphericallySymmetricTree deg).degree v =
      (if v.1.length = 0 then 0 else 1) + deg v.1.length := by
  classical
  let G := SimpleGraph.sphericallySymmetricTree deg
  let hT := SimpleGraph.isTree_sphericallySymmetricTree deg
  let o := SimpleGraph.SphericallySymmetricVertex.root deg
  by_cases hv : v = o
  · subst hv
    have hnf : G.neighborFinset o = hT.childrenFinset o o := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.IsTree.mem_childrenFinset_iff,
        hT.adj_iff_isChild_or_isChild]
      exact ⟨fun h ↦ h.elim id fun hc ↦ absurd rfl hc.ne_root, Or.inl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      SimpleGraph.card_childrenFinset_sphericallySymmetricTree]
    simp [o]
  · have hlen0 : v.1.length ≠ 0 := fun h ↦
      hv (Subtype.ext (List.eq_nil_of_length_eq_zero h))
    let p := hT.treeParent o v
    have hp_child : hT.IsChild o p v := hT.isChild_treeParent hv
    have hp_not_child : p ∉ hT.childrenFinset o v := by
      rw [SimpleGraph.IsTree.mem_childrenFinset_iff]
      intro hvc
      have h1 := hp_child.vertexLength_eq
      have h2 := hvc.vertexLength_eq
      omega
    have hnf : G.neighborFinset v = insert p (hT.childrenFinset o v) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        SimpleGraph.IsTree.mem_childrenFinset_iff, hT.adj_iff_isChild_or_isChild]
      · constructor
        · rintro (hc | hc)
          · exact Or.inr hc
          · exact Or.inl (hT.isAncestor_treeParent_of_isChild hc).symm
        · rintro (rfl | hc)
          · exact Or.inr hp_child
          · exact Or.inl hc
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      Finset.card_insert_of_notMem hp_not_child,
      SimpleGraph.card_childrenFinset_sphericallySymmetricTree,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlen0)]
    omega

/-- Exact vertex degree in `sphericallySymmetricTree2m1n m n` in terms of depth `v.1.length`. -/
theorem degree_sphericallySymmetricTree2m1n (m n : ℕ) (v : Tree2m1nVertex m n) :
    (sphericallySymmetricTree2m1n m n).degree v =
      (if v.1.length = 0 then 0 else 1) + treeBranchingSeq m n v.1.length := by
  let e : sphericallySymmetricTree2m1n m n ≃g
      SimpleGraph.sphericallySymmetricTree (treeBranchingSeq m n) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by intro a b; rw [sphericallySymmetricTree2m1n_def]; rfl }
  have hdeg := e.degree_eq v
  change (SimpleGraph.sphericallySymmetricTree (treeBranchingSeq m n)).degree v =
    (sphericallySymmetricTree2m1n m n).degree v at hdeg
  rw [← hdeg]
  exact degree_sphericallySymmetricTree (treeBranchingSeq m n) v

/-- The root of `T(2^m 1^n)` has degree `treeBranchingSeq m n 0`. -/
theorem degree_sphericallySymmetricTree2m1n_root (m n : ℕ) :
    (sphericallySymmetricTree2m1n m n).degree
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq m n)) =
      treeBranchingSeq m n 0 := by
  rw [degree_sphericallySymmetricTree2m1n, SimpleGraph.SphericallySymmetricVertex.root_val,
    List.length_nil, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]

/-- Every non-root vertex `v` of `T(2^m 1^n)` has degree `1 + treeBranchingSeq m n v.1.length`. -/
theorem degree_sphericallySymmetricTree2m1n_of_ne_root {m n : ℕ} {v : Tree2m1nVertex m n}
    (hv : v ≠ SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq m n)) :
    (sphericallySymmetricTree2m1n m n).degree v = 1 + treeBranchingSeq m n v.1.length := by
  have hlen : v.1.length ≠ 0 := fun h ↦
    hv (Subtype.ext (List.eq_nil_of_length_eq_zero h))
  rw [degree_sphericallySymmetricTree2m1n, ite_eq_right_iff.mpr (fun h ↦ absurd h hlen)]

/-- The tree `T(2^m 1^n)` rooted at `.root (treeBranchingSeq m n)` is spherically symmetric. -/
theorem isSphericallySymmetricRooted_tree2m1n (m n : ℕ) :
    IsSphericallySymmetricRooted (sphericallySymmetricTree2m1n m n)
      (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq m n)) := by
  rw [isSphericallySymmetricRooted_iff]
  intro u v huv
  rw [dist_root_sphericallySymmetricTree2m1n, dist_root_sphericallySymmetricTree2m1n] at huv
  rw [degree_sphericallySymmetricTree2m1n, degree_sphericallySymmetricTree2m1n, huv]

/-- Exact vertex count at distance `d` from the root in `T(2^m 1^n)`. -/
theorem card_levelFinset_sphericallySymmetricTree2m1n (m n d : ℕ) :
    ((isTree_sphericallySymmetricTree2m1n m n).levelFinset
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq m n)) d).card =
      if d ≤ m then 2 ^ d else if d ≤ m + n then 2 ^ m else 0 := by
  have heq : (isTree_sphericallySymmetricTree2m1n m n).levelFinset
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq m n)) d =
      (SimpleGraph.isTree_sphericallySymmetricTree (treeBranchingSeq m n)).levelFinset
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq m n)) d := by
    ext v
    simp [SimpleGraph.IsTree.mem_levelFinset_iff, dist_root_sphericallySymmetricTree2m1n]
  rw [heq, SimpleGraph.card_levelFinset_sphericallySymmetricTree, treeBranchingSeq_prod_range]

/-! ### 2. Faithful Geometric Construction of Definition 1 -/

private lemma tree2m1n_adj_iff_snoc_val {m n : ℕ} {u v : Tree2m1nVertex m n} :
    (sphericallySymmetricTree2m1n m n).Adj u v ↔
      (∃ k, v.1 = u.1 ++ [k]) ∨ (∃ k, u.1 = v.1 ++ [k]) := by
  rw [sphericallySymmetricTree2m1n_adj]
  constructor
  · rintro (⟨k, _, h⟩ | ⟨k, _, h⟩)
    · exact Or.inl ⟨k, congrArg Subtype.val h⟩
    · exact Or.inr ⟨k, congrArg Subtype.val h⟩
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    · have hk : k < treeBranchingSeq m n u.1.length := by
        have := v.2 u.1.length (by simp [h])
        simpa [h] using this
      exact Or.inl ⟨k, hk, Subtype.ext h⟩
    · have hk : k < treeBranchingSeq m n v.1.length := by
        have := u.2 v.1.length (by simp [h])
        simpa [h] using this
      exact Or.inr ⟨k, hk, Subtype.ext h⟩

private def pbtToList : {m : ℕ} → SimpleGraph.PerfectBinaryTreeVertex m → List ℕ
  | _, .root => []
  | _, .left u => 0 :: pbtToList u
  | _, .right u => 1 :: pbtToList u

private lemma pbtToList_length :
    {m : ℕ} → (u : SimpleGraph.PerfectBinaryTreeVertex m) → (pbtToList u).length = u.depth
  | _, .root => rfl
  | _, .left u => by simp [pbtToList, pbtToList_length u]
  | _, .right u => by simp [pbtToList, pbtToList_length u]

private lemma pbtToList_lt_two :
    {m : ℕ} → (u : SimpleGraph.PerfectBinaryTreeVertex m) →
      ∀ (i : ℕ) (hi : i < (pbtToList u).length), (pbtToList u)[i]'hi < 2
  | _, .root, _, hi => by
    simp only [pbtToList, List.length_nil] at hi; exact (Nat.not_lt_zero _ hi).elim
  | _, .left _, 0, _ => by simp [pbtToList]
  | _, .left u, i + 1, hi => by
    have hi' : i < (pbtToList u).length := by
      simp only [pbtToList, List.length_cons] at hi; omega
    exact pbtToList_lt_two u i hi'
  | _, .right _, 0, _ => by simp [pbtToList]
  | _, .right u, i + 1, hi => by
    have hi' : i < (pbtToList u).length := by
      simp only [pbtToList, List.length_cons] at hi; omega
    exact pbtToList_lt_two u i hi'

private def pbtOfList :
    (m : ℕ) → (l : List ℕ) → l.length ≤ m → (∀ (i : ℕ) (hi : i < l.length), l[i]'hi < 2) →
      SimpleGraph.PerfectBinaryTreeVertex m
  | 0, _, _, _ => .root
  | _ + 1, [], _, _ => .root
  | m + 1, 0 :: tl, hl, h2 =>
    .left (pbtOfList m tl (by simp only [List.length_cons] at hl; omega) fun i hi ↦
      h2 (i + 1) (by simp only [List.length_cons]; omega))
  | m + 1, 1 :: tl, hl, h2 =>
    .right (pbtOfList m tl (by simp only [List.length_cons] at hl; omega) fun i hi ↦
      h2 (i + 1) (by simp only [List.length_cons]; omega))
  | _ + 1, (k + 2) :: _, _, h2 =>
    False.elim (by have h0 := h2 0 (by simp); simp at h0)

private lemma pbtOfList_pbtToList :
    ∀ {m : ℕ} (u : SimpleGraph.PerfectBinaryTreeVertex m) (hl : (pbtToList u).length ≤ m)
      (h2 : ∀ (i : ℕ) (hi : i < (pbtToList u).length), (pbtToList u)[i]'hi < 2),
      pbtOfList m (pbtToList u) hl h2 = u
  | 0, .root, _, _ => rfl
  | _ + 1, .root, _, _ => rfl
  | _ + 1, .left u, hl, h2 => by
    simp only [pbtToList, pbtOfList]
    exact congrArg SimpleGraph.PerfectBinaryTreeVertex.left (pbtOfList_pbtToList u _ _)
  | _ + 1, .right u, hl, h2 => by
    simp only [pbtToList, pbtOfList]
    exact congrArg SimpleGraph.PerfectBinaryTreeVertex.right (pbtOfList_pbtToList u _ _)

private lemma pbtToList_pbtOfList :
    ∀ (m : ℕ) (l : List ℕ) (hl : l.length ≤ m)
      (h2 : ∀ (i : ℕ) (hi : i < l.length), l[i]'hi < 2),
      pbtToList (pbtOfList m l hl h2) = l
  | 0, [], _, _ => rfl
  | 0, _ :: _, hl, _ => by simp at hl
  | _ + 1, [], _, _ => rfl
  | m + 1, 0 :: tl, hl, h2 => by
    simp only [pbtOfList, pbtToList]
    exact congrArg (0 :: ·) (pbtToList_pbtOfList m tl _ _)
  | m + 1, 1 :: tl, hl, h2 => by
    simp only [pbtOfList, pbtToList]
    exact congrArg (1 :: ·) (pbtToList_pbtOfList m tl _ _)
  | _ + 1, (k + 2) :: _, _, h2 =>
    False.elim (by have h0 := h2 0 (by simp); simp at h0)

private lemma pbtToList_eq_nil_iff {m : ℕ} (u : SimpleGraph.PerfectBinaryTreeVertex m) :
    pbtToList u = [] ↔ u = .root := by
  cases u <;> simp [pbtToList]

private lemma perfectBinaryTree_adj_iff_pbtToList {m : ℕ}
    (u v : SimpleGraph.PerfectBinaryTreeVertex m) :
    (SimpleGraph.perfectBinaryTree m).Adj u v ↔
      (∃ k, pbtToList v = pbtToList u ++ [k]) ∨
        (∃ k, pbtToList u = pbtToList v ++ [k]) := by
  induction m with
  | zero => match u, v with | .root, .root => simp [pbtToList]
  | succ m ih =>
    match u, v with
    | .root, .root => simp [pbtToList]
    | .root, .left v' =>
      simp only [SimpleGraph.perfectBinaryTree_adj_root_iff,
        SimpleGraph.PerfectBinaryTreeVertex.left.injEq, reduceCtorEq, or_false, pbtToList,
        List.nil_append]
      exact ⟨fun h ↦ Or.inl ⟨0, by rw [h]; rfl⟩,
        fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ (pbtToList_eq_nil_iff v').mp (List.cons.inj hk).2)
          (fun ⟨k, hk⟩ ↦ by simp at hk)⟩
    | .root, .right v' =>
      simp only [SimpleGraph.perfectBinaryTree_adj_root_iff, reduceCtorEq,
        SimpleGraph.PerfectBinaryTreeVertex.right.injEq, false_or, pbtToList, List.nil_append]
      exact ⟨fun h ↦ Or.inl ⟨1, by rw [h]; rfl⟩,
        fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ (pbtToList_eq_nil_iff v').mp (List.cons.inj hk).2)
          (fun ⟨k, hk⟩ ↦ by simp at hk)⟩
    | .left u', .root =>
      simp only [SimpleGraph.perfectBinaryTree_adj_left_root, pbtToList, List.nil_append]
      exact ⟨fun h ↦ Or.inr ⟨0, by rw [h]; rfl⟩,
        fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ by simp at hk)
          (fun ⟨k, hk⟩ ↦ (pbtToList_eq_nil_iff u').mp (List.cons.inj hk).2)⟩
    | .left u', .left v' => simpa [pbtToList] using ih u' v'
    | .left _, .right _ => simp [pbtToList]
    | .right u', .root =>
      simp only [SimpleGraph.perfectBinaryTree_adj_right_root, pbtToList, List.nil_append]
      exact ⟨fun h ↦ Or.inr ⟨1, by rw [h]; rfl⟩,
        fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ by simp at hk)
          (fun ⟨k, hk⟩ ↦ (pbtToList_eq_nil_iff u').mp (List.cons.inj hk).2)⟩
    | .right _, .left _ => simp [pbtToList]
    | .right u', .right v' => simpa [pbtToList] using ih u' v'

/-- Vertex type for the geometric definition (Definition 1) of `T(2^m 1^n)`: the `m`-level
perfect binary tree together with `n` pending path vertices attached below each depth-`m` leaf. -/
abbrev GluedBinaryPathVertex (m n : ℕ) : Type :=
  SimpleGraph.PerfectBinaryTreeVertex m ⊕
    ({u : SimpleGraph.PerfectBinaryTreeVertex m // u.depth = m} × Fin n)

/-- Geometric realization of `T(2^m 1^n)` as `perfectBinaryTree m` with a copy of `pathGraph n`
dangling from each depth-`m` leaf (Definition 1, Figure 1). -/
def gluedBinaryPathTree (m n : ℕ) : SimpleGraph (GluedBinaryPathVertex m n) where
  Adj
    | .inl u, .inl v => (SimpleGraph.perfectBinaryTree m).Adj u v
    | .inr (ℓ₁, i₁), .inr (ℓ₂, i₂) => ℓ₁ = ℓ₂ ∧ (SimpleGraph.pathGraph n).Adj i₁ i₂
    | .inl u, .inr (ℓ, i) => u = ℓ.1 ∧ i.val = 0
    | .inr (ℓ, i), .inl u => u = ℓ.1 ∧ i.val = 0
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u => exact (SimpleGraph.perfectBinaryTree m).loopless.irrefl u h
    | inr p => exact (SimpleGraph.pathGraph n).loopless.irrefl p.2 h.2⟩

/-- Adjacency on binary-core vertices of `gluedBinaryPathTree m n`. -/
@[simp, grind =]
theorem gluedBinaryPathTree_adj_inl_inl (m n : ℕ) (u v : SimpleGraph.PerfectBinaryTreeVertex m) :
    (gluedBinaryPathTree m n).Adj (.inl u) (.inl v) ↔ (SimpleGraph.perfectBinaryTree m).Adj u v :=
  by simp only [gluedBinaryPathTree]

/-- Adjacency between a binary-core vertex and a pending-path vertex. -/
@[simp, grind =]
theorem gluedBinaryPathTree_adj_inl_inr (m n : ℕ) (u : SimpleGraph.PerfectBinaryTreeVertex m)
    (ℓ : {w : SimpleGraph.PerfectBinaryTreeVertex m // w.depth = m}) (i : Fin n) :
    (gluedBinaryPathTree m n).Adj (.inl u) (.inr (ℓ, i)) ↔ u = ℓ.1 ∧ i.val = 0 :=
  by simp only [gluedBinaryPathTree]

/-- Adjacency between a pending-path vertex and a binary-core vertex. -/
@[simp, grind =]
theorem gluedBinaryPathTree_adj_inr_inl (m n : ℕ)
    (ℓ : {w : SimpleGraph.PerfectBinaryTreeVertex m // w.depth = m}) (i : Fin n)
    (u : SimpleGraph.PerfectBinaryTreeVertex m) :
    (gluedBinaryPathTree m n).Adj (.inr (ℓ, i)) (.inl u) ↔ u = ℓ.1 ∧ i.val = 0 :=
  by simp only [gluedBinaryPathTree]

/-- Adjacency between two pending-path vertices of `gluedBinaryPathTree m n`. -/
@[simp, grind =]
theorem gluedBinaryPathTree_adj_inr_inr (m n : ℕ)
    (ℓ₁ ℓ₂ : {w : SimpleGraph.PerfectBinaryTreeVertex m // w.depth = m}) (i₁ i₂ : Fin n) :
    (gluedBinaryPathTree m n).Adj (.inr (ℓ₁, i₁)) (.inr (ℓ₂, i₂)) ↔
      ℓ₁ = ℓ₂ ∧ (SimpleGraph.pathGraph n).Adj i₁ i₂ :=
  by simp only [gluedBinaryPathTree]

/-- Decidable adjacency for `gluedBinaryPathTree m n`. -/
instance instDecidableRelGluedBinaryPathTreeAdj (m n : ℕ) :
    DecidableRel (gluedBinaryPathTree m n).Adj
  | .inl u, .inl v =>
    inferInstanceAs (Decidable ((SimpleGraph.perfectBinaryTree m).Adj u v))
  | .inl u, .inr (ℓ, i) =>
    inferInstanceAs (Decidable (u = ℓ.1 ∧ i.val = 0))
  | .inr (ℓ, i), .inl u =>
    inferInstanceAs (Decidable (u = ℓ.1 ∧ i.val = 0))
  | .inr (ℓ₁, i₁), .inr (ℓ₂, i₂) =>
    inferInstanceAs (Decidable (ℓ₁ = ℓ₂ ∧ (SimpleGraph.pathGraph n).Adj i₁ i₂))

private lemma tree2m1nVertex_take_lt_two {m n : ℕ} (v : Tree2m1nVertex m n) :
    ∀ (i : ℕ) (hi : i < (v.1.take m).length), (v.1.take m)[i]'hi < 2 := by
  intro i hi
  have hlen : i < m := by have := List.length_take_le m v.1; omega
  have hi' : i < v.1.length := by have := List.length_take_le' m v.1; omega
  rw [List.getElem_take]
  have hv := v.2 i hi'
  rwa [treeBranchingSeq_of_lt_left hlen] at hv

private lemma tree2m1nVertex_eq_take_append_replicate {m n : ℕ} {v : Tree2m1nVertex m n}
    (hm : m ≤ v.1.length) :
    v.1 = v.1.take m ++ List.replicate (v.1.length - m) 0 := by
  refine List.ext_getElem (by simp [List.length_take, Nat.min_eq_left hm]; omega) fun i h1 _ ↦ ?_
  by_cases him : i < m
  · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
  · have hge : m ≤ i := Nat.le_of_not_lt him
    have hmn : i < m + n := lt_of_lt_of_le h1 v.length_le
    have hlen : (v.1.take m).length = m := by simp [List.length_take, Nat.min_eq_left hm]
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
    have hv := v.2 i h1
    rw [treeBranchingSeq_of_ge_of_lt hge hmn] at hv
    omega

private def toGluedBinaryPathVertex (m n : ℕ) (v : Tree2m1nVertex m n) :
    GluedBinaryPathVertex m n :=
  if hv : v.1.length ≤ m then
    .inl (pbtOfList m v.1 hv fun i hi ↦ by
      have him : i < m := lt_of_lt_of_le hi hv
      have hvi := v.2 i hi
      rwa [treeBranchingSeq_of_lt_left him] at hvi)
  else
    let hmv : m < v.1.length := Nat.lt_of_not_ge hv
    let u := pbtOfList m (v.1.take m) (List.length_take_le m v.1) (tree2m1nVertex_take_lt_two v)
    let hu : u.depth = m := by
      rw [← pbtToList_length u, pbtToList_pbtOfList]
      simp [List.length_take, Nat.min_eq_left hmv.le]
    let hi : v.1.length - (m + 1) < n := by have := v.length_le; omega
    .inr (⟨u, hu⟩, ⟨v.1.length - (m + 1), hi⟩)

private def ofGluedBinaryPathVertex (m n : ℕ) :
    GluedBinaryPathVertex m n → Tree2m1nVertex m n
  | .inl u =>
    ⟨pbtToList u, fun i hi ↦ by
      have hlen := pbtToList_length u
      have hu := u.depth_le
      rw [treeBranchingSeq_of_lt_left (by omega)]
      exact pbtToList_lt_two u i hi⟩
  | .inr (ℓ, i) =>
    ⟨pbtToList ℓ.1 ++ List.replicate (i.val + 1) 0, fun j hj ↦ by
      have hlen : (pbtToList ℓ.1).length = m := (pbtToList_length ℓ.1).trans ℓ.2
      by_cases hjm : j < m
      · rw [List.getElem_append_left (by omega), treeBranchingSeq_of_lt_left hjm]
        exact pbtToList_lt_two ℓ.1 j (by omega)
      · have hjge : m ≤ j := Nat.le_of_not_lt hjm
        have hjmn : j < m + n := by
          simp only [List.length_append, List.length_replicate] at hj
          omega
        rw [List.getElem_append_right (by omega), List.getElem_replicate,
          treeBranchingSeq_of_ge_of_lt hjge hjmn]
        omega⟩

private lemma ofGlued_toGlued (m n : ℕ) (v : Tree2m1nVertex m n) :
    ofGluedBinaryPathVertex m n (toGluedBinaryPathVertex m n v) = v := by
  apply Subtype.ext
  by_cases hv : v.1.length ≤ m
  · simp only [toGluedBinaryPathVertex, hv, ↓reduceDIte, ofGluedBinaryPathVertex]
    exact pbtToList_pbtOfList m v.1 hv _
  · have hmv : m < v.1.length := Nat.lt_of_not_ge hv
    simp only [toGluedBinaryPathVertex, hv, ↓reduceDIte, ofGluedBinaryPathVertex]
    rw [pbtToList_pbtOfList]
    have hlen : v.1.length - (m + 1) + 1 = v.1.length - m := by omega
    rw [hlen]
    exact (tree2m1nVertex_eq_take_append_replicate hmv.le).symm

private lemma toGlued_ofGlued (m n : ℕ) (x : GluedBinaryPathVertex m n) :
    toGluedBinaryPathVertex m n (ofGluedBinaryPathVertex m n x) = x := by
  rcases x with u | ⟨ℓ, i⟩
  · have hlen : (ofGluedBinaryPathVertex m n (.inl u)).1.length ≤ m := by
      simp only [ofGluedBinaryPathVertex, pbtToList_length]; exact u.depth_le
    simp only [toGluedBinaryPathVertex, hlen, ↓reduceDIte]
    apply congrArg Sum.inl
    exact pbtOfList_pbtToList u _ _
  · have hlen0 : (pbtToList ℓ.1).length = m := (pbtToList_length ℓ.1).trans ℓ.2
    have hlt : ¬ (ofGluedBinaryPathVertex m n (.inr (ℓ, i))).1.length ≤ m := by
      simp only [ofGluedBinaryPathVertex, List.length_append, hlen0, List.length_replicate]; omega
    simp only [toGluedBinaryPathVertex, hlt, ↓reduceDIte]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Subtype.ext
      dsimp only [ofGluedBinaryPathVertex]
      have htake : (pbtToList ℓ.1 ++ List.replicate (i.val + 1) 0).take m = pbtToList ℓ.1 := by
        rw [List.take_append_of_le_length hlen0.ge, List.take_of_length_le hlen0.le]
      simp_rw [htake]
      exact pbtOfList_pbtToList ℓ.1 _ _
    · apply Fin.ext
      dsimp only [ofGluedBinaryPathVertex]
      rw [List.length_append, hlen0, List.length_replicate]
      omega

private lemma ofGlued_adj_inl_inr (m n : ℕ) (u : SimpleGraph.PerfectBinaryTreeVertex m)
    (ℓ : {w : SimpleGraph.PerfectBinaryTreeVertex m // w.depth = m}) (i : Fin n) :
    (sphericallySymmetricTree2m1n m n).Adj
        (ofGluedBinaryPathVertex m n (.inl u)) (ofGluedBinaryPathVertex m n (.inr (ℓ, i))) ↔
      u = ℓ.1 ∧ i.val = 0 := by
  rw [tree2m1n_adj_iff_snoc_val]
  have hlℓ : (pbtToList ℓ.1).length = m := (pbtToList_length ℓ.1).trans ℓ.2
  have hlu : (pbtToList u).length ≤ m := by rw [pbtToList_length]; exact u.depth_le
  constructor
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    · dsimp only [ofGluedBinaryPathVertex] at h
      have hlen := congrArg List.length h
      rw [List.length_append, List.length_append, hlℓ, List.length_replicate,
        List.length_singleton] at hlen
      have hi0 : i.val = 0 := by omega
      have htake := congrArg (List.take m) h
      rw [List.take_append_of_le_length hlℓ.ge, List.take_of_length_le hlℓ.le,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at htake
      have hueq : u = ℓ.1 := by
        rw [← pbtOfList_pbtToList u hlu (pbtToList_lt_two u),
          ← pbtOfList_pbtToList ℓ.1 hlℓ.le (pbtToList_lt_two ℓ.1)]
        simp_rw [htake]
      exact ⟨hueq, hi0⟩
    · dsimp only [ofGluedBinaryPathVertex] at h
      have hlen := congrArg List.length h
      rw [List.length_append, List.length_append, hlℓ, List.length_replicate,
        List.length_singleton] at hlen
      omega
  · rintro ⟨rfl, hi0⟩
    refine Or.inl ⟨0, ?_⟩
    dsimp only [ofGluedBinaryPathVertex]
    rw [hi0]
    rfl

private lemma ofGlued_adj_iff (m n : ℕ) (x y : GluedBinaryPathVertex m n) :
    (sphericallySymmetricTree2m1n m n).Adj
        (ofGluedBinaryPathVertex m n x) (ofGluedBinaryPathVertex m n y) ↔
      (gluedBinaryPathTree m n).Adj x y := by
  rcases x with u | ⟨ℓ₁, i₁⟩ <;> rcases y with v | ⟨ℓ₂, i₂⟩
  · rw [tree2m1n_adj_iff_snoc_val, gluedBinaryPathTree_adj_inl_inl,
      perfectBinaryTree_adj_iff_pbtToList]
    rfl
  · rw [gluedBinaryPathTree_adj_inl_inr]
    exact ofGlued_adj_inl_inr m n u ℓ₂ i₂
  · rw [SimpleGraph.adj_comm, gluedBinaryPathTree_adj_inr_inl]
    exact ofGlued_adj_inl_inr m n v ℓ₁ i₁
  · rw [tree2m1n_adj_iff_snoc_val, gluedBinaryPathTree_adj_inr_inr, SimpleGraph.pathGraph_adj]
    have hl1 : (pbtToList ℓ₁.1).length = m := (pbtToList_length ℓ₁.1).trans ℓ₁.2
    have hl2 : (pbtToList ℓ₂.1).length = m := (pbtToList_length ℓ₂.1).trans ℓ₂.2
    have htake_eq : ∀ (a b : {w : SimpleGraph.PerfectBinaryTreeVertex m // w.depth = m})
        (ia ib : Fin n) (k : ℕ),
        pbtToList b.1 ++ List.replicate (ib.val + 1) 0 =
          pbtToList a.1 ++ List.replicate (ia.val + 1) 0 ++ [k] →
        a = b ∧ ia.val + 1 = ib.val := by
      intro a b ia ib k h
      have hla : (pbtToList a.1).length = m := (pbtToList_length a.1).trans a.2
      have hlb : (pbtToList b.1).length = m := (pbtToList_length b.1).trans b.2
      have hlen := congrArg List.length h
      rw [List.length_append, List.length_append, List.length_append, hla, hlb,
        List.length_replicate, List.length_replicate, List.length_singleton] at hlen
      have htake := congrArg (List.take m) h
      rw [List.append_assoc, List.take_append_of_le_length hlb.ge, List.take_of_length_le hlb.le,
        List.take_append_of_le_length hla.ge, List.take_of_length_le hla.le] at htake
      refine ⟨Subtype.ext ?_, by omega⟩
      rw [← pbtOfList_pbtToList a.1 hla.le (pbtToList_lt_two a.1),
        ← pbtOfList_pbtToList b.1 hlb.le (pbtToList_lt_two b.1)]
      simp_rw [htake]
    constructor
    · rintro (⟨k, h⟩ | ⟨k, h⟩)
      · obtain ⟨hℓ, hi⟩ := htake_eq ℓ₁ ℓ₂ i₁ i₂ k h
        exact ⟨hℓ, Or.inl hi⟩
      · obtain ⟨hℓ, hi⟩ := htake_eq ℓ₂ ℓ₁ i₂ i₁ k h
        exact ⟨hℓ.symm, Or.inr hi⟩
    · rintro ⟨rfl, hi | hi⟩
      · refine Or.inl ⟨0, ?_⟩
        dsimp only [ofGluedBinaryPathVertex]
        rw [← hi, List.append_assoc, List.replicate_succ']
      · refine Or.inr ⟨0, ?_⟩
        dsimp only [ofGluedBinaryPathVertex]
        rw [← hi, List.append_assoc, List.replicate_succ']

/-- Graph isomorphism between `sphericallySymmetricTree2m1n m n` and the Definition-1 glued
graph `gluedBinaryPathTree m n`. -/
def sphericallySymmetricTree2m1n_iso_gluedBinaryPathTree (m n : ℕ) :
    sphericallySymmetricTree2m1n m n ≃g gluedBinaryPathTree m n where
  toFun := toGluedBinaryPathVertex m n
  invFun := ofGluedBinaryPathVertex m n
  left_inv := ofGlued_toGlued m n
  right_inv := toGlued_ofGlued m n
  map_rel_iff' {u v} := by
    have h := (ofGlued_adj_iff m n
      (toGluedBinaryPathVertex m n u) (toGluedBinaryPathVertex m n v)).symm
    rwa [ofGlued_toGlued, ofGlued_toGlued] at h

/-- A height-`m` perfect binary tree has exactly `2 ^ m` leaves (vertices of depth `m`). -/
theorem card_perfectBinaryTreeLeaf (m : ℕ) :
    Fintype.card {u : SimpleGraph.PerfectBinaryTreeVertex m // u.depth = m} = 2 ^ m := by
  induction m with
  | zero =>
    let e : {u : SimpleGraph.PerfectBinaryTreeVertex 0 // u.depth = 0} ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨.root, rfl⟩,
        left_inv := fun ⟨u, _⟩ ↦ by cases u; rfl, right_inv := fun u ↦ by cases u; rfl }
    rw [Fintype.card_congr e, Fintype.card_unique, pow_zero]
  | succ m ih =>
    let e : {u : SimpleGraph.PerfectBinaryTreeVertex (m + 1) // u.depth = m + 1} ≃
        {u : SimpleGraph.PerfectBinaryTreeVertex m // u.depth = m} ⊕
          {u : SimpleGraph.PerfectBinaryTreeVertex m // u.depth = m} :=
      { toFun
          | ⟨.root, h⟩ => False.elim (by simp at h)
          | ⟨.left u, h⟩ => .inl ⟨u, by simpa using h⟩
          | ⟨.right u, h⟩ => .inr ⟨u, by simpa using h⟩
        invFun
          | .inl ⟨u, hu⟩ => ⟨.left u, by simpa using hu⟩
          | .inr ⟨u, hu⟩ => ⟨.right u, by simpa using hu⟩
        left_inv
          | ⟨.root, h⟩ => False.elim (by simp at h)
          | ⟨.left _, _⟩ => rfl
          | ⟨.right _, _⟩ => rfl
        right_inv | .inl ⟨_, _⟩ | .inr ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, pow_succ]
    omega

/-- Total vertex count of `T(2^m 1^n)` is `(2 ^ (m + 1) - 1) + 2 ^ m * n`. -/
theorem card_tree2m1nVertex (m n : ℕ) :
    Fintype.card (Tree2m1nVertex m n) = (2 ^ (m + 1) - 1) + 2 ^ m * n := by
  rw [Fintype.card_congr (sphericallySymmetricTree2m1n_iso_gluedBinaryPathTree m n).toEquiv,
    Fintype.card_sum, Fintype.card_prod, SimpleGraph.card_perfectBinaryTreeVertex,
    card_perfectBinaryTreeLeaf, Fintype.card_fin]

/-- Concrete witness for Figure 1: `T(2^5 1^3)` has root degree `2`, `32`
binary core leaves at level `5`, `32` nodes at each pending-path level `6, 7, 8`, and `159`
total vertices (`63 + 32 * 3`). -/
theorem sphericallySymmetricTree2m1n_fig1_witness :
    (sphericallySymmetricTree2m1n 5 3).degree
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq 5 3)) = 2 ∧
      ((isTree_sphericallySymmetricTree2m1n 5 3).levelFinset
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq 5 3)) 5).card = 32 ∧
      ((isTree_sphericallySymmetricTree2m1n 5 3).levelFinset
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq 5 3)) 6).card = 32 ∧
      ((isTree_sphericallySymmetricTree2m1n 5 3).levelFinset
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq 5 3)) 7).card = 32 ∧
      ((isTree_sphericallySymmetricTree2m1n 5 3).levelFinset
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq 5 3)) 8).card = 32 ∧
      Fintype.card (Tree2m1nVertex 5 3) = 159 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degree_sphericallySymmetricTree2m1n_root, treeBranchingSeq_of_lt_left (by omega)]
  · rw [card_levelFinset_sphericallySymmetricTree2m1n]; decide
  · rw [card_levelFinset_sphericallySymmetricTree2m1n]; decide
  · rw [card_levelFinset_sphericallySymmetricTree2m1n]; decide
  · rw [card_levelFinset_sphericallySymmetricTree2m1n]; decide
  · rw [card_tree2m1nVertex]; decide

/-! ### 3. Initial Conditions and Recurrence `\label{eq:Aro}` -/

private lemma tree2m1nVertex_zero_eq_replicate {n : ℕ} (v : Tree2m1nVertex 0 n) :
    v.1 = List.replicate v.1.length 0 := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hvi := v.2 i hi
  have hlt : i < n := lt_of_lt_of_le hi (by simpa using v.length_le)
  rw [treeBranchingSeq_zero_left] at hvi
  simp only [hlt, ↓reduceIte] at hvi
  rw [List.getElem_replicate]
  omega

/-- Graph isomorphism `T(2^0 1^n) ≃g P_{n+1}`. -/
def sphericallySymmetricTree2m1n_zero_iso (n : ℕ) :
    sphericallySymmetricTree2m1n 0 n ≃g SimpleGraph.pathGraph (n + 1) where
  toFun v := ⟨v.1.length, Nat.lt_succ_of_le (by simpa using v.length_le)⟩
  invFun i := ⟨List.replicate i.val 0, fun j hj ↦ by
    rw [List.length_replicate] at hj
    rw [List.getElem_replicate, treeBranchingSeq_zero_left,
      ite_eq_left_iff.mpr (fun h ↦ absurd (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)) h)]
    omega⟩
  left_inv v := Subtype.ext (by
    dsimp only; exact (tree2m1nVertex_zero_eq_replicate v).symm)
  right_inv i := Fin.ext (by simp)
  map_rel_iff' {u v} := by
    rw [SimpleGraph.pathGraph_adj, tree2m1n_adj_iff_snoc_val]
    have hu := tree2m1nVertex_zero_eq_replicate u
    have hv := tree2m1nVertex_zero_eq_replicate v
    constructor
    · rintro (h | h)
      · have hlen : u.1.length + 1 = v.1.length := h
        refine Or.inl ⟨0, ?_⟩
        calc v.1 = List.replicate v.1.length 0 := hv
          _ = List.replicate (u.1.length + 1) 0 := by rw [hlen]
          _ = List.replicate u.1.length 0 ++ [0] := List.replicate_succ'
          _ = u.1 ++ [0] := by rw [← hu]
      · have hlen : v.1.length + 1 = u.1.length := h
        refine Or.inr ⟨0, ?_⟩
        calc u.1 = List.replicate u.1.length 0 := hu
          _ = List.replicate (v.1.length + 1) 0 := by rw [hlen]
          _ = List.replicate v.1.length 0 ++ [0] := List.replicate_succ'
          _ = v.1 ++ [0] := by rw [← hv]
    · rintro (⟨k, h⟩ | ⟨k, h⟩)
      · have hv' := congrArg List.length h
        rw [List.length_append, List.length_singleton] at hv'
        exact Or.inl hv'.symm
      · have hu' := congrArg List.length h
        rw [List.length_append, List.length_singleton] at hu'
        exact Or.inr hu'.symm

private lemma tree2m1nVertex_one_cases {n : ℕ} (v : Tree2m1nVertex 1 n) :
    v.1 = [] ∨
      (∃ d ≤ n, v.1 = 0 :: List.replicate d 0) ∨
      (∃ d ≤ n, v.1 = 1 :: List.replicate d 0) := by
  rcases h : v.1 with _ | ⟨b, tl⟩
  · exact Or.inl rfl
  · have hb : b < 2 := by
      have h0 := v.2 0 (by simp [h])
      rw [treeBranchingSeq_of_lt_left (by omega)] at h0
      simpa [h] using h0
    have htl_len : tl.length ≤ n := by
      have := v.length_le; simp only [h, List.length_cons] at this; omega
    have htl : tl = List.replicate tl.length 0 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hvi := v.2 (i + 1) (by simp [h, hi])
      rw [treeBranchingSeq_of_ge_of_lt (by omega) (by omega)] at hvi
      have hget : v.1[i + 1]'(by simp [h, hi]) = tl[i] := by simp [h]
      rw [hget] at hvi
      rw [List.getElem_replicate]
      omega
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact Or.inr (Or.inl ⟨tl.length, htl_len, htl ▸ rfl⟩)
    · exact Or.inr (Or.inr ⟨tl.length, htl_len, htl ▸ rfl⟩)

private def toPathOne (n : ℕ) (v : Tree2m1nVertex 1 n) : Fin (2 * n + 3) :=
  match hv : v.1 with
  | [] => ⟨n + 1, by omega⟩
  | 0 :: tl => ⟨n - tl.length, by omega⟩
  | _ :: tl => ⟨n + 2 + tl.length, by
      have := v.length_le; rw [hv, List.length_cons] at this; omega⟩

private lemma toPathOne_nil {n : ℕ} {v : Tree2m1nVertex 1 n} (h : v.1 = []) :
    (toPathOne n v).val = n + 1 := by
  unfold toPathOne; split <;> simp_all

private lemma toPathOne_zero_cons {n : ℕ} {v : Tree2m1nVertex 1 n} {tl : List ℕ}
    (h : v.1 = 0 :: tl) : (toPathOne n v).val = n - tl.length := by
  unfold toPathOne; split <;> simp_all

private lemma toPathOne_succ_cons {n : ℕ} {v : Tree2m1nVertex 1 n} {b : ℕ} {tl : List ℕ}
    (h : v.1 = (b + 1) :: tl) : (toPathOne n v).val = n + 2 + tl.length := by
  unfold toPathOne; split <;> simp_all

private def ofPathOne (n : ℕ) (i : Fin (2 * n + 3)) : Tree2m1nVertex 1 n :=
  if hi1 : i.val ≤ n then
    ⟨0 :: List.replicate (n - i.val) 0, fun j hj ↦ by
      rcases j with _ | j
      · rw [treeBranchingSeq_of_lt_left (by omega)]; simp
      · rw [List.getElem_cons_succ, List.getElem_replicate]
        simp only [List.length_cons, List.length_replicate] at hj
        rw [treeBranchingSeq_of_ge_of_lt (by omega) (by omega)]; omega⟩
  else if hi2 : i.val = n + 1 then
    SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq 1 n)
  else
    ⟨1 :: List.replicate (i.val - (n + 2)) 0, fun j hj ↦ by
      rcases j with _ | j
      · rw [treeBranchingSeq_of_lt_left (by omega)]; simp
      · rw [List.getElem_cons_succ, List.getElem_replicate]
        simp only [List.length_cons, List.length_replicate] at hj
        have hij : i.val < 2 * n + 3 := i.isLt
        rw [treeBranchingSeq_of_ge_of_lt (by omega) (by omega)]; omega⟩

private lemma ofPathOne_le {n : ℕ} {i : Fin (2 * n + 3)} (hi : i.val ≤ n) :
    (ofPathOne n i).1 = 0 :: List.replicate (n - i.val) 0 := by
  simp [ofPathOne, hi]

private lemma ofPathOne_mid {n : ℕ} {i : Fin (2 * n + 3)} (hi : i.val = n + 1) :
    (ofPathOne n i).1 = [] := by
  simp [ofPathOne, hi]

private lemma ofPathOne_gt {n : ℕ} {i : Fin (2 * n + 3)} (hi : n + 2 ≤ i.val) :
    (ofPathOne n i).1 = 1 :: List.replicate (i.val - (n + 2)) 0 := by
  have h1 : ¬ i.val ≤ n := by omega
  have h2 : i.val ≠ n + 1 := by omega
  simp [ofPathOne, h1, h2]

private lemma toPathOne_ofPathOne (n : ℕ) (i : Fin (2 * n + 3)) :
    toPathOne n (ofPathOne n i) = i := by
  apply Fin.ext
  by_cases hi1 : i.val ≤ n
  · rw [toPathOne_zero_cons (ofPathOne_le hi1), List.length_replicate]; omega
  · by_cases hi2 : i.val = n + 1
    · rw [toPathOne_nil (ofPathOne_mid hi2), hi2]
    · have hi3 : n + 2 ≤ i.val := by omega
      rw [toPathOne_succ_cons (ofPathOne_gt hi3), List.length_replicate]; omega

private lemma ofPathOne_toPathOne (n : ℕ) (v : Tree2m1nVertex 1 n) :
    ofPathOne n (toPathOne n v) = v := by
  apply Subtype.ext
  rcases tree2m1nVertex_one_cases v with hv | ⟨d, hd, hv⟩ | ⟨d, hd, hv⟩
  · rw [ofPathOne_mid (toPathOne_nil hv), hv]
  · have hval : (toPathOne n v).val = n - d := by
      rw [toPathOne_zero_cons hv, List.length_replicate]
    rw [ofPathOne_le (by omega), hval, hv, show n - (n - d) = d by omega]
  · have hval : (toPathOne n v).val = n + 2 + d := by
      rw [toPathOne_succ_cons hv, List.length_replicate]
    rw [ofPathOne_gt (by omega), hval, hv, show n + 2 + d - (n + 2) = d by omega]

private lemma toPathOne_snoc_step (n : ℕ) {u v : Tree2m1nVertex 1 n} {k : ℕ}
    (h : v.1 = u.1 ++ [k]) :
    (toPathOne n u).val + 1 = (toPathOne n v).val ∨
      (toPathOne n v).val + 1 = (toPathOne n u).val := by
  rcases tree2m1nVertex_one_cases u with hu | ⟨d, hd, hu⟩ | ⟨d, hd, hu⟩
  · have hk2 : k < 2 := by
      have := v.2 0 (by simp [h, hu]); rw [treeBranchingSeq_of_lt_left (by omega)] at this
      simpa [h, hu] using this
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have hv0 : v.1 = 0 :: [] := by simpa [hu] using h
      have hu' := toPathOne_nil hu
      have hv' := toPathOne_zero_cons hv0
      simp only [List.length_nil, Nat.sub_zero] at hv'
      omega
    · have hv1 : v.1 = 1 :: [] := by simpa [hu] using h
      have hu' := toPathOne_nil hu
      have hv' := toPathOne_succ_cons (b := 0) hv1
      simp only [List.length_nil, Nat.add_zero] at hv'
      omega
  · have hk0 : k = 0 := by
      have hv_len : v.1.length ≤ 1 + n := v.length_le
      have hvi := v.2 (d + 1) (by simp [h, hu])
      rw [treeBranchingSeq_of_ge_of_lt (by omega) (by simp [h, hu] at hv_len; omega)] at hvi
      simpa [h, hu] using hvi
    have hv0 : v.1 = 0 :: List.replicate (d + 1) 0 := by
      rw [h, hu, hk0, List.cons_append, List.replicate_succ']
    have hd1 : d + 1 ≤ n := by
      have := v.length_le; rw [hv0, List.length_cons, List.length_replicate] at this; omega
    have hu' := toPathOne_zero_cons hu
    have hv' := toPathOne_zero_cons hv0
    simp only [List.length_replicate] at hu' hv'
    omega
  · have hk0 : k = 0 := by
      have hv_len : v.1.length ≤ 1 + n := v.length_le
      have hvi := v.2 (d + 1) (by simp [h, hu])
      rw [treeBranchingSeq_of_ge_of_lt (by omega) (by simp [h, hu] at hv_len; omega)] at hvi
      simpa [h, hu] using hvi
    have hv1 : v.1 = 1 :: List.replicate (d + 1) 0 := by
      rw [h, hu, hk0, List.cons_append, List.replicate_succ']
    have hu' := toPathOne_succ_cons (b := 0) hu
    have hv' := toPathOne_succ_cons (b := 0) hv1
    simp only [List.length_replicate] at hu' hv'
    omega

private lemma ofPathOne_step_adj (n : ℕ) {i j : Fin (2 * n + 3)} (hij : i.val + 1 = j.val) :
    (sphericallySymmetricTree2m1n 1 n).Adj (ofPathOne n i) (ofPathOne n j) := by
  rw [tree2m1n_adj_iff_snoc_val]
  by_cases hi1 : i.val < n
  · refine Or.inr ⟨0, ?_⟩
    rw [ofPathOne_le hi1.le, ofPathOne_le (by omega),
      show n - i.val = n - j.val + 1 by omega, List.replicate_succ', List.cons_append]
  · by_cases hi_eq : i.val = n
    · refine Or.inr ⟨0, ?_⟩
      rw [ofPathOne_le hi_eq.le, ofPathOne_mid (by omega),
        show n - i.val = 0 by omega, List.replicate_zero, List.nil_append]
    · by_cases hi2 : i.val = n + 1
      · refine Or.inl ⟨1, ?_⟩
        rw [ofPathOne_mid hi2, ofPathOne_gt (by omega),
          show j.val - (n + 2) = 0 by omega, List.replicate_zero, List.nil_append]
      · refine Or.inl ⟨0, ?_⟩
        rw [ofPathOne_gt (by omega), ofPathOne_gt (by omega),
          show j.val - (n + 2) = i.val - (n + 2) + 1 by omega,
          List.replicate_succ', List.cons_append]

/-- Graph isomorphism `T(2^1 1^n) ≃g P_{2n+3}`. -/
def sphericallySymmetricTree2m1n_one_iso (n : ℕ) :
    sphericallySymmetricTree2m1n 1 n ≃g SimpleGraph.pathGraph (2 * n + 3) where
  toFun := toPathOne n
  invFun := ofPathOne n
  left_inv := ofPathOne_toPathOne n
  right_inv := toPathOne_ofPathOne n
  map_rel_iff' {u v} := by
    rw [SimpleGraph.pathGraph_adj]
    constructor
    · intro h
      have hu := ofPathOne_toPathOne n u
      have hv := ofPathOne_toPathOne n v
      rw [← hu, ← hv]
      cases h with
      | inl hlt => exact ofPathOne_step_adj n hlt
      | inr hgt => exact (ofPathOne_step_adj n hgt).symm
    · rw [tree2m1n_adj_iff_snoc_val]
      intro hadj
      rcases hadj with ⟨k, h⟩ | ⟨k, h⟩
      · exact toPathOne_snoc_step n h
      · exact (toPathOne_snoc_step n h).symm

/-- `t_{0, n} = I_ℕ(P_{n + 1}; x)`. -/
@[simp]
theorem treeIndepPoly_zero (n : ℕ) :
    treeIndepPoly 0 n = (SimpleGraph.pathGraph (n + 1)).natIndependencePolynomial := by
  rw [treeIndepPoly_def]
  exact (sphericallySymmetricTree2m1n_zero_iso n).natIndependencePolynomial_eq

/-- `t_{1, n} = I_ℕ(P_{2n + 3}; x)`. -/
@[simp]
theorem treeIndepPoly_one (n : ℕ) :
    treeIndepPoly 1 n = (SimpleGraph.pathGraph (2 * n + 3)).natIndependencePolynomial := by
  rw [treeIndepPoly_def]
  exact (sphericallySymmetricTree2m1n_one_iso n).natIndependencePolynomial_eq

private def tailOfNeRoot {m n : ℕ} (x : {v : Tree2m1nVertex (m + 1) n //
    v ≠ SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 1) n)}) :
    Tree2m1nVertex m n :=
  ⟨x.1.1.tail, fun i hi ↦ by
    have hx_ne : x.1.1 ≠ [] := fun h ↦ x.2 (Subtype.ext h)
    have hlen_tail : x.1.1.length = x.1.1.tail.length + 1 := by
      rcases hx_eq : x.1.1 with _ | ⟨_, _⟩
      · exact (hx_ne hx_eq).elim
      · simp
    have hi' : i + 1 < x.1.1.length := by omega
    have hlt := x.1.2 (i + 1) hi'
    rw [treeBranchingSeq_succ_left_succ] at hlt
    simpa [List.getElem_tail] using hlt⟩

private def consChild (m n k : ℕ) (hk : k < 2) (u : Tree2m1nVertex m n) :
    {v : Tree2m1nVertex (m + 1) n //
      v ≠ SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 1) n)} :=
  ⟨⟨k :: u.1, fun i hi ↦ by
    rcases i with _ | i
    · rw [treeBranchingSeq_of_lt_left (Nat.zero_lt_succ m)]; exact hk
    · rw [List.getElem_cons_succ, treeBranchingSeq_succ_left_succ]
      exact u.2 i (by simpa using hi)⟩,
   fun h ↦ by have hval := congrArg Subtype.val h; simp at hval⟩

private def deleteRootToSum (m n : ℕ) (x : {v : Tree2m1nVertex (m + 1) n //
    v ≠ SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 1) n)}) :
    Tree2m1nVertex m n ⊕ Tree2m1nVertex m n :=
  have hx_ne : x.1.1 ≠ [] := fun h ↦ x.2 (Subtype.ext h)
  if x.1.1.head hx_ne = 0 then .inl (tailOfNeRoot x) else .inr (tailOfNeRoot x)

private lemma deleteRootToSum_zero {m n : ℕ} {tl : List ℕ}
    {x : {v : Tree2m1nVertex (m + 1) n //
      v ≠ SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 1) n)}}
    (hx : x.1.1 = 0 :: tl) : deleteRootToSum m n x = .inl (tailOfNeRoot x) := by
  simp [deleteRootToSum, hx]

private lemma deleteRootToSum_one {m n : ℕ} {tl : List ℕ}
    {x : {v : Tree2m1nVertex (m + 1) n //
      v ≠ SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 1) n)}}
    (hx : x.1.1 = 1 :: tl) : deleteRootToSum m n x = .inr (tailOfNeRoot x) := by
  simp [deleteRootToSum, hx]

/-- Deleting the root of `T(2^{m+1} 1^n)` yields the disjoint union of two copies of
`T(2^m 1^n)`. -/
def sphericallySymmetricTree2m1n_deleteRoot_iso (m n : ℕ) :
    (sphericallySymmetricTree2m1n (m + 1) n).deleteVertex
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 1) n)) ≃g
      sphericallySymmetricTree2m1n m n ⊕g sphericallySymmetricTree2m1n m n where
  toFun := deleteRootToSum m n
  invFun
    | .inl u => consChild m n 0 (by omega) u
    | .inr u => consChild m n 1 (by omega) u
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    rcases hx : x.1.1 with _ | ⟨a, tl⟩
    · exact absurd (Subtype.ext hx) x.2
    · have ha : a < 2 := by
        have := x.1.2 0 (by simp [hx])
        rw [treeBranchingSeq_of_lt_left (Nat.zero_lt_succ m)] at this
        simpa [hx] using this
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · rw [deleteRootToSum_zero hx]; simp [tailOfNeRoot, consChild, hx]
      · rw [deleteRootToSum_one hx]; simp [tailOfNeRoot, consChild, hx]
  right_inv
    | .inl u => by simp [deleteRootToSum, consChild, tailOfNeRoot]
    | .inr u => by simp [deleteRootToSum, consChild, tailOfNeRoot]
  map_rel_iff' {x y} := by
    rw [SimpleGraph.deleteVertex_adj, tree2m1n_adj_iff_snoc_val]
    change (sphericallySymmetricTree2m1n m n ⊕g sphericallySymmetricTree2m1n m n).Adj
        (deleteRootToSum m n x) (deleteRootToSum m n y) ↔
      (∃ k, y.1.1 = x.1.1 ++ [k]) ∨ (∃ k, x.1.1 = y.1.1 ++ [k])
    rcases hx : x.1.1 with _ | ⟨a, tlx⟩
    · exact absurd (Subtype.ext hx) x.2
    · rcases hy : y.1.1 with _ | ⟨b, tly⟩
      · exact absurd (Subtype.ext hy) y.2
      · have ha : a < 2 := by
          have := x.1.2 0 (by simp [hx])
          rw [treeBranchingSeq_of_lt_left (Nat.zero_lt_succ m)] at this
          simpa [hx] using this
        have hb : b < 2 := by
          have := y.1.2 0 (by simp [hy])
          rw [treeBranchingSeq_of_lt_left (Nat.zero_lt_succ m)] at this
          simpa [hy] using this
        have htx : (tailOfNeRoot x).1 = tlx := by simp [tailOfNeRoot, hx]
        have hty : (tailOfNeRoot y).1 = tly := by simp [tailOfNeRoot, hy]
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · rw [deleteRootToSum_zero hx, deleteRootToSum_zero hy, SimpleGraph.sum_adj_inl,
            tree2m1n_adj_iff_snoc_val, htx, hty]
          simp [List.cons.injEq]
        · rw [deleteRootToSum_zero hx, deleteRootToSum_one hy]
          simp [SimpleGraph.sum_adj]
        · rw [deleteRootToSum_one hx, deleteRootToSum_zero hy]
          simp [SimpleGraph.sum_adj]
        · rw [deleteRootToSum_one hx, deleteRootToSum_one hy, SimpleGraph.sum_adj_inr,
            tree2m1n_adj_iff_snoc_val, htx, hty]
          simp [List.cons.injEq]

private lemma notMem_closedNeighborSet_root_iff {m n : ℕ} (v : Tree2m1nVertex (m + 2) n) :
    v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n)) ↔
      2 ≤ v.1.length := by
  rw [SimpleGraph.mem_closedNeighborSet, tree2m1n_adj_iff_snoc_val]
  constructor
  · intro hv
    by_contra hlt
    apply hv
    rcases Nat.eq_zero_or_pos v.1.length with hz | hp
    · exact Or.inl (Subtype.ext (List.eq_nil_of_length_eq_zero hz))
    · have hlen1 : v.1.length = 1 := by omega
      refine Or.inr (Or.inl ⟨v.1[0]'(by omega), ?_⟩)
      rw [SimpleGraph.SphericallySymmetricVertex.root_val, List.nil_append]
      exact List.ext_getElem (by simp [hlen1]) fun i hi _ ↦ by
        have : i = 0 := by omega
        subst this; rfl
  · intro hv hmem
    rcases hmem with rfl | ⟨k, h⟩ | ⟨k, h⟩
    · simp at hv
    · have hlen := congrArg List.length h
      simp at hlen
      omega
    · have hlen := congrArg List.length h
      simp at hlen

private def dropTwoClosed {m n : ℕ} (x : {v : Tree2m1nVertex (m + 2) n //
    v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
      (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n))}) :
    Tree2m1nVertex m n :=
  ⟨x.1.1.drop 2, fun i hi ↦ by
    have hi' : i + 2 < x.1.1.length := by simp only [List.length_drop] at hi; omega
    have hlt := x.1.2 (i + 2) hi'
    rw [treeBranchingSeq_succ_left_succ, treeBranchingSeq_succ_left_succ] at hlt
    simpa [List.getElem_drop, add_comm] using hlt⟩

private def consTwoClosed (m n b₀ b₁ : ℕ) (hb₀ : b₀ < 2) (hb₁ : b₁ < 2) (u : Tree2m1nVertex m n) :
    {v : Tree2m1nVertex (m + 2) n //
      v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n))} :=
  ⟨⟨b₀ :: b₁ :: u.1, fun i hi ↦ by
    rcases i with _ | _ | i
    · rw [treeBranchingSeq_of_lt_left (by omega)]; exact hb₀
    · rw [treeBranchingSeq_of_lt_left (by omega)]; exact hb₁
    · rw [List.getElem_cons_succ, List.getElem_cons_succ,
        treeBranchingSeq_succ_left_succ, treeBranchingSeq_succ_left_succ]
      exact u.2 i (by simpa using hi)⟩,
   (notMem_closedNeighborSet_root_iff _).mpr (by simp)⟩

private def deleteClosedToSum4 (m n : ℕ) (x : {v : Tree2m1nVertex (m + 2) n //
    v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
      (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n))}) :
    (Tree2m1nVertex m n ⊕ Tree2m1nVertex m n) ⊕
      (Tree2m1nVertex m n ⊕ Tree2m1nVertex m n) :=
  have h2 : 2 ≤ x.1.1.length := (notMem_closedNeighborSet_root_iff x.1).mp x.2
  if x.1.1[0] = 0 then
    if x.1.1[1] = 0 then .inl (.inl (dropTwoClosed x)) else .inl (.inr (dropTwoClosed x))
  else
    if x.1.1[1] = 0 then .inr (.inl (dropTwoClosed x)) else .inr (.inr (dropTwoClosed x))

private lemma deleteClosedToSum4_00 {m n : ℕ} {tl : List ℕ}
    {x : {v : Tree2m1nVertex (m + 2) n //
      v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n))}}
    (hx : x.1.1 = 0 :: 0 :: tl) : deleteClosedToSum4 m n x = .inl (.inl (dropTwoClosed x)) := by
  simp [deleteClosedToSum4, hx]

private lemma deleteClosedToSum4_01 {m n : ℕ} {tl : List ℕ}
    {x : {v : Tree2m1nVertex (m + 2) n //
      v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n))}}
    (hx : x.1.1 = 0 :: 1 :: tl) : deleteClosedToSum4 m n x = .inl (.inr (dropTwoClosed x)) := by
  simp [deleteClosedToSum4, hx]

private lemma deleteClosedToSum4_10 {m n : ℕ} {tl : List ℕ}
    {x : {v : Tree2m1nVertex (m + 2) n //
      v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n))}}
    (hx : x.1.1 = 1 :: 0 :: tl) : deleteClosedToSum4 m n x = .inr (.inl (dropTwoClosed x)) := by
  simp [deleteClosedToSum4, hx]

private lemma deleteClosedToSum4_11 {m n : ℕ} {tl : List ℕ}
    {x : {v : Tree2m1nVertex (m + 2) n //
      v ∉ (sphericallySymmetricTree2m1n (m + 2) n).closedNeighborSet
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n))}}
    (hx : x.1.1 = 1 :: 1 :: tl) : deleteClosedToSum4 m n x = .inr (.inr (dropTwoClosed x)) := by
  simp [deleteClosedToSum4, hx]

/-- Deleting the closed neighborhood of the root of `T(2^{m+2} 1^n)` yields four disjoint copies
of `T(2^m 1^n)`. -/
def sphericallySymmetricTree2m1n_deleteClosedRoot_iso (m n : ℕ) :
    (sphericallySymmetricTree2m1n (m + 2) n).deleteClosedNeighborhood
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n)) ≃g
      (sphericallySymmetricTree2m1n m n ⊕g sphericallySymmetricTree2m1n m n) ⊕g
        (sphericallySymmetricTree2m1n m n ⊕g sphericallySymmetricTree2m1n m n) where
  toFun := deleteClosedToSum4 m n
  invFun
    | .inl (.inl u) => consTwoClosed m n 0 0 (by omega) (by omega) u
    | .inl (.inr u) => consTwoClosed m n 0 1 (by omega) (by omega) u
    | .inr (.inl u) => consTwoClosed m n 1 0 (by omega) (by omega) u
    | .inr (.inr u) => consTwoClosed m n 1 1 (by omega) (by omega) u
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    have h2 : 2 ≤ x.1.1.length := (notMem_closedNeighborSet_root_iff x.1).mp x.2
    rcases hx : x.1.1 with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · simp [hx] at h2
    · simp [hx] at h2
    · have ha : a < 2 := by
        have := x.1.2 0 (by omega); rw [treeBranchingSeq_of_lt_left (by omega)] at this
        simpa [hx] using this
      have hb : b < 2 := by
        have := x.1.2 1 (by omega); rw [treeBranchingSeq_of_lt_left (by omega)] at this
        simpa [hx] using this
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · rw [deleteClosedToSum4_00 hx]; simp [dropTwoClosed, consTwoClosed, hx]
      · rw [deleteClosedToSum4_01 hx]; simp [dropTwoClosed, consTwoClosed, hx]
      · rw [deleteClosedToSum4_10 hx]; simp [dropTwoClosed, consTwoClosed, hx]
      · rw [deleteClosedToSum4_11 hx]; simp [dropTwoClosed, consTwoClosed, hx]
  right_inv
    | .inl (.inl u) => by simp [deleteClosedToSum4, dropTwoClosed, consTwoClosed]
    | .inl (.inr u) => by simp [deleteClosedToSum4, dropTwoClosed, consTwoClosed]
    | .inr (.inl u) => by simp [deleteClosedToSum4, dropTwoClosed, consTwoClosed]
    | .inr (.inr u) => by simp [deleteClosedToSum4, dropTwoClosed, consTwoClosed]
  map_rel_iff' {x y} := by
    rw [SimpleGraph.deleteClosedNeighborhood_adj, tree2m1n_adj_iff_snoc_val]
    change ((sphericallySymmetricTree2m1n m n ⊕g sphericallySymmetricTree2m1n m n) ⊕g
        (sphericallySymmetricTree2m1n m n ⊕g sphericallySymmetricTree2m1n m n)).Adj
        (deleteClosedToSum4 m n x) (deleteClosedToSum4 m n y) ↔
      (∃ k, y.1.1 = x.1.1 ++ [k]) ∨ (∃ k, x.1.1 = y.1.1 ++ [k])
    have hx2 : 2 ≤ x.1.1.length := (notMem_closedNeighborSet_root_iff x.1).mp x.2
    have hy2 : 2 ≤ y.1.1.length := (notMem_closedNeighborSet_root_iff y.1).mp y.2
    rcases hx : x.1.1 with _ | ⟨a₁, _ | ⟨b₁, tl₁⟩⟩
    · simp [hx] at hx2
    · simp [hx] at hx2
    · rcases hy : y.1.1 with _ | ⟨a₂, _ | ⟨b₂, tl₂⟩⟩
      · simp [hy] at hy2
      · simp [hy] at hy2
      · have ha1 : a₁ < 2 := by
          have := x.1.2 0 (by omega); rw [treeBranchingSeq_of_lt_left (by omega)] at this
          simpa [hx] using this
        have hb1 : b₁ < 2 := by
          have := x.1.2 1 (by omega); rw [treeBranchingSeq_of_lt_left (by omega)] at this
          simpa [hx] using this
        have ha2 : a₂ < 2 := by
          have := y.1.2 0 (by omega); rw [treeBranchingSeq_of_lt_left (by omega)] at this
          simpa [hy] using this
        have hb2 : b₂ < 2 := by
          have := y.1.2 1 (by omega); rw [treeBranchingSeq_of_lt_left (by omega)] at this
          simpa [hy] using this
        have hdx : (dropTwoClosed x).1 = tl₁ := by simp [dropTwoClosed, hx]
        have hdy : (dropTwoClosed y).1 = tl₂ := by simp [dropTwoClosed, hy]
        rcases (by omega : a₁ = 0 ∨ a₁ = 1) with rfl | rfl <;>
          rcases (by omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl <;>
          rcases (by omega : a₂ = 0 ∨ a₂ = 1) with rfl | rfl <;>
          rcases (by omega : b₂ = 0 ∨ b₂ = 1) with rfl | rfl
        · rw [deleteClosedToSum4_00 hx, deleteClosedToSum4_00 hy, SimpleGraph.sum_adj_inl,
            SimpleGraph.sum_adj_inl, tree2m1n_adj_iff_snoc_val, hdx, hdy]
          simp [List.cons.injEq]
        · rw [deleteClosedToSum4_00 hx, deleteClosedToSum4_01 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_00 hx, deleteClosedToSum4_10 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_00 hx, deleteClosedToSum4_11 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_01 hx, deleteClosedToSum4_00 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_01 hx, deleteClosedToSum4_01 hy, SimpleGraph.sum_adj_inl,
            SimpleGraph.sum_adj_inr, tree2m1n_adj_iff_snoc_val, hdx, hdy]
          simp [List.cons.injEq]
        · rw [deleteClosedToSum4_01 hx, deleteClosedToSum4_10 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_01 hx, deleteClosedToSum4_11 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_10 hx, deleteClosedToSum4_00 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_10 hx, deleteClosedToSum4_01 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_10 hx, deleteClosedToSum4_10 hy, SimpleGraph.sum_adj_inr,
            SimpleGraph.sum_adj_inl, tree2m1n_adj_iff_snoc_val, hdx, hdy]
          simp [List.cons.injEq]
        · rw [deleteClosedToSum4_10 hx, deleteClosedToSum4_11 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_11 hx, deleteClosedToSum4_00 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_11 hx, deleteClosedToSum4_01 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_11 hx, deleteClosedToSum4_10 hy]; simp [SimpleGraph.sum_adj]
        · rw [deleteClosedToSum4_11 hx, deleteClosedToSum4_11 hy, SimpleGraph.sum_adj_inr,
            SimpleGraph.sum_adj_inr, tree2m1n_adj_iff_snoc_val, hdx, hdy]
          simp [List.cons.injEq]

/-- Nonlinear recurrence `\label{eq:Aro}` for `t_{m,n}`:
`t_{m+2, n} = t_{m+1, n}^2 + x * t_{m, n}^4`. -/
theorem treeIndepPoly_succ_succ (m n : ℕ) :
    treeIndepPoly (m + 2) n =
      treeIndepPoly (m + 1) n ^ 2 + Polynomial.X * treeIndepPoly m n ^ 4 := by
  classical
  rw [treeIndepPoly_def, treeIndepPoly_def, treeIndepPoly_def,
    (sphericallySymmetricTree2m1n (m + 2) n).natIndependencePolynomial_eq_deleteVertex_add
      (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq (m + 2) n)),
    (sphericallySymmetricTree2m1n_deleteRoot_iso (m + 1) n).natIndependencePolynomial_eq,
    (sphericallySymmetricTree2m1n_deleteClosedRoot_iso m n).natIndependencePolynomial_eq,
    SimpleGraph.natIndependencePolynomial_sum, SimpleGraph.natIndependencePolynomial_sum,
    SimpleGraph.natIndependencePolynomial_sum]
  ring

/-- Predecessor form of recurrence `\label{eq:Aro}`: for `m ≥ 2`,
`t_{m, n} = t_{m-1, n}^2 + x * t_{m-2, n}^4`. -/
theorem treeIndepPoly_rec {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    treeIndepPoly m n =
      treeIndepPoly (m - 1) n ^ 2 + Polynomial.X * treeIndepPoly (m - 2) n ^ 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact treeIndepPoly_succ_succ k n

/-- Recurrence `\label{eq:Aro}` for `SimpleGraph.independencePolynomial` in `ℤ[X]`. -/
theorem independencePolynomial_sphericallySymmetricTree2m1n_rec {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (sphericallySymmetricTree2m1n m n).independencePolynomial =
      (sphericallySymmetricTree2m1n (m - 1) n).independencePolynomial ^ 2 +
        Polynomial.X * (sphericallySymmetricTree2m1n (m - 2) n).independencePolynomial ^ 4 := by
  have h := congrArg (Polynomial.map Int.ofNatHom) (treeIndepPoly_rec hm n)
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    map_intCast_treeIndepPoly] using h

/-! ### 4. Degree Formula (Lemma `\label{l:1}`) and Reflected Recurrence -/

private lemma natDegree_odd_step_even {a b d0 d1 : ℕ} (ha : 1 ≤ a)
    (h0 : 6 * d0 = 6 * b + 10 * a + 2 - 6)
    (h1 : 6 * d1 = 6 * (2 * b) + 10 * (2 * a) + 4 - 6) :
    2 * d1 = (4 * d0 + 1) + 1 ∧ 6 * (2 * d1) = 6 * (4 * b) + 10 * (4 * a) + 2 - 6 := by
  omega

private lemma natDegree_odd_step_odd {a b d0 d1 : ℕ} (ha : 1 ≤ a)
    (h0 : 6 * d0 = 6 * b + 10 * a + 4 - 6)
    (h1 : 6 * d1 = 6 * (2 * b) + 10 * (2 * a) + 2 - 6) :
    4 * d0 + 1 = 2 * d1 + 1 ∧ 6 * (4 * d0 + 1) = 6 * (4 * b) + 10 * (4 * a) + 4 - 6 := by
  omega

/-- Exact natural-number degree formula for `t_{m, 2k+1}` (Lemma `\label{l:1}`):
`6 * deg t_{m, 2k+1} = 6 * 2^m * k + 10 * 2^m + (if Even m then 2 else 4) - 6`. -/
theorem natDegree_treeIndepPoly_odd_eq (m k : ℕ) :
    6 * (treeIndepPoly m (2 * k + 1)).natDegree =
      6 * (2 ^ m * k) + 10 * 2 ^ m + (if Even m then 2 else 4) - 6 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | r
    · rw [treeIndepPoly_zero, SimpleGraph.natDegree_natIndependencePolynomial_pathGraph]
      have hdiv : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv]; simp; omega
    · rw [treeIndepPoly_one, SimpleGraph.natDegree_natIndependencePolynomial_pathGraph]
      have hdiv : (2 * (2 * k + 1) + 3 + 1) / 2 = 2 * k + 3 := by omega
      rw [hdiv]; simp; omega
    · have ih1 := ih (r + 1) (by omega)
      have ih0 := ih r (by omega)
      have hA_deg : (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree =
          2 * (treeIndepPoly (r + 1) (2 * k + 1)).natDegree :=
        Polynomial.natDegree_pow _ 2
      have hB_deg : (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree =
          4 * (treeIndepPoly r (2 * k + 1)).natDegree + 1 := by
        rw [Polynomial.natDegree_X_mul (pow_ne_zero 4 (treeIndepPoly_ne_zero _ _)),
          Polynomial.natDegree_pow]
      have hp1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      have hp2 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_succ, pow_succ]; ring
      have hk1 : 2 * 2 ^ r * k = 2 * (2 ^ r * k) := by ring
      have hk2 : 4 * 2 ^ r * k = 4 * (2 ^ r * k) := by ring
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [treeIndepPoly_succ_succ r (2 * k + 1)]
      rcases Nat.even_or_odd r with hev | hod
      · have hnot1 : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr hev.add_one
        have hev2 : Even (r + 2) := by obtain ⟨t, rfl⟩ := hev; exact ⟨t + 1, by omega⟩
        simp only [hev, ↓reduceIte] at ih0
        simp only [hnot1, ↓reduceIte, hp1] at ih1
        rw [hk1] at ih1
        obtain ⟨hgap, hsum⟩ := natDegree_odd_step_even h2r ih0 ih1
        have hAB : (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree ≤
            (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree := by
          rw [hA_deg, hB_deg]; omega
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_le hAB, hA_deg,
          ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h), hp2, hk2]
        exact hsum
      · have hev1 : Even (r + 1) := hod.add_one
        have hnot0 : ¬ Even r := Nat.not_even_iff_odd.mpr hod
        have hnot2 : ¬ Even (r + 2) := by
          rw [Nat.not_even_iff_odd]; obtain ⟨t, rfl⟩ := hod; exact ⟨t + 1, by omega⟩
        simp only [hnot0, ↓reduceIte] at ih0
        simp only [hev1, ↓reduceIte, hp1] at ih1
        rw [hk1] at ih1
        obtain ⟨hgap, hsum⟩ := natDegree_odd_step_odd h2r ih0 ih1
        have hBA : (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree ≤
            (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree := by
          rw [hA_deg, hB_deg]; omega
        rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_le hBA, hB_deg,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2), hp2, hk2]
        exact hsum

/-- Lemma `\label{l:1}`: for odd `n` and `m ≥ 0`,
`deg t_{m,n} = 2^{m-1}(n-1) + (5 * 2^m)/3 + (-1)^{m+1}/6 - 1/2`. -/
theorem natDegree_treeIndepPoly_odd {m n : ℕ} (hn : Odd n) :
    ((treeIndepPoly m n).natDegree : ℚ) =
      (2 : ℚ) ^ ((m : ℤ) - 1) * ((n : ℚ) - 1) +
        5 * (2 : ℚ) ^ m / 3 + (-1 : ℚ) ^ (m + 1) / 6 - 1 / 2 := by
  obtain ⟨k, rfl⟩ := hn
  have hnat := natDegree_treeIndepPoly_odd_eq m k
  have hge6 : 6 ≤ 6 * (2 ^ m * k) + 10 * 2 ^ m + (if Even m then 2 else 4) := by
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    split_ifs <;> omega
  have hq : (6 : ℚ) * ((treeIndepPoly m (2 * k + 1)).natDegree : ℚ) =
      6 * ((2 : ℚ) ^ m * (k : ℚ)) + 10 * (2 : ℚ) ^ m +
        (if Even m then (2 : ℚ) else 4) - 6 := by
    exact_mod_cast hnat
  have hz : (2 : ℚ) ^ ((m : ℤ) - 1) * (((2 * k + 1 : ℕ) : ℚ) - 1) = (2 : ℚ) ^ m * (k : ℚ) := by
    have hsub : ((2 * k + 1 : ℕ) : ℚ) - 1 = 2 * (k : ℚ) := by push_cast; ring
    rw [hsub, ← mul_assoc, mul_comm ((2 : ℚ) ^ ((m : ℤ) - 1)) 2,
      ← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    have hexp : (1 : ℤ) + ((m : ℤ) - 1) = (m : ℤ) := by ring
    rw [hexp, zpow_natCast]
  rw [hz]
  rcases Nat.even_or_odd m with hm | hm
  · have hm1 : (-1 : ℚ) ^ (m + 1) = -1 := (hm.add_one).neg_one_pow
    simp only [hm, ↓reduceIte] at hq
    rw [hm1]; linarith
  · have hm1 : (-1 : ℚ) ^ (m + 1) = 1 := (hm.add_one).neg_one_pow
    have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    simp only [hnot, ↓reduceIte] at hq
    rw [hm1]; linarith

/-- For odd `n` and odd `m ≥ 2`, `deg(x * t_{m-2,n}^4) = deg(t_{m-1,n}^2) + 1` and
`deg t_{m,n} = deg(x * t_{m-2,n}^4)`. -/
theorem natDegree_treeIndepPoly_odd_m_relations {m n : ℕ} (hm : 2 ≤ m) (hmodd : Odd m)
    (hn : Odd n) :
    (treeIndepPoly m n).natDegree = (Polynomial.X * treeIndepPoly (m - 2) n ^ 4).natDegree ∧
      (Polynomial.X * treeIndepPoly (m - 2) n ^ 4).natDegree =
        (treeIndepPoly (m - 1) n ^ 2).natDegree + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨k, rfl⟩ := hn
  have hr_odd : Odd r := by obtain ⟨t, ht⟩ := hmodd; exact ⟨t - 1, by omega⟩
  have h1 := natDegree_treeIndepPoly_odd_eq (r + 1) k
  have h0 := natDegree_treeIndepPoly_odd_eq r k
  have hm_eq := natDegree_treeIndepPoly_odd_eq (r + 2) k
  have hev1 : Even (r + 1) := hr_odd.add_one
  have hnot0 : ¬ Even r := Nat.not_even_iff_odd.mpr hr_odd
  have hnot2 : ¬ Even (r + 2) := Nat.not_even_iff_odd.mpr hmodd
  have hp1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
  have hp2 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_succ, pow_succ]; ring
  have hk1 : 2 * 2 ^ r * k = 2 * (2 ^ r * k) := by ring
  have hk2 : 4 * 2 ^ r * k = 4 * (2 ^ r * k) := by ring
  simp only [hev1, ↓reduceIte, hp1] at h1
  rw [hk1] at h1
  simp only [hnot0, ↓reduceIte] at h0
  simp only [hnot2, ↓reduceIte, hp2] at hm_eq
  rw [hk2] at hm_eq
  obtain ⟨hgap, hsum⟩ := natDegree_odd_step_odd Nat.one_le_two_pow h0 h1
  have hdeg_eq : (treeIndepPoly (r + 2) (2 * k + 1)).natDegree =
      4 * (treeIndepPoly r (2 * k + 1)).natDegree + 1 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6) (hm_eq.trans hsum.symm)
  have hA : (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree =
      2 * (treeIndepPoly (r + 1) (2 * k + 1)).natDegree := Polynomial.natDegree_pow _ 2
  have hB : (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree =
      4 * (treeIndepPoly r (2 * k + 1)).natDegree + 1 := by
    rw [Polynomial.natDegree_X_mul (pow_ne_zero 4 (treeIndepPoly_ne_zero _ _)),
      Polynomial.natDegree_pow]
  change (treeIndepPoly (r + 2) (2 * k + 1)).natDegree =
      (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree ∧
    (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree =
      (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree + 1
  rw [hA, hB, hdeg_eq]
  exact ⟨rfl, hgap⟩

/-- For odd `n` and even `m ≥ 2`, `deg(t_{m-1,n}^2) = deg(x * t_{m-2,n}^4) + 1` and
`deg t_{m,n} = deg(t_{m-1,n}^2)`. -/
theorem natDegree_treeIndepPoly_even_m_relations {m n : ℕ} (hm : 2 ≤ m) (hmeven : Even m)
    (hn : Odd n) :
    (treeIndepPoly m n).natDegree = (treeIndepPoly (m - 1) n ^ 2).natDegree ∧
      (treeIndepPoly (m - 1) n ^ 2).natDegree =
        (Polynomial.X * treeIndepPoly (m - 2) n ^ 4).natDegree + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨k, rfl⟩ := hn
  have hr_even : Even r := by obtain ⟨t, ht⟩ := hmeven; exact ⟨t - 1, by omega⟩
  have h1 := natDegree_treeIndepPoly_odd_eq (r + 1) k
  have h0 := natDegree_treeIndepPoly_odd_eq r k
  have hm_eq := natDegree_treeIndepPoly_odd_eq (r + 2) k
  have hnot1 : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr hr_even.add_one
  have hp1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
  have hp2 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_succ, pow_succ]; ring
  have hk1 : 2 * 2 ^ r * k = 2 * (2 ^ r * k) := by ring
  have hk2 : 4 * 2 ^ r * k = 4 * (2 ^ r * k) := by ring
  simp only [hr_even, ↓reduceIte] at h0
  simp only [hnot1, ↓reduceIte, hp1] at h1
  rw [hk1] at h1
  simp only [hmeven, ↓reduceIte, hp2] at hm_eq
  rw [hk2] at hm_eq
  obtain ⟨hgap, hsum⟩ := natDegree_odd_step_even Nat.one_le_two_pow h0 h1
  have hdeg_eq : (treeIndepPoly (r + 2) (2 * k + 1)).natDegree =
      2 * (treeIndepPoly (r + 1) (2 * k + 1)).natDegree :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6) (hm_eq.trans hsum.symm)
  have hA : (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree =
      2 * (treeIndepPoly (r + 1) (2 * k + 1)).natDegree := Polynomial.natDegree_pow _ 2
  have hB : (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree =
      4 * (treeIndepPoly r (2 * k + 1)).natDegree + 1 := by
    rw [Polynomial.natDegree_X_mul (pow_ne_zero 4 (treeIndepPoly_ne_zero _ _)),
      Polynomial.natDegree_pow]
  change (treeIndepPoly (r + 2) (2 * k + 1)).natDegree =
      (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree ∧
    (treeIndepPoly (r + 1) (2 * k + 1) ^ 2).natDegree =
      (Polynomial.X * treeIndepPoly r (2 * k + 1) ^ 4).natDegree + 1
  rw [hA, hB, hdeg_eq]
  exact ⟨rfl, hgap⟩

private lemma reverse_pow_nat (p : ℕ[X]) (k : ℕ) : (p ^ k).reverse = p.reverse ^ k := by
  induction k with
  | zero => simp [Polynomial.reverse]
  | succ k ih => rw [pow_succ, pow_succ, Polynomial.reverse_mul_of_domain, ih]

/-- Theorem `\label{thm:rev}`: for odd `n` and `m ≥ 2`, the reflected independence polynomial
satisfies `R[t_{m,n}] = x^{od(m)} R[t_{m-1,n}]^2 + x^{ev(m)} R[t_{m-2,n}]^4`. -/
theorem reverse_treeIndepPoly_rec {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) :
    (treeIndepPoly m n).reverse =
      Polynomial.X ^ odParity m * (treeIndepPoly (m - 1) n).reverse ^ 2 +
        Polynomial.X ^ evParity m * (treeIndepPoly (m - 2) n).reverse ^ 4 := by
  rw [treeIndepPoly_rec hm n]
  rcases Nat.even_or_odd m with hev | hod
  · obtain ⟨_, hgap⟩ := natDegree_treeIndepPoly_even_m_relations hm hev hn
    have hle : (Polynomial.X * treeIndepPoly (m - 2) n ^ 4).natDegree ≤
        (treeIndepPoly (m - 1) n ^ 2).natDegree := by omega
    have hdiff : (treeIndepPoly (m - 1) n ^ 2).natDegree -
        (Polynomial.X * treeIndepPoly (m - 2) n ^ 4).natDegree = 1 := by omega
    rw [Polynomial.reverse_add_of_natDegree_le hle, hdiff, pow_one, Polynomial.reverse_X_mul,
      reverse_pow_nat, reverse_pow_nat, odParity_of_even hev, evParity_of_even hev]
    simp [pow_one]
  · obtain ⟨_, hgap⟩ := natDegree_treeIndepPoly_odd_m_relations hm hod hn
    have hle : (treeIndepPoly (m - 1) n ^ 2).natDegree ≤
        (Polynomial.X * treeIndepPoly (m - 2) n ^ 4).natDegree := by omega
    have hdiff : (Polynomial.X * treeIndepPoly (m - 2) n ^ 4).natDegree -
        (treeIndepPoly (m - 1) n ^ 2).natDegree = 1 := by omega
    rw [add_comm, Polynomial.reverse_add_of_natDegree_le hle, hdiff, pow_one,
      Polynomial.reverse_X_mul, reverse_pow_nat, reverse_pow_nat,
      odParity_of_odd hod, evParity_of_odd hod]
    simp [add_comm]

/-- Reflected recurrence `\label{thm:rev}` for `SimpleGraph.independencePolynomial` in `ℤ[X]`. -/
theorem reverse_independencePolynomial_sphericallySymmetricTree2m1n_rec {m n : ℕ} (hm : 2 ≤ m)
    (hn : Odd n) :
    (sphericallySymmetricTree2m1n m n).independencePolynomial.reverse =
      Polynomial.X ^ odParity m *
          (sphericallySymmetricTree2m1n (m - 1) n).independencePolynomial.reverse ^ 2 +
        Polynomial.X ^ evParity m *
          (sphericallySymmetricTree2m1n (m - 2) n).independencePolynomial.reverse ^ 4 := by
  have h := congrArg (Polynomial.map Int.ofNatHom) (reverse_treeIndepPoly_rec hm hn)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at h
  simp only [treeIndepPoly_def, SimpleGraph.map_intCast_reverse_natIndependencePolynomial] at h
  exact h

end Papers.arxiv_2610_04172
