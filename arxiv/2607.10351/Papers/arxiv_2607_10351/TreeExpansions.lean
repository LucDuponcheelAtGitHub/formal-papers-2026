module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10351.LeafSets

/-!
# Tree Expansions, Full Rooted Subtrees, and Leaf-Set Cardinalities

This module formalizes the combinatorial characterizations of finite $d$-ary leaf sets used in
Huynh Viet Khanh and Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*
(`arXiv:2607.10351v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10351.IsSimpleExpansionLeafSet.isLeafSet`,
  `Papers.arxiv_2607_10351.isLeafSet_iff_isSimpleExpansionLeafSet`: equivalence between
  cylinder-partition $d$-ary leaf sets and sets obtained from `{[]}` by finitely many simple
  expansions.
* `Papers.arxiv_2607_10351.isFullRootedSubtree_singleton_nil`,
  `Papers.arxiv_2607_10351.subtreeLeaves_singleton_nil`,
  `Papers.arxiv_2607_10351.exists_isFullRootedSubtree_of_isSimpleExpansionLeafSet`,
  `Papers.arxiv_2607_10351.isLeafSet_of_isFullRootedSubtree`,
  `Papers.arxiv_2607_10351.isLeafSet_iff_exists_isFullRootedSubtree`: equivalence between
  $d$-ary leaf sets and leaf sets of finite full rooted $d$-ary subtrees.
* `Papers.arxiv_2607_10351.card_simpleExpand_of_isLeafSet`,
  `Papers.arxiv_2607_10351.IsLeafSet.exists_card_eq`,
  `Papers.arxiv_2607_10351.OrderedLeafSet.exists_card_eq`,
  `Papers.arxiv_2607_10351.iteratedLeafSet`: cardinality characterization $1 + r(d - 1)$ for
  finite $d$-ary leaf sets and explicit construction of ordered leaf sets of each admissible size.
* `Papers.arxiv_2607_10351.witness_treeExpansions`: non-vacuity witness for full rooted
  subtrees, subtree leaves, and `iteratedLeafSet`.

## Source correspondence

* Section 2 (leaf sets as leaves of finite full rooted binary trees), Section 7 (extension to
  $d$-ary trees), and Section 8 (leaf-set cardinalities $1 + r(d - 1)$) of `arXiv:2607.10351v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10351

open scoped BigOperators
open TauCeti

/-! ### Simple-expansion characterization of $d$-ary leaf sets -/

/-- Every simple-expansion $d$-ary leaf set is a $d$-ary leaf set. -/
theorem IsSimpleExpansionLeafSet.isLeafSet {d : ℕ} {C : Finset (Word d)}
    (h : IsSimpleExpansionLeafSet d C) : IsLeafSet d C := by
  induction h with
  | root => exact isLeafSet_singleton_nil d
  | expand _ hγ ih => exact isLeafSet_simpleExpand ih hγ

private theorem isLeafSet_nonempty {d : ℕ} [NeZero d] {C : Finset (Word d)} (hC : IsLeafSet d C) :
    C.Nonempty := by
  obtain ⟨u, ⟨hu, _⟩, _⟩ := (isLeafSet_iff.mp hC) (fun _ ↦ ⟨0, NeZero.pos d⟩)
  exact ⟨u, hu⟩

private theorem append_singleton_inj {d : ℕ} {u v : Word d} {i j : Fin d}
    (h : u ++ [i] = v ++ [j]) : u = v ∧ i = j := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq] at hrev
  exact ⟨List.reverse_inj.mp hrev.2, hrev.1⟩

private theorem children_subset_of_max_word {d : ℕ} [NeZero d] {D : Finset (Word d)}
    (hD : IsLeafSet d D) {γ : Word d} {i₀ : Fin d}
    (hwD : γ ++ [i₀] ∈ D) (hwL : (γ ++ [i₀]).length = D.sup List.length) :
    (Finset.univ.image fun j : Fin d ↦ γ ++ [j]) ⊆ D := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
  let ξ : CantorSpace d := prependWord (γ ++ [j]) (fun _ ↦ ⟨0, NeZero.pos d⟩)
  obtain ⟨u, ⟨huD, hξu⟩, _⟩ := (isLeafSet_iff.mp hD) ξ
  have hu_le : u.length ≤ (γ ++ [i₀]).length := hwL ▸ Finset.le_sup (f := List.length) huD
  have hξ_ch : ξ ∈ cylinder (γ ++ [j]) := prependWord_mem_cylinder _ _
  have hu_pref : u <+: γ ++ [j] := by
    refine List.prefix_iff_getElem.mpr ⟨by simp at hu_le ⊢; omega, fun k hk ↦ ?_⟩
    have hk' : k < (γ ++ [j]).length := by simp at hu_le ⊢; omega
    rw [← mem_cylinder_iff.mp hξu ⟨k, hk⟩, ← mem_cylinder_iff.mp hξ_ch ⟨k, hk'⟩]
  by_cases hu_short : u.length ≤ γ.length
  · exfalso
    have hu_γ : u <+: γ := by
      refine List.prefix_iff_getElem.mpr ⟨hu_short, fun k hk ↦ ?_⟩
      have h1 := (List.prefix_iff_getElem.mp hu_pref).2 k hk
      rwa [List.getElem_append_left (Nat.lt_of_lt_of_le hk hu_short)] at h1
    have hu_w : u <+: γ ++ [i₀] := hu_γ.trans ⟨[i₀], rfl⟩
    have hu_ne_w : u ≠ γ ++ [i₀] := fun heq ↦ by
      have := congrArg List.length heq
      simp at this
      omega
    exact (prefixIncomparable_iff.mp (hD.prefixIncomparable huD hwD hu_ne_w)).1 hu_w
  · have hu_len : u.length = (γ ++ [j]).length := by simp at hu_le ⊢; omega
    have heq : u = γ ++ [j] := List.ext_getElem hu_len fun k hk₁ _ ↦
      (List.prefix_iff_getElem.mp hu_pref).2 k hk₁
    rwa [← heq]

private theorem isLeafSet_collapse_children {d : ℕ} {D : Finset (Word d)} (hD : IsLeafSet d D)
    {γ : Word d} (hchild_sub : (Finset.univ.image fun j : Fin d ↦ γ ++ [j]) ⊆ D) :
    IsLeafSet d ((D \ Finset.univ.image fun j : Fin d ↦ γ ++ [j]) ∪ {γ}) := by
  let children : Finset (Word d) := Finset.univ.image fun j : Fin d ↦ γ ++ [j]
  rw [isLeafSet_iff]
  intro ξ
  obtain ⟨u, ⟨huD, hξu⟩, hu_uniq⟩ := (isLeafSet_iff.mp hD) ξ
  by_cases hu_ch : u ∈ children
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu_ch
    have hξγ : ξ ∈ cylinder γ := cylinder_subset_cylinder_of_prefix ⟨[j], rfl⟩ hξu
    refine ⟨γ, ⟨Finset.mem_union_right _ (Finset.mem_singleton_self γ), hξγ⟩, ?_⟩
    rintro v ⟨hvD', hξv⟩
    rcases Finset.mem_union.mp hvD' with hv_sd | hv_γ
    · exfalso
      have hvD := (Finset.mem_sdiff.mp hv_sd).1
      have hv_not := (Finset.mem_sdiff.mp hv_sd).2
      have hv_eq := hu_uniq v ⟨hvD, hξv⟩
      exact hv_not (hv_eq ▸ hu_ch)
    · exact Finset.mem_singleton.mp hv_γ
  · refine ⟨u, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huD, hu_ch⟩), hξu⟩, ?_⟩
    rintro v ⟨hvD', hξv⟩
    rcases Finset.mem_union.mp hvD' with hv_sd | hv_γ
    · exact hu_uniq v ⟨(Finset.mem_sdiff.mp hv_sd).1, hξv⟩
    · exfalso
      rw [Finset.mem_singleton.mp hv_γ] at hξv
      let j : Fin d := ξ γ.length
      have hξ_ch : ξ ∈ cylinder (γ ++ [j]) := mem_cylinder_iff.mpr fun k ↦ by
        by_cases hk : k.val < γ.length
        · simpa [List.getElem_append_left hk] using mem_cylinder_iff.mp hξv ⟨k.val, hk⟩
        · have hkeq : k.val = γ.length := by have := k.isLt; simp at this; omega
          simp [hkeq, j]
      have hch_mem : γ ++ [j] ∈ children :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have heq := hu_uniq (γ ++ [j]) ⟨hchild_sub hch_mem, hξ_ch⟩
      exact hu_ch (heq ▸ hch_mem)

/-- Equivalence between cylinder-partition $d$-ary leaf sets and sets obtained from `{[]}` by
finitely many simple expansions for any `d ≥ 1`. -/
theorem isLeafSet_iff_isSimpleExpansionLeafSet {d : ℕ} [NeZero d] (C : Finset (Word d)) :
    IsLeafSet d C ↔ IsSimpleExpansionLeafSet d C := by
  refine ⟨?_, IsSimpleExpansionLeafSet.isLeafSet⟩
  have hmain : ∀ M : ℕ, ∀ D : Finset (Word d),
      (∑ u ∈ D, (u.length + 1)) = M → IsLeafSet d D → IsSimpleExpansionLeafSet d D := by
    intro M
    refine Nat.strong_induction_on M fun M ih D hM hD ↦ ?_
    have hne : D.Nonempty := isLeafSet_nonempty hD
    let L : ℕ := D.sup List.length
    by_cases hL0 : L = 0
    · have hD_eq : D = {[]} := by
        ext u
        simp only [Finset.mem_singleton]
        refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
        · have hlen : u.length ≤ 0 := hL0 ▸ Finset.le_sup (f := List.length) hu
          exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        · subst hu
          obtain ⟨v, hv⟩ := hne
          have hlen : v.length ≤ 0 := hL0 ▸ Finset.le_sup (f := List.length) hv
          rwa [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)] at hv
      rw [hD_eq]
      exact IsSimpleExpansionLeafSet.root
    · obtain ⟨w, hwD, hwL_symm⟩ := Finset.exists_mem_eq_sup D hne List.length
      have hwL : w.length = L := hwL_symm.symm
      have hw_ne : w ≠ [] := fun h ↦ hL0 (hwL ▸ by simp [h])
      obtain ⟨γ, i₀, rfl⟩ : ∃ (γ : Word d) (i₀ : Fin d), w = γ ++ [i₀] := by
        induction w using List.reverseRecOn with
        | nil => exact absurd rfl hw_ne
        | append_singleton γ a _ => exact ⟨γ, a, rfl⟩
      let children : Finset (Word d) := Finset.univ.image fun j : Fin d ↦ γ ++ [j]
      have hchild_sub : children ⊆ D := children_subset_of_max_word hD hwD hwL
      have hγ_notMem : γ ∉ D := fun hγD ↦ by
        have hne_w : γ ≠ γ ++ [i₀] := fun h ↦ by
          have := congrArg List.length h
          simp at this
        exact (prefixIncomparable_iff.mp (hD.prefixIncomparable hγD hwD hne_w)).1 ⟨[i₀], rfl⟩
      let D' : Finset (Word d) := (D \ children) ∪ {γ}
      have hγ_not_sdiff : γ ∉ D \ children := fun h ↦ hγ_notMem (Finset.mem_sdiff.mp h).1
      have hγ_mem_D' : γ ∈ D' := Finset.mem_union_right _ (Finset.mem_singleton_self γ)
      have hexp_eq : simpleExpand D' γ = D := by
        rw [simpleExpand_def]
        have herase : D'.erase γ = D \ children := by
          ext u
          simp only [D', Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          exact ⟨fun ⟨hne_γ, hmem⟩ ↦ hmem.resolve_right hne_γ,
            fun hs ↦ ⟨fun h ↦ hγ_not_sdiff (h ▸ hs), Or.inl hs⟩⟩
        rw [herase]
        exact Finset.sdiff_union_of_subset hchild_sub
      have hD'_leaf : IsLeafSet d D' := isLeafSet_collapse_children hD hchild_sub
      have hsum_lt : (∑ u ∈ D', (u.length + 1)) < M := by
        rw [← hM]
        have hsum_D' : (∑ u ∈ D', (u.length + 1)) =
            (∑ u ∈ D \ children, (u.length + 1)) + (γ.length + 1) := by
          dsimp only [D']
          rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hγ_not_sdiff),
            Finset.sum_singleton]
        have hsum_D : (∑ u ∈ D, (u.length + 1)) =
            (∑ u ∈ D \ children, (u.length + 1)) + (∑ u ∈ children, (u.length + 1)) := by
          rw [← Finset.sum_sdiff hchild_sub, add_comm]
        have hinj_ch : Function.Injective (fun j : Fin d ↦ γ ++ [j]) :=
          fun _ _ hab ↦ (append_singleton_inj hab).2
        have hsum_ch : (∑ u ∈ children, (u.length + 1)) = d * (γ.length + 2) := by
          dsimp only [children]
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj_ch h)]
          simp
        have hd_pos : 1 ≤ d := NeZero.pos d
        have hlt_ch : γ.length + 1 < d * (γ.length + 2) :=
          calc
            γ.length + 1 < 1 * (γ.length + 2) := by omega
            _ ≤ d * (γ.length + 2) := Nat.mul_le_mul_right _ hd_pos
        rw [hsum_D', hsum_D, hsum_ch]
        omega
      rw [← hexp_eq]
      exact IsSimpleExpansionLeafSet.expand (ih _ hsum_lt D' rfl hD'_leaf) hγ_mem_D'
  exact fun hC ↦ hmain _ C rfl hC

/-! ### Full rooted subtree characterization of $d$-ary leaf sets -/

/-- The singleton root `{[]}` is a full rooted subtree of the $d$-ary tree. -/
theorem isFullRootedSubtree_singleton_nil (d : ℕ) : IsFullRootedSubtree d {[]} := by
  rw [isFullRootedSubtree_def]
  refine ⟨Finset.mem_singleton_self [], fun u i h ↦ ?_, fun u hu ↦ Or.inr fun i hi ↦ ?_⟩
  · simp at h
  · rw [Finset.mem_singleton.mp hu] at hi
    simp at hi

/-- The leaves of the singleton root subtree `{[]}` form the singleton `{[]}`. -/
theorem subtreeLeaves_singleton_nil (d : ℕ) : subtreeLeaves d {[]} = {[]} := by
  ext u
  simp only [mem_subtreeLeaves_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  exact ⟨rfl, fun i ↦ by simp⟩

private theorem mem_of_prefix_of_isFullRootedSubtree {d : ℕ} {S : Finset (Word d)}
    (hS : IsFullRootedSubtree d S) {u v : Word d} (hv : v ∈ S) (huv : u <+: v) : u ∈ S := by
  obtain ⟨w, rfl⟩ := huv
  induction w using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton w i ih =>
    have hpred := (isFullRootedSubtree_def d S ▸ hS).2.1
    rw [← List.append_assoc] at hv
    exact ih (hpred (u ++ w) i hv)

/-- Every simple-expansion $d$-ary leaf set (`d ≥ 1`) is the set of leaves of a finite full rooted
subtree of the $d$-ary tree. -/
theorem exists_isFullRootedSubtree_of_isSimpleExpansionLeafSet {d : ℕ} [NeZero d]
    {C : Finset (Word d)} (hC : IsSimpleExpansionLeafSet d C) :
    ∃ S : Finset (Word d), IsFullRootedSubtree d S ∧ subtreeLeaves d S = C := by
  induction hC with
  | root =>
    exact ⟨{[]}, isFullRootedSubtree_singleton_nil d, subtreeLeaves_singleton_nil d⟩
  | @expand D _ γ hγ ih =>
    obtain ⟨S, hS, hleaves⟩ := ih
    have hγ_leaf : γ ∈ subtreeLeaves d S := hleaves ▸ hγ
    obtain ⟨hγS, hγ_nochild⟩ := mem_subtreeLeaves_iff.mp hγ_leaf
    obtain ⟨hroot, hpred, hfull⟩ := isFullRootedSubtree_def d S ▸ hS
    let children : Finset (Word d) := Finset.univ.image fun i : Fin d ↦ γ ++ [i]
    let S' : Finset (Word d) := S ∪ children
    have hgrandchild_not : ∀ (i j : Fin d), (γ ++ [i]) ++ [j] ∉ S' := by
      intro i j hmem
      rcases Finset.mem_union.mp hmem with hmemS | hmemCh
      · exact hγ_nochild i (hpred (γ ++ [i]) j hmemS)
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmemCh
        have hlen := congrArg List.length hk
        simp at hlen
    have hS'_full : IsFullRootedSubtree d S' := by
      rw [isFullRootedSubtree_def]
      refine ⟨Finset.mem_union_left _ hroot, fun u i hui ↦ ?_, fun u hu ↦ ?_⟩
      · rcases Finset.mem_union.mp hui with huiS | huiCh
        · exact Finset.mem_union_left _ (hpred u i huiS)
        · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp huiCh
          have hγu : γ = u := (append_singleton_inj hj).1
          exact Finset.mem_union_left _ (hγu ▸ hγS)
      · rcases Finset.mem_union.mp hu with huS | huCh
        · by_cases huγ : u = γ
          · subst huγ
            exact Or.inl fun i ↦
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · have hnotCh : ∀ i : Fin d, u ++ [i] ∉ children := by
              intro i hmem
              obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
              exact huγ (append_singleton_inj hj).1.symm
            rcases hfull u huS with hall | hnone
            · exact Or.inl fun i ↦ Finset.mem_union_left _ (hall i)
            · exact Or.inr fun i hi ↦ (Finset.mem_union.mp hi).elim (hnone i) (hnotCh i)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huCh
          exact Or.inr fun j ↦ hgrandchild_not i j
    have hS'_leaves : subtreeLeaves d S' = simpleExpand D γ := by
      ext u
      rw [mem_subtreeLeaves_iff, simpleExpand_def]
      rw [Finset.mem_union (s := D.erase γ), Finset.mem_erase, ← hleaves,
        mem_subtreeLeaves_iff]
      constructor
      · rintro ⟨huS', hno⟩
        rcases Finset.mem_union.mp huS' with huS | huCh
        · refine Or.inl ⟨fun huγ ↦ ?_, huS, fun i hi ↦ hno i (Finset.mem_union_left _ hi)⟩
          subst huγ
          let i₀ : Fin d := ⟨0, NeZero.pos d⟩
          exact hno i₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)))
        · exact Or.inr huCh
      · rintro (⟨huγ, huS, hnoS⟩ | huCh)
        · refine ⟨Finset.mem_union_left _ huS, fun i hi ↦ ?_⟩
          rcases Finset.mem_union.mp hi with hiS | hiCh
          · exact hnoS i hiS
          · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hiCh
            exact huγ (append_singleton_inj hj).1.symm
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huCh
          exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
            fun j ↦ hgrandchild_not i j⟩
    exact ⟨S', hS'_full, hS'_leaves⟩

private theorem ofFn_prefix_succ {d : ℕ} (ξ : CantorSpace d) (k : ℕ) :
    (List.ofFn fun m : Fin (k + 1) ↦ ξ m.val) =
      (List.ofFn fun m : Fin k ↦ ξ m.val) ++ [ξ k] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [List.getElem_ofFn]
    by_cases hi : i < k
    · have hi' : i < (List.ofFn fun m : Fin k ↦ ξ m.val).length := by simpa using hi
      rw [List.getElem_append_left hi']
      simp
    · have hik : i = k := by simp at hi₁; omega
      subst hik
      simp

/-- The leaves of any finite full rooted subtree of the $d$-ary tree form a $d$-ary leaf set. -/
theorem isLeafSet_of_isFullRootedSubtree {d : ℕ} {S : Finset (Word d)}
    (hS : IsFullRootedSubtree d S) : IsLeafSet d (subtreeLeaves d S) := by
  obtain ⟨hroot, _, hfull⟩ := isFullRootedSubtree_def d S ▸ hS
  rw [isLeafSet_iff]
  intro ξ
  let N : ℕ := S.sup List.length
  let pref : ℕ → Word d := fun k ↦ List.ofFn fun m : Fin k ↦ ξ m.val
  let K : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ pref k ∈ S
  have h0K : 0 ∈ K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), ?_⟩
    simpa [pref] using hroot
  have hKne : K.Nonempty := ⟨0, h0K⟩
  let k₀ : ℕ := K.max' hKne
  have hk₀K : k₀ ∈ K := Finset.max'_mem K hKne
  have hk₀S : pref k₀ ∈ S := (Finset.mem_filter.mp hk₀K).2
  have hk₀_next_not : pref k₀ ++ [ξ k₀] ∉ S := by
    intro hmem
    have hsucc : pref (k₀ + 1) = pref k₀ ++ [ξ k₀] := ofFn_prefix_succ ξ k₀
    have hmem_succ : pref (k₀ + 1) ∈ S := hsucc ▸ hmem
    have hleN : k₀ + 1 ≤ N := by
      have hlen : (pref (k₀ + 1)).length = k₀ + 1 := by simp [pref]
      exact hlen ▸ Finset.le_sup (f := List.length) hmem_succ
    have hsuccK : k₀ + 1 ∈ K :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hleN), hmem_succ⟩
    have hle : k₀ + 1 ≤ k₀ := Finset.le_max' K (k₀ + 1) hsuccK
    omega
  have hk₀_nochild : ∀ i : Fin d, pref k₀ ++ [i] ∉ S :=
    (hfull (pref k₀) hk₀S).resolve_left fun hall ↦ hk₀_next_not (hall (ξ k₀))
  have hk₀_leaf : pref k₀ ∈ subtreeLeaves d S :=
    mem_subtreeLeaves_iff.mpr ⟨hk₀S, hk₀_nochild⟩
  have hξ_pref : ξ ∈ cylinder (pref k₀) := mem_cylinder_iff.mpr fun m ↦ by
    simp [pref]
  refine ⟨pref k₀, ⟨hk₀_leaf, hξ_pref⟩, ?_⟩
  rintro v ⟨hv_leaf, hξv⟩
  obtain ⟨hvS, hv_nochild⟩ := mem_subtreeLeaves_iff.mp hv_leaf
  by_contra hne
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hξv hξ_pref with hvp | hpv
  · obtain ⟨w, hw⟩ := hvp
    cases w with
    | nil =>
      rw [List.append_nil] at hw
      exact hne hw
    | cons i w' =>
      have hchild : v ++ [i] <+: pref k₀ := ⟨w', by simpa [List.append_assoc] using hw⟩
      exact hv_nochild i (mem_of_prefix_of_isFullRootedSubtree hS hk₀S hchild)
  · obtain ⟨w, hw⟩ := hpv
    cases w with
    | nil =>
      rw [List.append_nil] at hw
      exact hne hw.symm
    | cons i w' =>
      have hchild : pref k₀ ++ [i] <+: v := ⟨w', by simpa [List.append_assoc] using hw⟩
      exact hk₀_nochild i (mem_of_prefix_of_isFullRootedSubtree hS hvS hchild)

/-- Characterization of $d$-ary leaf sets (`d ≥ 1`) as the leaf sets of finite full rooted
subtrees of the $d$-ary tree. -/
theorem isLeafSet_iff_exists_isFullRootedSubtree {d : ℕ} [NeZero d] (C : Finset (Word d)) :
    IsLeafSet d C ↔ ∃ S : Finset (Word d), IsFullRootedSubtree d S ∧ subtreeLeaves d S = C := by
  refine ⟨fun hC ↦ exists_isFullRootedSubtree_of_isSimpleExpansionLeafSet
    ((isLeafSet_iff_isSimpleExpansionLeafSet C).mp hC), ?_⟩
  rintro ⟨S, hS, rfl⟩
  exact isLeafSet_of_isFullRootedSubtree hS

/-! ### Leaf-set cardinalities and iterated leaf sets -/

/-- Simple expansion of a leaf `γ ∈ C` in a $d$-ary leaf set (`d ≥ 1`) replaces `1` leaf by `d`
fresh leaves, changing the cardinality from `C.card` to `C.card - 1 + d`. -/
theorem card_simpleExpand_of_isLeafSet {d : ℕ} [NeZero d] {C : Finset (Word d)}
    (hC : IsLeafSet d C) {γ : Word d} (hγ : γ ∈ C) :
    (simpleExpand C γ).card = C.card - 1 + d := by
  rw [simpleExpand_def]
  have hdisj : Disjoint (C.erase γ) (Finset.univ.image fun i : Fin d ↦ γ ++ [i]) := by
    rw [Finset.disjoint_left]
    intro u hu_er hu_img
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu_img
    have huC := Finset.mem_of_mem_erase hu_er
    have hne := Finset.ne_of_mem_erase hu_er
    exact (prefixIncomparable_iff.mp (hC.prefixIncomparable hγ huC hne.symm)).1 ⟨[i], rfl⟩
  have hinj : Function.Injective (fun i : Fin d ↦ γ ++ [i]) :=
    fun _ _ hab ↦ (append_singleton_inj hab).2
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hγ,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every $d$-ary leaf set (`d ≥ 1`) has cardinality `1 + r * (d - 1)` for some `r : ℕ`. -/
theorem IsLeafSet.exists_card_eq {d : ℕ} [NeZero d] {C : Finset (Word d)} (hC : IsLeafSet d C) :
    ∃ r : ℕ, C.card = 1 + r * (d - 1) := by
  have hse := (isLeafSet_iff_isSimpleExpansionLeafSet C).mp hC
  induction hse with
  | root => exact ⟨0, by simp⟩
  | @expand D hD γ hγ ih =>
    obtain ⟨r, hr⟩ := ih hD.isLeafSet
    refine ⟨r + 1, ?_⟩
    rw [card_simpleExpand_of_isLeafSet hD.isLeafSet hγ, hr]
    have hd1 : 1 ≤ d := NeZero.pos d
    calc
      (1 + r * (d - 1)) - 1 + d = r * (d - 1) + (1 + (d - 1)) := by omega
      _ = 1 + (r + 1) * (d - 1) := by rw [Nat.add_mul, Nat.one_mul]; omega

/-- Every `OrderedLeafSet d n` (`d ≥ 1`) has cardinality `n = 1 + r * (d - 1)` for some `r : ℕ`. -/
theorem OrderedLeafSet.exists_card_eq {d n : ℕ} [NeZero d] (C : OrderedLeafSet d n) :
    ∃ r : ℕ, n = 1 + r * (d - 1) := by
  obtain ⟨r, hr⟩ := C.isLeafSet.exists_card_eq
  rw [Finset.card_image_of_injective _ C.injective, Finset.card_univ, Fintype.card_fin] at hr
  exact ⟨r, hr⟩

private def iteratedLeafFinset (d : ℕ) [NeZero d] : ℕ → Finset (Word d)
  | 0 => {[]}
  | r + 1 => simpleExpand (iteratedLeafFinset d r) (List.replicate r ⟨0, NeZero.pos d⟩)

private theorem mem_iteratedLeafFinset_replicate (d : ℕ) [NeZero d] (r : ℕ) :
    List.replicate r ⟨0, NeZero.pos d⟩ ∈ iteratedLeafFinset d r := by
  induction r with
  | zero => simp [iteratedLeafFinset]
  | succ r _ =>
    dsimp only [iteratedLeafFinset]
    rw [simpleExpand_def]
    refine Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _, ?_⟩)
    exact List.replicate_succ'.symm

private theorem isLeafSet_iteratedLeafFinset (d : ℕ) [NeZero d] (r : ℕ) :
    IsLeafSet d (iteratedLeafFinset d r) := by
  induction r with
  | zero => exact isLeafSet_singleton_nil d
  | succ r ih => exact isLeafSet_simpleExpand ih (mem_iteratedLeafFinset_replicate d r)

private theorem card_iteratedLeafFinset (d : ℕ) [NeZero d] (r : ℕ) :
    (iteratedLeafFinset d r).card = 1 + r * (d - 1) := by
  induction r with
  | zero => simp [iteratedLeafFinset]
  | succ r ih =>
    dsimp only [iteratedLeafFinset]
    rw [card_simpleExpand_of_isLeafSet (isLeafSet_iteratedLeafFinset d r)
      (mem_iteratedLeafFinset_replicate d r), ih]
    have hd1 : 1 ≤ d := NeZero.pos d
    calc
      (1 + r * (d - 1)) - 1 + d = r * (d - 1) + (1 + (d - 1)) := by omega
      _ = 1 + (r + 1) * (d - 1) := by rw [Nat.add_mul, Nat.one_mul]; omega

/-- Explicit ordered $d$-ary leaf set of cardinality `1 + r * (d - 1)` constructed by `r`
successive simple expansions along the leftmost branch. -/
noncomputable def iteratedLeafSet (d : ℕ) [NeZero d] (r : ℕ) :
    OrderedLeafSet d (1 + r * (d - 1)) := by
  let S := iteratedLeafFinset d r
  let e : Fin (1 + r * (d - 1)) ≃ S :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact card_iteratedLeafFinset d r)).symm
  exact
    { word := fun i ↦ (e i).1
      injective := fun i j hij ↦ e.injective (Subtype.ext hij)
      isLeafSet := by
        have himg : (Finset.univ.image fun i ↦ (e i).1) = S := by
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hw ↦ ⟨e.symm ⟨w, hw⟩, by simp⟩⟩
        rw [himg]
        exact isLeafSet_iteratedLeafFinset d r }

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness verifying that `{[], [0], [1]}` is a full rooted binary subtree with leaf
set `{[0], [1]}` and that `iteratedLeafSet 3 2` has cardinality `5 = 1 + 2 * (3 - 1)`. -/
theorem witness_treeExpansions :
    IsFullRootedSubtree 2 ({[], [0], [1]} : Finset (Word 2)) ∧
      subtreeLeaves 2 ({[], [0], [1]} : Finset (Word 2)) = {[0], [1]} ∧
      (Finset.univ.image (iteratedLeafSet 3 2).word).card = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isFullRootedSubtree_def]
    refine ⟨by simp, fun u i hui ↦ ?_, fun u hu ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hui ⊢
      rcases hui with h | h | h
      · simp at h
      · left
        exact (append_singleton_inj (u := u) (v := []) (i := i) (j := 0) h).1
      · left
        exact (append_singleton_inj (u := u) (v := []) (i := i) (j := 1) h).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl fun i ↦ by fin_cases i <;> simp
      · exact Or.inr fun i ↦ by fin_cases i <;> decide
      · exact Or.inr fun i ↦ by fin_cases i <;> decide
  · rw [subtreeLeaves_def]
    decide
  · rw [Finset.card_image_of_injective _ (iteratedLeafSet 3 2).injective, Finset.card_univ,
      Fintype.card_fin]

end Papers.arxiv_2607_10351

end
