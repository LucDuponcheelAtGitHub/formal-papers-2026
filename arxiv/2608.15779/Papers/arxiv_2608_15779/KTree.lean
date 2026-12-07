module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Duan Tu, "On graphically
   local versions of metric embeddings", arXiv:2608.15779 (v1),
   https://arxiv.org/abs/2608.15779v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

/-!
# Treewidth Examples, $k$-Trees, Partial $k$-Trees, and Degree-2 Treewidth Bounds

This module formalizes the treewidth examples, $k$-tree and partial $k$-tree characterizations,
and the maximum-degree-$2$ treewidth bound from Section 2 and Section 3.1 of Vishesh Jain and
Duan Tu, *"On graphically local versions of metric embeddings"* (`arXiv:2608.15779v1`), under
standard Lean axioms:

1. **Treewidth examples**: finite nontrivial trees (`treewidth_eq_one_of_isTree`, with
   `1`-vertex counterexample `counterexample_isTree_fin_one_treewidth_zero`), complete graphs
   $K_n$ (`treewidth_completeGraph`), and cycle graphs $C_n$ for $n \ge 3$ (`treewidth_cycleGraph`).
2. **Maximum-degree-$2$ treewidth bound**: every finite simple graph in which every vertex has at
   most `2` neighbors has treewidth at most `2` (`treewidth_le_two_of_ncard_neighborSet_le_two`,
   `treewidth_le_two_of_degree_le_two`).
3. **$k$-trees and partial $k$-trees**: constructive elimination-order definitions `IsKTree`
   (requiring `k + 1 ≤ Fintype.card V` from the initial $(k + 1)$-clique) and `IsPartialKTree`,
   exact treewidth `IsKTree.treewidth_eq`, connectivity `IsKTree.connected`, the spanning-subgraph
   equivalence `treewidth_le_iff_isPartialKTree` under `k + 1 ≤ Fintype.card V`, the unconditional
   embedded-subgraph equivalence `treewidth_le_iff_exists_isKTree_embedding`, and the $2$-vertex
   counterexample `counterexample_treewidth_le_two_not_isPartialKTree_fin_two` at `k = 2`.

## Main declarations

- `Papers.arxiv_2608_15779.treewidth_eq_one_of_isTree`,
  `Papers.arxiv_2608_15779.counterexample_isTree_fin_one_treewidth_zero`,
  `Papers.arxiv_2608_15779.treewidth_completeGraph`,
  `Papers.arxiv_2608_15779.treewidth_cycleGraph`
- `Papers.arxiv_2608_15779.treewidth_le_two_of_ncard_neighborSet_le_two`,
  `Papers.arxiv_2608_15779.treewidth_le_two_of_degree_le_two`
- `Papers.arxiv_2608_15779.IsKTree`, `Papers.arxiv_2608_15779.IsKTree.treewidth_eq`,
  `Papers.arxiv_2608_15779.IsKTree.connected`, `Papers.arxiv_2608_15779.IsPartialKTree`,
  `Papers.arxiv_2608_15779.treewidth_le_iff_isPartialKTree`,
  `Papers.arxiv_2608_15779.treewidth_le_iff_exists_isKTree_embedding`,
  `Papers.arxiv_2608_15779.counterexample_treewidth_le_two_not_isPartialKTree_fin_two`

## Source correspondence

Anchored to `main.tex` (`arXiv:2608.15779v1`):
- Definition 2.1 (lines 250–262) and Example 2.2 (lines 263–265):
  `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.treewidth`, `treewidth_eq_one_of_isTree`,
  `counterexample_isTree_fin_one_treewidth_zero`, `treewidth_completeGraph`, `treewidth_cycleGraph`.
- Definitions 2.6 (lines 331–339) and 2.7 (lines 341–343), and Theorem 2.8 (lines 347–349):
  `IsKTree`, `IsPartialKTree`, `IsKTree.treewidth_eq`, `treewidth_le_iff_isPartialKTree`,
  `treewidth_le_iff_exists_isKTree_embedding`,
  `counterexample_treewidth_le_two_not_isPartialKTree_fin_two`.
- Proposition 3.4 graph-theoretic step (lines 775–778):
  `treewidth_le_two_of_ncard_neighborSet_le_two`, `treewidth_le_two_of_degree_le_two`.

## Formalization Notes

See `README.md#formalization-notes` regarding `[Nontrivial V]` in `treewidth_eq_one_of_isTree`
(Example 2.2) and `k + 1 ≤ Fintype.card V` in `treewidth_le_iff_isPartialKTree` vs
`treewidth_le_iff_exists_isKTree_embedding` (Theorem 2.8).
-/

public section

namespace Papers.arxiv_2608_15779

open SimpleGraph

/-! ### 1. Treewidth Examples (Example 2.2) and Maximum-Degree-2 Bound (Proposition 3.4 Step) -/

/-- Every tree `T` on a finite vertex type with at least two vertices has treewidth `1`. -/
theorem treewidth_eq_one_of_isTree {V : Type*} [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.treewidth = 1 := by
  refine treewidth_eq_one_iff.mpr ⟨hT.isAcyclic, fun hbot ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hT.connected u v
  rw [hbot] at p
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

/-- Genuine-carrier counterexample to omitting `[Nontrivial V]` from `treewidth_eq_one_of_isTree`:
the `1`-vertex tree `(⊥ : SimpleGraph (Fin 1))` is a tree (`IsTree`), yet has treewidth `0`. -/
theorem counterexample_isTree_fin_one_treewidth_zero :
    (⊥ : SimpleGraph (Fin 1)).IsTree ∧ (⊥ : SimpleGraph (Fin 1)).treewidth = 0 := by
  refine ⟨⟨⟨fun u v ↦ ?_⟩, ?_⟩, treewidth_bot⟩
  · have huv : u = v := Subsingleton.elim u v
    subst huv; exact Reachable.refl _
  · exact treewidth_le_one_iff_isAcyclic.mp (by rw [treewidth_bot]; omega)

/-- The complete graph on `Fin n` has treewidth `n - 1`. -/
theorem treewidth_completeGraph (n : ℕ) : (⊤ : SimpleGraph (Fin n)).treewidth = n - 1 :=
  treewidth_completeGraph_fin n

private lemma isChordal_of_isPerfectElimination_fin {V : Type*} {H : SimpleGraph V}
    {m : ℕ} (σ : Fin m ≃ V) (hσ : H.IsPerfectElimination σ) : H.IsChordal := by
  let _ : Fintype V := Fintype.ofEquiv (Fin m) σ
  have hm : Fintype.card V = m := by simpa using (Fintype.card_congr σ).symm
  let e : Fin (Fintype.card V) ≃ Fin m := finCongr hm
  refine isChordal_iff_exists_isPerfectElimination.mpr ⟨e.trans σ, fun i j k hij hik hjk ↦ ?_⟩
  exact hσ (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hik) (e.injective.ne hjk)

private lemma treewidth_le_two_of_degree_le_two_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v : V, G.degree v ≤ 2) → G.treewidth ≤ 2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn hdeg
    classical
    by_cases hle3 : n ≤ 3
    · have htw := G.treewidth_le_natCard_sub_one
      rw [Nat.card_eq_fintype_card, hn] at htw; omega
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v₀ : V := Classical.arbitrary V
      let S : Set V := {v₀}ᶜ
      have hcardS : Fintype.card S = n - 1 := by
        have h1 : Fintype.card S = Fintype.card V - 1 := by
          simpa [S] using Fintype.card_compl_set ({v₀} : Set V)
        omega
      let G' : SimpleGraph S :=
        { Adj := fun x y ↦ G.Adj x.1 y.1 ∨ (x ≠ y ∧ G.Adj v₀ x.1 ∧ G.Adj v₀ y.1)
          symm := ⟨fun x y h ↦ h.elim (fun h1 ↦ .inl h1.symm)
            (fun ⟨hne, hx, hy⟩ ↦ .inr ⟨hne.symm, hy, hx⟩)⟩
          loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x.1) (fun h2 ↦ h2.1 rfl)⟩ }
      have hdeg' : ∀ x : S, G'.degree x ≤ 2 := fun x ↦ by
        rw [← card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
        by_cases hadj0 : G.Adj v₀ x.1
        · have hsub : (G'.neighborFinset x).map (Function.Embedding.subtype _) ⊆
              ((G.neighborFinset x.1).erase v₀) ∪ ((G.neighborFinset v₀).erase x.1) := by
            intro u hu
            rcases Finset.mem_map.mp hu with ⟨y, hy, rfl⟩
            rw [mem_neighborFinset] at hy
            rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
              mem_neighborFinset, mem_neighborFinset]
            exact hy.elim (fun hy1 ↦ .inl ⟨y.2, hy1⟩)
              (fun ⟨hne, _, hy0⟩ ↦ .inr ⟨Subtype.coe_ne_coe.mpr hne.symm, hy0⟩)
          have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_erase_of_mem ((mem_neighborFinset G x.1 v₀).mpr hadj0.symm),
            Finset.card_erase_of_mem ((mem_neighborFinset G v₀ x.1).mpr hadj0),
            card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard_le
          have := hdeg x.1; have := hdeg v₀; omega
        · have hsub : (G'.neighborFinset x).map (Function.Embedding.subtype _) ⊆
              G.neighborFinset x.1 := fun u hu ↦ by
            rcases Finset.mem_map.mp hu with ⟨y, hy, rfl⟩
            rw [mem_neighborFinset] at hy ⊢
            exact hy.resolve_right (fun h2 ↦ hadj0 h2.2.1)
          exact (Finset.card_le_card hsub).trans
            (by rw [card_neighborFinset_eq_degree]; exact hdeg x.1)
      obtain ⟨H', hG'H', hH'_ch, hH'_cl⟩ :=
        (treewidth_le_iff_exists_isChordal_supergraph (G := G')).mp
          (ih (n - 1) (by omega) G' hcardS hdeg')
      obtain ⟨σ', hσ'⟩ := (isChordal_iff_exists_isPerfectElimination (G := H')).mp hH'_ch
      let H : SimpleGraph V :=
        { Adj := fun u w ↦
            if hu : u = v₀ then G.Adj v₀ w
            else if hw : w = v₀ then G.Adj u v₀
            else H'.Adj ⟨u, hu⟩ ⟨w, hw⟩
          symm := ⟨fun u w h ↦ by
            by_cases hu : u = v₀ <;> by_cases hw : w = v₀
            · subst hu hw; exact h
            · subst hu; simp only [hw, ↓reduceDIte] at h ⊢; exact h.symm
            · subst hw; simp only [hu, ↓reduceDIte] at h ⊢; exact h.symm
            · simp only [hu, hw, ↓reduceDIte] at h ⊢; exact h.symm⟩
          loopless := ⟨fun u h ↦ by
            by_cases hu : u = v₀
            · subst hu; simp only [↓reduceDIte] at h; exact G.loopless.irrefl _ h
            · simp only [hu, ↓reduceDIte] at h; exact H'.loopless.irrefl _ h⟩ }
      have hGH : G ≤ H := fun u w hadj ↦ by
        by_cases hu : u = v₀ <;> by_cases hw : w = v₀
        · subst hu hw; exact (G.loopless.irrefl _ hadj).elim
        · subst hu; simp only [H, ↓reduceDIte]; exact hadj
        · subst hw; simp only [H, hu, ↓reduceDIte]; exact hadj
        · simp only [H, hu, hw, ↓reduceDIte]; exact hG'H' (.inl hadj)
      let eOpt : Option S ≃ V :=
        { toFun := fun o ↦ o.elim v₀ Subtype.val
          invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
          left_inv := fun | none => by simp | some u => by simp [show u.1 ≠ v₀ from u.2]
          right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
      let σ : Fin (Fintype.card S + 1) ≃ V :=
        (finSuccEquiv (Fintype.card S)).trans ((Equiv.optionCongr σ').trans eOpt)
      have hσ0 : σ 0 = v₀ := by simp [σ, eOpt]
      have hσs (r : Fin (Fintype.card S)) : σ r.succ = (σ' r).1 := by simp [σ, eOpt]
      have hσ_peo : H.IsPerfectElimination σ := by
        intro i j k hij hik hjk hadj_j hadj_k
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j' =>
          cases k using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ hik).elim
          | succ k' =>
            have hjk' : j' ≠ k' := fun h ↦ hjk (congrArg Fin.succ h)
            have hj_ne : (σ' j').1 ≠ v₀ := (σ' j').2
            have hk_ne : (σ' k').1 ≠ v₀ := (σ' k').2
            rw [hσs j'] at hadj_j ⊢; rw [hσs k'] at hadj_k ⊢
            simp only [H, hj_ne, hk_ne, ↓reduceDIte]
            cases i using Fin.cases with
            | zero =>
              rw [hσ0] at hadj_j hadj_k
              exact hG'H' (.inr ⟨σ'.injective.ne hjk',
                by simpa only [H, ↓reduceDIte] using hadj_j,
                by simpa only [H, ↓reduceDIte] using hadj_k⟩)
            | succ i' =>
              have hi_ne : (σ' i').1 ≠ v₀ := (σ' i').2
              rw [hσs i'] at hadj_j hadj_k
              exact hσ' (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hik) hjk'
                (by simpa only [H, hi_ne, hj_ne, ↓reduceDIte] using hadj_j)
                (by simpa only [H, hi_ne, hk_ne, ↓reduceDIte] using hadj_k)
      have hH_ch : H.IsChordal := isChordal_of_isPerfectElimination_fin σ hσ_peo
      have hH_cl : H.cliqueNum ≤ 3 := by
        obtain ⟨K, hK⟩ := H.exists_isNClique_cliqueNum
        rw [← hK.card_eq]
        by_cases hv0 : v₀ ∈ K
        · have hsub : K ⊆ insert v₀ (G.neighborFinset v₀) := fun u hu ↦ by
            rw [Finset.mem_insert, mem_neighborFinset]
            by_cases huv : u = v₀
            · exact .inl huv
            · exact .inr (by simpa only [H, ↓reduceDIte] using hK.isClique hv0 hu (Ne.symm huv))
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rw [card_neighborFinset_eq_degree] at hle; have := hdeg v₀; omega
        · let K' : Finset S := Finset.univ.filter (fun x : S ↦ x.1 ∈ K)
          have hK'_cl : H'.IsClique (K' : Set S) := fun a ha b hb hne ↦ by
            have ha_ne : a.1 ≠ v₀ := a.2; have hb_ne : b.1 ≠ v₀ := b.2
            have hadj := hK.isClique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
              (Subtype.coe_ne_coe.mpr hne)
            simpa only [H, ha_ne, hb_ne, ↓reduceDIte] using hadj
          have hK'_map : K'.map (Function.Embedding.subtype _) = K := by
            ext u
            simp only [K', Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
              Finset.mem_filter, Finset.mem_univ, true_and, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨fun (h : u = v₀) ↦ hv0 (h ▸ hu), hu⟩⟩
          rw [← hK'_map, Finset.card_map]
          exact hK'_cl.card_le_cliqueNum.trans hH'_cl
      exact treewidth_le_iff_exists_isChordal_supergraph.mpr ⟨H, hGH, hH_ch, hH_cl⟩

/-- Every finite simple graph `G` in which every vertex has at most `2` neighbors has treewidth at
most `2`. -/
theorem treewidth_le_two_of_ncard_neighborSet_le_two {V : Type*} [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) : G.treewidth ≤ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine treewidth_le_two_of_degree_le_two_aux (Fintype.card V) G rfl fun v ↦ ?_
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  exact hdeg v

/-- Every finite simple graph `G` of maximum degree at most `2` has treewidth at most `2`. -/
theorem treewidth_le_two_of_degree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) : G.treewidth ≤ 2 := by
  refine treewidth_le_two_of_ncard_neighborSet_le_two G fun v ↦ ?_
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
  exact hdeg v

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` on `n` vertices has treewidth `2`. -/
theorem treewidth_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).treewidth = 2 := by
  classical
  apply le_antisymm
  · refine treewidth_le_two_of_degree_le_two (cycleGraph n) fun v ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj
      ((mem_neighborFinset _ v a).mp (hts (by simp)))
      ((mem_neighborFinset _ v b).mp (hts (by simp)))
      ((mem_neighborFinset _ v c).mp (hts (by simp))) with h | h | h
    exacts [hab h, hbc h, hac h.symm]
  · by_contra! hlt
    have hacyc : (cycleGraph n).IsAcyclic := treewidth_le_one_iff_isAcyclic.mp (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact hacyc (cycleGraph.cycle m) cycleGraph.isCycle_cycle

/-! ### 2. $k$-Trees, Partial $k$-Trees, and Treewidth Equivalence (Defs. 2.6–2.7, Theorem 2.8) -/

/-- A finite simple graph `H` on vertex type `V` is a $k$-tree if `V` has at least `k + 1`
vertices and there exists a construction order `e : Fin (Fintype.card V) ≃ V` such that:
1. the initial `k + 1` vertices `{e i | i.val < k + 1}` form a clique in `H`, and
2. for every subsequent index `i` with `k + 1 ≤ i.val`, the set of earlier neighbors
   `{j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}` has cardinality `k` and its image
   under `e` is a clique in `H`. -/
def IsKTree (k : ℕ) {V : Type*} [Fintype V] (H : SimpleGraph V) : Prop :=
  k + 1 ≤ Fintype.card V ∧
  ∃ e : Fin (Fintype.card V) ≃ V,
    (∀ i j : Fin (Fintype.card V), i.val < k + 1 → j.val < k + 1 → i ≠ j → H.Adj (e i) (e j)) ∧
    (∀ i : Fin (Fintype.card V), k + 1 ≤ i.val →
      {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}.ncard = k ∧
      ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
        H.Adj (e i) (e j₁) → H.Adj (e i) (e j₂) → H.Adj (e j₁) (e j₂))

/-- Definitional unfolding of `IsKTree`. -/
theorem isKTree_def (k : ℕ) {V : Type*} [Fintype V] (H : SimpleGraph V) :
    IsKTree k H = (k + 1 ≤ Fintype.card V ∧ ∃ e : Fin (Fintype.card V) ≃ V,
      (∀ i j : Fin (Fintype.card V), i.val < k + 1 → j.val < k + 1 → i ≠ j → H.Adj (e i) (e j)) ∧
      (∀ i : Fin (Fintype.card V), k + 1 ≤ i.val →
        {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}.ncard = k ∧
        ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
          H.Adj (e i) (e j₁) → H.Adj (e i) (e j₂) → H.Adj (e j₁) (e j₂))) := by rfl

/-- Logical characterization of `IsKTree`. -/
@[grind =]
theorem isKTree_iff {k : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V} :
    IsKTree k H ↔ k + 1 ≤ Fintype.card V ∧ ∃ e : Fin (Fintype.card V) ≃ V,
      (∀ i j : Fin (Fintype.card V), i.val < k + 1 → j.val < k + 1 → i ≠ j → H.Adj (e i) (e j)) ∧
      (∀ i : Fin (Fintype.card V), k + 1 ≤ i.val →
        {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}.ncard = k ∧
        ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
          H.Adj (e i) (e j₁) → H.Adj (e i) (e j₂) → H.Adj (e j₁) (e j₂)) := by rfl

/-- Every $k$-tree on `V` has at least `k + 1` vertices. -/
theorem IsKTree.card_ge {k : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hH : IsKTree k H) : k + 1 ≤ Fintype.card V := hH.1

/-- The complete graph on `Fin (k + 1)` is a $k$-tree. -/
theorem isKTree_top_fin (k : ℕ) : IsKTree k (⊤ : SimpleGraph (Fin (k + 1))) := by
  refine ⟨by simp, finCongr (Fintype.card_fin (k + 1)), fun _ _ _ _ hne ↦ ?_, fun i hi ↦ ?_⟩
  · exact (finCongr (Fintype.card_fin (k + 1))).injective.ne hne
  · have hlt : i.val < k + 1 := i.isLt.trans_le (by simp); omega

/-- A finite simple graph `G` is a partial $k$-tree if `G` is a spanning subgraph (`G ≤ H`) of
some $k$-tree `H` on the same vertex type `V`. -/
def IsPartialKTree (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, G ≤ H ∧ IsKTree k H

/-- Definitional unfolding of `IsPartialKTree`. -/
theorem isPartialKTree_def (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsPartialKTree k G = ∃ H : SimpleGraph V, G ≤ H ∧ IsKTree k H := by rfl

/-- Logical characterization of `IsPartialKTree`. -/
@[grind =]
theorem isPartialKTree_iff {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsPartialKTree k G ↔ ∃ H : SimpleGraph V, G ≤ H ∧ IsKTree k H := by rfl

/-- Every partial $k$-tree on `V` has at least `k + 1` vertices. -/
theorem IsPartialKTree.card_ge {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPartialKTree k G) : k + 1 ≤ Fintype.card V :=
  let ⟨_, _, hH⟩ := hG; hH.card_ge

/-- Unpacks a construction ordering `e : Fin (Fintype.card V) ≃ V` of a $k$-tree `H`: in addition
to the initial `(k + 1)`-clique and the exact cardinality `k` of earlier neighbors for
`k + 1 ≤ i.val`, for every `i : Fin (Fintype.card V)` the earlier neighbors of `e i` form a clique
in `H` of cardinality at most `k`. -/
theorem IsKTree.exists_construction_order {k : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hH : IsKTree k H) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      (∀ i j : Fin (Fintype.card V), i.val < k + 1 → j.val < k + 1 → i ≠ j → H.Adj (e i) (e j)) ∧
      (∀ i : Fin (Fintype.card V), k + 1 ≤ i.val →
        {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}.ncard = k) ∧
      (∀ i : Fin (Fintype.card V),
        {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}.ncard ≤ k) ∧
      (∀ i j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
        H.Adj (e i) (e j₁) → H.Adj (e i) (e j₂) → H.Adj (e j₁) (e j₂)) := by
  rcases hH with ⟨_, e, hinit, hstep⟩
  refine ⟨e, hinit, fun i hi ↦ (hstep i hi).1, fun i ↦ ?_, fun i j₁ j₂ hj₁ hj₂ hne ha₁ ha₂ ↦ ?_⟩
  · by_cases hi : k + 1 ≤ i.val
    · exact le_of_eq (hstep i hi).1
    · have hsub : {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)} ⊆
          {j : Fin (Fintype.card V) | j < i} := fun _ h ↦ h.1
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      let f : {j : Fin (Fintype.card V) | j < i} → Fin i.val := fun j ↦ ⟨j.1.val, j.2⟩
      have hfinj : Function.Injective f := fun a b h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
      have hcard_lt : {j : Fin (Fintype.card V) | j < i}.ncard ≤ i.val := by
        classical
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact (Fintype.card_le_of_injective f hfinj).trans (by simp)
      omega
  · by_cases hi : k + 1 ≤ i.val
    · exact (hstep i hi).2 j₁ j₂ hj₁ hj₂ hne ha₁ ha₂
    · exact hinit j₁ j₂ (by omega) (by omega) hne

/-- In a `2`-tree `H` with construction order `e : Fin (Fintype.card V) ≃ V`, for every index `i`
with `2 ≤ i.val`, there exist two distinct earlier indices `j₁ < i` and `j₂ < i` such that
`H.Adj (e j₁) (e j₂)` and the earlier neighbors of `e i` are precisely `e j₁` and `e j₂`. -/
theorem IsKTree.exists_two_earlier_neighbors {V : Type*} [Fintype V] {H : SimpleGraph V}
    {e : Fin (Fintype.card V) ≃ V}
    (hinit : ∀ i j : Fin (Fintype.card V), i.val < 3 → j.val < 3 → i ≠ j → H.Adj (e i) (e j))
    (hcard : ∀ i : Fin (Fintype.card V), 3 ≤ i.val →
      {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}.ncard = 2)
    (hcl : ∀ i j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
      H.Adj (e i) (e j₁) → H.Adj (e i) (e j₂) → H.Adj (e j₁) (e j₂))
    (i : Fin (Fintype.card V)) (hi : 2 ≤ i.val) :
    ∃ j₁ j₂ : Fin (Fintype.card V), j₁ < i ∧ j₂ < i ∧ j₁ ≠ j₂ ∧ H.Adj (e j₁) (e j₂) ∧
      ∀ j : Fin (Fintype.card V), j < i → (H.Adj (e i) (e j) ↔ j = j₁ ∨ j = j₂) := by
  by_cases hi3 : 3 ≤ i.val
  · obtain ⟨j₁, j₂, hne, hset⟩ := Set.ncard_eq_two.mp (hcard i hi3)
    have hj₁_mem : j₁ ∈ {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)} := by rw [hset]; simp
    have hj₂_mem : j₂ ∈ {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)} := by rw [hset]; simp
    refine ⟨j₁, j₂, hj₁_mem.1, hj₂_mem.1, hne,
      hcl i j₁ j₂ hj₁_mem.1 hj₂_mem.1 hne hj₁_mem.2 hj₂_mem.2, fun j hj ↦ ?_⟩
    have hmem_iff : j ∈ {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)} ↔
        j = j₁ ∨ j = j₂ := by rw [hset]; simp
    exact ⟨fun hadj ↦ hmem_iff.mp ⟨hj, hadj⟩, fun hor ↦ (hmem_iff.mpr hor).2⟩
  · have hi_eq : i.val = 2 := by omega
    have hn : 2 < Fintype.card V := hi_eq ▸ i.isLt
    let j₁ : Fin (Fintype.card V) := ⟨0, by omega⟩
    let j₂ : Fin (Fintype.card V) := ⟨1, by omega⟩
    have hne : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; simp [j₁, j₂] at this
    refine ⟨j₁, j₂, Fin.lt_def.mpr (by simp [j₁, hi_eq]), Fin.lt_def.mpr (by simp [j₂, hi_eq]),
      hne, hinit j₁ j₂ (by simp [j₁]) (by simp [j₂]) hne, fun j hj ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
    · have := Fin.lt_def.mp hj
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
      exacts [.inl (Fin.ext h0), .inr (Fin.ext h1)]
    · have := Fin.lt_def.mp hj; exact hinit i j (by omega) (by omega) (ne_of_gt hj)

/-- Every partial $k$-tree has treewidth at most `k`. -/
theorem IsPartialKTree.treewidth_le {V : Type*} [Fintype V] {k : ℕ} {G : SimpleGraph V}
    (hG : IsPartialKTree k G) : G.treewidth ≤ k := by
  classical
  rcases hG with ⟨H, hGH, hH⟩
  obtain ⟨e, _, _, hncard_le, hcl⟩ := hH.exists_construction_order
  let σ : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans e
  have hσ_peo : H.IsPerfectElimination σ := fun r s t hrs hrt hst hadj_s hadj_t ↦
    hcl (Fin.rev r) (Fin.rev s) (Fin.rev t)
      (Fin.rev_lt_rev.mpr hrs) (Fin.rev_lt_rev.mpr hrt) (Fin.rev_injective.ne hst) hadj_s hadj_t
  have hH_ch : H.IsChordal := isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, hσ_peo⟩
  have hH_cl : H.cliqueNum ≤ k + 1 := by
    obtain ⟨K, hK⟩ := H.exists_isNClique_cliqueNum
    rw [← hK.card_eq, ← Finset.card_map e.symm.toEmbedding]
    set K' : Finset (Fin (Fintype.card V)) := K.map e.symm.toEmbedding
    by_cases hK'ne : K'.Nonempty
    · let i : Fin (Fintype.card V) := K'.max' hK'ne
      have hi_mem : i ∈ K' := K'.max'_mem hK'ne
      have hsub : (K'.erase i : Set (Fin (Fintype.card V))) ⊆
          {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)} := fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_erase] at hj
        rcases Finset.mem_map.mp hi_mem with ⟨u, huK, hu_eq⟩
        rcases Finset.mem_map.mp hj.2 with ⟨v, hvK, hv_eq⟩
        have hue : e i = u := by rw [← hu_eq]; exact Equiv.apply_symm_apply e u
        have hve : e j = v := by rw [← hv_eq]; exact Equiv.apply_symm_apply e v
        refine ⟨lt_of_le_of_ne (K'.le_max' j hj.2) hj.1, ?_⟩
        rw [hue, hve]
        exact hK.isClique huK hvK (by rw [← hue, ← hve]; exact e.injective.ne hj.1.symm)
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hncard_le i)
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hi_mem] at hle
      have := Finset.card_pos.mpr hK'ne; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hK'ne, Finset.card_empty]; omega
  exact treewidth_le_iff_exists_isChordal_supergraph.mpr ⟨H, hGH, hH_ch, hH_cl⟩

/-- Every $k$-tree has treewidth exactly `k`. -/
theorem IsKTree.treewidth_eq {V : Type*} [Fintype V] {k : ℕ} {H : SimpleGraph V}
    (hH : IsKTree k H) : H.treewidth = k := by
  classical
  apply le_antisymm (IsPartialKTree.treewidth_le ⟨H, le_rfl, hH⟩)
  obtain ⟨hcard, e, hinit, _⟩ := hH
  let emb : Fin (k + 1) ↪ V := (Fin.castLEEmb hcard).trans e.toEmbedding
  let s : Finset V := Finset.univ.map emb
  have hs_cl : H.IsClique (s : Set V) := fun u hu v hv hne ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
    exact hinit (Fin.castLE hcard a) (Fin.castLE hcard b) a.isLt b.isLt
      ((Fin.castLEEmb hcard).injective.ne fun h ↦ hne (congrArg emb h))
  have hle := H.hasTreewidthLe_treewidth.card_le_of_isClique hs_cl
  simp only [s, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Every $k$-tree with `1 ≤ k` is connected. -/
theorem IsKTree.connected {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k) {H : SimpleGraph V}
    (hH : IsKTree k H) : H.Connected := by
  obtain ⟨hcard, e, hinit, hstep⟩ := hH
  have h0_lt : 0 < Fintype.card V := by omega
  let i₀ : Fin (Fintype.card V) := ⟨0, h0_lt⟩
  have hi₀_val : i₀.val = 0 := rfl
  have hreach : ∀ m : ℕ, ∀ i : Fin (Fintype.card V), i.val = m → H.Reachable (e i₀) (e i) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i him
      by_cases hi0 : m = 0
      · have hi_eq : i = i₀ := Fin.ext (by omega)
        subst hi_eq; exact Reachable.refl _
      · by_cases hik : m < k + 1
        · exact Adj.reachable (hinit i₀ i (by omega) (by omega) (Fin.ne_of_val_ne (by omega)))
        · obtain ⟨j, hj⟩ : {j : Fin (Fintype.card V) | j < i ∧ H.Adj (e i) (e j)}.Nonempty :=
            Set.nonempty_of_ncard_ne_zero (by rw [(hstep i (by omega)).1]; omega)
          exact (ih j.val (by rw [← him]; exact Fin.lt_def.mp hj.1) j rfl).trans hj.2.symm.reachable
  have hne : Nonempty V := ⟨e i₀⟩
  refine ⟨fun u v ↦ ?_⟩
  have hu : H.Reachable (e i₀) u := e.apply_symm_apply u ▸ hreach _ (e.symm u) rfl
  have hv : H.Reachable (e i₀) v := e.apply_symm_apply v ▸ hreach _ (e.symm v) rfl
  exact hu.symm.trans hv

private lemma exists_kTree_supergraph_on_fin {n k : ℕ} (H₁ : SimpleGraph (Fin n))
    (hpeo : ∀ i j₁ j₂ : Fin n, j₁ < i → j₂ < i → j₁ ≠ j₂ →
      H₁.Adj i j₁ → H₁.Adj i j₂ → H₁.Adj j₁ j₂)
    (hdeg : ∀ i : Fin n, {j : Fin n | j < i ∧ H₁.Adj i j}.ncard ≤ k) :
    ∀ m : ℕ, m ≤ n →
      ∃ Gm : SimpleGraph (Fin n),
        H₁ ≤ Gm ∧
        (∀ a b : Fin n, m ≤ a.val → b < a → (Gm.Adj a b ↔ H₁.Adj a b)) ∧
        (∀ a b : Fin n, a.val < m → b.val < m → a.val < k + 1 → b.val < k + 1 →
          a ≠ b → Gm.Adj a b) ∧
        (∀ a : Fin n, a.val < m → k + 1 ≤ a.val →
          {b : Fin n | b < a ∧ Gm.Adj a b}.ncard = k ∧
          ∀ b₁ b₂ : Fin n, b₁ < a → b₂ < a → b₁ ≠ b₂ →
            Gm.Adj a b₁ → Gm.Adj a b₂ → Gm.Adj b₁ b₂) := by
  intro m; induction m with
  | zero =>
    exact fun _ ↦ ⟨H₁, le_rfl, fun _ _ _ _ ↦ Iff.rfl, fun _ _ ha ↦ (Nat.not_lt_zero _ ha).elim,
      fun _ ha ↦ (Nat.not_lt_zero _ ha).elim⟩
  | succ m ih =>
    intro hm
    classical
    obtain ⟨Gm, hle, hunmod, hinit, hstep⟩ := ih (by omega)
    let i : Fin n := ⟨m, hm⟩
    let N : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j < i ∧ H₁.Adj i j)
    have hN_coe : (N : Set (Fin n)) = {j : Fin n | j < i ∧ H₁.Adj i j} := by ext j; simp [N]
    have hN_card : N.card ≤ k := by rw [← Set.ncard_coe_finset, hN_coe]; exact hdeg i
    have hN_cl : ∀ j₁ ∈ N, ∀ j₂ ∈ N, j₁ ≠ j₂ → Gm.Adj j₁ j₂ := fun j₁ hj₁ j₂ hj₂ hne ↦ by
      rw [Finset.mem_filter] at hj₁ hj₂
      exact hle (hpeo i j₁ j₂ hj₁.2.1 hj₂.2.1 hne hj₁.2.2 hj₂.2.2)
    have hexS : ∃ S : Finset (Fin n),
        (∀ j ∈ S, j < i) ∧ N ⊆ S ∧
        (∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Gm.Adj j₁ j₂) ∧
        (m < k + 1 → S = Finset.univ.filter (fun j : Fin n ↦ j < i)) ∧
        (k + 1 ≤ m → S.card = k) := by
      by_cases hmk : m < k + 1
      · let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j < i)
        refine ⟨S, fun j hj ↦ (Finset.mem_filter.mp hj).2,
          fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩,
          fun j₁ hj₁ j₂ hj₂ hne ↦ ?_, fun _ ↦ rfl, fun hge ↦ absurd hge (by omega)⟩
        have hj₁_lt : j₁.val < m := Fin.lt_def.mp (Finset.mem_filter.mp hj₁).2
        have hj₂_lt : j₂.val < m := Fin.lt_def.mp (Finset.mem_filter.mp hj₂).2
        exact hinit j₁ j₂ hj₁_lt hj₂_lt (by omega) (by omega) hne
      · have hkm : k + 1 ≤ m := by omega
        have hexK : ∃ K : Finset (Fin n),
            (∀ j ∈ K, j < i) ∧ N ⊆ K ∧ K.card = k + 1 ∧
            (∀ j₁ ∈ K, ∀ j₂ ∈ K, j₁ ≠ j₂ → Gm.Adj j₁ j₂) := by
          by_cases hN_small : ∀ j ∈ N, j.val < k + 1
          · let emb : Fin (k + 1) ↪ Fin n :=
              ⟨fun r ↦ ⟨r.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
            let K : Finset (Fin n) := Finset.univ.map emb
            have hmemK (j : Fin n) : j ∈ K ↔ j.val < k + 1 := by
              simp only [K, Finset.mem_map, Finset.mem_univ, true_and, emb]
              exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩⟩
            refine ⟨K, fun j hj ↦ Fin.lt_def.mpr (by
                change j.val < m; have := (hmemK j).mp hj; omega),
              fun j hj ↦ (hmemK j).mpr (hN_small j hj), by simp [K], fun j₁ hj₁ j₂ hj₂ hne ↦ ?_⟩
            have hj₁' : j₁.val < k + 1 := (hmemK j₁).mp hj₁
            have hj₂' : j₂.val < k + 1 := (hmemK j₂).mp hj₂
            exact hinit j₁ j₂ (by omega) (by omega) hj₁' hj₂' hne
          · push Not at hN_small
            rcases hN_small with ⟨j₀, hj₀N, hj₀_ge⟩
            have hNne : N.Nonempty := ⟨j₀, hj₀N⟩
            let p : Fin n := N.max' hNne
            have hpN : p ∈ N := N.max'_mem hNne
            have hp_lt : p < i := (Finset.mem_filter.mp hpN).2.1
            have hp_ge : k + 1 ≤ p.val := le_trans hj₀_ge (Fin.le_def.mp (N.le_max' j₀ hj₀N))
            have hp_step := hstep p (Fin.lt_def.mp hp_lt) hp_ge
            let Sp : Finset (Fin n) := Finset.univ.filter (fun b : Fin n ↦ b < p ∧ Gm.Adj p b)
            have hSp_coe : (Sp : Set (Fin n)) = {b : Fin n | b < p ∧ Gm.Adj p b} := by
              ext b; simp [Sp]
            have hSp_card : Sp.card = k := by rw [← Set.ncard_coe_finset, hSp_coe]; exact hp_step.1
            have hp_notMem : p ∉ Sp := fun h ↦ lt_irrefl p (Finset.mem_filter.mp h).2.1
            refine ⟨insert p Sp, fun j hj ↦ ?_, fun j hj ↦ ?_,
              by rw [Finset.card_insert_of_notMem hp_notMem, hSp_card],
              fun j₁ hj₁ j₂ hj₂ hne ↦ ?_⟩
            · rcases Finset.mem_insert.mp hj with rfl | hjSp
              exacts [hp_lt, lt_trans (Finset.mem_filter.mp hjSp).2.1 hp_lt]
            · rw [Finset.mem_insert]
              by_cases hjp : j = p
              · exact .inl hjp
              · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  lt_of_le_of_ne (N.le_max' j hj) hjp, hN_cl p hpN j hj (Ne.symm hjp)⟩)
            · rcases Finset.mem_insert.mp hj₁ with rfl | hj₁Sp <;>
                rcases Finset.mem_insert.mp hj₂ with rfl | hj₂Sp
              · exact (hne rfl).elim
              · exact (Finset.mem_filter.mp hj₂Sp).2.2
              · exact ((Finset.mem_filter.mp hj₁Sp).2.2).symm
              · exact hp_step.2 j₁ j₂ (Finset.mem_filter.mp hj₁Sp).2.1
                  (Finset.mem_filter.mp hj₂Sp).2.1 hne
                  (Finset.mem_filter.mp hj₁Sp).2.2 (Finset.mem_filter.mp hj₂Sp).2.2
        obtain ⟨K, hK_lt, hNK, hK_card, hK_cl⟩ := hexK
        have hcard_sdiff : k - N.card ≤ (K \ N).card := by
          rw [Finset.card_sdiff_of_subset hNK, hK_card]; omega
        obtain ⟨T, hTK, hT_card⟩ := Finset.exists_subset_card_eq hcard_sdiff
        let S : Finset (Fin n) := N ∪ T
        have hSK : S ⊆ K := Finset.union_subset hNK (hTK.trans Finset.sdiff_subset)
        have hS_card : S.card = k := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTK), hT_card]; omega
        refine ⟨S, fun j hj ↦ hK_lt j (hSK hj), Finset.subset_union_left,
          fun j₁ hj₁ j₂ hj₂ hne ↦ hK_cl j₁ (hSK hj₁) j₂ (hSK hj₂) hne,
          fun hlt ↦ absurd hlt (by omega), fun _ ↦ hS_card⟩
    obtain ⟨S, hS_lt, hNS, hS_cl, hS_init, hS_card⟩ := hexS
    let Gm1 : SimpleGraph (Fin n) :=
      { Adj := fun a b ↦
          (a = i ∧ b ∈ S) ∨ (b = i ∧ a ∈ S) ∨
            (¬ (a = i ∧ b < i) ∧ ¬ (b = i ∧ a < i) ∧ Gm.Adj a b)
        symm := ⟨fun a b h ↦ by
          rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨h1, h2, hadj⟩
          exacts [.inr (.inl ⟨ha, hb⟩), .inl ⟨hb, ha⟩, .inr (.inr ⟨h2, h1, hadj.symm⟩)]⟩
        loopless := ⟨fun a h ↦ by
          rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨_, _, hadj⟩
          exacts [lt_irrefl i (hS_lt i ha), lt_irrefl i (hS_lt i ha), Gm.loopless.irrefl a hadj]⟩ }
    have hGm1_lt {a b : Fin n} (ha : a < i) (hb : b < i) : Gm1.Adj a b ↔ Gm.Adj a b :=
      ⟨fun h ↦ by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hadj⟩
          exacts [(ne_of_lt ha rfl).elim, (ne_of_lt hb rfl).elim, hadj],
        fun hadj ↦ .inr (.inr ⟨fun h ↦ ne_of_lt ha h.1, fun h ↦ ne_of_lt hb h.1, hadj⟩)⟩
    have hGm1_i {b : Fin n} (hb : b < i) : Gm1.Adj i b ↔ b ∈ S :=
      ⟨fun h ↦ by
          rcases h with ⟨_, hbS⟩ | ⟨rfl, _⟩ | ⟨h1, _, _⟩
          exacts [hbS, (ne_of_lt hb rfl).elim, (h1 ⟨rfl, hb⟩).elim],
        fun hbS ↦ .inl ⟨rfl, hbS⟩⟩
    refine ⟨Gm1, fun a b hadj ↦ ?_, fun a b ha hb ↦ ?_, fun a b ha hb hak hbk hne ↦ ?_,
      fun a ha hak ↦ ?_⟩
    · by_cases h1 : a = i ∧ b < i
      · exact .inl ⟨h1.1, hNS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2, h1.1 ▸ hadj⟩)⟩
      · by_cases h2 : b = i ∧ a < i
        · exact .inr (.inl ⟨h2.1,
            hNS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2, (h2.1 ▸ hadj).symm⟩)⟩)
        · exact .inr (.inr ⟨h1, h2, hle hadj⟩)
    · have hai : a ≠ i := fun h ↦ by have : a.val = m := congrArg Fin.val h; omega
      have hna_lt : ¬ a < i := by change ¬ a.val < m; omega
      refine ⟨fun h ↦ ?_, fun hadj ↦ .inr (.inr ⟨fun h ↦ hai h.1, fun h ↦ hna_lt h.2,
        (hunmod a b (by omega) hb).mpr hadj⟩)⟩
      rcases h with ⟨rfl, _⟩ | ⟨_, haS⟩ | ⟨_, _, hadj⟩
      exacts [(hai rfl).elim, (hna_lt (hS_lt a haS)).elim, (hunmod a b (by omega) hb).mp hadj]
    · rcases (show a.val < m ∨ a = i by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | h
          exacts [.inl h, .inr (Fin.ext h)]) with ham | rfl <;>
        rcases (show b.val < m ∨ b = i by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h | h
          exacts [.inl h, .inr (Fin.ext h)]) with hbm | rfl
      · rw [hGm1_lt (Fin.lt_def.mpr ham) (Fin.lt_def.mpr hbm)]; exact hinit a b ham hbm hak hbk hne
      · have hal : a < i := Fin.lt_def.mpr ham
        rw [adj_comm, hGm1_i hal, hS_init hbk]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal⟩
      · have hbl : b < i := Fin.lt_def.mpr hbm
        rw [hGm1_i hbl, hS_init hak]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl⟩
      · exact (hne rfl).elim
    · rcases (show a.val < m ∨ a = i by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | h
          exacts [.inl h, .inr (Fin.ext h)]) with ham | rfl
      · have hal : a < i := Fin.lt_def.mpr ham
        have hset : {b : Fin n | b < a ∧ Gm1.Adj a b} = {b : Fin n | b < a ∧ Gm.Adj a b} := by
          ext b; simp only [Set.mem_ofPred_eq]
          exact and_congr_right fun hba ↦ hGm1_lt hal (lt_trans hba hal)
        rw [hset]
        refine ⟨(hstep a ham hak).1, fun b₁ b₂ hb₁ hb₂ hne ha₁ ha₂ ↦ ?_⟩
        rw [hGm1_lt hal (lt_trans hb₁ hal)] at ha₁; rw [hGm1_lt hal (lt_trans hb₂ hal)] at ha₂
        rw [hGm1_lt (lt_trans hb₁ hal) (lt_trans hb₂ hal)]
        exact (hstep a ham hak).2 b₁ b₂ hb₁ hb₂ hne ha₁ ha₂
      · have hset : {b : Fin n | b < i ∧ Gm1.Adj i b} = (S : Set (Fin n)) := by
          ext b; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
          exact ⟨fun ⟨hbi, hadj⟩ ↦ (hGm1_i hbi).mp hadj,
            fun hbS ↦ ⟨hS_lt b hbS, (hGm1_i (hS_lt b hbS)).mpr hbS⟩⟩
        rw [hset, Set.ncard_coe_finset]
        refine ⟨hS_card hak, fun b₁ b₂ hb₁ hb₂ hne ha₁ ha₂ ↦ ?_⟩
        rw [hGm1_i hb₁] at ha₁; rw [hGm1_i hb₂] at ha₂; rw [hGm1_lt hb₁ hb₂]
        exact hS_cl b₁ ha₁ b₂ ha₂ hne

private lemma exists_isKTree_supergraph {V : Type*} [Fintype V] {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card V) {G : SimpleGraph V} (hG : G.treewidth ≤ k) :
    ∃ (e : Fin (Fintype.card V) ≃ V) (Gn : SimpleGraph (Fin (Fintype.card V))),
      G ≤ Gn.comap e.symm ∧ IsKTree k (Gn.comap e.symm) ∧ IsKTree k Gn := by
  classical
  obtain ⟨H₀, hGH₀, hH₀_ch, hH₀_cl⟩ :=
    (treewidth_le_iff_exists_isChordal_supergraph (G := G)).mp hG
  obtain ⟨σ, hσ⟩ := (isChordal_iff_exists_isPerfectElimination (G := H₀)).mp hH₀_ch
  let n := Fintype.card V
  let e : Fin n ≃ V := Fin.revPerm.trans σ
  let H₁ : SimpleGraph (Fin n) := H₀.comap e
  have hpeo : ∀ i j₁ j₂ : Fin n, j₁ < i → j₂ < i → j₁ ≠ j₂ →
      H₁.Adj i j₁ → H₁.Adj i j₂ → H₁.Adj j₁ j₂ := fun i j₁ j₂ hj₁ hj₂ hne ha₁ ha₂ ↦ by
    have hadj := hσ (Fin.rev_lt_rev.mpr hj₁) (Fin.rev_lt_rev.mpr hj₂) (Fin.rev_injective.ne hne)
      (by simpa [H₁, e] using ha₁) (by simpa [H₁, e] using ha₂)
    simpa [H₁, e] using hadj
  have hdeg : ∀ i : Fin n, {j : Fin n | j < i ∧ H₁.Adj i j}.ncard ≤ k := fun i ↦ by
    let Ni : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j < i ∧ H₁.Adj i j)
    have hNi_coe : (Ni : Set (Fin n)) = {j : Fin n | j < i ∧ H₁.Adj i j} := by ext j; simp [Ni]
    rw [← hNi_coe, Set.ncard_coe_finset]
    have hi_not : i ∉ Ni := fun h ↦ lt_irrefl i (Finset.mem_filter.mp h).2.1
    let K : Finset V := (insert i Ni).map e.toEmbedding
    have hK_cl : H₀.IsClique (K : Set V) := fun u hu v hv hne ↦ by
      rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h ↦ hne (congrArg e h)
      rcases Finset.mem_insert.mp ha with rfl | haN <;>
        rcases Finset.mem_insert.mp hb with rfl | hbN
      · exact (hab rfl).elim
      · exact (Finset.mem_filter.mp hbN).2.2
      · exact ((Finset.mem_filter.mp haN).2.2).symm
      · exact hpeo i a b (Finset.mem_filter.mp haN).2.1 (Finset.mem_filter.mp hbN).2.1 hab
          (Finset.mem_filter.mp haN).2.2 (Finset.mem_filter.mp hbN).2.2
    have hle := hK_cl.card_le_cliqueNum.trans hH₀_cl
    rw [Finset.card_map, Finset.card_insert_of_notMem hi_not] at hle; omega
  obtain ⟨Gn, hH₁Gn, _, hinit, hstep⟩ := exists_kTree_supergraph_on_fin H₁ hpeo hdeg n le_rfl
  let fc : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  refine ⟨e, Gn, fun u v hadj ↦ hH₁Gn (by
      change H₀.Adj (e (e.symm u)) (e (e.symm v))
      rw [e.apply_symm_apply, e.apply_symm_apply]; exact hGH₀ hadj),
    ⟨hcard, e, fun i j hi hj hne ↦ ?_, fun i hi ↦ ?_⟩,
    ⟨by simpa using hcard, fc, fun i j hi hj hne ↦ ?_, fun i hi ↦ ?_⟩⟩
  · simp only [comap_adj, Equiv.symm_apply_apply]; exact hinit i j i.isLt j.isLt hi hj hne
  · have hset : {j : Fin n | j < i ∧ (Gn.comap e.symm).Adj (e i) (e j)} =
        {b : Fin n | b < i ∧ Gn.Adj i b} := by
      ext j; simp only [Set.mem_ofPred_eq, comap_adj, Equiv.symm_apply_apply]
    rw [hset]
    refine ⟨(hstep i i.isLt hi).1, fun j₁ j₂ hj₁ hj₂ hne ha₁ ha₂ ↦ ?_⟩
    simp only [comap_adj, Equiv.symm_apply_apply] at ha₁ ha₂ ⊢
    exact (hstep i i.isLt hi).2 j₁ j₂ hj₁ hj₂ hne ha₁ ha₂
  · exact hinit (fc i) (fc j) (fc i).isLt (fc j).isLt hi hj (fc.injective.ne hne)
  · have hbij : Set.BijOn fc {j | j < i ∧ Gn.Adj (fc i) (fc j)}
        {b | b < fc i ∧ Gn.Adj (fc i) b} :=
      ⟨fun _ hj ↦ ⟨Fin.lt_def.mpr (Fin.lt_def.mp hj.1), hj.2⟩, fc.injective.injOn,
        fun b hb ↦ ⟨fc.symm b, ⟨Fin.lt_def.mpr (Fin.lt_def.mp hb.1),
          by simpa [fc.apply_symm_apply] using hb.2⟩, fc.apply_symm_apply b⟩⟩
    exact ⟨hbij.ncard_eq.trans (hstep (fc i) (fc i).isLt hi).1,
      fun j₁ j₂ hj₁ hj₂ hne ↦ (hstep (fc i) (fc i).isLt hi).2 (fc j₁) (fc j₂)
        (Fin.lt_def.mpr (Fin.lt_def.mp hj₁)) (Fin.lt_def.mpr (Fin.lt_def.mp hj₂))
        (fc.injective.ne hne)⟩

/-- For any finite simple graph `G` on `V` with `k + 1 ≤ Fintype.card V`, `G.treewidth ≤ k` if
and only if `G` is a spanning partial $k$-tree on `V` (`IsPartialKTree k G`). -/
theorem treewidth_le_iff_isPartialKTree {V : Type*} [Fintype V] {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card V) {G : SimpleGraph V} :
    G.treewidth ≤ k ↔ IsPartialKTree k G :=
  ⟨fun hG ↦
      let ⟨e, Gn, hGH, hH, _⟩ := exists_isKTree_supergraph hcard hG
      ⟨Gn.comap e.symm, hGH, hH⟩,
    IsPartialKTree.treewidth_le⟩

private lemma hasTreewidthLe_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ι : V ↪ W) (hadj : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (ι u) (ι v)) {k : ℕ}
    (hH : H.HasTreewidthLe k) : G.HasTreewidthLe k := by
  obtain ⟨m, T, B, hTD, hwidth⟩ := hasTreewidthLe_iff.mp hH
  obtain ⟨hT, hcov, hedge, hconn⟩ := isTreeDecomposition_iff.mp hTD
  refine hasTreewidthLe_iff.mpr ⟨m, T, fun t ↦ ι ⁻¹' (B t),
    isTreeDecompositionOfWidthLe_iff.mpr ⟨isTreeDecomposition_iff.mpr ⟨hT, ?_,
      fun _ _ huv ↦ hedge (hadj huv), fun v ↦ hconn (ι v)⟩, fun t ↦ ?_⟩⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (ι v))
  · refine ⟨(hwidth t).1.preimage ι.injective.injOn, ?_⟩
    calc (ι ⁻¹' B t).ncard
        = (ι '' (ι ⁻¹' B t)).ncard := (Set.ncard_image_of_injective _ ι.injective).symm
      _ ≤ (B t).ncard := Set.ncard_le_ncard (Set.image_preimage_subset ι (B t)) (hwidth t).1
      _ ≤ k + 1 := (hwidth t).2

/-- Unconditional embedded-subgraph characterization of bounded treewidth: for any finite vertex
type `V`, any `k : ℕ`, and any simple graph `G : SimpleGraph V`, `G.treewidth ≤ k` if and only if
`G` embeds as a subgraph into some $k$-tree `H` on `Fin n`. -/
theorem treewidth_le_iff_exists_isKTree_embedding {V : Type*} [Finite V] {k : ℕ}
    {G : SimpleGraph V} :
    G.treewidth ≤ k ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (ι : V ↪ Fin n),
        IsKTree k H ∧ ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (ι u) (ι v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG ↦ ?_, fun ⟨_, H, ι, hH, hadj⟩ ↦ treewidth_le_iff.mpr
    (hasTreewidthLe_of_embedding ι hadj (treewidth_le_iff.mp (le_of_eq hH.treewidth_eq)))⟩
  by_cases hcard : k + 1 ≤ Fintype.card V
  · obtain ⟨e, Gn, hGH, _, hGn⟩ := exists_isKTree_supergraph hcard hG
    exact ⟨Fintype.card V, Gn, e.symm.toEmbedding, hGn, fun _ _ hadj ↦ hGH hadj⟩
  · have hle : Fintype.card V ≤ k + 1 := by omega
    let ι : V ↪ Fin (k + 1) := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hle)
    exact ⟨k + 1, ⊤, ι, isKTree_top_fin k, fun _ _ hadj ↦ ι.injective.ne (G.ne_of_adj hadj)⟩

/-- Genuine-carrier counterexample to omitting `k + 1 ≤ Fintype.card V` from
`treewidth_le_iff_isPartialKTree`: the connected `2`-vertex complete graph
`⊤ : SimpleGraph (Fin 2)` ($K_2$) has treewidth `1 ≤ 2`, yet is not a spanning partial `2`-tree on
`Fin 2` because every `2`-tree has at least `3` vertices. -/
theorem counterexample_treewidth_le_two_not_isPartialKTree_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
    (⊤ : SimpleGraph (Fin 2)).treewidth = 1 ∧
    (⊤ : SimpleGraph (Fin 2)).treewidth ≤ 2 ∧
    ¬ IsPartialKTree 2 (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨⟨fun u v ↦ ?_⟩, treewidth_completeGraph 2, ?_, fun h ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable huv
  · rw [treewidth_completeGraph 2]; omega
  · have hcard := h.card_ge; simp at hcard

end Papers.arxiv_2608_15779

end
