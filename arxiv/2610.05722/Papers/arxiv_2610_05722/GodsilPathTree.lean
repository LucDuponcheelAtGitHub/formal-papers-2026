module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.PathTree
public import Papers.arxiv_2610_05722.MatchingPolyBounds

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Godsil's Path-Tree Identity and Cavity Recursion

Formalization of matching-polynomial multiplicativity over disjoint unions, Godsil's path-tree
matching-polynomial identity, and the leaf-to-root cavity recursion $h_\omega$ and $g_v$ from
Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number of spanning forests
of regular graphs* (`arXiv:2610.05722`), Section 2.

## Main declarations

- **Disjoint unions & Godsil's path-tree identity**:
  `Papers.«arxiv-2610.05722».matchingPoly_sum`,
  `Papers.«arxiv-2610.05722».matchingPoly_sigmaGraph`,
  `Papers.«arxiv-2610.05722».liftPathTreeVertex`,
  `Papers.«arxiv-2610.05722».pathTreeInduceNeRootIso`,
  `Papers.«arxiv-2610.05722».sigmaGraphInduceNeIso`,
  `Papers.«arxiv-2610.05722».godsil_pathTree_matchingPoly_eq`,
  `Papers.«arxiv-2610.05722».godsil_pathTree_modMatchingPoly_eq`.
- **Cavity recursion**:
  `Papers.«arxiv-2610.05722».cavityPathH`, `Papers.«arxiv-2610.05722».cavityRootG`,
  `Papers.«arxiv-2610.05722».cavityPathH_pos_le`,
  `Papers.«arxiv-2610.05722».cavityRootG_pos_le`,
  `Papers.«arxiv-2610.05722».cavityRootG_eq_modMatchingPoly_div_of_maxDegree_le`,
  `Papers.«arxiv-2610.05722».cavityRootG_eq_modMatchingPoly_div`,
  `Papers.«arxiv-2610.05722».cavityRootG_eq_modMatchingPoly_div_pathTree`.
- **Explicit witness**:
  `Papers.«arxiv-2610.05722».cavityRootG_top_fin_four`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`), Section 2:
- lines 902–911, 930–945: `cavityPathH`, `cavityRootG`, `cavityPathH_pos_le`,
  `cavityRootG_pos_le`;
- lines 912–928: `godsil_pathTree_matchingPoly_eq`, `godsil_pathTree_modMatchingPoly_eq`,
  `cavityRootG_eq_modMatchingPoly_div`, `cavityRootG_eq_modMatchingPoly_div_pathTree`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset
open scoped _root_.Papers.arxiv_2610_05722

/-! ### 1. Disjoint Unions and Godsil's Path-Tree Identity -/

section GodsilIdentity

/-- Multiplicativity of `SimpleGraph.matchingPoly` over binary disjoint sums `G ⊕g H`. -/
theorem matchingPoly_sum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).matchingPoly = G.matchingPoly * H.matchingPoly := by
  set n := Fintype.card V; set m := Fintype.card W
  have hcard : Fintype.card (V ⊕ W) = n + m := Fintype.card_sum
  ext d; rw [coeff_matchingPoly, Polynomial.coeff_mul, hcard]
  by_cases hd : d ≤ n + m
  · simp only [hd, ↓reduceIte]
    rcases Nat.even_or_odd (n + m - d) with ⟨t, ht⟩ | hodd
    · have h2t : 2 * t = n + m - d := by omega
      rw [show (n + m - d) / 2 = t by omega, ← h2t, ← edgeMatchingCount_eq_matchingCount,
        edgeMatchingCount_sum, Nat.cast_sum, Finset.mul_sum]; simp_rw [Nat.cast_mul]
      let S₁ := (Finset.antidiagonal d).filter fun x : ℕ × ℕ ↦
        x.1 ≤ n ∧ x.2 ≤ m ∧ Even (n - x.1)
      let S₂ := (Finset.range (t + 1)).filter fun p ↦ 2 * p ≤ n ∧ 2 * (t - p) ≤ m
      have hsum₁ : ∑ x ∈ Finset.antidiagonal d,
            G.matchingPoly.coeff x.1 * H.matchingPoly.coeff x.2 =
          ∑ x ∈ S₁, G.matchingPoly.coeff x.1 * H.matchingPoly.coeff x.2 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn ↦ ?_).symm
        simp only [Finset.mem_filter, hx, true_and, not_and] at hn
        rw [coeff_matchingPoly, coeff_matchingPoly]; split_ifs with h1 h2
        · rw [G.matchingCount_eq_zero_of_odd (Nat.not_even_iff_odd.mp (hn h1 h2))]; simp
        all_goals simp
      have hsum₂ : ∑ p ∈ Finset.range (t + 1),
            (-1 : ℝ) ^ t * ((G.edgeMatchingCount p : ℝ) * (H.edgeMatchingCount (t - p) : ℝ)) =
          ∑ p ∈ S₂, (-1 : ℝ) ^ t *
            ((G.edgeMatchingCount p : ℝ) * (H.edgeMatchingCount (t - p) : ℝ)) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn ↦ ?_).symm
        simp only [Finset.mem_filter, hp, true_and, not_and] at hn
        by_cases h1 : 2 * p ≤ n
        · rw [H.edgeMatchingCount_eq_zero_of_gt (lt_of_not_ge (hn h1))]; simp
        · rw [G.edgeMatchingCount_eq_zero_of_gt (lt_of_not_ge h1)]; simp
      rw [hsum₁, hsum₂]; symm
      refine Finset.sum_nbij' (fun x : ℕ × ℕ ↦ (n - x.1) / 2)
        (fun p ↦ (n - 2 * p, m - 2 * (t - p))) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hx ⊢
        rcases hx with ⟨_, _, _, p, _⟩; omega
      · intro p hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range, Finset.mem_antidiagonal] at hp ⊢
        rcases hp with ⟨_, _, _⟩
        exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _, p, by omega⟩
      · intro x hx; simp only [S₁, Finset.mem_filter, Finset.mem_antidiagonal] at hx
        rcases hx with ⟨_, _, _, p, _⟩; ext <;> dsimp <;> omega
      · intro p hp; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hp
        rcases hp with ⟨_, _, _⟩; omega
      · intro x hx; simp only [S₁, Finset.mem_filter, Finset.mem_antidiagonal] at hx
        rcases hx with ⟨_, h1, h2, p, _⟩
        have hd1 : (Fintype.card V - x.1) / 2 = p := by omega
        have hd2 : (Fintype.card W - x.2) / 2 = t - p := by omega
        have h2p : Fintype.card V - x.1 = 2 * p := by omega
        have h2q : Fintype.card W - x.2 = 2 * (t - p) := by omega
        simp only [coeff_matchingPoly, show x.1 ≤ Fintype.card V from h1,
          show x.2 ≤ Fintype.card W from h2, ↓reduceIte]
        rw [hd1, h2p, hd2, h2q, ← G.edgeMatchingCount_eq_matchingCount,
          ← H.edgeMatchingCount_eq_matchingCount]
        have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (t - p) = (-1 : ℝ) ^ t := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        linear_combination (G.edgeMatchingCount p : ℝ) * (H.edgeMatchingCount (t - p) : ℝ) * hpow
    · rw [(G ⊕g H).matchingCount_eq_zero_of_odd hodd, Nat.cast_zero, mul_zero]; symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_; have := Finset.mem_antidiagonal.mp hx
      rw [coeff_matchingPoly, coeff_matchingPoly]; split_ifs with h1 h2
      · have hodd_sum : Odd ((n - x.1) + (m - x.2)) := by
          rwa [show (n - x.1) + (m - x.2) = n + m - d by omega]
        by_cases hG : Odd (n - x.1)
        · rw [G.matchingCount_eq_zero_of_odd hG]; simp
        · rw [H.matchingCount_eq_zero_of_odd (Nat.not_even_iff_odd.mp fun hH ↦
            Nat.not_even_iff_odd.mpr hodd_sum ((Nat.not_odd_iff_even.mp hG).add hH))]; simp
      all_goals simp
  · simp only [hd, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_; have := Finset.mem_antidiagonal.mp hx
    rw [coeff_matchingPoly, coeff_matchingPoly]; split_ifs with h1 h2
    · omega
    all_goals simp

/-- Multiplicativity of `SimpleGraph.matchingPoly` over finite indexed disjoint unions
`sigmaGraph H`. -/
theorem matchingPoly_sigmaGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (H : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph H).matchingPoly = ∏ i : ι, (H i).matchingPoly := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ [DecidableEq α] (U : α → Type _) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
        (K : ∀ i, SimpleGraph (U i)),
        (sigmaGraph K).matchingPoly = ∏ i : α, (K i).matchingPoly) ?_ ?_ ?_ ι W H
  · intro α β _ e ih _ U _ _ K
    let _ : DecidableEq α := Equiv.decidableEq e; let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := (sigmaGraphCongrIso e fun i ↦ (Iso.refl : K (e i) ≃g K (e i))).matchingPoly_eq
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ K (e i))]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  · intro _ U _ _ K; ext d; rw [coeff_matchingPoly]
    have hcard : Fintype.card (Σ i : PEmpty, U i) = 0 := Fintype.card_eq_zero
    rw [hcard, Fintype.prod_empty, Polynomial.coeff_one]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · simp [show ¬ d ≤ 0 by omega, hd.ne']
  · intro α _ ih _ U _ _ K
    let _ : DecidableEq α := Function.Injective.decidableEq (Option.some_injective (α := α))
    rw [(sigmaGraphOptionIso K).matchingPoly_eq, matchingPoly_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ K (some i)), Fintype.prod_option]

lemma dropLast_ne_nil_of_ne_root {V : Type*} {G : SimpleGraph V} {v : V}
    {ω : PathTreeVertex G v} (h : ω ≠ PathTreeVertex.root G v) : ω.revSeq.dropLast ≠ [] := by
  have hlen : 2 ≤ ω.revSeq.length := by
    rw [← PathTreeVertex.length_def]; exact (PathTreeVertex.ne_root_iff_two_le_length ω).mp h
  intro hdl; have h1 := congrArg List.length hdl
  rw [List.length_dropLast, List.length_nil] at h1; omega

lemma revSeq_eq_dropLast_append_v {V : Type*} {G : SimpleGraph V} {v : V}
    (ω : PathTreeVertex G v) : ω.revSeq = ω.revSeq.dropLast ++ [v] := by
  have hlast : ω.revSeq.getLast ω.ne_nil = v :=
    Option.some.inj ((List.getLast?_eq_some_getLast ω.ne_nil).symm.trans ω.getLast_eq)
  conv_lhs => rw [← List.dropLast_append_getLast ω.ne_nil, hlast]

lemma mem_dropLast_ne_v {V : Type*} {G : SimpleGraph V} {v : V}
    (ω : PathTreeVertex G v) : ∀ w ∈ ω.revSeq.dropLast, w ≠ v := by
  have hnd := ω.nodup; rw [revSeq_eq_dropLast_append_v ω, List.nodup_append] at hnd
  intro w hw heq; rw [heq] at hw; exact hnd.2.2 v hw v (List.mem_singleton_self v) rfl

lemma adj_v_dropLast_getLast {V : Type*} {G : SimpleGraph V} {v : V}
    {ω : PathTreeVertex G v} (h : ω ≠ PathTreeVertex.root G v) :
    G.Adj v (ω.revSeq.dropLast.getLast (dropLast_ne_nil_of_ne_root h)) := by
  have hch := ω.isChain; rw [revSeq_eq_dropLast_append_v ω] at hch
  exact (hch.rel_getLast_head_of_append
    (dropLast_ne_nil_of_ne_root h) (List.cons_ne_nil v [])).symm

lemma mem_dropLast_mem_ne {V : Type*} {G : SimpleGraph V} {v : V}
    (ω : PathTreeVertex G v) : ∀ w ∈ ω.revSeq.dropLast, w ∈ ({w : V | w ≠ v} : Set V) :=
  mem_dropLast_ne_v ω

/-- Lift a path-tree vertex in `\mathcal{T}_u(G - v)` to a nonroot vertex of `\mathcal{T}_v(G)`
by appending `v` at the root end. -/
def liftPathTreeVertex {V : Type*} (G : SimpleGraph V) {v u : V} (hvu : G.Adj v u)
    (η : PathTreeVertex (G.induce {w : V | w ≠ v}) ⟨u, hvu.ne.symm⟩) :
    PathTreeVertex G v where
  revSeq := η.revSeq.map Subtype.val ++ [v]
  ne_nil := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil v [])
  getLast_eq := List.getLast?_concat
  nodup := List.nodup_append.mpr ⟨η.nodup.map Subtype.val_injective, List.nodup_singleton v,
    fun _ ha _ hb heq ↦ by
      rw [List.mem_singleton.mp hb] at heq
      obtain ⟨y, _, hy⟩ := List.mem_map.mp ha; exact y.2 (hy.trans heq)⟩
  isChain := List.IsChain.append
    (List.isChain_map_of_isChain (R := (G.induce {w : V | w ≠ v}).Adj)
      Subtype.val (fun _ _ h ↦ h) η.isChain)
    (List.isChain_singleton v) fun x hx y hy ↦ by
      rw [List.head?_singleton, Option.mem_some_iff] at hy; rw [← hy]
      have hx_last : x = u := by
        have h1 := List.getLast?_map (f := Subtype.val) (l := η.revSeq)
        rw [η.getLast_eq, Option.map_some] at h1; exact Option.some.inj (hx.symm.trans h1)
      rw [hx_last]; exact hvu.symm

lemma liftPathTreeVertex_ne_root {V : Type*} (G : SimpleGraph V) {v u : V} (hvu : G.Adj v u)
    (η : PathTreeVertex (G.induce {w : V | w ≠ v}) ⟨u, hvu.ne.symm⟩) :
    liftPathTreeVertex G hvu η ≠ PathTreeVertex.root G v := by
  rw [PathTreeVertex.ne_root_iff_two_le_length, PathTreeVertex.length_def]
  have h1 := η.one_le_length
  simp only [liftPathTreeVertex, List.length_append, List.length_map, List.length_singleton]
  rw [PathTreeVertex.length_def] at h1; omega

private lemma liftPathTreeVertex_injective {V : Type*} (G : SimpleGraph V) {v u : V}
    (hvu : G.Adj v u) : Function.Injective (liftPathTreeVertex G hvu) := fun _ _ heq ↦
  PathTreeVertex.ext ((List.map_injective_iff.mpr Subtype.val_injective)
    (List.append_cancel_right (congrArg PathTreeVertex.revSeq heq)))

private lemma liftPathTreeVertex_root {V : Type*} (G : SimpleGraph V) {v u : V}
    (hvu : G.Adj v u) :
    liftPathTreeVertex G hvu (PathTreeVertex.root (G.induce {w : V | w ≠ v}) ⟨u, hvu.ne.symm⟩) =
      PathTreeVertex.rootChild G v hvu := by
  apply PathTreeVertex.ext
  dsimp only [liftPathTreeVertex]
  rw [PathTreeVertex.revSeq_root, PathTreeVertex.revSeq_rootChild]; rfl

private lemma sigmaGraph_pathTree_adj_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} {u₁ u₂ : G.neighborFinset v}
    {η₁ : PathTreeVertex (G.induce {w : V | w ≠ v})
      ⟨u₁.1, ((G.mem_neighborFinset v u₁.1).mp u₁.2).ne.symm⟩}
    {η₂ : PathTreeVertex (G.induce {w : V | w ≠ v})
      ⟨u₂.1, ((G.mem_neighborFinset v u₂.1).mp u₂.2).ne.symm⟩} :
    (sigmaGraph (fun u : G.neighborFinset v ↦
      pathTree (G.induce {w : V | w ≠ v})
        ⟨u.1, ((G.mem_neighborFinset v u.1).mp u.2).ne.symm⟩)).Adj ⟨u₁, η₁⟩ ⟨u₂, η₂⟩ ↔
      u₁ = u₂ ∧ ((∃ a, η₁.revSeq.map Subtype.val = a :: η₂.revSeq.map Subtype.val) ∨
        (∃ a, η₂.revSeq.map Subtype.val = a :: η₁.revSeq.map Subtype.val)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hrev⟩ ↦ ?_⟩
  · obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk _ _ _).mp h
    rw [pathTree_adj_iff] at hadj
    exact ⟨rfl, hadj.elim (fun ⟨a, ha⟩ ↦ Or.inl ⟨a.1, by simp [ha]⟩)
      (fun ⟨a, ha⟩ ↦ Or.inr ⟨a.1, by simp [ha]⟩)⟩
  · subst hu; refine ⟨rfl, ?_⟩; dsimp only; rw [pathTree_adj_iff]
    rcases hrev with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨⟨a', ha'⟩, _, rfl⟩ := List.mem_map.mp (by rw [ha]; exact List.mem_cons_self)
      exact Or.inl ⟨⟨a', ha'⟩,
        (List.map_injective_iff.mpr Subtype.val_injective) (by simpa [List.map_cons] using ha)⟩
    · obtain ⟨⟨a', ha'⟩, _, rfl⟩ := List.mem_map.mp (by rw [ha]; exact List.mem_cons_self)
      exact Or.inr ⟨⟨a', ha'⟩,
        (List.map_injective_iff.mpr Subtype.val_injective) (by simpa [List.map_cons] using ha)⟩

/-- Deleting the root of `\mathcal{T}_v` decomposes it into the disjoint union of the path trees
`\mathcal{T}_u(G - v)` indexed by neighbors `u ∈ N_G(v)`. -/
def pathTreeInduceNeRootIso {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (pathTree G v).induce {ω : PathTreeVertex G v | ω ≠ PathTreeVertex.root G v} ≃g
      sigmaGraph (fun u : G.neighborFinset v ↦
        pathTree (G.induce {w : V | w ≠ v})
          ⟨u.1, ((G.mem_neighborFinset v u.1).mp u.2).ne.symm⟩) where
  toFun ω :=
    let hne := ω.2; let u₀ : V := ω.1.revSeq.dropLast.getLast (dropLast_ne_nil_of_ne_root hne)
    ⟨⟨u₀, (G.mem_neighborFinset v u₀).mpr (adj_v_dropLast_getLast hne)⟩,
      ⟨ω.1.revSeq.dropLast.attachWith (· ∈ {w : V | w ≠ v}) (mem_dropLast_mem_ne ω.1),
        by simp only [ne_eq, List.attachWith_eq_nil_iff]; exact dropLast_ne_nil_of_ne_root hne,
        by have hdl := dropLast_ne_nil_of_ne_root hne; rw [List.getLast?_eq_some_getLast (by
            simp [hdl])]; exact congrArg some (List.getLast_attachWith (h := by simp [hdl])),
        List.Nodup.of_map Subtype.val (by
          rw [List.attachWith_map_subtype_val]; exact ω.1.nodup.sublist (List.dropLast_sublist _)),
        (List.isChain_attachWith _).mpr
          (ω.1.isChain.dropLast.imp_of_mem_imp fun _ _ hx hy h ↦
            ⟨mem_dropLast_mem_ne ω.1 _ hx, mem_dropLast_mem_ne ω.1 _ hy, h⟩)⟩⟩
  invFun p := ⟨liftPathTreeVertex G ((G.mem_neighborFinset v p.1.1).mp p.1.2) p.2,
    liftPathTreeVertex_ne_root G ((G.mem_neighborFinset v p.1.1).mp p.1.2) p.2⟩
  left_inv ω := Subtype.ext <| PathTreeVertex.ext <| by
    dsimp only [liftPathTreeVertex]; rw [List.attachWith_map_subtype_val]
    exact (revSeq_eq_dropLast_append_v ω.1).symm
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, η⟩
    have hmap_ne : η.revSeq.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp η.ne_nil
    have hlast_eq : (η.revSeq.map Subtype.val).getLast hmap_ne = u := by
      have h1 := List.getLast?_map (f := Subtype.val) (l := η.revSeq)
      rw [η.getLast_eq, Option.map_some, List.getLast?_eq_some_getLast hmap_ne] at h1
      simpa using Option.some.inj h1
    let hne_l := liftPathTreeVertex_ne_root G ((G.mem_neighborFinset v u).mp hu) η
    have hu_eq :
        (⟨(liftPathTreeVertex G ((G.mem_neighborFinset v u).mp hu) η).revSeq.dropLast.getLast
          (dropLast_ne_nil_of_ne_root hne_l),
          (G.mem_neighborFinset v _).mpr (adj_v_dropLast_getLast hne_l)⟩ : G.neighborFinset v) =
        ⟨u, hu⟩ := by
      refine Subtype.ext ?_; simp only [liftPathTreeVertex, List.dropLast_concat, hlast_eq]
    have h_heq : ∀ {u₁ u₂ : G.neighborFinset v} (hu : u₁ = u₂)
        {x : PathTreeVertex (G.induce {w : V | w ≠ v})
          ⟨u₁.1, ((G.mem_neighborFinset v u₁.1).mp u₁.2).ne.symm⟩}
        {y : PathTreeVertex (G.induce {w : V | w ≠ v})
          ⟨u₂.1, ((G.mem_neighborFinset v u₂.1).mp u₂.2).ne.symm⟩},
        x.revSeq.map Subtype.val = y.revSeq.map Subtype.val → HEq x y := fun hu _ _ hr ↦ by
      subst hu
      exact heq_of_eq (PathTreeVertex.ext ((List.map_injective_iff.mpr Subtype.val_injective) hr))
    refine Sigma.ext hu_eq (h_heq hu_eq ?_); dsimp only; rw [List.attachWith_map_subtype_val]
    simp [liftPathTreeVertex]
  map_rel_iff' := by
    rintro ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩
    change (sigmaGraph _).Adj ⟨_, _⟩ ⟨_, _⟩ ↔ (pathTree G v).Adj ω₁ ω₂
    rw [sigmaGraph_pathTree_adj_iff, pathTree_adj_iff]; simp only [List.attachWith_map_subtype_val]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim
      (fun ⟨a, ha⟩ ↦ Or.inl ⟨a, by
        rw [revSeq_eq_dropLast_append_v ω₁, revSeq_eq_dropLast_append_v ω₂, ha, List.cons_append]⟩)
      (fun ⟨a, ha⟩ ↦ Or.inr ⟨a, by
        rw [revSeq_eq_dropLast_append_v ω₁, revSeq_eq_dropLast_append_v ω₂, ha,
          List.cons_append]⟩),
      fun h ↦ ?_⟩
    have hdl : (∃ a, ω₁.revSeq.dropLast = a :: ω₂.revSeq.dropLast) ∨
        (∃ a, ω₂.revSeq.dropLast = a :: ω₁.revSeq.dropLast) := h.elim
      (fun ⟨a, ha⟩ ↦ Or.inl ⟨a, by
        have := congrArg List.dropLast ha; rwa [List.dropLast_cons_of_ne_nil ω₂.ne_nil] at this⟩)
      (fun ⟨a, ha⟩ ↦ Or.inr ⟨a, by
        have := congrArg List.dropLast ha; rwa [List.dropLast_cons_of_ne_nil ω₁.ne_nil] at this⟩)
    refine ⟨Subtype.ext ?_, hdl⟩
    rcases hdl with ⟨a, ha⟩ | ⟨a, ha⟩
    · simp only [ha, List.getLast_cons (dropLast_ne_nil_of_ne_root h₂)]
    · simp only [ha, List.getLast_cons (dropLast_ne_nil_of_ne_root h₁)]

/-- Deleting a single vertex `⟨i₀, y₀⟩` from a `sigmaGraph` restricts only the `i₀`-th component
to `{y : W i₀ | (⟨i₀, y⟩ : Σ j, W j) ≠ ⟨i₀, y₀⟩}`. -/
def sigmaGraphInduceNeIso {ι : Type*} {W : ι → Type*} (H : ∀ i, SimpleGraph (W i))
    (i₀ : ι) (y₀ : W i₀) :
    (sigmaGraph H).induce {x : Σ i, W i | x ≠ ⟨i₀, y₀⟩} ≃g
      sigmaGraph
        (fun i : ι ↦ (H i).induce {y : W i | (⟨i, y⟩ : Σ j, W j) ≠ ⟨i₀, y₀⟩}) :=
  ⟨⟨fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun {x₁ x₂} ↦ by
      rcases x₁ with ⟨⟨i, u⟩, hu⟩; rcases x₂ with ⟨⟨j, w⟩, hw⟩
      change (∃ h : i = j,
          ((H i).induce {y : W i | (⟨i, y⟩ : Σ k, W k) ≠ ⟨i₀, y₀⟩}).Adj
            ⟨u, hu⟩ (h ▸ ⟨w, hw⟩)) ↔ ∃ h : i = j, (H i).Adj u (h ▸ w)
      exact ⟨by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩⟩⟩

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun w ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma godsil_pathTree_matchingPoly_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V),
      Fintype.card V = n →
      (G.induce {w : V | w ≠ v}).matchingPoly * (pathTree G v).matchingPoly =
        G.matchingPoly *
          ((pathTree G v).induce
            {ω : PathTreeVertex G v | ω ≠ PathTreeVertex.root G v}).matchingPoly := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro V _ _ G v hn; classical
    let Gv := G.induce {w : V | w ≠ v}; let T := pathTree G v
    let rT := PathTreeVertex.root G v; let Tsub := T.induce {ω : PathTreeVertex G v | ω ≠ rT}
    let F (u : G.neighborFinset v) :=
      pathTree Gv ⟨u.1, ((G.mem_neighborFinset v u.1).mp u.2).ne.symm⟩
    let hTsub_iso : Tsub ≃g sigmaGraph F := pathTreeInduceNeRootIso G v
    have hTsub_poly : Tsub.matchingPoly = ∏ u : G.neighborFinset v, (F u).matchingPoly := by
      rw [hTsub_iso.matchingPoly_eq, matchingPoly_sigmaGraph]
    have hGv_lt : Fintype.card {w : V | w ≠ v} < n := by
      have : 0 < n := hn ▸ Fintype.card_pos_iff.mpr ⟨v⟩; rw [card_subtype_ne v, hn]; omega
    let toChild (u : G.neighborFinset v) :=
      PathTreeVertex.rootChild G v ((G.mem_neighborFinset v u.1).mp u.2)
    have hsum_child :
        ∑ ω₀ ∈ T.neighborFinset rT, (T.induce {ω | ω ≠ rT ∧ ω ≠ ω₀}).matchingPoly =
          ∑ u₀ : G.neighborFinset v, (T.induce {ω | ω ≠ rT ∧ ω ≠ toChild u₀}).matchingPoly := by
      refine (Finset.sum_bij (fun u₀ _ ↦ toChild u₀)
        (fun u₀ _ ↦ by
          rw [mem_neighborFinset, pathTree_adj_iff]
          exact Or.inr ⟨u₀.1, by simp [toChild, rT]⟩)
        (fun _ _ _ _ heq ↦ Subtype.ext (by simpa [toChild] using congrArg PathTreeVertex.head heq))
        (fun ω₀ hω₀ ↦ ?_) (fun _ _ ↦ rfl)).symm
      have hmem : ω₀ ∈ pathTreeChildren G v rT := by rwa [← neighborFinset_pathTree_root]
      obtain ⟨u, hu⟩ := mem_pathTreeChildren_iff.mp hmem
      have hadj : G.Adj v u := by
        have hch := ω₀.isChain; rw [hu, PathTreeVertex.revSeq_root, List.isChain_pair] at hch
        exact hch.symm
      exact ⟨⟨u, (G.mem_neighborFinset v u).mpr hadj⟩, Finset.mem_univ _,
        PathTreeVertex.ext (by simp [toChild, hu, rT])⟩
    have hterm_eq : ∀ u₀ : G.neighborFinset v,
        Gv.matchingPoly * (T.induce {ω | ω ≠ rT ∧ ω ≠ toChild u₀}).matchingPoly =
          (G.induce {w : V | w ≠ v ∧ w ≠ u₀.1}).matchingPoly * Tsub.matchingPoly := by
      intro u₀; let ω₀ := toChild u₀
      have hω₀_ne : ω₀ ≠ rT := PathTreeVertex.rootChild_ne_root G v _
      let u₀' : {w : V | w ≠ v} := ⟨u₀.1, ((G.mem_neighborFinset v u₀.1).mp u₀.2).ne.symm⟩
      have heT_symm : hTsub_iso.symm ⟨u₀, PathTreeVertex.root Gv u₀'⟩ = ⟨ω₀, hω₀_ne⟩ :=
        Subtype.ext (liftPathTreeVertex_root G _)
      have heT_ω₀ : hTsub_iso ⟨ω₀, hω₀_ne⟩ = ⟨u₀, PathTreeVertex.root Gv u₀'⟩ :=
        (hTsub_iso.symm_apply_eq.mp heT_symm).symm
      let e12 : T.induce {ω | ω ≠ rT ∧ ω ≠ ω₀} ≃g
          (sigmaGraph F).induce {x | x ≠ ⟨u₀, PathTreeVertex.root Gv u₀'⟩} :=
        ⟨⟨fun ⟨ω, h1, h2⟩ ↦ ⟨hTsub_iso ⟨ω, h1⟩, fun h ↦ h2 (Subtype.ext_iff.mp
              (hTsub_iso.injective (h.trans heT_ω₀.symm)))⟩,
          fun ⟨x, hx⟩ ↦ ⟨(hTsub_iso.symm x).1, (hTsub_iso.symm x).2, fun h ↦ hx (by
            have : hTsub_iso.symm x = ⟨ω₀, hω₀_ne⟩ := Subtype.ext h
            rw [← hTsub_iso.apply_symm_apply x, this, heT_ω₀])⟩,
          fun ⟨ω, h1, _⟩ ↦ Subtype.ext (by
            have hs := hTsub_iso.symm_apply_apply ⟨ω, h1⟩
            exact congrArg (fun p : {ω : PathTreeVertex G v | ω ≠ rT} ↦ p.1) hs),
          fun ⟨x, _⟩ ↦ Subtype.ext (hTsub_iso.apply_symm_apply x)⟩,
          fun {a b} ↦ hTsub_iso.map_rel_iff⟩
      let K (u : G.neighborFinset v) :=
        (F u).induce {y : PathTreeVertex Gv ⟨u.1, ((G.mem_neighborFinset v u.1).mp u.2).ne.symm⟩ |
          (⟨u, y⟩ : Σ i : G.neighborFinset v,
            PathTreeVertex Gv ⟨i.1, ((G.mem_neighborFinset v i.1).mp i.2).ne.symm⟩) ≠
            ⟨u₀, PathTreeVertex.root Gv u₀'⟩}
      have hpoly_del : (T.induce {ω | ω ≠ rT ∧ ω ≠ ω₀}).matchingPoly =
            ((F u₀).induce {y | y ≠ PathTreeVertex.root Gv u₀'}).matchingPoly *
              ∏ u ∈ Finset.univ.erase u₀, (F u).matchingPoly := by
        rw [Iso.matchingPoly_eq (e12.trans (sigmaGraphInduceNeIso F u₀ _)),
          matchingPoly_sigmaGraph K, ← Finset.mul_prod_erase Finset.univ
            (fun u ↦ (K u).matchingPoly) (Finset.mem_univ u₀)]
        congr 1
        · exact Iso.matchingPoly_eq (⟨⟨fun ⟨y, hy⟩ ↦ ⟨y, fun h ↦ hy (by rw [h])⟩,
            fun ⟨y, hy⟩ ↦ ⟨y, fun h ↦ hy (by simpa using h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
            Iff.rfl⟩ : K u₀ ≃g (F u₀).induce {y | y ≠ PathTreeVertex.root Gv u₀'})
        · exact Finset.prod_congr rfl fun u hu ↦ Iso.matchingPoly_eq (⟨⟨fun y ↦ y.1,
            fun y ↦ ⟨y, fun h ↦ (Finset.mem_erase.mp hu).1 (congrArg Sigma.fst h)⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ : K u ≃g F u)
      have hpair_iso : Gv.induce {w : {w : V | w ≠ v} | w ≠ u₀'} ≃g
          G.induce {w : V | w ≠ v ∧ w ≠ u₀.1} :=
        ⟨⟨fun w ↦ ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩,
          fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      calc Gv.matchingPoly * (T.induce {ω | ω ≠ rT ∧ ω ≠ ω₀}).matchingPoly
          = (Gv.matchingPoly * ((F u₀).induce {y | y ≠ PathTreeVertex.root Gv u₀'}).matchingPoly) *
              ∏ u ∈ Finset.univ.erase u₀, (F u).matchingPoly := by rw [hpoly_del]; ring
        _ = (G.induce {w : V | w ≠ v ∧ w ≠ u₀.1}).matchingPoly * Tsub.matchingPoly := by
            rw [← ih _ hGv_lt Gv u₀' rfl, hpair_iso.matchingPoly_eq, mul_assoc,
              Finset.mul_prod_erase Finset.univ (fun u ↦ (F u).matchingPoly)
                (Finset.mem_univ u₀), ← hTsub_poly]
    have hsum_G :
        ∑ u₀ : G.neighborFinset v, (G.induce {w : V | w ≠ v ∧ w ≠ u₀.1}).matchingPoly =
          ∑ u ∈ G.neighborFinset v, (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly :=
      Finset.sum_coe_sort (G.neighborFinset v) fun u ↦
        (G.induce {w : V | w ≠ v ∧ w ≠ u}).matchingPoly
    calc Gv.matchingPoly * T.matchingPoly
        = Polynomial.X * Gv.matchingPoly * Tsub.matchingPoly -
            ∑ u₀ : G.neighborFinset v,
              Gv.matchingPoly * (T.induce {ω | ω ≠ rT ∧ ω ≠ toChild u₀}).matchingPoly := by
          rw [T.matchingPoly_eq_X_mul_induce_sub_sum_neighbors rT, mul_sub, hsum_child,
            Finset.mul_sum]; ring
      _ = G.matchingPoly * Tsub.matchingPoly := by
          rw [Finset.sum_congr rfl fun u₀ _ ↦ hterm_eq u₀, ← Finset.sum_mul, hsum_G,
            ← mul_sub_right_distrib, ← G.matchingPoly_eq_X_mul_induce_sub_sum_neighbors v]

/-- **Godsil's Path-Tree Identity** for `matchingPoly`:
`m(G - v, X) * m(\mathcal{T}_v, X) = m(G, X) * m(\mathcal{T}_v - (v), X)`. -/
theorem godsil_pathTree_matchingPoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    (G.induce {w : V | w ≠ v}).matchingPoly * (pathTree G v).matchingPoly =
      G.matchingPoly *
        ((pathTree G v).induce
          {ω : PathTreeVertex G v | ω ≠ PathTreeVertex.root G v}).matchingPoly :=
  godsil_pathTree_matchingPoly_aux (Fintype.card V) G v rfl

/-- **Godsil's Path-Tree Identity** for `modMatchingPoly`:
`M_{G - v}(x) * M_{\mathcal{T}_v}(x) = M_G(x) * M_{\mathcal{T}_v - (v)}(x)`. -/
theorem godsil_pathTree_modMatchingPoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : ℝ) :
    modMatchingPoly (G.induce {w : V | w ≠ v}) x * modMatchingPoly (pathTree G v) x =
      modMatchingPoly G x *
        modMatchingPoly ((pathTree G v).induce
          {ω : PathTreeVertex G v | ω ≠ PathTreeVertex.root G v}) x := by
  have hpoly := congrArg (Polynomial.eval (x / Real.sqrt 2)) (godsil_pathTree_matchingPoly_eq G v)
  simp only [Polynomial.eval_mul, modMatchingPoly_eq_sqrt_two_pow_mul_matchingPoly] at hpoly ⊢
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hT : 0 < Fintype.card (PathTreeVertex G v) :=
    Fintype.card_pos_iff.mpr ⟨PathTreeVertex.root G v⟩
  have hpow : Real.sqrt 2 ^ Fintype.card {w : V | w ≠ v} *
        Real.sqrt 2 ^ Fintype.card (PathTreeVertex G v) =
      Real.sqrt 2 ^ Fintype.card V *
        Real.sqrt 2 ^ Fintype.card {ω : PathTreeVertex G v | ω ≠ PathTreeVertex.root G v} := by
    rw [← pow_add, ← pow_add, card_subtype_ne v, card_subtype_ne (PathTreeVertex.root G v),
      show (Fintype.card V - 1) + Fintype.card (PathTreeVertex G v) =
        Fintype.card V + (Fintype.card (PathTreeVertex G v) - 1) by omega]
  linear_combination (Real.sqrt 2 ^ Fintype.card V *
      Real.sqrt 2 ^ Fintype.card {ω : PathTreeVertex G v | ω ≠ PathTreeVertex.root G v}) * hpoly +
    ((G.induce {w : V | w ≠ v}).matchingPoly.eval (x / Real.sqrt 2) *
      (pathTree G v).matchingPoly.eval (x / Real.sqrt 2)) * hpow

end GodsilIdentity

/-! ### 2. Cavity Recursion `h_ω`, `g_v`, and Matching-Polynomial Identifications -/

section CavityRecursion

/-- Leaf-to-root cavity recursion `h_ω(x)` on Godsil's path tree `\mathcal{T}_v`:
`h_ω = 1 / (x - 2 ∑_{ω' child of ω} h_{ω'})`. -/
noncomputable def cavityPathH {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (x : ℝ)
    (ω : PathTreeVertex G v) : ℝ :=
  1 / (x - 2 * ∑ ω' ∈ (pathTreeChildren G v ω).attach, cavityPathH G v x ω'.1)
termination_by Fintype.card V - ω.length
decreasing_by
  have hlen := length_eq_succ_of_mem_pathTreeChildren ω'.2
  have hle : ω'.1.length ≤ Fintype.card V := by
    rw [PathTreeVertex.length_def]; exact ω'.1.nodup.length_le_card
  omega

/-- Unfolding recurrence for `cavityPathH`. -/
theorem cavityPathH_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (x : ℝ)
    (ω : PathTreeVertex G v) :
    cavityPathH G v x ω =
      1 / (x - 2 * ∑ ω' ∈ pathTreeChildren G v ω, cavityPathH G v x ω') := by
  conv_lhs => rw [cavityPathH]
  rw [Finset.sum_attach (pathTreeChildren G v ω) (cavityPathH G v x)]

/-- Cavity value `g_v(x) = h_{(v)}(x)` at the root `(v)` of `\mathcal{T}_v`. -/
noncomputable def cavityRootG {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (x : ℝ) : ℝ :=
  cavityPathH G v x (PathTreeVertex.root G v)

/-- Definitional unfolding of `cavityRootG`. -/
theorem cavityRootG_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (x : ℝ) :
    cavityRootG G v x = cavityPathH G v x (PathTreeVertex.root G v) := by rfl

/-- Unfolding recurrence for `cavityRootG`. -/
theorem cavityRootG_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (x : ℝ) :
    cavityRootG G v x =
      1 / (x - 2 * ∑ ω' ∈ pathTreeChildren G v (PathTreeVertex.root G v), cavityPathH G v x ω') :=
  cavityPathH_eq G v x (PathTreeVertex.root G v)

private lemma cavityPathH_pos_le_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {r : ℕ},
      3 ≤ r → G.maxDegree ≤ r → ∀ {x : ℝ}, spectralDomainConst r < x →
        ∀ (ω : PathTreeVertex G v), ω ≠ PathTreeVertex.root G v →
          Fintype.card V - ω.length = m →
          0 < cavityPathH G v x ω ∧ cavityPathH G v x ω ≤ cavityH r x := by
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro V _ G _ v r hr hΔ x hx ω hne hm
    have hch_card := (card_pathTreeChildren_nonroot_le G hne).trans
      (Nat.sub_le_sub_right ((G.degree_le_maxDegree ω.head).trans hΔ) 1)
    have hsum_le : ∑ ω' ∈ pathTreeChildren G v ω, cavityPathH G v x ω' ≤
        ((r : ℝ) - 1) * cavityH r x := by
      calc ∑ ω' ∈ pathTreeChildren G v ω, cavityPathH G v x ω'
          ≤ ∑ _ω' ∈ pathTreeChildren G v ω, cavityH r x := Finset.sum_le_sum fun ω' hω' ↦ by
            have hlen := length_eq_succ_of_mem_pathTreeChildren hω'
            have hle : ω'.length ≤ Fintype.card V := by
              rw [PathTreeVertex.length_def]; exact ω'.nodup.length_le_card
            exact (ih _ (by omega) G hr hΔ hx ω' (ne_root_of_mem_pathTreeChildren hω') rfl).2
        _ ≤ ((r - 1 : ℕ) : ℝ) * cavityH r x := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch_card) (cavityH_pos hr hx).le
        _ = ((r : ℝ) - 1) * cavityH r x := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hden_std_pos : 0 < x - 2 * ((r : ℝ) - 1) * cavityH r x := by
      by_contra hle; push Not at hle; have hh := cavityH_pos hr hx
      rw [cavityH_eq_inv hr hx] at hh; linarith [div_nonpos_of_nonneg_of_nonpos zero_le_one hle]
    have hden_ge : x - 2 * ((r : ℝ) - 1) * cavityH r x ≤
        x - 2 * ∑ ω' ∈ pathTreeChildren G v ω, cavityPathH G v x ω' := by linarith
    rw [cavityPathH_eq]; refine ⟨div_pos zero_lt_one (lt_of_lt_of_le hden_std_pos hden_ge), ?_⟩
    rw [cavityH_eq_inv hr hx]; exact one_div_le_one_div_of_le hden_std_pos hden_ge

/-- Under `3 ≤ r`, `G.IsRegularOfDegree r`, and `spectralDomainConst r < x`, every nonroot path
vertex `ω` satisfies `0 < h_ω ≤ h`. -/
theorem cavityPathH_pos_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r) {x : ℝ}
    (hx : spectralDomainConst r < x) {ω : PathTreeVertex G v} (hne : ω ≠ PathTreeVertex.root G v) :
    0 < cavityPathH G v x ω ∧ cavityPathH G v x ω ≤ cavityH r x :=
  cavityPathH_pos_le_aux (Fintype.card V - ω.length) G hr
    (maxDegree_le_of_forall_degree_le G r fun w ↦ (hreg.degree_eq w).le) hx ω hne rfl

/-- Under `3 ≤ r`, `G.IsRegularOfDegree r`, and `spectralDomainConst r < x`, the root cavity value
`g_v` satisfies `0 < g_v ≤ g`. -/
theorem cavityRootG_pos_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r) {x : ℝ}
    (hx : spectralDomainConst r < x) :
    0 < cavityRootG G v x ∧ cavityRootG G v x ≤ cavityG r x := by
  have hmax := maxDegree_le_of_forall_degree_le G r fun w ↦ (hreg.degree_eq w).le
  have hsum_le : ∑ ω' ∈ pathTreeChildren G v (PathTreeVertex.root G v), cavityPathH G v x ω' ≤
      (r : ℝ) * cavityH r x := by
    calc ∑ ω' ∈ pathTreeChildren G v (PathTreeVertex.root G v), cavityPathH G v x ω'
        ≤ ∑ _ω' ∈ pathTreeChildren G v (PathTreeVertex.root G v), cavityH r x :=
          Finset.sum_le_sum fun ω' hω' ↦
            (cavityPathH_pos_le_aux _ G hr hmax hx ω' (ne_root_of_mem_pathTreeChildren hω') rfl).2
      _ = (r : ℝ) * cavityH r x := by
          rw [Finset.sum_const, nsmul_eq_mul, card_pathTreeChildren_root, hreg.degree_eq v]
  have hden_std_pos : 0 < x - 2 * (r : ℝ) * cavityH r x := by
    by_contra hle; push Not at hle; have hg := cavityG_pos hr hx
    rw [cavityG_eq_inv hr hx] at hg; linarith [div_nonpos_of_nonneg_of_nonpos zero_le_one hle]
  have hden_ge : x - 2 * (r : ℝ) * cavityH r x ≤
      x - 2 * ∑ ω' ∈ pathTreeChildren G v (PathTreeVertex.root G v), cavityPathH G v x ω' := by
    linarith
  rw [cavityRootG_eq]; refine ⟨div_pos zero_lt_one (lt_of_lt_of_le hden_std_pos hden_ge), ?_⟩
  rw [cavityG_eq_inv hr hx]; exact one_div_le_one_div_of_le hden_std_pos hden_ge

private lemma pathTreeChildren_liftPathTreeVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v u : V} (hvu : G.Adj v u)
    (η : PathTreeVertex (G.induce {w : V | w ≠ v}) ⟨u, hvu.ne.symm⟩) :
    pathTreeChildren G v (liftPathTreeVertex G hvu η) =
      (pathTreeChildren (G.induce {w : V | w ≠ v}) ⟨u, hvu.ne.symm⟩ η).map
        ⟨liftPathTreeVertex G hvu, liftPathTreeVertex_injective G hvu⟩ := by
  ext ω'; simp only [mem_pathTreeChildren_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun ⟨η', ⟨a, ha⟩, hlift⟩ ↦ ⟨a.1, by rw [← hlift]; simp [liftPathTreeVertex, ha]⟩⟩
  rintro ⟨a, ha⟩
  have ha_ne : a ≠ v := fun hav ↦ by
    have hnd := ω'.nodup; rw [ha, hav, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_right _ (List.mem_singleton_self v))
  have ha_notMem : (⟨a, ha_ne⟩ : {w : V | w ≠ v}) ∉ η.revSeq := fun hmem ↦ by
    have hnd := ω'.nodup; rw [ha, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_left _ (List.mem_map.mpr ⟨⟨a, ha_ne⟩, hmem, rfl⟩))
  have ha_adj : (G.induce {w : V | w ≠ v}).Adj ⟨a, ha_ne⟩ η.head := by
    have hch := ω'.isChain; rw [ha] at hch
    have hmap_ne : η.revSeq.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp η.ne_nil
    exact hch.rel_head? (by
      dsimp only [liftPathTreeVertex]; rw [List.head?_append_of_ne_nil _ hmap_ne, List.head?_map,
        List.head?_eq_some_head η.ne_nil, Option.map_some, ← PathTreeVertex.head_def η]; rfl)
  exact ⟨η.child ha_notMem ha_adj, ⟨⟨a, ha_ne⟩, PathTreeVertex.revSeq_child η ha_notMem ha_adj⟩,
    PathTreeVertex.ext (by simp [liftPathTreeVertex, ha])⟩

private lemma cavityPathH_lift_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {v u : V}
      (hvu : G.Adj v u) (x : ℝ)
      (η : PathTreeVertex (G.induce {w : V | w ≠ v}) ⟨u, hvu.ne.symm⟩),
      Fintype.card {w : V | w ≠ v} - η.length = m →
      cavityPathH G v x (liftPathTreeVertex G hvu η) =
        cavityPathH (G.induce {w : V | w ≠ v}) ⟨u, hvu.ne.symm⟩ x η := by
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro V _ _ G v u hvu x η hm
    rw [cavityPathH_eq, cavityPathH_eq, pathTreeChildren_liftPathTreeVertex, Finset.sum_map]
    refine congrArg (fun s ↦ 1 / (x - 2 * s)) (Finset.sum_congr rfl fun η' hη' ↦ ?_)
    have hlen := length_eq_succ_of_mem_pathTreeChildren hη'
    have hle : η'.length ≤ Fintype.card {w : V | w ≠ v} := by
      rw [PathTreeVertex.length_def]; exact η'.nodup.length_le_card
    exact ih _ (by omega) G hvu x η' rfl

private lemma cavityRootG_eq_modMatchingPoly_div_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {r : ℕ}, 3 ≤ r → G.maxDegree ≤ r → ∀ {x : ℝ}, spectralDomainConst r < x →
        ∀ v : V, Fintype.card V = n →
          cavityRootG G v x =
            modMatchingPoly (G.induce {w : V | w ≠ v}) x / modMatchingPoly G x := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro V _ _ G _ r hr hΔ x hx v hn
    have hGv_lt : Fintype.card {w : V | w ≠ v} < n := by
      have : 0 < n := hn ▸ Fintype.card_pos_iff.mpr ⟨v⟩; rw [card_subtype_ne v, hn]; omega
    let Gv := G.induce {w : V | w ≠ v}
    have hGv_Δ : Gv.maxDegree ≤ r := le_trans (maxDegree_le_of_forall_degree_le _ _ fun w ↦ by
      refine le_trans ?_ (G.degree_le_maxDegree w.1)
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val (fun a ha ↦ (G.mem_neighborFinset _ _).mpr
        ((Gv.mem_neighborFinset _ _).mp ha)) (fun _ _ _ _ h ↦ Subtype.ext h)) hΔ
    have hGv_pos := modMatchingPoly_pos_of_maxDegree_le hr hx hGv_Δ
    have hdiv : modMatchingPoly G x / modMatchingPoly Gv x =
        x - 2 * ∑ u ∈ G.neighborFinset v,
          modMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x / modMatchingPoly Gv x := by
      rw [modMatchingPoly_eq_X_mul_induce_sub_sum_neighbors G v x, sub_div,
        mul_div_cancel_right₀ _ hGv_pos.ne']
      simp only [div_eq_mul_inv]; rw [mul_assoc, Finset.sum_mul]
    have hsum_eq : ∑ u ∈ G.neighborFinset v,
          modMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x / modMatchingPoly Gv x =
        ∑ ω' ∈ pathTreeChildren G v (PathTreeVertex.root G v), cavityPathH G v x ω' := by
      refine Finset.sum_bij (fun u hu ↦
          PathTreeVertex.rootChild G v ((G.mem_neighborFinset v u).mp hu))
        (fun u _ ↦ mem_pathTreeChildren_iff.mpr ⟨u, by simp⟩)
        (fun _ _ _ _ heq ↦ by simpa using congrArg PathTreeVertex.head heq) (fun ω' hω' ↦ ?_)
        (fun u hu ↦ ?_)
      · obtain ⟨u, hu⟩ := mem_pathTreeChildren_iff.mp hω'
        have hadj : G.Adj v u := by
          have hch := ω'.isChain; rw [hu, PathTreeVertex.revSeq_root, List.isChain_pair] at hch
          exact hch.symm
        exact ⟨u, (G.mem_neighborFinset v u).mpr hadj, PathTreeVertex.ext (by simp [hu])⟩
      · have hvu := (G.mem_neighborFinset v u).mp hu
        let u' : {w : V | w ≠ v} := ⟨u, hvu.ne.symm⟩
        have hpair_iso : Gv.induce {w : {w : V | w ≠ v} | w ≠ u'} ≃g
            G.induce {w : V | w ≠ v ∧ w ≠ u} :=
          ⟨⟨fun w ↦ ⟨w.1.1, w.1.2, fun h ↦ w.2 (Subtype.ext h)⟩,
            fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
        rw [← modMatchingPoly_eq_of_iso hpair_iso x, ← ih _ hGv_lt Gv hr hGv_Δ hx u' rfl,
          cavityRootG_def, ← liftPathTreeVertex_root G hvu]
        exact (cavityPathH_lift_aux _ G hvu x _ rfl).symm
    rw [hsum_eq] at hdiv; rw [cavityRootG_eq, ← hdiv, one_div_div]

/-- Under `3 ≤ r`, `G.maxDegree ≤ r`, and `spectralDomainConst r < x`, the root cavity value `g_v`
equals the modified matching-polynomial ratio `M_{G - v}(x) / M_G(x)`. -/
theorem cavityRootG_eq_modMatchingPoly_div_of_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {r : ℕ} (hr : 3 ≤ r) (hΔ : G.maxDegree ≤ r)
    {x : ℝ} (hx : spectralDomainConst r < x) :
    cavityRootG G v x = modMatchingPoly (G.induce {w : V | w ≠ v}) x / modMatchingPoly G x :=
  cavityRootG_eq_modMatchingPoly_div_aux (Fintype.card V) G hr hΔ hx v rfl

/-- Under `3 ≤ r`, `G.IsRegularOfDegree r`, and `spectralDomainConst r < x`, the root cavity value
`g_v` equals the modified matching-polynomial ratio `M_{G - v}(x) / M_G(x)`. -/
theorem cavityRootG_eq_modMatchingPoly_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {r : ℕ} (hr : 3 ≤ r)
    (hreg : G.IsRegularOfDegree r) {x : ℝ} (hx : spectralDomainConst r < x) :
    cavityRootG G v x = modMatchingPoly (G.induce {w : V | w ≠ v}) x / modMatchingPoly G x :=
  cavityRootG_eq_modMatchingPoly_div_of_maxDegree_le G v hr
    (maxDegree_le_of_forall_degree_le G r fun w ↦ (hreg.degree_eq w).le) hx

/-- Under `3 ≤ r`, `G.IsRegularOfDegree r`, and `spectralDomainConst r < x`, the root cavity value
`g_v` also equals `M_{\mathcal{T}_v - (v)}(x) / M_{\mathcal{T}_v}(x)`. -/
theorem cavityRootG_eq_modMatchingPoly_div_pathTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {r : ℕ} (hr : 3 ≤ r)
    (hreg : G.IsRegularOfDegree r) {x : ℝ} (hx : spectralDomainConst r < x) :
    cavityRootG G v x =
      modMatchingPoly ((pathTree G v).induce {ω : PathTreeVertex G v | ω ≠ PathTreeVertex.root G v})
          x /
        modMatchingPoly (pathTree G v) x := by
  have hΔ := maxDegree_le_of_forall_degree_le G r fun w ↦ (hreg.degree_eq w).le
  have hG_pos := modMatchingPoly_pos_of_maxDegree_le hr hx hΔ
  have hT_pos := modMatchingPoly_pos_of_maxDegree_le hr hx ((maxDegree_pathTree_le G v).trans hΔ)
  rw [cavityRootG_eq_modMatchingPoly_div G v hr hreg hx]
  exact (div_eq_div_iff hG_pos.ne' hT_pos.ne').mpr
    ((godsil_pathTree_modMatchingPoly_eq G v x).trans (mul_comm _ _))

end CavityRecursion

/-! ### 3. Explicit Witness on Concrete Graphs -/

section Witnesses

/-- Explicit witness of `cavityRootG_eq_modMatchingPoly_div` on `K_4 = (⊤ : SimpleGraph (Fin 4))`
(`3`-regular) at `x = 5 > 2√4 = 4`. -/
theorem cavityRootG_top_fin_four :
    cavityRootG (⊤ : SimpleGraph (Fin 4)) 0 5 =
      modMatchingPoly ((⊤ : SimpleGraph (Fin 4)).induce {w : Fin 4 | w ≠ 0}) 5 /
        modMatchingPoly (⊤ : SimpleGraph (Fin 4)) 5 := by
  have hx : spectralDomainConst 3 < 5 := by
    rw [spectralDomainConst_def, Nat.cast_ofNat,
      show (2 * ((3 : ℝ) - 1) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  exact cavityRootG_eq_modMatchingPoly_div (⊤ : SimpleGraph (Fin 4)) 0 (le_refl 3) hreg hx

end Witnesses

end Papers.arxiv_2610_05722
