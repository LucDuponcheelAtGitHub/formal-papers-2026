module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.P5ThreeConnectedCut
public import Papers.arxiv_2604_25829.P5Triangulations

/-!
# Case 1 and Subcase 2.1 of `Proposition \ref{3conP_5ind}` (`main.tex:1107-1163`)

Formalizes **Case 1** (`main.tex:1107-1122`, pairwise disjoint neighborhood intersections
`N(x_i) ∩ H_2`) and **Subcase 2.1** (`main.tex:1129-1163`, existence of a triple common neighbor
`w ∈ N(x_1) ∩ N(x_2) ∩ N(x_3) ∩ H_2`) of **Proposition 4.4 (`\label{3conP_5ind}`)** under
standard Lean axioms.

## Main declarations

* `case1_disjoint_neighbors_absurd`: refutes pairwise disjoint `N(x_i) ∩ H_2` for `11 ≤ Nat.card V`.
* `subcase21_common_neighbor_absurd`: reduces a triple common neighbor `w ∈ H_2` to Subcase 2.2 or
  contradiction for `11 ≤ Nat.card V`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 1107–1122 (Case 1): `case1_disjoint_neighbors_absurd`.
* Lines 1129–1163 (Subcase 2.1): `subcase21_common_neighbor_absurd`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

section Case1AndSubcase21

/-- Fast 16-conjunct boolean check that a 5-tuple `(v0, v1, v2, v3, v4)` forms an induced $P_5$
with respect to `adjB`. -/
def isP5Tuple {n : ℕ} (adjB : Fin n → Fin n → Bool)
    (t : Fin n × Fin n × Fin n × Fin n × Fin n) : Bool :=
  let (v0, v1, v2, v3, v4) := t
  (v0 != v2) && (v0 != v3) && (v0 != v4) && (v1 != v3) && (v1 != v4) && (v2 != v4) &&
  adjB v0 v1 && adjB v1 v2 && adjB v2 v3 && adjB v3 v4 &&
  !adjB v0 v2 && !adjB v0 v3 && !adjB v0 v4 && !adjB v1 v3 && !adjB v1 v4 && !adjB v2 v4

/-- Soundness of `isP5Tuple`: if `cands.any (isP5Tuple adjB) = true`, then `M` contains an induced
$P_5$. -/
theorem not_isInducedSubgraphFree_of_any_isP5Tuple {n : ℕ} {M : SimpleGraph (Fin n)}
    {adjB : Fin n → Fin n → Bool} (hadj : ∀ i j, M.Adj i j ↔ adjB i j = true)
    {cands : List (Fin n × Fin n × Fin n × Fin n × Fin n)}
    (hcert : cands.any (isP5Tuple adjB) = true) :
    ¬ M.IsInducedSubgraphFree (pathGraph 5) := by
  intro hfree
  obtain ⟨⟨v0, v1, v2, v3, v4⟩, _, ht⟩ := List.any_eq_true.mp hcert
  dsimp only [isP5Tuple] at ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne02, hne03⟩, hne04⟩, hne13⟩, hne14⟩, hne24⟩,
    h01⟩, h12⟩, h23⟩, h34⟩, hn02⟩, hn03⟩, hn04⟩, hn13⟩, hn14⟩, hn24⟩
  have hn : ∀ {a b}, adjB a b = false → ¬ M.Adj a b := fun hab hm ↦ by
    rw [hadj] at hm; exact Bool.false_ne_true (hab.symm.trans hm)
  exact mkInducedP5Absurd hfree
    ((hadj _ _).mpr h01) ((hadj _ _).mpr h12) ((hadj _ _).mpr h23) ((hadj _ _).mpr h34)
    hne02 hne03 hne04 hne13 hne14 hne24
    (hn hn02) (hn hn03) (hn hn04) (hn hn13) (hn hn14) (hn hn24)

private def case1MaskAdj9 (b0 b1 b2 b3 : Bool) (i j : Fin 9) : Bool :=
  let u := min i.1 j.1
  let v := max i.1 j.1
  if u == v then false
  else if u == 0 then v == 1 || v == 2 || v == 3 || v == 4 || v == 6
  else if u == 1 then v == 2 || v == 3 || v == 5 || v == 7
  else if u == 2 then v == 3 || v == 8
  else if u == 4 then (v == 5) || (v == 8 && b0)
  else if u == 5 then (v == 6) || (v == 8 && b1)
  else if u == 6 then (v == 7) || (v == 8 && b2)
  else if u == 7 then v == 8 && b3
  else false

private def case1MaskGraph9 (b0 b1 b2 b3 : Bool) : SimpleGraph (Fin 9) where
  Adj i j := case1MaskAdj9 b0 b1 b2 b3 i j = true
  symm := ⟨fun i j h ↦ by
    dsimp only [case1MaskAdj9] at h ⊢
    rw [Nat.min_comm, Nat.max_comm]; exact h⟩
  loopless := ⟨fun i h ↦ by
    simp only [case1MaskAdj9, Nat.min_self, Nat.max_self, beq_self_eq_true, ↓reduceIte] at h
    cases h⟩

private def case1Witnesses9 : List (Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  [(4, 5, 1, 2, 8), (2, 8, 7, 6, 5), (2, 8, 6, 5, 4), (2, 8, 5, 6, 7),
   (0, 4, 5, 8, 7), (3, 0, 4, 5, 8), (2, 8, 4, 5, 6), (1, 7, 6, 8, 4),
   (3, 0, 4, 8, 7)]

private lemma case1MaskGraph9_cert (b0 b1 b2 b3 : Bool) :
    case1Witnesses9.any (isP5Tuple (case1MaskAdj9 b0 b1 b2 b3)) = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- **Case 1 of `Proposition \ref{3conP_5ind}` (`main.tex:1107-1122`)**: on `11 ≤ Nat.card V`
vertices, if `X = {x 0, x 1, x 2}` is a separating triangle with `(cutCompSet G X H₁).ncard ≤ 2`
and the neighborhood intersections `N i = G.neighborSet (x i) ∩ cutCompSet G X H₂` are pairwise
disjoint, we obtain a contradiction. -/
theorem case1_disjoint_neighbors_absurd {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hsumV : 3 + (cutCompSet G X H₁).ncard + (cutCompSet G X H₂).ncard = Nat.card V)
    (hdisjN : ∀ i j : Fin 3, i ≠ j →
      Disjoint (G.neighborSet (x i) ∩ cutCompSet G X H₂)
        (G.neighborSet (x j) ∩ cutCompSet G X H₂)) : False := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  let N (i : Fin 3) : Set V := G.neighborSet (x i) ∩ cutCompSet G X H₂
  have hN_ne : ∀ i : Fin 3, (N i).Nonempty := fun i ↦ by
    obtain ⟨w, hwH, hadj⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₂ (hx_in_X i)
    exact ⟨w.1, hadj, w.2, hwH⟩
  have hall3_p3 : ∀ i : Fin 3, HasInducedPathInto G X (x i) H₂ 3 := fun i ↦ by
    obtain ⟨z, hz1, hzH2⟩ := hN_ne (i + 1)
    have hnz : ¬ G.Adj (x i) z := fun h ↦
      Set.disjoint_left.mp (hdisjN i (i + 1) (by fin_cases i <;> decide)) ⟨h, hzH2⟩ ⟨hz1, hzH2⟩
    exact obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hX3 hnc H₂
      (hx_in_X i) (u := ⟨z, hzH2.1⟩) hzH2.2 hnz
  obtain ⟨h₁, hh₁_eq, hx_h₁⟩ :=
    component_eq_one_of_all_three_indPathThree hpl h3 hfree hx_inj hX_eq hnc hH hall3_p3
  have hH1_card : (cutCompSet G X H₁).ncard = 1 := by rw [hh₁_eq, Set.ncard_singleton]
  have hH2_ge7 : 7 ≤ (cutCompSet G X H₂).ncard := by omega
  have hN_complete : ∀ (i j : Fin 3), i ≠ j → ∀ y ∈ N i, ∀ z ∈ N j, G.Adj y z := by
    intro i j hij y hy z hz
    by_contra hnyz
    have hyz_ne : y ≠ z := fun h ↦ Set.disjoint_left.mp (hdisjN i j hij) hy (h ▸ hz)
    obtain ⟨d, hd1, p, hp0, hpd, hpS, _, _, _⟩ := exists_induced_path_between_sets
      (cutCompSet_connected G X H₂) (Set.singleton_subset_iff.mpr hy.2)
      (Set.singleton_subset_iff.mpr hz.2) ⟨y, rfl⟩ ⟨z, rfl⟩ (Set.disjoint_singleton.mpr hyz_ne)
    rw [Set.mem_singleton_iff] at hp0 hpd
    have hd_ne1 : d ≠ 1 := fun hd_eq ↦ by
      subst hd_eq
      exact hnyz (hp0 ▸ hpd ▸ p.map_rel_iff.mpr (by decide : (pathGraph 2).Adj 0 1))
    by_cases hd2 : d = 2
    · subst hd2
      let w := p 1
      have hyw : G.Adj y w := hp0 ▸ p.map_rel_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
      have hwz : G.Adj w z := hpd ▸ p.map_rel_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
      by_cases hxi_w : G.Adj (x i) w
      · have hnxj_w : ¬ G.Adj (x j) w := fun h ↦
          Set.disjoint_left.mp (hdisjN i j hij) ⟨hxi_w, hpS 1⟩ ⟨h, hpS 1⟩
        have hnxj_y : ¬ G.Adj (x j) y := fun h ↦
          Set.disjoint_left.mp (hdisjN i j hij) hy ⟨h, hy.2⟩
        exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X j)
          (mkHasInducedPathFour (hx_in_X j) hz.2 (hpS 1) hy.2 hz.1 hwz.symm hyw.symm hyz_ne.symm
            hnxj_w hnxj_y (fun h ↦ hnyz h.symm))
      · have hnxi_z : ¬ G.Adj (x i) z := fun h ↦
          Set.disjoint_left.mp (hdisjN i j hij) ⟨h, hz.2⟩ hz
        exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X i)
          (mkHasInducedPathFour (hx_in_X i) hy.2 (hpS 1) hz.2 hy.1 hyw hwz hyz_ne hxi_w hnxi_z hnyz)
    · by_cases hd3 : d = 3
      · subst hd3
        let v₁ := p 1; let v₂ := p 2
        have hyv₁ : G.Adj y v₁ := hp0 ▸ p.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
        have hv₁₂ : G.Adj v₁ v₂ := p.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
        have hv₂z : G.Adj v₂ z := hpd ▸ p.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 2 3)
        have hnyv₂ : ¬ G.Adj y v₂ := hp0 ▸ fun h ↦ absurd (p.map_rel_iff.mp h) (by decide)
        have hnv₁z : ¬ G.Adj v₁ z := hpd ▸ fun h ↦ absurd (p.map_rel_iff.mp h) (by decide)
        have hy_v₂_ne : y ≠ v₂ := hp0 ▸ p.injective.ne (by decide)
        have hv₁_z_ne : v₁ ≠ z := hpd ▸ p.injective.ne (by decide)
        have hnxi_z : ¬ G.Adj (x i) z := fun h ↦
          Set.disjoint_left.mp (hdisjN i j hij) ⟨h, hz.2⟩ hz
        have hnxj_y : ¬ G.Adj (x j) y := fun h ↦
          Set.disjoint_left.mp (hdisjN i j hij) hy ⟨h, hy.2⟩
        by_cases hxi_v₁ : G.Adj (x i) v₁
        · have hnxj_v₁ : ¬ G.Adj (x j) v₁ := fun h ↦
            Set.disjoint_left.mp (hdisjN i j hij) ⟨hxi_v₁, hpS 1⟩ ⟨h, hpS 1⟩
          by_cases hxj_v₂ : G.Adj (x j) v₂
          · have hnxi_v₂ : ¬ G.Adj (x i) v₂ := fun h ↦
              Set.disjoint_left.mp (hdisjN i j hij) ⟨h, hpS 2⟩ ⟨hxj_v₂, hpS 2⟩
            exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X i)
              (mkHasInducedPathFour (hx_in_X i) (hpS 1) (hpS 2) hz.2 hxi_v₁ hv₁₂ hv₂z hv₁_z_ne
                hnxi_v₂ hnxi_z hnv₁z)
          · exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X j)
              (mkHasInducedPathFour (hx_in_X j) hz.2 (hpS 2) (hpS 1) hz.1 hv₂z.symm hv₁₂.symm
                hv₁_z_ne.symm hxj_v₂ hnxj_v₁ (fun h ↦ hnv₁z h.symm))
        · by_cases hxi_v₂ : G.Adj (x i) v₂
          · have hnxj_v₂ : ¬ G.Adj (x j) v₂ := fun h ↦
              Set.disjoint_left.mp (hdisjN i j hij) ⟨hxi_v₂, hpS 2⟩ ⟨h, hpS 2⟩
            by_cases hxj_v₁ : G.Adj (x j) v₁
            · let k : Fin 3 := -(i + j)
              have hki : k ≠ i := by
                fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
              have hkj : k ≠ j := by
                fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
              obtain ⟨t, htN⟩ := hN_ne k
              let b0 := decide (G.Adj y t)
              let b1 := decide (G.Adj v₁ t)
              let b2 := decide (G.Adj v₂ t)
              let b3 := decide (G.Adj z t)
              let vec : Fin 9 → V
                | ⟨0, _⟩ => x i | ⟨1, _⟩ => x j | ⟨2, _⟩ => x k | ⟨3, _⟩ => h₁
                | ⟨4, _⟩ => y | ⟨5, _⟩ => v₁ | ⟨6, _⟩ => v₂ | ⟨7, _⟩ => z | ⟨_ + 8, _⟩ => t
              have ht_not_i : ¬ G.Adj (x i) t := fun h ↦
                Set.disjoint_left.mp (hdisjN i k hki.symm) ⟨h, htN.2⟩ htN
              have ht_not_j : ¬ G.Adj (x j) t := fun h ↦
                Set.disjoint_left.mp (hdisjN j k hkj.symm) ⟨h, htN.2⟩ htN
              have hk_not_1 : ∀ u ∈ N i, ¬ G.Adj (x k) u := fun u hu h ↦
                Set.disjoint_left.mp (hdisjN k i hki) ⟨h, hu.2⟩ hu
              have hk_not_2 : ∀ u ∈ N j, ¬ G.Adj (x k) u := fun u hu h ↦
                Set.disjoint_left.mp (hdisjN k j hkj) ⟨h, hu.2⟩ hu
              have hh₁_mem : h₁ ∈ cutCompSet G X H₁ := hh₁_eq ▸ rfl
              have hno_h₁ : ∀ u ∈ cutCompSet G X H₂, ¬ G.Adj h₁ u ∧ h₁ ≠ u := fun u hu ↦
                ⟨not_adj_cutCompSet_of_ne hH hh₁_mem hu,
                 fun heq ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hh₁_mem (heq ▸ hu)⟩
              have hvec_inj : Function.Injective vec := by
                have hnotX_H1 : ∀ r : Fin 3, x r ≠ h₁ ∧ h₁ ≠ x r := fun r ↦
                  ⟨fun h ↦ hh₁_mem.1 (h ▸ hx_in_X r), fun h ↦ hh₁_mem.1 (h.symm ▸ hx_in_X r)⟩
                have hnotX_H2 : ∀ u ∈ cutCompSet G X H₂, ∀ r : Fin 3, x r ≠ u ∧ u ≠ x r :=
                  fun u hu r ↦ ⟨fun h ↦ hu.1 (h ▸ hx_in_X r), fun h ↦ hu.1 (h.symm ▸ hx_in_X r)⟩
                have ht_ne_1 : ∀ u ∈ N i, t ≠ u := fun u hu heq ↦
                  Set.disjoint_left.mp (hdisjN k i hki) htN (heq ▸ hu)
                have ht_ne_2 : ∀ u ∈ N j, t ≠ u := fun u hu heq ↦
                  Set.disjoint_left.mp (hdisjN k j hkj) htN (heq ▸ hu)
                intro a b hab
                fin_cases a <;> fin_cases b <;> dsimp only [vec] at hab
                all_goals first
                  | rfl
                  | exact False.elim (hx_inj.ne hij hab)
                  | exact False.elim (hx_inj.ne hij.symm hab)
                  | exact False.elim (hx_inj.ne hki.symm hab)
                  | exact False.elim (hx_inj.ne hki hab)
                  | exact False.elim (hx_inj.ne hkj.symm hab)
                  | exact False.elim (hx_inj.ne hkj hab)
                  | exact False.elim ((hnotX_H1 i).1 hab) | exact False.elim ((hnotX_H1 i).2 hab)
                  | exact False.elim ((hnotX_H1 j).1 hab) | exact False.elim ((hnotX_H1 j).2 hab)
                  | exact False.elim ((hnotX_H1 k).1 hab) | exact False.elim ((hnotX_H1 k).2 hab)
                  | exact False.elim ((hnotX_H2 y hy.2 i).1 hab)
                  | exact False.elim ((hnotX_H2 y hy.2 i).2 hab)
                  | exact False.elim ((hnotX_H2 y hy.2 j).1 hab)
                  | exact False.elim ((hnotX_H2 y hy.2 j).2 hab)
                  | exact False.elim ((hnotX_H2 y hy.2 k).1 hab)
                  | exact False.elim ((hnotX_H2 y hy.2 k).2 hab)
                  | exact False.elim ((hnotX_H2 v₁ (hpS 1) i).1 hab)
                  | exact False.elim ((hnotX_H2 v₁ (hpS 1) i).2 hab)
                  | exact False.elim ((hnotX_H2 v₁ (hpS 1) j).1 hab)
                  | exact False.elim ((hnotX_H2 v₁ (hpS 1) j).2 hab)
                  | exact False.elim ((hnotX_H2 v₁ (hpS 1) k).1 hab)
                  | exact False.elim ((hnotX_H2 v₁ (hpS 1) k).2 hab)
                  | exact False.elim ((hnotX_H2 v₂ (hpS 2) i).1 hab)
                  | exact False.elim ((hnotX_H2 v₂ (hpS 2) i).2 hab)
                  | exact False.elim ((hnotX_H2 v₂ (hpS 2) j).1 hab)
                  | exact False.elim ((hnotX_H2 v₂ (hpS 2) j).2 hab)
                  | exact False.elim ((hnotX_H2 v₂ (hpS 2) k).1 hab)
                  | exact False.elim ((hnotX_H2 v₂ (hpS 2) k).2 hab)
                  | exact False.elim ((hnotX_H2 z hz.2 i).1 hab)
                  | exact False.elim ((hnotX_H2 z hz.2 i).2 hab)
                  | exact False.elim ((hnotX_H2 z hz.2 j).1 hab)
                  | exact False.elim ((hnotX_H2 z hz.2 j).2 hab)
                  | exact False.elim ((hnotX_H2 z hz.2 k).1 hab)
                  | exact False.elim ((hnotX_H2 z hz.2 k).2 hab)
                  | exact False.elim ((hnotX_H2 t htN.2 i).1 hab)
                  | exact False.elim ((hnotX_H2 t htN.2 i).2 hab)
                  | exact False.elim ((hnotX_H2 t htN.2 j).1 hab)
                  | exact False.elim ((hnotX_H2 t htN.2 j).2 hab)
                  | exact False.elim ((hnotX_H2 t htN.2 k).1 hab)
                  | exact False.elim ((hnotX_H2 t htN.2 k).2 hab)
                  | exact False.elim ((hno_h₁ _ hy.2).2 hab)
                  | exact False.elim ((hno_h₁ _ hy.2).2 hab.symm)
                  | exact False.elim ((hno_h₁ _ (hpS 1)).2 hab)
                  | exact False.elim ((hno_h₁ _ (hpS 1)).2 hab.symm)
                  | exact False.elim ((hno_h₁ _ (hpS 2)).2 hab)
                  | exact False.elim ((hno_h₁ _ (hpS 2)).2 hab.symm)
                  | exact False.elim ((hno_h₁ _ hz.2).2 hab)
                  | exact False.elim ((hno_h₁ _ hz.2).2 hab.symm)
                  | exact False.elim ((hno_h₁ _ htN.2).2 hab)
                  | exact False.elim ((hno_h₁ _ htN.2).2 hab.symm)
                  | exact False.elim (hyv₁.ne hab) | exact False.elim (hyv₁.ne hab.symm)
                  | exact False.elim (hy_v₂_ne hab) | exact False.elim (hy_v₂_ne hab.symm)
                  | exact False.elim (hyz_ne hab) | exact False.elim (hyz_ne hab.symm)
                  | exact False.elim (hv₁₂.ne hab) | exact False.elim (hv₁₂.ne hab.symm)
                  | exact False.elim (hv₁_z_ne hab) | exact False.elim (hv₁_z_ne hab.symm)
                  | exact False.elim (hv₂z.ne hab) | exact False.elim (hv₂z.ne hab.symm)
                  | exact False.elim (ht_ne_1 y hy hab.symm) | exact False.elim (ht_ne_1 y hy hab)
                  | exact False.elim (ht_ne_2 v₁ ⟨hxj_v₁, hpS 1⟩ hab.symm)
                  | exact False.elim (ht_ne_2 v₁ ⟨hxj_v₁, hpS 1⟩ hab)
                  | exact False.elim (ht_ne_1 v₂ ⟨hxi_v₂, hpS 2⟩ hab.symm)
                  | exact False.elim (ht_ne_1 v₂ ⟨hxi_v₂, hpS 2⟩ hab)
                  | exact False.elim (ht_ne_2 z hz hab.symm) | exact False.elim (ht_ne_2 z hz hab)
              let emb9 : case1MaskGraph9 b0 b1 b2 b3 ↪g G :=
                { toFun := vec
                  inj' := hvec_inj
                  map_rel_iff' := @fun a b ↦ by
                    have hsym_iff : ∀ {q r : Fin 9},
                        (G.Adj (vec q) (vec r) ↔ (case1MaskGraph9 b0 b1 b2 b3).Adj q r) →
                        (G.Adj (vec r) (vec q) ↔ (case1MaskGraph9 b0 b1 b2 b3).Adj r q) :=
                      fun h ↦ (G.adj_comm _ _).trans
                        (h.trans ((case1MaskGraph9 b0 b1 b2 b3).adj_comm _ _))
                    suffices ∀ q r : Fin 9, q.1 ≤ r.1 →
                        (G.Adj (vec q) (vec r) ↔ (case1MaskGraph9 b0 b1 b2 b3).Adj q r) by
                      rcases le_total a.1 b.1 with hle | hge
                      · exact this a b hle
                      · exact hsym_iff (this b a hge)
                    intro q r hqr
                    fin_cases q <;> fin_cases r
                    all_goals first
                      | exact ((by decide : ¬ (_ ≤ _)) hqr).elim
                      | (dsimp only [vec];
                         change G.Adj _ _ ↔ case1MaskAdj9 b0 b1 b2 b3 _ _ = true;
                         first
                           | exact iff_of_false (G.loopless.irrefl _) Bool.false_ne_true
                           | exact iff_of_true (hx_tri i j hij) rfl
                           | exact iff_of_true (hx_tri i k hki.symm) rfl
                           | exact iff_of_true (hx_tri j k hkj.symm) rfl
                           | exact iff_of_true (hx_h₁ i) rfl
                           | exact iff_of_true (hx_h₁ j) rfl
                           | exact iff_of_true (hx_h₁ k) rfl
                           | exact iff_of_true hy.1 rfl
                           | exact iff_of_false hxi_v₁ Bool.false_ne_true
                           | exact iff_of_true hxi_v₂ rfl
                           | exact iff_of_false hnxi_z Bool.false_ne_true
                           | exact iff_of_false ht_not_i Bool.false_ne_true
                           | exact iff_of_false hnxj_y Bool.false_ne_true
                           | exact iff_of_true hxj_v₁ rfl
                           | exact iff_of_false hnxj_v₂ Bool.false_ne_true
                           | exact iff_of_true hz.1 rfl
                           | exact iff_of_false ht_not_j Bool.false_ne_true
                           | exact iff_of_false (hk_not_1 y hy) Bool.false_ne_true
                           | exact iff_of_false (hk_not_2 v₁ ⟨hxj_v₁, hpS 1⟩) Bool.false_ne_true
                           | exact iff_of_false (hk_not_1 v₂ ⟨hxi_v₂, hpS 2⟩) Bool.false_ne_true
                           | exact iff_of_false (hk_not_2 z hz) Bool.false_ne_true
                           | exact iff_of_true htN.1 rfl
                           | exact iff_of_false (hno_h₁ y hy.2).1 Bool.false_ne_true
                           | exact iff_of_false (hno_h₁ v₁ (hpS 1)).1 Bool.false_ne_true
                           | exact iff_of_false (hno_h₁ v₂ (hpS 2)).1 Bool.false_ne_true
                           | exact iff_of_false (hno_h₁ z hz.2).1 Bool.false_ne_true
                           | exact iff_of_false (hno_h₁ t htN.2).1 Bool.false_ne_true
                           | exact iff_of_true hyv₁ rfl
                           | exact iff_of_false hnyv₂ Bool.false_ne_true
                           | exact iff_of_false hnyz Bool.false_ne_true
                           | exact iff_of_true hv₁₂ rfl
                           | exact iff_of_false hnv₁z Bool.false_ne_true
                           | exact iff_of_true hv₂z rfl
                           | exact (decide_eq_true_iff (p := G.Adj y t)).symm
                           | exact (decide_eq_true_iff (p := G.Adj v₁ t)).symm
                           | exact (decide_eq_true_iff (p := G.Adj v₂ t)).symm
                           | exact (decide_eq_true_iff (p := G.Adj z t)).symm) }
              exact not_isInducedSubgraphFree_of_any_isP5Tuple (fun _ _ ↦ Iff.rfl)
                (case1MaskGraph9_cert b0 b1 b2 b3) fun ⟨f5⟩ ↦ hfree ⟨f5.trans emb9⟩
            · exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X j)
                (mkHasInducedPathFour (hx_in_X j) hz.2 (hpS 2) (hpS 1) hz.1 hv₂z.symm hv₁₂.symm
                  hv₁_z_ne.symm hnxj_v₂ hxj_v₁ (fun h ↦ hnv₁z h.symm))
          · exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X i)
              (mkHasInducedPathFour (hx_in_X i) hy.2 (hpS 1) (hpS 2) hy.1 hyv₁ hv₁₂ hy_v₂_ne
                hxi_v₁ hxi_v₂ hnyv₂)
      · have hd4 : 4 ≤ d := by omega
        let emb5 : pathGraph 5 ↪g pathGraph (d + 1) :=
          { toFun := fun t ↦ ⟨t.1, by omega⟩
            inj' := fun a b h ↦ Fin.ext (Fin.mk.inj h)
            map_rel_iff' := @fun a b ↦ by rw [pathGraph_adj, pathGraph_adj]; rfl }
        exact hfree ⟨emb5.trans p⟩
  have hsing_c : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦
    (connected_iff _).mpr ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
      rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact Reachable.refl _,
      ⟨⟨v, rfl⟩⟩⟩
  have hpair_c : ∀ {u v : V}, G.Adj u v → (G.induce ({u, v} : Set V)).Connected :=
    fun {u v} huv ↦ (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have hind : (G.induce ({u, v} : Set V)).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := induce_adj.mpr huv
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [Reachable.refl _, hind.reachable, hind.symm.reachable, Reachable.refl _],
      ⟨⟨u, by simp⟩⟩⟩
  have hN_card1 : ∀ i : Fin 3, (N i).ncard = 1 := fun i ↦ by
    have hpos := (hN_ne i).ncard_pos
    by_contra hne1
    obtain ⟨S₂, hS₂, hc₂⟩ := Set.exists_subset_card_eq (show 2 ≤ (N i).ncard by omega)
    obtain ⟨y₁, y₂, hy12, hS₂_eq⟩ := Set.ncard_eq_two.mp hc₂
    have hy₁ : y₁ ∈ N i := hS₂ (hS₂_eq ▸ by simp)
    have hy₂ : y₂ ∈ N i := hS₂ (hS₂_eq ▸ by simp)
    obtain ⟨z₁, hz₁⟩ := hN_ne (i + 1)
    obtain ⟨z₂, hz₂⟩ := hN_ne (i + 2)
    have hi1 : i ≠ i + 1 := by fin_cases i <;> decide
    have hi2 : i ≠ i + 2 := by fin_cases i <;> decide
    have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    let L : Fin 3 → Set V | ⟨0, _⟩ => {y₁} | ⟨1, _⟩ => {y₂} | ⟨_ + 2, _⟩ => {h₁}
    let R : Fin 3 → Set V
      | ⟨0, _⟩ => {x i} | ⟨1, _⟩ => {x (i + 1), z₁} | ⟨_ + 2, _⟩ => {x (i + 2), z₂}
    have hh₁_mem : h₁ ∈ cutCompSet G X H₁ := hh₁_eq ▸ rfl
    have hy₁_ne_h₁ : y₁ ≠ h₁ := fun h ↦
      Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hh₁_mem (h ▸ hy₁.2)
    have hy₂_ne_h₁ : y₂ ≠ h₁ := fun h ↦
      Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hh₁_mem (h ▸ hy₂.2)
    refine not_k33_branch_sets hpl L R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a; fin_cases a <;> dsimp only [L]
      exacts [⟨y₁, rfl⟩, ⟨y₂, rfl⟩, ⟨h₁, rfl⟩]
    · intro b; fin_cases b <;> dsimp only [R]
      exacts [⟨x i, rfl⟩, ⟨x (i + 1), Or.inl rfl⟩, ⟨x (i + 2), Or.inl rfl⟩]
    · intro a; fin_cases a <;> dsimp only [L] <;> exact hsing_c _
    · intro b; fin_cases b <;> dsimp only [R]
      exacts [hsing_c _, hpair_c hz₁.1, hpair_c hz₂.1]
    · intro a₁ a₂ hne; rw [Set.disjoint_left]; intro v hv1 hv2
      fin_cases a₁ <;> fin_cases a₂ <;>
        (dsimp only [L] at hv1 hv2; rw [Set.mem_singleton_iff] at hv1 hv2; subst hv1)
      all_goals first | exact hne rfl | exact hy12 hv2 | exact hy12 hv2.symm |
        exact hy₁_ne_h₁ hv2 | exact hy₁_ne_h₁ hv2.symm |
        exact hy₂_ne_h₁ hv2 | exact hy₂_ne_h₁ hv2.symm
    · intro b₁ b₂ hne; rw [Set.disjoint_left]; intro v hv1 hv2
      fin_cases b₁ <;> fin_cases b₂ <;> dsimp only [R] at hv1 hv2
      · exact hne rfl
      · rw [Set.mem_singleton_iff] at hv1; subst hv1
        rcases hv2 with h | rfl
        · exact hx_inj.ne hi1 h
        · exact hz₁.2.1 (hx_in_X i)
      · rw [Set.mem_singleton_iff] at hv1; subst hv1
        rcases hv2 with h | rfl
        · exact hx_inj.ne hi2 h
        · exact hz₂.2.1 (hx_in_X i)
      · rw [Set.mem_singleton_iff] at hv2; subst hv2
        rcases hv1 with h | rfl
        · exact hx_inj.ne hi1 h
        · exact hz₁.2.1 (hx_in_X i)
      · exact hne rfl
      · rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
        · exact hx_inj.ne h12 h2
        · exact hz₂.2.1 (h2 ▸ hx_in_X (i + 1))
        · exact hz₁.2.1 (h2 ▸ hx_in_X (i + 2))
        · exact Set.disjoint_left.mp (hdisjN (i + 1) (i + 2) h12) hz₁ (h2 ▸ hz₂)
      · rw [Set.mem_singleton_iff] at hv2; subst hv2
        rcases hv1 with h | rfl
        · exact hx_inj.ne hi2 h
        · exact hz₂.2.1 (hx_in_X i)
      · rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
        · exact hx_inj.ne h12.symm h2
        · exact hz₁.2.1 (h2 ▸ hx_in_X (i + 2))
        · exact hz₂.2.1 (h2 ▸ hx_in_X (i + 1))
        · exact Set.disjoint_left.mp (hdisjN (i + 2) (i + 1) h12.symm) hz₂ (h2 ▸ hz₁)
      · exact hne rfl
    · intro a b; rw [Set.disjoint_left]; intro v hvL hvR
      fin_cases a <;> fin_cases b <;> dsimp only [L, R] at hvL hvR
      all_goals rw [Set.mem_singleton_iff] at hvL; subst hvL
      · exact hy₁.2.1 (hvR ▸ hx_in_X i)
      · rcases hvR with h | rfl
        · exact hy₁.2.1 (h ▸ hx_in_X (i + 1))
        · exact Set.disjoint_left.mp (hdisjN i (i + 1) hi1) hy₁ hz₁
      · rcases hvR with h | rfl
        · exact hy₁.2.1 (h ▸ hx_in_X (i + 2))
        · exact Set.disjoint_left.mp (hdisjN i (i + 2) hi2) hy₁ hz₂
      · exact hy₂.2.1 (hvR ▸ hx_in_X i)
      · rcases hvR with h | rfl
        · exact hy₂.2.1 (h ▸ hx_in_X (i + 1))
        · exact Set.disjoint_left.mp (hdisjN i (i + 1) hi1) hy₂ hz₁
      · rcases hvR with h | rfl
        · exact hy₂.2.1 (h ▸ hx_in_X (i + 2))
        · exact Set.disjoint_left.mp (hdisjN i (i + 2) hi2) hy₂ hz₂
      · exact hh₁_mem.1 (hvR ▸ hx_in_X i)
      · rcases hvR with h | rfl
        · exact hh₁_mem.1 (h ▸ hx_in_X (i + 1))
        · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hh₁_mem hz₁.2
      · rcases hvR with h | rfl
        · exact hh₁_mem.1 (h ▸ hx_in_X (i + 2))
        · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hh₁_mem hz₂.2
    · intro a b
      fin_cases a <;> fin_cases b <;> dsimp only [L, R]
      · exact ⟨y₁, rfl, x i, rfl, hy₁.1.symm⟩
      · exact ⟨y₁, rfl, z₁, Or.inr rfl, hN_complete i (i + 1) hi1 y₁ hy₁ z₁ hz₁⟩
      · exact ⟨y₁, rfl, z₂, Or.inr rfl, hN_complete i (i + 2) hi2 y₁ hy₁ z₂ hz₂⟩
      · exact ⟨y₂, rfl, x i, rfl, hy₂.1.symm⟩
      · exact ⟨y₂, rfl, z₁, Or.inr rfl, hN_complete i (i + 1) hi1 y₂ hy₂ z₁ hz₁⟩
      · exact ⟨y₂, rfl, z₂, Or.inr rfl, hN_complete i (i + 2) hi2 y₂ hy₂ z₂ hz₂⟩
      · exact ⟨h₁, rfl, x i, rfl, (hx_h₁ i).symm⟩
      · exact ⟨h₁, rfl, x (i + 1), Or.inl rfl, (hx_h₁ (i + 1)).symm⟩
      · exact ⟨h₁, rfl, x (i + 2), Or.inl rfl, (hx_h₁ (i + 2)).symm⟩
  obtain ⟨y₀, hy₀_eq⟩ := Set.ncard_eq_one.mp (hN_card1 0)
  obtain ⟨y₁, hy₁_eq⟩ := Set.ncard_eq_one.mp (hN_card1 1)
  obtain ⟨y₂, hy₂_eq⟩ := Set.ncard_eq_one.mp (hN_card1 2)
  let y : Fin 3 → V | ⟨0, _⟩ => y₀ | ⟨1, _⟩ => y₁ | ⟨_ + 2, _⟩ => y₂
  have hy_mem : ∀ i : Fin 3, y i ∈ N i := fun i ↦ by
    fin_cases i <;> dsimp only [y]
    exacts [hy₀_eq ▸ rfl, hy₁_eq ▸ rfl, hy₂_eq ▸ rfl]
  have hy_eq : ∀ i : Fin 3, N i = {y i} := fun i ↦ by
    fin_cases i <;> dsimp only [y]
    exacts [hy₀_eq, hy₁_eq, hy₂_eq]
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisjN i j hne) (hy_mem i) (hij ▸ hy_mem j)
  let U : Set V := {y 0, y 1, y 2}
  let W : Set V := cutCompSet G X H₂ \ U
  have hU_sub : U ⊆ cutCompSet G X H₂ := by
    intro v hv
    rcases hv with rfl | rfl | hv2
    exacts [(hy_mem 0).2, (hy_mem 1).2, (Set.mem_singleton_iff.mp hv2) ▸ (hy_mem 2).2]
  have hW_ge4 : 4 ≤ W.ncard := by
    have hU3 : U.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by
          simp [hy_inj.ne (by decide : (0 : Fin 3) ≠ 1), hy_inj.ne (by decide : (0 : Fin 3) ≠ 2)]),
        Set.ncard_pair (hy_inj.ne (by decide : (1 : Fin 3) ≠ 2))]
    have hsplit : W.ncard + U.ncard = (cutCompSet G X H₂).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_of_subset hU_sub]
    omega
  have hw_not_X : ∀ w ∈ W, ∀ i : Fin 3, ¬ G.Adj (x i) w := fun w ⟨hwH2, hwU⟩ i hadj ↦ by
    have hmem : w ∈ N i := ⟨hadj, hwH2⟩
    rw [hy_eq i, Set.mem_singleton_iff] at hmem
    exact hwU (by subst hmem; fin_cases i <;> simp [U])
  have hw_adj_some : ∀ w ∈ W, ∃ r : Fin 3, G.Adj (y r) w := fun w hwW ↦ by
    obtain ⟨d, hd1, p, hp0, hpd, hpS, hpint, _, _⟩ := exists_induced_path_between_sets
      (cutCompSet_connected G X H₂) hU_sub (Set.singleton_subset_iff.mpr hwW.1)
      ⟨y 0, by simp [U]⟩ ⟨w, rfl⟩ (Set.disjoint_singleton_right.mpr hwW.2)
    rw [Set.mem_singleton_iff] at hpd
    let i₀ : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
    change p i₀ ∈ U at hp0
    obtain ⟨r, hr0⟩ : ∃ r : Fin 3, p i₀ = y r := by
      rcases hp0 with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, Set.mem_singleton_iff.mp h⟩]
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      exact ⟨r, hr0 ▸ hpd ▸ p.map_rel_iff.mpr (by decide : (pathGraph 2).Adj 0 1)⟩
    · have hd2 : 2 ≤ d := by omega
      let i₁ : Fin (d + 1) := ⟨1, by omega⟩
      let i₂ : Fin (d + 1) := ⟨2, by omega⟩
      have hp1_W : p i₁ ∈ W := ⟨hpS i₁, (hpint i₁ Nat.zero_lt_one (by dsimp [i₁]; omega)).1⟩
      have hp2_W : p i₂ ∈ W := by
        by_cases h2d : 2 = d
        · have heq : i₂ = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext h2d
          rw [heq, hpd]; exact hwW
        · exact ⟨hpS i₂, (hpint i₂ (Nat.zero_lt_succ 1) (by dsimp [i₂]; omega)).1⟩
      exact False.elim (obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X r)
        (mkHasInducedPathFour (hx_in_X r) (hpS i₀) (hpS i₁) (hpS i₂)
          (hr0.symm ▸ (hy_mem r).1)
          (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
          (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
          (fun h ↦ by have := congrArg Fin.val (p.injective h); dsimp [i₀, i₂] at this; omega)
          (hw_not_X _ hp1_W r) (hw_not_X _ hp2_W r)
          (fun h ↦ by
            have := pathGraph_adj.mp (p.map_rel_iff.mp h)
            dsimp [i₀, i₂] at this; omega)))
  have hw_adj_all : ∀ w ∈ W, ∀ i : Fin 3, G.Adj (y i) w := fun w hwW i ↦ by
    by_contra hni
    obtain ⟨r, hyrw⟩ := hw_adj_some w hwW
    have hir : i ≠ r := fun h ↦ hni (h ▸ hyrw)
    have hnx_yr : ¬ G.Adj (x i) (y r) := fun h ↦
      Set.disjoint_left.mp (hdisjN i r hir) ⟨h, (hy_mem r).2⟩ (hy_mem r)
    exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X i)
      (mkHasInducedPathFour (hx_in_X i) (hy_mem i).2 (hy_mem r).2 hwW.1
        (hy_mem i).1 (hN_complete i r hir (y i) (hy_mem i) (y r) (hy_mem r)) hyrw
        (fun heq ↦ hwW.2 (by rw [← heq]; fin_cases i <;> simp [U]))
        hnx_yr (hw_not_X w hwW i) hni)
  obtain ⟨S₃, hS₃, hc₃⟩ := Set.exists_subset_card_eq (show 3 ≤ W.ncard by omega)
  obtain ⟨w₀, w₁, w₂, hw01, hw02, hw12, hS₃_eq⟩ := Set.ncard_eq_three.mp hc₃
  have hw₀ : w₀ ∈ W := hS₃ (hS₃_eq ▸ by simp)
  have hw₁ : w₁ ∈ W := hS₃ (hS₃_eq ▸ by simp)
  have hw₂ : w₂ ∈ W := hS₃ (hS₃_eq ▸ by simp)
  have hy01 : y 0 ≠ y 1 := fun h ↦ absurd (@hy_inj 0 1 h) (by decide)
  have hy02 : y 0 ≠ y 2 := fun h ↦ absurd (@hy_inj 0 2 h) (by decide)
  have hy12' : y 1 ≠ y 2 := fun h ↦ absurd (@hy_inj 1 2 h) (by decide)
  let L : Fin 3 → Set V | ⟨0, _⟩ => {y 0} | ⟨1, _⟩ => {y 1} | ⟨_ + 2, _⟩ => {y 2}
  let R : Fin 3 → Set V | ⟨0, _⟩ => {w₀} | ⟨1, _⟩ => {w₁} | ⟨_ + 2, _⟩ => {w₂}
  refine not_k33_branch_sets hpl L R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp only [L]
    exacts [⟨y 0, rfl⟩, ⟨y 1, rfl⟩, ⟨y 2, rfl⟩]
  · intro j; fin_cases j <;> dsimp only [R]
    exacts [⟨w₀, rfl⟩, ⟨w₁, rfl⟩, ⟨w₂, rfl⟩]
  · intro i; fin_cases i <;> dsimp only [L] <;> exact hsing_c _
  · intro j; fin_cases j <;> dsimp only [R] <;> exact hsing_c _
  · intro i₁ i₂ hne; rw [Set.disjoint_left]; intro v hv1 hv2
    fin_cases i₁ <;> fin_cases i₂ <;>
      (dsimp only [L] at hv1 hv2; rw [Set.mem_singleton_iff] at hv1 hv2; subst hv1)
    exacts [hne rfl, hy01 hv2, hy02 hv2, hy01 hv2.symm, hne rfl, hy12' hv2,
      hy02 hv2.symm, hy12' hv2.symm, hne rfl]
  · intro j₁ j₂ hne; rw [Set.disjoint_left]; intro v hv1 hv2
    fin_cases j₁ <;> fin_cases j₂ <;>
      (dsimp only [R] at hv1 hv2; rw [Set.mem_singleton_iff] at hv1 hv2)
    all_goals first | exact hne rfl | exact hw01 (hv1.symm.trans hv2) |
      exact hw01 (hv2.symm.trans hv1) | exact hw02 (hv1.symm.trans hv2) |
      exact hw02 (hv2.symm.trans hv1) | exact hw12 (hv1.symm.trans hv2) |
      exact hw12 (hv2.symm.trans hv1)
  · intro i j; rw [Set.disjoint_left]; intro v hvL hvR
    have hyU0 : y 0 ∈ U := Or.inl rfl
    have hyU1 : y 1 ∈ U := Or.inr (Or.inl rfl)
    have hyU2 : y 2 ∈ U := Or.inr (Or.inr rfl)
    fin_cases i <;> fin_cases j <;>
      (dsimp only [L, R] at hvL hvR; rw [Set.mem_singleton_iff] at hvL hvR;
       have heq : _ = _ := hvL.symm.trans hvR)
    exacts [hw₀.2 (heq ▸ hyU0), hw₁.2 (heq ▸ hyU0), hw₂.2 (heq ▸ hyU0),
      hw₀.2 (heq ▸ hyU1), hw₁.2 (heq ▸ hyU1), hw₂.2 (heq ▸ hyU1),
      hw₀.2 (heq ▸ hyU2), hw₁.2 (heq ▸ hyU2), hw₂.2 (heq ▸ hyU2)]
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [L, R]
    exacts [⟨y 0, rfl, w₀, rfl, hw_adj_all w₀ hw₀ 0⟩,
      ⟨y 0, rfl, w₁, rfl, hw_adj_all w₁ hw₁ 0⟩,
      ⟨y 0, rfl, w₂, rfl, hw_adj_all w₂ hw₂ 0⟩,
      ⟨y 1, rfl, w₀, rfl, hw_adj_all w₀ hw₀ 1⟩,
      ⟨y 1, rfl, w₁, rfl, hw_adj_all w₁ hw₁ 1⟩,
      ⟨y 1, rfl, w₂, rfl, hw_adj_all w₂ hw₂ 1⟩,
      ⟨y 2, rfl, w₀, rfl, hw_adj_all w₀ hw₀ 2⟩,
      ⟨y 2, rfl, w₁, rfl, hw_adj_all w₁ hw₁ 2⟩,
      ⟨y 2, rfl, w₂, rfl, hw_adj_all w₂ hw₂ 2⟩]

/-- **Subcase 2.1 of `Proposition \ref{3conP_5ind}` (`main.tex:1129-1163`)**: on `11 ≤ Nat.card V`
vertices, if `X = {x 0, x 1, x 2}` is a separating triangle with `(cutCompSet G X H₁).ncard ≤ 2`
and `w ∈ cutCompSet G X H₂` is a common neighbor of `x 0, x 1, x 2`, we obtain a contradiction
(assuming Subcase 2.2 holds for separating triangles without a triple common neighbor). -/
theorem subcase21_common_neighbor_absurd {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    (hsub22 : ∀ (y : Fin 3 → V), Function.Injective y →
      (∀ a b : Fin 3, a ≠ b → G.Adj (y a) (y b)) →
      ∀ (Y : Set V), Y = {y 0, y 1, y 2} → ¬ (G.induce Yᶜ).Connected →
      ∀ (F₁ F₂ : (G.induce Yᶜ).ConnectedComponent), F₁ ≠ F₂ →
      (cutCompSet G Y F₁).ncard ≤ 2 →
      (G.neighborSet (y 0) ∩ G.neighborSet (y 2) ∩ cutCompSet G Y F₂).Nonempty →
      (∀ z ∈ cutCompSet G Y F₂, ¬ (G.Adj (y 0) z ∧ G.Adj (y 1) z ∧ G.Adj (y 2) z)) → False)
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hH1_le2 : (cutCompSet G X H₁).ncard ≤ 2)
    {w : V} (hw : w ∈ cutCompSet G X H₂) (hxw : ∀ i : Fin 3, G.Adj (x i) w) : False := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  obtain ⟨H₂', hH₂', hall_cc, hpart0, hsum0⟩ := two_components_of_three_cut hpl h3 hX3 hnc H₁
  have hH₂_eq : H₂ = H₂' := (hall_cc H₂).resolve_left hH.symm
  subst hH₂_eq
  obtain ⟨R, hR_sub, hR_disj, _, hcard_H2, hR_miss, hR_no_cross, hR_cut⟩ :=
    subregions_of_common_neighbor hpl h3 hx_inj hx_tri hX_eq hH₂' hpart0 hw hxw
  have hH2_ge6 : 6 ≤ (cutCompSet G X H₂).ncard := by omega
  have hall_w_R : ∀ i : Fin 3, ∀ u ∈ R i, G.Adj w u := fun i u huR ↦ by
    by_contra hnwu
    obtain ⟨hYi3, hncYi, F₁, F₂, hF12, hF₁_eq, hF₂_eq⟩ := hR_cut i ⟨u, huR⟩
    let Y_i : Set V := {x i, x (i + 1), w}
    have hzF1 : u ∈ cutCompSet G Y_i F₁ := hF₁_eq.symm ▸ huR
    have hp3_1 := obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hYi3 hncYi F₁
      (by simp [Y_i] : w ∈ Y_i) (u := ⟨u, hzF1.1⟩) hzF1.2 hnwu
    obtain ⟨h₁, hh₁H1, hx2_h₁⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₁
      (hx_in_X (i + 2))
    have hx2_not_Yi : x (i + 2) ∉ Y_i := fun h ↦ by
      rcases h with h1 | h2 | h3
      · exact hx_inj.ne (by fin_cases i <;> decide) h1
      · exact hx_inj.ne (by fin_cases i <;> decide) h2
      · exact hw.1 (h3 ▸ hx_in_X (i + 2))
    have hh₁_not_Yi : h₁.1 ∉ Y_i := fun h ↦ by
      rcases h with h1 | h2 | h3
      · exact h₁.2 (h1 ▸ hx_in_X i)
      · exact h₁.2 (h2 ▸ hx_in_X (i + 1))
      · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) ⟨h₁.2, hh₁H1⟩ (h3 ▸ hw)
    have hx2_F2 : x (i + 2) ∈ cutCompSet G Y_i F₂ := hF₂_eq.symm ▸
      ⟨⟨trivial, hx2_not_Yi⟩, fun hxR ↦ (hR_sub i hxR).1.1 (hx_in_X (i + 2))⟩
    have hh₁_F2 : h₁.1 ∈ cutCompSet G Y_i F₂ := hF₂_eq.symm ▸
      ⟨⟨trivial, hh₁_not_Yi⟩, fun hhR ↦
        Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) ⟨h₁.2, hh₁H1⟩ (hR_sub i hhR).1⟩
    have hp3_2 : HasInducedPathInto G Y_i w F₂ 3 := mkHasInducedPathThree
      (by simp [Y_i] : w ∈ Y_i) hx2_F2 hh₁_F2 (hxw (i + 2)).symm hx2_h₁
      (not_adj_cutCompSet_of_ne hH.symm hw ⟨h₁.2, hh₁H1⟩)
    exact obs5_not_indPathThree_both_components hfree hF12 (by simp [Y_i] : w ∈ Y_i)
      ⟨hp3_1, hp3_2⟩
  by_cases hex3 : ∃ i : Fin 3, 3 ≤ (R i).ncard
  · obtain ⟨i, hRi3⟩ := hex3
    obtain ⟨hYi3, hncYi, F₁, F₂, hF12, hF₁_eq, hF₂_eq⟩ :=
      hR_cut i (Set.nonempty_of_ncard_ne_zero (by omega))
    let y : Fin 3 → V | ⟨0, _⟩ => x i | ⟨1, _⟩ => x (i + 1) | ⟨_ + 2, _⟩ => w
    let Y_i : Set V := {x i, x (i + 1), w}
    have hY_eq : Y_i = {y 0, y 1, y 2} := rfl
    have hy_inj : Function.Injective y := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only [y] at hab
      exacts [rfl, False.elim (hx_inj.ne (by fin_cases i <;> decide) hab),
        False.elim (hw.1 (hab ▸ hx_in_X i)),
        False.elim (hx_inj.ne (by fin_cases i <;> decide) hab), rfl,
        False.elim (hw.1 (hab ▸ hx_in_X (i + 1))),
        False.elim (hw.1 (hab.symm ▸ hx_in_X i)),
        False.elim (hw.1 (hab.symm ▸ hx_in_X (i + 1))), rfl]
    have hy_tri : ∀ a b : Fin 3, a ≠ b → G.Adj (y a) (y b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only [y]
      all_goals first | exact (hab rfl).elim |
        exact hx_tri _ _ (by fin_cases i <;> decide) | exact hxw _ | exact (hxw _).symm
    have hF1_ncard : (cutCompSet G Y_i F₁).ncard = (R i).ncard := congrArg Set.ncard hF₁_eq
    have hF2_le2 : (cutCompSet G Y_i F₂).ncard ≤ 2 := by
      by_contra hgt2
      exact no_both_components_ge_three hpl h3 hfree hy_inj hy_tri hY_eq hncYi hF12
        (by omega) (by omega)
    have hsub_F2 : insert (x (i + 2)) (cutCompSet G X H₁) ⊆ cutCompSet G Y_i F₂ := by
      rw [show cutCompSet G Y_i F₂ = (Set.univ \ Y_i) \ R i from hF₂_eq]
      rintro z (rfl | hzH1)
      · refine ⟨⟨trivial, fun h ↦ ?_⟩, fun hxR ↦ (hR_sub i hxR).1.1 (hx_in_X (i + 2))⟩
        simp only [Y_i, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h1 | h2 | h3
        · exact hx_inj.ne (by fin_cases i <;> decide) h1
        · exact hx_inj.ne (by fin_cases i <;> decide) h2
        · exact hw.1 (h3 ▸ hx_in_X (i + 2))
      · refine ⟨⟨trivial, fun h ↦ ?_⟩, fun hzR ↦
          Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hzH1 (hR_sub i hzR).1⟩
        simp only [Y_i, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h1 | h2 | h3
        · exact hzH1.1 (h1 ▸ hx_in_X i)
        · exact hzH1.1 (h2 ▸ hx_in_X (i + 1))
        · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hzH1 (h3 ▸ hw)
    have hH1_pos := (cutCompSet_nonempty G X H₁).ncard_pos
    have hx2_notMem_H1 : x (i + 2) ∉ cutCompSet G X H₁ := fun h ↦ h.1 (hx_in_X (i + 2))
    have hins_card : (insert (x (i + 2)) (cutCompSet G X H₁)).ncard =
        1 + (cutCompSet G X H₁).ncard := by
      rw [Set.ncard_insert_of_notMem hx2_notMem_H1 (Set.toFinite _)]
      omega
    have hle_ins := Set.ncard_le_ncard hsub_F2 (Set.toFinite _)
    have hF2_eq2 : (cutCompSet G Y_i F₂).ncard = 2 := by omega
    obtain ⟨F₂', _, hall_Y, hpartYi0, hsumYi⟩ := two_components_of_three_cut hpl h3 hYi3 hncYi F₁
    have hF2_F2' : F₂ = F₂' := (hall_Y F₂).resolve_left hF12.symm
    subst hF2_F2'
    change 3 + (cutCompSet G Y_i F₁).ncard + (cutCompSet G Y_i F₂).ncard = Nat.card V at hsumYi
    have hF1_ge6 : 6 ≤ (R i).ncard := by omega
    by_cases hcn_Yi : ∃ w' ∈ R i, G.Adj (x i) w' ∧ G.Adj (x (i + 1)) w'
    · obtain ⟨w', hw'R, hxi_w', hxi1_w'⟩ := hcn_Yi
      have hw'_F1 : w' ∈ cutCompSet G Y_i F₁ := hF₁_eq.symm ▸ hw'R
      have hy_w' : ∀ a : Fin 3, G.Adj (y a) w' := fun a ↦ by
        fin_cases a <;> dsimp only [y]
        exacts [hxi_w', hxi1_w', hall_w_R i w' hw'R]
      have hpartYi : ∀ v : V, v ∈ Y_i ∨ v ∈ cutCompSet G Y_i F₂ ∨ v ∈ cutCompSet G Y_i F₁ :=
        fun v ↦ (hpartYi0 v).elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)
      obtain ⟨Q, hQ_sub, _, _, hcard_F1, hQ_miss, _, hQ_cut⟩ :=
        subregions_of_common_neighbor hpl h3 hy_inj hy_tri hY_eq hF12 hpartYi hw'_F1 hy_w'
      have hQ0_emp : Q 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hzQ0 ↦
        hQ_miss 0 z hzQ0 (hall_w_R i z (hF₁_eq ▸ (hQ_sub 0 hzQ0).1))
      rw [hF1_ncard, hQ0_emp, Set.ncard_empty] at hcard_F1
      have hQ12 : 3 ≤ (Q 1).ncard ∨ 3 ≤ (Q 2).ncard := by omega
      have hy_in_Yi : ∀ a : Fin 3, y a ∈ Y_i := fun a ↦ by
        fin_cases a <;> simp [Y_i, y]
      have hkill_Q : ∀ j : Fin 3, j ≠ 0 → 3 ≤ (Q j).ncard → False := fun j _ hQj3 ↦ by
        obtain ⟨hZj3, hncZj, E₁, E₂, hE12, hE₁_eq, hE₂_eq⟩ :=
          hQ_cut j (Set.nonempty_of_ncard_ne_zero (by omega))
        let z_tri : Fin 3 → V | ⟨0, _⟩ => y j | ⟨1, _⟩ => y (j + 1) | ⟨_ + 2, _⟩ => w'
        let Z_j : Set V := {y j, y (j + 1), w'}
        have hZ_eq : Z_j = {z_tri 0, z_tri 1, z_tri 2} := rfl
        have hz_inj : Function.Injective z_tri := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp only [z_tri] at hab
          exacts [rfl, False.elim (hy_inj.ne (by fin_cases j <;> decide) hab),
            False.elim (hw'_F1.1 (hab ▸ hy_in_Yi j)),
            False.elim (hy_inj.ne (by fin_cases j <;> decide) hab), rfl,
            False.elim (hw'_F1.1 (hab ▸ hy_in_Yi (j + 1))),
            False.elim (hw'_F1.1 (hab.symm ▸ hy_in_Yi j)),
            False.elim (hw'_F1.1 (hab.symm ▸ hy_in_Yi (j + 1))), rfl]
        have hz_tri : ∀ a b : Fin 3, a ≠ b → G.Adj (z_tri a) (z_tri b) := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp only [z_tri]
          all_goals first | exact (hab rfl).elim |
            exact hy_tri _ _ (by fin_cases j <;> decide) | exact hy_w' _ | exact (hy_w' _).symm
        have hsub_E2 : insert (y (j + 2)) (cutCompSet G Y_i F₂) ⊆ cutCompSet G Z_j E₂ := by
          rw [show cutCompSet G Z_j E₂ = (Set.univ \ Z_j) \ Q j from hE₂_eq]
          rintro v (rfl | hvF2)
          · refine ⟨⟨trivial, fun h ↦ ?_⟩, fun hvQ ↦ (hQ_sub j hvQ).1.1 (hy_in_Yi (j + 2))⟩
            simp only [Z_j, Set.mem_insert_iff, Set.mem_singleton_iff] at h
            rcases h with h1 | h2 | h3
            · exact hy_inj.ne (by fin_cases j <;> decide) h1
            · exact hy_inj.ne (by fin_cases j <;> decide) h2
            · exact hw'_F1.1 (h3 ▸ hy_in_Yi (j + 2))
          · refine ⟨⟨trivial, fun h ↦ ?_⟩, fun hvQ ↦
              Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hF12.symm) hvF2 (hQ_sub j hvQ).1⟩
            simp only [Z_j, Set.mem_insert_iff, Set.mem_singleton_iff] at h
            rcases h with rfl | rfl | rfl
            · exact hvF2.1 (hy_in_Yi j)
            · exact hvF2.1 (hy_in_Yi (j + 1))
            · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hF12.symm) hvF2 hw'_F1
        have hy2_notMem_F2 : y (j + 2) ∉ cutCompSet G Y_i F₂ := fun h ↦ h.1 (hy_in_Yi (j + 2))
        have hE2_ge3 : 3 ≤ (cutCompSet G Z_j E₂).ncard := by
          have hle_e2 := Set.ncard_le_ncard hsub_E2 (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem hy2_notMem_F2 (Set.toFinite _), hF2_eq2] at hle_e2
          omega
        have hE1_ncard : (cutCompSet G Z_j E₁).ncard = (Q j).ncard := congrArg Set.ncard hE₁_eq
        exact no_both_components_ge_three hpl h3 hfree hz_inj hz_tri hZ_eq hncZj hE12
          (by omega) hE2_ge3
      rcases hQ12 with h1 | h2
      · exact hkill_Q 1 (by decide) h1
      · exact hkill_Q 2 (by decide) h2
    · push Not at hcn_Yi
      obtain ⟨z₀, hz₀F1, hy0_z₀⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hYi3 hncYi F₁
        (by simp [Y_i, y] : y 0 ∈ Y_i)
      have hz₀_R : z₀.1 ∈ R i := hF₁_eq ▸ ⟨z₀.2, hz₀F1⟩
      exact hsub22 y hy_inj hy_tri Y_i hY_eq hncYi F₂ F₁ hF12.symm hF2_le2
        ⟨z₀.1, ⟨hy0_z₀, hall_w_R i z₀.1 hz₀_R⟩, z₀.2, hz₀F1⟩
        fun z hzF1 ⟨h0, h1, _⟩ ↦ hcn_Yi z (hF₁_eq ▸ hzF1) h0 h1
  · push Not at hex3
    have hR0_le2 := hex3 0; have hR1_le2 := hex3 1; have hR2_le2 := hex3 2
    have hR0_pos : 0 < (R 0).ncard := by omega
    have hR1_pos : 0 < (R 1).ncard := by omega
    have hR2_pos : 0 < (R 2).ncard := by omega
    have hR_ne : ∀ r : Fin 3, (R r).Nonempty := fun r ↦ by
      fin_cases r
      exacts [Set.nonempty_of_ncard_ne_zero hR0_pos.ne',
        Set.nonempty_of_ncard_ne_zero hR1_pos.ne',
        Set.nonempty_of_ncard_ne_zero hR2_pos.ne']
    obtain ⟨i, hRi2⟩ : ∃ i : Fin 3, (R i).ncard = 2 := by
      by_contra hlt2; push Not at hlt2
      have := hlt2 0; have := hlt2 1; have := hlt2 2; omega
    obtain ⟨hYi3, hncYi, F₁, _, _, hF₁_eq, _⟩ := hR_cut i (hR_ne i)
    let Y_i : Set V := {x i, x (i + 1), w}
    have hex_non : (∃ u ∈ R i, ¬ G.Adj (x i) u) ∨ (∃ u ∈ R i, ¬ G.Adj (x (i + 1)) u) := by
      by_contra hall_both
      push Not at hall_both
      have hsub_cn : R i ⊆ {z : V | ∃ hz : z ∈ Y_iᶜ,
          (G.induce Y_iᶜ).connectedComponentMk ⟨z, hz⟩ = F₁ ∧ ∀ v ∈ Y_i, G.Adj v z} := by
        intro z hzR
        have hzF1 : z ∈ cutCompSet G Y_i F₁ := hF₁_eq.symm ▸ hzR
        refine ⟨hzF1.1, hzF1.2, fun v hvY ↦ ?_⟩
        rcases hvY with rfl | rfl | rfl
        exacts [hall_both.1 z hzR, hall_both.2 z hzR, hall_w_R i z hzR]
      have hle1 := (Set.ncard_le_ncard hsub_cn (Set.toFinite _)).trans
        (obs3_ncard_commonNeighbors_in_component_le_one hpl h3 (by decide) hYi3 hncYi F₁)
      omega
    rcases hex_non with ⟨u, huR, hnu⟩ | ⟨u, huR, hnu⟩
    · have huF1 : u ∈ cutCompSet G Y_i F₁ := hF₁_eq.symm ▸ huR
      have hp3 := obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hYi3 hncYi F₁
        (by simp [Y_i] : x i ∈ Y_i) (u := ⟨u, huF1.1⟩) huF1.2 hnu
      obtain ⟨f1, f2, hf1_F, hf2_F, hxf1, hf12, hxf2_ne, hnxf2⟩ := unpack_indPathThree hp3
      have hf1_R : f1 ∈ R i := hF₁_eq ▸ hf1_F
      have hf2_R : f2 ∈ R i := hF₁_eq ▸ hf2_F
      obtain ⟨hY1_3, hncY1, G₁, _, _, hG₁_eq, _⟩ := hR_cut (i + 1) (hR_ne (i + 1))
      let Y_1 : Set V := {x (i + 1), x (i + 1 + 1), w}
      have hx2_Y1 : x (i + 2) ∈ Y_1 := by
        have hidx : i + 2 = i + 1 + 1 := by fin_cases i <;> decide
        simp [Y_1, hidx]
      obtain ⟨z, hzG1, hx2_z⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hY1_3 hncY1 G₁
        hx2_Y1
      have hz_R1 : z.1 ∈ R (i + 1) := hG₁_eq ▸ ⟨z.2, hzG1⟩
      have hnz_xi : ¬ G.Adj z.1 (x i) := fun h ↦ by
        have hmiss := hR_miss (i + 1) z.1 hz_R1
        have heq_idx : i + 1 + 2 = i := by fin_cases i <;> decide
        have hadj' : G.Adj (x (i + 1 + 2)) z.1 := by rw [heq_idx]; exact h.symm
        exact hmiss hadj'
      have hi_ne : i + 1 ≠ i := by fin_cases i <;> decide
      exact mkInducedP5Absurd hfree hx2_z.symm
        (hx_tri (i + 2) i (by fin_cases i <;> decide)) hxf1 hf12
        (fun h ↦ (hR_sub (i + 1) hz_R1).1.1 (h ▸ hx_in_X i))
        (fun h ↦ Set.disjoint_left.mp (hR_disj (i + 1) i hi_ne) hz_R1 (h ▸ hf1_R))
        (fun h ↦ Set.disjoint_left.mp (hR_disj (i + 1) i hi_ne) hz_R1 (h ▸ hf2_R))
        (fun h ↦ (hR_sub i hf1_R).1.1 (h.symm ▸ hx_in_X (i + 2)))
        (fun h ↦ (hR_sub i hf2_R).1.1 (h.symm ▸ hx_in_X (i + 2))) hxf2_ne
        hnz_xi (hR_no_cross (i + 1) i hi_ne z.1 hz_R1 f1 hf1_R)
        (hR_no_cross (i + 1) i hi_ne z.1 hz_R1 f2 hf2_R)
        (hR_miss i f1 hf1_R) (hR_miss i f2 hf2_R) hnxf2
    · have huF1 : u ∈ cutCompSet G Y_i F₁ := hF₁_eq.symm ▸ huR
      have hp3 := obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hYi3 hncYi F₁
        (by simp [Y_i] : x (i + 1) ∈ Y_i) (u := ⟨u, huF1.1⟩) huF1.2 hnu
      obtain ⟨f1, f2, hf1_F, hf2_F, hxf1, hf12, hxf2_ne, hnxf2⟩ := unpack_indPathThree hp3
      have hf1_R : f1 ∈ R i := hF₁_eq ▸ hf1_F
      have hf2_R : f2 ∈ R i := hF₁_eq ▸ hf2_F
      obtain ⟨hY2_3, hncY2, G₁, _, _, hG₁_eq, _⟩ := hR_cut (i + 2) (hR_ne (i + 2))
      let Y_2 : Set V := {x (i + 2), x (i + 2 + 1), w}
      obtain ⟨z, hzG1, hx2_z⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hY2_3 hncY2 G₁
        (by simp [Y_2] : x (i + 2) ∈ Y_2)
      have hz_R2 : z.1 ∈ R (i + 2) := hG₁_eq ▸ ⟨z.2, hzG1⟩
      have hnz_xi1 : ¬ G.Adj z.1 (x (i + 1)) := fun h ↦ by
        have hmiss := hR_miss (i + 2) z.1 hz_R2
        have heq_idx : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
        have hadj' : G.Adj (x (i + 2 + 2)) z.1 := by rw [heq_idx]; exact h.symm
        exact hmiss hadj'
      have hi_ne : i + 2 ≠ i := by fin_cases i <;> decide
      exact mkInducedP5Absurd hfree hx2_z.symm
        (hx_tri (i + 2) (i + 1) (by fin_cases i <;> decide)) hxf1 hf12
        (fun h ↦ (hR_sub (i + 2) hz_R2).1.1 (h ▸ hx_in_X (i + 1)))
        (fun h ↦ Set.disjoint_left.mp (hR_disj (i + 2) i hi_ne) hz_R2 (h ▸ hf1_R))
        (fun h ↦ Set.disjoint_left.mp (hR_disj (i + 2) i hi_ne) hz_R2 (h ▸ hf2_R))
        (fun h ↦ (hR_sub i hf1_R).1.1 (h.symm ▸ hx_in_X (i + 2)))
        (fun h ↦ (hR_sub i hf2_R).1.1 (h.symm ▸ hx_in_X (i + 2))) hxf2_ne
        hnz_xi1 (hR_no_cross (i + 2) i hi_ne z.1 hz_R2 f1 hf1_R)
        (hR_no_cross (i + 2) i hi_ne z.1 hz_R2 f2 hf2_R)
        (hR_miss i f1 hf1_R) (hR_miss i f2 hf2_R) hnxf2

end Case1AndSubcase21

end Papers.arxiv_2604_25829
