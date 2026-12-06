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

public import Papers.arxiv_2604_25829.P5Subcase22

/-!
# Proposition 4.4 (`\label{3conP_5ind}`, `main.tex:1053-1201`)

Completes **Subcase 2.2** (`main.tex:1189-1196`, Branch B) and **Proposition 4.4
(`\label{3conP_5ind}`)** (`main.tex:1053-1201`) under standard Lean axioms:
* `subcase22_no_common_neighbor_absurd`: refutes separating triangles without a triple common
  neighbor in `H₂` on `11 ≤ Nat.card V` vertices.
* `not_three_cut_of_eleven_le` and `isVertexConnected_four_of_three_of_eleven_le`: every finite
  $3$-connected $P_5^{\mathrm{ind}}$-free topologically planar graph on `11 ≤ Nat.card V` vertices
  has no $3$-vertex cut-set (is $4$-vertex-connected).
* `isVertexConnected_five_of_four_of_twelve_le` and `isVertexConnected_six_of_five_of_thirteen_le`:
  vertex-deletion connectivity reductions (`main.tex:1198-1201`).
* **`threeConnected_ge_thirteen_not_isInducedSubgraphFree_pathFive`**: every finite $3$-connected
  topologically planar graph on `13 ≤ Nat.card V` vertices contains an induced $P_5$.

## Main declarations

* `subcase22_no_common_neighbor_absurd`.
* `not_three_cut_of_eleven_le`, `isVertexConnected_four_of_three_of_eleven_le`.
* `threeConnected_ge_thirteen_not_isInducedSubgraphFree_pathFive`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 1164–1196 (Subcase 2.2): `subcase22_no_common_neighbor_absurd`.
* Lines 1053–1201 (`Proposition \ref{3conP_5ind}`): `not_three_cut_of_eleven_le`,
  `isVertexConnected_four_of_three_of_eleven_le`,
  `threeConnected_ge_thirteen_not_isInducedSubgraphFree_pathFive`.

## Formalization notes

* Note on `main.tex:1191`: the prose claims "$u$ is also adjacent to $x_3$, otherwise $x_3bau$ is
  an induced $P_4$", overlooking the chord $bu$ on $\{x_3, b, a, u\}$. The proposition statement is
  unaffected: `subcase22_branchB_directed` handles both `G.Adj (x 2) u` and `¬ G.Adj (x 2) u`
  uniformly via a `128`-mask induced-$P_5$ certificate and planar minor exclusion on
  `11 ≤ Nat.card V`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Branch B of Subcase 2.2 (`main.tex:1189-1196`) and Complete Subcase 2.2 -/

section Subcase22Complete

private def branchBMaskAdj8 (bu2 b0 b1 b2 b4 b5 b6 : Bool) (i j : Fin 8) : Bool :=
  let p := min i.1 j.1
  let q := max i.1 j.1
  if p == q then false
  else if p == 0 then
    if q == 7 then b0 else (q == 1 || q == 2 || q == 3 || q == 4 || q == 6)
  else if p == 1 then if q == 7 then b1 else (q == 2 || q == 3 || q == 4)
  else if p == 2 then
    if q == 6 then bu2 else if q == 7 then b2 else (q == 3 || q == 5)
  else if p == 3 then false
  else if p == 4 then if q == 7 then b4 else (q == 5 || q == 6)
  else if p == 5 then if q == 7 then b5 else (q == 6)
  else if p == 6 then if q == 7 then b6 else false
  else false

private def branchBMaskGraph8 (bu2 b0 b1 b2 b4 b5 b6 : Bool) : SimpleGraph (Fin 8) where
  Adj i j := branchBMaskAdj8 bu2 b0 b1 b2 b4 b5 b6 i j = true
  symm := ⟨fun i j h ↦ by
    dsimp only [branchBMaskAdj8] at h ⊢
    rw [Nat.min_comm, Nat.max_comm]; exact h⟩
  loopless := ⟨fun i h ↦ by
    simp only [branchBMaskAdj8, Nat.min_self, Nat.max_self, beq_self_eq_true, ↓reduceIte] at h
    cases h⟩

private def isP5Tuple8 (adjB : Fin 8 → Fin 8 → Bool)
    (t : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) : Bool :=
  let (v0, v1, v2, v3, v4) := t
  (v0 != v2) && (v0 != v3) && (v0 != v4) && (v1 != v3) && (v1 != v4) && (v2 != v4) &&
  adjB v0 v1 && adjB v1 v2 && adjB v2 v3 && adjB v3 v4 &&
  !adjB v0 v2 && !adjB v0 v3 && !adjB v0 v4 && !adjB v1 v3 && !adjB v1 v4 && !adjB v2 v4

private lemma not_isInducedSubgraphFree_of_any_isP5Tuple8 {M : SimpleGraph (Fin 8)}
    {adjB : Fin 8 → Fin 8 → Bool} (hadj : ∀ i j, M.Adj i j ↔ adjB i j = true)
    {cands : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8)}
    (hcert : cands.any (isP5Tuple8 adjB) = true) :
    ¬ M.IsInducedSubgraphFree (pathGraph 5) := by
  intro hfree
  obtain ⟨⟨v0, v1, v2, v3, v4⟩, _, ht⟩ := List.any_eq_true.mp hcert
  dsimp only [isP5Tuple8] at ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne02, hne03⟩, hne04⟩, hne13⟩, hne14⟩, hne24⟩,
    h01⟩, h12⟩, h23⟩, h34⟩, hn02⟩, hn03⟩, hn04⟩, hn13⟩, hn14⟩, hn24⟩
  have hn : ∀ {a b}, adjB a b = false → ¬ M.Adj a b := fun hab hm ↦ by
    rw [hadj] at hm; exact Bool.false_ne_true (hab.symm.trans hm)
  exact mkInducedP5Absurd hfree
    ((hadj _ _).mpr h01) ((hadj _ _).mpr h12) ((hadj _ _).mpr h23) ((hadj _ _).mpr h34)
    hne02 hne03 hne04 hne13 hne14 hne24
    (hn hn02) (hn hn03) (hn hn04) (hn hn13) (hn hn14) (hn hn24)

private def branchBWitnesses8 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [(1, 2, 5, 6, 7), (1, 0, 6, 5, 7), (2, 1, 4, 6, 7), (3, 2, 5, 4, 7),
   (6, 4, 1, 2, 7), (3, 1, 4, 6, 7), (3, 0, 4, 5, 7), (3, 2, 7, 4, 6),
   (5, 6, 0, 1, 7), (3, 1, 7, 6, 5), (3, 0, 6, 5, 7), (3, 1, 4, 5, 7)]

private lemma branchBMaskGraph8_cert (bu2 b0 b1 b2 b4 b5 b6 : Bool) :
    (!(b0 && b1) &&
      !(branchBWitnesses8.any (isP5Tuple8 (branchBMaskAdj8 bu2 b0 b1 b2 b4 b5 b6)))) = true →
    ((b0 && b4 && b5) ||
     (b2 && b4 && b6) ||
     (b1 && b5 && b6) ||
     (bu2 && b0 && b2 && b4) ||
     (!b0 && !b1 && !b2 && b4 && b5 && b6) ||
     (!b1 && !b5 && !b6 && (!b2 || bu2) && (!b4 || (bu2 && b2 && !b0)))) = true := by
  cases bu2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> decide

private lemma subcase22_branchB_directed {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    {a b : V} (haH2 : a ∈ cutCompSet G X H₂) (hbH2 : b ∈ cutCompSet G X H₂) (hab : G.Adj a b)
    (hx0a : G.Adj (x 0) a) (hx1a : G.Adj (x 1) a) (hnx2a : ¬ G.Adj (x 2) a)
    (hnx0b : ¬ G.Adj (x 0) b) (hnx1b : ¬ G.Adj (x 1) b) (hx2b : G.Adj (x 2) b)
    (hf1 : ∀ K, ∃ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K, G.Adj a u ∨ G.Adj b u)
    (hf2_3 : ∀ K,
      (∀ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K, ¬ G.Adj (x 0) u) ∨
      (∀ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K, ¬ G.Adj (x 1) u))
    {K₀ : (G.induce (cutCompSet G X H₂ \ {a, b})).ConnectedComponent}
    (hK₀_b : ∃ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K₀, G.Adj b u)
    (hK₀_x0 : ∃ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K₀, G.Adj (x 0) u) : False := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  have hx_ne_a : ∀ i : Fin 3, x i ≠ a := fun i h ↦ haH2.1 (h ▸ hx_in_X i)
  have hx_ne_b : ∀ i : Fin 3, x i ≠ b := fun i h ↦ hbH2.1 (h ▸ hx_in_X i)
  obtain ⟨H₂', hH₂', hall_cc, hpart0, hsumV⟩ := two_components_of_three_cut hpl h3 hX3 hnc H₁
  have hH₂_eq : H₂ = H₂' := (hall_cc H₂).resolve_left hH.symm
  subst hH₂_eq
  let T : Set V := cutCompSet G X H₂ \ {a, b}
  have hp3_0 : HasInducedPathInto G X (x 0) H₂ 3 :=
    mkHasInducedPathThree (hx_in_X 0) haH2 hbH2 hx0a hab hnx0b
  have hp3_1 : HasInducedPathInto G X (x 1) H₂ 3 :=
    mkHasInducedPathThree (hx_in_X 1) haH2 hbH2 hx1a hab hnx1b
  have hp3_2 : HasInducedPathInto G X (x 2) H₂ 3 :=
    mkHasInducedPathThree (hx_in_X 2) hbH2 haH2 hx2b hab.symm hnx2a
  obtain ⟨h₁, hh₁_eq, hx_h₁⟩ := component_eq_one_of_all_three_indPathThree hpl h3 hfree hx_inj
    hX_eq hnc hH fun i ↦ by fin_cases i; exacts [hp3_0, hp3_1, hp3_2]
  have hh₁_mem : h₁ ∈ cutCompSet G X H₁ := hh₁_eq ▸ rfl
  have hH1_card1 : (cutCompSet G X H₁).ncard = 1 := by rw [hh₁_eq, Set.ncard_singleton]
  have hH2_ge7 : 7 ≤ (cutCompSet G X H₂).ncard := by omega
  obtain ⟨z₀, hz₀K₀, hx0_z₀⟩ := hK₀_x0
  obtain ⟨z₁, hz₁K₀, hb_z₁⟩ := hK₀_b
  have hK₀_nx1 : ∀ z ∈ indCompSet G T K₀, ¬ G.Adj (x 1) z :=
    (hf2_3 K₀).resolve_left fun h ↦ h z₀ hz₀K₀ hx0_z₀
  have hex_u : ∃ u ∈ indCompSet G T K₀, G.Adj (x 0) u ∧ G.Adj b u := by
    by_contra hnone; push Not at hnone
    obtain ⟨d, hd1, p, hp0, hpd, hpM, hp_int, _, _⟩ := exists_induced_path_between_sets
      (A := G.neighborSet (x 0) ∩ indCompSet G T K₀)
      (B := G.neighborSet b ∩ indCompSet G T K₀)
      (indCompSet_connected G T K₀) Set.inter_subset_right Set.inter_subset_right
      ⟨z₀, hx0_z₀, hz₀K₀⟩ ⟨z₁, hb_z₁, hz₁K₀⟩
      (Set.disjoint_left.mpr fun t ⟨htx0, htM⟩ ⟨htb, _⟩ ↦ hnone t htM htx0 htb)
    have hp0_H2 := (indCompSet_subset G T K₀ (hpM ⟨0, Nat.succ_pos d⟩)).1
    have hp1_M := hpM ⟨1, by omega⟩
    have hp1_H2 := (indCompSet_subset G T K₀ hp1_M).1
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 0)
        (mkHasInducedPathFour (hx_in_X 0) hp0_H2 hp1_H2 hbH2 hp0.1
          (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))) hpd.1.symm
          (fun h ↦ (indCompSet_subset G T K₀ (hpM 0)).2 (Or.inr h))
          (fun h ↦ hnone _ hp1_M h hpd.1) hnx0b
          (fun h ↦ hnone _ (hpM 0) hp0.1 h.symm))
    · have hp2_M := hpM ⟨2, by omega⟩
      have hp2_H2 := (indCompSet_subset G T K₀ hp2_M).1
      have hp1_nx0 : ¬ G.Adj (x 0) (p ⟨1, by omega⟩) := fun h ↦
        (hp_int ⟨1, by omega⟩ Nat.zero_lt_one (show 1 < d by omega)).1 ⟨h, hp1_M⟩
      have hp2_nx0 : ¬ G.Adj (x 0) (p ⟨2, by omega⟩) := by
        by_cases hd2 : d = 2
        · have heq : (⟨2, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hd2.symm
          rw [heq]; exact fun h ↦ hnone _ (hpM _) h hpd.1
        · exact fun h ↦
            (hp_int ⟨2, by omega⟩ (Nat.zero_lt_succ 1) (show 2 < d by omega)).1 ⟨h, hp2_M⟩
      exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 0)
        (mkHasInducedPathFour (hx_in_X 0) hp0_H2 hp1_H2 hp2_H2 hp0.1
          (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
          (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
          (fun h ↦ by have := congrArg Fin.val (p.injective h); dsimp at this; omega)
          hp1_nx0 hp2_nx0
          (fun h ↦ by have := pathGraph_adj.mp (p.map_rel_iff.mp h); dsimp at this; omega))
  obtain ⟨u, huK₀, hx0u, hbu⟩ := hex_u
  have huT := indCompSet_subset G T K₀ huK₀
  have hnx1u : ¬ G.Adj (x 1) u := hK₀_nx1 u huK₀
  have hau : G.Adj a u := by
    by_contra hnau
    exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 1)
      (mkHasInducedPathFour (hx_in_X 1) haH2 hbH2 huT.1 hx1a hab hbu
        (fun h ↦ huT.2 (Or.inl h.symm)) hnx1b hnx1u hnau)
  let T' : Set V := cutCompSet G X H₂ \ {a, b, u}
  have hT'_sub_T : T' ⊆ T := fun z ⟨hzH2, hnot⟩ ↦ ⟨hzH2, fun h ↦ hnot (h.elim Or.inl
    (Or.inr ∘ Or.inl))⟩
  have hT'_ge4 : 4 ≤ T'.ncard := by
    have habu_sub : ({a, b, u} : Set V) ⊆ cutCompSet G X H₂ := by
      rintro z (rfl | rfl | rfl)
      exacts [haH2, hbH2, huT.1]
    have habu3 : ({a, b, u} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem
          (by rintro (h | h); exacts [hab.ne h, huT.2 (Or.inl h.symm)]),
        Set.ncard_pair (fun h ↦ huT.2 (Or.inr h.symm))]
    have hsum : T'.ncard + ({a, b, u} : Set V).ncard = (cutCompSet G X H₂).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_of_subset habu_sub]
    omega
  have hz_class : ∀ z ∈ T',
      (¬ G.Adj (x 0) z ∧ ¬ G.Adj (x 1) z ∧ ¬ G.Adj (x 2) z ∧
        G.Adj a z ∧ G.Adj b z ∧ G.Adj u z) ∨
      (¬ G.Adj (x 1) z ∧ ¬ G.Adj b z ∧ ¬ G.Adj u z ∧
        (¬ G.Adj (x 2) z ∨ G.Adj (x 2) u) ∧
        (¬ G.Adj a z ∨ (G.Adj (x 2) u ∧ G.Adj (x 2) z ∧ ¬ G.Adj (x 0) z))) := by
    intro z hzT'
    have hzT := hT'_sub_T hzT'
    have hnot_both01 : ¬ (G.Adj (x 0) z ∧ G.Adj (x 1) z) := fun ⟨h0, h1⟩ ↦ by
      rcases hf2_3 ((G.induce T).connectedComponentMk ⟨z, hzT⟩) with hn0 | hn1
      · exact hn0 z ⟨hzT, rfl⟩ h0
      · exact hn1 z ⟨hzT, rfl⟩ h1
    let bu2 := decide (G.Adj (x 2) u)
    let b0 := decide (G.Adj (x 0) z)
    let b1 := decide (G.Adj (x 1) z)
    let b2 := decide (G.Adj (x 2) z)
    let b4 := decide (G.Adj a z)
    let b5 := decide (G.Adj b z)
    let b6 := decide (G.Adj u z)
    let vec : Fin 8 → V
      | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 1 | ⟨2, _⟩ => x 2 | ⟨3, _⟩ => h₁
      | ⟨4, _⟩ => a | ⟨5, _⟩ => b | ⟨6, _⟩ => u | ⟨_ + 7, _⟩ => z
    have hno_h₁ : ∀ w ∈ cutCompSet G X H₂, ¬ G.Adj h₁ w ∧ h₁ ≠ w := fun w hw ↦
      ⟨not_adj_cutCompSet_of_ne hH hh₁_mem hw,
       fun heq ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hh₁_mem (heq ▸ hw)⟩
    have hvec_inj : Function.Injective vec := by
      have hnotX_H1 : ∀ r : Fin 3, x r ≠ h₁ ∧ h₁ ≠ x r := fun r ↦
        ⟨fun h ↦ hh₁_mem.1 (h ▸ hx_in_X r), fun h ↦ hh₁_mem.1 (h.symm ▸ hx_in_X r)⟩
      have hnotX_H2 : ∀ w ∈ cutCompSet G X H₂, ∀ r : Fin 3, x r ≠ w ∧ w ≠ x r := fun w hw r ↦
        ⟨fun h ↦ hw.1 (h ▸ hx_in_X r), fun h ↦ hw.1 (h.symm ▸ hx_in_X r)⟩
      intro p q hpq
      fin_cases p <;> fin_cases q <;> dsimp only [vec] at hpq
      all_goals first
        | rfl
        | exact False.elim (hx_inj.ne (by decide) hpq)
        | exact False.elim ((hnotX_H1 0).1 hpq) | exact False.elim ((hnotX_H1 0).2 hpq)
        | exact False.elim ((hnotX_H1 1).1 hpq) | exact False.elim ((hnotX_H1 1).2 hpq)
        | exact False.elim ((hnotX_H1 2).1 hpq) | exact False.elim ((hnotX_H1 2).2 hpq)
        | exact False.elim ((hnotX_H2 a haH2 0).1 hpq)
        | exact False.elim ((hnotX_H2 a haH2 0).2 hpq)
        | exact False.elim ((hnotX_H2 a haH2 1).1 hpq)
        | exact False.elim ((hnotX_H2 a haH2 1).2 hpq)
        | exact False.elim ((hnotX_H2 a haH2 2).1 hpq)
        | exact False.elim ((hnotX_H2 a haH2 2).2 hpq)
        | exact False.elim ((hnotX_H2 b hbH2 0).1 hpq)
        | exact False.elim ((hnotX_H2 b hbH2 0).2 hpq)
        | exact False.elim ((hnotX_H2 b hbH2 1).1 hpq)
        | exact False.elim ((hnotX_H2 b hbH2 1).2 hpq)
        | exact False.elim ((hnotX_H2 b hbH2 2).1 hpq)
        | exact False.elim ((hnotX_H2 b hbH2 2).2 hpq)
        | exact False.elim ((hnotX_H2 u huT.1 0).1 hpq)
        | exact False.elim ((hnotX_H2 u huT.1 0).2 hpq)
        | exact False.elim ((hnotX_H2 u huT.1 1).1 hpq)
        | exact False.elim ((hnotX_H2 u huT.1 1).2 hpq)
        | exact False.elim ((hnotX_H2 u huT.1 2).1 hpq)
        | exact False.elim ((hnotX_H2 u huT.1 2).2 hpq)
        | exact False.elim ((hnotX_H2 z hzT.1 0).1 hpq)
        | exact False.elim ((hnotX_H2 z hzT.1 0).2 hpq)
        | exact False.elim ((hnotX_H2 z hzT.1 1).1 hpq)
        | exact False.elim ((hnotX_H2 z hzT.1 1).2 hpq)
        | exact False.elim ((hnotX_H2 z hzT.1 2).1 hpq)
        | exact False.elim ((hnotX_H2 z hzT.1 2).2 hpq)
        | exact False.elim ((hno_h₁ _ haH2).2 hpq)
        | exact False.elim ((hno_h₁ _ haH2).2 hpq.symm)
        | exact False.elim ((hno_h₁ _ hbH2).2 hpq)
        | exact False.elim ((hno_h₁ _ hbH2).2 hpq.symm)
        | exact False.elim ((hno_h₁ _ huT.1).2 hpq)
        | exact False.elim ((hno_h₁ _ huT.1).2 hpq.symm)
        | exact False.elim ((hno_h₁ _ hzT.1).2 hpq)
        | exact False.elim ((hno_h₁ _ hzT.1).2 hpq.symm)
        | exact False.elim (hab.ne hpq) | exact False.elim (hab.ne hpq.symm)
        | exact False.elim (huT.2 (Or.inl hpq.symm)) | exact False.elim (huT.2 (Or.inl hpq))
        | exact False.elim (huT.2 (Or.inr hpq.symm)) | exact False.elim (huT.2 (Or.inr hpq))
        | exact False.elim (hzT'.2 (Or.inl hpq.symm)) | exact False.elim (hzT'.2 (Or.inl hpq))
        | exact False.elim (hzT'.2 (Or.inr (Or.inl hpq.symm)))
        | exact False.elim (hzT'.2 (Or.inr (Or.inl hpq)))
        | exact False.elim (hzT'.2 (Or.inr (Or.inr hpq.symm)))
        | exact False.elim (hzT'.2 (Or.inr (Or.inr hpq)))
    let emb8 : branchBMaskGraph8 bu2 b0 b1 b2 b4 b5 b6 ↪g G :=
      { toFun := vec
        inj' := hvec_inj
        map_rel_iff' := @fun p q ↦ by
          have hsym_iff : ∀ {r s : Fin 8},
              (G.Adj (vec r) (vec s) ↔
                (branchBMaskGraph8 bu2 b0 b1 b2 b4 b5 b6).Adj r s) →
              (G.Adj (vec s) (vec r) ↔
                (branchBMaskGraph8 bu2 b0 b1 b2 b4 b5 b6).Adj s r) :=
            fun h ↦ (G.adj_comm _ _).trans
              (h.trans ((branchBMaskGraph8 bu2 b0 b1 b2 b4 b5 b6).adj_comm _ _))
          suffices ∀ r s : Fin 8, r.1 ≤ s.1 →
              (G.Adj (vec r) (vec s) ↔ (branchBMaskGraph8 bu2 b0 b1 b2 b4 b5 b6).Adj r s) by
            rcases le_total p.1 q.1 with hle | hge
            · exact this p q hle
            · exact hsym_iff (this q p hge)
          intro r s hrs
          fin_cases r <;> fin_cases s
          all_goals first
            | exact ((by decide : ¬ (_ ≤ _)) hrs).elim
            | (dsimp only [vec];
               change G.Adj _ _ ↔ branchBMaskAdj8 bu2 b0 b1 b2 b4 b5 b6 _ _ = true;
               first
                 | exact iff_of_false (G.loopless.irrefl _) Bool.false_ne_true
                 | exact iff_of_true (hx_tri _ _ (by decide)) rfl
                 | exact iff_of_true (hx_h₁ _) rfl
                 | exact iff_of_true hx0a rfl | exact iff_of_false hnx0b Bool.false_ne_true
                 | exact iff_of_true hx0u rfl
                 | exact iff_of_true hx1a rfl | exact iff_of_false hnx1b Bool.false_ne_true
                 | exact iff_of_false hnx1u Bool.false_ne_true
                 | exact iff_of_false hnx2a Bool.false_ne_true | exact iff_of_true hx2b rfl
                 | exact iff_of_false (hno_h₁ _ haH2).1 Bool.false_ne_true
                 | exact iff_of_false (hno_h₁ _ hbH2).1 Bool.false_ne_true
                 | exact iff_of_false (hno_h₁ _ huT.1).1 Bool.false_ne_true
                 | exact iff_of_false (hno_h₁ _ hzT.1).1 Bool.false_ne_true
                 | exact iff_of_true hab rfl | exact iff_of_true hau rfl
                 | exact iff_of_true hbu rfl
                 | exact (decide_eq_true_iff (p := G.Adj (x 2) u)).symm
                 | exact (decide_eq_true_iff (p := G.Adj (x 0) z)).symm
                 | exact (decide_eq_true_iff (p := G.Adj (x 1) z)).symm
                 | exact (decide_eq_true_iff (p := G.Adj (x 2) z)).symm
                 | exact (decide_eq_true_iff (p := G.Adj a z)).symm
                 | exact (decide_eq_true_iff (p := G.Adj b z)).symm
                 | exact (decide_eq_true_iff (p := G.Adj u z)).symm) }
    have hnoP5_true :
        (!(branchBWitnesses8.any (isP5Tuple8 (branchBMaskAdj8 bu2 b0 b1 b2 b4 b5 b6)))) =
          true := by
      rw [Bool.not_eq_true']
      by_contra htrue
      rw [Bool.not_eq_false] at htrue
      exact not_isInducedSubgraphFree_of_any_isP5Tuple8 (fun _ _ ↦ Iff.rfl) htrue
        fun ⟨f5⟩ ↦ hfree ⟨f5.trans emb8⟩
    have hnb01 : (!(b0 && b1)) = true := by
      simp only [b0, b1, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact not_and_or.mp hnot_both01
    have hcert := branchBMaskGraph8_cert bu2 b0 b1 b2 b4 b5 b6
      (Bool.and_eq_true_iff.mpr ⟨hnb01, hnoP5_true⟩)
    simp only [bu2, b0, b1, b2, b4, b5, b6, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hcert
    rcases hcert with ((((⟨⟨h0, h4⟩, h5⟩ | ⟨⟨h2, h4⟩, h6⟩) | ⟨⟨h1, h5⟩, h6⟩) |
        ⟨⟨⟨hu2, h0⟩, h2⟩, h4⟩) | h_abu) | h_nu
    · exact False.elim (not_k33_three_sing_vs_conn hpl
        (u₀ := x 1) (u₁ := u) (u₂ := z)
        (R₀ := {x 0}) (R₁ := {a}) (R₂ := {x 2, b})
        (fun h ↦ huT.1.1 (h ▸ hx_in_X 1))
        (fun h ↦ hzT.1.1 (h ▸ hx_in_X 1))
        (fun h ↦ hzT'.2 (Or.inr (Or.inr h.symm)))
        ⟨x 0, rfl⟩ ⟨a, rfl⟩ ⟨x 2, Or.inl rfl⟩
        (singleton_connected G _) (singleton_connected G _) (pair_connected hx2b)
        (Set.disjoint_singleton.mpr (hx_ne_a 0))
        (Set.disjoint_left.mpr fun t ht h2b ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          rcases h2b with h1 | h2
          · exact hx_inj.ne (by decide : (0 : Fin 3) ≠ 2) h1
          · exact hx_ne_b 0 h2)
        (Set.disjoint_left.mpr fun t ht h2b ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          rcases h2b with h1 | h2
          · exact hx_ne_a 2 h1.symm
          · exact hab.ne h2)
        (by
          rintro t ((rfl | rfl) | (rfl | rfl))
          · exact ⟨hx_inj.ne (by decide), fun h ↦ huT.1.1 (h ▸ hx_in_X 0),
              fun h ↦ hzT.1.1 (h ▸ hx_in_X 0)⟩
          · exact ⟨(hx_ne_a 1).symm, fun h ↦ huT.2 (Or.inl h.symm),
              fun h ↦ hzT'.2 (Or.inl h.symm)⟩
          · exact ⟨hx_inj.ne (by decide), fun h ↦ huT.1.1 (h ▸ hx_in_X 2),
              fun h ↦ hzT.1.1 (h ▸ hx_in_X 2)⟩
          · exact ⟨(hx_ne_b 1).symm, fun h ↦ huT.2 (Or.inr h.symm),
              fun h ↦ hzT'.2 (Or.inr (Or.inl h.symm))⟩)
        ⟨x 0, rfl, hx_tri 1 0 (by decide)⟩ ⟨a, rfl, hx1a⟩
        ⟨x 2, Or.inl rfl, hx_tri 1 2 (by decide)⟩
        ⟨x 0, rfl, hx0u.symm⟩ ⟨a, rfl, hau.symm⟩ ⟨b, Or.inr rfl, hbu.symm⟩
        ⟨x 0, rfl, h0.symm⟩ ⟨a, rfl, h4.symm⟩ ⟨b, Or.inr rfl, h5.symm⟩)
    · exact False.elim (not_k33_singletons hpl
        (u₀ := x 0) (u₁ := b) (u₂ := z)
        (v₀ := x 2) (v₁ := a) (v₂ := u)
        (hx_ne_b 0)
        (fun h ↦ hzT.1.1 (h ▸ hx_in_X 0))
        (fun h ↦ hzT'.2 (Or.inr (Or.inl h.symm)))
        (hx_ne_a 2)
        (fun h ↦ huT.1.1 (h ▸ hx_in_X 2))
        (fun h ↦ huT.2 (Or.inl h.symm))
        (hx_tri 0 2 (by decide)) hx0a hx0u
        hx2b.symm hab.symm hbu
        h2.symm h4.symm h6.symm)
    · exact False.elim (not_k33_three_sing_vs_conn hpl
        (u₀ := x 0) (u₁ := x 1) (u₂ := b)
        (R₀ := {x 2}) (R₁ := {a}) (R₂ := {u, z})
        (hx_inj.ne (by decide : (0 : Fin 3) ≠ 1))
        (hx_ne_b 0) (hx_ne_b 1)
        ⟨x 2, rfl⟩ ⟨a, rfl⟩ ⟨u, Or.inl rfl⟩
        (singleton_connected G _) (singleton_connected G _) (pair_connected h6)
        (Set.disjoint_singleton.mpr (hx_ne_a 2))
        (Set.disjoint_left.mpr fun t ht huz ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          rcases huz with h | h
          · exact huT.1.1 (h.symm ▸ hx_in_X 2)
          · exact hzT.1.1 (h.symm ▸ hx_in_X 2))
        (Set.disjoint_left.mpr fun t ht huz ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          rcases huz with h | h
          · exact huT.2 (Or.inl h.symm)
          · exact hzT'.2 (Or.inl h.symm))
        (by
          rintro t ((rfl | rfl) | (rfl | rfl))
          · exact ⟨hx_inj.ne (by decide), hx_inj.ne (by decide), hx_ne_b 2⟩
          · exact ⟨(hx_ne_a 0).symm, (hx_ne_a 1).symm, hab.ne⟩
          · exact ⟨fun h ↦ huT.1.1 (h.symm ▸ hx_in_X 0), fun h ↦ huT.1.1 (h.symm ▸ hx_in_X 1),
              fun h ↦ huT.2 (Or.inr h)⟩
          · exact ⟨fun h ↦ hzT.1.1 (h.symm ▸ hx_in_X 0), fun h ↦ hzT.1.1 (h.symm ▸ hx_in_X 1),
              fun h ↦ hzT'.2 (Or.inr (Or.inl h))⟩)
        ⟨x 2, rfl, hx_tri 0 2 (by decide)⟩ ⟨a, rfl, hx0a⟩ ⟨u, Or.inl rfl, hx0u⟩
        ⟨x 2, rfl, hx_tri 1 2 (by decide)⟩ ⟨a, rfl, hx1a⟩ ⟨z, Or.inr rfl, h1⟩
        ⟨x 2, rfl, hx2b.symm⟩ ⟨a, rfl, hab.symm⟩ ⟨u, Or.inl rfl, hbu⟩)
    · exact False.elim (not_k33_singletons hpl
        (u₀ := x 1) (u₁ := u) (u₂ := z)
        (v₀ := x 0) (v₁ := x 2) (v₂ := a)
        (fun h ↦ huT.1.1 (h ▸ hx_in_X 1))
        (fun h ↦ hzT.1.1 (h ▸ hx_in_X 1))
        (fun h ↦ hzT'.2 (Or.inr (Or.inr h.symm)))
        (hx_inj.ne (by decide : (0 : Fin 3) ≠ 2))
        (hx_ne_a 0) (hx_ne_a 2)
        (hx_tri 1 0 (by decide)) (hx_tri 1 2 (by decide)) hx1a
        hx0u.symm hu2.symm hau.symm
        h0.symm h2.symm h4.symm)
    · rcases h_abu with ⟨⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, h4⟩, h5⟩, h6⟩
      exact Or.inl ⟨hn0, hn1, hn2, h4, h5, h6⟩
    · rcases h_nu with ⟨⟨⟨⟨hn1, hn5⟩, hn6⟩, h2u⟩, ha_u⟩
      exact Or.inr ⟨hn1, hn5, hn6, h2u, ha_u.imp id fun ⟨⟨hu2, h2⟩, hn0⟩ ↦ ⟨hu2, h2, hn0⟩⟩
  have hM_has_u : ∀ M : (G.induce T').ConnectedComponent,
      ∃ z₁ ∈ indCompSet G T' M, G.Adj u z₁ ∧ G.Adj a z₁ ∧ G.Adj b z₁ := by
    intro M
    by_contra hno_u; push Not at hno_u
    have hM_nu : ∀ z ∈ indCompSet G T' M,
        ¬ G.Adj (x 1) z ∧ ¬ G.Adj b z ∧ ¬ G.Adj u z ∧
        (¬ G.Adj (x 2) z ∨ G.Adj (x 2) u) ∧
        (¬ G.Adj a z ∨ (G.Adj (x 2) u ∧ G.Adj (x 2) z ∧ ¬ G.Adj (x 0) z)) := fun z hzM ↦ by
      rcases hz_class z (indCompSet_subset G T' M hzM) with h1 | h2
      · exact False.elim (hno_u z hzM h1.2.2.2.2.2 h1.2.2.2.1 h1.2.2.2.2.1)
      · exact h2
    obtain ⟨m₀, hm₀M⟩ := indCompSet_nonempty G T' M
    let KT := (G.induce T).connectedComponentMk ⟨m₀, hT'_sub_T (indCompSet_subset G T' M hm₀M)⟩
    have hKT_eq : indCompSet G T KT = indCompSet G T' M := by
      ext w; constructor
      · intro hwKT
        obtain ⟨q⟩ := ConnectedComponent.exact hwKT.2.symm
        have hwalk : ∀ {r s : ↥T}, (G.induce T).Walk r s →
            r.1 ∈ indCompSet G T' M → s.1 ∈ indCompSet G T' M := by
          intro r s p
          induction p with
          | nil => exact id
          | @cons p₁ p₂ _ hp₁₂ _ ih =>
            intro hp₁M
            have hp₂_ne_u : p₂.1 ≠ u := fun heq ↦
              (hM_nu p₁.1 hp₁M).2.2.1 (heq ▸ (induce_adj.mp hp₁₂).symm)
            have hp₂T' : p₂.1 ∈ T' := ⟨p₂.2.1, fun h ↦ h.elim (fun ha ↦ p₂.2.2 (Or.inl ha))
              fun hbu' ↦ hbu'.elim (fun hb ↦ p₂.2.2 (Or.inr hb)) hp₂_ne_u⟩
            exact ih (indCompSet_closed_in hp₁M hp₂T' (induce_adj.mp hp₁₂))
        exact hwalk q hm₀M
      · intro hwM
        obtain ⟨q⟩ := (indCompSet_connected G T' M).preconnected ⟨w, hwM⟩ ⟨m₀, hm₀M⟩
        have hwalk2 : ∀ {r s : ↥(indCompSet G T' M)},
            (G.induce (indCompSet G T' M)).Walk r s →
            (G.induce T).Reachable ⟨r.1, hT'_sub_T r.2.1⟩ ⟨s.1, hT'_sub_T s.2.1⟩ := by
          intro r s p
          induction p with
          | nil => exact Reachable.refl _
          | @cons p₁ p₂ _ hp₁₂ _ ih =>
            have hstep : (G.induce T).Adj ⟨p₁.1, hT'_sub_T p₁.2.1⟩ ⟨p₂.1, hT'_sub_T p₂.2.1⟩ :=
              induce_adj.mpr (induce_adj.mp hp₁₂)
            exact hstep.reachable.trans ih
        exact ⟨hT'_sub_T hwM.1, ConnectedComponent.sound (hwalk2 q)⟩
    obtain ⟨z_a, hzaKT, hza_ab⟩ := hf1 KT
    rw [hKT_eq] at hzaKT
    have hza_a : G.Adj a z_a := hza_ab.resolve_right (hM_nu z_a hzaKT).2.1
    obtain ⟨hx2u, hx2_za, _⟩ := ((hM_nu z_a hzaKT).2.2.2.2).resolve_left (not_not.mpr hza_a)
    by_cases hx0M : ∃ z₀' ∈ indCompSet G T' M, G.Adj (x 0) z₀'
    · obtain ⟨z₀', hz₀'M, hx0_z₀'⟩ := hx0M
      exact not_k33_three_sing_vs_conn hpl
        (u₀ := x 0) (u₁ := x 2) (u₂ := a)
        (R₀ := {x 1}) (R₁ := {u}) (R₂ := indCompSet G T' M)
        (hx_inj.ne (by decide : (0 : Fin 3) ≠ 2))
        (hx_ne_a 0) (hx_ne_a 2)
        ⟨x 1, rfl⟩ ⟨u, rfl⟩ (indCompSet_nonempty G T' M)
        (singleton_connected G _) (singleton_connected G _) (indCompSet_connected G T' M)
        (Set.disjoint_singleton.mpr fun h ↦ huT.1.1 (h ▸ hx_in_X 1))
        (Set.disjoint_left.mpr fun t ht htM ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          exact (indCompSet_subset G T' M htM).1.1 (hx_in_X 1))
        (Set.disjoint_left.mpr fun t ht htM ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          exact (indCompSet_subset G T' M htM).2 (Or.inr (Or.inr rfl)))
        (by
          rintro t ((rfl | rfl) | htM)
          · exact ⟨hx_inj.ne (by decide), hx_inj.ne (by decide), hx_ne_a 1⟩
          · exact ⟨fun h ↦ huT.1.1 (h.symm ▸ hx_in_X 0), fun h ↦ huT.1.1 (h.symm ▸ hx_in_X 2),
              fun h ↦ huT.2 (Or.inl h)⟩
          · have htT' := indCompSet_subset G T' M htM
            exact ⟨fun h ↦ htT'.1.1 (h.symm ▸ hx_in_X 0), fun h ↦ htT'.1.1 (h.symm ▸ hx_in_X 2),
              fun h ↦ htT'.2 (Or.inl h)⟩)
        ⟨x 1, rfl, hx_tri 0 1 (by decide)⟩ ⟨u, rfl, hx0u⟩ ⟨z₀', hz₀'M, hx0_z₀'⟩
        ⟨x 1, rfl, hx_tri 2 1 (by decide)⟩ ⟨u, rfl, hx2u⟩ ⟨z_a, hzaKT, hx2_za⟩
        ⟨x 1, rfl, hx1a.symm⟩ ⟨u, rfl, hau⟩ ⟨z_a, hzaKT, hza_a⟩
    · push Not at hx0M
      refine not_closed_outside_of_ncard_le_two h3 (Y := {x 2, a}) (w := x 0)
        (Set.ncard_pair (hx_ne_a 2)).le (indCompSet_nonempty G T' M)
        (indCompSet_connected G T' M)
        (Set.disjoint_left.mpr fun t htM htY ↦ by
          have htT' := indCompSet_subset G T' M htM
          rcases htY with rfl | rfl
          · exact htT'.1.1 (hx_in_X 2)
          · exact htT'.2 (Or.inl rfl))
        (by simp [hx_inj.ne (by decide : (0 : Fin 3) ≠ 2), hx_ne_a 0])
        (fun hx0K ↦ (indCompSet_subset G T' M hx0K).1.1 (hx_in_X 0)) ?_
      intro p q hpM hq_notM hpq
      have hpT' := indCompSet_subset G T' M hpM
      rcases hpart0 q with hqX | hqH1 | hqH2
      · rw [hX_eq] at hqX
        rcases hqX with rfl | rfl | rfl
        · exact (hx0M p hpM hpq.symm).elim
        · exact ((hM_nu p hpM).1 hpq.symm).elim
        · simp
      · exact (not_adj_cutCompSet_of_ne hH.symm hpT'.1 hqH1 hpq).elim
      · by_cases hqa : q = a; · simp [hqa]
        by_cases hqb : q = b; · exact ((hM_nu p hpM).2.1 (hqb ▸ hpq.symm)).elim
        by_cases hqu : q = u; · exact ((hM_nu p hpM).2.2.1 (hqu ▸ hpq.symm)).elim
        exact (hq_notM (indCompSet_closed_in hpM ⟨hqH2, by simp [hqa, hqb, hqu]⟩ hpq)).elim
  have hT'_no_X : ∀ z ∈ T', ¬ G.Adj (x 0) z ∧ ¬ G.Adj (x 1) z ∧ ¬ G.Adj (x 2) z := by
    intro z hzT'
    let M := (G.induce T').connectedComponentMk ⟨z, hzT'⟩
    obtain ⟨z₁, hz₁M, hu_z₁, ha_z₁, hb_z₁⟩ := hM_has_u M
    rcases hz_class z hzT' with h1 | h2
    · exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
    · refine ⟨fun hx0z ↦ ?_, h2.1, fun hx2z ↦ ?_⟩
      · exact not_k5_three_sing_two_conn hpl (C₃ := {x 2, b}) (C₄ := indCompSet G T' M)
          hx0a hx0u hau
          ⟨x 2, Or.inl rfl⟩ (indCompSet_nonempty G T' M)
          (pair_connected hx2b) (indCompSet_connected G T' M)
          (Set.disjoint_left.mpr fun t ht2b htM ↦ by
            have htT' := indCompSet_subset G T' M htM
            rcases ht2b with rfl | rfl
            · exact htT'.1.1 (hx_in_X 2)
            · exact htT'.2 (Or.inr (Or.inl rfl)))
          (by
            rintro t ((rfl | rfl) | htM)
            · exact ⟨hx_inj.ne (by decide), hx_ne_a 2, fun h ↦ huT.1.1 (h ▸ hx_in_X 2)⟩
            · exact ⟨(hx_ne_b 0).symm, hab.ne.symm, fun h ↦ huT.2 (Or.inr h.symm)⟩
            · have htT' := indCompSet_subset G T' M htM
              exact ⟨fun h ↦ htT'.1.1 (h.symm ▸ hx_in_X 0), fun h ↦ htT'.2 (Or.inl h),
                fun h ↦ htT'.2 (Or.inr (Or.inr h))⟩)
          ⟨x 2, Or.inl rfl, hx_tri 0 2 (by decide)⟩ ⟨b, Or.inr rfl, hab⟩ ⟨b, Or.inr rfl, hbu.symm⟩
          ⟨z, ⟨hzT', rfl⟩, hx0z⟩ ⟨z₁, hz₁M, ha_z₁⟩ ⟨z₁, hz₁M, hu_z₁⟩
          ⟨b, Or.inr rfl, z₁, hz₁M, hb_z₁⟩
      · have hx2u : G.Adj (x 2) u := h2.2.2.2.1.resolve_left (not_not.mpr hx2z)
        exact not_k5_three_sing_two_conn hpl (C₃ := {x 0, a}) (C₄ := indCompSet G T' M)
          hx2b hx2u hbu
          ⟨x 0, Or.inl rfl⟩ (indCompSet_nonempty G T' M)
          (pair_connected hx0a) (indCompSet_connected G T' M)
          (Set.disjoint_left.mpr fun t ht0a htM ↦ by
            have htT' := indCompSet_subset G T' M htM
            rcases ht0a with rfl | rfl
            · exact htT'.1.1 (hx_in_X 0)
            · exact htT'.2 (Or.inl rfl))
          (by
            rintro t ((rfl | rfl) | htM)
            · exact ⟨hx_inj.ne (by decide), hx_ne_b 0, fun h ↦ huT.1.1 (h ▸ hx_in_X 0)⟩
            · exact ⟨(hx_ne_a 2).symm, hab.ne, fun h ↦ huT.2 (Or.inl h.symm)⟩
            · have htT' := indCompSet_subset G T' M htM
              exact ⟨fun h ↦ htT'.1.1 (h.symm ▸ hx_in_X 2), fun h ↦ htT'.2 (Or.inr (Or.inl h)),
                fun h ↦ htT'.2 (Or.inr (Or.inr h))⟩)
          ⟨x 0, Or.inl rfl, hx_tri 2 0 (by decide)⟩ ⟨a, Or.inr rfl, hab.symm⟩
          ⟨x 0, Or.inl rfl, hx0u.symm⟩
          ⟨z, ⟨hzT', rfl⟩, hx2z⟩ ⟨z₁, hz₁M, hb_z₁⟩ ⟨z₁, hz₁M, hu_z₁⟩
          ⟨a, Or.inr rfl, z₁, hz₁M, ha_z₁⟩
  let Z_abu : Set V := {a, b, u}
  let z_abu : Fin 3 → V | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨_ + 2, _⟩ => u
  have hzabu_inj : Function.Injective z_abu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [z_abu] at hij
    exacts [rfl, False.elim (hab.ne hij), False.elim (huT.2 (Or.inl hij.symm)),
      False.elim (hab.ne hij.symm), rfl, False.elim (huT.2 (Or.inr hij.symm)),
      False.elim (huT.2 (Or.inl hij)), False.elim (huT.2 (Or.inr hij)), rfl]
  have hzabu_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (z_abu i) (z_abu j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [z_abu]
    exacts [(hij rfl).elim, hab, hau, hab.symm, (hij rfl).elim, hbu,
      hau.symm, hbu.symm, (hij rfl).elim]
  have hZabu_3 : Z_abu.ncard = 3 := ncard_eq_three_of_fin3_inj hzabu_inj rfl
  have hM_cut : ∀ M : (G.induce T').ConnectedComponent,
      ¬ (G.induce Z_abuᶜ).Connected ∧
      ∃ F : (G.induce Z_abuᶜ).ConnectedComponent,
        cutCompSet G Z_abu F = indCompSet G T' M := fun M ↦
    cutCompSet_of_closed_outside (Y := Z_abu) (w := x 0)
      (indCompSet_nonempty G T' M) (indCompSet_connected G T' M)
      (Set.disjoint_left.mpr fun t htM htZ ↦ by
        have htT' := indCompSet_subset G T' M htM
        rcases htZ with rfl | rfl | rfl
        · exact htT'.2 (Or.inl rfl)
        · exact htT'.2 (Or.inr (Or.inl rfl))
        · exact htT'.2 (Or.inr (Or.inr rfl)))
      (by
        rintro (h | h | h)
        exacts [hx_ne_a 0 h, hx_ne_b 0 h, huT.1.1 (h ▸ hx_in_X 0)])
      (fun hx0M ↦ (indCompSet_subset G T' M hx0M).1.1 (hx_in_X 0))
      (fun p q hpM hq_notM hpq ↦ by
        have hpT' := indCompSet_subset G T' M hpM
        rcases hpart0 q with hqX | hqH1 | hqH2
        · rw [hX_eq] at hqX
          rcases hqX with rfl | rfl | rfl
          · exact ((hT'_no_X p hpT').1 hpq.symm).elim
          · exact ((hT'_no_X p hpT').2.1 hpq.symm).elim
          · exact ((hT'_no_X p hpT').2.2 hpq.symm).elim
        · exact (not_adj_cutCompSet_of_ne hH.symm hpT'.1 hqH1 hpq).elim
        · by_cases hqZ : q ∈ Z_abu
          · exact hqZ
          · exact (hq_notM (indCompSet_closed_in hpM ⟨hqH2, hqZ⟩ hpq)).elim)
  obtain ⟨t₀, ht₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T'.ncard ≠ 0)
  let M₀ := (G.induce T').connectedComponentMk ⟨t₀, ht₀⟩
  obtain ⟨hncZ, F₁, hF₁⟩ := hM_cut M₀
  obtain ⟨F₂, hF₂, hallF, hpartF, _⟩ := two_components_of_three_cut hpl h3 hZabu_3 hncZ F₁
  have hX_sub_F2 : X ⊆ cutCompSet G Z_abu F₂ := fun t htX ↦ by
    rcases hpartF t with hZ | h1 | h2
    · rcases hZ with rfl | rfl | rfl
      · exact (haH2.1 htX).elim
      · exact (hbH2.1 htX).elim
      · exact (huT.1.1 htX).elim
    · exact ((indCompSet_subset G T' M₀ (hF₁ ▸ h1)).1.1 htX).elim
    · exact h2
  have hT'_eq_F1 : T' = cutCompSet G Z_abu F₁ := by
    ext z; constructor
    · intro hzT'
      let Mz := (G.induce T').connectedComponentMk ⟨z, hzT'⟩
      obtain ⟨_, Fz, hFz⟩ := hM_cut Mz
      have hFz_eq1 : Fz = F₁ := (hallF Fz).resolve_right fun heq ↦
        (indCompSet_subset G T' Mz (hFz ▸ heq ▸ hX_sub_F2 (hx_in_X 0))).1.1 (hx_in_X 0)
      exact hFz_eq1 ▸ hFz.symm ▸ ⟨hzT', rfl⟩
    · exact fun hzF1 ↦ indCompSet_subset G T' M₀ (hF₁ ▸ hzF1)
  have hF1_ncard : (cutCompSet G Z_abu F₁).ncard = T'.ncard := congrArg Set.ncard hT'_eq_F1.symm
  have hF2_ge3 : 3 ≤ (cutCompSet G Z_abu F₂).ncard := by
    have := Set.ncard_le_ncard hX_sub_F2 (Set.toFinite _)
    omega
  exact no_both_components_ge_three hpl h3 hfree hzabu_inj hzabu_tri
    (show Z_abu = {z_abu 0, z_abu 1, z_abu 2} from rfl) hncZ hF₂.symm (by omega) hF2_ge3

private lemma subcase22_core {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hH1_le2 : (cutCompSet G X H₁).ncard ≤ 2)
    {a b : V} (haH2 : a ∈ cutCompSet G X H₂) (hbH2 : b ∈ cutCompSet G X H₂) (hab : G.Adj a b)
    (hx0a : G.Adj (x 0) a) (hx1a : G.Adj (x 1) a) (hnx2a : ¬ G.Adj (x 2) a)
    (hnx1b : ¬ G.Adj (x 1) b) (hx2b : G.Adj (x 2) b) : False := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  have hx_ne_a : ∀ i : Fin 3, x i ≠ a := fun i h ↦ haH2.1 (h ▸ hx_in_X i)
  obtain ⟨H₂', hH₂', hall_cc, hpart0, _⟩ := two_components_of_three_cut hpl h3 hX3 hnc H₁
  have hH₂_eq : H₂ = H₂' := (hall_cc H₂).resolve_left hH.symm
  subst hH₂_eq
  let T : Set V := cutCompSet G X H₂ \ {a, b}
  have hf1 : ∀ K, ∃ u ∈ indCompSet G T K, G.Adj a u ∨ G.Adj b u := fun K ↦ by
    by_contra hnab; push Not at hnab
    obtain ⟨u₀, hu₀K⟩ := indCompSet_nonempty G T K
    have hu₀T := indCompSet_subset G T K hu₀K
    obtain ⟨p⟩ := (cutCompSet_connected G X H₂).preconnected ⟨u₀, hu₀T.1⟩ ⟨a, haH2⟩
    have hstay : ∀ {r s : ↥(cutCompSet G X H₂)},
        (G.induce (cutCompSet G X H₂)).Walk r s → r.1 ∈ indCompSet G T K →
        s.1 ∈ indCompSet G T K := by
      intro r s q
      induction q with
      | nil => exact id
      | @cons p₁ p₂ _ hp₁₂ _ ih =>
        intro hp₁K
        have hadj := induce_adj.mp hp₁₂
        have hp₂_ne_a : p₂.1 ≠ a := fun h ↦ (hnab p₁.1 hp₁K).1 (h ▸ hadj.symm)
        have hp₂_ne_b : p₂.1 ≠ b := fun h ↦ (hnab p₁.1 hp₁K).2 (h ▸ hadj.symm)
        exact ih (indCompSet_closed_in hp₁K ⟨p₂.2, by simp [hp₂_ne_a, hp₂_ne_b]⟩ hadj)
    exact (indCompSet_subset G T K (hstay p hu₀K)).2 (Or.inl rfl)
  have hf3 : ∀ K, ∃ u ∈ indCompSet G T K, G.Adj (x 2) u ∨ G.Adj b u := fun K ↦ by
    by_contra hmiss; push Not at hmiss
    let Y_a : Set V := {x 0, x 1, a}
    have hYa3 : Y_a.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by
          simp [hx_inj.ne (by decide : (0 : Fin 3) ≠ 1), hx_ne_a 0]),
        Set.ncard_pair (hx_ne_a 1)]
    obtain ⟨hncYa, F_K, hFK⟩ := cutCompSet_of_closed_outside (Y := Y_a) (w := x 2)
      (indCompSet_nonempty G T K) (indCompSet_connected G T K)
      (Set.disjoint_left.mpr fun z hzK hzY ↦ by
        have hzT := indCompSet_subset G T K hzK
        rcases hzY with rfl | rfl | rfl
        · exact hzT.1.1 (hx_in_X 0)
        · exact hzT.1.1 (hx_in_X 1)
        · exact hzT.2 (Or.inl rfl))
      (by simp [Y_a, hx_inj.ne (by decide : (2 : Fin 3) ≠ 0),
        hx_inj.ne (by decide : (2 : Fin 3) ≠ 1), hx_ne_a 2])
      (fun hx2K ↦ (indCompSet_subset G T K hx2K).1.1 (hx_in_X 2))
      (fun u v huK hv_notK huv ↦ by
        have huT := indCompSet_subset G T K huK
        rcases hpart0 v with hvX | hvH1 | hvH2
        · rw [hX_eq] at hvX
          rcases hvX with rfl | rfl | rfl
          · simp [Y_a]
          · simp [Y_a]
          · exact ((hmiss u huK).1 huv.symm).elim
        · exact (not_adj_cutCompSet_of_ne hH.symm huT.1 hvH1 huv).elim
        · by_cases hva : v = a; · simp [Y_a, hva]
          by_cases hvb : v = b; · exact ((hmiss u huK).2 (hvb ▸ huv.symm)).elim
          exact (hv_notK (indCompSet_closed_in huK ⟨hvH2, by simp [hva, hvb]⟩ huv)).elim)
    obtain ⟨c, hcF, hac⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hYa3 hncYa F_K
      (by simp [Y_a] : a ∈ Y_a)
    have hcK : c.1 ∈ indCompSet G T K := hFK ▸ ⟨c.2, hcF⟩
    have hcT := indCompSet_subset G T K hcK
    obtain ⟨h₁, hh₁H1, hx2_h₁⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₁
      (hx_in_X 2)
    exact mkInducedP5Absurd hfree hac.symm hab hx2b.symm hx2_h₁
      (fun h ↦ hcT.2 (Or.inr h)) (fun h ↦ hcT.1.1 (h ▸ hx_in_X 2))
      (fun h ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH.symm) hcT.1 (h ▸ ⟨h₁.2, hh₁H1⟩))
      (fun h ↦ haH2.1 (h ▸ hx_in_X 2))
      (fun h ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH.symm) haH2 (h ▸ ⟨h₁.2, hh₁H1⟩))
      (fun h ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH.symm) hbH2 (h ▸ ⟨h₁.2, hh₁H1⟩))
      (fun h ↦ (hmiss c.1 hcK).2 h.symm)
      (fun h ↦ (hmiss c.1 hcK).1 h.symm)
      (not_adj_cutCompSet_of_ne hH.symm hcT.1 ⟨h₁.2, hh₁H1⟩)
      (fun h ↦ hnx2a h.symm)
      (not_adj_cutCompSet_of_ne hH.symm haH2 ⟨h₁.2, hh₁H1⟩)
      (not_adj_cutCompSet_of_ne hH.symm hbH2 ⟨h₁.2, hh₁H1⟩)
  have hf2_3 : ∀ K,
      (∀ u ∈ indCompSet G T K, ¬ G.Adj (x 0) u) ∨
      (∀ u ∈ indCompSet G T K, ¬ G.Adj (x 1) u) := by
    intro K
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨⟨u₀, hu₀K, hx0_u₀⟩, ⟨u₁, hu₁K, hx1_u₁⟩⟩
    obtain ⟨u₂, hu₂K, hu₂_2b⟩ := hf3 K
    obtain ⟨w₀, hw₀H1, hx0_w₀⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₁
      (hx_in_X 0)
    obtain ⟨w₁, hw₁H1, hx1_w₁⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₁
      (hx_in_X 1)
    obtain ⟨w₂, hw₂H1, hx2_w₂⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₁
      (hx_in_X 2)
    let L : Fin 3 → Set V | ⟨0, _⟩ => {x 0} | ⟨1, _⟩ => {x 1} | ⟨_ + 2, _⟩ => {x 2, b}
    let R : Fin 3 → Set V
      | ⟨0, _⟩ => cutCompSet G X H₁ | ⟨1, _⟩ => {a} | ⟨_ + 2, _⟩ => indCompSet G T K
    refine not_k33_branch_sets hpl L R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> dsimp only [L]
      exacts [⟨x 0, rfl⟩, ⟨x 1, rfl⟩, ⟨x 2, Or.inl rfl⟩]
    · intro j; fin_cases j <;> dsimp only [R]
      exacts [cutCompSet_nonempty G X H₁, ⟨a, rfl⟩, indCompSet_nonempty G T K]
    · intro i; fin_cases i <;> dsimp only [L]
      exacts [singleton_connected G _, singleton_connected G _, pair_connected hx2b]
    · intro j; fin_cases j <;> dsimp only [R]
      exacts [cutCompSet_connected G X H₁, singleton_connected G _, indCompSet_connected G T K]
    · intro i₁ i₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [L] at hz1 hz2
      · exact hne rfl
      · rw [Set.mem_singleton_iff] at hz1 hz2
        exact hx_inj.ne (by decide : (0 : Fin 3) ≠ 1) (hz1.symm.trans hz2)
      · rw [Set.mem_singleton_iff] at hz1; subst hz1
        rcases hz2 with h | h
        · exact hx_inj.ne (by decide : (0 : Fin 3) ≠ 2) h
        · exact hbH2.1 (h ▸ hx_in_X 0)
      · rw [Set.mem_singleton_iff] at hz1 hz2
        exact hx_inj.ne (by decide : (1 : Fin 3) ≠ 0) (hz1.symm.trans hz2)
      · exact hne rfl
      · rw [Set.mem_singleton_iff] at hz1; subst hz1
        rcases hz2 with h | h
        · exact hx_inj.ne (by decide : (1 : Fin 3) ≠ 2) h
        · exact hbH2.1 (h ▸ hx_in_X 1)
      · rw [Set.mem_singleton_iff] at hz2; subst hz2
        rcases hz1 with h | h
        · exact hx_inj.ne (by decide : (0 : Fin 3) ≠ 2) h
        · exact hbH2.1 (h.symm ▸ hx_in_X 0)
      · rw [Set.mem_singleton_iff] at hz2; subst hz2
        rcases hz1 with h | h
        · exact hx_inj.ne (by decide : (1 : Fin 3) ≠ 2) h
        · exact hbH2.1 (h.symm ▸ hx_in_X 1)
      · exact hne rfl
    · intro j₁ j₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [R] at hz1 hz2
      · exact hne rfl
      · rw [Set.mem_singleton_iff] at hz2; subst hz2
        exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hz1 haH2
      · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hz1
          (indCompSet_subset G T K hz2).1
      · rw [Set.mem_singleton_iff] at hz1; subst hz1
        exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hz2 haH2
      · exact hne rfl
      · rw [Set.mem_singleton_iff] at hz1; subst hz1
        exact (indCompSet_subset G T K hz2).2 (Or.inl rfl)
      · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hz2
          (indCompSet_subset G T K hz1).1
      · rw [Set.mem_singleton_iff] at hz2; subst hz2
        exact (indCompSet_subset G T K hz1).2 (Or.inl rfl)
      · exact hne rfl
    · intro i j; rw [Set.disjoint_left]; intro z hzL hzR
      fin_cases i <;> fin_cases j <;> dsimp only [L, R] at hzL hzR
      · rw [Set.mem_singleton_iff] at hzL; subst hzL; exact hzR.1 (hx_in_X 0)
      · rw [Set.mem_singleton_iff] at hzL hzR; subst hzL hzR; exact haH2.1 (hx_in_X 0)
      · rw [Set.mem_singleton_iff] at hzL; subst hzL
        exact (indCompSet_subset G T K hzR).1.1 (hx_in_X 0)
      · rw [Set.mem_singleton_iff] at hzL; subst hzL; exact hzR.1 (hx_in_X 1)
      · rw [Set.mem_singleton_iff] at hzL hzR; subst hzL hzR; exact haH2.1 (hx_in_X 1)
      · rw [Set.mem_singleton_iff] at hzL; subst hzL
        exact (indCompSet_subset G T K hzR).1.1 (hx_in_X 1)
      · rcases hzL with rfl | rfl
        · exact hzR.1 (hx_in_X 2)
        · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hzR hbH2
      · rw [Set.mem_singleton_iff] at hzR; subst hzR
        rcases hzL with h | h
        · exact haH2.1 (h ▸ hx_in_X 2)
        · exact hab.ne h
      · have hzT := indCompSet_subset G T K hzR
        rcases hzL with rfl | rfl
        · exact hzT.1.1 (hx_in_X 2)
        · exact hzT.2 (Or.inr rfl)
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp only [L, R]
      · exact ⟨x 0, rfl, w₀.1, ⟨w₀.2, hw₀H1⟩, hx0_w₀⟩
      · exact ⟨x 0, rfl, a, rfl, hx0a⟩
      · exact ⟨x 0, rfl, u₀, hu₀K, hx0_u₀⟩
      · exact ⟨x 1, rfl, w₁.1, ⟨w₁.2, hw₁H1⟩, hx1_w₁⟩
      · exact ⟨x 1, rfl, a, rfl, hx1a⟩
      · exact ⟨x 1, rfl, u₁, hu₁K, hx1_u₁⟩
      · exact ⟨x 2, Or.inl rfl, w₂.1, ⟨w₂.2, hw₂H1⟩, hx2_w₂⟩
      · exact ⟨b, Or.inr rfl, a, rfl, hab.symm⟩
      · rcases hu₂_2b with h2 | hb
        · exact ⟨x 2, Or.inl rfl, u₂, hu₂K, h2⟩
        · exact ⟨b, Or.inr rfl, u₂, hu₂K, hb⟩
  by_cases hx0b : G.Adj (x 0) b
  · exact subcase22_branchA_absurd hV11 hpl h3 hfree hx_inj hx_tri hX_eq hnc hH hH1_le2
      haH2 hbH2 hab hx0a hx1a hnx2a hx0b hnx1b hx2b hf1 hf2_3
  · have hex_Kb : ∃ K : (G.induce T).ConnectedComponent,
        (∃ u ∈ indCompSet G T K, G.Adj b u) ∧
        ((∃ u ∈ indCompSet G T K, G.Adj (x 0) u) ∨
         (∃ u ∈ indCompSet G T K, G.Adj (x 1) u)) := by
      by_contra hnone; push Not at hnone
      let Ub : Set V := insert b {v : V | ∃ hv : v ∈ T,
        ∃ u ∈ indCompSet G T ((G.induce T).connectedComponentMk ⟨v, hv⟩), G.Adj b u}
      have hUb_conn : (G.induce Ub).Connected := by
        have hwalk_T : ∀ {K} (hu : ∃ u ∈ indCompSet G T K, G.Adj b u)
            {z : V} (hzK : z ∈ indCompSet G T K),
            (G.induce Ub).Reachable ⟨b, Or.inl rfl⟩ ⟨z, Or.inr ⟨hzK.1, hzK.2.symm ▸ hu⟩⟩ := by
          intro K ⟨u₀, hu₀K, hbu₀⟩ z hzK
          have hu₀Ub : u₀ ∈ Ub := Or.inr ⟨hu₀K.1, hu₀K.2.symm ▸ ⟨u₀, hu₀K, hbu₀⟩⟩
          have hb_step : (G.induce Ub).Adj ⟨b, Or.inl rfl⟩ ⟨u₀, hu₀Ub⟩ := induce_adj.mpr hbu₀
          obtain ⟨q⟩ := (indCompSet_connected G T K).preconnected ⟨u₀, hu₀K⟩ ⟨z, hzK⟩
          have hlift : ∀ {r s : ↥(indCompSet G T K)},
              (G.induce (indCompSet G T K)).Walk r s →
              (G.induce Ub).Reachable ⟨r.1, Or.inr ⟨r.2.1, r.2.2.symm ▸ ⟨u₀, hu₀K, hbu₀⟩⟩⟩
                ⟨s.1, Or.inr ⟨s.2.1, s.2.2.symm ▸ ⟨u₀, hu₀K, hbu₀⟩⟩⟩ := by
            intro r s p
            induction p with
            | nil => exact Reachable.refl _
            | @cons p₁ p₂ _ hp₁₂ _ ih =>
              have hstep : (G.induce Ub).Adj
                  ⟨p₁.1, Or.inr ⟨p₁.2.1, p₁.2.2.symm ▸ ⟨u₀, hu₀K, hbu₀⟩⟩⟩
                  ⟨p₂.1, Or.inr ⟨p₂.2.1, p₂.2.2.symm ▸ ⟨u₀, hu₀K, hbu₀⟩⟩⟩ :=
                induce_adj.mpr (induce_adj.mp hp₁₂)
              exact hstep.reachable.trans ih
          exact hb_step.reachable.trans (hlift q)
        refine (connected_iff _).mpr ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_, ⟨⟨b, Or.inl rfl⟩⟩⟩
        have hbp : (G.induce Ub).Reachable ⟨b, Or.inl rfl⟩ ⟨p, hp⟩ := by
          rcases hp with rfl | ⟨hpT, hbu⟩
          · exact Reachable.refl _
          · exact hwalk_T hbu ⟨hpT, rfl⟩
        have hbq : (G.induce Ub).Reachable ⟨b, Or.inl rfl⟩ ⟨q, hq⟩ := by
          rcases hq with rfl | ⟨hqT, hbu⟩
          · exact Reachable.refl _
          · exact hwalk_T hbu ⟨hqT, rfl⟩
        exact hbp.symm.trans hbq
      refine not_closed_outside_of_ncard_le_two h3 (Y := {a, x 2}) (w := x 0)
        (Set.ncard_pair (hx_ne_a 2).symm).le ⟨b, Or.inl rfl⟩ hUb_conn
        (Set.disjoint_left.mpr fun z hzUb hzY ↦ by
          rcases hzUb with rfl | ⟨hzT, _⟩ <;> rcases hzY with h1 | h2
          · exact hab.ne.symm h1
          · exact hbH2.1 (h2 ▸ hx_in_X 2)
          · exact hzT.2 (Or.inl h1)
          · exact hzT.1.1 (h2 ▸ hx_in_X 2))
        (by simp [hx_ne_a 0, hx_inj.ne (by decide : (0 : Fin 3) ≠ 2)])
        (fun hx0Ub ↦ by
          rcases hx0Ub with h | ⟨hx0T, _⟩
          · exact hbH2.1 (h.symm ▸ hx_in_X 0)
          · exact hx0T.1.1 (hx_in_X 0)) ?_
      intro p q hpUb hq_notUb hpq
      rcases hpUb with hpb | ⟨hpT, hbu⟩
      · rw [hpb] at hpq
        rcases hpart0 q with hqX | hqH1 | hqH2
        · rw [hX_eq] at hqX
          rcases hqX with rfl | rfl | rfl
          · exact (hx0b hpq.symm).elim
          · exact (hnx1b hpq.symm).elim
          · simp
        · exact (not_adj_cutCompSet_of_ne hH.symm hbH2 hqH1 hpq).elim
        · by_cases hqa : q = a; · simp [hqa]
          by_cases hqb : q = b; · exact (G.loopless.irrefl b (hqb ▸ hpq)).elim
          have hqT : q ∈ T := ⟨hqH2, by simp [hqa, hqb]⟩
          exact (hq_notUb (Or.inr ⟨hqT, q, ⟨hqT, rfl⟩, hpq⟩)).elim
      · rcases hpart0 q with hqX | hqH1 | hqH2
        · rw [hX_eq] at hqX
          rcases hqX with rfl | rfl | rfl
          · exact ((hnone _ hbu).1 p ⟨hpT, rfl⟩ hpq.symm).elim
          · exact ((hnone _ hbu).2 p ⟨hpT, rfl⟩ hpq.symm).elim
          · simp
        · exact (not_adj_cutCompSet_of_ne hH.symm hpT.1 hqH1 hpq).elim
        · by_cases hqa : q = a; · simp [hqa]
          by_cases hqb : q = b; · exact (hq_notUb (hqb ▸ Or.inl rfl)).elim
          have hqT : q ∈ T := ⟨hqH2, by simp [hqa, hqb]⟩
          have hsame : (G.induce T).connectedComponentMk ⟨q, hqT⟩ =
              (G.induce T).connectedComponentMk ⟨p, hpT⟩ :=
            ConnectedComponent.sound (induce_adj.mpr hpq.symm).reachable
          exact (hq_notUb (Or.inr ⟨hqT, hsame ▸ hbu⟩)).elim
    rcases hex_Kb with ⟨K₀, hK₀_b, hK₀_0 | hK₀_1⟩
    · exact subcase22_branchB_directed hV11 hpl h3 hfree hx_inj hx_tri hX_eq hnc hH
        haH2 hbH2 hab hx0a hx1a hnx2a hx0b hnx1b hx2b hf1 hf2_3 hK₀_b hK₀_0
    · let x' : Fin 3 → V | ⟨0, _⟩ => x 1 | ⟨1, _⟩ => x 0 | ⟨_ + 2, _⟩ => x 2
      have hx'_inj : Function.Injective x' := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [x'] at hij
        all_goals first | rfl | exact False.elim (hx_inj.ne (by decide) hij)
      have hx'_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x' i) (x' j) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [x']
        all_goals first | exact (hij rfl).elim | exact hx_tri _ _ (by decide)
      have hX_eq' : X = {x' 0, x' 1, x' 2} := by
        rw [hX_eq]; ext z; dsimp only [x']
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      exact subcase22_branchB_directed hV11 hpl h3 hfree hx'_inj hx'_tri hX_eq' hnc hH
        haH2 hbH2 hab hx1a hx0a hnx2a hnx1b hx0b hx2b hf1 (fun K ↦ (hf2_3 K).symm) hK₀_b hK₀_1

/-- **Subcase 2.2 of `Proposition \ref{3conP_5ind}` (`main.tex:1164-1196`)**: on `11 ≤ Nat.card V`
vertices, if `X = {x 0, x 1, x 2}` is a separating triangle with `(cutCompSet G X H₁).ncard ≤ 2`,
`N(x 0) ∩ N(x 1) ∩ H₂` is nonempty, and no vertex of `H₂` is adjacent to all three of `x 0, x 1,
x 2`, we obtain a contradiction. -/
theorem subcase22_no_common_neighbor_absurd {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hH1_le2 : (cutCompSet G X H₁).ncard ≤ 2)
    (hinter : (G.neighborSet (x 0) ∩ G.neighborSet (x 1) ∩ cutCompSet G X H₂).Nonempty)
    (hno_cn : ∀ z ∈ cutCompSet G X H₂, ¬ (G.Adj (x 0) z ∧ G.Adj (x 1) z ∧ G.Adj (x 2) z)) :
    False := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  obtain ⟨a, ⟨hx0a, hx1a⟩, haH2⟩ := hinter
  have hnx2a : ¬ G.Adj (x 2) a := fun h ↦ hno_cn a haH2 ⟨hx0a, hx1a, h⟩
  obtain ⟨w₂, hw₂H2, hx2_w₂⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₂
    (hx_in_X 2)
  let N₂ : Set V := G.neighborSet (x 2) ∩ cutCompSet G X H₂
  obtain ⟨d, hd1, p, hp0, hpd, hpH2, hp_int, _, _⟩ := exists_induced_path_between_sets
    (A := N₂) (B := {a})
    (cutCompSet_connected G X H₂) Set.inter_subset_right (Set.singleton_subset_iff.mpr haH2)
    ⟨w₂.1, hx2_w₂, w₂.2, hw₂H2⟩ ⟨a, rfl⟩
    (Set.disjoint_singleton_right.mpr fun h ↦ hnx2a h.1)
  rw [Set.mem_singleton_iff] at hpd
  have hd_eq1 : d = 1 := by
    by_contra hne1
    have hp1_nx2 : ¬ G.Adj (x 2) (p ⟨1, by omega⟩) := fun h ↦
      (hp_int ⟨1, by omega⟩ Nat.zero_lt_one (show 1 < d by omega)).1 ⟨h, hpH2 ⟨1, by omega⟩⟩
    have hp2_nx2 : ¬ G.Adj (x 2) (p ⟨2, by omega⟩) := by
      by_cases hd2 : d = 2
      · have heq : (⟨2, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hd2.symm
        rw [heq, hpd]; exact hnx2a
      · exact fun h ↦
          (hp_int ⟨2, by omega⟩ (Nat.zero_lt_succ 1) (show 2 < d by omega)).1
            ⟨h, hpH2 ⟨2, by omega⟩⟩
    exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 2)
      (mkHasInducedPathFour (hx_in_X 2) (hpH2 ⟨0, Nat.succ_pos d⟩) (hpH2 ⟨1, by omega⟩)
        (hpH2 ⟨2, by omega⟩) hp0.1
        (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
        (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
        (fun h ↦ by have := congrArg Fin.val (p.injective h); dsimp at this; omega)
        hp1_nx2 hp2_nx2
        (fun h ↦ by have := pathGraph_adj.mp (p.map_rel_iff.mp h); dsimp at this; omega))
  subst hd_eq1
  let b := p 0
  have hbH2 : b ∈ cutCompSet G X H₂ := hpH2 0
  have hx2b : G.Adj (x 2) b := hp0.1
  have hab : G.Adj a b := (hpd ▸ p.map_rel_iff.mpr (by decide : (pathGraph 2).Adj 0 1)).symm
  by_cases hnx1b : ¬ G.Adj (x 1) b
  · exact subcase22_core hV11 hpl h3 hfree hx_inj hx_tri hX_eq hnc hH hH1_le2
      haH2 hbH2 hab hx0a hx1a hnx2a hnx1b hx2b
  · push Not at hnx1b
    have hnx0b : ¬ G.Adj (x 0) b := fun hx0b ↦ hno_cn b hbH2 ⟨hx0b, hnx1b, hx2b⟩
    let x' : Fin 3 → V | ⟨0, _⟩ => x 1 | ⟨1, _⟩ => x 0 | ⟨_ + 2, _⟩ => x 2
    have hx'_inj : Function.Injective x' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [x'] at hij
      exacts [rfl, False.elim (absurd (hx_inj hij) (by decide)),
        False.elim (absurd (hx_inj hij) (by decide)),
        False.elim (absurd (hx_inj hij) (by decide)), rfl,
        False.elim (absurd (hx_inj hij) (by decide)),
        False.elim (absurd (hx_inj hij) (by decide)),
        False.elim (absurd (hx_inj hij) (by decide)), rfl]
    have hx'_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x' i) (x' j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [x']
      exacts [(hij rfl).elim, hx_tri 1 0 (by decide), hx_tri 1 2 (by decide),
        hx_tri 0 1 (by decide), (hij rfl).elim, hx_tri 0 2 (by decide),
        hx_tri 2 1 (by decide), hx_tri 2 0 (by decide), (hij rfl).elim]
    have hX_eq' : X = {x' 0, x' 1, x' 2} := by
      rw [hX_eq]; ext z; dsimp only [x']
      constructor <;> rintro (rfl | rfl | rfl) <;> simp
    exact subcase22_core hV11 hpl h3 hfree hx'_inj hx'_tri hX_eq' hnc hH hH1_le2
      haH2 hbH2 hab hx1a hx0a hnx2a hnx0b hx2b

end Subcase22Complete

/-! ### 2. Eliminating 3/4/5-Cuts and Proposition 4.4 -/

section PropositionThreeConnected

/-- Every finite $3$-connected $P_5^{\mathrm{ind}}$-free topologically planar graph on
`11 ≤ Nat.card V` vertices has no separating $3$-set (`main.tex:1067-1196`). -/
theorem not_three_cut_of_eleven_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {X : Set V} (hX : X.ncard = 3) :
    (G.induce Xᶜ).Connected := by
  classical
  by_contra hnc
  obtain ⟨hpl', hfree'⟩ :=
    addCliqueOn_cut_isTopologicallyPlanar_and_pathFiveFree hpl h3 hfree hX hnc
  let G' := addCliqueOn G X
  have h3' : G'.IsVertexConnected 3 := addCliqueOn_isVertexConnected h3 X
  have hind_eq : G'.induce Xᶜ = G.induce Xᶜ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, G', addCliqueOn_adj]
    exact ⟨fun h ↦ h.elim id fun ⟨_, huX, _⟩ ↦ (hu huX).elim, Or.inl⟩
  have hnc' : ¬ (G'.induce Xᶜ).Connected := hind_eq ▸ hnc
  obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, hX_eq0⟩ := Set.ncard_eq_three.mp hX
  let x : Fin 3 → V | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => x₁ | ⟨_ + 2, _⟩ => x₂
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [x] at hij
    exacts [rfl, False.elim (hx01 hij), False.elim (hx02 hij),
      False.elim (hx01 hij.symm), rfl, False.elim (hx12 hij),
      False.elim (hx02 hij.symm), False.elim (hx12 hij.symm), rfl]
  have hX_eq : X = {x 0, x 1, x 2} := hX_eq0
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  have hx_tri : ∀ i j : Fin 3, i ≠ j → G'.Adj (x i) (x j) := fun i j hij ↦
    addCliqueOn_adj.mpr (Or.inr ⟨fun h ↦ hij (@hx_inj i j h), hx_in_X i, hx_in_X j⟩)
  have hXc_ne : Xᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, Set.ncard_univ] at hX; omega
  obtain ⟨u₀, hu₀⟩ := hXc_ne
  let H_a := (G'.induce Xᶜ).connectedComponentMk ⟨u₀, hu₀⟩
  obtain ⟨H_b, hHab, _, _, hsum_ab⟩ :=
    two_components_of_three_cut (G := G') hpl' h3' hX hnc' H_a
  have hle2_one : (cutCompSet G' X H_a).ncard ≤ 2 ∨ (cutCompSet G' X H_b).ncard ≤ 2 := by
    by_contra hboth; push Not at hboth
    exact no_both_components_ge_three hpl' h3' hfree' hx_inj hx_tri hX_eq hnc' hHab.symm
      hboth.1 hboth.2
  have hrun : ∀ (H₁ H₂ : (G'.induce Xᶜ).ConnectedComponent), H₁ ≠ H₂ →
      (cutCompSet G' X H₁).ncard ≤ 2 →
      3 + (cutCompSet G' X H₁).ncard + (cutCompSet G' X H₂).ncard = Nat.card V → False := by
    intro H₁ H₂ hH hH1_le2 hsumV
    by_cases hdisj : ∀ i j : Fin 3, i ≠ j →
        Disjoint (G'.neighborSet (x i) ∩ cutCompSet G' X H₂)
          (G'.neighborSet (x j) ∩ cutCompSet G' X H₂)
    · exact case1_disjoint_neighbors_absurd hV11 hpl' h3' hfree' hx_inj hx_tri hX_eq hnc' hH
        hsumV hdisj
    · by_cases hcn : ∃ w ∈ cutCompSet G' X H₂, ∀ i : Fin 3, G'.Adj (x i) w
      · obtain ⟨w, hw, hxw⟩ := hcn
        refine subcase21_common_neighbor_absurd hV11 hpl' h3' hfree' ?_ hx_inj hx_tri hX_eq hnc'
          hH hH1_le2 hw hxw
        intro y hy_inj hy_tri Y hY_eq hncY F₁ F₂ hF hF1_le2 hinter hno_cn
        let y' : Fin 3 → V | ⟨0, _⟩ => y 0 | ⟨1, _⟩ => y 2 | ⟨_ + 2, _⟩ => y 1
        have hy'_inj : Function.Injective y' := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp only [y'] at hab
          exacts [rfl, False.elim (absurd (hy_inj hab) (by decide)),
            False.elim (absurd (hy_inj hab) (by decide)),
            False.elim (absurd (hy_inj hab) (by decide)), rfl,
            False.elim (absurd (hy_inj hab) (by decide)),
            False.elim (absurd (hy_inj hab) (by decide)),
            False.elim (absurd (hy_inj hab) (by decide)), rfl]
        have hy'_tri : ∀ a b : Fin 3, a ≠ b → G'.Adj (y' a) (y' b) := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp only [y']
          exacts [(hab rfl).elim, hy_tri 0 2 (by decide), hy_tri 0 1 (by decide),
            hy_tri 2 0 (by decide), (hab rfl).elim, hy_tri 2 1 (by decide),
            hy_tri 1 0 (by decide), hy_tri 1 2 (by decide), (hab rfl).elim]
        have hY_eq' : Y = {y' 0, y' 1, y' 2} := by
          rw [hY_eq]; ext z; dsimp only [y']
          constructor <;> rintro (rfl | rfl | rfl) <;> simp
        exact subcase22_no_common_neighbor_absurd hV11 hpl' h3' hfree' hy'_inj hy'_tri hY_eq'
          hncY hF hF1_le2 hinter fun z hz ⟨h0, h2, h1⟩ ↦ hno_cn z hz ⟨h0, h1, h2⟩
      · push Not at hdisj hcn
        obtain ⟨i, j, hij, hn_disj⟩ := hdisj
        rw [Set.not_disjoint_iff] at hn_disj
        obtain ⟨a₀, ⟨ha_i, haH2⟩, ⟨ha_j, _⟩⟩ := hn_disj
        let k : Fin 3 := -(i + j)
        have hki : k ≠ i := by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
        have hkj : k ≠ j := by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
        let x' : Fin 3 → V | ⟨0, _⟩ => x i | ⟨1, _⟩ => x j | ⟨_ + 2, _⟩ => x k
        have hx'_inj : Function.Injective x' := by
          intro p q hpq
          fin_cases p <;> fin_cases q <;> dsimp only [x'] at hpq
          exacts [rfl, False.elim (hij (@hx_inj i j hpq)),
            False.elim (hki.symm (@hx_inj i k hpq)),
            False.elim (hij.symm (@hx_inj j i hpq)), rfl,
            False.elim (hkj.symm (@hx_inj j k hpq)),
            False.elim (hki (@hx_inj k i hpq)),
            False.elim (hkj (@hx_inj k j hpq)), rfl]
        have hx'_tri : ∀ p q : Fin 3, p ≠ q → G'.Adj (x' p) (x' q) := by
          intro p q hpq
          fin_cases p <;> fin_cases q <;> dsimp only [x']
          exacts [(hpq rfl).elim, hx_tri i j hij, hx_tri i k hki.symm,
            hx_tri j i hij.symm, (hpq rfl).elim, hx_tri j k hkj.symm,
            hx_tri k i hki, hx_tri k j hkj, (hpq rfl).elim]
        have hX_eq' : X = {x' 0, x' 1, x' 2} := by
          have hfin3 : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
          rw [hX_eq]
          rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
          · exact (hij rfl).elim
          · dsimp only [x', k]; rw [show (-(0 + 1) : Fin 3) = 2 by decide]
          · ext z; dsimp only [x', k]; rw [show (-(0 + 2) : Fin 3) = 1 by decide]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (hz | hz | hz) <;> simp [hz]
          · ext z; dsimp only [x', k]; rw [show (-(1 + 0) : Fin 3) = 2 by decide]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (hz | hz | hz) <;> simp [hz]
          · exact (hij rfl).elim
          · ext z; dsimp only [x', k]; rw [show (-(1 + 2) : Fin 3) = 0 by decide]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (hz | hz | hz) <;> simp [hz]
          · ext z; dsimp only [x', k]; rw [show (-(2 + 0) : Fin 3) = 1 by decide]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (hz | hz | hz) <;> simp [hz]
          · ext z; dsimp only [x', k]; rw [show (-(2 + 1) : Fin 3) = 0 by decide]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (hz | hz | hz) <;> simp [hz]
          · exact (hij rfl).elim
        exact subcase22_no_common_neighbor_absurd hV11 hpl' h3' hfree' hx'_inj hx'_tri hX_eq'
          hnc' hH hH1_le2 ⟨a₀, ⟨ha_i, ha_j⟩, haH2⟩ fun z hz ⟨h0, h1, h2⟩ ↦ by
            obtain ⟨r, hr⟩ := hcn z hz
            have hidx : r = i ∨ r = j ∨ r = k := by
              fin_cases i <;> fin_cases j <;> fin_cases r <;>
                first | exact (hij rfl).elim | decide
            rcases hidx with rfl | rfl | rfl
            exacts [hr h0, hr h1, hr h2]
  rcases hle2_one with ha | hb
  · exact hrun H_a H_b hHab.symm ha hsum_ab
  · exact hrun H_b H_a hHab hb (by omega)

/-- Every finite $3$-connected $P_5^{\mathrm{ind}}$-free topologically planar graph on
`11 ≤ Nat.card V` vertices is $4$-vertex-connected. -/
theorem isVertexConnected_four_of_three_of_eleven_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) : G.IsVertexConnected 4 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : 4 + 1 ≤ Nat.card V),
    fun {s} hs ↦ ?_⟩
  have hs_le3 : s.ncard ≤ 3 := by
    rw [← (Set.toFinite s).cast_ncard_eq] at hs
    have hlt : s.ncard < 4 := by exact_mod_cast hs
    omega
  by_cases hs3 : s.ncard = 3
  · exact (not_three_cut_of_eleven_le hV11 hpl h3 hfree hs3).preconnected
  · exact (connected_of_ncard_lt_of_isVertexConnected (k := 3) h3
      (show s.ncard < 3 by omega)).preconnected

private lemma isVertexConnected_succ_of_delete_step.{u} {k m : ℕ} (hkm : k + 2 ≤ m)
    (hstep : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      m ≤ Nat.card W → H.IsTopologicallyPlanar → H.IsVertexConnected k →
      H.IsInducedSubgraphFree (pathGraph 5) → H.IsVertexConnected ((k + 1 : ℕ) : ℕ∞))
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (hVm : m + 1 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar)
    (hk1 : G.IsVertexConnected ((k + 1 : ℕ) : ℕ∞))
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) :
    G.IsVertexConnected ((k + 2 : ℕ) : ℕ∞) := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : (k + 2) + 1 ≤ Nat.card V),
    fun {X} hX ↦ ?_⟩
  have hX_le : X.ncard ≤ k + 1 := by
    rw [← (Set.toFinite X).cast_ncard_eq] at hX
    have hlt : X.ncard < k + 2 := by exact_mod_cast hX
    omega
  by_cases hX_lt : X.ncard < k + 1
  · exact (connected_of_ncard_lt_of_isVertexConnected hk1 hX_lt).preconnected
  · have hX_eq : X.ncard = k + 1 := by omega
    obtain ⟨v, hvX⟩ := Set.nonempty_of_ncard_ne_zero (by omega : X.ncard ≠ 0)
    let W := {t : V // t ≠ v}
    let H : SimpleGraph W := G.induce {t : V | t ≠ v}
    have hcardW : m ≤ Nat.card W := by
      have hc : Nat.card W = Nat.card V - 1 := operation_natCard_verts v
      omega
    have hplH : H.IsTopologicallyPlanar := hpl.induce _
    have hfreeH : H.IsInducedSubgraphFree (pathGraph 5) := hfree.induce _
    have hkH : H.IsVertexConnected k := by
      rw [isVertexConnected_iff]
      refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : k + 1 ≤ Nat.card W),
        fun {S} hS ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
      have hS_lt : S.ncard < k := by
        rw [← (Set.toFinite S).cast_ncard_eq] at hS
        exact_mod_cast hS
      let Y : Set V := insert v (Subtype.val '' S)
      have hY_lt : Y.ncard < k + 1 := by
        dsimp only [Y]
        have hle1 := Set.ncard_insert_le v (Subtype.val '' S)
        have hle2 := Set.ncard_image_le (Set.toFinite S) (f := Subtype.val)
        omega
      have haY : a.1 ∉ Y := by
        rintro (h | ⟨s, hs, hval⟩)
        · exact a.2 h
        · exact ha (Subtype.ext hval.symm ▸ hs)
      have hbY : b.1 ∉ Y := by
        rintro (h | ⟨s, hs, hval⟩)
        · exact b.2 h
        · exact hb (Subtype.ext hval.symm ▸ hs)
      obtain ⟨p⟩ := (connected_of_ncard_lt_of_isVertexConnected hk1 hY_lt).preconnected
        ⟨a.1, haY⟩ ⟨b.1, hbY⟩
      have hwalk : ∀ {r q : ↥Yᶜ}, (G.induce Yᶜ).Walk r q →
          (H.induce Sᶜ).Reachable ⟨⟨r.1, fun h ↦ r.2 (Or.inl h)⟩,
            fun hs ↦ r.2 (Or.inr ⟨_, hs, rfl⟩)⟩
            ⟨⟨q.1, fun h ↦ q.2 (Or.inl h)⟩, fun hs ↦ q.2 (Or.inr ⟨_, hs, rfl⟩)⟩ := by
        intro r q w
        induction w with
        | nil => exact Reachable.refl _
        | @cons p₁ p₂ _ hp₁₂ _ ih =>
          have hstep : (H.induce Sᶜ).Adj
              ⟨⟨p₁.1, fun h ↦ p₁.2 (Or.inl h)⟩, fun hs ↦ p₁.2 (Or.inr ⟨_, hs, rfl⟩)⟩
              ⟨⟨p₂.1, fun h ↦ p₂.2 (Or.inl h)⟩, fun hs ↦ p₂.2 (Or.inr ⟨_, hs, rfl⟩)⟩ :=
            induce_adj.mpr (induce_adj.mpr (induce_adj.mp hp₁₂))
          exact hstep.reachable.trans ih
      exact hwalk p
    have hk1H : H.IsVertexConnected ((k + 1 : ℕ) : ℕ∞) := hstep hcardW hplH hkH hfreeH
    let X' : Set W := {t : W | t.1 ∈ X}
    have hX'_lt : X'.ncard < k + 1 := by
      have himg : Subtype.val '' X' = X \ {v} := by
        ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨t, htv⟩, htX, htz⟩ ↦ ⟨htz ▸ htX, htz ▸ htv⟩,
          fun ⟨hzX, hzv⟩ ↦ ⟨⟨z, hzv⟩, hzX, rfl⟩⟩
      have hnc_img : (Subtype.val '' X').ncard = X'.ncard :=
        Set.ncard_image_of_injective X' Subtype.val_injective
      rw [himg] at hnc_img
      have hdiff := Set.ncard_sdiff_singleton_add_one hvX (Set.toFinite X)
      omega
    intro ⟨a, haX⟩ ⟨b, hbX⟩
    have hav : a ≠ v := fun h ↦ haX (h ▸ hvX)
    have hbv : b ≠ v := fun h ↦ hbX (h ▸ hvX)
    obtain ⟨p⟩ := (connected_of_ncard_lt_of_isVertexConnected hk1H hX'_lt).preconnected
      ⟨⟨a, hav⟩, haX⟩ ⟨⟨b, hbv⟩, hbX⟩
    have hwalk2 : ∀ {r q : ↥X'ᶜ}, (H.induce X'ᶜ).Walk r q →
        (G.induce Xᶜ).Reachable ⟨r.1.1, r.2⟩ ⟨q.1.1, q.2⟩ := by
      intro r q w
      induction w with
      | nil => exact Reachable.refl _
      | @cons p₁ p₂ _ hp₁₂ _ ih =>
        have hstep : (G.induce Xᶜ).Adj ⟨p₁.1.1, p₁.2⟩ ⟨p₂.1.1, p₂.2⟩ :=
          induce_adj.mpr (induce_adj.mp (induce_adj.mp hp₁₂))
        exact hstep.reachable.trans ih
    exact hwalk2 p

/-- **Proposition 4.4 (`\label{3conP_5ind}`, `main.tex:1053-1201`)**: every finite $3$-connected
topologically planar graph on `13 ≤ Nat.card V` vertices contains an induced $P_5$. -/
theorem threeConnected_ge_thirteen_not_isInducedSubgraphFree_pathFive.{u} {V : Type u} [Finite V]
    {G : SimpleGraph V} (hV13 : 13 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar)
    (h3 : G.IsVertexConnected 3) : ¬ G.IsInducedSubgraphFree (pathGraph 5) := by
  intro hfree
  classical
  have hstep4 : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      11 ≤ Nat.card W → H.IsTopologicallyPlanar → H.IsVertexConnected 3 →
      H.IsInducedSubgraphFree (pathGraph 5) → H.IsVertexConnected 4 :=
    fun hW hp hc hf ↦ isVertexConnected_four_of_three_of_eleven_le hW hp hc hf
  have hstep5 : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      12 ≤ Nat.card W → H.IsTopologicallyPlanar → H.IsVertexConnected 4 →
      H.IsInducedSubgraphFree (pathGraph 5) → H.IsVertexConnected 5 :=
    fun hW hp hc hf ↦ isVertexConnected_succ_of_delete_step (k := 3) (m := 11) (by decide)
      hstep4 hW hp hc hf
  have h4 : G.IsVertexConnected 4 := hstep4 (H := G) (by omega) hpl h3 hfree
  have h5 : G.IsVertexConnected 5 := hstep5 (H := G) (by omega) hpl h4 hfree
  have h6 : G.IsVertexConnected 6 :=
    isVertexConnected_succ_of_delete_step (k := 4) (m := 12) (by decide) hstep5 hV13 hpl h5 hfree
  let _ : Fintype V := Fintype.ofFinite V
  have hedge_le : G.edgeSet.ncard ≤ 3 * Nat.card V - 6 :=
    (ncard_edgeSet_le_inducedPlanarExtremalNumber hpl hfree).trans
      (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) (pathGraph 5))
  have hex_deg5 : ∃ u : V, G.degree u ≤ 5 := by
    by_contra hall6; push Not at hall6
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hlow : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ Nat.succ_le_of_lt (hall6 v)
    have hc_edge : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    have hc_vert : Fintype.card V = Nat.card V := (Nat.card_eq_fintype_card).symm
    omega
  obtain ⟨u, hu5⟩ := hex_deg5
  let N_u : Set V := G.neighborSet u
  have hNu_lt6 : N_u.ncard < 6 := by
    rw [show N_u = ↑(G.neighborFinset u) by ext z; simp [N_u], Set.ncard_coe_finset,
      G.card_neighborFinset_eq_degree]
    omega
  have hrem_ge7 : 7 ≤ (Set.univ \ insert u N_u).ncard := by
    have hu_not : u ∉ N_u := G.loopless.irrefl u
    have hins : (insert u N_u).ncard = 1 + N_u.ncard := by
      rw [Set.ncard_insert_of_notMem hu_not (Set.toFinite _)]; omega
    have hpart : (Set.univ \ insert u N_u).ncard + (insert u N_u).ncard = Nat.card V := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_of_subset (Set.subset_univ _), Set.ncard_univ]
    omega
  obtain ⟨w, _, hw_not⟩ := Set.nonempty_of_ncard_ne_zero
    (by omega : (Set.univ \ insert u N_u).ncard ≠ 0)
  have hu_not_Nu : u ∈ N_uᶜ := G.loopless.irrefl u
  have hw_not_Nu : w ∈ N_uᶜ := fun h ↦ hw_not (Or.inr h)
  have hwu : w ≠ u := fun h ↦ hw_not (Or.inl h)
  obtain ⟨p⟩ := (connected_of_ncard_lt_of_isVertexConnected h6 hNu_lt6).preconnected
    ⟨u, hu_not_Nu⟩ ⟨w, hw_not_Nu⟩
  cases p with
  | nil => exact hwu rfl
  | @cons _ z _ huz _ => exact z.2 (induce_adj.mp huz)

end PropositionThreeConnected

end Papers.arxiv_2604_25829
