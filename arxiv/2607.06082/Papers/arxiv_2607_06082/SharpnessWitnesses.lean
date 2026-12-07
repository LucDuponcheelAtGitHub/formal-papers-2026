module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06082.Colorings

import Papers.arxiv_2607_06082.ExtremalBounds

/-!
# Statement-Sharpness Witnesses: Monochromatic Colorings and the Two-Edge Star

This module provides explicit sharpness witnesses clarifying two phrasing points in
Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`):

1. **Monochromatic colorings (`IsBicolored` vs `IsAtMostBicolored`)**: any constant coloring
   never makes a subhypergraph strictly `2`-colored (`IsBicolored`), whereas balanced triangles are
   at most `2`-colored (`IsAtMostBicolored`).
2. **Two-edge $r$-uniform star and acyclic-coloring parenthetical phrasing**: for every $r \ge 2$,
   `twoEdgeStar r` on `Fin (2 * r - 1)` has maximum degree `2` and star chromatic number `2`,
   whereas requiring every connected bicolored subhypergraph of size at least `2` to be a cycle of
   length at least `3` forces at least `3` colors.

## Main declarations

- `Papers.arxiv_2607_06082.not_isBicolored_const_coloring`,
  `Papers.arxiv_2607_06082.exists_coloring_forall_not_isBicolored_balancedTriangle`:
  monochromatic colorings separating `IsBicolored` from `IsAtMostBicolored`.
- `Papers.arxiv_2607_06082.twoEdgeStar`,
  `Papers.arxiv_2607_06082.twoEdgeStar_isSubhypergraph_completeUniform`,
  `Papers.arxiv_2607_06082.twoEdgeStar_maxDegree_eq_two`,
  `Papers.arxiv_2607_06082.twoEdgeStar_starChromaticNumber_eq_two`,
  `Papers.arxiv_2607_06082.exists_properColoring_fin_three_twoEdgeStar`,
  `Papers.arxiv_2607_06082.three_le_of_properColoring_bicolored_isCycleOfLength`: explicit
  `2`-edge $r$-uniform star witness.

## Source correspondence

- Lemma 8 (`submission_arxiv2026.tex:298-303`, Sec. 3.2):
  `not_isBicolored_const_coloring`, `exists_coloring_forall_not_isBicolored_balancedTriangle`.
- Section 2 (`submission_arxiv2026.tex:118-166`):
  `twoEdgeStar` and its coloring properties.

## Formalization Notes

Documents the distinction between `IsBicolored` and `IsAtMostBicolored` in Lemma 8
(`submission_arxiv2026.tex:298-303`) and the parenthetical phrasing of acyclic coloring in
Section 2 (`submission_arxiv2026.tex:118-166`).
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph
open scoped Finset

/-! ### 3. Monochromatic colorings: `IsBicolored` vs `IsAtMostBicolored` -/

section MonochromaticColorings

/-- No hypergraph is strictly bicolored (`IsBicolored`) under a constant vertex coloring. -/
theorem not_isBicolored_const_coloring {V C : Type*} (H' : Hypergraph V) (a : C) :
    ¬ IsBicolored H' (fun _ ↦ a) := by
  intro hbi
  obtain ⟨-, hcard⟩ := (isBicolored_def H' (fun _ ↦ a)).mp hbi
  have hsub : (fun _ : V ↦ a) '' V(H') ⊆ ({a} : Set C) := by
    rintro _ ⟨_, -, rfl⟩
    rfl
  have hle : ((fun _ : V ↦ a) '' V(H')).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.finite_singleton a)).trans_eq (Set.ncard_singleton a)
  omega

/-- For any `r n x : ℕ` with `1 ≤ x`, there exists a palette coloring `c : Fin n → Fin x` (namely a
constant coloring) under which no balanced triangle subhypergraph of any `H : Hypergraph (Fin n)` is
strictly bicolored (`IsBicolored`), while every balanced triangle subhypergraph is at most bicolored
(`IsAtMostBicolored`). -/
theorem exists_coloring_forall_not_isBicolored_balancedTriangle (r n : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    ∃ c : Fin n → Fin x,
      ∀ (H H' : Hypergraph (Fin n)), H'.IsSubhypergraph H → IsBalancedTriangle H' r →
        ¬ IsBicolored H' c ∧ (2 ≤ r → IsAtMostBicolored H' c) := by
  let a : Fin x := ⟨0, hx⟩
  refine ⟨fun _ ↦ a, fun _ H' _ _ ↦ ⟨not_isBicolored_const_coloring H' a, fun _ ↦ ?_⟩⟩
  rw [isAtMostBicolored_def]
  have hsub : (fun _ : Fin n ↦ a) '' V(H') ⊆ ({a} : Set (Fin x)) := by
    rintro _ ⟨_, -, rfl⟩
    rfl
  exact ⟨Set.toFinite _,
    (Set.ncard_le_ncard hsub (Set.finite_singleton a)).trans (by simp)⟩

end MonochromaticColorings

/-! ### 4. Two-edge `r`-uniform star and acyclic-coloring witness -/

section TwoEdgeStar

/-- The canonical `2`-edge `r`-uniform star hypergraph on `Fin (2 * r - 1)` with hyperedges
`{i | i.val < r}` and `{i | i.val = 0 ∨ r ≤ i.val}` intersecting only at vertex `0`. -/
def twoEdgeStar (r : ℕ) : Hypergraph (Fin (2 * r - 1)) where
  vertexSet := Set.univ
  edgeSet := {{i | i.val < r}, {i | i.val = 0 ∨ r ≤ i.val}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `twoEdgeStar`. -/
lemma twoEdgeStar_def (r : ℕ) :
    twoEdgeStar r =
      { vertexSet := Set.univ
        edgeSet := {{i | i.val < r}, {i | i.val = 0 ∨ r ≤ i.val}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := (rfl)

/-- The vertex set of `twoEdgeStar r` equals `Set.univ`. -/
@[simp]
theorem twoEdgeStar_vertexSet (r : ℕ) : V(twoEdgeStar r) = Set.univ := (rfl)

/-- The hyperedge set of `twoEdgeStar r` consists of `{i | i.val < r}` and
`{i | i.val = 0 ∨ r ≤ i.val}`. -/
theorem twoEdgeStar_edgeSet (r : ℕ) :
    E(twoEdgeStar r) = {{i | i.val < r}, {i | i.val = 0 ∨ r ≤ i.val}} := (rfl)

private lemma ncard_twoEdgeStar_first (r : ℕ) :
    ({i : Fin (2 * r - 1) | i.val < r} : Set (Fin (2 * r - 1))).ncard = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : ({i : Fin (2 * 0 - 1) | i.val < 0} : Set (Fin (2 * 0 - 1))) = ∅ := by
      ext i; exact Fin.elim0 i
    rw [hemp, Set.ncard_empty]
  · let e : Fin r ≃ {i : Fin (2 * r - 1) // i.val < r} :=
      { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.2⟩
        invFun := fun i ↦ ⟨i.1.val, i.2⟩
        left_inv := fun j ↦ by ext; rfl
        right_inv := fun i ↦ by ext; rfl }
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr e.symm).trans (Nat.card_fin r)

private lemma ncard_twoEdgeStar_second (r : ℕ) :
    ({i : Fin (2 * r - 1) | i.val = 0 ∨ r ≤ i.val} : Set (Fin (2 * r - 1))).ncard = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : ({i : Fin (2 * 0 - 1) | i.val = 0 ∨ 0 ≤ i.val} : Set (Fin (2 * 0 - 1))) = ∅ := by
      ext i; exact Fin.elim0 i
    rw [hemp, Set.ncard_empty]
  · let e : Fin r ≃ {i : Fin (2 * r - 1) // i.val = 0 ∨ r ≤ i.val} :=
      { toFun := fun j ↦
          if hj0 : j.val = 0 then ⟨⟨0, by omega⟩, Or.inl rfl⟩
          else ⟨⟨r - 1 + j.val, by omega⟩, Or.inr (by dsimp; omega)⟩
        invFun := fun i ↦
          if hi0 : i.1.val = 0 then ⟨0, hr⟩
          else ⟨i.1.val + 1 - r, by have := i.1.2; rcases i.2 with h | h <;> omega⟩
        left_inv := fun j ↦ by
          by_cases hj0 : j.val = 0
          · ext; simp [hj0]
          · have hne : r - 1 + j.val ≠ 0 := by omega
            ext; simp only [hj0, hne, ↓reduceDIte]; omega
        right_inv := fun i ↦ by
          by_cases hi0 : i.1.val = 0
          · ext; simp [hi0]
          · have hge : r ≤ i.1.val := i.2.resolve_left hi0
            have hne : i.1.val + 1 - r ≠ 0 := by omega
            ext; simp only [hi0, hne, ↓reduceDIte]; omega }
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr e.symm).trans (Nat.card_fin r)

/-- For every `r : ℕ`, `twoEdgeStar r` is a subhypergraph of `completeUniform r (2 * r - 1)`. -/
theorem twoEdgeStar_isSubhypergraph_completeUniform (r : ℕ) :
    (twoEdgeStar r).IsSubhypergraph (completeUniform r (2 * r - 1)) := by
  rw [isSubhypergraph_iff, twoEdgeStar_vertexSet, completeUniform_vertexSet, twoEdgeStar_edgeSet]
  refine ⟨Set.Subset.rfl, ?_⟩
  rintro e (rfl | rfl)
  · exact mem_completeUniform_edgeSet_iff.mpr (ncard_twoEdgeStar_first r)
  · exact mem_completeUniform_edgeSet_iff.mpr (ncard_twoEdgeStar_second r)

/-- For every `r : ℕ`, `twoEdgeStar r` is `r`-uniform. -/
theorem twoEdgeStar_isUniform (r : ℕ) : (twoEdgeStar r).IsUniform r :=
  isUniform_of_isSubhypergraph_completeUniform (twoEdgeStar_isSubhypergraph_completeUniform r)

private lemma twoEdgeStar_edges_ne {r : ℕ} (hr : 2 ≤ r) :
    ({i : Fin (2 * r - 1) | i.val < r} : Set (Fin (2 * r - 1))) ≠
      {i : Fin (2 * r - 1) | i.val = 0 ∨ r ≤ i.val} := by
  intro heq
  have hmem : (⟨1, by omega⟩ : Fin (2 * r - 1)) ∈
      ({i : Fin (2 * r - 1) | i.val < r} : Set (Fin (2 * r - 1))) := by
    simp only [Set.mem_ofPred_eq]; omega
  rw [heq] at hmem
  simp only [Set.mem_ofPred_eq] at hmem
  omega

/-- For `2 ≤ r`, `twoEdgeStar r` has `2` hyperedges. -/
theorem twoEdgeStar_size {r : ℕ} (hr : 2 ≤ r) : (twoEdgeStar r).size = 2 := by
  rw [size_def, twoEdgeStar_edgeSet, Set.ncard_pair (twoEdgeStar_edges_ne hr)]

/-- For `2 ≤ r`, `twoEdgeStar r` is a star hypergraph. -/
theorem twoEdgeStar_isStar {r : ℕ} (hr : 2 ≤ r) : IsStar (twoEdgeStar r) := by
  rw [isStar_def]
  refine ⟨(twoEdgeStar_size hr).ge, Set.toFinite _, ?_, ?_⟩
  · ext i
    simp only [twoEdgeStar_vertexSet, twoEdgeStar_edgeSet, Set.mem_univ, Set.sUnion_insert,
      Set.sUnion_singleton, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    omega
  · refine ⟨⟨0, by omega⟩, Set.mem_iInter₂.mpr fun e he ↦ ?_⟩
    rw [twoEdgeStar_edgeSet] at he
    rcases he with rfl | rfl <;> simp [show 0 < r by omega]

/-- For `2 ≤ r`, `twoEdgeStar r` is connected. -/
theorem twoEdgeStar_isConnected {r : ℕ} (hr : 2 ≤ r) : (twoEdgeStar r).IsConnected := by
  let v₀ : Fin (2 * r - 1) := ⟨0, by omega⟩
  have hE₁ : ({i : Fin (2 * r - 1) | i.val < r} : Set _) ∈ E(twoEdgeStar r) := by
    rw [twoEdgeStar_edgeSet]; exact Or.inl rfl
  have hE₂ : ({i : Fin (2 * r - 1) | i.val = 0 ∨ r ≤ i.val} : Set _) ∈ E(twoEdgeStar r) := by
    rw [twoEdgeStar_edgeSet]; exact Or.inr rfl
  have hreach : ∀ u : Fin (2 * r - 1), (twoEdgeStar r).VertReachable v₀ u := fun u ↦ by
    by_cases hu : u.val < r
    · exact VertReachable.of_mem_edgeSet hE₁ (by simp [v₀]; omega) hu
    · exact VertReachable.of_mem_edgeSet hE₂ (Or.inl rfl) (Or.inr (by omega))
  exact ⟨⟨v₀, Set.mem_univ v₀⟩, fun u _ v _ ↦ (hreach u).symm.trans (hreach v)⟩

private lemma eq_twoEdgeStar_of_isSubhypergraph_of_two_le_size {r : ℕ} (hr : 2 ≤ r)
    {H' : Hypergraph (Fin (2 * r - 1))} (hsub : H'.IsSubhypergraph (twoEdgeStar r))
    (hsize : 2 ≤ H'.size) :
    H' = twoEdgeStar r := by
  have hE_eq : E(H') = E(twoEdgeStar r) :=
    Set.eq_of_subset_of_ncard_le (isSubhypergraph_iff.mp hsub).2
      (by rw [← size_def, twoEdgeStar_size hr, ← size_def]; exact hsize) (Set.toFinite _)
  have hV_eq : V(H') = V(twoEdgeStar r) := by
    ext x
    simp only [twoEdgeStar_vertexSet, Set.mem_univ, iff_true]
    by_cases hx : x.val < r
    · have he₁ : ({i : Fin (2 * r - 1) | i.val < r} : Set _) ∈ E(H') := by
        rw [hE_eq, twoEdgeStar_edgeSet]; exact Or.inl rfl
      exact H'.mem_vertexSet_of_mem_edgeSet he₁ hx
    · have he₂ : ({i : Fin (2 * r - 1) | i.val = 0 ∨ r ≤ i.val} : Set _) ∈ E(H') := by
        rw [hE_eq, twoEdgeStar_edgeSet]; exact Or.inr rfl
      exact H'.mem_vertexSet_of_mem_edgeSet he₂ (Or.inr (by omega))
  exact Hypergraph.ext hV_eq hE_eq

/-- For `2 ≤ r`, the maximum vertex degree of `twoEdgeStar r` equals `2`. -/
theorem twoEdgeStar_maxDegree_eq_two {r : ℕ} (hr : 2 ≤ r) :
    (twoEdgeStar r).maxDegree = 2 := by
  let v₀ : Fin (2 * r - 1) := ⟨0, by omega⟩
  have hv₀_deg : (twoEdgeStar r).degree v₀ = 2 := by
    have hinc : (twoEdgeStar r).incEdges v₀ = E(twoEdgeStar r) := by
      ext e
      simp only [mem_incEdges_iff, and_iff_left_iff_imp]
      rw [twoEdgeStar_edgeSet]
      rintro (rfl | rfl) <;> simp [v₀, show 0 < r by omega]
    rw [degree_def, hinc, ← size_def, twoEdgeStar_size hr]
  apply le_antisymm
  · rw [maxDegree_def]
    refine csSup_le ⟨(twoEdgeStar r).degree v₀, ⟨v₀, Set.mem_univ v₀, rfl⟩⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    rw [degree_def]
    exact (Set.ncard_le_ncard ((twoEdgeStar r).incEdges_subset_edgeSet v) (Set.toFinite _)).trans_eq
      (by rw [← size_def, twoEdgeStar_size hr])
  · exact hv₀_deg.symm.le.trans
      ((twoEdgeStar r).degree_le_maxDegree (Set.toFinite _) (Set.mem_univ v₀))

/-- For `2 ≤ r`, the star chromatic number of `twoEdgeStar r` equals `2`. -/
theorem twoEdgeStar_starChromaticNumber_eq_two {r : ℕ} (hr : 2 ≤ r) :
    starChromaticNumber (twoEdgeStar r) = 2 := by
  have hk2 : IsKStarColorable (twoEdgeStar r) 2 := by
    let c : Fin (2 * r - 1) → ℕ := fun i ↦ if i.val = 0 then 0 else 1
    rw [isKStarColorable_def]
    refine ⟨c, fun i _ ↦ by dsimp [c]; split_ifs <;> decide, ?_⟩
    rw [isStarColoring_def]
    refine ⟨?_, fun H' hsub _ hsize _ ↦ ?_⟩
    · rw [isProperColoring_def, twoEdgeStar_edgeSet]
      rintro e (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
          ⟨1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega, by simp [c]⟩
      · exact ⟨⟨0, by omega⟩, Or.inl rfl,
          ⟨r, by omega⟩, Or.inr le_rfl, by simp [c, show r ≠ 0 by omega]⟩
    · rw [eq_twoEdgeStar_of_isSubhypergraph_of_two_le_size hr hsub hsize]
      exact twoEdgeStar_isStar hr
  apply le_antisymm (starChromaticNumber_le hk2)
  obtain ⟨c, hlt, hc⟩ :=
    (isKStarColorable_def (twoEdgeStar r) _).mp (isKStarColorable_starChromaticNumber ⟨2, hk2⟩)
  have hprop := (isStarColoring_def (twoEdgeStar r) c).mp hc |>.1
  have hE₁ : ({i : Fin (2 * r - 1) | i.val < r} : Set _) ∈ E(twoEdgeStar r) := by
    rw [twoEdgeStar_edgeSet]; exact Or.inl rfl
  obtain ⟨u, -, v, -, huv⟩ := (isProperColoring_def (twoEdgeStar r) c).mp hprop _ hE₁
  have hu_lt := hlt u (Set.mem_univ u)
  have hv_lt := hlt v (Set.mem_univ v)
  omega

/-- For `2 ≤ r`, there exists a proper `3`-coloring `c : Fin (2 * r - 1) → Fin 3` of `twoEdgeStar r`
under which every connected bicolored subhypergraph of size at least `2` is (vacuously) a cycle of
length at least `3`. -/
theorem exists_properColoring_fin_three_twoEdgeStar {r : ℕ} (hr : 2 ≤ r) :
    ∃ c : Fin (2 * r - 1) → Fin 3,
      (twoEdgeStar r).IsProperColoring c ∧
      ∀ ⦃H' : Hypergraph (Fin (2 * r - 1))⦄, H'.IsSubhypergraph (twoEdgeStar r) →
        H'.IsConnected → 2 ≤ H'.size → IsBicolored H' c → ∃ m ≥ 3, IsCycleOfLength H' m := by
  let c : Fin (2 * r - 1) → Fin 3 :=
    fun i ↦ if i.val = 0 then 0 else if i.val < r then 1 else 2
  refine ⟨c, ?_, fun H' hsub _ hsize hbi ↦ ?_⟩
  · rw [isProperColoring_def, twoEdgeStar_edgeSet]
    rintro e (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
        ⟨1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
        by simp [c, show 1 < r by omega]⟩
    · exact ⟨⟨0, by omega⟩, Or.inl rfl,
        ⟨r, by omega⟩, Or.inr le_rfl,
        by simp [c, show r ≠ 0 by omega]⟩
  · rw [eq_twoEdgeStar_of_isSubhypergraph_of_two_le_size hr hsub hsize] at hbi
    obtain ⟨-, hcard2⟩ := (isBicolored_def (twoEdgeStar r) c).mp hbi
    have himg : c '' V(twoEdgeStar r) = Set.univ := by
      ext k
      simp only [twoEdgeStar_vertexSet, Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
      fin_cases k
      · exact ⟨⟨0, by omega⟩, by simp [c]⟩
      · exact ⟨⟨1, by omega⟩, by simp [c, show 1 < r by omega]⟩
      · exact ⟨⟨r, by omega⟩, by simp [c, show r ≠ 0 by omega]⟩
    rw [himg, Set.ncard_univ, Nat.card_fin] at hcard2
    omega

/-- For `2 ≤ r`, any proper coloring `c : Fin (2 * r - 1) → Fin k` of `twoEdgeStar r` under which
every connected bicolored subhypergraph of size at least `2` is a cycle of length at least `3`
requires `3 ≤ k` colors (strictly exceeding `starChromaticNumber (twoEdgeStar r) = 2`). -/
theorem three_le_of_properColoring_bicolored_isCycleOfLength {r k : ℕ}
    {c : Fin (2 * r - 1) → Fin k} (hr : 2 ≤ r) (hc : (twoEdgeStar r).IsProperColoring c)
    (hcyc : ∀ ⦃H' : Hypergraph (Fin (2 * r - 1))⦄, H'.IsSubhypergraph (twoEdgeStar r) →
      H'.IsConnected → 2 ≤ H'.size → IsBicolored H' c → ∃ m ≥ 3, IsCycleOfLength H' m) :
    3 ≤ k := by
  have hE₁ : ({i : Fin (2 * r - 1) | i.val < r} : Set _) ∈ E(twoEdgeStar r) := by
    rw [twoEdgeStar_edgeSet]; exact Or.inl rfl
  obtain ⟨u, -, v, -, huv⟩ := (isProperColoring_def (twoEdgeStar r) c).mp hc _ hE₁
  have hpair_sub : ({c u, c v} : Set (Fin k)) ⊆ c '' V(twoEdgeStar r) := by
    rintro _ (rfl | rfl)
    · exact ⟨u, Set.mem_univ u, rfl⟩
    · exact ⟨v, Set.mem_univ v, rfl⟩
  have h2_le : 2 ≤ (c '' V(twoEdgeStar r)).ncard := by
    calc
      2 = ({c u, c v} : Set (Fin k)).ncard := (Set.ncard_pair huv).symm
      _ ≤ (c '' V(twoEdgeStar r)).ncard := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
  have hne2 : (c '' V(twoEdgeStar r)).ncard ≠ 2 := fun h2 ↦ by
    have hbi : IsBicolored (twoEdgeStar r) c :=
      (isBicolored_def (twoEdgeStar r) c).mpr ⟨Set.toFinite _, h2⟩
    obtain ⟨m, hm3, hm_cyc⟩ := hcyc (IsSubhypergraph.refl _) (twoEdgeStar_isConnected hr)
      (twoEdgeStar_size hr).ge hbi
    have hm_eq : (twoEdgeStar r).size = m := hm_cyc.size_eq
    have hs2 : (twoEdgeStar r).size = 2 := twoEdgeStar_size hr
    omega
  have hle_k : (c '' V(twoEdgeStar r)).ncard ≤ k := by
    calc
      (c '' V(twoEdgeStar r)).ncard ≤ (Set.univ : Set (Fin k)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = k := by rw [Set.ncard_univ, Nat.card_fin]
  omega

end TwoEdgeStar

end Papers.arxiv_2607_06082
