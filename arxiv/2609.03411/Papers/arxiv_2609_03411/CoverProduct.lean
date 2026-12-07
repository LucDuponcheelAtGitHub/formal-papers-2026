module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitayu Banerjee, Jayabalan Geetha,
   Kanagasabapathi Somasundaram, "Adjacent vertex distinguishing total chromatic number of graph
   products", arXiv:2609.03411v1, https://arxiv.org/abs/2609.03411v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.EdgeColoring.AvdTotalColoring
public import Papers.arxiv_2609_03411.Preliminaries

/-!
# AVD Total Coloring of Cover Products (`arXiv:2609.03411`, Section 7)

This module formalizes Section 7 of Amitayu Banerjee, J. Geetha, and K. Somasundaram,
*Adjacent vertex distinguishing total chromatic number of graph products* (`arXiv:2609.03411`),
staged in `AVD_total_coloring_of_Product.tex`:
1. **Symmetry & Claim 6 analysis**: swap isomorphism `Iso.coverProdComm`, valid degree bound
   `claim6_degree_outside_cover_lt` and `claim6_not_maxDegree_outside_cover`, and repaired
   maximum-degree formula `maxDegree_coverProd_eq_max`.
2. **Claim 7 & Unconditional AVD coloring**: explicit coloring `coverProdAvdColoring` over
   `Fin (k₂ + 1) ⊕ α`, AVD proof `claim7_coverProd_isAvdTotalColoring`, and unconditional bound
   `avdTotalChromaticNumber_coverProd_le_max_add_three` (`χ''_a(G ⊛ H) ≤ max(Δ(G)+k₂, Δ(H)+k₁)+3`).
3. **Repaired Theorem 7.1**: `satisfiesAvdTotalColoringConjecture_coverProd` and
   `satisfiesAvdTotalColoringConjecture_coverProd_of_minVertexCover`, verified on $(K_{1, 3}, P_6)$.
4. **Counterexample to Claim 6 & maximum-degree equality**: `subdividedClawGraph` ($S(K_{1, 3})$ on
   `Fin 7`) with `pathGraph 10` ($P_{10}$) satisfies all assumptions of Theorem 7.1, has unique
   minimum vertex cover `{1, 2, 3}` omitting `0`, and `Δ(S(K_{1, 3}) ⊛ P_{10}) = 7 < 8`.

## Main declarations

- **Symmetry & Claim 6**: `Iso.coverProdComm`, `degree_coverProd_inl_le_of_notMem`,
  `claim6_degree_outside_cover_lt`, `claim6_not_maxDegree_outside_cover`,
  `maxDegree_coverProd_eq_left`, `maxDegree_coverProd_eq_max`.
- **Claim 7 & unconditional coloring**: `coverProdAvdEdgeColor`, `coverProdAvdEdgeLabeling`,
  `coverProdAvdColoring`, `claim7_coverProd_isAvdTotalColoring`,
  `avdTotalColorable_coverProd_left`, `avdTotalColorable_coverProd_right`,
  `avdTotalChromaticNumber_coverProd_le_max_add_three`,
  `avdTotalChromaticNumber_coverProd_le_of_minVertexCover`,
  `isBipartite_coverProd_of_indep`.
- **Repaired Theorem 7.1**: `satisfiesAvdTotalColoringConjecture_coverProd`,
  `satisfiesAvdTotalColoringConjecture_coverProd_of_minVertexCover`.
- **Counterexample & positive witness**: `subdividedClawGraph`, `isTree_subdividedClawGraph`,
  `maxDegree_subdividedClawGraph`, `vertexCoverNum_subdividedClawGraph`,
  `eq_of_isMinimumVertexCover_subdividedClawGraph`, `claim6_counterexample_subdividedClawGraph`,
  `maxDegree_coverProd_subdividedClawGraph_pathGraph_ten_lt`,
  `satisfiesAvdTotalColoringConjecture_subdividedClawGraph_coverProd_pathGraph_ten`,
  `satisfiesAvdTotalColoringConjecture_starGraph_four_coverProd_pathGraph_six`.

## Source correspondence

`AVD_total_coloring_of_Product.tex`, Section 7 (lines 1189–1350):
- Claim 6 (`AVD_total_coloring_of_Product.tex:1264-1277`): `claim6_degree_outside_cover_lt`,
  `claim6_not_maxDegree_outside_cover`, `maxDegree_coverProd_eq_max`,
  `claim6_counterexample_subdividedClawGraph`,
  `maxDegree_coverProd_subdividedClawGraph_pathGraph_ten_lt`.
- Claim 7 (`AVD_total_coloring_of_Product.tex:1308-1348`): `coverProdAvdColoring`,
  `claim7_coverProd_isAvdTotalColoring`.
- Theorem 7.1 (`AVD_total_coloring_of_Product.tex:1191-1199`):
  `avdTotalChromaticNumber_coverProd_le_max_add_three`,
  `avdTotalChromaticNumber_coverProd_le_of_minVertexCover`,
  `satisfiesAvdTotalColoringConjecture_coverProd`,
  `satisfiesAvdTotalColoringConjecture_coverProd_of_minVertexCover`.
-/

public section

namespace Papers.arxiv_2609_03411

open SimpleGraph

/-! ### 1. Symmetry Isomorphism and Claim 6 Degree Analysis -/

section SymmetryAndClaim6

variable {V W : Type*}

/-- Commutativity isomorphism `G.coverProd H vcG vcH ≃g H.coverProd G vcH vcG`. -/
@[expose]
def Iso.coverProdComm (G : SimpleGraph V) (H : SimpleGraph W) (vcG : Set V) (vcH : Set W) :
    coverProd G H vcG vcH ≃g coverProd H G vcH vcG where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [and_comm]

/-- Definitional expansion of `SimpleGraph.Iso.coverProdComm`. -/
lemma Iso.coverProdComm_def (G : SimpleGraph V) (H : SimpleGraph W) (vcG : Set V) (vcH : Set W) :
    (Iso.coverProdComm G H vcG vcH : V ⊕ W → W ⊕ V) = Equiv.sumComm V W := rfl

@[simp, grind =] lemma Iso.coverProdComm_apply_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (vcG : Set V) (vcH : Set W) (u : V) : Iso.coverProdComm G H vcG vcH (.inl u) = .inr u := rfl

@[simp, grind =] lemma Iso.coverProdComm_apply_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (vcG : Set V) (vcH : Set W) (w : W) : Iso.coverProdComm G H vcG vcH (.inr w) = .inl w := rfl

/-- Any vertex `u ∉ vcG` of a vertex cover `vcG` of `G` has degree at most `vcG.ncard` in
`G.coverProd H vcG vcH`. -/
theorem degree_coverProd_inl_le_of_notMem [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (vcG : Set V) (vcH : Set W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ vcG)] [DecidablePred (· ∈ vcH)] (hvcG : G.IsVertexCover vcG) {u : V}
    (hu : u ∉ vcG) : (coverProd G H vcG vcH).degree (.inl u) ≤ vcG.ncard := by
  rw [degree_coverProd_inl, ite_eq_right_iff.mpr (fun h ↦ absurd h hu), add_zero,
    Set.ncard_eq_toFinset_card' vcG]
  have hsub : G.neighborFinset u ⊆ vcG.toFinset := fun v hv ↦
    Set.mem_toFinset.mpr ((hvcG ((mem_neighborFinset G u v).mp hv)).resolve_left hu)
  exact (card_neighborFinset_eq_degree G u).symm ▸ Finset.card_le_card hsub

/-- In a minimum vertex cover `vcH` (`vcH.encard = H.vertexCoverNum`), every vertex `w ∈ vcH` has
positive degree in `H`. -/
theorem pos_degree_of_mem_minVertexCover [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {vcH : Set W} (hvcH : H.IsVertexCover vcH) (hmin : vcH.encard = H.vertexCoverNum)
    {w : W} (hw : w ∈ vcH) : 0 < H.degree w := by
  rw [H.degree_pos_iff_exists_adj w]
  by_contra! hno
  have hcov' : H.IsVertexCover (vcH \ {w}) := fun a b hab ↦ by
    rcases hvcH hab with ha | hb
    · by_cases haw : a = w
      · subst haw; exact False.elim (hno b hab)
      · exact Or.inl ⟨ha, haw⟩
    · by_cases hbw : b = w
      · subst hbw; exact False.elim (hno a hab.symm)
      · exact Or.inr ⟨hb, hbw⟩
  have hle : H.vertexCoverNum ≤ (vcH \ {w}).encard := hcov'.vertexCoverNum_le
  rw [← hmin, ← Set.coe_ncard_eq_encard vcH, ← Set.coe_ncard_eq_encard (vcH \ {w}), Nat.cast_le,
    Set.ncard_sdiff_singleton_of_mem hw] at hle
  have hpos : 0 < vcH.ncard := (Set.ncard_pos (Set.toFinite vcH)).mpr ⟨w, hw⟩
  omega

/-- Degree comparison outside a vertex cover: if `vcG` is a vertex cover of `G` and `w ∈ vcH` has
`0 < H.degree w`, every `u ∉ vcG` has strictly smaller degree in `G.coverProd H vcG vcH` than
`Sum.inr w`. -/
theorem claim6_degree_outside_cover_lt [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (vcG : Set V) (vcH : Set W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ vcG)] [DecidablePred (· ∈ vcH)] (hvcG : G.IsVertexCover vcG)
    {u : V} (hu : u ∉ vcG) {w : W} (hw : w ∈ vcH) (hwdeg : 0 < H.degree w) :
    (coverProd G H vcG vcH).degree (.inl u) < (coverProd G H vcG vcH).degree (.inr w) := by
  have hle := degree_coverProd_inl_le_of_notMem G H vcG vcH hvcG hu
  rw [degree_coverProd_inr, ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
    ← Set.ncard_eq_toFinset_card' vcG]
  omega

/-- Minimum-cover non-maximality outside `vcG`: if `vcG` is a vertex cover of `G` and `vcH` is a
nonempty minimum vertex cover of `H`, no vertex `Sum.inl u` with `u ∉ vcG` attains the maximum
degree of `G.coverProd H vcG vcH`. -/
theorem claim6_not_maxDegree_outside_cover [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {vcG : Set V} {vcH : Set W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ vcG)] [DecidablePred (· ∈ vcH)] (hvcG : G.IsVertexCover vcG)
    (hvcH : H.IsVertexCover vcH) (hminH : vcH.encard = H.vertexCoverNum) (hne : vcH.Nonempty)
    {u : V} (hu : u ∉ vcG) :
    (coverProd G H vcG vcH).degree (.inl u) < (coverProd G H vcG vcH).maxDegree := by
  obtain ⟨w, hw⟩ := hne
  exact (claim6_degree_outside_cover_lt G H vcG vcH hvcG hu hw
    (pos_degree_of_mem_minVertexCover hvcH hminH hw)).trans_le
    ((coverProd G H vcG vcH).degree_le_maxDegree (.inr w))

/-- When `vcG` contains a vertex of maximum degree in `G` and `H.maxDegree + |vcG| ≤ G.maxDegree +
|vcH|`, the cover product has exact maximum degree `G.maxDegree + vcH.ncard`. -/
theorem maxDegree_coverProd_eq_left [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {vcG : Set V} {vcH : Set W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ vcG)] [DecidablePred (· ∈ vcH)]
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (hmaxG : ∃ v ∈ vcG, G.degree v = G.maxDegree)
    (hle : H.maxDegree + vcG.ncard ≤ G.maxDegree + vcH.ncard) :
    (coverProd G H vcG vcH).maxDegree = G.maxDegree + vcH.ncard := by
  apply le_antisymm
  · have hub := maxDegree_coverProd_le G H vcG vcH hvcG hvcH
    rw [← Set.ncard_eq_toFinset_card' vcG, ← Set.ncard_eq_toFinset_card' vcH] at hub
    exact hub.trans (max_eq_left hle).le
  · obtain ⟨v, hv, hvdeg⟩ := hmaxG
    have hdv := (coverProd G H vcG vcH).degree_le_maxDegree (.inl v)
    rw [degree_coverProd_inl, ite_eq_left_iff.mpr (fun h ↦ absurd hv h), hvdeg,
      ← Set.ncard_eq_toFinset_card' vcH] at hdv
    exact hdv

/-- Repaired maximum-degree formula for `G.coverProd H vcG vcH`: when the dominant factor's vertex
cover contains a vertex achieving its maximum degree,
`Δ(G ⊛ H) = max (Δ(G) + vcH.ncard) (Δ(H) + vcG.ncard)`. -/
theorem maxDegree_coverProd_eq_max [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {vcG : Set V} {vcH : Set W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ vcG)] [DecidablePred (· ∈ vcH)]
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (hdom : (H.maxDegree + vcG.ncard ≤ G.maxDegree + vcH.ncard ∧
        ∃ v ∈ vcG, G.degree v = G.maxDegree) ∨
      (G.maxDegree + vcH.ncard ≤ H.maxDegree + vcG.ncard ∧
        ∃ w ∈ vcH, H.degree w = H.maxDegree)) :
    (coverProd G H vcG vcH).maxDegree =
      max (G.maxDegree + vcH.ncard) (H.maxDegree + vcG.ncard) := by
  rcases hdom with ⟨hle, hmaxG⟩ | ⟨hle, hmaxH⟩
  · rw [maxDegree_coverProd_eq_left hvcG hvcH hmaxG hle, max_eq_left hle]
  · rw [(Iso.coverProdComm G H vcG vcH).maxDegree_eq,
      maxDegree_coverProd_eq_left hvcH hvcG hmaxH hle, max_eq_right hle]

end SymmetryAndClaim6

/-! ### 2. Explicit AVD Total Coloring Construction on Cover Products -/

section Claim7Construction

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {vcG : Set V} {vcH : Set W} {k₁ k₂ : ℕ}

/-- Edge color on an ordered adjacent pair `(x, y)` in `G.coverProd H vcG vcH` with palette
`Fin (k₂ + 1) ⊕ α`: edges in `G` and `H` take colors in `Sum.inr` from `f₁` and `f₂`, while join
edges between `u ∈ vcG` and `w ∈ vcH` take `Sum.inl (antiCirculantEntry (k₂ + 1) (eH w) (eG u))`. -/
@[expose] def coverProdAvdEdgeColor (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    (x y : V ⊕ W) (hxy : (coverProd G H vcG vcH).Adj x y) : Fin (k₂ + 1) ⊕ α :=
  match x, y with
  | .inl u₁, .inl u₂ => Sum.inr (f₁ (Sum.inr ⟨s(u₁, u₂), coverProd_adj_inl_inl.mp hxy⟩))
  | .inr w₁, .inr w₂ => Sum.inr (f₂ (Sum.inr ⟨s(w₁, w₂), coverProd_adj_inr_inr.mp hxy⟩))
  | .inl u, .inr w =>
    have hadj := coverProd_adj_inl_inr.mp hxy
    Sum.inl (antiCirculantEntry (k₂ + 1)
      (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hadj.2⟩)) (Fin.castLE (by omega) (eG ⟨u, hadj.1⟩)))
  | .inr w, .inl u =>
    have hadj := coverProd_adj_inr_inl.mp hxy
    Sum.inl (antiCirculantEntry (k₂ + 1)
      (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hadj.1⟩)) (Fin.castLE (by omega) (eG ⟨u, hadj.2⟩)))

/-- Definitional expansion of `SimpleGraph.coverProdAvdEdgeColor`. -/
lemma coverProdAvdEdgeColor_def (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    (x y : V ⊕ W) (hxy : (coverProd G H vcG vcH).Adj x y) :
    coverProdAvdEdgeColor f₁ f₂ eG eH hk x y hxy =
      match x, y with
      | .inl u₁, .inl u₂ => Sum.inr (f₁ (Sum.inr ⟨s(u₁, u₂), coverProd_adj_inl_inl.mp hxy⟩))
      | .inr w₁, .inr w₂ => Sum.inr (f₂ (Sum.inr ⟨s(w₁, w₂), coverProd_adj_inr_inr.mp hxy⟩))
      | .inl u, .inr w =>
        have hadj := coverProd_adj_inl_inr.mp hxy
        Sum.inl (antiCirculantEntry (k₂ + 1)
          (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hadj.2⟩)) (Fin.castLE (by omega) (eG ⟨u, hadj.1⟩)))
      | .inr w, .inl u =>
        have hadj := coverProd_adj_inr_inl.mp hxy
        Sum.inl (antiCirculantEntry (k₂ + 1)
          (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hadj.1⟩))
          (Fin.castLE (by omega) (eG ⟨u, hadj.2⟩))) := rfl

private lemma coverProdAvdEdgeColor_symm (f₁ : G.totalGraph.Coloring α)
    (f₂ : H.totalGraph.Coloring α) (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    (x y : V ⊕ W) (hxy : (coverProd G H vcG vcH).Adj x y) :
    coverProdAvdEdgeColor f₁ f₂ eG eH hk y x hxy.symm =
      coverProdAvdEdgeColor f₁ f₂ eG eH hk x y hxy := by
  cases x with
  | inl u₁ =>
    cases y with
    | inl u₂ =>
      exact congrArg (fun e : G.edgeSet ↦ Sum.inr (f₁ (Sum.inr e))) (Subtype.ext Sym2.eq_swap)
    | inr w => rfl
  | inr w₁ =>
    cases y with
    | inl u => rfl
    | inr w₂ =>
      exact congrArg (fun e : H.edgeSet ↦ Sum.inr (f₂ (Sum.inr e))) (Subtype.ext Sym2.eq_swap)

/-- Edge labeling of `G.coverProd H vcG vcH` induced by `coverProdAvdEdgeColor`. -/
@[expose] def coverProdAvdEdgeLabeling (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) :
    (coverProd G H vcG vcH).EdgeLabeling (Fin (k₂ + 1) ⊕ α) :=
  EdgeLabeling.mk (coverProdAvdEdgeColor f₁ f₂ eG eH hk)
    (fun x y h ↦ by exact coverProdAvdEdgeColor_symm f₁ f₂ eG eH hk x y h)

/-- Definitional expansion of `SimpleGraph.coverProdAvdEdgeLabeling`. -/
lemma coverProdAvdEdgeLabeling_def (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    (x y : V ⊕ W) (hxy : (coverProd G H vcG vcH).Adj x y) :
    coverProdAvdEdgeLabeling f₁ f₂ eG eH hk ⟨s(x, y), hxy⟩ =
      coverProdAvdEdgeColor f₁ f₂ eG eH hk x y hxy := rfl

private lemma coverProdTotal_valid_inl_inl [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) {x y : V ⊕ W}
    (hadj : (coverProd G H vcG vcH).Adj x y) :
    (match x with
      | .inl u => Sum.inr (f₁ (Sum.inl u))
      | .inr w =>
        if hw : w ∈ vcH then
          Sum.inl (antiCirculantEntry (k₂ + 1)
            (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hw⟩)) ⟨k₁, by omega⟩)
        else Sum.inr (f₂ (Sum.inl w))) ≠
    (match y with
      | .inl u => Sum.inr (f₁ (Sum.inl u))
      | .inr w =>
        if hw : w ∈ vcH then
          Sum.inl (antiCirculantEntry (k₂ + 1)
            (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hw⟩)) ⟨k₁, by omega⟩)
        else Sum.inr (f₂ (Sum.inl w))) := by
  rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
  · exact fun h ↦ f₁.valid (totalGraph_adj_inl_inl.mpr hadj) (Sum.inr.inj h)
  · simp only [(coverProd_adj_inl_inr.mp hadj).2, ↓reduceDIte]; exact Sum.inr_ne_inl
  · simp only [(coverProd_adj_inr_inl.mp hadj).1, ↓reduceDIte]; exact Sum.inl_ne_inr
  · by_cases hw₁ : w₁ ∈ vcH <;> by_cases hw₂ : w₂ ∈ vcH <;> simp only [hw₁, hw₂, ↓reduceDIte]
    · intro heq; have hcol := Sum.inl.inj heq
      rw [← antiCirculantLatinSquare_apply,
        ← antiCirculantLatinSquare_apply] at hcol
      have hrow := Fin.castLE_injective _
        ((antiCirculantLatinSquare _).col_injective _ hcol)
      exact H.ne_of_adj hadj (congrArg Subtype.val (eH.injective hrow))
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact fun h ↦ f₂.valid (totalGraph_adj_inl_inl.mpr hadj) (Sum.inr.inj h)

private lemma coverProdTotal_valid_inl_inr [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    {p : V ⊕ W} {e : (coverProd G H vcG vcH).edgeSet} (hp : p ∈ (e : Sym2 (V ⊕ W))) :
    (match p with
      | .inl u => Sum.inr (f₁ (Sum.inl u))
      | .inr w =>
        if hw : w ∈ vcH then
          Sum.inl (antiCirculantEntry (k₂ + 1)
            (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hw⟩)) ⟨k₁, by omega⟩)
        else Sum.inr (f₂ (Sum.inl w))) ≠
      coverProdAvdEdgeLabeling f₁ f₂ eG eH hk e := by
  rcases e with ⟨e, he⟩; obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hp
  rw [mem_edgeSet] at he
  rw [coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk p q he, coverProdAvdEdgeColor_def]
  rcases p with u₁ | w₁ <;> rcases q with u₂ | w₂
  · exact fun h ↦ f₁.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left u₁ u₂)) (Sum.inr.inj h)
  · exact Sum.inr_ne_inl
  · simp only [(coverProd_adj_inr_inl.mp he).1, ↓reduceDIte]; intro heq
    have hcol := Sum.inl.inj heq
    rw [← antiCirculantLatinSquare_apply,
      ← antiCirculantLatinSquare_apply] at hcol
    have harg := congrArg Fin.val ((antiCirculantLatinSquare _).row_injective _ hcol)
    simp only [Fin.val_castLE] at harg
    have := (eG ⟨u₂, (coverProd_adj_inr_inl.mp he).2⟩).isLt; omega
  · by_cases hw₁ : w₁ ∈ vcH <;> simp only [hw₁, ↓reduceDIte]
    · exact Sum.inl_ne_inr
    · exact fun h ↦ f₂.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left w₁ w₂)) (Sum.inr.inj h)

private lemma coverProdTotal_valid_inr_inr
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    {e₁ e₂ : (coverProd G H vcG vcH).edgeSet} (hne : e₁ ≠ e₂)
    (hp : ∃ p, p ∈ (e₁ : Sym2 (V ⊕ W)) ∧ p ∈ (e₂ : Sym2 (V ⊕ W))) :
    coverProdAvdEdgeLabeling f₁ f₂ eG eH hk e₁ ≠ coverProdAvdEdgeLabeling f₁ f₂ eG eH hk e₂ := by
  obtain ⟨p, hp₁, hp₂⟩ := hp; rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  obtain ⟨q₁, rfl⟩ := Sym2.mem_iff_exists.mp hp₁
  obtain ⟨q₂, rfl⟩ := Sym2.mem_iff_exists.mp hp₂
  have hqne : q₁ ≠ q₂ := fun h ↦ hne (Subtype.ext (congrArg (s(p, ·)) h))
  rw [mem_edgeSet] at he₁ he₂
  rw [coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk p q₁ he₁,
    coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk p q₂ he₂,
    coverProdAvdEdgeColor_def, coverProdAvdEdgeColor_def]
  rcases p with u | w <;> rcases q₁ with u₁ | w₁ <;> rcases q₂ with u₂ | w₂
  · refine fun heq ↦ f₁.valid (totalGraph_adj_inr_inr.mpr ⟨fun h ↦ hqne ?_, u,
      Sym2.mem_mk_left u u₁, Sym2.mem_mk_left u u₂⟩) (Sum.inr.inj heq)
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, huu⟩ | ⟨huu, _⟩
    · exact congrArg Sum.inl huu
    · exact False.elim (G.ne_of_adj (coverProd_adj_inl_inl.mp he₂) huu)
  · exact Sum.inr_ne_inl
  · exact Sum.inl_ne_inr
  · intro heq; have hcol := Sum.inl.inj heq
    rw [← antiCirculantLatinSquare_apply,
      ← antiCirculantLatinSquare_apply] at hcol
    have hrow := Fin.castLE_injective _
      ((antiCirculantLatinSquare _).col_injective _ hcol)
    exact hqne (congrArg Sum.inr (congrArg Subtype.val (eH.injective hrow)))
  · intro heq; have hcol := Sum.inl.inj heq
    rw [← antiCirculantLatinSquare_apply,
      ← antiCirculantLatinSquare_apply] at hcol
    have harg := Fin.castLE_injective _
      ((antiCirculantLatinSquare _).row_injective _ hcol)
    exact hqne (congrArg Sum.inl (congrArg Subtype.val (eG.injective harg)))
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · refine fun heq ↦ f₂.valid (totalGraph_adj_inr_inr.mpr ⟨fun h ↦ hqne ?_, w,
      Sym2.mem_mk_left w w₁, Sym2.mem_mk_left w w₂⟩) (Sum.inr.inj heq)
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hww⟩ | ⟨hww, _⟩
    · exact congrArg Sum.inr hww
    · exact False.elim (H.ne_of_adj (coverProd_adj_inr_inr.mp he₂) hww)

/-- Explicit proper total coloring of `G.coverProd H vcG vcH` over `Fin (k₂ + 1) ⊕ α` recoloring
`vcH` and coloring join edges via `antiCirculantEntry (k₂ + 1)`. -/
@[expose] def coverProdAvdColoring [DecidablePred (· ∈ vcH)] (f₁ : G.totalGraph.Coloring α)
    (f₂ : H.totalGraph.Coloring α) (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) :
    (coverProd G H vcG vcH).totalGraph.Coloring (Fin (k₂ + 1) ⊕ α) :=
  Coloring.mk
    (fun
      | Sum.inl (.inl u) => Sum.inr (f₁ (Sum.inl u))
      | Sum.inl (.inr w) =>
        if hw : w ∈ vcH then
          Sum.inl (antiCirculantEntry (k₂ + 1)
            (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hw⟩)) ⟨k₁, by omega⟩)
        else Sum.inr (f₂ (Sum.inl w))
      | Sum.inr e => coverProdAvdEdgeLabeling f₁ f₂ eG eH hk e)
    (by
      rintro (p | e₁) (q | e₂) hadj
      · rcases p with u₁ | w₁ <;> rcases q with u₂ | w₂
        · exact coverProdTotal_valid_inl_inl f₁ f₂ eH hk (totalGraph_adj_inl_inl.mp hadj)
        · exact coverProdTotal_valid_inl_inl f₁ f₂ eH hk (totalGraph_adj_inl_inl.mp hadj)
        · exact coverProdTotal_valid_inl_inl f₁ f₂ eH hk (totalGraph_adj_inl_inl.mp hadj)
        · exact coverProdTotal_valid_inl_inl f₁ f₂ eH hk (totalGraph_adj_inl_inl.mp hadj)
      · rcases p with u₁ | w₁
        · exact coverProdTotal_valid_inl_inr f₁ f₂ eG eH hk (totalGraph_adj_inl_inr.mp hadj)
        · exact coverProdTotal_valid_inl_inr f₁ f₂ eG eH hk (totalGraph_adj_inl_inr.mp hadj)
      · rcases q with u₂ | w₂
        · exact (coverProdTotal_valid_inl_inr f₁ f₂ eG eH hk (totalGraph_adj_inr_inl.mp hadj)).symm
        · exact (coverProdTotal_valid_inl_inr f₁ f₂ eG eH hk (totalGraph_adj_inr_inl.mp hadj)).symm
      · obtain ⟨hne, hp⟩ := totalGraph_adj_inr_inr.mp hadj
        exact coverProdTotal_valid_inr_inr f₁ f₂ eG eH hk hne hp)

/-- Definitional expansion of `SimpleGraph.coverProdAvdColoring`. -/
lemma coverProdAvdColoring_def [DecidablePred (· ∈ vcH)] (f₁ : G.totalGraph.Coloring α)
    (f₂ : H.totalGraph.Coloring α) (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    (z : (V ⊕ W) ⊕ (coverProd G H vcG vcH).edgeSet) :
    coverProdAvdColoring f₁ f₂ eG eH hk z =
      match z with
      | Sum.inl (.inl u) => Sum.inr (f₁ (Sum.inl u))
      | Sum.inl (.inr w) =>
        if hw : w ∈ vcH then
          Sum.inl (antiCirculantEntry (k₂ + 1)
            (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hw⟩)) ⟨k₁, by omega⟩)
        else Sum.inr (f₂ (Sum.inl w))
      | Sum.inr e => coverProdAvdEdgeLabeling f₁ f₂ eG eH hk e := by
  rcases z with (u | w) | e <;> rfl

@[simp, grind =] lemma coverProdAvdColoring_inl_inl [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) (u : V) :
    coverProdAvdColoring f₁ f₂ eG eH hk (Sum.inl (.inl u)) = Sum.inr (f₁ (Sum.inl u)) := rfl

@[simp, grind =] lemma coverProdAvdColoring_inl_inr [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) (w : W) :
    coverProdAvdColoring f₁ f₂ eG eH hk (Sum.inl (.inr w)) =
      if hw : w ∈ vcH then
        Sum.inl (antiCirculantEntry (k₂ + 1)
          (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hw⟩)) ⟨k₁, by omega⟩)
      else Sum.inr (f₂ (Sum.inl w)) := rfl

@[simp, grind =] lemma coverProdAvdColoring_inr [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂)
    (e : (coverProd G H vcG vcH).edgeSet) :
    coverProdAvdColoring f₁ f₂ eG eH hk (Sum.inr e) =
      coverProdAvdEdgeLabeling f₁ f₂ eG eH hk e := rfl

private lemma preimage_inl_totalColorSet_inl_notMem [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) {u : V} (hu : u ∉ vcG) :
    Sum.inl ⁻¹' (coverProd G H vcG vcH).totalColorSet (coverProdAvdColoring f₁ f₂ eG eH hk)
      (.inl u) = ∅ := by
  ext r; simp only [Set.mem_preimage, mem_totalColorSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro (hvert | ⟨⟨e, he⟩, hmem, hedge⟩)
  · exact Sum.inr_ne_inl hvert
  · obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hmem; rw [mem_edgeSet] at he
    rw [coverProdAvdColoring_inr, coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk (.inl u) q he,
      coverProdAvdEdgeColor_def] at hedge
    rcases q with u₂ | w
    · exact Sum.inr_ne_inl hedge
    · exact hu (coverProd_adj_inl_inr.mp he).1

private lemma preimage_inl_totalColorSet_inr_notMem [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) {w : W} (hw : w ∉ vcH) :
    Sum.inl ⁻¹' (coverProd G H vcG vcH).totalColorSet (coverProdAvdColoring f₁ f₂ eG eH hk)
      (.inr w) = ∅ := by
  ext r; simp only [Set.mem_preimage, mem_totalColorSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro (hvert | ⟨⟨e, he⟩, hmem, hedge⟩)
  · simp only [coverProdAvdColoring_inl_inr, hw, ↓reduceDIte] at hvert; exact Sum.inr_ne_inl hvert
  · obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hmem; rw [mem_edgeSet] at he
    rw [coverProdAvdColoring_inr, coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk (.inr w) q he,
      coverProdAvdEdgeColor_def] at hedge
    rcases q with u | w₂
    · exact hw (coverProd_adj_inr_inl.mp he).1
    · exact Sum.inr_ne_inl hedge

private lemma preimage_inl_totalColorSet_inl_mem [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) {u : V} (hu : u ∈ vcG) :
    Sum.inl ⁻¹' (coverProd G H vcG vcH).totalColorSet (coverProdAvdColoring f₁ f₂ eG eH hk)
      (.inl u) =
      (submatrixColSet (k₂ + 1) k₂ 0
        (Fin.castLE (by omega) (eG ⟨u, hu⟩)) : Set (Fin (k₂ + 1))) := by
  ext r; simp only [Set.mem_preimage, mem_totalColorSet_iff, coverProdAvdColoring_inl_inl,
    Sum.inr_ne_inl, false_or, SetLike.mem_coe, mem_submatrixColSet_iff]
  constructor
  · rintro ⟨⟨e, he⟩, hmem, hedge⟩
    obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hmem; rw [mem_edgeSet] at he
    rw [coverProdAvdColoring_inr, coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk (.inl u) q he,
      coverProdAvdEdgeColor_def] at hedge
    rcases q with u₂ | w
    · exact False.elim (Sum.inr_ne_inl hedge)
    · refine ⟨eH ⟨w, (coverProd_adj_inl_inr.mp he).2⟩, ?_⟩
      have hr := Sum.inl.inj hedge
      rwa [show (⟨(0 + (eH ⟨w, (coverProd_adj_inl_inr.mp he).2⟩).val) % (k₂ + 1), _⟩ :
          Fin (k₂ + 1)) =
          Fin.castLE (Nat.le_succ k₂) (eH ⟨w, (coverProd_adj_inl_inr.mp he).2⟩) from
        Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt
          (eH ⟨w, (coverProd_adj_inl_inr.mp he).2⟩).isLt)])]
  · rintro ⟨i, hi⟩
    let wh := eH.symm i
    have hwh : eH wh = i := eH.apply_symm_apply i
    have hadj : (coverProd G H vcG vcH).Adj (.inl u) (.inr wh.1) := ⟨hu, wh.2⟩
    refine ⟨⟨s(.inl u, .inr wh.1), hadj⟩, Sym2.mem_mk_left _ _, ?_⟩
    rw [coverProdAvdColoring_inr,
      coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk (.inl u) (.inr wh.1) hadj,
      coverProdAvdEdgeColor_def]
    dsimp only; congr 1
    rwa [hwh, show Fin.castLE (Nat.le_succ k₂) i = ⟨(0 + i.val) % (k₂ + 1), _⟩ from
      Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt)])]

private lemma preimage_inl_totalColorSet_inr_mem [DecidablePred (· ∈ vcH)]
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) {w : W} (hw : w ∈ vcH) :
    Sum.inl ⁻¹' (coverProd G H vcG vcH).totalColorSet (coverProdAvdColoring f₁ f₂ eG eH hk)
      (.inr w) =
      (submatrixRowSet (k₂ + 1) (k₁ + 1) 0
        (Fin.castLE (Nat.le_succ k₂) (eH ⟨w, hw⟩)) : Set (Fin (k₂ + 1))) := by
  ext r; simp only [Set.mem_preimage, mem_totalColorSet_iff, coverProdAvdColoring_inl_inr, hw,
    ↓reduceDIte, Sum.inl.injEq, SetLike.mem_coe, mem_submatrixRowSet_iff]
  constructor
  · rintro (hvert | ⟨⟨e, he⟩, hmem, hedge⟩)
    · refine ⟨⟨k₁, Nat.lt_succ_self k₁⟩, ?_⟩
      rwa [show (⟨(0 + k₁) % (k₂ + 1), _⟩ : Fin (k₂ + 1)) = ⟨k₁, by omega⟩ from
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k₁ < k₂ + 1)])]
    · obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hmem; rw [mem_edgeSet] at he
      rw [coverProdAvdColoring_inr, coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk (.inr w) q he,
        coverProdAvdEdgeColor_def] at hedge
      rcases q with u | w₂
      · refine ⟨⟨(eG ⟨u, (coverProd_adj_inr_inl.mp he).2⟩).val,
          Nat.lt_succ_of_lt (eG ⟨u, (coverProd_adj_inr_inl.mp he).2⟩).isLt⟩, ?_⟩
        have hr := Sum.inl.inj hedge
        rwa [show (⟨(0 + (eG ⟨u, (coverProd_adj_inr_inl.mp he).2⟩).val) % (k₂ + 1), _⟩ :
            Fin (k₂ + 1)) = Fin.castLE (by omega) (eG ⟨u, (coverProd_adj_inr_inl.mp he).2⟩) from
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega :
            (eG ⟨u, (coverProd_adj_inr_inl.mp he).2⟩).val < k₂ + 1)])]
      · exact False.elim (Sum.inr_ne_inl hedge)
  · rintro ⟨j, hj⟩
    by_cases hjlt : j.val < k₁
    · let uh := eG.symm ⟨j.val, hjlt⟩
      have huh : eG uh = ⟨j.val, hjlt⟩ := eG.apply_symm_apply ⟨j.val, hjlt⟩
      have hadj : (coverProd G H vcG vcH).Adj (.inr w) (.inl uh.1) := ⟨hw, uh.2⟩
      refine Or.inr ⟨⟨s(.inr w, .inl uh.1), hadj⟩, Sym2.mem_mk_left _ _, ?_⟩
      rw [coverProdAvdColoring_inr,
        coverProdAvdEdgeLabeling_def f₁ f₂ eG eH hk (.inr w) (.inl uh.1) hadj,
        coverProdAvdEdgeColor_def]
      dsimp only; congr 1
      rwa [huh, show Fin.castLE (by omega) (⟨j.val, hjlt⟩ : Fin k₁) =
          ⟨(0 + j.val) % (k₂ + 1), _⟩ from
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.val < k₂ + 1)])]
    · have hjeq : j.val = k₁ := by omega
      refine Or.inl ?_
      rwa [show (⟨k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨(0 + j.val) % (k₂ + 1), _⟩ from
        Fin.ext (by simp [hjeq, Nat.mod_eq_of_lt (by omega : k₁ < k₂ + 1)])]

/-- **Claim (`coverProdAvdColoring`)**: if `vcG` and `vcH` are vertex covers of `G` and `H` of
sizes `k₁` and `k₂` with `k₁ + 1 < k₂`, then `coverProdAvdColoring f₁ f₂ eG eH hk` is an AVD total
coloring of `G.coverProd H vcG vcH`. -/
theorem claim7_coverProd_isAvdTotalColoring [DecidablePred (· ∈ vcH)]
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (f₁ : G.totalGraph.Coloring α) (f₂ : H.totalGraph.Coloring α)
    (eG : vcG ≃ Fin k₁) (eH : vcH ≃ Fin k₂) (hk : k₁ + 1 < k₂) :
    (coverProd G H vcG vcH).IsAvdTotalColoring (coverProdAvdColoring f₁ f₂ eG eH hk) := by
  rintro (u₁ | w₁) (u₂ | w₂) hadj heq
  · have hpre := congrArg (Sum.inl ⁻¹' ·) heq
    by_cases hu₁ : u₁ ∈ vcG <;> by_cases hu₂ : u₂ ∈ vcG
    · rw [preimage_inl_totalColorSet_inl_mem f₁ f₂ eG eH hk hu₁,
        preimage_inl_totalColorSet_inl_mem f₁ f₂ eG eH hk hu₂] at hpre
      have hne : eG ⟨u₁, hu₁⟩ ≠ eG ⟨u₂, hu₂⟩ := fun h ↦
        G.ne_of_adj hadj (congrArg Subtype.val (eG.injective h))
      exact submatrixColSet_castLE_ne_of_ne (by omega) (by omega)
        (Nat.lt_succ_self k₂) 0 hne (Finset.coe_injective hpre)
    · rw [preimage_inl_totalColorSet_inl_mem f₁ f₂ eG eH hk hu₁,
        preimage_inl_totalColorSet_inl_notMem f₁ f₂ eG eH hk hu₂] at hpre
      have hsub : (submatrixColSet (k₂ + 1) k₂ 0
          (Fin.castLE (by omega) (eG ⟨u₁, hu₁⟩)) : Set (Fin (k₂ + 1))) = ∅ := hpre
      rw [← Finset.coe_empty] at hsub
      have hcard := congrArg Finset.card (Finset.coe_injective hsub)
      rw [card_submatrixColSet (Nat.le_succ k₂), Finset.card_empty] at hcard; omega
    · rw [preimage_inl_totalColorSet_inl_notMem f₁ f₂ eG eH hk hu₁,
        preimage_inl_totalColorSet_inl_mem f₁ f₂ eG eH hk hu₂] at hpre
      have hsub : (∅ : Set (Fin (k₂ + 1))) = submatrixColSet (k₂ + 1) k₂ 0
          (Fin.castLE (by omega) (eG ⟨u₂, hu₂⟩)) := hpre
      rw [← Finset.coe_empty] at hsub
      have hcard := congrArg Finset.card (Finset.coe_injective hsub)
      rw [Finset.card_empty, card_submatrixColSet (Nat.le_succ k₂)] at hcard; omega
    · exact (hvcG hadj).elim hu₁ hu₂
  · have hpre := congrArg (Sum.inl ⁻¹' ·) heq
    rw [preimage_inl_totalColorSet_inl_mem f₁ f₂ eG eH hk hadj.1,
      preimage_inl_totalColorSet_inr_mem f₁ f₂ eG eH hk hadj.2] at hpre
    have hcard := congrArg Finset.card (Finset.coe_injective hpre)
    rw [card_submatrixColSet (Nat.le_succ k₂),
      card_submatrixRowSet (by omega)] at hcard
    omega
  · have hpre := congrArg (Sum.inl ⁻¹' ·) heq
    rw [preimage_inl_totalColorSet_inr_mem f₁ f₂ eG eH hk hadj.1,
      preimage_inl_totalColorSet_inl_mem f₁ f₂ eG eH hk hadj.2] at hpre
    have hcard := congrArg Finset.card (Finset.coe_injective hpre)
    rw [card_submatrixRowSet (by omega),
      card_submatrixColSet (Nat.le_succ k₂)] at hcard
    omega
  · have hpre := congrArg (Sum.inl ⁻¹' ·) heq
    by_cases hw₁ : w₁ ∈ vcH <;> by_cases hw₂ : w₂ ∈ vcH
    · rw [preimage_inl_totalColorSet_inr_mem f₁ f₂ eG eH hk hw₁,
        preimage_inl_totalColorSet_inr_mem f₁ f₂ eG eH hk hw₂] at hpre
      have hne : eH ⟨w₁, hw₁⟩ ≠ eH ⟨w₂, hw₂⟩ := fun h ↦
        H.ne_of_adj hadj (congrArg Subtype.val (eH.injective h))
      exact submatrixRowSet_castLE_ne_of_ne (Nat.le_succ k₂) (Nat.zero_lt_succ k₁)
        (Nat.lt_succ_of_lt hk) 0 hne (Finset.coe_injective hpre)
    · rw [preimage_inl_totalColorSet_inr_mem f₁ f₂ eG eH hk hw₁,
        preimage_inl_totalColorSet_inr_notMem f₁ f₂ eG eH hk hw₂] at hpre
      have hsub : (submatrixRowSet (k₂ + 1) (k₁ + 1) 0
          (Fin.castLE (Nat.le_succ k₂) (eH ⟨w₁, hw₁⟩)) : Set (Fin (k₂ + 1))) = ∅ := hpre
      rw [← Finset.coe_empty] at hsub
      have hcard := congrArg Finset.card (Finset.coe_injective hsub)
      rw [card_submatrixRowSet (by omega), Finset.card_empty] at hcard; omega
    · rw [preimage_inl_totalColorSet_inr_notMem f₁ f₂ eG eH hk hw₁,
        preimage_inl_totalColorSet_inr_mem f₁ f₂ eG eH hk hw₂] at hpre
      have hsub : (∅ : Set (Fin (k₂ + 1))) = submatrixRowSet (k₂ + 1) (k₁ + 1) 0
          (Fin.castLE (Nat.le_succ k₂) (eH ⟨w₂, hw₂⟩)) := hpre
      rw [← Finset.coe_empty] at hsub
      have hcard := congrArg Finset.card (Finset.coe_injective hsub)
      rw [Finset.card_empty, card_submatrixRowSet (by omega)] at hcard; omega
    · exact (hvcH hadj).elim hw₁ hw₂

end Claim7Construction

/-! ### 3. Unconditional AVD Bounds and Repaired Cover-Product Theorem -/

section MainTheorems

variable {V W : Type*}

/-- Left-dominant AVD colorability of `G.coverProd H vcG vcH`: if `G` and `H` satisfy TCC,
`Δ(H) ≤ Δ(G)`, and `vcG.ncard + 1 < vcH.ncard`, then `G.coverProd H vcG vcH` is AVD
`(Δ(G) + vcH.ncard + 3)`-total-colorable. -/
theorem avdTotalColorable_coverProd_left [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {vcG : Set V} {vcH : Set W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (hTCC_G : G.SatisfiesTotalColoringConjecture) (hTCC_H : H.SatisfiesTotalColoringConjecture)
    (hΔ : H.maxDegree ≤ G.maxDegree) (hk : vcG.ncard + 1 < vcH.ncard) :
    (coverProd G H vcG vcH).AvdTotalColorable (G.maxDegree + vcH.ncard + 3) := by
  classical
  obtain ⟨f₁⟩ := satisfiesTotalColoringConjecture_iff_colorable.mp hTCC_G
  obtain ⟨f₂₀⟩ := (satisfiesTotalColoringConjecture_iff_colorable.mp hTCC_H).mono
    (Nat.add_le_add_right hΔ 2)
  let eG : vcG ≃ Fin vcG.ncard := (Set.fintypeCard_eq_ncard vcG) ▸ Fintype.equivFin vcG
  let eH : vcH ≃ Fin vcH.ncard := (Set.fintypeCard_eq_ncard vcH) ▸ Fintype.equivFin vcH
  have hc := claim7_coverProd_isAvdTotalColoring hvcG hvcH f₁ f₂₀ eG eH hk
  have hcard : Fintype.card (Fin (vcH.ncard + 1) ⊕ Fin (G.maxDegree + 2)) =
      G.maxDegree + vcH.ncard + 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  exact hcard ▸ hc.avdTotalColorable

/-- Right-dominant AVD colorability of `G.coverProd H vcG vcH` via `Iso.coverProdComm`. -/
theorem avdTotalColorable_coverProd_right [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {vcG : Set V} {vcH : Set W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (hTCC_G : G.SatisfiesTotalColoringConjecture) (hTCC_H : H.SatisfiesTotalColoringConjecture)
    (hΔ : G.maxDegree ≤ H.maxDegree) (hk : vcH.ncard + 1 < vcG.ncard) :
    (coverProd G H vcG vcH).AvdTotalColorable (H.maxDegree + vcG.ncard + 3) :=
  (Iso.coverProdComm G H vcG vcH).avdTotalColorable_iff.mpr
    (avdTotalColorable_coverProd_left hvcH hvcG hTCC_H hTCC_G hΔ hk)

/-- Unconditional AVD total chromatic upper bound on cover products: under either symmetric branch
of the degree and vertex-cover-size hypotheses,
`χ''_a(G ⊛ H) ≤ max (Δ(G) + vcH.ncard) (Δ(H) + vcG.ncard) + 3`. -/
theorem avdTotalChromaticNumber_coverProd_le_max_add_three [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {vcG : Set V} {vcH : Set W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (hTCC_G : G.SatisfiesTotalColoringConjecture) (hTCC_H : H.SatisfiesTotalColoringConjecture)
    (hcond : (H.maxDegree ≤ G.maxDegree ∧ vcG.ncard + 1 < vcH.ncard) ∨
      (G.maxDegree ≤ H.maxDegree ∧ vcH.ncard + 1 < vcG.ncard)) :
    (coverProd G H vcG vcH).avdTotalChromaticNumber ≤
      (max (G.maxDegree + vcH.ncard) (H.maxDegree + vcG.ncard) : ℕ) + 3 := by
  rw [← Nat.cast_ofNat, ← Nat.cast_add, avdTotalChromaticNumber_le_iff_avdTotalColorable]
  rcases hcond with ⟨hΔ, hk⟩ | ⟨hΔ, hk⟩
  · exact (avdTotalColorable_coverProd_left hvcG hvcH hTCC_G hTCC_H hΔ hk).mono (by omega)
  · exact (avdTotalColorable_coverProd_right hvcG hvcH hTCC_G hTCC_H hΔ hk).mono (by omega)

/-- Specialization of `avdTotalChromaticNumber_coverProd_le_max_add_three` to minimum vertex
covers `vcG.encard = G.vertexCoverNum` and `vcH.encard = H.vertexCoverNum`. -/
theorem avdTotalChromaticNumber_coverProd_le_of_minVertexCover [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {vcG : Set V} {vcH : Set W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hvcG : G.IsVertexCover vcG) (hminG : vcG.encard = G.vertexCoverNum)
    (hvcH : H.IsVertexCover vcH) (hminH : vcH.encard = H.vertexCoverNum)
    (hTCC_G : G.SatisfiesTotalColoringConjecture) (hTCC_H : H.SatisfiesTotalColoringConjecture)
    (hcond : (H.maxDegree ≤ G.maxDegree ∧ G.vertexCoverNum.toNat + 1 < H.vertexCoverNum.toNat) ∨
      (G.maxDegree ≤ H.maxDegree ∧ H.vertexCoverNum.toNat + 1 < G.vertexCoverNum.toNat)) :
    (coverProd G H vcG vcH).avdTotalChromaticNumber ≤
      (max (G.maxDegree + H.vertexCoverNum.toNat) (H.maxDegree + G.vertexCoverNum.toNat) : ℕ) +
        3 := by
  have hk₁ : vcG.ncard = G.vertexCoverNum.toNat := by
    rw [← hminG, ← Set.coe_ncard_eq_encard vcG, ENat.toNat_natCast]
  have hk₂ : vcH.ncard = H.vertexCoverNum.toNat := by
    rw [← hminH, ← Set.coe_ncard_eq_encard vcH, ENat.toNat_natCast]
  rw [← hk₁, ← hk₂] at hcond ⊢
  exact avdTotalChromaticNumber_coverProd_le_max_add_three hvcG hvcH hTCC_G hTCC_H hcond

/-- Repaired cover-product AVD-TCC theorem: for finite total-colorable graphs `G` and `H` with
vertex covers `vcG` and `vcH`, when the dominant factor's vertex cover contains a vertex of maximum
degree, `G.coverProd H vcG vcH` satisfies the AVD Total Coloring Conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_coverProd [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {vcG : Set V} {vcH : Set W}
    (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (hTCC_G : G.SatisfiesTotalColoringConjecture) (hTCC_H : H.SatisfiesTotalColoringConjecture)
    (hcond : (let _ : Fintype V := Fintype.ofFinite V
        let _ : Fintype W := Fintype.ofFinite W
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        let _ : DecidableRel H.Adj := Classical.decRel H.Adj
        (H.maxDegree ≤ G.maxDegree ∧ vcG.ncard + 1 < vcH.ncard ∧
          ∃ v ∈ vcG, G.degree v = G.maxDegree) ∨
        (G.maxDegree ≤ H.maxDegree ∧ vcH.ncard + 1 < vcG.ncard ∧
          ∃ w ∈ vcH, H.degree w = H.maxDegree))) :
    (coverProd G H vcG vcH).SatisfiesAvdTotalColoringConjecture := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  rw [satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable]
  rcases hcond with ⟨hΔ, hk, hmaxG⟩ | ⟨hΔ, hk, hmaxH⟩
  · rw [maxDegree_coverProd_eq_max hvcG hvcH (Or.inl ⟨by omega, hmaxG⟩), max_eq_left (by omega)]
    exact avdTotalColorable_coverProd_left hvcG hvcH hTCC_G hTCC_H hΔ hk
  · rw [maxDegree_coverProd_eq_max hvcG hvcH (Or.inr ⟨by omega, hmaxH⟩), max_eq_right (by omega)]
    exact avdTotalColorable_coverProd_right hvcG hvcH hTCC_G hTCC_H hΔ hk

/-- Repaired cover-product AVD-TCC theorem stated with `Connected`, `vertexCoverNum`, and minimum
vertex covers. -/
theorem satisfiesAvdTotalColoringConjecture_coverProd_of_minVertexCover [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {vcG : Set V} {vcH : Set W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hvcG : G.IsVertexCover vcG) (hminG : vcG.encard = G.vertexCoverNum)
    (hvcH : H.IsVertexCover vcH) (hminH : vcH.encard = H.vertexCoverNum)
    (hTCC_G : G.SatisfiesTotalColoringConjecture) (hTCC_H : H.SatisfiesTotalColoringConjecture)
    (hcond : (H.maxDegree ≤ G.maxDegree ∧ G.vertexCoverNum.toNat + 1 < H.vertexCoverNum.toNat ∧
        ∃ v ∈ vcG, G.degree v = G.maxDegree) ∨
      (G.maxDegree ≤ H.maxDegree ∧ H.vertexCoverNum.toNat + 1 < G.vertexCoverNum.toNat ∧
        ∃ w ∈ vcH, H.degree w = H.maxDegree)) :
    G.Connected → H.Connected → (coverProd G H vcG vcH).SatisfiesAvdTotalColoringConjecture := by
  intro _ _
  have hk₁ : vcG.ncard = G.vertexCoverNum.toNat := by
    rw [← hminG, ← Set.coe_ncard_eq_encard vcG, ENat.toNat_natCast]
  have hk₂ : vcH.ncard = H.vertexCoverNum.toNat := by
    rw [← hminH, ← Set.coe_ncard_eq_encard vcH, ENat.toNat_natCast]
  rw [← hk₁, ← hk₂] at hcond
  classical
  rw [satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable]
  rcases hcond with ⟨hΔ, hk, hmaxG⟩ | ⟨hΔ, hk, hmaxH⟩
  · rw [maxDegree_coverProd_eq_max hvcG hvcH (Or.inl ⟨by omega, hmaxG⟩), max_eq_left (by omega)]
    exact avdTotalColorable_coverProd_left hvcG hvcH hTCC_G hTCC_H hΔ hk
  · rw [maxDegree_coverProd_eq_max hvcG hvcH (Or.inr ⟨by omega, hmaxH⟩), max_eq_right (by omega)]
    exact avdTotalColorable_coverProd_right hvcG hvcH hTCC_G hTCC_H hΔ hk

/-- When `vcG` and `vcH` are independent vertex covers of `G` and `H`, `G.coverProd H vcG vcH` is
bipartite (with parts `vcG ⊕ vcHᶜ` and `vcGᶜ ⊕ vcH`). -/
theorem isBipartite_coverProd_of_indep {G : SimpleGraph V} {H : SimpleGraph W}
    {vcG : Set V} {vcH : Set W} (hvcG : G.IsVertexCover vcG) (hvcH : H.IsVertexCover vcH)
    (hindG : G.IsIndepSet vcG) (hindH : H.IsIndepSet vcH) :
    (coverProd G H vcG vcH).IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun
      | .inl u => if u ∈ vcG then (0 : Fin 2) else 1
      | .inr w => if w ∈ vcH then (1 : Fin 2) else 0) ?_⟩
  rintro (u₁ | w₁) (u₂ | w₂) hadj
  · rcases hvcG hadj with hu₁ | hu₂
    · have hu₂ : u₂ ∉ vcG := fun h ↦ hindG hu₁ h (G.ne_of_adj hadj) hadj
      simp [hu₁, hu₂]
    · have hu₁ : u₁ ∉ vcG := fun h ↦ hindG h hu₂ (G.ne_of_adj hadj) hadj
      simp [hu₁, hu₂]
  · simp [hadj.1, hadj.2]
  · simp [hadj.1, hadj.2]
  · rcases hvcH hadj with hw₁ | hw₂
    · have hw₂ : w₂ ∉ vcH := fun h ↦ hindH hw₁ h (H.ne_of_adj hadj) hadj
      simp [hw₁, hw₂]
    · have hw₁ : w₁ ∉ vcH := fun h ↦ hindH h hw₂ (H.ne_of_adj hadj) hadj
      simp [hw₁, hw₂]

end MainTheorems

/-! ### 4. Compiling Counterexample to Claim 6 and Positive Witness for Repaired Theorem 7.1 -/

section CounterexampleAndWitness

/-- Adjacency predicate of the 7-vertex subdivided claw $S(K_{1, 3})$ on `Fin 7`: center `0` joined
to `{1, 2, 3}`, with pendant leaves `1 - 4`, `2 - 5`, `3 - 6`. -/
@[expose] def subdividedClawAdj (u v : Fin 7) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) ∨ (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5) ∨
    (u = 3 ∧ v = 6) ∨ (v = 3 ∧ u = 6)

instance instDecidableRelSubdividedClawAdj : DecidableRel subdividedClawAdj := fun u v ↦
  inferInstanceAs <| Decidable ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ _)

private lemma subdividedClawAdj_symm (u v : Fin 7) (h : subdividedClawAdj u v) :
    subdividedClawAdj v u := by
  dsimp only [subdividedClawAdj] at h ⊢; tauto

private lemma subdividedClawAdj_irrefl (u : Fin 7) (h : subdividedClawAdj u u) : False := by
  dsimp only [subdividedClawAdj] at h
  rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)

/-- The subdivided claw graph $S(K_{1, 3})$ on `Fin 7`. -/
@[expose] def subdividedClawGraph : SimpleGraph (Fin 7) where
  Adj := subdividedClawAdj
  symm := ⟨fun u v h ↦ by exact subdividedClawAdj_symm u v h⟩
  loopless := ⟨fun u h ↦ by exact subdividedClawAdj_irrefl u h⟩

/-- Definitional expansion of `SimpleGraph.subdividedClawGraph`. -/
lemma subdividedClawGraph_def (u v : Fin 7) :
    subdividedClawGraph.Adj u v = subdividedClawAdj u v := rfl

instance instDecidableRelSubdividedClawGraphAdj : DecidableRel subdividedClawGraph.Adj :=
  instDecidableRelSubdividedClawAdj

/-- `subdividedClawGraph` is connected. -/
theorem connected_subdividedClawGraph : subdividedClawGraph.Connected := by
  have h0 : ∀ v : Fin 7, subdividedClawGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Adj.reachable (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · exact Adj.reachable (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    · exact (Adj.reachable (Or.inl ⟨rfl, Or.inl rfl⟩)).trans
        (Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact (Adj.reachable (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)).trans
        (Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact (Adj.reachable (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)).trans
        (Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private def subdividedClawParent : Fin 7 → Fin 7
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3

private def subdividedClawDepth : Fin 7 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2

private lemma subdividedClaw_parent_of_adj_le {u x : Fin 7} (hu0 : u ≠ 0)
    (h : subdividedClawGraph.Adj u x) (hd : subdividedClawDepth x ≤ subdividedClawDepth u) :
    x = subdividedClawParent u := by
  change subdividedClawAdj u x at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hu0
  · rfl
  · rfl
  · rfl
  · exact absurd hd (by decide)
  · rfl
  · exact absurd hd (by decide)
  · rfl
  · exact absurd hd (by decide)
  · rfl

/-- `subdividedClawGraph` is a tree (hence bipartite and satisfies TCC). -/
theorem isTree_subdividedClawGraph : subdividedClawGraph.IsTree := by
  refine ⟨connected_subdividedClawGraph, fun v c hc ↦ ?_⟩
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hmax⟩ := Finset.exists_max_image c.support.toFinset subdividedClawDepth hne
  have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_mem
  by_cases hu0 : u = 0
  · have hle0 : ∀ w ∈ c.support, subdividedClawDepth w = 0 := fun w hw ↦
      Nat.eq_zero_of_le_zero ((hmax w (List.mem_toFinset.mpr hw)).trans (by rw [hu0]; rfl))
    have hadj := c.adj_snd hc.not_nil
    have hsnd_ne : c.snd ≠ v := (subdividedClawGraph.ne_of_adj hadj).symm
    have hv0 : v = 0 := by
      have hv_d := hle0 v c.start_mem_support
      revert hv_d; fin_cases v <;> decide
    have hsnd0 : c.snd = 0 := by
      have hs_d := hle0 c.snd (List.mem_of_mem_tail (c.snd_mem_tail_support hc.not_nil))
      revert hs_d; generalize c.snd = s; fin_cases s <;> decide
    exact hsnd_ne (hsnd0.trans hv0.symm)
  · let cr := c.rotate u hu_supp
    have hcr : cr.IsCycle := hc.rotate hu_supp
    have h1_mem : cr.snd ∈ c.support := (Walk.mem_support_rotate_iff c u hu_supp).mp
      (List.mem_of_mem_tail (cr.snd_mem_tail_support hcr.not_nil))
    have h2_mem : cr.penultimate ∈ c.support :=
      (Walk.mem_support_rotate_iff c u hu_supp).mp (cr.getVert_mem_support (cr.length - 1))
    have hp1 := subdividedClaw_parent_of_adj_le hu0 (cr.adj_snd hcr.not_nil)
      (hmax _ (List.mem_toFinset.mpr h1_mem))
    have hp2 := subdividedClaw_parent_of_adj_le hu0 (cr.adj_penultimate hcr.not_nil).symm
      (hmax _ (List.mem_toFinset.mpr h2_mem))
    exact hcr.snd_ne_penultimate (hp1.trans hp2.symm)

private lemma subdividedClaw_degree_vals :
    subdividedClawGraph.degree 0 = 3 ∧ subdividedClawGraph.degree 1 = 2 ∧
      subdividedClawGraph.degree 2 = 2 ∧ subdividedClawGraph.degree 3 = 2 ∧
      subdividedClawGraph.degree 4 = 1 ∧ subdividedClawGraph.degree 5 = 1 ∧
      subdividedClawGraph.degree 6 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [← card_neighborFinset_eq_degree]; decide)

/-- Maximum degree of `subdividedClawGraph`: `Δ(S(K_{1, 3})) = 3`, attained uniquely at `0`. -/
theorem maxDegree_subdividedClawGraph : subdividedClawGraph.maxDegree = 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := subdividedClaw_degree_vals
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 3 fun v ↦ ?_
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4, h5,
      h6] <;> omega
  · exact h0 ▸ subdividedClawGraph.degree_le_maxDegree 0

/-- Every vertex cover of `subdividedClawGraph` has cardinality at least `3`, and `{1, 2, 3}` is
the unique vertex cover of cardinality `3`. -/
theorem eq_of_isMinimumVertexCover_subdividedClawGraph {S : Set (Fin 7)}
    (hS : subdividedClawGraph.IsVertexCover S) (hcard : S.ncard ≤ 3) :
    S = ({1, 2, 3} : Set (Fin 7)) := by
  classical
  have h14 : (1 : Fin 7) ∈ S ∨ (4 : Fin 7) ∈ S := hS (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h25 : (2 : Fin 7) ∈ S ∨ (5 : Fin 7) ∈ S :=
    hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have h36 : (3 : Fin 7) ∈ S ∨ (6 : Fin 7) ∈ S :=
    hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  have h01 : (0 : Fin 7) ∈ S ∨ (1 : Fin 7) ∈ S := hS (Or.inl ⟨rfl, Or.inl rfl⟩)
  have h02 : (0 : Fin 7) ∈ S ∨ (2 : Fin 7) ∈ S := hS (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
  have h03 : (0 : Fin 7) ∈ S ∨ (3 : Fin 7) ∈ S := hS (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
  have hfour : ∀ a b c d : Fin 7, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      a ∈ S → b ∈ S → c ∈ S → d ∈ S → False := fun a b c d hab hac had hbc hbd hcd ha hb hc hd ↦ by
    have hsub : ({a, b, c, d} : Set (Fin 7)) ⊆ S := fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({a, b, c, d} : Set (Fin 7)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
        Set.ncard_insert_of_notMem (by simp [hbc, hbd]), Set.ncard_pair hcd]
    have hle := Set.ncard_le_ncard hsub; omega
  have hsub : ({1, 2, 3} : Set (Fin 7)) ⊆ S := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    by_contra hxS
    rcases hx with rfl | rfl | rfl
    · have h0 := h01.resolve_right hxS; have h4 := h14.resolve_left hxS
      rcases h25 with h2 | h5 <;> rcases h36 with h3 | h6
      · exact hfour 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h4 h2 h3
      · exact hfour 0 4 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h4 h2 h6
      · exact hfour 0 4 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h4 h5 h3
      · exact hfour 0 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h4 h5 h6
    · have h0 := h02.resolve_right hxS; have h5 := h25.resolve_left hxS
      rcases h14 with h1 | h4 <;> rcases h36 with h3 | h6
      · exact hfour 0 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h5 h1 h3
      · exact hfour 0 5 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h5 h1 h6
      · exact hfour 0 5 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h5 h4 h3
      · exact hfour 0 5 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h5 h4 h6
    · have h0 := h03.resolve_right hxS; have h6 := h36.resolve_left hxS
      rcases h14 with h1 | h4 <;> rcases h25 with h2 | h5
      · exact hfour 0 6 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h6 h1 h2
      · exact hfour 0 6 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h6 h1 h5
      · exact hfour 0 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h6 h4 h2
      · exact hfour 0 6 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h6 h4 h5
  have hnc3 : ({1, 2, 3} : Set (Fin 7)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  exact (Set.eq_of_subset_of_ncard_le hsub (hcard.trans_eq hnc3.symm)).symm

/-- `{1, 2, 3}` is a vertex cover of `subdividedClawGraph`. -/
theorem isVertexCover_subdividedClawGraph :
    subdividedClawGraph.IsVertexCover ({1, 2, 3} : Set (Fin 7)) := by
  rintro u v (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma ncard_three_fin_seven : ({1, 2, 3} : Set (Fin 7)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_singleton]

/-- Exact vertex cover number of `subdividedClawGraph`: `τ(S(K_{1, 3})) = 3`. -/
theorem vertexCoverNum_subdividedClawGraph : subdividedClawGraph.vertexCoverNum = 3 := by
  apply le_antisymm
  · refine isVertexCover_subdividedClawGraph.vertexCoverNum_le.trans_eq ?_
    rw [← Set.coe_ncard_eq_encard, ncard_three_fin_seven]; rfl
  · obtain ⟨S, hS_eq, hS_cov⟩ := subdividedClawGraph.vertexCoverNum_exists
    rw [← hS_eq, ← Set.coe_ncard_eq_encard]; norm_cast
    by_contra! hlt
    have hSe := eq_of_isMinimumVertexCover_subdividedClawGraph hS_cov (by omega)
    rw [hSe, ncard_three_fin_seven] at hlt; omega

/-- Counterexample showing that `subdividedClawGraph` is connected and satisfies TCC, yet vertex `0`
of maximum degree `3` lies outside *every* minimum vertex cover. -/
theorem claim6_counterexample_subdividedClawGraph :
    subdividedClawGraph.Connected ∧ subdividedClawGraph.SatisfiesTotalColoringConjecture ∧
      subdividedClawGraph.degree 0 = subdividedClawGraph.maxDegree ∧
      ∀ S : Set (Fin 7), subdividedClawGraph.IsVertexCover S →
        S.encard = subdividedClawGraph.vertexCoverNum → (0 : Fin 7) ∉ S := by
  refine ⟨connected_subdividedClawGraph,
    isTree_subdividedClawGraph.satisfiesTotalColoringConjecture,
    subdividedClaw_degree_vals.1.trans maxDegree_subdividedClawGraph.symm, fun S hS hmin ↦ ?_⟩
  rw [vertexCoverNum_subdividedClawGraph, ← Set.coe_ncard_eq_encard] at hmin
  have hnc : S.ncard = 3 := Nat.cast_injective hmin
  rw [eq_of_isMinimumVertexCover_subdividedClawGraph hS hnc.le]
  simp

private lemma ncard_odd_fin_two_mul (m : ℕ) :
    ({i : Fin (2 * m) | i.val % 2 = 1} : Set (Fin (2 * m))).ncard = m := by
  let oddSet : Set (Fin (2 * m)) := {i | i.val % 2 = 1}
  let e : oddSet ≃ Fin m :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val / 2, by omega⟩
      invFun := fun k ↦ ⟨⟨2 * k.val + 1, by omega⟩, by dsimp [oddSet]; omega⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by
        have h1 : x.val % 2 = 1 := hx; dsimp only; omega))
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every `m : ℕ`, `(pathGraph (2 * m)).vertexCoverNum = m`, witnessed by
`{i | i.val % 2 = 1}`. -/
theorem vertexCoverNum_pathGraph_two_mul (m : ℕ) : (pathGraph (2 * m)).vertexCoverNum = m := by
  classical
  let oddSet : Set (Fin (2 * m)) := {i | i.val % 2 = 1}
  have hcov : (pathGraph (2 * m)).IsVertexCover oddSet := fun u v hadj ↦ by
    simp only [oddSet, Set.mem_ofPred_eq]; rw [pathGraph_adj] at hadj; omega
  apply le_antisymm
  · refine hcov.vertexCoverNum_le.trans ?_
    rw [← Set.coe_ncard_eq_encard, ncard_odd_fin_two_mul m]
  · obtain ⟨S, hSeq, hScov⟩ := (pathGraph (2 * m)).vertexCoverNum_exists
    rw [← hSeq, ← Set.coe_ncard_eq_encard, Nat.cast_le]
    have hinj : ∀ k : Fin m, ∃ x ∈ S, x.val / 2 = k.val := fun k ↦ by
      have hadj : (pathGraph (2 * m)).Adj ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      rcases hScov hadj with h0 | h1
      · exact ⟨⟨2 * k.val, by omega⟩, h0, by dsimp only; omega⟩
      · exact ⟨⟨2 * k.val + 1, by omega⟩, h1, by dsimp only; omega⟩
    choose g hg_mem hg_div using hinj
    have hginj : Function.Injective g := fun k₁ k₂ hk ↦ Fin.ext
      ((hg_div k₁).symm.trans ((congrArg (fun x : Fin (2 * m) ↦ x.val / 2) hk).trans (hg_div k₂)))
    have hsub : Set.range g ⊆ S := by rintro _ ⟨k, rfl⟩; exact hg_mem k
    have hrg : (Set.range g).ncard = m := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective g hginj).symm,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle : (Set.range g).ncard ≤ S.ncard := Set.ncard_le_ncard hsub
    omega

private lemma maxDegree_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).maxDegree = 2 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    have hsub : (pathGraph n).neighborFinset v ⊆
        ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
      intro w hw
      rw [mem_neighborFinset, pathGraph_adj] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw with h1 | h2
      · right; exact Fin.ext (by dsimp only; omega)
      · left; exact Fin.ext (by dsimp only; omega)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have h1 : (pathGraph n).degree ⟨1, by omega⟩ = 2 := by
      rw [← card_neighborFinset_eq_degree]
      have heq : (pathGraph n).neighborFinset ⟨1, by omega⟩ =
          {⟨0, by omega⟩, ⟨2, by omega⟩} := by
        ext w; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [heq, Finset.card_pair (by simp [Fin.ext_iff])]
    exact h1 ▸ (pathGraph n).degree_le_maxDegree ⟨1, by omega⟩

/-- Counterexample to the cover-product maximum-degree equality without vertex-cover attainment:
`G = subdividedClawGraph` and `H = pathGraph 10` are connected, satisfy TCC, `Δ(H) = 2 ≤ 3 = Δ(G)`,
and `k₁ + 1 = 4 < 5 = k₂` with minimum vertex covers `vcG = {1, 2, 3}` and
`vcH = {i | i.val % 2 = 1}`, yet `Δ(G ⊛ H) = 7 < 8 = max (Δ(G) + k₂) (Δ(H) + k₁)`. -/
theorem maxDegree_coverProd_subdividedClawGraph_pathGraph_ten_lt :
    let vcG : Set (Fin 7) := {1, 2, 3}
    let vcH : Set (Fin 10) := {i | i.val % 2 = 1}
    subdividedClawGraph.Connected ∧ (pathGraph 10).Connected ∧
      subdividedClawGraph.SatisfiesTotalColoringConjecture ∧
      (pathGraph 10).SatisfiesTotalColoringConjecture ∧
      subdividedClawGraph.IsVertexCover vcG ∧ vcG.encard = subdividedClawGraph.vertexCoverNum ∧
      (pathGraph 10).IsVertexCover vcH ∧ vcH.encard = (pathGraph 10).vertexCoverNum ∧
      (pathGraph 10).maxDegree ≤ subdividedClawGraph.maxDegree ∧
      subdividedClawGraph.vertexCoverNum.toNat + 1 < (pathGraph 10).vertexCoverNum.toNat ∧
      (coverProd subdividedClawGraph (pathGraph 10) vcG vcH).maxDegree = 7 ∧
      max (subdividedClawGraph.maxDegree + vcH.ncard)
        ((pathGraph 10).maxDegree + vcG.ncard) = 8 := by
  classical
  dsimp only
  let vcG : Set (Fin 7) := {1, 2, 3}
  let vcH : Set (Fin 10) := {i | i.val % 2 = 1}
  have hmaxP10 : (pathGraph 10).maxDegree = 2 := maxDegree_pathGraph_of_three_le (by omega)
  have hvcH_nc : vcH.ncard = 5 := ncard_odd_fin_two_mul 5
  have hvcH_cov : (pathGraph 10).IsVertexCover vcH := fun u v hadj ↦ by
    simp only [vcH, Set.mem_ofPred_eq]; rw [pathGraph_adj] at hadj; omega
  have htau10 : (pathGraph 10).vertexCoverNum = 5 := vertexCoverNum_pathGraph_two_mul 5
  refine ⟨connected_subdividedClawGraph, connected_pathGraph_add_one 9,
    isTree_subdividedClawGraph.satisfiesTotalColoringConjecture,
    (isTree_pathGraph_add_one 9).satisfiesTotalColoringConjecture,
    isVertexCover_subdividedClawGraph, ?_, hvcH_cov, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexCoverNum_subdividedClawGraph, ← Set.coe_ncard_eq_encard, ncard_three_fin_seven]; rfl
  · rw [htau10, ← Set.coe_ncard_eq_encard, hvcH_nc]; rfl
  · rw [hmaxP10, maxDegree_subdividedClawGraph]; omega
  · rw [vertexCoverNum_subdividedClawGraph, htau10]; decide
  · obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := subdividedClaw_degree_vals
    have hP10 : ∀ w : Fin 10, (pathGraph 10).degree w ≤ 2 := fun w ↦
      hmaxP10 ▸ (pathGraph 10).degree_le_maxDegree w
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ 7 fun x ↦ ?_
      rcases x with u | w
      · rw [degree_coverProd_inl, ← Set.ncard_eq_toFinset_card' vcH, hvcH_nc]
        fin_cases u
        · simp only [Fin.zero_eta, hd0, Set.mem_insert_iff, Set.mem_singleton_iff]
          split_ifs with h
          · exact absurd h (by decide)
          · omega
        · simp only [Fin.mk_one, hd1]; split_ifs <;> omega
        · simp only [Fin.reduceFinMk, hd2]; split_ifs <;> omega
        · simp only [Fin.reduceFinMk, hd3]; split_ifs <;> omega
        · simp only [Fin.reduceFinMk, hd4]; split_ifs <;> omega
        · simp only [Fin.reduceFinMk, hd5]; split_ifs <;> omega
        · simp only [Fin.reduceFinMk, hd6]; split_ifs <;> omega
      · rw [degree_coverProd_inr, ← Set.ncard_eq_toFinset_card' vcG, ncard_three_fin_seven]
        have := hP10 w; split_ifs <;> omega
    · calc 7 = (coverProd subdividedClawGraph (pathGraph 10) vcG vcH).degree (.inl 1) := by
            rw [degree_coverProd_inl, ← Set.ncard_eq_toFinset_card' vcH, hvcH_nc,
              ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [vcG]) h), hd1]
        _ ≤ _ := (coverProd subdividedClawGraph (pathGraph 10) vcG vcH).degree_le_maxDegree (.inl 1)
  · rw [maxDegree_subdividedClawGraph, hmaxP10, ncard_three_fin_seven, hvcH_nc]; omega

/-- Concrete `[Nontrivial]` positive witness for `satisfiesAvdTotalColoringConjecture_coverProd`:
`G = starGraph (0 : Fin 4)` ($K_{1, 3}$, tree, `Δ = 3`, minimum vertex cover `{0}` of size `1`
containing maximum-degree vertex `0`) and `H = pathGraph 6` ($P_6$, tree, `Δ = 2 ≤ 3`, minimum
vertex cover `{i | i.val % 2 = 1}` of size `3 > 1 + 1`). -/
theorem satisfiesAvdTotalColoringConjecture_starGraph_four_coverProd_pathGraph_six :
    let G := starGraph (0 : Fin 4)
    let H := pathGraph 6
    let vcG : Set (Fin 4) := {0}
    let vcH : Set (Fin 6) := {i | i.val % 2 = 1}
    G.Connected ∧ H.Connected ∧ G.IsVertexCover vcG ∧ vcG.encard = G.vertexCoverNum ∧
      H.IsVertexCover vcH ∧ vcH.encard = H.vertexCoverNum ∧
      (coverProd G H vcG vcH).maxDegree = 6 ∧
      (coverProd G H vcG vcH).SatisfiesAvdTotalColoringConjecture := by
  classical
  dsimp only
  let G := starGraph (0 : Fin 4)
  let H := pathGraph 6
  let vcG : Set (Fin 4) := {0}
  let vcH : Set (Fin 6) := {i | i.val % 2 = 1}
  have hd0 : G.degree 0 = 3 := by rw [degree_starGraph_center]; rfl
  have hmaxG : G.maxDegree = 3 := le_antisymm
    (maxDegree_le_of_forall_degree_le _ 3 fun v ↦ by
      by_cases hv : v = 0
      · subst hv; omega
      · rw [degree_starGraph_of_ne_center hv]; omega)
    (by have hle := G.degree_le_maxDegree 0; omega)
  have hmaxH : H.maxDegree = 2 := maxDegree_pathGraph_of_three_le (by omega)
  have hvcG_cov : G.IsVertexCover vcG := fun u v hadj ↦ by
    simp only [vcG, Set.mem_singleton_iff]; exact (starGraph_adj.mp hadj).2
  have htauG : G.vertexCoverNum = 1 := le_antisymm
    (hvcG_cov.vertexCoverNum_le.trans_eq (by simp [vcG]))
    (by
      have hne : G ≠ ⊥ := fun h ↦ by
        have hadj : G.Adj 0 1 := starGraph_center_adj (by decide : (0 : Fin 4) ≠ 1)
        rw [h] at hadj; exact hadj
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (mt vertexCoverNum_eq_zero.mp hne)))
  have hvcH_cov : H.IsVertexCover vcH := fun u v hadj ↦ by
    simp only [vcH, Set.mem_ofPred_eq]; rw [pathGraph_adj] at hadj; omega
  have hvcH_nc : vcH.ncard = 3 := ncard_odd_fin_two_mul 3
  have htauH : H.vertexCoverNum = 3 := vertexCoverNum_pathGraph_two_mul 3
  have hvcG_enc : vcG.encard = G.vertexCoverNum := by simp [vcG, htauG]
  have hvcH_enc : vcH.encard = H.vertexCoverNum := by
    rw [htauH, ← Set.coe_ncard_eq_encard, hvcH_nc]; rfl
  have hvcG_nc : vcG.ncard = 1 := by simp [vcG]
  refine ⟨connected_starGraph 0, connected_pathGraph_add_one 5, hvcG_cov, hvcG_enc, hvcH_cov,
    hvcH_enc, ?_, ?_⟩
  · rw [maxDegree_coverProd_eq_max hvcG_cov hvcH_cov
      (Or.inl ⟨by omega, 0, Set.mem_singleton 0, hd0.trans hmaxG.symm⟩),
      hmaxG, hmaxH, hvcG_nc, hvcH_nc]
    decide
  · exact satisfiesAvdTotalColoringConjecture_coverProd_of_minVertexCover
      hvcG_cov hvcG_enc hvcH_cov hvcH_enc
      (isTree_starGraph 0).satisfiesTotalColoringConjecture
      (isTree_pathGraph_add_one 5).satisfiesTotalColoringConjecture
      (Or.inl ⟨by rw [hmaxG, hmaxH]; omega, by rw [htauG, htauH]; decide,
        0, Set.mem_singleton 0, hd0.trans hmaxG.symm⟩)
      (connected_starGraph 0) (connected_pathGraph_add_one 5)

/-- While `S(K_{1,3}) ⊛ P_{10}` refutes Claim 6 and the maximum-degree identity (`Δ = 7 < 8`), its
minimum vertex covers are independent sets, so the cover product itself is bipartite and satisfies
AVD-TCC (`χ''_a ≤ Δ + 2 ≤ Δ + 3`). -/
theorem satisfiesAvdTotalColoringConjecture_subdividedClawGraph_coverProd_pathGraph_ten :
    let vcG : Set (Fin 7) := {1, 2, 3}
    let vcH : Set (Fin 10) := {i | i.val % 2 = 1}
    (coverProd subdividedClawGraph (pathGraph 10) vcG vcH).SatisfiesAvdTotalColoringConjecture := by
  classical
  dsimp only
  let vcG : Set (Fin 7) := {1, 2, 3}
  let vcH : Set (Fin 10) := {i | i.val % 2 = 1}
  have hindG : subdividedClawGraph.IsIndepSet vcG := by
    intro u hu v hv _ hadj
    simp only [vcG, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      exact absurd hadj (by decide)
  have hindH : (pathGraph 10).IsIndepSet vcH := by
    intro u hu v hv _ hadj
    simp only [vcH, Set.mem_ofPred_eq] at hu hv
    rw [pathGraph_adj] at hadj; omega
  have hvcH_cov : (pathGraph 10).IsVertexCover vcH := fun u v hadj ↦ by
    simp only [vcH, Set.mem_ofPred_eq]; rw [pathGraph_adj] at hadj; omega
  exact (isBipartite_coverProd_of_indep isVertexCover_subdividedClawGraph hvcH_cov hindG
    hindH).satisfiesAvdTotalColoringConjecture

end CounterexampleAndWitness

end Papers.arxiv_2609_03411
