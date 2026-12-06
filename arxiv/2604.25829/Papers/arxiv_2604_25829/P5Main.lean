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

public import Papers.arxiv_2604_25829.P5TwoConnected
public import Papers.arxiv_2604_25829.P5Triangulations
public import Papers.arxiv_2604_25829.P5EightVertexTriangulations
public import Papers.arxiv_2604_25829.BarK2Cycle
public import Papers.arxiv_2604_25829.Triangulations

/-!
# Induced Planar Turán Number of $P_5$ (`Theorem \ref{P_5}`)

Completes the proof of **Theorem 1.4 (`\label{P_5}`)** (`main.tex:314-321, 1204-1237`) of
`arXiv:2604.25829` under standard Lean axioms:

$$\mathrm{ex}_{\mathcal{P}}(n, P_5^{\mathrm{ind}}) =
  \begin{cases}
    3n - 6 & \text{if } 3 \le n \le 8, \\
    \left\lfloor \frac{11n}{4} \right\rfloor - 4 & \text{if } n \ge 9.
  \end{cases}$$

## Main declarations

* `p5ExtremalGraph`, `p5ExtremalGraph_natCard`, `p5ExtremalGraph_ncard_edgeSet`,
  `isTopologicallyPlanar_p5ExtremalGraph`, `isInducedSubgraphFree_pathFive_p5ExtremalGraph`.
* `ncard_edgeSet_le_p5_bound`: universal upper bound `G.edgeSet.ncard ≤ 11 * Nat.card V / 4 - 4`
  for all finite $P_5^{\mathrm{ind}}$-free topologically planar graphs on `3 ≤ Nat.card V` vertices.
* `inducedPlanarExtremalNumber_pathFive`: **Theorem 1.4 (`\label{P_5}`)**.
* `inducedPlanarExtremalNumber_pathFive_of_le_eight` and
  `inducedPlanarExtremalNumber_pathFive_of_nine_le`: explicit split forms for `3 ≤ n ≤ 8` and
  `9 ≤ n`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Lines 314–321 (`Theorem \ref{P_5}`): `inducedPlanarExtremalNumber_pathFive`,
  `inducedPlanarExtremalNumber_pathFive_of_le_eight`,
  `inducedPlanarExtremalNumber_pathFive_of_nine_le`.
* Lines 1204–1208 (extremal constructions for `3 ≤ n ≤ 8` and `9 ≤ n`):
  `isInducedSubgraphFree_pathFive_joinK2Path`, `isInducedSubgraphFree_pathFive_joinBarK2Cycle`,
  `p5ExtremalGraph`.
* Lines 1209–1237 (inductive upper-bound proof of Theorem 1.4): `ncard_edgeSet_le_p5_bound`.

## Formalization notes

None in the statement of Theorem 1.4 (see `P5TwoConnected.lean` for the minor prose note on
`main.tex:1230`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Small Orders `3 ≤ n ≤ 8` (`main.tex:1204-1206`) -/

section SmallOrders

/-- For `m ≤ 4`, `joinK2Path m` ($K_2 + P_m$, `n = m + 2 ≤ 6`) is $P_5^{\mathrm{ind}}$-free. -/
theorem isInducedSubgraphFree_pathFive_joinK2Path {m : ℕ} (hm : m ≤ 4) :
    (joinK2Path m).IsInducedSubgraphFree (pathGraph 5) := fun ⟨f⟩ ↦
  isInducedSubgraphFree_pathFive_triangulation8A
    ⟨f.trans ((joinK2PathEmbedTriangulation8APetal hm).trans
      triangulation8APetalIso.toRelEmbedding)⟩

/-- For `m ≤ 5`, `joinBarK2Cycle m` ($\overline{K}_2 + C_m$, `n = m + 2 ≤ 7`) is
$P_5^{\mathrm{ind}}$-free (`main.tex:1205`). -/
theorem isInducedSubgraphFree_pathFive_joinBarK2Cycle {m : ℕ} (hm3 : 3 ≤ m) (hm5 : m ≤ 5) :
    (joinBarK2Cycle m).IsInducedSubgraphFree (pathGraph 5) := by
  classical
  rintro ⟨f⟩
  by_cases hexL : ∃ i : Fin 5, ∃ a : Fin 2, f i = .inl a
  · obtain ⟨i₀, a₀, hi₀⟩ := hexL
    let SR : Finset (Fin 5) := Finset.univ.filter fun j ↦ (f j).isRight
    let SL : Finset (Fin 5) := Finset.univ.filter fun j ↦ (f j).isLeft
    have hsum : SL.card + SR.card = 5 := by
      have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have hL := (Finset.mem_filter.mp h1).2
        have hR := (Finset.mem_filter.mp h2).2
        rcases hfj : f j with _ | _
        · rw [hfj] at hR; cases hR
        · rw [hfj] at hL; cases hL
      have hun : SL ∪ SR = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, SL, SR, Finset.mem_filter,
          true_and]
        rcases f j with _ | _ <;> simp
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hSL_le2 : SL.card ≤ 2 := by
      have hhit : ∀ j ∈ SL, ∃ a : Fin 2, f j = .inl a := fun j hj ↦ by
        have hm := (Finset.mem_filter.mp hj).2
        rcases hfj : f j with a | _
        · exact ⟨a, rfl⟩
        · rw [hfj] at hm; cases hm
      choose g hg using hhit
      let g' : ↥SL → Fin 2 := fun x ↦ g x.1 x.2
      have hginj : Function.Injective g' := fun x y hxy ↦ by
        have hxy' : g x.1 x.2 = g y.1 y.2 := hxy
        exact Subtype.ext (f.injective (by rw [hg x.1 x.2, hg y.1 y.2, hxy']))
      have hle := Fintype.card_le_of_injective g' hginj
      simpa only [Fintype.card_coe, Fintype.card_fin] using hle
    have hSR_le2 : SR.card ≤ 2 := by
      have hsub : SR ⊆ Finset.univ.filter (fun j : Fin 5 ↦ (pathGraph 5).Adj i₀ j) := by
        intro j hj
        have hm := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, f.map_rel_iff.mp ?_⟩
        rcases hfj : f j with _ | b
        · rw [hfj] at hm; cases hm
        · rw [hi₀]; exact joinBarK2Cycle_adj_inl_inr a₀ b
      refine (Finset.card_le_card hsub).trans ?_
      fin_cases i₀ <;> decide
    omega
  · push Not at hexL
    have hallR : ∀ j : Fin 5, ∃ b : Fin m, f j = .inr b := fun j ↦ by
      rcases hfj : f j with a | b
      · exact (hexL j a hfj).elim
      · exact ⟨b, rfl⟩
    choose g hg using hallR
    have hginj : Function.Injective g := fun x y hxy ↦
      f.injective (by rw [hg x, hg y, hxy])
    by_cases hm4 : m ≤ 4
    · have hle := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega
    · have hm_eq5 : m = 5 := by omega
      subst hm_eq5
      have hsurj : Function.Surjective g := Finite.surjective_of_injective hginj
      obtain ⟨j₁, hj₁⟩ := hsurj (g 0 + 1)
      obtain ⟨j₂, hj₂⟩ := hsurj (g 0 - 1)
      have hadj₁ : (pathGraph 5).Adj 0 j₁ := by
        refine f.map_rel_iff.mp ?_
        rw [hg 0, hg j₁, joinBarK2Cycle_adj_inr, hj₁]
        have hc : g 0 + 1 ∈ (cycleGraph 5).neighborSet (g 0) := by
          rw [cycleGraph_neighborSet]; exact Or.inr rfl
        exact hc
      have hadj₂ : (pathGraph 5).Adj 0 j₂ := by
        refine f.map_rel_iff.mp ?_
        rw [hg 0, hg j₂, joinBarK2Cycle_adj_inr, hj₂]
        have hc : g 0 - 1 ∈ (cycleGraph 5).neighborSet (g 0) := by
          rw [cycleGraph_neighborSet]; exact Or.inl rfl
        exact hc
      have hj1_eq : j₁ = 1 := by
        rw [pathGraph_adj] at hadj₁
        exact Fin.ext (by dsimp at hadj₁; omega)
      have hj2_eq : j₂ = 1 := by
        rw [pathGraph_adj] at hadj₂
        exact Fin.ext (by dsimp at hadj₂; omega)
      have heq_pm : g 0 + 1 = g 0 - 1 := hj₁.symm.trans ((hj1_eq.trans hj2_eq.symm) ▸ hj₂)
      revert heq_pm
      generalize g 0 = u
      intro h; fin_cases u <;> revert h <;> decide

/-- Exact value $\mathrm{ex}_{\mathcal{P}}(n, P_5^{\mathrm{ind}}) = 3n - 6$ for `3 ≤ n ≤ 8`
(`main.tex:316, 1204-1206`). -/
theorem inducedPlanarExtremalNumber_pathFive_of_le_eight {n : ℕ} (hn3 : 3 ≤ n) (hn8 : n ≤ 8) :
    inducedPlanarExtremalNumber n (pathGraph 5) = 3 * n - 6 := by
  refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn3 (pathGraph 5)) ?_
  by_cases hn6 : n ≤ 6
  · refine le_inducedPlanarExtremalNumber_of_exists (G := joinK2Path (n - 2))
      (by simp [Nat.card_eq_fintype_card]; omega)
      (isTopologicallyPlanar_joinK2Path (n - 2))
      (isInducedSubgraphFree_pathFive_joinK2Path (by omega)) ?_
    rw [joinK2Path_ncard_edgeSet (by omega)]
    omega
  · by_cases hn7 : n = 7
    · subst hn7
      refine le_inducedPlanarExtremalNumber_of_exists (G := joinBarK2Cycle 5)
        (by simp [Nat.card_eq_fintype_card])
        (isTopologicallyPlanar_joinBarK2Cycle (by decide))
        (isInducedSubgraphFree_pathFive_joinBarK2Cycle (by decide) (by decide)) ?_
      rw [joinBarK2Cycle_ncard_edgeSet (by decide)]
    · have hn_eq8 : n = 8 := by omega
      subst hn_eq8
      refine le_inducedPlanarExtremalNumber_of_exists (G := triangulation8A)
        (by simp) isTopologicallyPlanar_triangulation8A
        isInducedSubgraphFree_pathFive_triangulation8A ?_
      rw [triangulation8A_ncard_edgeSet]

end SmallOrders

/-! ### 2. Extremal Construction `p5ExtremalGraph n` for `9 ≤ n` (`main.tex:1207-1208`) -/

section ExtremalConstruction

/-- Index type for the petals of `p5ExtremalGraph n`: one `triangulation8APetal`,
`(n - 8) / 4` copies of `joinK2Path 4`, and one remainder copy `joinK2Path ((n - 8) % 4)`. -/
abbrev P5PetalIdx (n : ℕ) : Type := Unit ⊕ (Fin ((n - 8) / 4) ⊕ Unit)

/-- Non-spine vertex fiber of each petal in `p5ExtremalGraph n`. -/
@[expose] def P5PetalVert (n : ℕ) : P5PetalIdx n → Type
  | .inl () => Fin 6
  | .inr (.inl _) => Fin 4
  | .inr (.inr ()) => Fin ((n - 8) % 4)

instance instFintypeP5PetalVert (n : ℕ) : (i : P5PetalIdx n) → Fintype (P5PetalVert n i)
  | .inl () => inferInstanceAs (Fintype (Fin 6))
  | .inr (.inl _) => inferInstanceAs (Fintype (Fin 4))
  | .inr (.inr ()) => inferInstanceAs (Fintype (Fin ((n - 8) % 4)))

instance instFiniteP5PetalVert (n : ℕ) (i : P5PetalIdx n) : Finite (P5PetalVert n i) :=
  Finite.of_fintype (P5PetalVert n i)

/-- Individual petal graph of `p5ExtremalGraph n` on `Fin 2 ⊕ P5PetalVert n i`. -/
@[expose] def p5Petal (n : ℕ) : (i : P5PetalIdx n) → SimpleGraph (Fin 2 ⊕ P5PetalVert n i)
  | .inl () => triangulation8APetal
  | .inr (.inl _) => joinK2Path 4
  | .inr (.inr ()) => joinK2Path ((n - 8) % 4)

/-- Extremal $P_5^{\mathrm{ind}}$-free planar graph on `n` vertices (`8 ≤ n`) obtained by gluing
one $8$-vertex triangulation `triangulation8A`, `(n - 8) / 4` copies of $K_2 + P_4$, and one copy
of $K_2 + P_{(n - 8) \bmod 4}$ along a single shared spine edge (`main.tex:1207-1208`). -/
@[expose] def p5ExtremalGraph (n : ℕ) : SimpleGraph (Fin 2 ⊕ Σ i : P5PetalIdx n, P5PetalVert n i) :=
  petalAmalgam (P5PetalVert n) (p5Petal n)

private lemma p5Petal_adj_spine (n : ℕ) (i : P5PetalIdx n) :
    (p5Petal n i).Adj (.inl 0) (.inl 1) := by
  rcases i with ⟨⟩ | (j | ⟨⟩)
  · exact triangulation8APetal_adj_spine
  · exact joinK2Path_adj_inl.mpr (by decide)
  · exact joinK2Path_adj_inl.mpr (by decide)

/-- Vertex count of `p5ExtremalGraph n` for `8 ≤ n`. -/
theorem p5ExtremalGraph_natCard {n : ℕ} (hn : 8 ≤ n) :
    Nat.card (Fin 2 ⊕ Σ i : P5PetalIdx n, P5PetalVert n i) = n := by
  rw [petalAmalgam_natCard, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  change 2 + (Fintype.card (Fin 6) +
    ((∑ _ : Fin ((n - 8) / 4), Fintype.card (Fin 4)) + Fintype.card (Fin ((n - 8) % 4)))) = n
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

private lemma joinK2Path_zero_ncard_edgeSet : (joinK2Path 0).edgeSet.ncard = 1 := by
  rw [← (joinK2Path 0).coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- Exact edge count `11 * n / 4 - 4` of `p5ExtremalGraph n` for `8 ≤ n`. -/
theorem p5ExtremalGraph_ncard_edgeSet {n : ℕ} (hn : 8 ≤ n) :
    (p5ExtremalGraph n).edgeSet.ncard = 11 * n / 4 - 4 := by
  rw [p5ExtremalGraph, petalAmalgam_ncard_edgeSet _ _ (p5Petal_adj_spine n),
    Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  have h8A : triangulation8APetal.edgeSet.ncard = 18 := by
    rw [← triangulation8A_ncard_edgeSet]
    refine Set.ncard_congr (fun e _ ↦ Sym2.map triangulation8APetalIso e) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      exact triangulation8APetalIso.map_rel_iff.mpr h
    · intro e₁ e₂ _ _ h
      exact Sym2.map.injective triangulation8APetalIso.injective h
    · rintro ⟨a, b⟩ h
      refine ⟨s(triangulation8APetalIso.symm a, triangulation8APetalIso.symm b), ?_, ?_⟩
      · refine triangulation8APetalIso.map_rel_iff.mp ?_
        rw [triangulation8APetalIso.apply_symm_apply, triangulation8APetalIso.apply_symm_apply]
        exact h
      · change s(triangulation8APetalIso (triangulation8APetalIso.symm a),
          triangulation8APetalIso (triangulation8APetalIso.symm b)) = s(a, b)
        rw [triangulation8APetalIso.apply_symm_apply, triangulation8APetalIso.apply_symm_apply]
  have hK2P4 : (joinK2Path 4).edgeSet.ncard = 12 := joinK2Path_ncard_edgeSet (by decide)
  change 1 + ((triangulation8APetal.edgeSet.ncard - 1) +
    ((∑ _ : Fin ((n - 8) / 4), ((joinK2Path 4).edgeSet.ncard - 1)) +
      ((joinK2Path ((n - 8) % 4)).edgeSet.ncard - 1))) = 11 * n / 4 - 4
  rw [h8A, hK2P4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  by_cases hr0 : (n - 8) % 4 = 0
  · rw [hr0, joinK2Path_zero_ncard_edgeSet]; omega
  · rw [joinK2Path_ncard_edgeSet (by omega : 1 ≤ (n - 8) % 4)]; omega

/-- `p5ExtremalGraph n` is topologically planar for every `n`. -/
theorem isTopologicallyPlanar_p5ExtremalGraph (n : ℕ) :
    (p5ExtremalGraph n).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_petalAmalgam _ _ (p5Petal_adj_spine n) fun i ↦ ?_
  rcases i with ⟨⟩ | (_ | ⟨⟩)
  · exact triangulation8APetalIso.isTopologicallyPlanar_iff.mpr
      isTopologicallyPlanar_triangulation8A
  · exact isTopologicallyPlanar_joinK2Path 4
  · exact isTopologicallyPlanar_joinK2Path ((n - 8) % 4)

private lemma p5Petal_embed_8A {n : ℕ} : (i : P5PetalIdx n) →
    ∃ f : P5PetalVert n i ↪ Fin 6,
      ∀ x y : Fin 2 ⊕ P5PetalVert n i,
        triangulation8APetal.Adj (Sum.map id f x) (Sum.map id f y) ↔ (p5Petal n i).Adj x y
  | .inl () => ⟨Function.Embedding.refl _, fun x y ↦ by rcases x <;> rcases y <;> rfl⟩
  | .inr (.inl _) => ⟨finFourToSix, finFourToSix_adj⟩
  | .inr (.inr ()) =>
    have hr : (n - 8) % 4 ≤ 4 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    ⟨(joinK2PathCastLE hr).trans finFourToSix, fun x y ↦ by
      have h1 := finFourToSix_adj (Sum.map id (joinK2PathCastLE hr) x)
        (Sum.map id (joinK2PathCastLE hr) y)
      have h2 := joinK2PathCastLE_adj hr x y
      rcases x <;> rcases y <;> exact h1.trans h2⟩

private lemma p5Petal_inr_embed_P4 {n : ℕ} : (j : Fin ((n - 8) / 4) ⊕ Unit) →
    ∃ f : P5PetalVert n (.inr j) ↪ Fin 4,
      ∀ x y : Fin 2 ⊕ P5PetalVert n (.inr j),
        (joinK2Path 4).Adj (Sum.map id f x) (Sum.map id f y) ↔ (p5Petal n (.inr j)).Adj x y
  | .inl _ => ⟨Function.Embedding.refl _, fun x y ↦ by rcases x <;> rcases y <;> rfl⟩
  | .inr () =>
    have hr : (n - 8) % 4 ≤ 4 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    ⟨joinK2PathCastLE hr, joinK2PathCastLE_adj hr⟩

/-- `p5ExtremalGraph n` is $P_5^{\mathrm{ind}}$-free for every `n`. -/
theorem isInducedSubgraphFree_pathFive_p5ExtremalGraph (n : ℕ) :
    (p5ExtremalGraph n).IsInducedSubgraphFree (pathGraph 5) := by
  refine isInducedSubgraphFree_pathGraph_petalAmalgam _ _ (p5Petal_adj_spine n) (by decide)
    (fun i ↦ ?_) (fun i₁ i₂ hne ↦ ?_)
  · obtain ⟨f, hf⟩ := p5Petal_embed_8A i
    let emb : p5Petal n i ↪g triangulation8A :=
      { toFun := fun z ↦ triangulation8APetalIso (Sum.map id f z)
        inj' := triangulation8APetalIso.injective.comp
          (Sum.map_injective.mpr ⟨Function.injective_id, f.injective⟩)
        map_rel_iff' := @fun x y ↦ (triangulation8APetalIso.map_rel_iff).trans (hf x y) }
    exact fun ⟨g⟩ ↦ isInducedSubgraphFree_pathFive_triangulation8A ⟨g.trans emb⟩
  · rcases i₁ with ⟨⟩ | j₁ <;> rcases i₂ with ⟨⟩ | j₂
    · exact (hne rfl).elim
    · obtain ⟨f₁, hf₁⟩ := p5Petal_embed_8A (.inl ())
      obtain ⟨f₂, hf₂⟩ := p5Petal_inr_embed_P4 j₂
      exact fun ⟨g⟩ ↦ isInducedSubgraphFree_pathFive_binaryAJoinK2PathFour
        ⟨g.trans (binaryPetalAmalgamMap f₁ hf₁ f₂ hf₂)⟩
    · obtain ⟨f₁, hf₁⟩ := p5Petal_inr_embed_P4 j₁
      obtain ⟨f₂, hf₂⟩ := p5Petal_embed_8A (.inl ())
      let sym := (binaryPetalAmalgamSymm (p5Petal n (.inr j₁)) (p5Petal n (.inl ()))).toRelEmbedding
      exact fun ⟨g⟩ ↦ isInducedSubgraphFree_pathFive_binaryAJoinK2PathFour
        ⟨(g.trans sym).trans (binaryPetalAmalgamMap f₂ hf₂ f₁ hf₁)⟩
    · obtain ⟨f₁, hf₁⟩ := p5Petal_embed_8A (.inr j₁)
      obtain ⟨f₂, hf₂⟩ := p5Petal_inr_embed_P4 j₂
      exact fun ⟨g⟩ ↦ isInducedSubgraphFree_pathFive_binaryAJoinK2PathFour
        ⟨g.trans (binaryPetalAmalgamMap f₁ hf₁ f₂ hf₂)⟩

end ExtremalConstruction

/-! ### 3. Universal Upper Bound `ncard_edgeSet_le_p5_bound` (`main.tex:1209-1237`) -/

section UpperBound

private lemma edgeSet_ncard_delete_vertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard = (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v := by
  classical
  let _ : Fintype ↥({v}ᶜ : Set V) := Fintype.ofFinite _
  let _ : DecidableRel (G.induce ({v}ᶜ : Set V)).Adj := Classical.decRel _
  let embOut : Sym2 ↥({v}ᶜ : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let embInc : V ↪ Sym2 V :=
    ⟨fun w ↦ s(v, w), fun w₁ w₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1⟩
  let E_out := (G.induce ({v}ᶜ : Set V)).edgeFinset.map embOut
  let E_inc := (G.neighborFinset v).map embInc
  have hpart : G.edgeFinset = E_out ∪ E_inc := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, E_out, E_inc, Finset.mem_map,
      mem_neighborFinset, embOut, embInc, Function.Embedding.coeFn_mk]
    constructor
    · intro hab
      by_cases hav : a = v
      · subst hav; exact Or.inr ⟨b, hab, rfl⟩
      · by_cases hbv : b = v
        · subst hbv; exact Or.inr ⟨a, hab.symm, Sym2.eq_swap⟩
        · refine Or.inl ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), ?_, rfl⟩
          exact (G.induce ({v}ᶜ : Set V)).mem_edgeSet.mpr
            (induce_adj.mpr hab : (G.induce ({v}ᶜ : Set V)).Adj ⟨a, hav⟩ ⟨b, hbv⟩)
    · rintro (⟨e', he', heq⟩ | ⟨w, hvw, heq⟩)
      · induction e' using Sym2.ind with | _ x y =>
        have hadj_xy : G.Adj x.1 y.1 :=
          induce_adj.mp ((G.induce ({v}ᶜ : Set V)).mem_edgeSet.mp he')
        change s(x.1, y.1) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hadj_xy, hadj_xy.symm]
      · change s(v, w) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hvw, hvw.symm]
  have hdisj : Disjoint E_out E_inc := by
    refine Finset.disjoint_left.mpr fun e hout hinc ↦ ?_
    simp only [E_out, E_inc, Finset.mem_map, embOut, embInc,
      Function.Embedding.coeFn_mk] at hout hinc
    rcases hout with ⟨e', _, rfl⟩
    rcases hinc with ⟨w, _, heq⟩
    induction e' using Sym2.ind with | _ x y =>
    change s(v, w) = s(x.1, y.1) at heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact x.2 h.symm
    · exact y.2 h.symm
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, ← (G.induce ({v}ᶜ : Set V)).coe_edgeFinset,
    Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

private lemma edgeSet_ncard_le_binary_cover {V : Type*} [Finite V] (G : SimpleGraph V)
    (S₁ S₂ : Set V)
    (hcover : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂)) :
    G.edgeSet.ncard ≤ (G.induce S₁).edgeSet.ncard + (G.induce S₂).edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Fintype ↥S₁ := Fintype.ofFinite ↥S₁
  let _ : Fintype ↥S₂ := Fintype.ofFinite ↥S₂
  let _ : DecidableRel (G.induce S₁).Adj := Classical.decRel _
  let _ : DecidableRel (G.induce S₂).Adj := Classical.decRel _
  let emb₁ : Sym2 ↥S₁ ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let emb₂ : Sym2 ↥S₂ ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hsub : G.edgeFinset ⊆ (G.induce S₁).edgeFinset.map emb₁ ∪
      (G.induce S₂).edgeFinset.map emb₂ := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rw [Finset.mem_union]
    rcases hcover he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine Or.inl (Finset.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩)
      rw [mem_edgeFinset, mem_edgeSet]; exact induce_adj.mpr he
    · refine Or.inr (Finset.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩)
      rw [mem_edgeFinset, mem_edgeSet]; exact induce_adj.mpr he
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce S₁).coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce S₂).coe_edgeFinset, Set.ncard_coe_finset]
  calc G.edgeFinset.card
    _ ≤ ((G.induce S₁).edgeFinset.map emb₁ ∪ (G.induce S₂).edgeFinset.map emb₂).card :=
        Finset.card_le_card hsub
    _ ≤ ((G.induce S₁).edgeFinset.map emb₁).card + ((G.induce S₂).edgeFinset.map emb₂).card :=
        Finset.card_union_le _ _
    _ = (G.induce S₁).edgeFinset.card + (G.induce S₂).edgeFinset.card := by
        rw [Finset.card_map, Finset.card_map]

private lemma four_le_ncard_of_closed_nbhd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {v : V} (hvS : v ∈ S) (hdeg3 : 3 ≤ G.degree v)
    (hnb : ∀ w : V, G.Adj v w → w ∈ S) : 4 ≤ S.ncard := by
  have hsub : insert v (G.neighborSet v) ⊆ S := by
    rintro w (rfl | hw)
    · exact hvS
    · exact hnb w hw
  have hv_not : v ∉ G.neighborSet v := G.loopless.irrefl v
  have hN_card : (G.neighborSet v).ncard = G.degree v := by
    have hset : G.neighborSet v = ↑(G.neighborFinset v) := by ext w; simp
    exact (congrArg Set.ncard hset).trans
      ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))
  have hins := Set.ncard_insert_of_notMem hv_not (Set.toFinite _)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

universe u

/-- Universal upper bound across all `3 ≤ Nat.card V`: every finite $P_5^{\mathrm{ind}}$-free
topologically planar graph `G` satisfies `G.edgeSet.ncard ≤ 11 * Nat.card V / 4 - 4`
(`main.tex:1209-1237`). -/
theorem ncard_edgeSet_le_p5_bound {V : Type u} [Finite V] {G : SimpleGraph V}
    (hV3 : 3 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) :
    G.edgeSet.ncard ≤ 11 * Nat.card V / 4 - 4 := by
  suffices ∀ (k : ℕ), 3 ≤ k → ∀ {W : Type u} [Finite W] {M : SimpleGraph W},
      Nat.card W = k → M.IsTopologicallyPlanar → M.IsInducedSubgraphFree (pathGraph 5) →
      M.edgeSet.ncard ≤ 11 * k / 4 - 4 from
    this (Nat.card V) hV3 rfl hpl hfree
  intro k hk3
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W _ M hcard hMpl hMfree
    classical
    by_cases hk8 : k ≤ 8
    · have hle3n : M.edgeSet.ncard ≤ 3 * k - 6 := by
        have h1 := (ncard_edgeSet_le_inducedPlanarExtremalNumber hMpl hMfree).trans
          (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) (pathGraph 5))
        rwa [hcard] at h1
      omega
    · by_cases hk12 : k ≤ 12
      · have hle7 : M.edgeSet.ncard ≤ 3 * k - 7 := by
          have h1 := ncard_edgeSet_le_three_mul_sub_seven_of_ge_nine (by omega) hMpl hMfree
          rwa [hcard] at h1
        omega
      · have hk13 : 13 ≤ k := by omega
        let _ : Fintype W := Fintype.ofFinite W
        let _ : DecidableRel M.Adj := Classical.decRel M.Adj
        by_cases hex_deg2 : ∃ v : W, M.degree v ≤ 2
        · obtain ⟨v, hv2⟩ := hex_deg2
          have hsp := edgeSet_ncard_delete_vertex M v
          have hc_compl : Nat.card ↥({v}ᶜ : Set W) = k - 1 := by
            rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hcard]
          have hih := ih (k - 1) (by omega) (by omega) hc_compl
            (hMpl.induce _) (hMfree.induce _)
          omega
        · push Not at hex_deg2
          by_cases hconn1 : M.Connected
          · by_cases hconn2 : M.IsVertexConnected 2
            · by_cases hconn3 : M.IsVertexConnected 3
              · exact (threeConnected_ge_thirteen_not_isInducedSubgraphFree_pathFive
                  (by omega) hMpl hconn3 hMfree).elim
              · have hecard : (3 : ℕ∞) + 1 ≤ ENat.card W := by
                  rw [ENat.card_eq_coe_natCard, hcard]; exact_mod_cast (by omega : 3 + 1 ≤ k)
                rw [isVertexConnected_iff] at hconn3
                push Not at hconn3
                obtain ⟨X, hX_lt, hnp⟩ := hconn3 hecard
                have hncX : ¬ (M.induce Xᶜ).Connected := fun hc ↦ hnp hc.preconnected
                have hX_le2 : X.ncard ≤ 2 := by
                  rw [← (Set.toFinite X).cast_ncard_eq] at hX_lt
                  have hlt3 : X.ncard < 3 := by exact_mod_cast hX_lt
                  omega
                have hX_ge2 : 2 ≤ X.ncard := by
                  by_contra hlt2
                  exact hncX (connected_of_ncard_lt_of_isVertexConnected (k := 2) hconn2
                    (show X.ncard < 2 by omega))
                obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp (le_antisymm hX_le2 hX_ge2)
                let M' := addCliqueOn M {x, y}
                let _ : DecidableRel M'.Adj := Classical.decRel M'.Adj
                have hM'_pl : M'.IsTopologicallyPlanar :=
                  addCliqueOn_two_cut_isTopologicallyPlanar hMpl hconn2 hxy hncX
                have hM'_free : M'.IsInducedSubgraphFree (pathGraph 5) :=
                  addCliqueOn_two_cut_isInducedSubgraphFree_pathFive hconn2 hMfree hxy hncX
                have hM'_conn2 : M'.IsVertexConnected 2 := addCliqueOn_isVertexConnected hconn2 _
                have hM'_deg3 : ∀ v : W, 3 ≤ M'.degree v := fun v ↦ by
                  have hsub : M.neighborFinset v ⊆ M'.neighborFinset v := fun w hw ↦
                    (M'.mem_neighborFinset v w).mpr
                      (addCliqueOn_adj.mpr (Or.inl ((M.mem_neighborFinset v w).mp hw)))
                  exact (Nat.succ_le_of_lt (hex_deg2 v)).trans
                    (by simpa only [card_neighborFinset_eq_degree] using Finset.card_le_card hsub)
                have hM_le_M' : M.edgeSet.ncard ≤ M'.edgeSet.ncard := by
                  rw [← M.coe_edgeFinset, ← M'.coe_edgeFinset,
                    Set.ncard_coe_finset, Set.ncard_coe_finset]
                  refine Finset.card_le_card fun e he ↦ ?_
                  induction e using Sym2.ind with | _ a b =>
                  rw [mem_edgeFinset, mem_edgeSet] at he ⊢
                  exact addCliqueOn_adj.mpr (Or.inl he)
                have hxy_adj' : M'.Adj x y :=
                  addCliqueOn_adj.mpr (Or.inr ⟨hxy, Or.inl rfl, Or.inr rfl⟩)
                have hind_eq : M'.induce ({x, y} : Set W)ᶜ = M.induce ({x, y} : Set W)ᶜ := by
                  ext ⟨a, ha⟩ ⟨b, hb⟩
                  simp only [induce_adj, M', addCliqueOn_adj]
                  exact ⟨fun h ↦ h.elim id fun ⟨_, haX, _⟩ ↦ (ha haX).elim, Or.inl⟩
                obtain ⟨S, u, v, hSne, hSconn, hSc3, huS, hvS, huv', hdom, hclosed⟩ :=
                  two_cut_exists_apex_path_subset (by omega) hM'_pl hM'_conn2 hM'_free
                    hM'_deg3 hxy_adj' (hind_eq ▸ hncX)
                obtain ⟨hs1, hs4, hedge_sp⟩ :=
                  apex_dominated_closed_edges_split hM'_pl hM'_free hSne hSconn huS hvS huv'
                    hdom hclosed
                have hc_Sc : Nat.card ↥(Sᶜ : Set W) = k - S.ncard := by
                  have hun := Set.ncard_add_ncard_compl S
                  rw [Nat.card_coe_set_eq]; omega
                have hih := ih (k - S.ncard) (by omega) (by omega) hc_Sc
                  (hM'_pl.induce _) (hM'_free.induce _)
                omega
            · have hecard : (2 : ℕ∞) + 1 ≤ ENat.card W := by
                rw [ENat.card_eq_coe_natCard, hcard]; exact_mod_cast (by omega : 2 + 1 ≤ k)
              rw [isVertexConnected_iff] at hconn2
              push Not at hconn2
              obtain ⟨s, hs_lt, hnp⟩ := hconn2 hecard
              have hs_le1 : s.ncard ≤ 1 := by
                rw [← (Set.toFinite s).cast_ncard_eq] at hs_lt
                have hlt2 : s.ncard < 2 := by exact_mod_cast hs_lt
                omega
              have hs_ne0 : s.ncard ≠ 0 := fun h0 ↦ by
                have hemp : s = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite s)).mp h0
                subst hemp
                apply hnp
                intro ⟨a, _⟩ ⟨b, _⟩
                obtain ⟨p⟩ := hconn1.preconnected a b
                exact ⟨p.induce _ fun _ _ ↦ Set.notMem_empty _⟩
              obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by omega : s.ncard = 1)
              have hnc1 : ¬ (M.induce ({x}ᶜ : Set W)).Connected := fun hc ↦ hnp hc.preconnected
              have hxc_ne : (({x}ᶜ : Set W)).Nonempty := by
                have hc : ({x}ᶜ : Set W).ncard = k - 1 := by
                  rw [Set.ncard_compl, Set.ncard_singleton, hcard]
                exact Set.nonempty_of_ncard_ne_zero (by omega)
              let H₁ := (M.induce ({x}ᶜ : Set W)).connectedComponentMk
                ⟨hxc_ne.some, hxc_ne.some_mem⟩
              obtain ⟨H₂, hH₂⟩ := exists_other_comp_of_not_connected hnc1 H₁
              let A₁ := cutCompSet M {x} H₁
              let A₂ := ({x}ᶜ : Set W) \ A₁
              let S₁ := insert x A₁
              let S₂ := insert x A₂
              obtain ⟨u₁, hu₁⟩ := cutCompSet_nonempty M {x} H₁
              obtain ⟨u₂, hu₂H₂⟩ := cutCompSet_nonempty M {x} H₂
              have hu₂A₂ : u₂ ∈ A₂ := ⟨hu₂H₂.1, fun h ↦
                Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH₂) hu₂H₂ h⟩
              have hS₁_ge4 : 4 ≤ S₁.ncard := four_le_ncard_of_closed_nbhd (Or.inr hu₁)
                (Nat.succ_le_of_lt (hex_deg2 u₁)) fun w h ↦ by
                  by_cases hwx : w = x
                  · exact Or.inl hwx
                  · exact Or.inr (mem_cutCompSet_of_adj hu₁ hwx h)
              have hS₂_ge4 : 4 ≤ S₂.ncard := four_le_ncard_of_closed_nbhd (Or.inr hu₂A₂)
                (Nat.succ_le_of_lt (hex_deg2 u₂)) fun w h ↦ by
                  by_cases hwx : w = x
                  · exact Or.inl hwx
                  · exact Or.inr ⟨hwx, fun hwA₁ ↦
                      hu₂A₂.2 (mem_cutCompSet_of_adj hwA₁ hu₂A₂.1 h.symm)⟩
              have hA_part : A₁.ncard + A₂.ncard = k - 1 := by
                have hsub : A₁ ⊆ ({x}ᶜ : Set W) := fun _ h ↦ h.1
                have hun := Set.ncard_union_eq Set.disjoint_sdiff_left
                  (Set.toFinite A₂) (Set.toFinite A₁)
                rw [Set.sdiff_union_of_subset hsub, Set.ncard_compl,
                  Set.ncard_singleton, hcard] at hun
                have hA₂_eq : A₂.ncard = (({x}ᶜ : Set W) \ A₁).ncard := rfl
                omega
              have hS₁_card : S₁.ncard = 1 + A₁.ncard := by
                rw [Set.ncard_insert_of_notMem (fun h : x ∈ A₁ ↦ h.1 rfl) (Set.toFinite _)]
                omega
              have hS₂_card : S₂.ncard = 1 + A₂.ncard := by
                rw [Set.ncard_insert_of_notMem (fun h : x ∈ A₂ ↦ h.1 rfl) (Set.toFinite _)]
                omega
              have hcov : M.edgeSet.ncard ≤
                  (M.induce S₁).edgeSet.ncard + (M.induce S₂).edgeSet.ncard :=
                edgeSet_ncard_le_binary_cover M S₁ S₂ fun a b hab ↦ by
                  by_cases hax : a = x
                  · subst hax
                    have hbx : b ≠ a := hab.ne.symm
                    by_cases hbA₁ : b ∈ A₁
                    · exact Or.inl ⟨Or.inl rfl, Or.inr hbA₁⟩
                    · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨hbx, hbA₁⟩⟩
                  · by_cases hbx : b = x
                    · subst hbx
                      by_cases haA₁ : a ∈ A₁
                      · exact Or.inl ⟨Or.inr haA₁, Or.inl rfl⟩
                      · exact Or.inr ⟨Or.inr ⟨hax, haA₁⟩, Or.inl rfl⟩
                    · by_cases haA₁ : a ∈ A₁
                      · exact Or.inl ⟨Or.inr haA₁, Or.inr (mem_cutCompSet_of_adj haA₁ hbx hab)⟩
                      · exact Or.inr ⟨Or.inr ⟨hax, haA₁⟩, Or.inr ⟨hbx, fun hbA₁ ↦
                          haA₁ (mem_cutCompSet_of_adj hbA₁ hax hab.symm)⟩⟩
              have hih1 := ih S₁.ncard (by omega) (by omega) (Nat.card_coe_set_eq S₁)
                (hMpl.induce S₁) (hMfree.induce S₁)
              have hih2 := ih S₂.ncard (by omega) (by omega) (Nat.card_coe_set_eq S₂)
                (hMpl.induce S₂) (hMfree.induce S₂)
              omega
          · have : Nonempty W := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card W)).1
            obtain ⟨v₀⟩ := ‹Nonempty W›
            let C₁ : Set W := {z : W | M.Reachable v₀ z}
            let C₂ : Set W := C₁ᶜ
            have hC₂_ne : C₂.Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
              have hall : ∀ z : W, M.Reachable v₀ z := fun z ↦ by
                have : z ∈ C₁ := hemp ▸ trivial; exact this
              exact hconn1 ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩
            obtain ⟨w₀, hw₀⟩ := hC₂_ne
            have hC₁_ge4 : 4 ≤ C₁.ncard := four_le_ncard_of_closed_nbhd (Reachable.refl v₀)
              (Nat.succ_le_of_lt (hex_deg2 v₀)) fun w h ↦ h.reachable
            have hC₂_ge4 : 4 ≤ C₂.ncard := four_le_ncard_of_closed_nbhd hw₀
              (Nat.succ_le_of_lt (hex_deg2 w₀)) fun w h hwC₁ ↦ hw₀ (hwC₁.trans h.symm.reachable)
            have hun : C₁.ncard + C₂.ncard = k := by
              dsimp only [C₂]
              rw [Set.ncard_add_ncard_compl, hcard]
            have hcov : M.edgeSet.ncard ≤
                (M.induce C₁).edgeSet.ncard + (M.induce C₂).edgeSet.ncard :=
              edgeSet_ncard_le_binary_cover M C₁ C₂ fun a b hab ↦ by
                by_cases ha : a ∈ C₁
                · exact Or.inl ⟨ha, ha.trans hab.reachable⟩
                · exact Or.inr ⟨ha, fun hb ↦ ha (hb.trans hab.symm.reachable)⟩
            have hih1 := ih C₁.ncard (by omega) (by omega) (Nat.card_coe_set_eq C₁)
              (hMpl.induce C₁) (hMfree.induce C₁)
            have hih2 := ih C₂.ncard (by omega) (by omega) (Nat.card_coe_set_eq C₂)
              (hMpl.induce C₂) (hMfree.induce C₂)
            omega

end UpperBound

/-! ### 4. Main Theorem: `Theorem \ref{P_5}` (`main.tex:314-321`) -/

section MainTheorem

/-- Exact value $\mathrm{ex}_{\mathcal{P}}(n, P_5^{\mathrm{ind}}) = \lfloor 11n/4 \rfloor - 4$ for
all `9 ≤ n` (`main.tex:317, 1207-1237`). -/
theorem inducedPlanarExtremalNumber_pathFive_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    inducedPlanarExtremalNumber n (pathGraph 5) = 11 * n / 4 - 4 := by
  refine le_antisymm ?_ ?_
  · rw [inducedPlanarExtremalNumber_le_iff]
    intro G hpl hfree
    simpa only [Nat.card_fin] using
      ncard_edgeSet_le_p5_bound (by rw [Nat.card_fin]; omega) hpl hfree
  · refine le_inducedPlanarExtremalNumber_of_exists (G := p5ExtremalGraph n)
      (p5ExtremalGraph_natCard (by omega))
      (isTopologicallyPlanar_p5ExtremalGraph n)
      (isInducedSubgraphFree_pathFive_p5ExtremalGraph n) ?_
    rw [p5ExtremalGraph_ncard_edgeSet (by omega)]

/-- **Theorem 1.4 (`\label{P_5}`)** (`main.tex:314-321`): for every `3 ≤ n`,
$\mathrm{ex}_{\mathcal{P}}(n, P_5^{\mathrm{ind}}) = 3n - 6$ if `n ≤ 8`, and
$\lfloor 11n / 4 \rfloor - 4$ if `9 ≤ n`. -/
theorem inducedPlanarExtremalNumber_pathFive {n : ℕ} (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n (pathGraph 5) =
      if n ≤ 8 then 3 * n - 6 else 11 * n / 4 - 4 := by
  by_cases hn8 : n ≤ 8
  · simp only [hn8, ↓reduceIte]
    exact inducedPlanarExtremalNumber_pathFive_of_le_eight hn hn8
  · simp only [hn8, ↓reduceIte]
    exact inducedPlanarExtremalNumber_pathFive_of_nine_le (by omega)

end MainTheorem

end Papers.arxiv_2604_25829
