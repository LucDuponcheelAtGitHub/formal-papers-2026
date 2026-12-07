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
# AVD Total Coloring of Skew Products (`arXiv:2609.03411`, Section 5)

This module formalizes Section 5 (and the accompanying AVD-Type 1 statement in Section 1.2) of
Amitayu Banerjee, J. Geetha, and K. Somasundaram, *Adjacent vertex distinguishing total chromatic
number of graph products* (`arXiv:2609.03411`), staged in
`AVD_total_coloring_of_Product.tex`.

Using the maximum-degree identity `Δ(G Δ H) = Δ(H) + Δ(G) * Δ(H)` (`maxDegree_skewProd`), we
explicitly construct an adjacent-vertex-distinguishing (AVD) total coloring of `G.skewProd H`
over the disjoint palette `β ⊕ (α × γ)` from:
1. a proper edge coloring `θ : G.EdgeLabeling α` of `G` (taking `α = Fin G.maxDegree` when
   `G.IsClassOne`),
2. an AVD total coloring `φ : H.totalGraph.Coloring β` of `H` (taking `β = Fin (H.maxDegree + k)`),
   and
3. a proper edge coloring `ψ : H.bipartiteDoubleCover.EdgeLabeling γ` of the bipartite double cover
   of `H` (taking `γ = Fin H.maxDegree` via Kőnig's theorem).

Every copy `H_g` is total-colored identically using `φ` in the left summand `β`, while cross-edges
between `H_u` and `H_v` (`u < v` under a linear ordering of `V`) receive `(θ s(u, v), ψ s(.inl a,
.inr b))` in `α × γ`. We verify proper total colorability and the AVD property, prove the general
`k : ℕ` bound together with the `k ∈ {1, 2, 3}`, AVD-Type 1, and AVD-TCC corollaries, and
verify the theorem on the concrete product $K_2 \Delta P_3$.

## Main declarations

- **Explicit coloring construction**: `skewProdAvdEdgeColor`, `skewProdAvdColoringFun`,
  `skewProdAvdColoringFun_valid`, `skewProdAvdColoring`, `claim4_skewProd_avd_total_coloring`.
- **Main theorems (skew products of Class 1 graphs)**: `IsClassOne.avdTotalColorable_skewProd`,
  `IsClassOne.avdTotalChromaticNumber_skewProd_le`,
  `IsClassOne.avdTotalChromaticNumber_skewProd_le_of_mem_one_two_three`,
  `IsClassOne.isAvdTotalType_one_skewProd`,
  `IsClassOne.satisfiesAvdTotalColoringConjecture_skewProd`.
- **Concrete witness ($K_2 \Delta P_3$)**: `maxDegree_top_fin_two_skewProd_pathGraph_three`,
  `isAvdTotalType_top_fin_two_skewProd_pathGraph_three`,
  `avdTotalChromaticNumber_top_fin_two_skewProd_pathGraph_three`,
  `satisfiesAvdTotalColoringConjecture_top_fin_two_skewProd_pathGraph_three`.

## Source correspondence

- `AVD_total_coloring_of_Product.tex`, Section 1.2 (lines 207–210)
  and Section 5 (lines 767–969):
  - Theorem 5.1 (`AVD_total_coloring_of_Product.tex:769-771`):
    `IsClassOne.avdTotalColorable_skewProd`, `IsClassOne.avdTotalChromaticNumber_skewProd_le`,
    `IsClassOne.avdTotalChromaticNumber_skewProd_le_of_mem_one_two_three`,
    `IsClassOne.isAvdTotalType_one_skewProd`,
    `IsClassOne.satisfiesAvdTotalColoringConjecture_skewProd`.
  - Claim 4 (`AVD_total_coloring_of_Product.tex:916-968`): `skewProdAvdColoringFun_valid`,
    `skewProdAvdColoring`, `claim4_skewProd_avd_total_coloring`.
-/

public section

namespace Papers.arxiv_2609_03411

open SimpleGraph

/-! ### Explicit AVD total coloring construction on skew products -/

section Construction

variable {V W α β γ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Color assignment on an ordered adjacent pair `(x, y)` in `G.skewProd H`: edges within an
`H`-fiber `H_g` copy `φ`, while cross-edges between `H_{x.1}` and `H_{y.1}` receive the pair
`(θ s(x.1, y.1), ψ e_H)` oriented by `<` on `V`. -/
@[expose] def skewProdAvdEdgeColor [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (x y : V × W) (hxy : (skewProd G H).Adj x y) : β ⊕ (α × γ) :=
  if hx : x.1 = y.1 then
    Sum.inl (φ (Sum.inr ⟨s(x.2, y.2), (skewProd_adj.mp hxy).2⟩))
  else
    have hG : G.Adj x.1 y.1 := (skewProd_adj.mp hxy).1.resolve_left hx
    have hH : H.Adj x.2 y.2 := (skewProd_adj.mp hxy).2
    let eH : H.bipartiteDoubleCover.edgeSet :=
      if x.1 < y.1 then ⟨s(.inl x.2, .inr y.2), hH⟩ else ⟨s(.inl y.2, .inr x.2), hH.symm⟩
    Sum.inr (θ ⟨s(x.1, y.1), hG⟩, ψ eH)

lemma skewProdAvdEdgeColor_def [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (x y : V × W) (hxy : (skewProd G H).Adj x y) :
    skewProdAvdEdgeColor θ φ ψ x y hxy =
      if hx : x.1 = y.1 then
        Sum.inl (φ (Sum.inr ⟨s(x.2, y.2), (skewProd_adj.mp hxy).2⟩))
      else
        have hG : G.Adj x.1 y.1 := (skewProd_adj.mp hxy).1.resolve_left hx
        have hH : H.Adj x.2 y.2 := (skewProd_adj.mp hxy).2
        let eH : H.bipartiteDoubleCover.edgeSet :=
          if x.1 < y.1 then ⟨s(.inl x.2, .inr y.2), hH⟩ else ⟨s(.inl y.2, .inr x.2), hH.symm⟩
        Sum.inr (θ ⟨s(x.1, y.1), hG⟩, ψ eH) := rfl

/-- Symmetry of `skewProdAvdEdgeColor` under swapping endpoints of an edge in `G.skewProd H`. -/
lemma skewProdAvdEdgeColor_symm [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (x y : V × W) (hxy : (skewProd G H).Adj x y) :
    skewProdAvdEdgeColor θ φ ψ y x hxy.symm = skewProdAvdEdgeColor θ φ ψ x y hxy := by
  rw [skewProdAvdEdgeColor_def, skewProdAvdEdgeColor_def]
  by_cases hx : x.1 = y.1
  · rw [dite_eq_left_of_eq_true (eq_true hx.symm), dite_eq_left_of_eq_true (eq_true hx)]
    exact congrArg (fun e ↦ Sum.inl (φ (Sum.inr e))) (Subtype.ext Sym2.eq_swap)
  · have hy : y.1 ≠ x.1 := fun h ↦ hx h.symm
    simp only [hx, hy, ↓reduceDIte]
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
      exact congrArg Sum.inr (Prod.ext (congrArg θ (Subtype.ext Sym2.eq_swap)) rfl)
    · exact (hx heq).elim
    · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte]
      exact congrArg Sum.inr (Prod.ext (congrArg θ (Subtype.ext Sym2.eq_swap)) rfl)

/-- Underlying color assignment on `(V × W) ⊕ (G.skewProd H).edgeSet` into `β ⊕ (α × γ)`,
combining an edge labeling `θ` of `G`, a total coloring `φ` of `H`, and an edge labeling `ψ` of
`H.bipartiteDoubleCover`. -/
@[expose] def skewProdAvdColoringFun [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ) :
    (V × W) ⊕ (skewProd G H).edgeSet → β ⊕ (α × γ)
  | Sum.inl x => Sum.inl (φ (Sum.inl x.2))
  | Sum.inr e =>
    EdgeLabeling.mk (skewProdAvdEdgeColor θ φ ψ) (skewProdAvdEdgeColor_symm θ φ ψ) e

lemma skewProdAvdColoringFun_def [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (z : (V × W) ⊕ (skewProd G H).edgeSet) :
    skewProdAvdColoringFun θ φ ψ z =
      match z with
      | Sum.inl x => Sum.inl (φ (Sum.inl x.2))
      | Sum.inr e =>
        EdgeLabeling.mk (skewProdAvdEdgeColor θ φ ψ) (skewProdAvdEdgeColor_symm θ φ ψ) e := by
  cases z <;> rfl

@[simp, grind =]
theorem skewProdAvdColoringFun_inl [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ) (x : V × W) :
    skewProdAvdColoringFun θ φ ψ (Sum.inl x) = Sum.inl (φ (Sum.inl x.2)) := rfl

/-- Evaluation of `skewProdAvdColoringFun` on an edge inside the `H`-copy over `g : V`. -/
theorem skewProdAvdColoringFun_inr_of_eq [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (g : V) {h₁ h₂ : W} (hadj : (skewProd G H).Adj (g, h₁) (g, h₂)) :
    skewProdAvdColoringFun θ φ ψ (Sum.inr ⟨s((g, h₁), (g, h₂)), hadj⟩) =
      Sum.inl (φ (Sum.inr ⟨s(h₁, h₂), (skewProd_adj.mp hadj).2⟩)) := by
  change EdgeLabeling.get
    (EdgeLabeling.mk (skewProdAvdEdgeColor θ φ ψ) (skewProdAvdEdgeColor_symm θ φ ψ))
    (g, h₁) (g, h₂) hadj = _
  rw [EdgeLabeling.get_mk, skewProdAvdEdgeColor_def]
  simp

/-- Evaluation of `skewProdAvdColoringFun` on a cross-edge between `H_{g₁}` and `H_{g₂}`
(`g₁ ≠ g₂`). -/
theorem skewProdAvdColoringFun_inr_of_ne [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    {g₁ g₂ : V} (hne : g₁ ≠ g₂) {h₁ h₂ : W}
    (hadj : (skewProd G H).Adj (g₁, h₁) (g₂, h₂)) :
    skewProdAvdColoringFun θ φ ψ (Sum.inr ⟨s((g₁, h₁), (g₂, h₂)), hadj⟩) =
      Sum.inr (θ ⟨s(g₁, g₂), (skewProd_adj.mp hadj).1.resolve_left hne⟩,
        ψ (if g₁ < g₂ then ⟨s(.inl h₁, .inr h₂), (skewProd_adj.mp hadj).2⟩
          else ⟨s(.inl h₂, .inr h₁), (skewProd_adj.mp hadj).2.symm⟩)) := by
  change EdgeLabeling.get
    (EdgeLabeling.mk (skewProdAvdEdgeColor θ φ ψ) (skewProdAvdEdgeColor_symm θ φ ψ))
    (g₁, h₁) (g₂, h₂) hadj = _
  rw [EdgeLabeling.get_mk, skewProdAvdEdgeColor_def]
  simp only [hne, ↓reduceDIte]

private lemma exists_skewProd_edge_eq {g : V} {h : W} (e : (skewProd G H).edgeSet)
    (hmem : (g, h) ∈ (e : Sym2 (V × W))) :
    ∃ (g' : V) (h' : W) (hadj : (skewProd G H).Adj (g, h) (g', h')),
      e = ⟨s((g, h), (g', h')), hadj⟩ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  simp only [Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨y.1, y.2, he, rfl⟩
  · exact ⟨x.1, x.2, he.symm, Subtype.ext Sym2.eq_swap⟩

private lemma skewProd_edge_inl_inr_ne [LinearOrder V] (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring β) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    {x : V × W} {e : (skewProd G H).edgeSet} (hx : x ∈ (e : Sym2 (V × W))) :
    skewProdAvdColoringFun θ φ ψ (Sum.inl x) ≠ skewProdAvdColoringFun θ φ ψ (Sum.inr e) := by
  rcases x with ⟨g, h⟩
  obtain ⟨g', h', hadj, rfl⟩ := exists_skewProd_edge_eq e hx
  by_cases hg : g = g'
  · subst hg
    rw [skewProdAvdColoringFun_inl, skewProdAvdColoringFun_inr_of_eq]
    intro heq
    exact φ.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left h h')) (Sum.inl.inj heq)
  · rw [skewProdAvdColoringFun_inl, skewProdAvdColoringFun_inr_of_ne θ φ ψ hg hadj]
    exact Sum.inl_ne_inr

/-- Proper total coloring property: `skewProdAvdColoringFun` assigns distinct colors to adjacent
elements of `(G.skewProd H).totalGraph` whenever `θ` and `ψ` are proper edge colorings. -/
theorem skewProdAvdColoringFun_valid [LinearOrder V] (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring β)
    (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (hψ : H.bipartiteDoubleCover.IsProperEdgeColoring ψ) :
    ∀ {u v : (V × W) ⊕ (skewProd G H).edgeSet}, (skewProd G H).totalGraph.Adj u v →
      skewProdAvdColoringFun θ φ ψ u ≠ skewProdAvdColoringFun θ φ ψ v := by
  rintro (⟨g₁, h₁⟩ | e₁) (⟨g₂, h₂⟩ | e₂) hadj
  · rw [totalGraph_adj_inl_inl, skewProd_adj] at hadj
    simp only [skewProdAvdColoringFun_inl, ne_eq, Sum.inl.injEq]
    exact φ.valid (totalGraph_adj_inl_inl.mpr hadj.2)
  · exact skewProd_edge_inl_inr_ne θ φ ψ (totalGraph_adj_inl_inr.mp hadj)
  · exact (skewProd_edge_inl_inr_ne θ φ ψ (totalGraph_adj_inr_inl.mp hadj)).symm
  · obtain ⟨hne, ⟨g, h⟩, hmem₁, hmem₂⟩ := totalGraph_adj_inr_inr.mp hadj
    obtain ⟨g₁, h₁, hadj₁, rfl⟩ := exists_skewProd_edge_eq e₁ hmem₁
    obtain ⟨g₂, h₂, hadj₂, rfl⟩ := exists_skewProd_edge_eq e₂ hmem₂
    by_cases hg₁ : g = g₁ <;> by_cases hg₂ : g = g₂
    · subst hg₁; subst hg₂
      rw [skewProdAvdColoringFun_inr_of_eq, skewProdAvdColoringFun_inr_of_eq]
      intro heq
      have hH₁ : H.Adj h h₁ := (skewProd_adj.mp hadj₁).2
      have hH₂ : H.Adj h h₂ := (skewProd_adj.mp hadj₂).2
      have hneH : (⟨s(h, h₁), hH₁⟩ : H.edgeSet) ≠ ⟨s(h, h₂), hH₂⟩ := by
        intro heH
        have hsym := congrArg (Subtype.val : H.edgeSet → Sym2 W) heH
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, rfl⟩ | ⟨hh₂, _⟩
        · exact hne rfl
        · exact H.loopless.irrefl h (hh₂ ▸ hH₂)
      exact φ.valid (totalGraph_adj_inr_inr.mpr ⟨hneH, h, Sym2.mem_mk_left h h₁,
        Sym2.mem_mk_left h h₂⟩) (Sum.inl.inj heq)
    · subst hg₁
      rw [skewProdAvdColoringFun_inr_of_eq, skewProdAvdColoringFun_inr_of_ne θ φ ψ hg₂ hadj₂]
      exact Sum.inl_ne_inr
    · subst hg₂
      rw [skewProdAvdColoringFun_inr_of_ne θ φ ψ hg₁ hadj₁, skewProdAvdColoringFun_inr_of_eq]
      exact Sum.inr_ne_inl
    · rw [skewProdAvdColoringFun_inr_of_ne θ φ ψ hg₁ hadj₁,
        skewProdAvdColoringFun_inr_of_ne θ φ ψ hg₂ hadj₂]
      intro heq
      have hpair := Sum.inr.inj heq
      have hg_eq : g₁ = g₂ := (isProperEdgeColoring_iff_forall_adj.mp hθ) g g₁ g₂
        ((skewProd_adj.mp hadj₁).1.resolve_left hg₁)
        ((skewProd_adj.mp hadj₂).1.resolve_left hg₂) (congrArg Prod.fst hpair)
      subst hg_eq
      have hψ_eq := congrArg Prod.snd hpair
      have hH₁ : H.Adj h h₁ := (skewProd_adj.mp hadj₁).2
      have hH₂ : H.Adj h h₂ := (skewProd_adj.mp hadj₂).2
      have hh_eq : h₁ = h₂ := by
        split_ifs at hψ_eq
        · have heq' := (isProperEdgeColoring_iff_forall_adj.mp hψ) (.inl h) (.inr h₁) (.inr h₂)
            hH₁ hH₂ hψ_eq
          exact Sum.inr.inj heq'
        · have heq' := (isProperEdgeColoring_iff_forall_adj.mp hψ) (.inr h) (.inl h₁) (.inl h₂)
            hH₁ hH₂ (by simpa [Sym2.eq_swap] using hψ_eq)
          exact Sum.inl.inj heq'
      subst hh_eq
      exact hne rfl

/-- Proper total coloring of `G.skewProd H` with palette `β ⊕ (α × γ)`, constructed from a proper
edge coloring `θ` of `G`, a total coloring `φ` of `H`, and a proper edge coloring `ψ` of
`H.bipartiteDoubleCover`. -/
@[expose] def skewProdAvdColoring [LinearOrder V] (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring β)
    (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (hψ : H.bipartiteDoubleCover.IsProperEdgeColoring ψ) :
    (skewProd G H).totalGraph.Coloring (β ⊕ (α × γ)) :=
  Coloring.mk (skewProdAvdColoringFun θ φ ψ)
    (skewProdAvdColoringFun_valid θ hθ φ ψ hψ)

lemma skewProdAvdColoring_def [LinearOrder V] (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring β)
    (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (hψ : H.bipartiteDoubleCover.IsProperEdgeColoring ψ) :
    skewProdAvdColoring θ hθ φ ψ hψ =
      Coloring.mk (skewProdAvdColoringFun θ φ ψ)
        (skewProdAvdColoringFun_valid θ hθ φ ψ hψ) := rfl

@[simp, grind =]
theorem skewProdAvdColoring_inl [LinearOrder V] (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring β)
    (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (hψ : H.bipartiteDoubleCover.IsProperEdgeColoring ψ) (x : V × W) :
    skewProdAvdColoring θ hθ φ ψ hψ (Sum.inl x) = Sum.inl (φ (Sum.inl x.2)) := rfl

@[simp, grind =]
theorem skewProdAvdColoring_inr [LinearOrder V] (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring β)
    (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (hψ : H.bipartiteDoubleCover.IsProperEdgeColoring ψ) (e : (skewProd G H).edgeSet) :
    skewProdAvdColoring θ hθ φ ψ hψ (Sum.inr e) =
      skewProdAvdColoringFun θ φ ψ (Sum.inr e) := rfl

private lemma preimage_inl_totalColorSet_skewProd [LinearOrder V] (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring β)
    (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (hψ : H.bipartiteDoubleCover.IsProperEdgeColoring ψ) (g : V) (h : W) :
    Sum.inl ⁻¹' (skewProd G H).totalColorSet (skewProdAvdColoring θ hθ φ ψ hψ) (g, h) =
      H.totalColorSet φ h := by
  ext b
  simp only [Set.mem_preimage, mem_totalColorSet_iff, skewProdAvdColoring_inl,
    skewProdAvdColoring_inr]
  constructor
  · rintro (hvert | ⟨e, hmem, hedge⟩)
    · exact Or.inl (Sum.inl.inj hvert)
    · obtain ⟨g', h', hadj, rfl⟩ := exists_skewProd_edge_eq e hmem
      by_cases hg : g = g'
      · subst hg
        rw [skewProdAvdColoringFun_inr_of_eq] at hedge
        exact Or.inr ⟨⟨s(h, h'), (skewProd_adj.mp hadj).2⟩, Sym2.mem_mk_left h h',
          Sum.inl.inj hedge⟩
      · rw [skewProdAvdColoringFun_inr_of_ne θ φ ψ hg hadj] at hedge
        exact absurd hedge Sum.inr_ne_inl
  · rintro (rfl | ⟨⟨eH, heH⟩, hmemH, rfl⟩)
    · exact Or.inl rfl
    · induction eH using Sym2.ind with | _ w₁ w₂ =>
      simp only [Sym2.mem_iff] at hmemH
      have hw : ∃ w' : W, ∃ hH : H.Adj h w', s(w₁, w₂) = s(h, w') := by
        rcases hmemH with rfl | rfl
        · exact ⟨w₂, heH, rfl⟩
        · exact ⟨w₁, heH.symm, Sym2.eq_swap⟩
      obtain ⟨w', hH, hsym⟩ := hw
      refine Or.inr ⟨⟨s((g, h), (g, w')), skewProd_adj.mpr ⟨Or.inl rfl, hH⟩⟩,
        Sym2.mem_mk_left (g, h) (g, w'), ?_⟩
      rw [skewProdAvdColoringFun_inr_of_eq]
      have heq : (⟨s(h, w'), hH⟩ : H.edgeSet) = ⟨s(w₁, w₂), heH⟩ := Subtype.ext hsym.symm
      rw [heq]

/-- Adjacent-vertex-distinguishing property: `skewProdAvdColoring` is an AVD total coloring of
`G.skewProd H` whenever `φ` is an AVD total coloring of `H`. -/
theorem claim4_skewProd_avd_total_coloring [LinearOrder V] (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring β)
    (hφ : H.IsAvdTotalColoring φ) (ψ : H.bipartiteDoubleCover.EdgeLabeling γ)
    (hψ : H.bipartiteDoubleCover.IsProperEdgeColoring ψ) :
    (skewProd G H).IsAvdTotalColoring (skewProdAvdColoring θ hθ φ ψ hψ) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ hadj heq
  have hpre := congrArg (Sum.inl ⁻¹' ·) heq
  rw [preimage_inl_totalColorSet_skewProd, preimage_inl_totalColorSet_skewProd] at hpre
  exact hφ.ne_of_adj (skewProd_adj.mp hadj).2 hpre

end Construction

/-! ### Main theorems for skew products of Class 1 graphs -/

section MainTheorems

variable {V W : Type*}

private lemma maxDegree_bipartiteDoubleCover_le [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : H.bipartiteDoubleCover.maxDegree ≤ H.maxDegree := by
  classical
  refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  rcases x with a | b
  · have heq : H.bipartiteDoubleCover.neighborFinset (.inl a) =
        (H.neighborFinset a).map Function.Embedding.inr := by
      ext (a' | b') <;> simp only [mem_neighborFinset, Finset.mem_map,
        Function.Embedding.inr_apply] <;> simp
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, card_neighborFinset_eq_degree]
    exact H.degree_le_maxDegree a
  · have heq : H.bipartiteDoubleCover.neighborFinset (.inr b) =
        (H.neighborFinset b).map Function.Embedding.inl := by
      ext (a' | b') <;> simp only [mem_neighborFinset, Finset.mem_map,
        Function.Embedding.inl_apply] <;> simp
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, card_neighborFinset_eq_degree]
    exact H.degree_le_maxDegree b

/-- If `G` is Class 1 and `H` is AVD `(Δ(H) + k)`-total-colorable, then `G.skewProd H` is AVD
`(Δ(G.skewProd H) + k)`-total-colorable. -/
theorem IsClassOne.avdTotalColorable_skewProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (skewProd G H).Adj] (hG : G.IsClassOne) {k : ℕ}
    (hH : H.AvdTotalColorable (H.maxDegree + k)) :
    (skewProd G H).AvdTotalColorable ((skewProd G H).maxDegree + k) := by
  cases isEmpty_or_nonempty V with
  | inl _ => exact AvdTotalColorable.of_isEmpty (skewProd G H) _
  | inr _ =>
    cases isEmpty_or_nonempty W with
    | inl _ => exact AvdTotalColorable.of_isEmpty (skewProd G H) _
    | inr _ =>
      obtain ⟨θ, hθ⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
        (isClassOne_iff_colorable.mp hG)
      obtain ⟨φ, hφ⟩ := hH
      obtain ⟨ψ, hψ⟩ :=
        IsBipartite.exists_isProperEdgeColoring_of_maxDegree_le H.isBipartite_bipartiteDoubleCover
          (maxDegree_bipartiteDoubleCover_le H)
      let _ : LinearOrder V :=
        LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
      have hc := claim4_skewProd_avd_total_coloring θ hθ φ hφ ψ hψ
      have hcard :
          Fintype.card (Fin (H.maxDegree + k) ⊕ (Fin G.maxDegree × Fin H.maxDegree)) =
            (skewProd G H).maxDegree + k := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin, maxDegree_skewProd G H]
        omega
      exact hcard ▸ hc.avdTotalColorable

/-- If `G` is Class 1 and `χ''_a(H) ≤ Δ(H) + k`, then
`χ''_a(G.skewProd H) ≤ Δ(G.skewProd H) + k`. -/
theorem IsClassOne.avdTotalChromaticNumber_skewProd_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (skewProd G H).Adj] (hG : G.IsClassOne) {k : ℕ}
    (hH : H.avdTotalChromaticNumber ≤ H.maxDegree + k) :
    (skewProd G H).avdTotalChromaticNumber ≤ (skewProd G H).maxDegree + k := by
  have hH' : H.AvdTotalColorable (H.maxDegree + k) :=
    avdTotalChromaticNumber_le_iff_avdTotalColorable.mp (by simpa [Nat.cast_add] using hH)
  simpa [Nat.cast_add] using
    (IsClassOne.avdTotalColorable_skewProd hG hH').avdTotalChromaticNumber_le

/-- Specialization of `IsClassOne.avdTotalChromaticNumber_skewProd_le` to `k ∈ ({1, 2, 3} : Set ℕ)`:
if `G` is Class 1 and `χ''_a(H) ≤ Δ(H) + k`, then `χ''_a(G.skewProd H) ≤ Δ(G.skewProd H) + k`. -/
theorem IsClassOne.avdTotalChromaticNumber_skewProd_le_of_mem_one_two_three [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (skewProd G H).Adj] (hG : G.IsClassOne) {k : ℕ}
    (hk : k ∈ ({1, 2, 3} : Set ℕ)) (hH : H.avdTotalChromaticNumber ≤ H.maxDegree + k) :
    (skewProd G H).avdTotalChromaticNumber ≤ (skewProd G H).maxDegree + k := by
  rcases hk with rfl | rfl | rfl <;> exact IsClassOne.avdTotalChromaticNumber_skewProd_le hG hH

/-- If `G` is Class 1 and `H` is AVD total type `1` on nonempty finite vertex sets, then
`G.skewProd H` is AVD total type `1`. -/
theorem IsClassOne.isAvdTotalType_one_skewProd [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (skewProd G H).Adj] (hG : G.IsClassOne) (hH : H.IsAvdTotalType 1) :
    (skewProd G H).IsAvdTotalType 1 := by
  rw [isAvdTotalType_def] at hH ⊢
  exact le_antisymm (IsClassOne.avdTotalChromaticNumber_skewProd_le hG hH.le)
    (skewProd G H).maxDegree_add_one_le_avdTotalChromaticNumber

/-- If `G` is Class 1 and `H` satisfies the AVD total coloring conjecture, then `G.skewProd H`
satisfies the AVD total coloring conjecture. -/
theorem IsClassOne.satisfiesAvdTotalColoringConjecture_skewProd [Fintype V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsClassOne) (hH : H.SatisfiesAvdTotalColoringConjecture) :
    (skewProd G H).SatisfiesAvdTotalColoringConjecture := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  rw [satisfiesAvdTotalColoringConjecture_iff] at hH ⊢
  exact IsClassOne.avdTotalChromaticNumber_skewProd_le_of_mem_one_two_three hG (k := 3)
    (by simp) hH

end MainTheorems

/-! ### Concrete `[Nontrivial]` witness on $K_2 \Delta P_3$ -/

section Witnesses

/-- The skew product $K_2 \Delta P_3$ has maximum degree `4`. -/
theorem maxDegree_top_fin_two_skewProd_pathGraph_three
    [DecidableRel (skewProd (⊤ : SimpleGraph (Fin 2)) (pathGraph 3)).Adj] :
    (skewProd (⊤ : SimpleGraph (Fin 2)) (pathGraph 3)).maxDegree = 4 := by
  rw [maxDegree_skewProd, maxDegree_top, maxDegree_pathGraph_three]
  norm_num

/-- Non-vacuity witness: $K_2 \Delta P_3$ is AVD total type `1`
(`χ''_a(K_2 Δ P_3) = Δ(K_2 Δ P_3) + 1`). -/
theorem isAvdTotalType_top_fin_two_skewProd_pathGraph_three
    [DecidableRel (skewProd (⊤ : SimpleGraph (Fin 2)) (pathGraph 3)).Adj] :
    (skewProd (⊤ : SimpleGraph (Fin 2)) (pathGraph 3)).IsAvdTotalType 1 := by
  have hB : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id (fun {_ _} h ↦ h)⟩
  have hG : (⊤ : SimpleGraph (Fin 2)).IsClassOne :=
    isClassOne_iff_colorable.mpr hB.colorable_lineGraph_maxDegree
  exact IsClassOne.isAvdTotalType_one_skewProd hG isAvdTotalType_pathGraph_three_one

/-- Exact AVD total chromatic number of $K_2 \Delta P_3$: `χ''_a(K_2 Δ P_3) = 5`. -/
theorem avdTotalChromaticNumber_top_fin_two_skewProd_pathGraph_three :
    (skewProd (⊤ : SimpleGraph (Fin 2)) (pathGraph 3)).avdTotalChromaticNumber = 5 := by
  have htype := isAvdTotalType_top_fin_two_skewProd_pathGraph_three
  rw [isAvdTotalType_def, maxDegree_top_fin_two_skewProd_pathGraph_three] at htype
  exact htype.trans (by norm_num)

/-- The skew product $K_2 \Delta P_3$ satisfies the AVD total coloring conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_top_fin_two_skewProd_pathGraph_three :
    (skewProd (⊤ : SimpleGraph (Fin 2)) (pathGraph 3)).SatisfiesAvdTotalColoringConjecture := by
  have hB : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id (fun {_ _} h ↦ h)⟩
  have hG : (⊤ : SimpleGraph (Fin 2)).IsClassOne :=
    isClassOne_iff_colorable.mpr hB.colorable_lineGraph_maxDegree
  have hH : (pathGraph 3).SatisfiesAvdTotalColoringConjecture := by
    rw [satisfiesAvdTotalColoringConjecture_iff, avdTotalChromaticNumber_pathGraph_three,
      maxDegree_pathGraph_three]
    exact_mod_cast (by omega : 3 ≤ 2 + 3)
  exact IsClassOne.satisfiesAvdTotalColoringConjecture_skewProd hG hH

end Witnesses

end Papers.arxiv_2609_03411
