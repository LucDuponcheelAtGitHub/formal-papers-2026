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
# AVD Total Coloring of Cartesian Products (`arXiv:2609.03411`, Section 3)

This module formalizes Section 3 of Amitayu Banerjee, J. Geetha, and K. Somasundaram,
*Adjacent vertex distinguishing total chromatic number of graph products* (`arXiv:2609.03411`),
staged in `AVD_total_coloring_of_Product.tex`.

Using the maximum-degree identity `Δ(G □ H) = Δ(G) + Δ(H)` (`maxDegree_boxProd`), we
explicitly construct an adjacent-vertex-distinguishing (AVD) total coloring of `G □ H` using
`Δ(G) + Δ(H) + 3` colors from a bipartition `2`-coloring of `G`, a proper `Δ(G)`-edge coloring
of `G` (via Kőnig's theorem), and an AVD `(Δ(H) + 2)`-total coloring of `H`, verify proper total
colorability and the AVD property, and deduce that `G □ H` satisfies the AVD total coloring
conjecture (`χ''_a(G □ H) ≤ Δ(G □ H) + 3`). We also verify the main theorem on the concrete
product $K_2 \square P_3$.

## Main declarations

- **Explicit coloring construction**: `boxProdAvdShift`, `boxProdAvdEdgeColor`,
  `boxProdAvdColoringFun`, `claim1_proper_total_coloring`, `boxProdAvdColoring`,
  `claim2_avd_total_coloring`.
- **Main theorem (AVD-TCC for bipartite Cartesian products)**:
  `IsBipartite.avdTotalColorable_boxProd`,
  `IsBipartite.avdTotalChromaticNumber_boxProd_le_maxDegree_add_three`,
  `IsBipartite.satisfiesAvdTotalColoringConjecture_boxProd`.
- **Concrete witness ($K_2 \square P_3$)**:
  `maxDegree_top_fin_two_boxProd_pathGraph_three`,
  `satisfiesAvdTotalColoringConjecture_top_fin_two_boxProd_pathGraph_three`,
  `avdTotalChromaticNumber_top_fin_two_boxProd_pathGraph_three_bounds`.

## Source correspondence

- `AVD_total_coloring_of_Product.tex`, Section 3 (lines 285–529):
  - Theorem 3.1 (`AVD_total_coloring_of_Product.tex:287-289`):
    `IsBipartite.avdTotalColorable_boxProd`,
    `IsBipartite.avdTotalChromaticNumber_boxProd_le_maxDegree_add_three`,
    `IsBipartite.satisfiesAvdTotalColoringConjecture_boxProd`.
  - Claim 1 (`AVD_total_coloring_of_Product.tex:441-458`): `claim1_proper_total_coloring`,
    `boxProdAvdColoring`.
  - Claim 2 (`AVD_total_coloring_of_Product.tex:460-528`): `claim2_avd_total_coloring`.

-/

public section

namespace Papers.arxiv_2609_03411

open SimpleGraph

/-! ### Explicit AVD total coloring construction on Cartesian products -/

section Construction

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}

/-- Palette shift `Fin m → Fin (m + 1)` on the `H`-fiber over `g : V`: vertices with `cV g = 0`
embed via `Fin.castSucc`, while vertices with `cV g ≠ 0` embed via `Fin.succ`. -/
@[expose] def boxProdAvdShift (cV : G.Coloring (Fin 2)) (g : V) : Fin m → Fin (m + 1) :=
  if cV g = 0 then Fin.castSucc else Fin.succ

lemma boxProdAvdShift_def (cV : G.Coloring (Fin 2)) (g : V) :
    boxProdAvdShift (m := m) cV g = if cV g = 0 then Fin.castSucc else Fin.succ := rfl

@[simp, grind =]
theorem boxProdAvdShift_of_eq_zero {cV : G.Coloring (Fin 2)} {g : V} (hg : cV g = 0)
    (a : Fin m) : boxProdAvdShift cV g a = Fin.castSucc a := by
  simp [boxProdAvdShift, hg]

@[simp, grind =]
theorem boxProdAvdShift_of_ne_zero {cV : G.Coloring (Fin 2)} {g : V} (hg : cV g ≠ 0)
    (a : Fin m) : boxProdAvdShift cV g a = Fin.succ a := by
  simp [boxProdAvdShift, hg]

/-- Each fiber shift `boxProdAvdShift cV g` is injective. -/
theorem boxProdAvdShift_injective (cV : G.Coloring (Fin 2)) (g : V) :
    Function.Injective (boxProdAvdShift (m := m) cV g) := by
  rw [boxProdAvdShift_def]
  split_ifs
  · exact Fin.castSucc_injective m
  · exact Fin.succ_injective m

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Adjacent vertices in `G` receive disjointly shifted values under `boxProdAvdShift`. -/
theorem boxProdAvdShift_ne_of_adj {cV : G.Coloring (Fin 2)} {g₁ g₂ : V} (hadj : G.Adj g₁ g₂)
    (a : Fin m) : boxProdAvdShift cV g₁ a ≠ boxProdAvdShift cV g₂ a := by
  have hne : cV g₁ ≠ cV g₂ := cV.valid hadj
  rcases fin_two_eq_zero_or_one (cV g₁) with h₁ | h₁ <;>
    rcases fin_two_eq_zero_or_one (cV g₂) with h₂ | h₂
  · exact absurd (h₁.trans h₂.symm) hne
  · simp only [boxProdAvdShift_of_eq_zero h₁,
      boxProdAvdShift_of_ne_zero (by simp [h₂] : cV g₂ ≠ 0)]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castSucc, Fin.val_succ] at hval
    omega
  · simp only [boxProdAvdShift_of_ne_zero (by simp [h₁] : cV g₁ ≠ 0),
      boxProdAvdShift_of_eq_zero h₂]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_succ, Fin.val_castSucc] at hval
    omega
  · exact absurd (h₁.trans h₂.symm) hne

/-- Color assignment on an ordered adjacent pair `(x, y)` in `G □ H`: edges within an `H`-fiber
shift `φ` according to `boxProdAvdShift`, while cross-edges along `G` receive `Sum.inr (θ e)`. -/
@[expose] def boxProdAvdEdgeColor (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) (x y : V × W) (hxy : (G □ H).Adj x y) :
    Fin (m + 1) ⊕ α :=
  if hcol : cV x.1 = cV y.1 then
    have hH : H.Adj x.2 y.2 := by
      rcases boxProd_adj.mp hxy with ⟨hG, _⟩ | ⟨hH, _⟩
      · exact absurd hcol (cV.valid hG)
      · exact hH
    Sum.inl (boxProdAvdShift cV x.1 (φ (Sum.inr ⟨s(x.2, y.2), hH⟩)))
  else
    have hG : G.Adj x.1 y.1 := by
      rcases boxProd_adj.mp hxy with ⟨hG, _⟩ | ⟨_, hx1⟩
      · exact hG
      · exact absurd (congrArg cV hx1) hcol
    Sum.inr (θ ⟨s(x.1, y.1), hG⟩)

lemma boxProdAvdEdgeColor_def (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) (x y : V × W) (hxy : (G □ H).Adj x y) :
    boxProdAvdEdgeColor cV θ φ x y hxy =
      if hcol : cV x.1 = cV y.1 then
        have hH : H.Adj x.2 y.2 := by
          rcases boxProd_adj.mp hxy with ⟨hG, _⟩ | ⟨hH, _⟩
          · exact absurd hcol (cV.valid hG)
          · exact hH
        Sum.inl (boxProdAvdShift cV x.1 (φ (Sum.inr ⟨s(x.2, y.2), hH⟩)))
      else
        have hG : G.Adj x.1 y.1 := by
          rcases boxProd_adj.mp hxy with ⟨hG, _⟩ | ⟨_, hx1⟩
          · exact hG
          · exact absurd (congrArg cV hx1) hcol
        Sum.inr (θ ⟨s(x.1, y.1), hG⟩) := rfl

/-- Symmetry of `boxProdAvdEdgeColor` under swapping endpoints of an edge in `G □ H`. -/
lemma boxProdAvdEdgeColor_symm (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) (x y : V × W) (hxy : (G □ H).Adj x y) :
    boxProdAvdEdgeColor cV θ φ y x hxy.symm = boxProdAvdEdgeColor cV θ φ x y hxy := by
  rw [boxProdAvdEdgeColor_def, boxProdAvdEdgeColor_def]
  by_cases hcol : cV x.1 = cV y.1
  · have hcol' : cV y.1 = cV x.1 := hcol.symm
    split_ifs
    have hshift : boxProdAvdShift (m := m) cV y.1 = boxProdAvdShift cV x.1 := by
      simp only [boxProdAvdShift_def, hcol]
    rw [hshift]
    exact congrArg (fun e ↦ Sum.inl (boxProdAvdShift cV x.1 (φ (Sum.inr e))))
      (Subtype.ext Sym2.eq_swap)
  · have hcol' : cV y.1 ≠ cV x.1 := fun h ↦ hcol h.symm
    split_ifs <;> first
      | contradiction
      | (refine congrArg (fun e : G.edgeSet ↦ (Sum.inr (θ e) : Fin (m + 1) ⊕ α)) ?_
         exact Subtype.ext Sym2.eq_swap)

/-- Underlying color assignment on `(V × W) ⊕ (G □ H).edgeSet` into `Fin (m + 1) ⊕ α`,
combining a vertex `2`-coloring `cV` of `G`, an edge labeling `θ` of `G`, and a total coloring
`φ` of `H`. -/
@[expose] def boxProdAvdColoringFun (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) :
    (V × W) ⊕ (G □ H).edgeSet → Fin (m + 1) ⊕ α
  | Sum.inl x => Sum.inl (boxProdAvdShift cV x.1 (φ (Sum.inl x.2)))
  | Sum.inr e =>
    EdgeLabeling.mk (boxProdAvdEdgeColor cV θ φ) (boxProdAvdEdgeColor_symm cV θ φ) e

lemma boxProdAvdColoringFun_def (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) (z : (V × W) ⊕ (G □ H).edgeSet) :
    boxProdAvdColoringFun cV θ φ z =
      match z with
      | Sum.inl x => Sum.inl (boxProdAvdShift cV x.1 (φ (Sum.inl x.2)))
      | Sum.inr e =>
        EdgeLabeling.mk (boxProdAvdEdgeColor cV θ φ) (boxProdAvdEdgeColor_symm cV θ φ) e := by
  cases z <;> rfl

@[simp, grind =]
theorem boxProdAvdColoringFun_inl (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) (x : V × W) :
    boxProdAvdColoringFun cV θ φ (Sum.inl x) =
      Sum.inl (boxProdAvdShift cV x.1 (φ (Sum.inl x.2))) := rfl

/-- Evaluation of `boxProdAvdColoringFun` on an edge inside the `H`-copy over `g : V`. -/
theorem boxProdAvdColoringFun_inr_right (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) (g : V) {h₁ h₂ : W}
    (hadj : (G □ H).Adj (g, h₁) (g, h₂)) :
    boxProdAvdColoringFun cV θ φ (Sum.inr ⟨s((g, h₁), (g, h₂)), hadj⟩) =
      Sum.inl (boxProdAvdShift cV g (φ (Sum.inr ⟨s(h₁, h₂), boxProd_adj_right.mp hadj⟩))) := by
  change EdgeLabeling.get
    (EdgeLabeling.mk (boxProdAvdEdgeColor cV θ φ) (boxProdAvdEdgeColor_symm cV θ φ))
    (g, h₁) (g, h₂) hadj = _
  rw [EdgeLabeling.get_mk, boxProdAvdEdgeColor_def]
  simp

/-- Evaluation of `boxProdAvdColoringFun` on a cross-edge between `H_{g₁}` and `H_{g₂}`. -/
theorem boxProdAvdColoringFun_inr_left (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) {g₁ g₂ : V} (h : W)
    (hadj : (G □ H).Adj (g₁, h) (g₂, h)) :
    boxProdAvdColoringFun cV θ φ (Sum.inr ⟨s((g₁, h), (g₂, h)), hadj⟩) =
      Sum.inr (θ ⟨s(g₁, g₂), boxProd_adj_left.mp hadj⟩) := by
  change EdgeLabeling.get
    (EdgeLabeling.mk (boxProdAvdEdgeColor cV θ φ) (boxProdAvdEdgeColor_symm cV θ φ))
    (g₁, h) (g₂, h) hadj = _
  rw [EdgeLabeling.get_mk, boxProdAvdEdgeColor_def]
  have hG : G.Adj g₁ g₂ := boxProd_adj_left.mp hadj
  simp [cV.valid hG]

private lemma exists_boxProd_edge_eq_left_or_right {g : V} {h : W} (e : (G □ H).edgeSet)
    (hmem : (g, h) ∈ (e : Sym2 (V × W))) :
    (∃ (g' : V) (hadj : (G □ H).Adj (g, h) (g', h)),
        e = ⟨s((g, h), (g', h)), hadj⟩) ∨
      (∃ (h' : W) (hadj : (G □ H).Adj (g, h) (g, h')),
        e = ⟨s((g, h), (g, h')), hadj⟩) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  simp only [Sym2.mem_iff] at hmem
  have hxy : ∃ z : V × W, (G □ H).Adj (g, h) z ∧ s(x, y) = s((g, h), z) := by
    rcases hmem with rfl | rfl
    · exact ⟨y, he, rfl⟩
    · exact ⟨x, he.symm, Sym2.eq_swap⟩
  obtain ⟨⟨g', h'⟩, hadj, hsym⟩ := hxy
  rcases boxProd_adj.mp hadj with ⟨hG, hh⟩ | ⟨hH, hg⟩
  · subst hh
    exact Or.inl ⟨g', hadj, Subtype.ext hsym⟩
  · subst hg
    exact Or.inr ⟨h', hadj, Subtype.ext hsym⟩

private lemma boxProd_edge_inl_inr_ne (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (φ : H.totalGraph.Coloring (Fin m)) {x : V × W} {e : (G □ H).edgeSet}
    (hx : x ∈ (e : Sym2 (V × W))) :
    boxProdAvdColoringFun cV θ φ (Sum.inl x) ≠ boxProdAvdColoringFun cV θ φ (Sum.inr e) := by
  rcases x with ⟨g, h⟩
  obtain ⟨g', hadj, rfl⟩ | ⟨h', hadj, rfl⟩ := exists_boxProd_edge_eq_left_or_right e hx
  · rw [boxProdAvdColoringFun_inl, boxProdAvdColoringFun_inr_left]
    exact Sum.inl_ne_inr
  · rw [boxProdAvdColoringFun_inl, boxProdAvdColoringFun_inr_right]
    intro heq
    have hφeq := boxProdAvdShift_injective cV g (Sum.inl.inj heq)
    exact φ.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left h h')) hφeq

/-- Proper total coloring property: `boxProdAvdColoringFun` assigns distinct colors to adjacent
elements of `(G □ H).totalGraph` whenever `θ` is a proper edge coloring of `G`. -/
theorem claim1_proper_total_coloring (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring (Fin m)) :
    ∀ {u v : (V × W) ⊕ (G □ H).edgeSet}, (G □ H).totalGraph.Adj u v →
      boxProdAvdColoringFun cV θ φ u ≠ boxProdAvdColoringFun cV θ φ v := by
  rintro (⟨g₁, h₁⟩ | e₁) (⟨g₂, h₂⟩ | e₂) hadj
  · rw [totalGraph_adj_inl_inl, boxProd_adj] at hadj
    simp only [boxProdAvdColoringFun_inl, ne_eq, Sum.inl.injEq]
    rcases hadj with ⟨hG, hh⟩ | ⟨hH, hg⟩
    · subst hh
      exact boxProdAvdShift_ne_of_adj hG (φ (Sum.inl h₁))
    · subst hg
      intro heq
      exact φ.valid (totalGraph_adj_inl_inl.mpr hH) (boxProdAvdShift_injective cV g₁ heq)
  · exact boxProd_edge_inl_inr_ne cV θ φ (totalGraph_adj_inl_inr.mp hadj)
  · exact (boxProd_edge_inl_inr_ne cV θ φ (totalGraph_adj_inr_inl.mp hadj)).symm
  · obtain ⟨hne, ⟨g, h⟩, hmem₁, hmem₂⟩ := totalGraph_adj_inr_inr.mp hadj
    obtain ⟨g₁, hadj₁, rfl⟩ | ⟨h₁, hadj₁, rfl⟩ := exists_boxProd_edge_eq_left_or_right e₁ hmem₁ <;>
      obtain ⟨g₂, hadj₂, rfl⟩ | ⟨h₂, hadj₂, rfl⟩ := exists_boxProd_edge_eq_left_or_right e₂ hmem₂
    · rw [boxProdAvdColoringFun_inr_left, boxProdAvdColoringFun_inr_left]
      intro heq
      have hgeg : g₁ = g₂ :=
        (isProperEdgeColoring_iff_forall_adj.mp hθ) g g₁ g₂
          (boxProd_adj_left.mp hadj₁) (boxProd_adj_left.mp hadj₂) (Sum.inr.inj heq)
      subst hgeg
      exact hne rfl
    · rw [boxProdAvdColoringFun_inr_left, boxProdAvdColoringFun_inr_right]
      exact Sum.inr_ne_inl
    · rw [boxProdAvdColoringFun_inr_right, boxProdAvdColoringFun_inr_left]
      exact Sum.inl_ne_inr
    · rw [boxProdAvdColoringFun_inr_right, boxProdAvdColoringFun_inr_right]
      intro heq
      have hφeq := boxProdAvdShift_injective cV g (Sum.inl.inj heq)
      have hH₂ : H.Adj h h₂ := boxProd_adj_right.mp hadj₂
      have hneH :
          (⟨s(h, h₁), boxProd_adj_right.mp hadj₁⟩ : H.edgeSet) ≠ ⟨s(h, h₂), hH₂⟩ := by
        intro heH
        have hsym := congrArg (Subtype.val : H.edgeSet → Sym2 W) heH
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, rfl⟩ | ⟨hh₂, _⟩
        · exact hne rfl
        · exact H.loopless.irrefl h (hh₂ ▸ hH₂)
      exact φ.valid (totalGraph_adj_inr_inr.mpr ⟨hneH, h, Sym2.mem_mk_left h h₁,
        Sym2.mem_mk_left h h₂⟩) hφeq

/-- Proper total coloring of `G □ H` with palette `Fin (m + 1) ⊕ α`, constructed from a vertex
`2`-coloring `cV` of `G`, a proper edge coloring `θ` of `G`, and a total coloring `φ` of `H`. -/
@[expose] def boxProdAvdColoring (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring (Fin m)) :
    (G □ H).totalGraph.Coloring (Fin (m + 1) ⊕ α) :=
  Coloring.mk (boxProdAvdColoringFun cV θ φ) (claim1_proper_total_coloring cV θ hθ φ)

lemma boxProdAvdColoring_def (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring (Fin m)) :
    boxProdAvdColoring cV θ hθ φ =
      Coloring.mk (boxProdAvdColoringFun cV θ φ) (claim1_proper_total_coloring cV θ hθ φ) := rfl

@[simp, grind =]
theorem boxProdAvdColoring_inl (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring (Fin m)) (x : V × W) :
    boxProdAvdColoring cV θ hθ φ (Sum.inl x) =
      Sum.inl (boxProdAvdShift cV x.1 (φ (Sum.inl x.2))) := rfl

@[simp, grind =]
theorem boxProdAvdColoring_inr (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring (Fin m))
    (e : (G □ H).edgeSet) :
    boxProdAvdColoring cV θ hθ φ (Sum.inr e) = boxProdAvdColoringFun cV θ φ (Sum.inr e) := rfl

private lemma preimage_inl_totalColorSet_eq (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring (Fin m)) (g : V) (h : W) :
    Sum.inl ⁻¹' (G □ H).totalColorSet (boxProdAvdColoring cV θ hθ φ) (g, h) =
      boxProdAvdShift cV g '' H.totalColorSet φ h := by
  ext a
  simp only [Set.mem_preimage, mem_totalColorSet_iff, boxProdAvdColoring_inl,
    boxProdAvdColoring_inr, Set.mem_image]
  constructor
  · rintro (hvert | ⟨e, hmem, hedge⟩)
    · exact ⟨φ (Sum.inl h), Or.inl rfl, Sum.inl.inj hvert⟩
    · obtain ⟨g', hadj, rfl⟩ | ⟨h', hadj, rfl⟩ := exists_boxProd_edge_eq_left_or_right e hmem
      · rw [boxProdAvdColoringFun_inr_left] at hedge
        exact absurd hedge Sum.inr_ne_inl
      · rw [boxProdAvdColoringFun_inr_right] at hedge
        exact ⟨φ (Sum.inr ⟨s(h, h'), boxProd_adj_right.mp hadj⟩),
          Or.inr ⟨⟨s(h, h'), boxProd_adj_right.mp hadj⟩, Sym2.mem_mk_left h h', rfl⟩,
          Sum.inl.inj hedge⟩
  · rintro ⟨b, rfl | ⟨⟨eH, heH⟩, hmemH, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · induction eH using Sym2.ind with | _ w₁ w₂ =>
      simp only [Sym2.mem_iff] at hmemH
      have hw : ∃ w' : W, ∃ hH : H.Adj h w', s(w₁, w₂) = s(h, w') := by
        rcases hmemH with rfl | rfl
        · exact ⟨w₂, heH, rfl⟩
        · exact ⟨w₁, heH.symm, Sym2.eq_swap⟩
      obtain ⟨w', hH, hsym⟩ := hw
      refine Or.inr ⟨⟨s((g, h), (g, w')), boxProd_adj_right.mpr hH⟩,
        Sym2.mem_mk_left (g, h) (g, w'), ?_⟩
      rw [boxProdAvdColoringFun_inr_right]
      have heq : (⟨s(h, w'), hH⟩ : H.edgeSet) = ⟨s(w₁, w₂), heH⟩ := Subtype.ext hsym.symm
      rw [heq]

private lemma fin_castSucc_image_ne_succ_image {S : Set (Fin m)} (hS : S.Nonempty) :
    Fin.castSucc '' S ≠ Fin.succ '' S := by
  classical
  let I : Finset (Fin m) := S.toFinite.toFinset
  have hIne : I.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, S.toFinite.mem_toFinset.mpr hx⟩
  let x := I.max' hIne
  have hxS : x ∈ S := S.toFinite.mem_toFinset.mp (I.max'_mem hIne)
  intro heq
  have hmem : Fin.succ x ∈ Fin.castSucc '' S := by
    rw [heq]
    exact ⟨x, hxS, rfl⟩
  obtain ⟨y, hyS, hy⟩ := hmem
  have hle : y ≤ x := I.le_max' y (S.toFinite.mem_toFinset.mpr hyS)
  have hval := congrArg Fin.val hy
  simp only [Fin.val_castSucc, Fin.val_succ] at hval
  have hle_val : y.val ≤ x.val := hle
  omega

/-- Adjacent-vertex-distinguishing property: `boxProdAvdColoring` is an AVD total coloring of
`G □ H` whenever `φ` is an AVD total coloring of `H`. -/
theorem claim2_avd_total_coloring (cV : G.Coloring (Fin 2)) (θ : G.EdgeLabeling α)
    (hθ : G.IsProperEdgeColoring θ) (φ : H.totalGraph.Coloring (Fin m))
    (hφ : H.IsAvdTotalColoring φ) :
    (G □ H).IsAvdTotalColoring (boxProdAvdColoring cV θ hθ φ) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ hadj heq
  have hpre := congrArg (Sum.inl ⁻¹' ·) heq
  rw [preimage_inl_totalColorSet_eq, preimage_inl_totalColorSet_eq] at hpre
  rcases boxProd_adj.mp hadj with ⟨hG, hh⟩ | ⟨hH, hg⟩
  · subst hh
    have hS : (H.totalColorSet φ h₁).Nonempty :=
      ⟨φ (Sum.inl h₁), mem_totalColorSet_iff.mpr (Or.inl rfl)⟩
    have hne : cV g₁ ≠ cV g₂ := cV.valid hG
    rcases fin_two_eq_zero_or_one (cV g₁) with h₁' | h₁' <;>
      rcases fin_two_eq_zero_or_one (cV g₂) with h₂' | h₂'
    · exact absurd (h₁'.trans h₂'.symm) hne
    · have h₂ne : cV g₂ ≠ 0 := by simp [h₂']
      simp only [boxProdAvdShift_def, h₁', h₂ne, ↓reduceIte] at hpre
      exact fin_castSucc_image_ne_succ_image hS hpre
    · have h₁ne : cV g₁ ≠ 0 := by simp [h₁']
      simp only [boxProdAvdShift_def, h₁ne, h₂', ↓reduceIte] at hpre
      exact fin_castSucc_image_ne_succ_image hS hpre.symm
    · exact absurd (h₁'.trans h₂'.symm) hne
  · subst hg
    exact hφ.ne_of_adj hH ((Set.image_injective.mpr (boxProdAvdShift_injective cV g₁)) hpre)

end Construction

/-! ### Main theorems for bipartite Cartesian products -/

section MainTheorems

variable {V W : Type*}

/-- If `G` is a finite bipartite simple graph and `H` admits an AVD `(Δ(H) + 2)`-total coloring,
then the Cartesian product `G □ H` admits an AVD `(Δ(G □ H) + 3)`-total coloring. -/
theorem IsBipartite.avdTotalColorable_boxProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hB : G.IsBipartite) (hH : H.AvdTotalColorable (H.maxDegree + 2)) :
    (G □ H).AvdTotalColorable ((G □ H).maxDegree + 3) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ => exact AvdTotalColorable.of_isEmpty (G □ H) _
  | inr _ =>
    cases isEmpty_or_nonempty W with
    | inl _ => exact AvdTotalColorable.of_isEmpty (G □ H) _
    | inr _ =>
      obtain ⟨θ, hθ⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
        (IsBipartite.colorable_lineGraph_maxDegree hB)
      obtain ⟨cV⟩ := hB
      obtain ⟨φ, hφ⟩ := hH
      have hc : (G □ H).IsAvdTotalColoring (boxProdAvdColoring cV θ hθ φ) :=
        claim2_avd_total_coloring cV θ hθ φ hφ
      have hcard :
          Fintype.card (Fin (H.maxDegree + 2 + 1) ⊕ Fin G.maxDegree) =
            (G □ H).maxDegree + 3 := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, maxDegree_boxProd G H]
        omega
      exact hcard ▸ hc.avdTotalColorable

/-- If `G` is a finite bipartite simple graph and `H` satisfies `χ''_a(H) ≤ Δ(H) + 2`, then
`χ''_a(G □ H) ≤ Δ(G □ H) + 3`. -/
theorem IsBipartite.avdTotalChromaticNumber_boxProd_le_maxDegree_add_three [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hB : G.IsBipartite) (hH : H.avdTotalChromaticNumber ≤ H.maxDegree + 2) :
    (G □ H).avdTotalChromaticNumber ≤ (G □ H).maxDegree + 3 := by
  have hH' : H.AvdTotalColorable (H.maxDegree + 2) :=
    avdTotalChromaticNumber_le_iff_avdTotalColorable.mp (by simpa [Nat.cast_add] using hH)
  simpa [Nat.cast_add] using
    (IsBipartite.avdTotalColorable_boxProd hB hH').avdTotalChromaticNumber_le

/-- If `G` is a finite bipartite simple graph and `H` satisfies `χ''_a(H) ≤ Δ(H) + 2`, then the
Cartesian product `G □ H` satisfies the AVD total coloring conjecture. -/
theorem IsBipartite.satisfiesAvdTotalColoringConjecture_boxProd [Finite V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hB : G.IsBipartite) (hH : H.avdTotalChromaticNumber ≤ H.maxDegree + 2) :
    (G □ H).SatisfiesAvdTotalColoringConjecture := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [satisfiesAvdTotalColoringConjecture_iff]
  exact IsBipartite.avdTotalChromaticNumber_boxProd_le_maxDegree_add_three hB hH

end MainTheorems

/-! ### Non-vacuity witness on $K_2 \square P_3$ -/

section Witnesses

/-- The Cartesian product $K_2 \square P_3$ has maximum degree `3`. -/
theorem maxDegree_top_fin_two_boxProd_pathGraph_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3).maxDegree = 3 := by
  rw [maxDegree_boxProd, maxDegree_top, maxDegree_pathGraph_three]
  simp

/-- Non-vacuity witness: the nontrivial Cartesian product $K_2 \square P_3$ satisfies the AVD
total coloring conjecture (`χ''_a(K_2 □ P_3) ≤ 6`). -/
theorem satisfiesAvdTotalColoringConjecture_top_fin_two_boxProd_pathGraph_three :
    ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3).SatisfiesAvdTotalColoringConjecture := by
  have hB : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id (fun {_ _} h ↦ h)⟩
  have hH : (pathGraph 3).avdTotalChromaticNumber ≤ (pathGraph 3).maxDegree + 2 := by
    rw [avdTotalChromaticNumber_pathGraph_three, maxDegree_pathGraph_three]
    exact_mod_cast (by omega : 3 ≤ 2 + 2)
  exact IsBipartite.satisfiesAvdTotalColoringConjecture_boxProd hB hH

/-- Two-sided AVD total chromatic bounds for $K_2 \square P_3$: `5 ≤ χ''_a(K_2 □ P_3) ≤ 6`
(and `K_2 □ P_3` is AVD `6`-total-colorable). -/
theorem avdTotalChromaticNumber_top_fin_two_boxProd_pathGraph_three_bounds :
    ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3).AvdTotalColorable 6 ∧
      5 ≤ ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3).avdTotalChromaticNumber ∧
      ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3).avdTotalChromaticNumber ≤ 6 := by
  classical
  let G : SimpleGraph (Fin 2 × Fin 3) := (⊤ : SimpleGraph (Fin 2)) □ pathGraph 3
  have hsat : G.SatisfiesAvdTotalColoringConjecture :=
    satisfiesAvdTotalColoringConjecture_top_fin_two_boxProd_pathGraph_three
  have hmax : G.maxDegree = 3 := maxDegree_top_fin_two_boxProd_pathGraph_three
  have hcol : G.AvdTotalColorable 6 := by
    rw [satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable, hmax] at hsat
    exact hsat
  have hle : G.avdTotalChromaticNumber ≤ 6 := hcol.avdTotalChromaticNumber_le
  have hadj : G.Adj (0, 1) (1, 1) := boxProd_adj_left.mpr (by decide)
  have hge := G.maxDegree_add_two_le_avdTotalChromaticNumber_of_adj_maxDegree hadj
    (by
      rw [hmax, degree_boxProd]
      dsimp only
      rw [complete_graph_degree, Fintype.card_fin, show (pathGraph 3).degree 1 = 2 by decide])
    (by
      rw [hmax, degree_boxProd]
      dsimp only
      rw [complete_graph_degree, Fintype.card_fin, show (pathGraph 3).degree 1 = 2 by decide])
  rw [hmax] at hge
  have hge5 : (5 : ℕ∞) ≤ G.avdTotalChromaticNumber :=
    le_trans (by exact_mod_cast (by omega : 5 ≤ 3 + 2)) hge
  exact ⟨hcol, hge5, hle⟩

end Witnesses

end Papers.arxiv_2609_03411
